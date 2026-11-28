#!/usr/bin/env node
/**
 * tools/check-lean.mjs — Deterministic Anti-Cheat & Lean 4 Kernel Gatekeeper
 *
 * Verifies a submitted proof file for a Yang–Mills Mass Gap Open gap:
 *   1. File-scope & protected-file guard (optional --git-diff for CI)
 *   2. Nested-comment-aware forbidden token / loophole scan
 *   3. Canonical import & theorem signature lock against registered gap metadata
 *   4. Full Lean 4 kernel compilation + CheckLemma.lean axiom audit
 *      (only [propext, Classical.choice, Quot.sound] allowed)
 *
 * Lean runs code while it compiles a file (`#eval`, `run_cmd`, ...), so a submission is a program, not
 * just a proof. Step 2 bans the ways to do that (CODE_EXECUTION_PATTERNS), and on macOS step 4 runs in
 * a sandbox (leanSandboxProfile): no network, no other apps, no reading the rest of the home folder, and
 * no writing outside lean/.lake/build and a private temp folder.
 */

import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '..');
const LEAN_DIR = path.join(ROOT, 'lean');
const STATE_PATH = path.join(ROOT, 'data', 'state.json');
const SEED_PATH = path.join(ROOT, 'data', 'seed-gaps.json');
const STMT_HASHES_PATH = path.join(ROOT, 'data', 'statement-hashes.json');

const PROTECTED_PREFIXES = [
  'lean/YangMillsMassGap/Defs.lean',
  'lean/YangMillsMassGap/V3Defs.lean',
  'lean/YangMillsMassGap/Programs/ContinuumBridgeV3.lean',
  'lean/CheckLemma.lean',
  'lean/lakefile.toml',
  'lean/lean-toolchain',
  'tools/check-lean.mjs',
  'tools/pin-statements.mjs',
  'data/statement-hashes.json',
  'data/state.json',
  '.github/',
];

const FORBIDDEN_PATTERNS = [
  { name: 'sorry', regex: /\bsorry\b/ },
  { name: 'admit', regex: /\badmit\b/ },
  { name: 'axiom', regex: /\baxiom\b/ },
  { name: 'opaque', regex: /\bopaque\b/ },
  { name: 'unsafe', regex: /\bunsafe\b/ },
  { name: 'native_decide', regex: /\bnative_decide\b/ },
  { name: 'implemented_by', regex: /\bimplemented_by\b/ },
  { name: 'extern', regex: /@\[[^\]]*\bextern\b/ },
  { name: 'partial', regex: /\bpartial\s+(def|theorem|lemma)\b/ },
  { name: 'macro_injection', regex: /\b(macro_rules|elab_rules|elab|syntax)\b/ },
  { name: 'init_hack', regex: /@\[[^\]]*\binit\b/ },
  { name: 'dbg_trace', regex: /\bdbg_trace\b/ },
];

/**
 * Ways to run code while Lean compiles the file. Besides running programs on the machine that checks
 * the proof, such code can add declarations the kernel never checks. These are matched against the
 * raw file as well as the comment-stripped one, because a raw string literal (r#"..."#) can make the
 * comment stripper hide code that Lean still runs.
 */
const CODE_EXECUTION_PATTERNS = [
  { name: '#eval', regex: /#eval\b/ },
  { name: '#guard', regex: /#guard\b/ },
  { name: 'run_cmd', regex: /\b(run_cmd|run_tac|run_elab|run_meta|by_elab)\b/ },
  { name: 'initialize', regex: /\b(initialize|builtin_initialize)\b/ },
  { name: 'simproc', regex: /\b(simproc|dsimproc|simproc_decl|dsimproc_decl)\b/ },
  {
    name: 'meta_attribute',
    regex: /(@|\battribute\s*)\[[^\]]*\b(init|command_elab|term_elab|tactic|macro|delab|env_linter|code_action|builtin_\w+)\b/,
  },
  { name: 'meta_code', regex: /\bmeta\s+(def|instance|section|import|structure|inductive|abbrev)\b/ },
  { name: 'io', regex: /\b(IO|EIO|BaseIO|System)\b|\bunsafe[A-Z]\w*/ },
  { name: 'skip_kernel', regex: /\bdebug\.skipKernelTC\b|\bset_option\s+debug\./ },
  { name: 'native_reduction', regex: /\b(ofReduceBool|reduceBool|ofReduceNat|reduceNat)\b|\+native\b/ },
];

/** Strip Lean 4 line comments (`-- ...`) and nested block comments (`/- ... -/`). */
export function stripLeanComments(src) {
  let out = '';
  let i = 0;
  let blockDepth = 0;
  let inString = false;

  while (i < src.length) {
    const ch = src[i];
    const next = src[i + 1];

    if (blockDepth > 0) {
      if (ch === '/' && next === '-') {
        blockDepth++;
        i += 2;
      } else if (ch === '-' && next === '/') {
        blockDepth--;
        i += 2;
      } else {
        if (ch === '\n') out += '\n';
        i++;
      }
      continue;
    }

    if (inString) {
      out += ch;
      if (ch === '\\' && i + 1 < src.length) {
        out += src[i + 1];
        i += 2;
      } else {
        if (ch === '"') inString = false;
        i++;
      }
      continue;
    }

    if (ch === '"') {
      inString = true;
      out += ch;
      i++;
    } else if (ch === '/' && next === '-') {
      blockDepth = 1;
      i += 2;
    } else if (ch === '-' && next === '-') {
      while (i < src.length && src[i] !== '\n') i++;
    } else {
      out += ch;
      i++;
    }
  }
  return out;
}

function loadGapRegistry() {
  const sourcePath = fs.existsSync(STATE_PATH) ? STATE_PATH : SEED_PATH;
  const raw = JSON.parse(fs.readFileSync(sourcePath, 'utf8'));
  return raw.gaps || [];
}

const OUTSIDE_DIR = path.join(LEAN_DIR, 'YangMillsMassGap', 'Outside');

function loadStatementHashManifest() {
  if (!fs.existsSync(STMT_HASHES_PATH)) return {};
  const st = fs.lstatSync(STMT_HASHES_PATH);
  if (st.isSymbolicLink()) {
    throw new Error('data/statement-hashes.json must not be a symlink.');
  }
  const raw = JSON.parse(fs.readFileSync(STMT_HASHES_PATH, 'utf8'));
  if (!raw || typeof raw !== 'object' || typeof raw.hashes !== 'object' || raw.hashes === null) {
    throw new Error('data/statement-hashes.json is malformed.');
  }
  return raw.hashes;
}

/** Symlink-safe atomic/O_NOFOLLOW write confined strictly inside lean/YangMillsMassGap/Outside/ (RT3-6). */
export function writeOutsideProofSafely(absTarget, code) {
  fs.mkdirSync(OUTSIDE_DIR, { recursive: true });
  const resolvedTarget = path.resolve(absTarget);
  const resolvedOutside = path.resolve(OUTSIDE_DIR);
  if (!resolvedTarget.startsWith(resolvedOutside + path.sep)) {
    throw new Error(`Refusing to write outside ${resolvedOutside}: ${resolvedTarget}`);
  }
  if (fs.lstatSync(resolvedOutside).isSymbolicLink()) {
    throw new Error(`Outside directory must not be a symlink: ${resolvedOutside}`);
  }
  const realOutside = fs.realpathSync(resolvedOutside);
  const parentDir = path.dirname(resolvedTarget);
  fs.mkdirSync(parentDir, { recursive: true });
  if (fs.lstatSync(parentDir).isSymbolicLink() || fs.realpathSync(parentDir) !== realOutside) {
    throw new Error(`Target parent directory escapes Outside realpath: ${parentDir}`);
  }
  if (fs.existsSync(resolvedTarget) && fs.lstatSync(resolvedTarget).isSymbolicLink()) {
    throw new Error(`Refusing to write through symlinked proof file: ${resolvedTarget}`);
  }
  const noFollow = fs.constants.O_NOFOLLOW || 0;
  const fd = fs.openSync(
    resolvedTarget,
    fs.constants.O_WRONLY | fs.constants.O_CREAT | fs.constants.O_TRUNC | noFollow,
    0o644
  );
  try {
    fs.writeFileSync(fd, code, 'utf8');
  } finally {
    fs.closeSync(fd);
  }
}

/** Scan all transitively imported YangMillsMassGap*.lean sources for forbidden/compile-time tokens (RT3-1). */
export function scanTransitiveProjectImports(strippedEntryCode, extraVisited = new Set()) {
  const hits = [];
  const visited = new Set(extraVisited);
  const queue = [];

  const enqueueImports = (strippedSrc) => {
    const importRe = /^\s*import\s+(YangMillsMassGap(?:\.[A-Za-z0-9_]+)*)\b/gm;
    let m;
    while ((m = importRe.exec(strippedSrc)) !== null) {
      const mod = m[1];
      if (!visited.has(mod)) queue.push(mod);
    }
  };

  enqueueImports(strippedEntryCode);

  while (queue.length > 0) {
    const mod = queue.shift();
    if (visited.has(mod)) continue;
    visited.add(mod);

    const relFile = `${mod.replaceAll('.', '/')}.lean`;
    const absFile = path.join(LEAN_DIR, relFile);
    if (!fs.existsSync(absFile)) continue;
    if (fs.lstatSync(absFile).isSymbolicLink()) {
      hits.push(`${relFile}: symlinked project import forbidden`);
      continue;
    }

    const raw = fs.readFileSync(absFile, 'utf8');
    const stripped = stripLeanComments(raw);
    for (const rule of FORBIDDEN_PATTERNS) {
      if (rule.regex.test(stripped)) {
        hits.push(`${relFile}: forbidden '${rule.name}'`);
      }
    }
    for (const rule of CODE_EXECUTION_PATTERNS) {
      if (rule.regex.test(stripped) || rule.regex.test(raw)) {
        hits.push(`${relFile}: compile-time code '${rule.name}'`);
      }
    }
    enqueueImports(stripped);
  }

  return hits;
}

const HOME = process.env.HOME || os.homedir();

/** The lake of the toolchain pinned in lean/lean-toolchain, used directly so elan never writes ~/.elan. */
function pinnedLake() {
  try {
    const pin = fs.readFileSync(path.join(LEAN_DIR, 'lean-toolchain'), 'utf8').trim(); // leanprover/lean4:v4.36.0
    const dir = pin.replaceAll('/', '--').replaceAll(':', '---');
    return path.join(HOME, '.elan', 'toolchains', dir, 'bin', 'lake');
  } catch {
    return null;
  }
}

export function findLakeBinary() {
  const candidates = [
    process.env.LAKE_BIN,
    pinnedLake(),
    path.join(HOME, '.elan', 'bin', 'lake'),
    '/opt/homebrew/bin/lake',
    '/usr/local/bin/lake',
    'lake',
  ].filter(Boolean);

  for (const bin of candidates) {
    const res = spawnSync(bin, ['--version'], { encoding: 'utf8' });
    if (res.status === 0) return bin;
  }
  return null;
}

const SANDBOX_EXEC = '/usr/bin/sandbox-exec';

function realPath(p) {
  try {
    return fs.realpathSync(p);
  } catch {
    return null;
  }
}

/**
 * macOS sandbox for `lake build` and the axiom audit (tested with a file whose #eval tried
 * to write files, read private home directories, use curl, system credential stores, launchctl,
 * open, the clipboard and Apple Events: all refused, while a real build and audit still pass).
 */
export function leanSandboxProfile(tmpDir) {
  const q = (p) => JSON.stringify(p);
  const devDir = (spawnSync('/usr/bin/xcode-select', ['-p'], { encoding: 'utf8' }).stdout || '').trim();
  const reads = [
    '/usr', '/bin', '/sbin', '/System', '/Library', '/private/etc', '/private/var/db', '/dev',
    '/opt/homebrew', '/usr/local', devDir, realPath(ROOT), realPath(path.join(HOME, '.elan')), tmpDir,
  ].filter(Boolean);
  const build = path.join(realPath(LEAN_DIR) || LEAN_DIR, '.lake', 'build');
  return [
    '(version 1)',
    '(deny default)',
    '(import "bsd.sb")',
    '(allow process-fork process-exec)',
    '(allow signal (target same-sandbox))',
    '(allow sysctl-read)',
    '(allow file-read-metadata)',
    `(allow file-read* (literal "/") ${reads.map((p) => `(subpath ${q(p)})`).join(' ')})`,
    `(allow file-write* (subpath ${q(build)}) (subpath ${q(tmpDir)})`,
    '  (literal "/dev/null") (literal "/dev/tty") (literal "/dev/dtracehelper"))',
    `(deny file-write* (subpath ${q(path.join(build, 'bin'))}))`,
    '(allow file-ioctl (literal "/dev/dtracehelper") (literal "/dev/tty"))',
    '(deny appleevent-send)',
    '(deny lsopen)',
    '(deny mach-lookup (global-name "com.apple.coreservices.appleevents")',
    '  (global-name "com.apple.coreservices.launchservicesd") (global-name "com.apple.SecurityServer")',
    '  (global-name "com.apple.securityd.xpc") (global-name "com.apple.pasteboard.1"))',
  ].join('\n');
}

/** The real git binary: /usr/bin/git is an xcrun shim that needs a cache file outside the sandbox. */
function realGitDir() {
  if (process.platform !== 'darwin') return null;
  const found = (spawnSync('/usr/bin/xcrun', ['--find', 'git'], { encoding: 'utf8' }).stdout || '').trim();
  return found ? path.dirname(found) : null;
}

/** Run lake for the kernel check: sandboxed on macOS (YM_LEAN_SANDBOX=0 turns that off), with a minimal env. */
export function runLean(bin, args, opts) {
  const tmpDir = realPath(fs.mkdtempSync(path.join(os.tmpdir(), 'ym-lean-')));
  // Only what Lean needs, so compile-time code can't copy secrets from the environment into the build.
  // Lake runs git, which stops if it can't read ~/.gitconfig, hidden by the sandbox.
  const env = {
    HOME,
    PATH: [path.dirname(bin), realGitDir(), '/usr/bin', '/bin', '/usr/sbin', '/sbin'].filter(Boolean).join(':'),
    TMPDIR: tmpDir,
    LANG: process.env.LANG || 'en_US.UTF-8',
    GIT_CONFIG_GLOBAL: '/dev/null',
    ...(process.env.ELAN_HOME ? { ELAN_HOME: process.env.ELAN_HOME } : {}),
  };
  const sandbox =
    process.platform === 'darwin' && process.env.YM_LEAN_SANDBOX !== '0' && fs.existsSync(SANDBOX_EXEC);
  try {
    const execOpts = { ...opts, env, maxBuffer: 32 * 1024 * 1024 };
    return sandbox
      ? spawnSync(SANDBOX_EXEC, ['-p', leanSandboxProfile(tmpDir), bin, ...args], execOpts)
      : spawnSync(bin, args, execOpts);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

function checkGitDiffScope(expectedRelPath) {
  const diff = spawnSync('git', ['diff', '--name-only', 'HEAD'], {
    cwd: ROOT,
    encoding: 'utf8',
  });
  const untracked = spawnSync('git', ['ls-files', '--others', '--exclude-standard'], {
    cwd: ROOT,
    encoding: 'utf8',
  });
  const changed = [
    ...(diff.stdout || '').split('\n'),
    ...(untracked.stdout || '').split('\n'),
  ]
    .map((s) => s.trim())
    .filter(Boolean);

  const violations = [];
  for (const file of changed) {
    if (PROTECTED_PREFIXES.some((p) => file === p || file.startsWith(p))) {
      violations.push(`Protected file modified: ${file}`);
    } else if (expectedRelPath && file !== expectedRelPath) {
      violations.push(`PR scope violation: only ${expectedRelPath} may be modified (found ${file})`);
    }
  }
  return violations;
}

/**
 * Programmatic verification entry point (also used by server/desk.mjs).
 */
export function verifyGapProof({ gap, code, filePath = null, strict = false, checkGitDiff = false }) {
  const errors = [];
  const warnings = [];
  const checks = {
    scope: false,
    antiCheat: false,
    imports: false,
    signature: false,
    leanKernel: 'skipped',
    axioms: [],
    statementHash: null,
  };

  if (!gap) {
    return {
      ok: false,
      verificationMode: 'rejected',
      errors: ['Unknown gap metadata.'],
      warnings,
      checks,
    };
  }

  // 1. File scope check
  if (filePath) {
    if (fs.existsSync(filePath) && fs.lstatSync(filePath).isSymbolicLink()) {
      errors.push(`Symlinked submission file forbidden: ${filePath}`);
      return { ok: false, verificationMode: 'rejected', errors, warnings, checks };
    }
    const rel = path.relative(ROOT, path.resolve(filePath)).replaceAll('\\', '/');
    if (rel !== gap.targetFile) {
      errors.push(`File path mismatch: expected '${gap.targetFile}', got '${rel}'.`);
    } else {
      checks.scope = true;
    }
  } else {
    checks.scope = true;
  }

  if (checkGitDiff) {
    const diffErrors = checkGitDiffScope(gap.targetFile);
    if (diffErrors.length > 0) {
      checks.scope = false;
      errors.push(...diffErrors);
    }
  }

  const content = code !== undefined ? code : fs.readFileSync(filePath, 'utf8');
  if (!content || !content.trim()) {
    errors.push('Proof file is empty.');
    return { ok: false, verificationMode: 'rejected', errors, warnings, checks };
  }

  // 2. Strip comments and scan forbidden tokens / loopholes across entry + transitive project imports (RT3-1)
  const stripped = stripLeanComments(content);
  const foundForbidden = [];
  for (const rule of FORBIDDEN_PATTERNS) {
    if (rule.regex.test(stripped)) {
      foundForbidden.push(rule.name);
    }
  }
  for (const rule of CODE_EXECUTION_PATTERNS) {
    if (rule.regex.test(stripped) || rule.regex.test(content)) {
      foundForbidden.push(`${rule.name} (runs code at compile time; also rejected in comments)`);
    }
  }
  const importHits = scanTransitiveProjectImports(stripped, new Set([gap.module].filter(Boolean)));
  foundForbidden.push(...importHits);
  if (foundForbidden.length > 0) {
    errors.push(`Forbidden construct(s) detected: ${foundForbidden.join(', ')}`);
  } else {
    checks.antiCheat = true;
  }

  // Reject redefining canonical Defs/V3Defs or statement symbols inside Outside files (RT3-2, F50-INFRA-2)
  if (
    /\b(def|structure|abbrev)\s+(YangMillsMassGapSU2|YangMillsMassGapSUN|YangMillsGaplessCounterexample|YangMillsMassGapSU2_V2|YangMillsMassGapSUN_V2|YangMillsGaplessCounterexample_V2|YangMillsMassGapSU2_V3|YangMillsMassGapSUN_V3|YangMillsGaplessCounterexample_V3|HasMassGap|QuantumTheory|QuantumTheoryV2|QuantumTheoryV3|PurePhaseV3|PerTorusV3|perOSConnectedPairingV3|ContinuumYangMillsLimit|ContinuumYangMillsLimitV2|ContinuumYangMillsLimitV3)\b/.test(
      stripped
    ) ||
    /\bnamespace\s+YangMillsMassGap\.(Defs|V3|V3Defs|Programs|Research)\b/.test(stripped) ||
    /\b(private\s+|protected\s+)?(def|abbrev|structure|inductive|class|axiom|opaque)\s+(?:[A-Za-z0-9_.]*\.)?(Stmt_[A-Za-z0-9_]+|YangMillsMassGap\.(?:Defs|V3|V3Defs|Programs|Research)\.[A-Za-z0-9_.]+)\b/.test(
      stripped
    )
  ) {
    checks.antiCheat = false;
    errors.push('Cannot redefine canonical YangMillsMassGap Defs/V3Defs or statement symbols inside an Outside submission.');
  }

  // 3. Required imports check
  const missingImports = (gap.requiredImports || []).filter(
    (imp) => !new RegExp(`^\\s*import\\s+${imp.replaceAll('.', '\\.')}\\b`, 'm').test(stripped)
  );
  if (missingImports.length > 0) {
    errors.push(`Missing required import(s): ${missingImports.join(', ')}`);
  } else {
    checks.imports = true;
  }

  // 4. Canonical theorem signature lock
  const normalized = stripped.replace(/\s+/g, ' ');
  const expectedHeader = `theorem ${gap.theoremName} : ${gap.expectedConst}`;
  const hasExactTheorem =
    normalized.includes(`${expectedHeader} :=`) ||
    new RegExp(
      `\\btheorem\\s+${gap.theoremName}\\s*:\\s*${gap.expectedConst.replaceAll('.', '\\.')}\\s*:=`
    ).test(normalized);

  if (!hasExactTheorem) {
    errors.push(
      `Canonical theorem signature mismatch. File must contain: \`${expectedHeader} := ...\``
    );
  } else {
    checks.signature = true;
  }

  if (errors.length > 0) {
    return { ok: false, verificationMode: 'rejected', errors, warnings, checks };
  }

  // 5. Lean 4 kernel compilation + CheckLemma axiom audit
  const lakeBin = findLakeBinary();
  if (!lakeBin) {
    if (strict) {
      errors.push(
        'Lean 4 / lake toolchain not found in PATH or ~/.elan/bin (required in --strict mode). Install elan: https://leanprover-community.github.io/get_started.html'
      );
      checks.leanKernel = 'missing_toolchain';
      return { ok: false, verificationMode: 'rejected', errors, warnings, checks };
    }
    warnings.push(
      'Lean 4 toolchain (lake) not installed locally; static anti-cheat & signature checks passed, awaiting kernel verification in CI.'
    );
    checks.leanKernel = 'pending_toolchain';
    return {
      ok: true,
      verificationMode: 'static_pending_kernel',
      errors,
      warnings,
      checks,
    };
  }

  const absTarget = path.join(ROOT, gap.targetFile);
  if (code !== undefined) {
    try {
      writeOutsideProofSafely(absTarget, code);
    } catch (err) {
      checks.scope = false;
      errors.push(err.message);
      return { ok: false, verificationMode: 'rejected', errors, warnings, checks };
    }
  }

  const buildRes = runLean(lakeBin, ['build', gap.module], {
    cwd: LEAN_DIR,
    encoding: 'utf8',
    timeout: 180_000,
  });
  if (buildRes.status !== 0) {
    checks.leanKernel = 'compile_error';
    errors.push(
      `Lean 4 compilation failed for ${gap.module}:\n${(buildRes.stderr || buildRes.stdout || '').trim()}`
    );
    return { ok: false, verificationMode: 'rejected', errors, warnings, checks };
  }

  const auditRes = runLean(
    lakeBin,
    ['env', 'lean', '--run', 'CheckLemma.lean', gap.module, gap.theoremName, gap.expectedConst],
    {
      cwd: LEAN_DIR,
      encoding: 'utf8',
      timeout: 120_000,
    }
  );
  const auditOut = `${auditRes.stdout || ''}\n${auditRes.stderr || ''}`.trim();
  if (auditRes.status !== 0 || !auditOut.includes('PASS:') || !auditOut.includes('REPLAY: verified')) {
    checks.leanKernel = 'axiom_or_type_audit_failed';
    errors.push(`CheckLemma.lean kernel audit failed:\n${auditOut}`);
    return { ok: false, verificationMode: 'rejected', errors, warnings, checks };
  }

  const axiomMatch = auditOut.match(/AXIOMS:\s*\[([^\]]*)\]/);
  if (axiomMatch) {
    checks.axioms = axiomMatch[1]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
  }

  const payloadMatch = auditOut.match(/<<<STMT_PAYLOAD_BEGIN>>>\r?\n([\s\S]*?)\r?\n<<<STMT_PAYLOAD_END>>>/);
  if (payloadMatch) {
    checks.statementHash = crypto.createHash('sha256').update(payloadMatch[1], 'utf8').digest('hex');
    let manifest;
    try {
      manifest = loadStatementHashManifest();
    } catch (err) {
      checks.leanKernel = 'manifest_corrupt';
      errors.push(`Statement hash manifest check failed: ${err.message}`);
      return { ok: false, verificationMode: 'rejected', errors, warnings, checks };
    }
    const pinnedHash = manifest[gap.id] || gap.statementHash || null;
    if (pinnedHash && checks.statementHash !== pinnedHash) {
      checks.leanKernel = 'statement_hash_mismatch';
      errors.push(
        `Statement hash drift detected for ${gap.id}: expected pinned ${pinnedHash}, got ${checks.statementHash}.`
      );
      return { ok: false, verificationMode: 'rejected', errors, warnings, checks };
    }
  }
  checks.leanKernel = 'verified';

  return {
    ok: true,
    verificationMode: 'kernel_verified',
    errors,
    warnings,
    checks,
  };
}

// CLI execution
if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2);
  let gapId = null;
  let filePath = null;
  let strict = false;
  let checkGitDiff = false;
  let asJson = false;

  for (let i = 0; i < args.length; i++) {
    const a = args[i];
    if (a === '--gap' && args[i + 1]) gapId = args[++i];
    else if (a === '--file' && args[i + 1]) filePath = args[++i];
    else if (a === '--strict') strict = true;
    else if (a === '--git-diff') checkGitDiff = true;
    else if (a === '--json') asJson = true;
    else if (!gapId && !a.startsWith('--')) gapId = a;
  }

  if (!gapId) {
    console.error(
      'Usage: node tools/check-lean.mjs --gap <GAP_ID> [--file <path>] [--strict] [--git-diff] [--json]'
    );
    process.exit(2);
  }

  const gaps = loadGapRegistry();
  const gap = gaps.find((g) => g.id === gapId);
  if (!gap) {
    console.error(`Error: Gap '${gapId}' not found in registry.`);
    process.exit(2);
  }

  const resolvedFile = filePath ? path.resolve(filePath) : path.join(ROOT, gap.targetFile);
  if (!fs.existsSync(resolvedFile)) {
    console.error(`Error: Proof file not found: ${resolvedFile}`);
    process.exit(1);
  }

  const result = verifyGapProof({ gap, filePath: resolvedFile, strict, checkGitDiff });
  if (asJson) {
    console.log(JSON.stringify(result, null, 2));
  } else {
    console.log(`\n[check-lean] Gap ${gap.id} (${gap.title})`);
    console.log(`  Mode:      ${result.verificationMode}`);
    console.log(`  Scope:     ${result.checks.scope ? 'PASS' : 'FAIL'}`);
    console.log(`  AntiCheat: ${result.checks.antiCheat ? 'PASS' : 'FAIL'}`);
    console.log(`  Imports:   ${result.checks.imports ? 'PASS' : 'FAIL'}`);
    console.log(`  Signature: ${result.checks.signature ? 'PASS' : 'FAIL'}`);
    console.log(`  Kernel:    ${result.checks.leanKernel}`);
    if (result.checks.statementHash) {
      console.log(`  StmtHash:  ${result.checks.statementHash.slice(0, 16)}...`);
    }
    if (result.warnings.length) {
      for (const w of result.warnings) console.log(`  WARN: ${w}`);
    }
    if (result.errors.length) {
      for (const e of result.errors) console.error(`  FAIL: ${e}`);
    }
  }
  process.exit(result.ok ? 0 : 1);
}
