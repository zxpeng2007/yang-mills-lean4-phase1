#!/usr/bin/env node
/**
 * tools/pin-statements.mjs — Cryptographic Statement-Hash Manifest Tool (RT2-1, RT3-3..RT3-8)
 *
 * Computes or verifies SHA-256 hashes over the transitive kernel-replayed
 * YangMillsMassGap* statement payload emitted by lean/CheckLemma.lean.
 *
 * Security invariants:
 *   - Runs CheckLemma inside check-lean's sandboxed `runLean` helper.
 *   - Fail-closed if data/statement-hashes.json is missing (for --verify) or malformed/symlinked.
 *   - --write is non-destructive (TOFU-protected): refuses to overwrite any existing pin
 *     unless --repin <GAP_ID> or --repin-all is explicitly passed.
 *
 * Usage:
 *   node tools/pin-statements.mjs --write [--repin <GAP_ID> | --repin-all] [--gap <GAP_ID>] [--jobs <N>] [--manifest <path>]
 *   node tools/pin-statements.mjs --verify [--gap <GAP_ID>] [--jobs <N>] [--manifest <path>]
 */

import { spawn } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { findLakeBinary, runLean } from './check-lean.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const ROOT = path.resolve(__dirname, '..');
const LEAN_DIR = path.join(ROOT, 'lean');
const STATE_PATH = path.join(ROOT, 'data', 'state.json');
const SEED_PATH = path.join(ROOT, 'data', 'seed-gaps.json');
const DEFAULT_MANIFEST_PATH = path.join(ROOT, 'data', 'statement-hashes.json');

function runSandboxedCheckLemma(lakeBin, gap) {
  const res = runLean(
    lakeBin,
    ['env', 'lean', '--run', 'CheckLemma.lean', gap.module, gap.theoremName, gap.expectedConst],
    { cwd: LEAN_DIR, encoding: 'utf8', timeout: 180_000 }
  );
  const out = `${res.stdout || ''}\n${res.stderr || ''}`.trim();
  if (res.status !== 0 || !out.includes('PASS:') || !out.includes('REPLAY: verified')) {
    throw new Error(`CheckLemma/replay failed for ${gap.id} (${gap.module}):\n${out}`);
  }
  const m = out.match(/<<<STMT_PAYLOAD_BEGIN>>>\r?\n([\s\S]*?)\r?\n<<<STMT_PAYLOAD_END>>>/);
  if (!m) {
    throw new Error(`Missing STMT_PAYLOAD block in CheckLemma output for ${gap.id}.`);
  }
  return crypto.createHash('sha256').update(m[1], 'utf8').digest('hex');
}

function runComputeOneChild(gapId) {
  return new Promise((resolve, reject) => {
    const child = spawn(process.execPath, [__filename, '--compute-one', gapId], {
      cwd: ROOT,
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    let stdout = '';
    let stderr = '';
    child.stdout.on('data', (d) => { stdout += d.toString(); });
    child.stderr.on('data', (d) => { stderr += d.toString(); });
    child.on('error', reject);
    child.on('close', (code) => {
      if (code !== 0) {
        return reject(new Error(`Worker for ${gapId} exited ${code}:\n${stderr || stdout}`));
      }
      const m = stdout.match(/^HASH:([^\s:]+):([0-9a-f]{64})$/m);
      if (!m || m[1] !== gapId) {
        return reject(new Error(`Malformed worker output for ${gapId}:\n${stdout}\n${stderr}`));
      }
      resolve(m[2]);
    });
  });
}

async function computeHashes(lakeBin, gaps, jobs) {
  const results = new Map();
  if (jobs <= 1 || gaps.length <= 1) {
    for (const gap of gaps) {
      results.set(gap.id, runSandboxedCheckLemma(lakeBin, gap));
    }
    return results;
  }
  const concurrency = Math.max(1, Math.min(jobs, gaps.length));
  let idx = 0;
  let completed = 0;
  async function worker() {
    while (idx < gaps.length) {
      const gap = gaps[idx++];
      const h = await runComputeOneChild(gap.id);
      results.set(gap.id, h);
      completed++;
      process.stdout.write(`  [${completed}/${gaps.length}] ${gap.id.padEnd(10)} ${h.slice(0, 16)}...\n`);
    }
  }
  await Promise.all(Array.from({ length: concurrency }, () => worker()));
  return results;
}

function readExistingManifest(manifestPath, required) {
  if (!fs.existsSync(manifestPath)) {
    if (required) {
      throw new Error(`Manifest not found: ${manifestPath}`);
    }
    return {};
  }
  if (fs.lstatSync(manifestPath).isSymbolicLink()) {
    throw new Error(`Manifest must not be a symlink: ${manifestPath}`);
  }
  const raw = JSON.parse(fs.readFileSync(manifestPath, 'utf8'));
  if (!raw || typeof raw !== 'object' || typeof raw.hashes !== 'object' || raw.hashes === null) {
    throw new Error(`Malformed manifest JSON in ${manifestPath}`);
  }
  return raw.hashes;
}

const args = process.argv.slice(2);
const mode = args.includes('--verify')
  ? 'verify'
  : args.includes('--write')
  ? 'write'
  : args.includes('--compute-one')
  ? 'compute-one'
  : null;
const repinAll = args.includes('--repin-all');
const repinSet = new Set();
const gapFilter = new Set();
let manifestPath = DEFAULT_MANIFEST_PATH;
let jobs = 1;
let computeOneId = null;

for (let i = 0; i < args.length; i++) {
  if (args[i] === '--repin' && args[i + 1]) {
    repinSet.add(args[++i]);
  } else if (args[i] === '--gap' && args[i + 1]) {
    gapFilter.add(args[++i]);
  } else if (args[i] === '--manifest' && args[i + 1]) {
    manifestPath = path.resolve(args[++i]);
  } else if (args[i] === '--jobs' && args[i + 1]) {
    jobs = Math.max(1, parseInt(args[++i], 10) || 1);
  } else if (args[i] === '--compute-one' && args[i + 1]) {
    computeOneId = args[++i];
  }
}

if (!mode) {
  console.error('Usage: node tools/pin-statements.mjs <--write [--repin <ID> | --repin-all] | --verify> [--gap <ID>] [--jobs <N>] [--manifest <path>]');
  process.exit(2);
}

const sourcePath = fs.existsSync(STATE_PATH) ? STATE_PATH : SEED_PATH;
const state = JSON.parse(fs.readFileSync(sourcePath, 'utf8'));
const allVerifiedGaps = state.gaps
  .filter((g) => g.status === 'verified')
  .sort((a, b) => a.id.localeCompare(b.id));

const lakeBin = findLakeBinary();
if (!lakeBin) {
  console.error('Error: Could not locate lake binary.');
  process.exit(2);
}

if (mode === 'compute-one') {
  const gap = allVerifiedGaps.find((g) => g.id === computeOneId);
  if (!gap) {
    console.error(`Error: Requested --compute-one ${computeOneId} is not a verified gap in state.json.`);
    process.exit(2);
  }
  const actual = runSandboxedCheckLemma(lakeBin, gap);
  console.log(`HASH:${gap.id}:${actual}`);
  process.exit(0);
}

let verifiedGaps = allVerifiedGaps;
if (gapFilter.size > 0) {
  const verifiedIds = new Set(allVerifiedGaps.map((g) => g.id));
  for (const id of gapFilter) {
    if (!verifiedIds.has(id)) {
      console.error(`Error: Requested --gap ${id} is not a verified gap in state.json.`);
      process.exit(2);
    }
  }
  verifiedGaps = allVerifiedGaps.filter((g) => gapFilter.has(g.id));
}

if (mode === 'write') {
  const existingHashes = readExistingManifest(manifestPath, false);
  const hashes = { ...existingHashes };
  let driftErrors = 0;

  const computed = await computeHashes(lakeBin, verifiedGaps, jobs);

  for (const gap of verifiedGaps) {
    const actual = computed.get(gap.id);
    const prev = existingHashes[gap.id];
    if (prev && prev !== actual && !repinAll && !repinSet.has(gap.id)) {
      console.error(`REFUSED OVERWRITE: ${gap.id} changed from ${prev} to ${actual} (pass --repin ${gap.id} to authorize).`);
      driftErrors++;
      continue;
    }
    hashes[gap.id] = actual;
    const tag = prev === actual ? 'UNCHANGED' : prev ? 'REPINNED ' : 'PINNED   ';
    console.log(`${tag} ${gap.id.padEnd(10)} ${actual.slice(0, 16)}...`);
  }

  if (driftErrors > 0) {
    console.error(`\nAborted: ${driftErrors} existing statement pin(s) drifted without explicit --repin.`);
    process.exit(1);
  }

  const orderedHashes = Object.fromEntries(
    Object.keys(hashes).sort((a, b) => a.localeCompare(b)).map((k) => [k, hashes[k]])
  );
  const manifest = {
    algorithm: 'sha256',
    generatedAt: new Date().toISOString(),
    count: Object.keys(orderedHashes).length,
    hashes: orderedHashes,
  };
  const tmp = `${manifestPath}.tmp.${process.pid}`;
  fs.writeFileSync(tmp, JSON.stringify(manifest, null, 2) + '\n', 'utf8');
  fs.renameSync(tmp, manifestPath);
  console.log(`\nWrote ${manifest.count} statement hashes to ${path.relative(ROOT, manifestPath)}.`);
} else {
  const expectedHashes = readExistingManifest(manifestPath, true);
  let mismatches = 0;
  let checked = 0;

  const presentGaps = [];
  for (const gap of verifiedGaps) {
    if (!expectedHashes[gap.id]) {
      console.error(`MISSING: ${gap.id} is verified in state.json but absent from manifest.`);
      mismatches++;
    } else {
      presentGaps.push(gap);
    }
  }

  const computed = await computeHashes(lakeBin, presentGaps, jobs);
  for (const gap of presentGaps) {
    const pinned = expectedHashes[gap.id];
    const actual = computed.get(gap.id);
    checked++;
    if (actual !== pinned) {
      console.error(`DRIFT: ${gap.id} expected ${pinned}, got ${actual}`);
      mismatches++;
    }
  }
  if (mismatches > 0) {
    console.error(`\nStatement hash verification FAILED (${mismatches} issue(s)).`);
    process.exit(1);
  }
  console.log(`Verified ${checked} statement hashes cleanly with 0 drift.`);
}
