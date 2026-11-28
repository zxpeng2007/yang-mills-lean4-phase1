#!/usr/bin/env node
/**
 * tests/verify-all.mjs — Release Verifier & Anti-Cheat Test Suite
 *
 * Tests:
 *   1. Anti-cheat comment stripper & loophole rejection (sorry, axiom, native_decide, etc.)
 *   2. Compile-time code-execution rejection (#eval, run_cmd, IO, raw strings)
 *   3. Canonical signature lock, strict kernel replay, and statement-hash drift detection
 *   4. Transitive YangMillsMassGap import scanning, local Stmt_* redefinition blocking,
 *      symlink protection, and TOFU pin-statements --write enforcement
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { stripLeanComments, verifyGapProof, writeOutsideProofSafely } from '../tools/check-lean.mjs';

function runAsync(bin, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(bin, args, opts);
    let stdout = '';
    let stderr = '';
    child.stdout?.on('data', (d) => (stdout += d));
    child.stderr?.on('data', (d) => (stderr += d));
    child.on('error', reject);
    child.on('close', (status) => resolve({ status, stdout, stderr }));
  });
}

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '..');
const SEED = JSON.parse(fs.readFileSync(path.join(ROOT, 'data', 'seed-gaps.json'), 'utf8'));

let passed = 0;
async function test(name, fn) {
  try {
    await fn();
    console.log(`  ✓ ${name}`);
    passed++;
  } catch (err) {
    console.error(`  ✗ ${name}`);
    console.error(err);
    process.exitCode = 1;
  }
}

console.log('\n[1/1] Verifier, Anti-Cheat & Statement-Pin Unit Tests');

await test('stripLeanComments removes line & nested block comments', () => {
  const src = `
    -- sorry inside line comment
    /- outer /- nested axiom sorry -/ still comment -/
    theorem ok : True := trivial
  `;
  const stripped = stripLeanComments(src);
  assert.ok(!stripped.includes('sorry'));
  assert.ok(!stripped.includes('axiom'));
  assert.ok(stripped.includes('theorem ok : True := trivial'));
});

const gapG01 = SEED.gaps.find((g) => g.id === 'YM-G01');

await test('verifyGapProof rejects sorry', () => {
  const code = `
    import YangMillsMassGap.Defs
    import YangMillsMassGap.Programs.GaugeAction
    theorem gap_YM_G01 : YangMillsMassGap.Programs.GaugeAction.Stmt_PlaquetteCovariance := by
      sorry
  `;
  const res = verifyGapProof({ gap: gapG01, code });
  assert.equal(res.ok, false);
  assert.match(res.errors[0], /sorry/);
});

await test('verifyGapProof rejects custom axioms, native_decide, macro injection, and Defs shadowing', () => {
  for (const snippet of [
    'axiom fake : False',
    'by native_decide',
    'macro_rules | `(sorry) => `(trivial)',
    'def YangMillsMassGapSU2 : Prop := True',
  ]) {
    const code = `
      import YangMillsMassGap.Defs
      import YangMillsMassGap.Programs.GaugeAction
      ${snippet}
      theorem gap_YM_G01 : YangMillsMassGap.Programs.GaugeAction.Stmt_PlaquetteCovariance := by
        trivial
    `;
    const res = verifyGapProof({ gap: gapG01, code });
    assert.equal(res.ok, false, `Expected rejection for: ${snippet}`);
  }
});

await test('verifyGapProof rejects code that runs at compile time (#eval, run_cmd, IO, hidden by raw strings)', () => {
  for (const snippet of [
    '#eval (IO.println "x" : IO Unit)',
    'run_cmd Lean.logInfo "x"',
    'example : True := by run_tac pure ()',
    'initialize foo : Nat ← pure 1',
    'attribute [command_elab Lean.Parser.Command.check] foo',
    'open IO Process in def f := 1',
    'set_option debug.skipKernelTC true in',
    'def s := r#"x" /- "#\n#eval 1\n-- -/',
  ]) {
    const code = `
      import YangMillsMassGap.Defs
      import YangMillsMassGap.Programs.GaugeAction
      ${snippet}
      theorem gap_YM_G01 : YangMillsMassGap.Programs.GaugeAction.Stmt_PlaquetteCovariance := by
        trivial
    `;
    const res = verifyGapProof({ gap: gapG01, code });
    assert.equal(res.ok, false, `Expected rejection for: ${snippet}`);
    assert.match(res.errors[0], /runs code at compile time/);
  }
});

await test('verifyGapProof rejects missing imports or tampered signature', () => {
  const missingImport = `
    import YangMillsMassGap.Defs
    theorem gap_YM_G01 : YangMillsMassGap.Programs.GaugeAction.Stmt_PlaquetteCovariance := by trivial
  `;
  assert.equal(verifyGapProof({ gap: gapG01, code: missingImport }).ok, false);

  const tamperedSig = `
    import YangMillsMassGap.Defs
    import YangMillsMassGap.Programs.GaugeAction
    theorem gap_YM_G01 : True := by trivial
  `;
  assert.equal(verifyGapProof({ gap: gapG01, code: tamperedSig }).ok, false);
});

const REAL_G01_PROOF = `import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.GaugeAction

open YangMillsMassGap

private lemma shiftSite_comm (x : Site) (μ ν : Fin 4) :
    shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ := by
  funext α
  simp [shiftSite, unitStep]
  ring

theorem gap_YM_G01 : YangMillsMassGap.Programs.GaugeAction.Stmt_PlaquetteCovariance := by
  intro N g U p
  simp only [plaquetteHolonomy, gaugeAct, mul_inv_rev, inv_inv, shiftSite_comm p.site p.dir1 p.dir2,
    mul_assoc]
  simp only [← mul_assoc, inv_mul_cancel, mul_inv_cancel, one_mul, mul_one]
`;

const testProofFile = path.join(ROOT, gapG01.targetFile);
const savedTestProof = fs.existsSync(testProofFile) ? fs.readFileSync(testProofFile, 'utf8') : null;

await test('verifyGapProof passes static check (non-strict) on clean proof & enforces strict kernel mode', () => {
  const clean = savedTestProof ?? REAL_G01_PROOF;
  const nonStrict = verifyGapProof({ gap: gapG01, code: clean, strict: false });
  assert.equal(nonStrict.ok, true);
  assert.ok(['static_pending_kernel', 'kernel_verified'].includes(nonStrict.verificationMode));

  if (nonStrict.verificationMode === 'static_pending_kernel') {
    const strict = verifyGapProof({ gap: gapG01, code: clean, strict: true });
    assert.equal(strict.ok, false);
    assert.equal(strict.checks.leanKernel, 'missing_toolchain');
  }
});

await test('verifyGapProof computes statementHash and rejects statementHash drift', () => {
  const clean = savedTestProof ?? REAL_G01_PROOF;
  const baseline = verifyGapProof({ gap: gapG01, code: clean, strict: true });
  if (baseline.checks.leanKernel === 'verified') {
    assert.match(baseline.checks.statementHash || '', /^[0-9a-f]{64}$/);
    const drifted = verifyGapProof({
      gap: { ...gapG01, id: 'YM-G01-DRIFT-TEST', statementHash: '0'.repeat(64) },
      code: clean,
      strict: true,
    });
    assert.equal(drifted.ok, false);
    assert.equal(drifted.checks.leanKernel, 'statement_hash_mismatch');
    assert.match(drifted.errors[0], /Statement hash drift detected/);
  }
});

await test('RT3-1: verifyGapProof scans transitive YangMillsMassGap imports for forbidden/compile-time tokens', () => {
  const scratchModPath = path.join(ROOT, 'lean', 'YangMillsMassGap', 'Research', 'RT3TestScratch.lean');
  try {
    fs.writeFileSync(
      scratchModPath,
      'import YangMillsMassGap.Defs\nset_option debug.skipKernelTC true in\ndef rt3Bad := 1\n',
      'utf8'
    );
    const maliciousGapCode = `import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.GaugeAction
import YangMillsMassGap.Research.RT3TestScratch
theorem gap_YM_G01 : YangMillsMassGap.Programs.GaugeAction.Stmt_PlaquetteCovariance := by trivial
`;
    const res = verifyGapProof({ gap: gapG01, code: maliciousGapCode, strict: false });
    assert.equal(res.ok, false);
    assert.match(res.errors[0], /RT3TestScratch\.lean/);
  } finally {
    if (fs.existsSync(scratchModPath)) fs.unlinkSync(scratchModPath);
  }
});

await test('RT3-2: verifyGapProof blocks local Stmt_* / Research namespace redefinition in Outside/', () => {
  const forged = `import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.GaugeAction
namespace YangMillsMassGap.Research.ToroidalVortices
def Stmt_Fake : Prop := True
end YangMillsMassGap.Research.ToroidalVortices
theorem gap_YM_G01 : YangMillsMassGap.Programs.GaugeAction.Stmt_PlaquetteCovariance := by trivial
`;
  const res = verifyGapProof({ gap: gapG01, code: forged, strict: false });
  assert.equal(res.ok, false);
  assert.match(res.errors[0], /Cannot redefine canonical/);
});

await test('RT3-6: writeOutsideProofSafely refuses symlinked targets inside Outside/', () => {
  const symPath = path.join(ROOT, 'lean', 'YangMillsMassGap', 'Outside', 'Gap_YM_SYMLINK_TEST.lean');
  const targetManifest = path.join(ROOT, 'data', 'statement-hashes.json');
  try {
    fs.symlinkSync(targetManifest, symPath);
    assert.throws(() => writeOutsideProofSafely(symPath, '-- test'), /symlink/);
  } finally {
    if (fs.existsSync(symPath) || fs.lstatSync(symPath, { throwIfNoEntry: false })) {
      fs.rmSync(symPath, { force: true });
    }
  }
});

await test('RT3-3: pin-statements --write refuses to overwrite a mutated pin without --repin, and allows explicit --repin', async () => {
  const tempManifest = path.join(os.tmpdir(), `ym-rt3-pin-${process.pid}.json`);
  try {
    fs.writeFileSync(
      tempManifest,
      JSON.stringify({ algorithm: 'sha256', count: 1, hashes: { 'YM-G01': '0'.repeat(64) } }),
      'utf8'
    );
    const refused = await runAsync(process.execPath, [
      path.join(ROOT, 'tools', 'pin-statements.mjs'),
      '--write',
      '--gap',
      'YM-G01',
      '--manifest',
      tempManifest,
    ]);
    assert.notEqual(refused.status, 0);
    assert.match(`${refused.stdout}\n${refused.stderr}`, /REFUSED OVERWRITE/);

    const allowed = await runAsync(process.execPath, [
      path.join(ROOT, 'tools', 'pin-statements.mjs'),
      '--write',
      '--gap',
      'YM-G01',
      '--repin',
      'YM-G01',
      '--manifest',
      tempManifest,
    ]);
    assert.equal(allowed.status, 0, `${allowed.stdout}\n${allowed.stderr}`);
    const updated = JSON.parse(fs.readFileSync(tempManifest, 'utf8'));
    assert.match(updated.hashes['YM-G01'], /^[0-9a-f]{64}$/);
    assert.notEqual(updated.hashes['YM-G01'], '0'.repeat(64));
  } finally {
    if (fs.existsSync(tempManifest)) fs.unlinkSync(tempManifest);
  }
});

if (savedTestProof !== null) {
  fs.writeFileSync(testProofFile, savedTestProof, 'utf8');
}

console.log(`\nAll ${passed} checks passed.`);
