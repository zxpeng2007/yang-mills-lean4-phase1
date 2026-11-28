import YangMillsMassGap.Defs
import YangMillsMassGap.Research.BalabanSmallField
import YangMillsMassGap.Research.BalabanBlockSpin
import YangMillsMassGap.Research.LatticeSchwingerDyson
import YangMillsMassGap.Research.LoopEquations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Sqrt

/-!
# Balaban Quantitative 4th-Order BCH Plaquette Expansion & Non-Abelian Vertices (`YM-W615`)

This module extends `YangMillsMassGap.Research.BalabanBlockSpin` (`YM-RG06`) from 2nd order
(`O(δ³)`) to full 3rd and 4th order (`O(δ⁴)` and `O(δ⁵)`) in Frobenius norm, isolating the
exact non-Abelian cubic 3-gluon (`V₃`) and quartic 4-gluon (`V₄`) commutator vertices in the
Wilson plaquette action density:

1. **Order-3 and Order-4 Matrix Exponential Taylor & Lipschitz Bounds**:
   - Unified `m`-th order Frobenius remainder bound `‖exp(X) - ∑_{n<m} X^n/n!‖_F ≤ (2 / m!) ‖X‖_F^m`
     for all `‖X‖_F ≤ 2` and `m ≥ 4`, yielding sharp `(1 / 12) ‖X‖_F⁴` (order 3) and
     `(1 / 60) ‖X‖_F⁵` (order 4) bounds, in particular for `‖X‖_F ≤ δ ≤ 1 / 4`.
   - Quantitative Frobenius Lipschitz bound `‖exp(X) - exp(Y)‖_F ≤ 8 ‖X - Y‖_F` on the ball
     `‖X‖_F, ‖Y‖_F ≤ 2`.

2. **Quantitative 2-Factor 3rd- and 4th-Order Baker–Campbell–Hausdorff Bounds**:
   - Exact Dynkin BCH Lie terms `Z₁ = X + Y`, `Z₂ = (1/2)[X, Y]`,
     `Z₃ = (1/12)[X - Y, [X, Y]]`, `Z₄ = -(1/24)[Y, [X, [X, Y]]]`.
   - Exact noncommutative polynomial matching of `expPolyTrunc4(Z₁, Z₂, Z₃, Z₄)` against the
     degree-`≤ 4` truncation of `exp(X) exp(Y)`.
   - Quantitative `O((‖X‖_F + ‖Y‖_F)⁴)` and `O((‖X‖_F + ‖Y‖_F)⁵)` bounds in both truncated
     polynomial and Lie-exponential (`exp(Z₁ + Z₂ + Z₃ + Z₄)`) forms for `‖X‖_F + ‖Y‖_F ≤ 5 / 4`.

3. **4-Link Plaquette Holonomy & Wilson Density 4th-Order Expansion**:
   - Composing 2-factor 4th-order BCH twice on `plaquetteHolonomy` yields explicit `su(N)`
     curvature layers `F₁, F₂, F₃, F₄` with `‖U_p - exp(F₁ + F₂ + F₃ + F₄)‖_F ≤ 4096 δ⁵`
     and `‖U_p - expPolyTrunc4(F₁, F₂, F₃, F₄)‖_F ≤ 8192 δ⁵` for `0 ≤ δ ≤ 1 / 4`.
   - Exact anti-Hermitian trace cancellations eliminate `Tr(Z₁)`, `Tr(Z₂)`, `Tr(Z₃)`, `Tr(Z₄)`,
     `Re Tr(Z₁³)`, and `Re Tr(Z₁² Z₂)`, isolating the exact cubic 3-gluon vertex
     `V₃ = (1 / N) ⟨F₁, F₂⟩_F` and quartic 4-gluon vertex
     `V₄ = (1 / (2 N)) ‖F₂‖_F² + (1 / N) ⟨F₁, F₃⟩_F - (1 / (24 N)) ‖F₁²‖_F²`
     in `wilsonPlaquetteDensity` up to `8192 δ⁵` (and `V₂ + V₃` up to `2048 δ⁴`).

4. **Vertex Structure & Non-Vacuity**:
   - Exact coupling-order homogeneity (`ε²`, `ε³`, `ε⁴`), Abelian vanishing of commutator
     vertices, constant-field Yang–Mills commutator law `V₄(X, Y, X, Y) = (1/(2N)) ‖[X, Y]‖_F²`,
     and explicit `SU(2)` non-vanishing witnesses `V₃(T₁, T₂, -T₃, 0) = 1 / 8` and
     `V₄(T₁, T₂, T₁, T₂) = 1 / 8`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap Filter Topology
open YangMillsMassGap.Research.BalabanBlockSpin

namespace YangMillsMassGap.Research.BalabanBCHFourthOrder

/-! ## Part 1: Lie Bracket, Frobenius Inner Product & `su(N)` Trace Cancellations -/

/-- Matrix Lie commutator `[X, Y] = X Y - Y X` on `M_N(ℂ)`. -/
def lieBracket {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  X * Y - Y * X

/-- Real Frobenius (Hilbert–Schmidt) inner product `⟨X, Y⟩_F = Re Tr(X† Y)` on `M_N(ℂ)`. -/
def frobInner {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Matrix.trace (star X * Y)).re

/-- Exponential gauge configuration `l ↦ exp(A l) ∈ SU(N)` from a Lie-algebra link field. -/
def expLinkConfig {N : ℕ} (A : Link → Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ l, LoopEquations.IsInsuN (A l)) : GaugeConfig N :=
  fun l => LatticeSchwingerDyson.expSU (A l) (hA l) 1

lemma frobNorm_lieBracket_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (lieBracket X Y) ≤ 2 * frobNorm X * frobNorm Y := by
  unfold lieBracket
  have h1 := frobNorm_sub_le (X * Y) (Y * X)
  have h2 := frobNorm_mul_le X Y
  have h3 := frobNorm_mul_le Y X
  linarith

lemma lieBracket_add_left {N : ℕ} (X₁ X₂ Y : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket (X₁ + X₂) Y = lieBracket X₁ Y + lieBracket X₂ Y := by
  unfold lieBracket
  simp only [add_mul, mul_add]
  abel

lemma lieBracket_add_right {N : ℕ} (X Y₁ Y₂ : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket X (Y₁ + Y₂) = lieBracket X Y₁ + lieBracket X Y₂ := by
  unfold lieBracket
  simp only [add_mul, mul_add]
  abel

lemma lieBracket_sub_left {N : ℕ} (X₁ X₂ Y : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket (X₁ - X₂) Y = lieBracket X₁ Y - lieBracket X₂ Y := by
  unfold lieBracket
  simp only [sub_mul, mul_sub]
  abel

lemma lieBracket_sub_right {N : ℕ} (X Y₁ Y₂ : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket X (Y₁ - Y₂) = lieBracket X Y₁ - lieBracket X Y₂ := by
  unfold lieBracket
  simp only [sub_mul, mul_sub]
  abel

lemma lieBracket_smul_left {N : ℕ} (c : ℂ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket (c • X) Y = c • lieBracket X Y := by
  unfold lieBracket
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma lieBracket_smul_right {N : ℕ} (c : ℂ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket X (c • Y) = c • lieBracket X Y := by
  unfold lieBracket
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma lieBracket_neg_left {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket (-X) Y = -lieBracket X Y := by
  unfold lieBracket
  simp only [neg_mul, mul_neg]
  abel

lemma lieBracket_neg_right {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket X (-Y) = -lieBracket X Y := by
  unfold lieBracket
  simp only [neg_mul, mul_neg]
  abel

lemma lieBracket_self {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket X X = 0 := by
  unfold lieBracket
  exact sub_self _

lemma lieBracket_zero_left {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket 0 Y = 0 := by
  simp [lieBracket]

lemma lieBracket_zero_right {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket X 0 = 0 := by
  simp [lieBracket]

lemma isInsuN_add {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (X + Y) := by
  refine ⟨?_, ?_⟩
  · rw [star_add, hX.1, hY.1]; abel
  · rw [Matrix.trace_add, hX.2, hY.2, add_zero]

lemma isInsuN_neg {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) : LoopEquations.IsInsuN (-X) := by
  refine ⟨?_, ?_⟩
  · rw [star_neg, hX.1]
  · rw [Matrix.trace_neg, hX.2, neg_zero]

lemma isInsuN_sub {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (X - Y) := by
  rw [sub_eq_add_neg]
  exact isInsuN_add hX (isInsuN_neg hY)

lemma isInsuN_real_smul {N : ℕ} (r : ℝ) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) : LoopEquations.IsInsuN ((r : ℂ) • X) := by
  refine ⟨?_, ?_⟩
  · rw [star_smul, Complex.star_def, Complex.conj_ofReal, hX.1, smul_neg]
  · rw [Matrix.trace_smul, hX.2, smul_zero]

lemma isInsuN_lieBracket {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (lieBracket X Y) := by
  refine ⟨?_, ?_⟩
  · unfold lieBracket
    rw [star_sub, star_mul, star_mul, hX.1, hY.1]
    simp only [neg_mul, mul_neg, neg_neg]
    abel
  · unfold lieBracket
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

lemma frobInner_self {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    frobInner X X = BalabanSmallField.frobNormSq X := by
  unfold frobInner
  rw [BalabanSmallField.frobNormSq_eq_re_trace_mul_star, Matrix.trace_mul_comm]

lemma frobInner_smul_left {N : ℕ} (r : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((r : ℂ) • X) Y = r * frobInner X Y := by
  unfold frobInner
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul]

lemma frobInner_smul_right {N : ℕ} (r : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner X ((r : ℂ) • Y) = r * frobInner X Y := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma frobInner_zero_left {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (0 : Matrix (Fin N) (Fin N) ℂ) Y = 0 := by
  simp [frobInner]

lemma frobInner_zero_right {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    frobInner X (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  simp [frobInner]

lemma frobNormSq_real_smul {N : ℕ} (r : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) :
    BalabanSmallField.frobNormSq ((r : ℂ) • X) = r ^ 2 * BalabanSmallField.frobNormSq X := by
  rw [← frobNorm_sq, frobNorm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
    frobNorm_sq]

lemma abs_frobInner_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    |frobInner X Y| ≤ frobNorm X * frobNorm Y := by
  unfold frobInner
  calc |(Matrix.trace (star X * Y)).re|
      ≤ ‖Matrix.trace (star X * Y)‖ := Complex.abs_re_le_norm _
    _ ≤ frobNorm (star X) * frobNorm Y := norm_trace_mul_le_frobNorm_mul (star X) Y
    _ = frobNorm X * frobNorm Y := by rw [frobNorm_star]

lemma re_trace_star {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace (star M)).re = (Matrix.trace M).re := by
  have h : Matrix.trace (star M) = star (Matrix.trace M) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

lemma re_trace_of_isAntiHerm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : star M = -M) :
    (Matrix.trace M).re = 0 := by
  have h1 : (Matrix.trace (star M)).re = (Matrix.trace M).re := re_trace_star M
  rw [hM, Matrix.trace_neg, Complex.neg_re] at h1
  linarith

lemma re_trace_mul_eq_neg_frobInner {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : star X = -X) :
    (Matrix.trace (X * Y)).re = -frobInner X Y := by
  unfold frobInner
  rw [hX, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg]

lemma re_trace_sq_eq_neg_frobNormSq {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : star X = -X) :
    (Matrix.trace (X * X)).re = -BalabanSmallField.frobNormSq X := by
  rw [BalabanSmallField.frobNormSq_eq_re_trace_mul_star, hX, Matrix.mul_neg,
    Matrix.trace_neg, Complex.neg_re, neg_neg]

lemma re_trace_cube_eq_zero {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : star X = -X) :
    (Matrix.trace (X * X * X)).re = 0 := by
  refine re_trace_of_isAntiHerm ?_
  rw [star_mul, star_mul, hX]
  simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]

lemma re_trace_sq_mul_eq_zero {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : star X = -X) (hY : star Y = -Y) :
    (Matrix.trace (X * X * Y)).re = 0 := by
  have h1 : (Matrix.trace (star (X * X * Y))).re = (Matrix.trace (X * X * Y)).re :=
    re_trace_star _
  have hstar : star (X * X * Y) = -(Y * (X * X)) := by
    rw [star_mul, star_mul, hX, hY]
    simp only [neg_mul, mul_neg, neg_neg]
  rw [hstar, Matrix.trace_neg, Complex.neg_re, Matrix.trace_mul_comm] at h1
  linarith

lemma re_trace_fourth_eq_frobNormSq_sq {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : star X = -X) :
    (Matrix.trace (X * X * X * X)).re = BalabanSmallField.frobNormSq (X * X) := by
  have hstar : star (X * X) = X * X := by
    rw [star_mul, hX, neg_mul, mul_neg, neg_neg]
  rw [BalabanSmallField.frobNormSq_eq_re_trace_mul_star, hstar, Matrix.mul_assoc]

/-! ## Part 2: Order-3 & Order-4 Matrix Exponential Taylor Bounds & Lipschitz Estimate -/

/-- Order-3 matrix exponential Taylor polynomial `1 + X + (1/2) X² + (1/6) X³`. -/
def expPoly3 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + X + (1 / 2 : ℂ) • (X * X) + (1 / 6 : ℂ) • (X * X * X)

/-- Order-4 matrix exponential Taylor polynomial `1 + X + (1/2) X² + (1/6) X³ + (1/24) X⁴`. -/
def expPoly4 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + X + (1 / 2 : ℂ) • (X * X) + (1 / 6 : ℂ) • (X * X * X) + (1 / 24 : ℂ) • (X * X * X * X)

lemma factorial_add_ge_mul_pow4 {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    m.factorial * 4 ^ k ≤ (k + m).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1 + m).factorial = (k + 1 + m) * (k + m).factorial := by
      have heq : k + 1 + m = (k + m) + 1 := by omega
      rw [heq, Nat.factorial_succ]
    have h4 : 4 ≤ k + 1 + m := by omega
    calc m.factorial * 4 ^ (k + 1)
        = 4 * (m.factorial * 4 ^ k) := by ring
      _ ≤ (k + 1 + m) * (k + m).factorial := Nat.mul_le_mul h4 ih
      _ = (k + 1 + m).factorial := hstep.symm

lemma geom_half_sum_le' (m : ℕ) : ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have hrew : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m := by ring
  linarith

/-- Unified `m`-th order matrix exponential Frobenius remainder bound on the ball `‖X‖_F ≤ 2`:
    for every `m ≥ 3` and `‖X‖_F ≤ 2`,
    `‖exp(X) - ∑_{n < m} (1 / n!) X^n‖_F ≤ (2 / m!) ‖X‖_F^m`. -/
theorem frobNorm_exp_sub_sum_le {N : ℕ} (m : ℕ) (hm : 3 ≤ m)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : frobNorm X ≤ 2) :
    frobNorm (NormedSpace.exp X - ∑ n ∈ Finset.range m, ((n.factorial : ℂ)⁻¹) • X ^ n) ≤
      ((2 : ℝ) / (m.factorial : ℝ)) * frobNorm X ^ m := by
  set P : Matrix (Fin N) (Fin N) ℂ := ∑ n ∈ Finset.range m, ((n.factorial : ℂ)⁻¹) • X ^ n
  set S : ℕ → Matrix (Fin N) (Fin N) ℂ :=
    fun M => ∑ n ∈ Finset.range M, ((n.factorial : ℂ)⁻¹) • X ^ n
  have htend : Tendsto (fun M => frobNorm (S M - P)) atTop
      (nhds (frobNorm (NormedSpace.exp X - P))) := by
    have hsub : Tendsto (fun M => S M - P) atTop (nhds (NormedSpace.exp X - P)) :=
      (BalabanBlockSpin.tendsto_partialSum_exp X).sub tendsto_const_nhds
    exact BalabanBlockSpin.continuous_frobNorm.continuousAt.tendsto.comp hsub
  refine le_of_tendsto htend (eventually_atTop.mpr ⟨m, fun M hM => ?_⟩)
  have hdiff : S M - P = ∑ n ∈ Finset.Ico m M, ((n.factorial : ℂ)⁻¹) • X ^ n := by
    have hdecomp := Finset.sum_range_add_sum_Ico
      (f := fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) hM
    dsimp only [S, P]
    rw [← hdecomp]
    abel
  rw [hdiff]
  have h1 : frobNorm (∑ n ∈ Finset.Ico m M, ((n.factorial : ℂ)⁻¹) • X ^ n) ≤
      ∑ n ∈ Finset.Ico m M, ((n.factorial : ℝ)⁻¹) * frobNorm X ^ n := by
    refine le_trans (BalabanBlockSpin.frobNorm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ico.mp hn).1
      omega
    rw [BalabanBlockSpin.frobNorm_smul]
    have hnorm : ‖((n.factorial : ℂ)⁻¹)‖ = (n.factorial : ℝ)⁻¹ := by simp
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (frobNorm_pow_le X n hn1) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h2 : ∑ n ∈ Finset.Ico m M, ((n.factorial : ℝ)⁻¹) * frobNorm X ^ n =
      ∑ k ∈ Finset.range (M - m), (((k + m).factorial : ℝ)⁻¹) * frobNorm X ^ (k + m) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm]
  have h3 : ∑ k ∈ Finset.range (M - m), (((k + m).factorial : ℝ)⁻¹) * frobNorm X ^ (k + m) ≤
      frobNorm X ^ m * (((m.factorial : ℝ)⁻¹) * ∑ k ∈ Finset.range (M - m), (1 / 2 : ℝ) ^ k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpow : frobNorm X ^ (k + m) ≤ frobNorm X ^ m * 2 ^ k := by
      rw [pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNorm_nonneg X) hX k)
        (pow_nonneg (frobNorm_nonneg X) m)
    have hfac : ((m.factorial : ℝ) * 4 ^ k) ≤ ((k + m).factorial : ℝ) := by
      exact_mod_cast factorial_add_ge_mul_pow4 hm k
    have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hpos : (0 : ℝ) < (m.factorial : ℝ) * 4 ^ k := by positivity
    have hinv : (((k + m).factorial : ℝ)⁻¹) ≤ ((m.factorial : ℝ) * 4 ^ k)⁻¹ :=
      inv_anti₀ hpos hfac
    have hinv_mul : ((m.factorial : ℝ) * 4 ^ k)⁻¹ * (frobNorm X ^ m * 2 ^ k) =
        frobNorm X ^ m * ((m.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ k) := by
      have h42 : (2 : ℝ) ^ k / (4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
        rw [← div_pow]; norm_num
      calc ((m.factorial : ℝ) * 4 ^ k)⁻¹ * (frobNorm X ^ m * 2 ^ k)
          = frobNorm X ^ m * ((m.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ k / (4 : ℝ) ^ k)) := by
            rw [mul_inv, div_eq_mul_inv]; ring
        _ = frobNorm X ^ m * ((m.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ k) := by rw [h42]
    calc (((k + m).factorial : ℝ)⁻¹) * frobNorm X ^ (k + m)
        ≤ (((k + m).factorial : ℝ)⁻¹) * (frobNorm X ^ m * 2 ^ k) :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ((m.factorial : ℝ) * 4 ^ k)⁻¹ * (frobNorm X ^ m * 2 ^ k) :=
          mul_le_mul_of_nonneg_right hinv
            (mul_nonneg (pow_nonneg (frobNorm_nonneg X) m) (by positivity))
      _ = frobNorm X ^ m * ((m.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ k) := hinv_mul
  have h4 := geom_half_sum_le' (M - m)
  have hmnn : 0 ≤ frobNorm X ^ m := pow_nonneg (frobNorm_nonneg X) m
  have hfac_inv_nn : 0 ≤ (m.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hstep : frobNorm X ^ m * ((m.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (M - m), (1 / 2 : ℝ) ^ k) ≤
      ((2 : ℝ) / (m.factorial : ℝ)) * frobNorm X ^ m := by
    have hprod : (m.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (M - m), (1 / 2 : ℝ) ^ k ≤
        (m.factorial : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left h4 hfac_inv_nn
    have hmul := mul_le_mul_of_nonneg_left hprod hmnn
    calc frobNorm X ^ m * ((m.factorial : ℝ)⁻¹ * ∑ k ∈ Finset.range (M - m), (1 / 2 : ℝ) ^ k)
        ≤ frobNorm X ^ m * ((m.factorial : ℝ)⁻¹ * 2) := hmul
      _ = ((2 : ℝ) / (m.factorial : ℝ)) * frobNorm X ^ m := by rw [div_eq_mul_inv]; ring
  linarith

lemma sum_range_four_exp {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    ∑ n ∈ Finset.range 4, ((n.factorial : ℂ)⁻¹) • X ^ n = expPoly3 X := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h2 : ((Nat.factorial 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by norm_num [Nat.factorial]
  have h3 : ((Nat.factorial 3 : ℂ)⁻¹) = (1 / 6 : ℂ) := by norm_num [Nat.factorial]
  have hp2 : X ^ 2 = X * X := pow_two X
  have hp3 : X ^ 3 = X * X * X := by rw [pow_succ, pow_two]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Nat.factorial_one, pow_one, h2, h3, hp2, hp3, expPoly3]

lemma sum_range_five_exp {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    ∑ n ∈ Finset.range 5, ((n.factorial : ℂ)⁻¹) • X ^ n = expPoly4 X := by
  rw [Finset.sum_range_succ, sum_range_four_exp]
  have h4 : ((Nat.factorial 4 : ℂ)⁻¹) = (1 / 24 : ℂ) := by norm_num [Nat.factorial]
  have hp4 : X ^ 4 = X * X * X * X := by rw [pow_succ, pow_succ, pow_two]
  simp only [h4, hp4, expPoly3, expPoly4]

/-- **Order-3 Matrix Exponential Remainder Bound**: for `‖X‖_F ≤ 2`,
    `‖exp(X) - (1 + X + (1/2) X² + (1/6) X³)‖_F ≤ (1 / 12) ‖X‖_F⁴`. -/
theorem frobNorm_exp_sub_expPoly3_le {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : frobNorm X ≤ 2) :
    frobNorm (NormedSpace.exp X - expPoly3 X) ≤ (1 / 12 : ℝ) * frobNorm X ^ 4 := by
  have h := frobNorm_exp_sub_sum_le 4 (by omega) X hX
  rw [sum_range_four_exp] at h
  have hfac : ((2 : ℝ) / ((Nat.factorial 4 : ℕ) : ℝ)) = (1 / 12 : ℝ) := by
    norm_num [Nat.factorial]
  rwa [hfac] at h

/-- **Order-4 Matrix Exponential Remainder Bound**: for `‖X‖_F ≤ 2`,
    `‖exp(X) - (1 + X + (1/2) X² + (1/6) X³ + (1/24) X⁴)‖_F ≤ (1 / 60) ‖X‖_F⁵`. -/
theorem frobNorm_exp_sub_expPoly4_le {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : frobNorm X ≤ 2) :
    frobNorm (NormedSpace.exp X - expPoly4 X) ≤ (1 / 60 : ℝ) * frobNorm X ^ 5 := by
  have h := frobNorm_exp_sub_sum_le 5 (by omega) X hX
  rw [sum_range_five_exp] at h
  have hfac : ((2 : ℝ) / ((Nat.factorial 5 : ℕ) : ℝ)) = (1 / 60 : ℝ) := by
    norm_num [Nat.factorial]
  rwa [hfac] at h

/-- First-order bound on `‖exp(X) - 1‖_F` for `‖X‖_F ≤ 2`: `‖exp(X) - 1‖_F ≤ 4 ‖X‖_F`. -/
lemma frobNorm_exp_sub_one_le {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : frobNorm X ≤ 2) :
    frobNorm (NormedSpace.exp X - 1) ≤ 4 * frobNorm X := by
  have hrem := frobNorm_exp_sub_expPoly3_le X hX
  have hsplit : NormedSpace.exp X - 1 =
      (NormedSpace.exp X - expPoly3 X) + X + (1 / 2 : ℂ) • (X * X) +
        (1 / 6 : ℂ) • (X * X * X) := by
    unfold expPoly3; abel
  rw [hsplit]
  have htri : frobNorm ((NormedSpace.exp X - expPoly3 X) + X +
        (1 / 2 : ℂ) • (X * X) + (1 / 6 : ℂ) • (X * X * X)) ≤
      frobNorm (NormedSpace.exp X - expPoly3 X) + frobNorm X +
        frobNorm ((1 / 2 : ℂ) • (X * X)) + frobNorm ((1 / 6 : ℂ) • (X * X * X)) := by
    linarith [frobNorm_add_le ((NormedSpace.exp X - expPoly3 X) + X + (1 / 2 : ℂ) • (X * X))
        ((1 / 6 : ℂ) • (X * X * X)),
      frobNorm_add_le ((NormedSpace.exp X - expPoly3 X) + X) ((1 / 2 : ℂ) • (X * X)),
      frobNorm_add_le (NormedSpace.exp X - expPoly3 X) X]
  have h2 : frobNorm ((1 / 2 : ℂ) • (X * X)) ≤ (1 / 2 : ℝ) * frobNorm X ^ 2 := by
    rw [BalabanBlockSpin.frobNorm_smul]
    have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hn]
    have := frobNorm_mul_le X X
    nlinarith
  have h3 : frobNorm ((1 / 6 : ℂ) • (X * X * X)) ≤ (1 / 6 : ℝ) * frobNorm X ^ 3 := by
    rw [BalabanBlockSpin.frobNorm_smul]
    have hn : ‖(1 / 6 : ℂ)‖ = (1 / 6 : ℝ) := by norm_num
    rw [hn]
    have hmul : frobNorm (X * X * X) ≤ frobNorm X ^ 3 := by
      have ha := frobNorm_mul_le (X * X) X
      have hb := frobNorm_mul_le X X
      nlinarith [frobNorm_nonneg X]
    linarith
  set x := frobNorm X
  have hx0 : 0 ≤ x := frobNorm_nonneg X
  have hx2 : x ^ 2 ≤ 2 * x := by nlinarith
  have hx3 : x ^ 3 ≤ 4 * x := by nlinarith
  have hx4 : x ^ 4 ≤ 8 * x := by nlinarith
  linarith

lemma frobNorm_pow_sub_pow_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (r : ℝ) (hr : 0 ≤ r) (hX : frobNorm X ≤ r) (hY : frobNorm Y ≤ r) :
    ∀ n : ℕ, 1 ≤ n →
      frobNorm (X ^ n - Y ^ n) ≤ (n : ℝ) * r ^ (n - 1) * frobNorm (X - Y)
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
    have hsplit : X ^ (n + 2) - Y ^ (n + 2) =
        X ^ (n + 1) * (X - Y) + (X ^ (n + 1) - Y ^ (n + 1)) * Y := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]
      abel
    rw [hsplit]
    have htri := frobNorm_add_le (X ^ (n + 1) * (X - Y)) ((X ^ (n + 1) - Y ^ (n + 1)) * Y)
    have ht1 : frobNorm (X ^ (n + 1) * (X - Y)) ≤ r ^ (n + 1) * frobNorm (X - Y) := by
      have hp : frobNorm (X ^ (n + 1)) ≤ r ^ (n + 1) :=
        le_trans (frobNorm_pow_le X (n + 1) (Nat.succ_pos n))
          (pow_le_pow_left₀ (frobNorm_nonneg X) hX (n + 1))
      exact le_trans (frobNorm_mul_le _ _)
        (mul_le_mul_of_nonneg_right hp (frobNorm_nonneg _))
    have ht2 : frobNorm ((X ^ (n + 1) - Y ^ (n + 1)) * Y) ≤
        ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) * frobNorm (X - Y) := by
      have ih := frobNorm_pow_sub_pow_le X Y r hr hX hY (n + 1) (Nat.succ_pos n)
      simp only [Nat.add_sub_cancel] at ih
      calc frobNorm ((X ^ (n + 1) - Y ^ (n + 1)) * Y)
          ≤ frobNorm (X ^ (n + 1) - Y ^ (n + 1)) * frobNorm Y := frobNorm_mul_le _ _
        _ ≤ (((n + 1 : ℕ) : ℝ) * r ^ n * frobNorm (X - Y)) * r :=
            mul_le_mul ih hY (frobNorm_nonneg Y)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr n)) (frobNorm_nonneg _))
        _ = ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) * frobNorm (X - Y) := by rw [pow_succ]; ring
    have hcast : ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) * frobNorm (X - Y) =
        r ^ (n + 1) * frobNorm (X - Y) + ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) * frobNorm (X - Y) := by
      push_cast; ring
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    linarith

lemma sum_two_pow_div_factorial_le (M : ℕ) :
    ∑ k ∈ Finset.range M, (2 : ℝ) ^ k / (k.factorial : ℝ) ≤ 8 := by
  by_cases hM : M ≤ 4
  · have hmono : ∑ k ∈ Finset.range M, (2 : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ k ∈ Finset.range 4, (2 : ℝ) ^ k / (k.factorial : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) (fun k _ _ => by positivity)
    have h4 : ∑ k ∈ Finset.range 4, (2 : ℝ) ^ k / (k.factorial : ℝ) ≤ 8 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.factorial]
    linarith
  · have hMlt : 4 < M := lt_of_not_ge hM
    have hsplit := Finset.sum_range_add_sum_Ico
      (f := fun k : ℕ => (2 : ℝ) ^ k / (k.factorial : ℝ)) (le_of_lt hMlt)
    rw [← hsplit]
    have hhead : ∑ k ∈ Finset.range 4, (2 : ℝ) ^ k / (k.factorial : ℝ) = 19 / 3 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.factorial]
    have htail1 : ∑ k ∈ Finset.Ico 4 M, (2 : ℝ) ^ k / (k.factorial : ℝ) =
        ∑ j ∈ Finset.range (M - 4), (2 : ℝ) ^ (j + 4) / ((j + 4).factorial : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm]
    have htail2 : ∑ j ∈ Finset.range (M - 4), (2 : ℝ) ^ (j + 4) / ((j + 4).factorial : ℝ) ≤
        (2 / 3 : ℝ) * ∑ j ∈ Finset.range (M - 4), (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hfac : (24 * 4 ^ j : ℝ) ≤ ((j + 4).factorial : ℝ) := by
        have := factorial_add_ge_mul_pow4 (m := 4) (by omega) j
        have h4f : Nat.factorial 4 = 24 := by decide
        rw [h4f] at this
        exact_mod_cast this
      have hpos : (0 : ℝ) < 24 * 4 ^ j := by positivity
      have hdiv : (2 : ℝ) ^ (j + 4) / ((j + 4).factorial : ℝ) ≤ (2 : ℝ) ^ (j + 4) / (24 * 4 ^ j) :=
        div_le_div_of_nonneg_left (by positivity) hpos hfac
      have hrew : (2 : ℝ) ^ (j + 4) / (24 * 4 ^ j) = (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ j := by
        have h42 : (2 : ℝ) ^ j / (4 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by
          rw [← div_pow]; norm_num
        calc (2 : ℝ) ^ (j + 4) / (24 * 4 ^ j)
            = ((2 : ℝ) ^ 4 / 24) * ((2 : ℝ) ^ j / (4 : ℝ) ^ j) := by rw [pow_add]; ring
          _ = (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ j := by rw [h42]; norm_num
      linarith
    have hgeom := geom_half_sum_le' (M - 4)
    linarith

/-- **Frobenius Lipschitz Estimate for `exp`**: on the ball `‖X‖_F, ‖Y‖_F ≤ 2`,
    `‖exp(X) - exp(Y)‖_F ≤ 8 ‖X - Y‖_F`. -/
theorem frobNorm_exp_sub_exp_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : frobNorm X ≤ 2) (hY : frobNorm Y ≤ 2) :
    frobNorm (NormedSpace.exp X - NormedSpace.exp Y) ≤ 8 * frobNorm (X - Y) := by
  set S : ℕ → Matrix (Fin N) (Fin N) ℂ :=
    fun M => ∑ n ∈ Finset.range M, ((n.factorial : ℂ)⁻¹) • (X ^ n - Y ^ n)
  have hS_eq : ∀ M : ℕ, S M =
      (∑ n ∈ Finset.range M, ((n.factorial : ℂ)⁻¹) • X ^ n) -
      (∑ n ∈ Finset.range M, ((n.factorial : ℂ)⁻¹) • Y ^ n) := by
    intro M
    dsimp only [S]
    simp only [smul_sub, Finset.sum_sub_distrib]
  have htend : Tendsto (fun M => frobNorm (S M)) atTop
      (nhds (frobNorm (NormedSpace.exp X - NormedSpace.exp Y))) := by
    have hsub : Tendsto S atTop (nhds (NormedSpace.exp X - NormedSpace.exp Y)) := by
      have h := (BalabanBlockSpin.tendsto_partialSum_exp X).sub
        (BalabanBlockSpin.tendsto_partialSum_exp Y)
      simpa only [← hS_eq] using h
    exact BalabanBlockSpin.continuous_frobNorm.continuousAt.tendsto.comp hsub
  refine le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun M hM => ?_⟩)
  have h1 : frobNorm (S M) ≤
      (∑ k ∈ Finset.range (M - 1), (2 : ℝ) ^ k / (k.factorial : ℝ)) * frobNorm (X - Y) := by
    have hsplit : S M = ∑ n ∈ Finset.Ico 1 M, ((n.factorial : ℂ)⁻¹) • (X ^ n - Y ^ n) := by
      have hd := Finset.sum_range_add_sum_Ico
        (f := fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (X ^ n - Y ^ n)) hM
      rw [Finset.sum_range_one] at hd
      simp only [pow_zero, sub_self, smul_zero, zero_add] at hd
      exact hd.symm
    rw [hsplit]
    calc frobNorm (∑ n ∈ Finset.Ico 1 M, ((n.factorial : ℂ)⁻¹) • (X ^ n - Y ^ n))
        ≤ ∑ n ∈ Finset.Ico 1 M, frobNorm (((n.factorial : ℂ)⁻¹) • (X ^ n - Y ^ n)) :=
          BalabanBlockSpin.frobNorm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 M,
            ((n.factorial : ℝ)⁻¹ * ((n : ℝ) * (2 : ℝ) ^ (n - 1) * frobNorm (X - Y))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          rw [BalabanBlockSpin.frobNorm_smul]
          have hnorm : ‖((n.factorial : ℂ)⁻¹)‖ = (n.factorial : ℝ)⁻¹ := by simp
          rw [hnorm]
          exact mul_le_mul_of_nonneg_left
            (frobNorm_pow_sub_pow_le X Y 2 (by norm_num) hX hY n hn1)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (∑ k ∈ Finset.range (M - 1), (2 : ℝ) ^ k / (k.factorial : ℝ)) * frobNorm (X - Y) := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hadd : 1 + k = k + 1 := by omega
          rw [hadd, Nat.add_sub_cancel, Nat.factorial_succ]
          push_cast
          have hkp : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hkp]
  have h2 := sum_two_pow_div_factorial_le (M - 1)
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg _))

/-! ## Part 3: Truncated Exponential Polynomials & Generic `O(s⁵)` Approximation -/

/-- Degree-`≤ 3` homogeneous truncation of `exp(Z₁ + Z₂ + Z₃)`. -/
def expPolyTrunc3 {N : ℕ} (Z₁ Z₂ Z₃ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + Z₁ + (Z₂ + (1 / 2 : ℂ) • (Z₁ * Z₁)) +
    (Z₃ + (1 / 2 : ℂ) • (Z₁ * Z₂ + Z₂ * Z₁) + (1 / 6 : ℂ) • (Z₁ * Z₁ * Z₁))

/-- Degree-`≤ 4` homogeneous truncation of `exp(Z₁ + Z₂ + Z₃ + Z₄)`. -/
def expPolyTrunc4 {N : ℕ} (Z₁ Z₂ Z₃ Z₄ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  expPolyTrunc3 Z₁ Z₂ Z₃ +
    (Z₄ + (1 / 2 : ℂ) • (Z₂ * Z₂ + Z₁ * Z₃ + Z₃ * Z₁) +
      (1 / 6 : ℂ) • (Z₁ * Z₁ * Z₂ + Z₁ * Z₂ * Z₁ + Z₂ * Z₁ * Z₁) +
      (1 / 24 : ℂ) • (Z₁ * Z₁ * Z₁ * Z₁))

/-- Exact real trace of `expPolyTrunc3` for `su(N)` curvature layers:
    `Re Tr(expPolyTrunc3 Z₁ Z₂ Z₃) = N - (1/2) ‖Z₁‖_F² - ⟨Z₁, Z₂⟩_F`. -/
theorem re_trace_expPolyTrunc3 {N : ℕ} (Z₁ Z₂ Z₃ : Matrix (Fin N) (Fin N) ℂ)
    (h₁ : LoopEquations.IsInsuN Z₁) (h₂ : LoopEquations.IsInsuN Z₂)
    (h₃ : LoopEquations.IsInsuN Z₃) :
    (Matrix.trace (expPolyTrunc3 Z₁ Z₂ Z₃)).re =
      (N : ℝ) - (1 / 2 : ℝ) * BalabanSmallField.frobNormSq Z₁ - frobInner Z₁ Z₂ := by
  unfold expPolyTrunc3
  simp only [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, Fintype.card_fin,
    h₁.2, h₂.2, h₃.2, add_zero, zero_add, Complex.add_re, Complex.natCast_re, smul_eq_mul]
  have h12 : ((1 / 2 : ℂ) * Matrix.trace (Z₁ * Z₁)).re =
      (1 / 2 : ℝ) * (Matrix.trace (Z₁ * Z₁)).re := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  have h12b : ((1 / 2 : ℂ) * (Matrix.trace (Z₁ * Z₂) + Matrix.trace (Z₂ * Z₁))).re =
      (1 / 2 : ℝ) * ((Matrix.trace (Z₁ * Z₂)).re + (Matrix.trace (Z₂ * Z₁)).re) := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul, Complex.add_re]
  have h16 : ((1 / 6 : ℂ) * Matrix.trace (Z₁ * Z₁ * Z₁)).re =
      (1 / 6 : ℝ) * (Matrix.trace (Z₁ * Z₁ * Z₁)).re := by
    have : (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  rw [h12, h12b, h16, Matrix.trace_mul_comm Z₂ Z₁,
    re_trace_sq_eq_neg_frobNormSq h₁.1,
    re_trace_mul_eq_neg_frobInner h₁.1,
    re_trace_cube_eq_zero h₁.1]
  ring

/-- Exact real trace of `expPolyTrunc4` for `su(N)` curvature layers:
    `Re Tr(expPolyTrunc4 Z₁ Z₂ Z₃ Z₄) = N - (1/2) ‖Z₁‖_F² - ⟨Z₁, Z₂⟩_F
      - (1/2) ‖Z₂‖_F² - ⟨Z₁, Z₃⟩_F + (1/24) ‖Z₁²‖_F²`. -/
theorem re_trace_expPolyTrunc4 {N : ℕ} (Z₁ Z₂ Z₃ Z₄ : Matrix (Fin N) (Fin N) ℂ)
    (h₁ : LoopEquations.IsInsuN Z₁) (h₂ : LoopEquations.IsInsuN Z₂)
    (h₃ : LoopEquations.IsInsuN Z₃) (h₄ : LoopEquations.IsInsuN Z₄) :
    (Matrix.trace (expPolyTrunc4 Z₁ Z₂ Z₃ Z₄)).re =
      (N : ℝ) - (1 / 2 : ℝ) * BalabanSmallField.frobNormSq Z₁
        - frobInner Z₁ Z₂
        - (1 / 2 : ℝ) * BalabanSmallField.frobNormSq Z₂
        - frobInner Z₁ Z₃
        + (1 / 24 : ℝ) * BalabanSmallField.frobNormSq (Z₁ * Z₁) := by
  unfold expPolyTrunc4
  rw [Matrix.trace_add, Complex.add_re, re_trace_expPolyTrunc3 Z₁ Z₂ Z₃ h₁ h₂ h₃]
  simp only [Matrix.trace_add, Matrix.trace_smul, h₄.2, zero_add, Complex.add_re, smul_eq_mul]
  have hhalf : ((1 / 2 : ℂ) * (Matrix.trace (Z₂ * Z₂) + Matrix.trace (Z₁ * Z₃) +
      Matrix.trace (Z₃ * Z₁))).re =
      (1 / 2 : ℝ) * ((Matrix.trace (Z₂ * Z₂)).re + (Matrix.trace (Z₁ * Z₃)).re +
        (Matrix.trace (Z₃ * Z₁)).re) := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re]
  have hsixth : ((1 / 6 : ℂ) * (Matrix.trace (Z₁ * Z₁ * Z₂) + Matrix.trace (Z₁ * Z₂ * Z₁) +
      Matrix.trace (Z₂ * Z₁ * Z₁))).re =
      (1 / 6 : ℝ) * ((Matrix.trace (Z₁ * Z₁ * Z₂)).re + (Matrix.trace (Z₁ * Z₂ * Z₁)).re +
        (Matrix.trace (Z₂ * Z₁ * Z₁)).re) := by
    have : (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re]
  have h24 : ((1 / 24 : ℂ) * Matrix.trace (Z₁ * Z₁ * Z₁ * Z₁)).re =
      (1 / 24 : ℝ) * (Matrix.trace (Z₁ * Z₁ * Z₁ * Z₁)).re := by
    have : (1 / 24 : ℂ) = ((1 / 24 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  have hcyc1 : Matrix.trace (Z₁ * Z₂ * Z₁) = Matrix.trace (Z₁ * Z₁ * Z₂) := by
    rw [Matrix.trace_mul_comm (Z₁ * Z₂) Z₁, Matrix.mul_assoc]
  have hcyc2 : Matrix.trace (Z₂ * Z₁ * Z₁) = Matrix.trace (Z₁ * Z₁ * Z₂) := by
    rw [Matrix.mul_assoc Z₂ Z₁ Z₁, Matrix.trace_mul_comm Z₂ (Z₁ * Z₁)]
  rw [hhalf, hsixth, h24, hcyc1, hcyc2, Matrix.trace_mul_comm Z₃ Z₁,
    re_trace_sq_eq_neg_frobNormSq h₂.1,
    re_trace_mul_eq_neg_frobInner h₁.1,
    re_trace_sq_mul_eq_zero h₁.1 h₂.1,
    re_trace_fourth_eq_frobNormSq_sq h₁.1]
  ring

/-- Reusable degree-4 expansion error lemma: for any 4 matrices `(Z₁, Z₂, Z₃, Z₄)` with
    `‖Z_k‖_F ≤ c_k s^k` (`0 ≤ s ≤ s_max`, `‖Z₁+Z₂+Z₃+Z₄‖_F ≤ 2`), bounds
    `‖exp(Z₁ + Z₂ + Z₃ + Z₄) - expPolyTrunc4(Z₁, Z₂, Z₃, Z₄)‖_F` explicitly by `C * s⁵`. -/
lemma frobNorm_exp_sub_expPolyTrunc4_le {N : ℕ}
    (Z₁ Z₂ Z₃ Z₄ : Matrix (Fin N) (Fin N) ℂ)
    (s s_max c₁ c₂ c₃ c₄ : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ s_max)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hZ₁ : frobNorm Z₁ ≤ c₁ * s) (hZ₂ : frobNorm Z₂ ≤ c₂ * s ^ 2)
    (hZ₃ : frobNorm Z₃ ≤ c₃ * s ^ 3) (hZ₄ : frobNorm Z₄ ≤ c₄ * s ^ 4)
    (hZle2 : (c₁ + c₂ * s_max + c₃ * s_max ^ 2 + c₄ * s_max ^ 3) * s_max ≤ 2) :
    let u := c₂ + c₃ * s_max + c₄ * s_max ^ 2
    let v := c₃ + c₄ * s_max
    let z₃ := c₁ + c₂ * s_max + c₃ * s_max ^ 2
    let z := z₃ + c₄ * s_max ^ 3
    frobNorm (NormedSpace.exp (Z₁ + Z₂ + Z₃ + Z₄) - expPolyTrunc4 Z₁ Z₂ Z₃ Z₄) ≤
      ((1 / 60 : ℝ) * z ^ 5 +
        (1 / 2 : ℝ) * (2 * c₂ * c₃ + c₃ ^ 2 * s_max + 2 * z₃ * c₄ + c₄ ^ 2 * s_max ^ 3) +
        (1 / 6 : ℝ) * (3 * c₁ ^ 2 * v + 3 * c₁ * u ^ 2 + u ^ 3 * s_max) +
        (1 / 24 : ℝ) * ((z ^ 3 + z ^ 2 * c₁ + z * c₁ ^ 2 + c₁ ^ 3) * u)) * s ^ 5 := by
  intro u v z₃ z
  set Z := Z₁ + Z₂ + Z₃ + Z₄
  set Zle₃ := Z₁ + Z₂ + Z₃
  set U := Z₂ + Z₃ + Z₄
  set V := Z₃ + Z₄
  have hsmax0 : 0 ≤ s_max := le_trans hs0 hs
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hz₃0 : 0 ≤ z₃ := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hU : frobNorm U ≤ u * s ^ 2 := by
    have htri := BalabanBlockSpin.frobNorm_add3_le Z₂ Z₃ Z₄
    have h1 : c₃ * s ^ 3 ≤ (c₃ * s_max) * s ^ 2 := by
      calc c₃ * s ^ 3 = c₃ * s ^ 2 * s := by ring
        _ ≤ c₃ * s ^ 2 * s_max := mul_le_mul_of_nonneg_left hs (mul_nonneg hc₃ (sq_nonneg s))
        _ = (c₃ * s_max) * s ^ 2 := by ring
    have h2 : c₄ * s ^ 4 ≤ (c₄ * s_max ^ 2) * s ^ 2 := by
      have hs2 : s ^ 2 ≤ s_max ^ 2 := pow_le_pow_left₀ hs0 hs 2
      calc c₄ * s ^ 4 = c₄ * s ^ 2 * s ^ 2 := by ring
        _ ≤ c₄ * s ^ 2 * s_max ^ 2 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg hc₄ (sq_nonneg s))
        _ = (c₄ * s_max ^ 2) * s ^ 2 := by ring
    have : u * s ^ 2 = c₂ * s ^ 2 + (c₃ * s_max) * s ^ 2 + (c₄ * s_max ^ 2) * s ^ 2 := by
      dsimp only [u]; ring
    linarith
  have hV : frobNorm V ≤ v * s ^ 3 := by
    have htri := frobNorm_add_le Z₃ Z₄
    have h1 : c₄ * s ^ 4 ≤ (c₄ * s_max) * s ^ 3 := by
      calc c₄ * s ^ 4 = c₄ * s ^ 3 * s := by ring
        _ ≤ c₄ * s ^ 3 * s_max :=
          mul_le_mul_of_nonneg_left hs (mul_nonneg hc₄ (pow_nonneg hs0 3))
        _ = (c₄ * s_max) * s ^ 3 := by ring
    have : v * s ^ 3 = c₃ * s ^ 3 + (c₄ * s_max) * s ^ 3 := by dsimp only [v]; ring
    linarith
  have hZle₃ : frobNorm Zle₃ ≤ z₃ * s := by
    have htri := BalabanBlockSpin.frobNorm_add3_le Z₁ Z₂ Z₃
    have h1 : c₂ * s ^ 2 ≤ (c₂ * s_max) * s := by
      calc c₂ * s ^ 2 = c₂ * s * s := by ring
        _ ≤ c₂ * s * s_max := mul_le_mul_of_nonneg_left hs (mul_nonneg hc₂ hs0)
        _ = (c₂ * s_max) * s := by ring
    have h2 : c₃ * s ^ 3 ≤ (c₃ * s_max ^ 2) * s := by
      have hs2 : s ^ 2 ≤ s_max ^ 2 := pow_le_pow_left₀ hs0 hs 2
      calc c₃ * s ^ 3 = c₃ * s * s ^ 2 := by ring
        _ ≤ c₃ * s * s_max ^ 2 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg hc₃ hs0)
        _ = (c₃ * s_max ^ 2) * s := by ring
    have : z₃ * s = c₁ * s + (c₂ * s_max) * s + (c₃ * s_max ^ 2) * s := by dsimp only [z₃]; ring
    linarith
  have hZ : frobNorm Z ≤ z * s := by
    have htri := frobNorm_add_le Zle₃ Z₄
    have h1 : c₄ * s ^ 4 ≤ (c₄ * s_max ^ 3) * s := by
      have hs3 : s ^ 3 ≤ s_max ^ 3 := pow_le_pow_left₀ hs0 hs 3
      calc c₄ * s ^ 4 = c₄ * s * s ^ 3 := by ring
        _ ≤ c₄ * s * s_max ^ 3 := mul_le_mul_of_nonneg_left hs3 (mul_nonneg hc₄ hs0)
        _ = (c₄ * s_max ^ 3) * s := by ring
    have : z * s = z₃ * s + (c₄ * s_max ^ 3) * s := by dsimp only [z]; ring
    linarith
  have hZ2 : frobNorm Z ≤ 2 := by
    have : z * s ≤ z * s_max := mul_le_mul_of_nonneg_left hs hz0
    have hz_eq : z = c₁ + c₂ * s_max + c₃ * s_max ^ 2 + c₄ * s_max ^ 3 := rfl
    linarith
  set R_exp := NormedSpace.exp Z - expPoly4 Z
  set R_2 := Z₂ * Z₃ + Z₃ * Z₂ + Z₃ * Z₃ + Zle₃ * Z₄ + Z₄ * Zle₃ + Z₄ * Z₄
  set R_3 := Z₁ * Z₁ * V + Z₁ * V * Z₁ + V * Z₁ * Z₁ +
      Z₁ * U * U + U * Z₁ * U + U * U * Z₁ + U * U * U
  set R_4 := Z * Z * Z * U + Z * Z * U * Z₁ + Z * U * Z₁ * Z₁ + U * Z₁ * Z₁ * Z₁
  have hsplit : NormedSpace.exp Z - expPolyTrunc4 Z₁ Z₂ Z₃ Z₄ =
      R_exp + (1 / 2 : ℂ) • R_2 + (1 / 6 : ℂ) • R_3 + (1 / 24 : ℂ) • R_4 := by
    have hR2 : Z * Z - (Z₁ * Z₁ + (Z₁ * Z₂ + Z₂ * Z₁) + (Z₂ * Z₂ + Z₁ * Z₃ + Z₃ * Z₁)) = R_2 := by
      dsimp only [Z, Zle₃, R_2]
      simp only [mul_add, add_mul]
      abel
    have hR3 : Z * Z * Z - (Z₁ * Z₁ * Z₁ + (Z₁ * Z₁ * Z₂ + Z₁ * Z₂ * Z₁ + Z₂ * Z₁ * Z₁)) = R_3 := by
      have hZU : Z = Z₁ + U := by dsimp only [Z, U]; abel
      have hUV : U = Z₂ + V := by dsimp only [U, V]; abel
      rw [hZU]
      have hstep : (Z₁ + U) * (Z₁ + U) * (Z₁ + U) =
          Z₁ * Z₁ * Z₁ + (Z₁ * Z₁ * U + Z₁ * U * Z₁ + U * Z₁ * Z₁) +
          (Z₁ * U * U + U * Z₁ * U + U * U * Z₁ + U * U * U) := by
        simp only [mul_add, add_mul]; abel
      rw [hstep]
      have hmid : Z₁ * Z₁ * U + Z₁ * U * Z₁ + U * Z₁ * Z₁ =
          (Z₁ * Z₁ * Z₂ + Z₁ * Z₂ * Z₁ + Z₂ * Z₁ * Z₁) +
          (Z₁ * Z₁ * V + Z₁ * V * Z₁ + V * Z₁ * Z₁) := by
        rw [hUV]; simp only [mul_add, add_mul]; abel
      rw [hmid]
      dsimp only [R_3]; abel
    have hR4 : Z * Z * Z * Z - Z₁ * Z₁ * Z₁ * Z₁ = R_4 := by
      have hUeq : U = Z - Z₁ := by dsimp only [Z, U]; abel
      dsimp only [R_4]
      rw [hUeq]
      simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      abel
    have hexpZ : NormedSpace.exp Z = expPoly4 Z + R_exp := by simp [R_exp]
    rw [hexpZ]
    unfold expPoly4 expPolyTrunc4 expPolyTrunc3
    have hZsum : Z = Z₁ + Z₂ + Z₃ + Z₄ := rfl
    have h2 : (1 / 2 : ℂ) • (Z * Z) =
        (1 / 2 : ℂ) • (Z₁ * Z₁) + (1 / 2 : ℂ) • (Z₁ * Z₂ + Z₂ * Z₁) +
        (1 / 2 : ℂ) • (Z₂ * Z₂ + Z₁ * Z₃ + Z₃ * Z₁) + (1 / 2 : ℂ) • R_2 := by
      rw [← hR2]; simp only [smul_sub, smul_add]; abel
    have h3 : (1 / 6 : ℂ) • (Z * Z * Z) =
        (1 / 6 : ℂ) • (Z₁ * Z₁ * Z₁) +
        (1 / 6 : ℂ) • (Z₁ * Z₁ * Z₂ + Z₁ * Z₂ * Z₁ + Z₂ * Z₁ * Z₁) +
        (1 / 6 : ℂ) • R_3 := by
      rw [← hR3]; simp only [smul_sub, smul_add]; abel
    have h4 : (1 / 24 : ℂ) • (Z * Z * Z * Z) =
        (1 / 24 : ℂ) • (Z₁ * Z₁ * Z₁ * Z₁) + (1 / 24 : ℂ) • R_4 := by
      rw [← hR4]; simp only [smul_sub]; abel
    rw [h2, h3, h4, hZsum]
    abel
  rw [hsplit]
  have hb_exp : frobNorm R_exp ≤ (1 / 60 : ℝ) * z ^ 5 * s ^ 5 := by
    have h1 := frobNorm_exp_sub_expPoly4_le Z hZ2
    have h2 : frobNorm Z ^ 5 ≤ (z * s) ^ 5 := pow_le_pow_left₀ (frobNorm_nonneg Z) hZ 5
    have h3 : (z * s) ^ 5 = z ^ 5 * s ^ 5 := mul_pow z s 5
    linarith
  have hb_R2 : frobNorm R_2 ≤
      (2 * c₂ * c₃ + c₃ ^ 2 * s_max + 2 * z₃ * c₄ + c₄ ^ 2 * s_max ^ 3) * s ^ 5 := by
    have htri := BalabanBlockSpin.frobNorm_add6_le
      (Z₂ * Z₃) (Z₃ * Z₂) (Z₃ * Z₃) (Zle₃ * Z₄) (Z₄ * Zle₃) (Z₄ * Z₄)
    have ht1 : frobNorm (Z₂ * Z₃) ≤ c₂ * c₃ * s ^ 5 := by
      calc frobNorm (Z₂ * Z₃) ≤ frobNorm Z₂ * frobNorm Z₃ := frobNorm_mul_le _ _
        _ ≤ (c₂ * s ^ 2) * (c₃ * s ^ 3) := mul_le_mul hZ₂ hZ₃ (frobNorm_nonneg _) (by positivity)
        _ = c₂ * c₃ * s ^ 5 := by ring
    have ht2 : frobNorm (Z₃ * Z₂) ≤ c₂ * c₃ * s ^ 5 := by
      calc frobNorm (Z₃ * Z₂) ≤ frobNorm Z₃ * frobNorm Z₂ := frobNorm_mul_le _ _
        _ ≤ (c₃ * s ^ 3) * (c₂ * s ^ 2) := mul_le_mul hZ₃ hZ₂ (frobNorm_nonneg _) (by positivity)
        _ = c₂ * c₃ * s ^ 5 := by ring
    have ht3 : frobNorm (Z₃ * Z₃) ≤ c₃ ^ 2 * s_max * s ^ 5 := by
      calc frobNorm (Z₃ * Z₃) ≤ frobNorm Z₃ * frobNorm Z₃ := frobNorm_mul_le _ _
        _ ≤ (c₃ * s ^ 3) * (c₃ * s ^ 3) := mul_le_mul hZ₃ hZ₃ (frobNorm_nonneg _) (by positivity)
        _ = c₃ ^ 2 * s ^ 5 * s := by ring
        _ ≤ c₃ ^ 2 * s ^ 5 * s_max :=
          mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg c₃) (pow_nonneg hs0 5))
        _ = c₃ ^ 2 * s_max * s ^ 5 := by ring
    have ht4 : frobNorm (Zle₃ * Z₄) ≤ z₃ * c₄ * s ^ 5 := by
      calc frobNorm (Zle₃ * Z₄) ≤ frobNorm Zle₃ * frobNorm Z₄ := frobNorm_mul_le _ _
        _ ≤ (z₃ * s) * (c₄ * s ^ 4) := mul_le_mul hZle₃ hZ₄ (frobNorm_nonneg _) (by positivity)
        _ = z₃ * c₄ * s ^ 5 := by ring
    have ht5 : frobNorm (Z₄ * Zle₃) ≤ z₃ * c₄ * s ^ 5 := by
      calc frobNorm (Z₄ * Zle₃) ≤ frobNorm Z₄ * frobNorm Zle₃ := frobNorm_mul_le _ _
        _ ≤ (c₄ * s ^ 4) * (z₃ * s) := mul_le_mul hZ₄ hZle₃ (frobNorm_nonneg _) (by positivity)
        _ = z₃ * c₄ * s ^ 5 := by ring
    have ht6 : frobNorm (Z₄ * Z₄) ≤ c₄ ^ 2 * s_max ^ 3 * s ^ 5 := by
      have hs3 : s ^ 3 ≤ s_max ^ 3 := pow_le_pow_left₀ hs0 hs 3
      calc frobNorm (Z₄ * Z₄) ≤ frobNorm Z₄ * frobNorm Z₄ := frobNorm_mul_le _ _
        _ ≤ (c₄ * s ^ 4) * (c₄ * s ^ 4) := mul_le_mul hZ₄ hZ₄ (frobNorm_nonneg _) (by positivity)
        _ = c₄ ^ 2 * s ^ 5 * s ^ 3 := by ring
        _ ≤ c₄ ^ 2 * s ^ 5 * s_max ^ 3 :=
          mul_le_mul_of_nonneg_left hs3 (mul_nonneg (sq_nonneg c₄) (pow_nonneg hs0 5))
        _ = c₄ ^ 2 * s_max ^ 3 * s ^ 5 := by ring
    dsimp only [R_2]
    linarith
  have hb_R3 : frobNorm R_3 ≤ (3 * c₁ ^ 2 * v + 3 * c₁ * u ^ 2 + u ^ 3 * s_max) * s ^ 5 := by
    have htri : frobNorm R_3 ≤
        frobNorm (Z₁ * Z₁ * V) + frobNorm (Z₁ * V * Z₁) + frobNorm (V * Z₁ * Z₁) +
        frobNorm (Z₁ * U * U) + frobNorm (U * Z₁ * U) + frobNorm (U * U * Z₁) +
        frobNorm (U * U * U) := by
      dsimp only [R_3]
      linarith [frobNorm_add_le
          (Z₁ * Z₁ * V + Z₁ * V * Z₁ + V * Z₁ * Z₁ + Z₁ * U * U + U * Z₁ * U + U * U * Z₁)
          (U * U * U),
        BalabanBlockSpin.frobNorm_add6_le
          (Z₁ * Z₁ * V) (Z₁ * V * Z₁) (V * Z₁ * Z₁) (Z₁ * U * U) (U * Z₁ * U) (U * U * Z₁)]
    have hmul3 : ∀ (A B C : Matrix (Fin N) (Fin N) ℂ) (a b c : ℝ),
        0 ≤ a → 0 ≤ b → 0 ≤ c → frobNorm A ≤ a → frobNorm B ≤ b → frobNorm C ≤ c →
        frobNorm (A * B * C) ≤ a * b * c := by
      intro A B C a b c ha hb hc hA hB hC
      have hab : frobNorm (A * B) ≤ a * b :=
        le_trans (frobNorm_mul_le A B) (mul_le_mul hA hB (frobNorm_nonneg B) ha)
      exact le_trans (frobNorm_mul_le (A * B) C) (mul_le_mul hab hC (frobNorm_nonneg C) (mul_nonneg ha hb))
    have ht1 : frobNorm (Z₁ * Z₁ * V) ≤ c₁ ^ 2 * v * s ^ 5 := by
      have := hmul3 Z₁ Z₁ V (c₁ * s) (c₁ * s) (v * s ^ 3) (by positivity) (by positivity)
        (by positivity) hZ₁ hZ₁ hV
      linarith
    have ht2 : frobNorm (Z₁ * V * Z₁) ≤ c₁ ^ 2 * v * s ^ 5 := by
      have := hmul3 Z₁ V Z₁ (c₁ * s) (v * s ^ 3) (c₁ * s) (by positivity) (by positivity)
        (by positivity) hZ₁ hV hZ₁
      linarith
    have ht3 : frobNorm (V * Z₁ * Z₁) ≤ c₁ ^ 2 * v * s ^ 5 := by
      have := hmul3 V Z₁ Z₁ (v * s ^ 3) (c₁ * s) (c₁ * s) (by positivity) (by positivity)
        (by positivity) hV hZ₁ hZ₁
      linarith
    have ht4 : frobNorm (Z₁ * U * U) ≤ c₁ * u ^ 2 * s ^ 5 := by
      have := hmul3 Z₁ U U (c₁ * s) (u * s ^ 2) (u * s ^ 2) (by positivity) (by positivity)
        (by positivity) hZ₁ hU hU
      linarith
    have ht5 : frobNorm (U * Z₁ * U) ≤ c₁ * u ^ 2 * s ^ 5 := by
      have := hmul3 U Z₁ U (u * s ^ 2) (c₁ * s) (u * s ^ 2) (by positivity) (by positivity)
        (by positivity) hU hZ₁ hU
      linarith
    have ht6 : frobNorm (U * U * Z₁) ≤ c₁ * u ^ 2 * s ^ 5 := by
      have := hmul3 U U Z₁ (u * s ^ 2) (u * s ^ 2) (c₁ * s) (by positivity) (by positivity)
        (by positivity) hU hU hZ₁
      linarith
    have ht7 : frobNorm (U * U * U) ≤ u ^ 3 * s_max * s ^ 5 := by
      have h1 := hmul3 U U U (u * s ^ 2) (u * s ^ 2) (u * s ^ 2) (by positivity) (by positivity)
        (by positivity) hU hU hU
      have h2 : (u * s ^ 2) * (u * s ^ 2) * (u * s ^ 2) = u ^ 3 * s * s ^ 5 := by ring
      have h3 : u ^ 3 * s * s ^ 5 ≤ u ^ 3 * s_max * s ^ 5 := by
        calc u ^ 3 * s * s ^ 5 = u ^ 3 * s ^ 5 * s := by ring
          _ ≤ u ^ 3 * s ^ 5 * s_max :=
            mul_le_mul_of_nonneg_left hs (mul_nonneg (pow_nonneg hu0 3) (pow_nonneg hs0 5))
          _ = u ^ 3 * s_max * s ^ 5 := by ring
      linarith
    linarith
  have hb_R4 : frobNorm R_4 ≤ ((z ^ 3 + z ^ 2 * c₁ + z * c₁ ^ 2 + c₁ ^ 3) * u) * s ^ 5 := by
    have htri : frobNorm R_4 ≤
        frobNorm (Z * Z * Z * U) + frobNorm (Z * Z * U * Z₁) +
        frobNorm (Z * U * Z₁ * Z₁) + frobNorm (U * Z₁ * Z₁ * Z₁) := by
      dsimp only [R_4]
      linarith [frobNorm_add_le (Z * Z * Z * U + Z * Z * U * Z₁ + Z * U * Z₁ * Z₁)
          (U * Z₁ * Z₁ * Z₁),
        BalabanBlockSpin.frobNorm_add3_le (Z * Z * Z * U) (Z * Z * U * Z₁) (Z * U * Z₁ * Z₁)]
    have hmul4 : ∀ (A B C D : Matrix (Fin N) (Fin N) ℂ) (a b c d : ℝ),
        0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
        frobNorm A ≤ a → frobNorm B ≤ b → frobNorm C ≤ c → frobNorm D ≤ d →
        frobNorm (A * B * C * D) ≤ a * b * c * d := by
      intro A B C D a b c d ha hb hc hd hA hB hC hD
      have hab : frobNorm (A * B) ≤ a * b :=
        le_trans (frobNorm_mul_le A B) (mul_le_mul hA hB (frobNorm_nonneg B) ha)
      have habc : frobNorm (A * B * C) ≤ a * b * c :=
        le_trans (frobNorm_mul_le (A * B) C) (mul_le_mul hab hC (frobNorm_nonneg C) (mul_nonneg ha hb))
      exact le_trans (frobNorm_mul_le (A * B * C) D)
        (mul_le_mul habc hD (frobNorm_nonneg D) (mul_nonneg (mul_nonneg ha hb) hc))
    have ht1 : frobNorm (Z * Z * Z * U) ≤ z ^ 3 * u * s ^ 5 := by
      have := hmul4 Z Z Z U (z * s) (z * s) (z * s) (u * s ^ 2)
        (by positivity) (by positivity) (by positivity) (by positivity) hZ hZ hZ hU
      linarith
    have ht2 : frobNorm (Z * Z * U * Z₁) ≤ z ^ 2 * c₁ * u * s ^ 5 := by
      have := hmul4 Z Z U Z₁ (z * s) (z * s) (u * s ^ 2) (c₁ * s)
        (by positivity) (by positivity) (by positivity) (by positivity) hZ hZ hU hZ₁
      linarith
    have ht3 : frobNorm (Z * U * Z₁ * Z₁) ≤ z * c₁ ^ 2 * u * s ^ 5 := by
      have := hmul4 Z U Z₁ Z₁ (z * s) (u * s ^ 2) (c₁ * s) (c₁ * s)
        (by positivity) (by positivity) (by positivity) (by positivity) hZ hU hZ₁ hZ₁
      linarith
    have ht4 : frobNorm (U * Z₁ * Z₁ * Z₁) ≤ c₁ ^ 3 * u * s ^ 5 := by
      have := hmul4 U Z₁ Z₁ Z₁ (u * s ^ 2) (c₁ * s) (c₁ * s) (c₁ * s)
        (by positivity) (by positivity) (by positivity) (by positivity) hU hZ₁ hZ₁ hZ₁
      linarith
    linarith
  have htri_all :
      frobNorm (R_exp + (1 / 2 : ℂ) • R_2 + (1 / 6 : ℂ) • R_3 + (1 / 24 : ℂ) • R_4) ≤
      frobNorm R_exp + (1 / 2 : ℝ) * frobNorm R_2 +
        (1 / 6 : ℝ) * frobNorm R_3 + (1 / 24 : ℝ) * frobNorm R_4 := by
    have h1 := frobNorm_add_le (R_exp + (1 / 2 : ℂ) • R_2 + (1 / 6 : ℂ) • R_3) ((1 / 24 : ℂ) • R_4)
    have h2 := BalabanBlockSpin.frobNorm_add3_le R_exp ((1 / 2 : ℂ) • R_2) ((1 / 6 : ℂ) • R_3)
    rw [BalabanBlockSpin.frobNorm_smul] at h1 h2
    rw [BalabanBlockSpin.frobNorm_smul] at h2
    have hn2 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have hn6 : ‖(1 / 6 : ℂ)‖ = (1 / 6 : ℝ) := by norm_num
    have hn24 : ‖(1 / 24 : ℂ)‖ = (1 / 24 : ℝ) := by norm_num
    rw [hn2, hn6] at h2
    rw [hn24] at h1
    linarith
  linarith

/-! ## Part 4: 2-Factor 3rd- and 4th-Order Baker–Campbell–Hausdorff Expansion -/

/-- 1st-order 2-factor BCH term `Z₁(X, Y) = X + Y`. -/
def bch2Term1 {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  X + Y

/-- 2nd-order 2-factor BCH term `Z₂(X, Y) = (1/2) [X, Y]`. -/
def bch2Term2 {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • lieBracket X Y

/-- 3rd-order 2-factor BCH term `Z₃(X, Y) = (1/12) [X - Y, [X, Y]]`. -/
def bch2Term3 {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 12 : ℂ) • lieBracket (X - Y) (lieBracket X Y)

/-- 4th-order 2-factor BCH term `Z₄(X, Y) = -(1/24) [Y, [X, [X, Y]]]`. -/
def bch2Term4 {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (-(1 / 24 : ℂ)) • lieBracket Y (lieBracket X (lieBracket X Y))

/-- 3rd-order 2-factor BCH Lie polynomial `Z₁ + Z₂ + Z₃`. -/
def bch2Poly3 {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  bch2Term1 X Y + bch2Term2 X Y + bch2Term3 X Y

/-- 4th-order 2-factor BCH Lie polynomial `Z₁ + Z₂ + Z₃ + Z₄`. -/
def bch2Poly4 {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  bch2Term1 X Y + bch2Term2 X Y + bch2Term3 X Y + bch2Term4 X Y

lemma isInsuN_bch2Term1 {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (bch2Term1 X Y) :=
  isInsuN_add hX hY

lemma isInsuN_bch2Term2 {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (bch2Term2 X Y) := by
  have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  unfold bch2Term2
  rw [h]
  exact isInsuN_real_smul (1 / 2) (isInsuN_lieBracket hX hY)

lemma isInsuN_bch2Term3 {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (bch2Term3 X Y) := by
  have h : (1 / 12 : ℂ) = ((1 / 12 : ℝ) : ℂ) := by norm_num
  unfold bch2Term3
  rw [h]
  exact isInsuN_real_smul (1 / 12) (isInsuN_lieBracket (isInsuN_sub hX hY) (isInsuN_lieBracket hX hY))

lemma isInsuN_bch2Term4 {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (bch2Term4 X Y) := by
  have h : (-(1 / 24 : ℂ)) = ((-(1 / 24 : ℝ)) : ℂ) := by norm_num
  unfold bch2Term4
  rw [h]
  exact isInsuN_real_smul (-(1 / 24))
    (isInsuN_lieBracket hY (isInsuN_lieBracket hX (isInsuN_lieBracket hX hY)))

/-- Exact degree-2 BCH matching identity. -/
lemma bch2_deg2_identity {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    bch2Term2 X Y + (1 / 2 : ℂ) • (bch2Term1 X Y * bch2Term1 X Y) =
      (1 / 2 : ℂ) • (X * X) + X * Y + (1 / 2 : ℂ) • (Y * Y) := by
  unfold bch2Term1 bch2Term2 lieBracket
  simp only [mul_add, add_mul, smul_add, smul_sub]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact degree-3 BCH matching identity. -/
lemma bch2_deg3_identity {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    bch2Term3 X Y + (1 / 2 : ℂ) • (bch2Term1 X Y * bch2Term2 X Y + bch2Term2 X Y * bch2Term1 X Y) +
      (1 / 6 : ℂ) • (bch2Term1 X Y * bch2Term1 X Y * bch2Term1 X Y) =
      (1 / 6 : ℂ) • (X * X * X) + (1 / 2 : ℂ) • (X * X * Y) +
        (1 / 2 : ℂ) • (X * Y * Y) + (1 / 6 : ℂ) • (Y * Y * Y) := by
  unfold bch2Term1 bch2Term2 bch2Term3 lieBracket
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact degree-4 BCH matching identity. -/
lemma bch2_deg4_identity {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    bch2Term4 X Y +
      (1 / 2 : ℂ) • (bch2Term2 X Y * bch2Term2 X Y +
        bch2Term1 X Y * bch2Term3 X Y + bch2Term3 X Y * bch2Term1 X Y) +
      (1 / 6 : ℂ) • (bch2Term1 X Y * bch2Term1 X Y * bch2Term2 X Y +
        bch2Term1 X Y * bch2Term2 X Y * bch2Term1 X Y +
        bch2Term2 X Y * bch2Term1 X Y * bch2Term1 X Y) +
      (1 / 24 : ℂ) • (bch2Term1 X Y * bch2Term1 X Y * bch2Term1 X Y * bch2Term1 X Y) =
      (1 / 24 : ℂ) • (X * X * X * X) + (1 / 6 : ℂ) • (X * X * X * Y) +
        (1 / 4 : ℂ) • (X * X * Y * Y) + (1 / 6 : ℂ) • (X * Y * Y * Y) +
        (1 / 24 : ℂ) • (Y * Y * Y * Y) := by
  unfold bch2Term1 bch2Term2 bch2Term3 bch2Term4 lieBracket
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, neg_smul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Exact full degree-`≤ 4` BCH noncommutative polynomial identity. -/
lemma bch2_expPolyTrunc4_eq {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    expPolyTrunc4 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y) (bch2Term4 X Y) =
      1 + (X + Y) +
        ((1 / 2 : ℂ) • (X * X) + X * Y + (1 / 2 : ℂ) • (Y * Y)) +
        ((1 / 6 : ℂ) • (X * X * X) + (1 / 2 : ℂ) • (X * X * Y) +
          (1 / 2 : ℂ) • (X * Y * Y) + (1 / 6 : ℂ) • (Y * Y * Y)) +
        ((1 / 24 : ℂ) • (X * X * X * X) + (1 / 6 : ℂ) • (X * X * X * Y) +
          (1 / 4 : ℂ) • (X * X * Y * Y) + (1 / 6 : ℂ) • (X * Y * Y * Y) +
          (1 / 24 : ℂ) • (Y * Y * Y * Y)) := by
  unfold expPolyTrunc4 expPolyTrunc3
  rw [bch2_deg2_identity X Y, bch2_deg3_identity X Y, bch2_deg4_identity X Y]
  rfl

lemma frobNorm_bch2Term1_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (bch2Term1 X Y) ≤ frobNorm X + frobNorm Y :=
  frobNorm_add_le X Y

lemma frobNorm_bch2Term2_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (bch2Term2 X Y) ≤ frobNorm X * frobNorm Y := by
  unfold bch2Term2
  rw [BalabanBlockSpin.frobNorm_smul]
  have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hn]
  have := frobNorm_lieBracket_le X Y
  linarith

lemma frobNorm_bch2Term3_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (bch2Term3 X Y) ≤ (1 / 3 : ℝ) * (frobNorm X + frobNorm Y) * (frobNorm X * frobNorm Y) := by
  unfold bch2Term3
  rw [BalabanBlockSpin.frobNorm_smul]
  have hn : ‖(1 / 12 : ℂ)‖ = (1 / 12 : ℝ) := by norm_num
  rw [hn]
  have h1 := frobNorm_lieBracket_le (X - Y) (lieBracket X Y)
  have h2 := frobNorm_sub_le X Y
  have h3 := frobNorm_lieBracket_le X Y
  have h4 : frobNorm (X - Y) * frobNorm (lieBracket X Y) ≤
      (frobNorm X + frobNorm Y) * (2 * frobNorm X * frobNorm Y) :=
    mul_le_mul h2 h3 (frobNorm_nonneg _) (add_nonneg (frobNorm_nonneg X) (frobNorm_nonneg Y))
  linarith

lemma frobNorm_bch2Term4_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (bch2Term4 X Y) ≤ (1 / 3 : ℝ) * frobNorm X ^ 2 * frobNorm Y ^ 2 := by
  unfold bch2Term4
  rw [BalabanBlockSpin.frobNorm_smul]
  have hn : ‖(-(1 / 24 : ℂ))‖ = (1 / 24 : ℝ) := by norm_num
  rw [hn]
  have h1 := frobNorm_lieBracket_le Y (lieBracket X (lieBracket X Y))
  have h2 := frobNorm_lieBracket_le X (lieBracket X Y)
  have h3 := frobNorm_lieBracket_le X Y
  have h23 : frobNorm (lieBracket X (lieBracket X Y)) ≤ 4 * frobNorm X ^ 2 * frobNorm Y := by
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (frobNorm_nonneg X))
    nlinarith
  have h123 : frobNorm (lieBracket Y (lieBracket X (lieBracket X Y))) ≤
      8 * frobNorm X ^ 2 * frobNorm Y ^ 2 := by
    have := mul_le_mul_of_nonneg_left h23 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (frobNorm_nonneg Y))
    nlinarith
  linarith

/-- Sharp 2-factor 4th-order polynomial BCH remainder for `‖X‖_F + ‖Y‖_F ≤ 5 / 4`:
    `‖exp(X) exp(Y) - expPolyTrunc4(Z₁, Z₂, Z₃, Z₄)‖_F ≤ (1 / 2) (‖X‖_F + ‖Y‖_F)⁵`. -/
theorem frobNorm_exp_mul_sub_bch2Trunc4_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hXY : frobNorm X + frobNorm Y ≤ 5 / 4) :
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y -
        expPolyTrunc4 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y) (bch2Term4 X Y)) ≤
      (1 / 2 : ℝ) * (frobNorm X + frobNorm Y) ^ 5 := by
  set x := frobNorm X
  set y := frobNorm Y
  set s := x + y
  have hx0 : 0 ≤ x := frobNorm_nonneg X
  have hy0 : 0 ≤ y := frobNorm_nonneg Y
  have hs0 : 0 ≤ s := add_nonneg hx0 hy0
  have hx2 : x ≤ 2 := by linarith
  have hy2 : y ≤ 2 := by linarith
  have hxs : x ≤ s := by linarith
  have hys : y ≤ s := by linarith
  set Q_X := X + (1 / 2 : ℂ) • (X * X) + (1 / 6 : ℂ) • (X * X * X) + (1 / 24 : ℂ) • (X * X * X * X)
  set Q_Y := Y + (1 / 2 : ℂ) • (Y * Y) + (1 / 6 : ℂ) • (Y * Y * Y) + (1 / 24 : ℂ) • (Y * Y * Y * Y)
  set R_X := NormedSpace.exp X - expPoly4 X
  set R_Y := NormedSpace.exp Y - expPoly4 Y
  have hRX : frobNorm R_X ≤ (1 / 60 : ℝ) * s ^ 5 :=
    le_trans (frobNorm_exp_sub_expPoly4_le X hx2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxs 5) (by norm_num))
  have hRY : frobNorm R_Y ≤ (1 / 60 : ℝ) * s ^ 5 :=
    le_trans (frobNorm_exp_sub_expPoly4_le Y hy2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hys 5) (by norm_num))
  have hQ_bound : ∀ (A : Matrix (Fin N) (Fin N) ℂ), frobNorm A ≤ 5 / 4 →
      frobNorm (A + (1 / 2 : ℂ) • (A * A) + (1 / 6 : ℂ) • (A * A * A) +
        (1 / 24 : ℂ) • (A * A * A * A)) ≤ 5 / 2 := by
    intro A hA
    have ha0 := frobNorm_nonneg A
    have htri : frobNorm (A + (1 / 2 : ℂ) • (A * A) + (1 / 6 : ℂ) • (A * A * A) +
          (1 / 24 : ℂ) • (A * A * A * A)) ≤
        frobNorm A + (1 / 2 : ℝ) * frobNorm (A * A) +
          (1 / 6 : ℝ) * frobNorm (A * A * A) + (1 / 24 : ℝ) * frobNorm (A * A * A * A) := by
      have h1 := frobNorm_add_le (A + (1 / 2 : ℂ) • (A * A) + (1 / 6 : ℂ) • (A * A * A))
        ((1 / 24 : ℂ) • (A * A * A * A))
      have h2 := BalabanBlockSpin.frobNorm_add3_le A ((1 / 2 : ℂ) • (A * A))
        ((1 / 6 : ℂ) • (A * A * A))
      rw [BalabanBlockSpin.frobNorm_smul] at h1 h2
      rw [BalabanBlockSpin.frobNorm_smul] at h2
      have hn2 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      have hn6 : ‖(1 / 6 : ℂ)‖ = (1 / 6 : ℝ) := by norm_num
      have hn24 : ‖(1 / 24 : ℂ)‖ = (1 / 24 : ℝ) := by norm_num
      rw [hn2, hn6] at h2; rw [hn24] at h1; linarith
    have ha2 : frobNorm (A * A) ≤ frobNorm A ^ 2 := by
      have := frobNorm_mul_le A A; nlinarith
    have ha3 : frobNorm (A * A * A) ≤ frobNorm A ^ 3 := by
      have := frobNorm_mul_le (A * A) A; nlinarith
    have ha4 : frobNorm (A * A * A * A) ≤ frobNorm A ^ 4 := by
      have := frobNorm_mul_le (A * A * A) A; nlinarith
    have hp2 : frobNorm A ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 hA 2
    have hp3 : frobNorm A ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ ha0 hA 3
    have hp4 : frobNorm A ^ 4 ≤ (5 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ ha0 hA 4
    linarith
  have hQX : frobNorm Q_X ≤ 5 / 2 := hQ_bound X (by linarith)
  have hQY : frobNorm Q_Y ≤ 5 / 2 := hQ_bound Y (by linarith)
  set C₁ := (1 / 24 : ℂ) • (X * (Y * Y * Y * Y)) +
            (1 / 12 : ℂ) • ((X * X) * (Y * Y * Y)) +
            (1 / 12 : ℂ) • ((X * X * X) * (Y * Y)) +
            (1 / 24 : ℂ) • ((X * X * X * X) * Y)
  set C₂ := (1 / 48 : ℂ) • ((X * X) * (Y * Y * Y * Y)) +
            (1 / 36 : ℂ) • ((X * X * X) * (Y * Y * Y)) +
            (1 / 48 : ℂ) • ((X * X * X * X) * (Y * Y)) +
            (1 / 144 : ℂ) • ((X * X * X) * (Y * Y * Y * Y)) +
            (1 / 144 : ℂ) • ((X * X * X * X) * (Y * Y * Y)) +
            (1 / 576 : ℂ) • ((X * X * X * X) * (Y * Y * Y * Y))
  have hdecomp :
      NormedSpace.exp X * NormedSpace.exp Y -
        expPolyTrunc4 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y) (bch2Term4 X Y) =
      C₁ + C₂ + R_X + R_X * Q_Y + R_Y + Q_X * R_Y + R_X * R_Y := by
    rw [bch2_expPolyTrunc4_eq X Y]
    have heX : NormedSpace.exp X = 1 + Q_X + R_X := by
      dsimp only [R_X, Q_X, expPoly4]; abel
    have heY : NormedSpace.exp Y = 1 + Q_Y + R_Y := by
      dsimp only [R_Y, Q_Y, expPoly4]; abel
    rw [heX, heY]
    have hmul : (1 + Q_X + R_X) * (1 + Q_Y + R_Y) =
        1 + Q_X + Q_Y + Q_X * Q_Y + R_X + R_X * Q_Y + R_Y + Q_X * R_Y + R_X * R_Y := by
      simp only [mul_add, add_mul, one_mul, mul_one]; abel
    rw [hmul]
    have hQXQY : Q_X * Q_Y =
        X * Y + (1 / 2 : ℂ) • (X * Y * Y) + (1 / 2 : ℂ) • (X * X * Y) +
        (1 / 6 : ℂ) • (X * Y * Y * Y) + (1 / 4 : ℂ) • (X * X * Y * Y) +
        (1 / 6 : ℂ) • (X * X * X * Y) + C₁ + C₂ := by
      dsimp only [Q_X, Q_Y, C₁, C₂]
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hQXQY]
    dsimp only [Q_X, Q_Y]
    abel
  rw [hdecomp]
  have hpowX : ∀ k : ℕ, 1 ≤ k → frobNorm (X ^ k) ≤ s ^ k := fun k hk =>
    le_trans (frobNorm_pow_le X k hk) (pow_le_pow_left₀ hx0 hxs k)
  have hpowY : ∀ k : ℕ, 1 ≤ k → frobNorm (Y ^ k) ≤ s ^ k := fun k hk =>
    le_trans (frobNorm_pow_le Y k hk) (pow_le_pow_left₀ hy0 hys k)
  have hx2f : frobNorm (X * X) ≤ s ^ 2 := by simpa [pow_two] using hpowX 2 (by omega)
  have hx3f : frobNorm (X * X * X) ≤ s ^ 3 := by
    have : X * X * X = X ^ 3 := by rw [pow_succ, pow_two]
    rw [this]; exact hpowX 3 (by omega)
  have hx4f : frobNorm (X * X * X * X) ≤ s ^ 4 := by
    have : X * X * X * X = X ^ 4 := by rw [pow_succ, pow_succ, pow_two]
    rw [this]; exact hpowX 4 (by omega)
  have hy2f : frobNorm (Y * Y) ≤ s ^ 2 := by simpa [pow_two] using hpowY 2 (by omega)
  have hy3f : frobNorm (Y * Y * Y) ≤ s ^ 3 := by
    have : Y * Y * Y = Y ^ 3 := by rw [pow_succ, pow_two]
    rw [this]; exact hpowY 3 (by omega)
  have hy4f : frobNorm (Y * Y * Y * Y) ≤ s ^ 4 := by
    have : Y * Y * Y * Y = Y ^ 4 := by rw [pow_succ, pow_succ, pow_two]
    rw [this]; exact hpowY 4 (by omega)
  have hC₁ : frobNorm C₁ ≤ (1 / 4 : ℝ) * s ^ 5 := by
    have htri : frobNorm C₁ ≤
        frobNorm ((1 / 24 : ℂ) • (X * (Y * Y * Y * Y))) +
        frobNorm ((1 / 12 : ℂ) • ((X * X) * (Y * Y * Y))) +
        frobNorm ((1 / 12 : ℂ) • ((X * X * X) * (Y * Y))) +
        frobNorm ((1 / 24 : ℂ) • ((X * X * X * X) * Y)) := by
      dsimp only [C₁]
      linarith [frobNorm_add_le
          ((1 / 24 : ℂ) • (X * (Y * Y * Y * Y)) + (1 / 12 : ℂ) • ((X * X) * (Y * Y * Y)) +
            (1 / 12 : ℂ) • ((X * X * X) * (Y * Y)))
          ((1 / 24 : ℂ) • ((X * X * X * X) * Y)),
        BalabanBlockSpin.frobNorm_add3_le
          ((1 / 24 : ℂ) • (X * (Y * Y * Y * Y)))
          ((1 / 12 : ℂ) • ((X * X) * (Y * Y * Y)))
          ((1 / 12 : ℂ) • ((X * X * X) * (Y * Y)))]
    have hb1 : frobNorm ((1 / 24 : ℂ) • (X * (Y * Y * Y * Y))) ≤ (1 / 24 : ℝ) * s ^ 5 := by
      rw [BalabanBlockSpin.frobNorm_smul]; have hn : ‖(1 / 24 : ℂ)‖ = (1 / 24 : ℝ) := by norm_num
      rw [hn]
      have hm := le_trans (frobNorm_mul_le X (Y * Y * Y * Y))
        (mul_le_mul hxs hy4f (frobNorm_nonneg _) hs0)
      linarith [show s * s ^ 4 = s ^ 5 by ring]
    have hb2 : frobNorm ((1 / 12 : ℂ) • ((X * X) * (Y * Y * Y))) ≤ (1 / 12 : ℝ) * s ^ 5 := by
      rw [BalabanBlockSpin.frobNorm_smul]; have hn : ‖(1 / 12 : ℂ)‖ = (1 / 12 : ℝ) := by norm_num
      rw [hn]
      have hm := le_trans (frobNorm_mul_le (X * X) (Y * Y * Y))
        (mul_le_mul hx2f hy3f (frobNorm_nonneg _) (by positivity))
      linarith [show s ^ 2 * s ^ 3 = s ^ 5 by ring]
    have hb3 : frobNorm ((1 / 12 : ℂ) • ((X * X * X) * (Y * Y))) ≤ (1 / 12 : ℝ) * s ^ 5 := by
      rw [BalabanBlockSpin.frobNorm_smul]; have hn : ‖(1 / 12 : ℂ)‖ = (1 / 12 : ℝ) := by norm_num
      rw [hn]
      have hm := le_trans (frobNorm_mul_le (X * X * X) (Y * Y))
        (mul_le_mul hx3f hy2f (frobNorm_nonneg _) (by positivity))
      linarith [show s ^ 3 * s ^ 2 = s ^ 5 by ring]
    have hb4 : frobNorm ((1 / 24 : ℂ) • ((X * X * X * X) * Y)) ≤ (1 / 24 : ℝ) * s ^ 5 := by
      rw [BalabanBlockSpin.frobNorm_smul]; have hn : ‖(1 / 24 : ℂ)‖ = (1 / 24 : ℝ) := by norm_num
      rw [hn]
      have hm := le_trans (frobNorm_mul_le (X * X * X * X) Y)
        (mul_le_mul hx4f hys (frobNorm_nonneg _) (by positivity))
      linarith [show s ^ 4 * s = s ^ 5 by ring]
    linarith
  have hC₂ : frobNorm C₂ ≤ (1 / 8 : ℝ) * s ^ 5 := by
    have htri := BalabanBlockSpin.frobNorm_add6_le
      ((1 / 48 : ℂ) • ((X * X) * (Y * Y * Y * Y)))
      ((1 / 36 : ℂ) • ((X * X * X) * (Y * Y * Y)))
      ((1 / 48 : ℂ) • ((X * X * X * X) * (Y * Y)))
      ((1 / 144 : ℂ) • ((X * X * X) * (Y * Y * Y * Y)))
      ((1 / 144 : ℂ) • ((X * X * X * X) * (Y * Y * Y)))
      ((1 / 576 : ℂ) • ((X * X * X * X) * (Y * Y * Y * Y)))
    have hs1 : s ≤ 5 / 4 := hXY
    have hs2 : s ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
    have hs3 : s ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
    have hb1 : frobNorm ((1 / 48 : ℂ) • ((X * X) * (Y * Y * Y * Y))) ≤
        (1 / 48 : ℝ) * (5 / 4 : ℝ) * s ^ 5 := by
      rw [BalabanBlockSpin.frobNorm_smul]; have hn : ‖(1 / 48 : ℂ)‖ = (1 / 48 : ℝ) := by norm_num
      rw [hn]
      have hm := le_trans (frobNorm_mul_le (X * X) (Y * Y * Y * Y))
        (mul_le_mul hx2f hy4f (frobNorm_nonneg _) (by positivity))
      have hpow : s ^ 2 * s ^ 4 ≤ (5 / 4 : ℝ) * s ^ 5 := by
        calc s ^ 2 * s ^ 4 = s * s ^ 5 := by ring
          _ ≤ (5 / 4 : ℝ) * s ^ 5 := mul_le_mul_of_nonneg_right hs1 (pow_nonneg hs0 5)
      linarith
    have hb2 : frobNorm ((1 / 36 : ℂ) • ((X * X * X) * (Y * Y * Y))) ≤
        (1 / 36 : ℝ) * (5 / 4 : ℝ) * s ^ 5 := by
      rw [BalabanBlockSpin.frobNorm_smul]; have hn : ‖(1 / 36 : ℂ)‖ = (1 / 36 : ℝ) := by norm_num
      rw [hn]
      have hm := le_trans (frobNorm_mul_le (X * X * X) (Y * Y * Y))
        (mul_le_mul hx3f hy3f (frobNorm_nonneg _) (by positivity))
      have hpow : s ^ 3 * s ^ 3 ≤ (5 / 4 : ℝ) * s ^ 5 := by
        calc s ^ 3 * s ^ 3 = s * s ^ 5 := by ring
          _ ≤ (5 / 4 : ℝ) * s ^ 5 := mul_le_mul_of_nonneg_right hs1 (pow_nonneg hs0 5)
      linarith
    have hb3 : frobNorm ((1 / 48 : ℂ) • ((X * X * X * X) * (Y * Y))) ≤
        (1 / 48 : ℝ) * (5 / 4 : ℝ) * s ^ 5 := by
      rw [BalabanBlockSpin.frobNorm_smul]; have hn : ‖(1 / 48 : ℂ)‖ = (1 / 48 : ℝ) := by norm_num
      rw [hn]
      have hm := le_trans (frobNorm_mul_le (X * X * X * X) (Y * Y))
        (mul_le_mul hx4f hy2f (frobNorm_nonneg _) (by positivity))
      have hpow : s ^ 4 * s ^ 2 ≤ (5 / 4 : ℝ) * s ^ 5 := by
        calc s ^ 4 * s ^ 2 = s * s ^ 5 := by ring
          _ ≤ (5 / 4 : ℝ) * s ^ 5 := mul_le_mul_of_nonneg_right hs1 (pow_nonneg hs0 5)
      linarith
    have hb4 : frobNorm ((1 / 144 : ℂ) • ((X * X * X) * (Y * Y * Y * Y))) ≤
        (1 / 144 : ℝ) * (5 / 4 : ℝ) ^ 2 * s ^ 5 := by
      rw [BalabanBlockSpin.frobNorm_smul]; have hn : ‖(1 / 144 : ℂ)‖ = (1 / 144 : ℝ) := by norm_num
      rw [hn]
      have hm := le_trans (frobNorm_mul_le (X * X * X) (Y * Y * Y * Y))
        (mul_le_mul hx3f hy4f (frobNorm_nonneg _) (by positivity))
      have hpow : s ^ 3 * s ^ 4 ≤ (5 / 4 : ℝ) ^ 2 * s ^ 5 := by
        calc s ^ 3 * s ^ 4 = s ^ 2 * s ^ 5 := by ring
          _ ≤ (5 / 4 : ℝ) ^ 2 * s ^ 5 := mul_le_mul_of_nonneg_right hs2 (pow_nonneg hs0 5)
      linarith
    have hb5 : frobNorm ((1 / 144 : ℂ) • ((X * X * X * X) * (Y * Y * Y))) ≤
        (1 / 144 : ℝ) * (5 / 4 : ℝ) ^ 2 * s ^ 5 := by
      rw [BalabanBlockSpin.frobNorm_smul]; have hn : ‖(1 / 144 : ℂ)‖ = (1 / 144 : ℝ) := by norm_num
      rw [hn]
      have hm := le_trans (frobNorm_mul_le (X * X * X * X) (Y * Y * Y))
        (mul_le_mul hx4f hy3f (frobNorm_nonneg _) (by positivity))
      have hpow : s ^ 4 * s ^ 3 ≤ (5 / 4 : ℝ) ^ 2 * s ^ 5 := by
        calc s ^ 4 * s ^ 3 = s ^ 2 * s ^ 5 := by ring
          _ ≤ (5 / 4 : ℝ) ^ 2 * s ^ 5 := mul_le_mul_of_nonneg_right hs2 (pow_nonneg hs0 5)
      linarith
    have hb6 : frobNorm ((1 / 576 : ℂ) • ((X * X * X * X) * (Y * Y * Y * Y))) ≤
        (1 / 576 : ℝ) * (5 / 4 : ℝ) ^ 3 * s ^ 5 := by
      rw [BalabanBlockSpin.frobNorm_smul]; have hn : ‖(1 / 576 : ℂ)‖ = (1 / 576 : ℝ) := by norm_num
      rw [hn]
      have hm := le_trans (frobNorm_mul_le (X * X * X * X) (Y * Y * Y * Y))
        (mul_le_mul hx4f hy4f (frobNorm_nonneg _) (by positivity))
      have hpow : s ^ 4 * s ^ 4 ≤ (5 / 4 : ℝ) ^ 3 * s ^ 5 := by
        calc s ^ 4 * s ^ 4 = s ^ 3 * s ^ 5 := by ring
          _ ≤ (5 / 4 : ℝ) ^ 3 * s ^ 5 := mul_le_mul_of_nonneg_right hs3 (pow_nonneg hs0 5)
      linarith
    dsimp only [C₂]
    linarith [pow_nonneg hs0 5]
  have hRXQY : frobNorm (R_X * Q_Y) ≤ (5 / 120 : ℝ) * s ^ 5 := by
    have := le_trans (frobNorm_mul_le R_X Q_Y)
      (mul_le_mul hRX hQY (frobNorm_nonneg _) (by positivity))
    linarith
  have hQXRY : frobNorm (Q_X * R_Y) ≤ (5 / 120 : ℝ) * s ^ 5 := by
    have := le_trans (frobNorm_mul_le Q_X R_Y)
      (mul_le_mul hQX hRY (frobNorm_nonneg _) (by positivity))
    linarith
  have hRXRY : frobNorm (R_X * R_Y) ≤ (1 / 120 : ℝ) * s ^ 5 := by
    have hRY1 : frobNorm R_Y ≤ (1 / 2 : ℝ) := by
      have hs5 : s ^ 5 ≤ (5 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ hs0 hXY 5
      linarith
    have := le_trans (frobNorm_mul_le R_X R_Y)
      (mul_le_mul hRX hRY1 (frobNorm_nonneg _) (by positivity))
    linarith
  have hsum : frobNorm (C₁ + C₂ + R_X + R_X * Q_Y + R_Y + Q_X * R_Y + R_X * R_Y) ≤
      frobNorm C₁ + frobNorm C₂ + frobNorm R_X + frobNorm (R_X * Q_Y) +
        frobNorm R_Y + frobNorm (Q_X * R_Y) + frobNorm (R_X * R_Y) := by
    linarith [frobNorm_add_le (C₁ + C₂ + R_X + R_X * Q_Y + R_Y + Q_X * R_Y) (R_X * R_Y),
      BalabanBlockSpin.frobNorm_add6_le C₁ C₂ R_X (R_X * Q_Y) R_Y (Q_X * R_Y)]
  linarith [pow_nonneg hs0 5]

/-- Sharp 2-factor 4th-order exponential BCH remainder for `‖X‖_F + ‖Y‖_F ≤ 5 / 4`:
    `‖exp(X) exp(Y) - exp(Z₁ + Z₂ + Z₃ + Z₄)‖_F ≤ (‖X‖_F + ‖Y‖_F)⁵`. -/
theorem frobNorm_exp_mul_sub_exp_bch2Poly4_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hXY : frobNorm X + frobNorm Y ≤ 5 / 4) :
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (bch2Poly4 X Y)) ≤
      (frobNorm X + frobNorm Y) ^ 5 := by
  set x := frobNorm X
  set y := frobNorm Y
  set s := x + y
  have hx0 : 0 ≤ x := frobNorm_nonneg X
  have hy0 : 0 ≤ y := frobNorm_nonneg Y
  have hs0 : 0 ≤ s := add_nonneg hx0 hy0
  have hxy : x * y ≤ (1 / 4 : ℝ) * s ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hZ₁ : frobNorm (bch2Term1 X Y) ≤ 1 * s := by
    simpa [one_mul] using frobNorm_bch2Term1_le X Y
  have hZ₂ : frobNorm (bch2Term2 X Y) ≤ (1 / 4 : ℝ) * s ^ 2 :=
    le_trans (frobNorm_bch2Term2_le X Y) hxy
  have hZ₃ : frobNorm (bch2Term3 X Y) ≤ (1 / 12 : ℝ) * s ^ 3 := by
    have h1 := frobNorm_bch2Term3_le X Y
    have h2 : (1 / 3 : ℝ) * s * (x * y) ≤ (1 / 12 : ℝ) * s ^ 3 := by nlinarith
    linarith
  have hZ₄ : frobNorm (bch2Term4 X Y) ≤ (1 / 48 : ℝ) * s ^ 4 := by
    have h1 := frobNorm_bch2Term4_le X Y
    have h2 : x ^ 2 * y ^ 2 = (x * y) ^ 2 := by ring
    have h3 : (x * y) ^ 2 ≤ ((1 / 4 : ℝ) * s ^ 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hx0 hy0) hxy 2
    nlinarith
  have hside2 := frobNorm_exp_sub_expPolyTrunc4_le
    (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y) (bch2Term4 X Y)
    s (5 / 4) 1 (1 / 4) (1 / 12) (1 / 48)
    hs0 hXY (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hZ₁ hZ₂ hZ₃ hZ₄ (by norm_num)
  dsimp only at hside2
  have hside2' : frobNorm (NormedSpace.exp (bch2Poly4 X Y) -
        expPolyTrunc4 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y) (bch2Term4 X Y)) ≤
      (1 / 2 : ℝ) * s ^ 5 := by
    have hnum : ((1 / 60 : ℝ) * (1 + 1 / 4 * (5 / 4) + 1 / 12 * (5 / 4) ^ 2 + 1 / 48 * (5 / 4) ^ 3) ^ 5 +
        1 / 2 * (2 * (1 / 4) * (1 / 12) + (1 / 12) ^ 2 * (5 / 4) +
          2 * (1 + 1 / 4 * (5 / 4) + 1 / 12 * (5 / 4) ^ 2) * (1 / 48) +
          (1 / 48) ^ 2 * (5 / 4) ^ 3) +
        1 / 6 * (3 * 1 ^ 2 * (1 / 12 + 1 / 48 * (5 / 4)) +
          3 * 1 * (1 / 4 + 1 / 12 * (5 / 4) + 1 / 48 * (5 / 4) ^ 2) ^ 2 +
          (1 / 4 + 1 / 12 * (5 / 4) + 1 / 48 * (5 / 4) ^ 2) ^ 3 * (5 / 4)) +
        1 / 24 * (((1 + 1 / 4 * (5 / 4) + 1 / 12 * (5 / 4) ^ 2 + 1 / 48 * (5 / 4) ^ 3) ^ 3 +
          (1 + 1 / 4 * (5 / 4) + 1 / 12 * (5 / 4) ^ 2 + 1 / 48 * (5 / 4) ^ 3) ^ 2 * 1 +
          (1 + 1 / 4 * (5 / 4) + 1 / 12 * (5 / 4) ^ 2 + 1 / 48 * (5 / 4) ^ 3) * 1 ^ 2 + 1 ^ 3) *
          (1 / 4 + 1 / 12 * (5 / 4) + 1 / 48 * (5 / 4) ^ 2))) ≤ (1 / 2 : ℝ) := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hnum (pow_nonneg hs0 5)
    exact le_trans hside2 hmul
  have hside1 := frobNorm_exp_mul_sub_bch2Trunc4_le X Y hXY
  have hrew : NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (bch2Poly4 X Y) =
      (NormedSpace.exp X * NormedSpace.exp Y -
        expPolyTrunc4 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y) (bch2Term4 X Y)) -
      (NormedSpace.exp (bch2Poly4 X Y) -
        expPolyTrunc4 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y) (bch2Term4 X Y)) := by
    abel
  rw [hrew]
  exact le_trans (BalabanBlockSpin.frobNorm_sub_le _ _) (by linarith)

/-- Quantitative 2-factor 3rd-order polynomial BCH remainder for `‖X‖_F + ‖Y‖_F ≤ 5 / 4`:
    `‖exp(X) exp(Y) - expPolyTrunc3(Z₁, Z₂, Z₃)‖_F ≤ 2 (‖X‖_F + ‖Y‖_F)⁴`. -/
theorem frobNorm_exp_mul_sub_bch2Trunc3_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hXY : frobNorm X + frobNorm Y ≤ 5 / 4) :
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y -
        expPolyTrunc3 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y)) ≤
      2 * (frobNorm X + frobNorm Y) ^ 4 := by
  set x := frobNorm X
  set y := frobNorm Y
  set s := x + y
  have hx0 : 0 ≤ x := frobNorm_nonneg X
  have hy0 : 0 ≤ y := frobNorm_nonneg Y
  have hs0 : 0 ≤ s := add_nonneg hx0 hy0
  have hxy : x * y ≤ (1 / 4 : ℝ) * s ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hZ₁ : frobNorm (bch2Term1 X Y) ≤ s := frobNorm_bch2Term1_le X Y
  have hZ₂ : frobNorm (bch2Term2 X Y) ≤ (1 / 4 : ℝ) * s ^ 2 :=
    le_trans (frobNorm_bch2Term2_le X Y) hxy
  have hZ₃ : frobNorm (bch2Term3 X Y) ≤ (1 / 12 : ℝ) * s ^ 3 := by
    have h1 := frobNorm_bch2Term3_le X Y
    nlinarith
  have hZ₄ : frobNorm (bch2Term4 X Y) ≤ (1 / 48 : ℝ) * s ^ 4 := by
    have h1 := frobNorm_bch2Term4_le X Y
    have h3 : (x * y) ^ 2 ≤ ((1 / 4 : ℝ) * s ^ 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hx0 hy0) hxy 2
    nlinarith
  have hdiff : NormedSpace.exp X * NormedSpace.exp Y -
        expPolyTrunc3 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y) =
      (NormedSpace.exp X * NormedSpace.exp Y -
        expPolyTrunc4 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y) (bch2Term4 X Y)) +
      (bch2Term4 X Y +
        (1 / 2 : ℂ) • (bch2Term2 X Y * bch2Term2 X Y +
          bch2Term1 X Y * bch2Term3 X Y + bch2Term3 X Y * bch2Term1 X Y) +
        (1 / 6 : ℂ) • (bch2Term1 X Y * bch2Term1 X Y * bch2Term2 X Y +
          bch2Term1 X Y * bch2Term2 X Y * bch2Term1 X Y +
          bch2Term2 X Y * bch2Term1 X Y * bch2Term1 X Y) +
        (1 / 24 : ℂ) • (bch2Term1 X Y * bch2Term1 X Y * bch2Term1 X Y * bch2Term1 X Y)) := by
    unfold expPolyTrunc4; abel
  rw [hdiff]
  have h4 := frobNorm_exp_mul_sub_bch2Trunc4_le X Y hXY
  have h4' : (1 / 2 : ℝ) * s ^ 5 ≤ (5 / 8 : ℝ) * s ^ 4 := by
    have : s ^ 5 = s * s ^ 4 := by ring
    nlinarith [pow_nonneg hs0 4]
  set Z₁ := bch2Term1 X Y
  set Z₂ := bch2Term2 X Y
  set Z₃ := bch2Term3 X Y
  set Z₄ := bch2Term4 X Y
  have hdeg4 : frobNorm (Z₄ +
        (1 / 2 : ℂ) • (Z₂ * Z₂ + Z₁ * Z₃ + Z₃ * Z₁) +
        (1 / 6 : ℂ) • (Z₁ * Z₁ * Z₂ + Z₁ * Z₂ * Z₁ + Z₂ * Z₁ * Z₁) +
        (1 / 24 : ℂ) • (Z₁ * Z₁ * Z₁ * Z₁)) ≤ s ^ 4 := by
    have htri : frobNorm (Z₄ +
          (1 / 2 : ℂ) • (Z₂ * Z₂ + Z₁ * Z₃ + Z₃ * Z₁) +
          (1 / 6 : ℂ) • (Z₁ * Z₁ * Z₂ + Z₁ * Z₂ * Z₁ + Z₂ * Z₁ * Z₁) +
          (1 / 24 : ℂ) • (Z₁ * Z₁ * Z₁ * Z₁)) ≤
        frobNorm Z₄ + (1 / 2 : ℝ) * frobNorm (Z₂ * Z₂ + Z₁ * Z₃ + Z₃ * Z₁) +
          (1 / 6 : ℝ) * frobNorm (Z₁ * Z₁ * Z₂ + Z₁ * Z₂ * Z₁ + Z₂ * Z₁ * Z₁) +
          (1 / 24 : ℝ) * frobNorm (Z₁ * Z₁ * Z₁ * Z₁) := by
      have h1 := frobNorm_add_le
        (Z₄ + (1 / 2 : ℂ) • (Z₂ * Z₂ + Z₁ * Z₃ + Z₃ * Z₁) +
          (1 / 6 : ℂ) • (Z₁ * Z₁ * Z₂ + Z₁ * Z₂ * Z₁ + Z₂ * Z₁ * Z₁))
        ((1 / 24 : ℂ) • (Z₁ * Z₁ * Z₁ * Z₁))
      have h2 := BalabanBlockSpin.frobNorm_add3_le Z₄
        ((1 / 2 : ℂ) • (Z₂ * Z₂ + Z₁ * Z₃ + Z₃ * Z₁))
        ((1 / 6 : ℂ) • (Z₁ * Z₁ * Z₂ + Z₁ * Z₂ * Z₁ + Z₂ * Z₁ * Z₁))
      rw [BalabanBlockSpin.frobNorm_smul] at h1 h2
      rw [BalabanBlockSpin.frobNorm_smul] at h2
      have hn2 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      have hn6 : ‖(1 / 6 : ℂ)‖ = (1 / 6 : ℝ) := by norm_num
      have hn24 : ‖(1 / 24 : ℂ)‖ = (1 / 24 : ℝ) := by norm_num
      rw [hn2, hn6] at h2; rw [hn24] at h1; linarith
    have ha : frobNorm (Z₂ * Z₂ + Z₁ * Z₃ + Z₃ * Z₁) ≤ (1 / 2 : ℝ) * s ^ 4 := by
      have ht := BalabanBlockSpin.frobNorm_add3_le (Z₂ * Z₂) (Z₁ * Z₃) (Z₃ * Z₁)
      have h22 : frobNorm (Z₂ * Z₂) ≤ (1 / 16 : ℝ) * s ^ 4 := by
        have := le_trans (frobNorm_mul_le Z₂ Z₂)
          (mul_le_mul hZ₂ hZ₂ (frobNorm_nonneg _) (by positivity))
        linarith
      have h13 : frobNorm (Z₁ * Z₃) ≤ (1 / 12 : ℝ) * s ^ 4 := by
        have := le_trans (frobNorm_mul_le Z₁ Z₃)
          (mul_le_mul hZ₁ hZ₃ (frobNorm_nonneg _) hs0)
        linarith
      have h31 : frobNorm (Z₃ * Z₁) ≤ (1 / 12 : ℝ) * s ^ 4 := by
        have := le_trans (frobNorm_mul_le Z₃ Z₁)
          (mul_le_mul hZ₃ hZ₁ (frobNorm_nonneg _) (by positivity))
        linarith
      linarith [pow_nonneg hs0 4]
    have hb : frobNorm (Z₁ * Z₁ * Z₂ + Z₁ * Z₂ * Z₁ + Z₂ * Z₁ * Z₁) ≤ s ^ 4 := by
      have ht := BalabanBlockSpin.frobNorm_add3_le (Z₁ * Z₁ * Z₂) (Z₁ * Z₂ * Z₁) (Z₂ * Z₁ * Z₁)
      have h11 : frobNorm (Z₁ * Z₁) ≤ s ^ 2 :=
        le_trans (frobNorm_mul_le Z₁ Z₁) (by nlinarith [frobNorm_nonneg Z₁])
      have h12 : frobNorm (Z₁ * Z₂) ≤ (1 / 4 : ℝ) * s ^ 3 :=
        le_trans (frobNorm_mul_le Z₁ Z₂) (by
          have := mul_le_mul hZ₁ hZ₂ (frobNorm_nonneg _) hs0; linarith)
      have h21 : frobNorm (Z₂ * Z₁) ≤ (1 / 4 : ℝ) * s ^ 3 :=
        le_trans (frobNorm_mul_le Z₂ Z₁) (by
          have := mul_le_mul hZ₂ hZ₁ (frobNorm_nonneg _) (by positivity); linarith)
      have hp1 : frobNorm (Z₁ * Z₁ * Z₂) ≤ (1 / 4 : ℝ) * s ^ 4 :=
        le_trans (frobNorm_mul_le (Z₁ * Z₁) Z₂) (by
          have := mul_le_mul h11 hZ₂ (frobNorm_nonneg _) (sq_nonneg s); linarith)
      have hp2 : frobNorm (Z₁ * Z₂ * Z₁) ≤ (1 / 4 : ℝ) * s ^ 4 :=
        le_trans (frobNorm_mul_le (Z₁ * Z₂) Z₁) (by
          have := mul_le_mul h12 hZ₁ (frobNorm_nonneg _) (by positivity); linarith)
      have hp3 : frobNorm (Z₂ * Z₁ * Z₁) ≤ (1 / 4 : ℝ) * s ^ 4 :=
        le_trans (frobNorm_mul_le (Z₂ * Z₁) Z₁) (by
          have := mul_le_mul h21 hZ₁ (frobNorm_nonneg _) (by positivity); linarith)
      linarith [pow_nonneg hs0 4]
    have hc : frobNorm (Z₁ * Z₁ * Z₁ * Z₁) ≤ s ^ 4 := by
      have : Z₁ * Z₁ * Z₁ * Z₁ = Z₁ ^ 4 := by rw [pow_succ, pow_succ, pow_two]
      rw [this]
      exact le_trans (frobNorm_pow_le Z₁ 4 (by omega)) (pow_le_pow_left₀ (frobNorm_nonneg Z₁) hZ₁ 4)
    linarith [pow_nonneg hs0 4]
  exact le_trans (frobNorm_add_le _ _) (by linarith [pow_nonneg hs0 4])

/-! ## Part 5: 4-Factor Plaquette BCH Curvature Layers & Vertices (`V₂, V₃, V₄`) -/

/-- 1st-order 4-factor BCH curvature term `F₁(A, B, C, D) = (A + B) + (C + D)`. -/
def bch4Term1 {N : ℕ} (A B C D : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (A + B) + (C + D)

/-- 2nd-order 4-factor BCH curvature term `F₂(A, B, C, D) = (1/2)[A, B] + (1/2)[C, D] + (1/2)[A+B, C+D]`. -/
def bch4Term2 {N : ℕ} (A B C D : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  bch2Term2 A B + bch2Term2 C D + bch2Term2 (A + B) (C + D)

/-- 3rd-order 4-factor BCH curvature term `F₃(A, B, C, D)`. -/
def bch4Term3 {N : ℕ} (A B C D : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  bch2Term3 A B + bch2Term3 C D +
    (1 / 2 : ℂ) • (lieBracket (A + B) (bch2Term2 C D) + lieBracket (bch2Term2 A B) (C + D)) +
    bch2Term3 (A + B) (C + D)

/-- 4th-order 4-factor BCH curvature term `F₄(A, B, C, D)`. -/
def bch4Term4 {N : ℕ} (A B C D : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  bch2Term4 A B + bch2Term4 C D +
    (1 / 2 : ℂ) • (lieBracket (A + B) (bch2Term3 C D) +
      lieBracket (bch2Term2 A B) (bch2Term2 C D) +
      lieBracket (bch2Term3 A B) (C + D)) +
    (1 / 12 : ℂ) • (lieBracket (bch2Term2 A B - bch2Term2 C D) (lieBracket (A + B) (C + D)) +
      lieBracket ((A + B) - (C + D))
        (lieBracket (A + B) (bch2Term2 C D) + lieBracket (bch2Term2 A B) (C + D))) +
    bch2Term4 (A + B) (C + D)

/-- Linearized plaquette curvature `F₁ = X₁ + X₂ - X₃ - X₄`. -/
def plaqCurv1 {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  X₁ + X₂ - X₃ - X₄

/-- Quadratic non-Abelian plaquette commutator curvature `F₂`. -/
def plaqCurv2 {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  bch4Term2 X₁ X₂ (-X₃) (-X₄)

/-- Cubic nested-commutator plaquette curvature `F₃`. -/
def plaqCurv3 {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  bch4Term3 X₁ X₂ (-X₃) (-X₄)

/-- Quartic triple-commutator plaquette curvature `F₄`. -/
def plaqCurv4 {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  bch4Term4 X₁ X₂ (-X₃) (-X₄)

/-- Quadratic kinetic Wilson plaquette density `V₂ = (1 / (2 N)) ‖F₁‖_F²`. -/
def plaqVertex2 {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((1 : ℝ) / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (plaqCurv1 X₁ X₂ X₃ X₄)

/-- Cubic 3-gluon commutator vertex `V₃ = (1 / N) ⟨F₁, F₂⟩_F` in the Wilson plaquette density. -/
def plaqVertex3 {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((1 : ℝ) / (N : ℝ)) * frobInner (plaqCurv1 X₁ X₂ X₃ X₄) (plaqCurv2 X₁ X₂ X₃ X₄)

/-- Quartic 4-gluon commutator & Wilson-cosine vertex
    `V₄ = (1 / (2 N)) ‖F₂‖_F² + (1 / N) ⟨F₁, F₃⟩_F - (1 / (24 N)) ‖F₁²‖_F²`. -/
def plaqVertex4 {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((1 : ℝ) / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (plaqCurv2 X₁ X₂ X₃ X₄) +
  ((1 : ℝ) / (N : ℝ)) * frobInner (plaqCurv1 X₁ X₂ X₃ X₄) (plaqCurv3 X₁ X₂ X₃ X₄) -
  ((1 : ℝ) / (24 * (N : ℝ))) *
    BalabanSmallField.frobNormSq (plaqCurv1 X₁ X₂ X₃ X₄ * plaqCurv1 X₁ X₂ X₃ X₄)

/-- Plaquette field-evaluated curvature layers and Wilson density vertices on a lattice field `A`. -/
def plaqFieldCurv1 {N : ℕ} (A : Link → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) :
    Matrix (Fin N) (Fin N) ℂ :=
  plaqCurv1 (A ⟨p.site, p.dir1⟩) (A ⟨shiftSite p.site p.dir1, p.dir2⟩)
    (A ⟨shiftSite p.site p.dir2, p.dir1⟩) (A ⟨p.site, p.dir2⟩)

def plaqFieldCurv2 {N : ℕ} (A : Link → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) :
    Matrix (Fin N) (Fin N) ℂ :=
  plaqCurv2 (A ⟨p.site, p.dir1⟩) (A ⟨shiftSite p.site p.dir1, p.dir2⟩)
    (A ⟨shiftSite p.site p.dir2, p.dir1⟩) (A ⟨p.site, p.dir2⟩)

def plaqFieldCurv3 {N : ℕ} (A : Link → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) :
    Matrix (Fin N) (Fin N) ℂ :=
  plaqCurv3 (A ⟨p.site, p.dir1⟩) (A ⟨shiftSite p.site p.dir1, p.dir2⟩)
    (A ⟨shiftSite p.site p.dir2, p.dir1⟩) (A ⟨p.site, p.dir2⟩)

def plaqFieldCurv4 {N : ℕ} (A : Link → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) :
    Matrix (Fin N) (Fin N) ℂ :=
  plaqCurv4 (A ⟨p.site, p.dir1⟩) (A ⟨shiftSite p.site p.dir1, p.dir2⟩)
    (A ⟨shiftSite p.site p.dir2, p.dir1⟩) (A ⟨p.site, p.dir2⟩)

def plaqFieldVertex2 {N : ℕ} (A : Link → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) : ℝ :=
  plaqVertex2 (A ⟨p.site, p.dir1⟩) (A ⟨shiftSite p.site p.dir1, p.dir2⟩)
    (A ⟨shiftSite p.site p.dir2, p.dir1⟩) (A ⟨p.site, p.dir2⟩)

def plaqFieldVertex3 {N : ℕ} (A : Link → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) : ℝ :=
  plaqVertex3 (A ⟨p.site, p.dir1⟩) (A ⟨shiftSite p.site p.dir1, p.dir2⟩)
    (A ⟨shiftSite p.site p.dir2, p.dir1⟩) (A ⟨p.site, p.dir2⟩)

def plaqFieldVertex4 {N : ℕ} (A : Link → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) : ℝ :=
  plaqVertex4 (A ⟨p.site, p.dir1⟩) (A ⟨shiftSite p.site p.dir1, p.dir2⟩)
    (A ⟨shiftSite p.site p.dir2, p.dir1⟩) (A ⟨p.site, p.dir2⟩)

lemma bch4Term1_eq_plaqCurv1 {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) :
    bch4Term1 X₁ X₂ (-X₃) (-X₄) = plaqCurv1 X₁ X₂ X₃ X₄ := by
  unfold bch4Term1 plaqCurv1; abel

lemma isInsuN_bch4Terms {N : ℕ} {A B C D : Matrix (Fin N) (Fin N) ℂ}
    (hA : LoopEquations.IsInsuN A) (hB : LoopEquations.IsInsuN B)
    (hC : LoopEquations.IsInsuN C) (hD : LoopEquations.IsInsuN D) :
    LoopEquations.IsInsuN (bch4Term1 A B C D) ∧
    LoopEquations.IsInsuN (bch4Term2 A B C D) ∧
    LoopEquations.IsInsuN (bch4Term3 A B C D) ∧
    LoopEquations.IsInsuN (bch4Term4 A B C D) := by
  have hAB := isInsuN_add hA hB
  have hCD := isInsuN_add hC hD
  have hP2 := isInsuN_bch2Term2 hA hB
  have hQ2 := isInsuN_bch2Term2 hC hD
  have hP3 := isInsuN_bch2Term3 hA hB
  have hQ3 := isInsuN_bch2Term3 hC hD
  have hP4 := isInsuN_bch2Term4 hA hB
  have hQ4 := isInsuN_bch2Term4 hC hD
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have h12 : (1 / 12 : ℂ) = ((1 / 12 : ℝ) : ℂ) := by norm_num
  refine ⟨isInsuN_add hAB hCD,
    isInsuN_add (isInsuN_add hP2 hQ2) (isInsuN_bch2Term2 hAB hCD),
    ?_, ?_⟩
  · unfold bch4Term3
    rw [hhalf]
    exact isInsuN_add
      (isInsuN_add (isInsuN_add hP3 hQ3)
        (isInsuN_real_smul (1 / 2)
          (isInsuN_add (isInsuN_lieBracket hAB hQ2) (isInsuN_lieBracket hP2 hCD))))
      (isInsuN_bch2Term3 hAB hCD)
  · unfold bch4Term4
    rw [hhalf, h12]
    exact isInsuN_add
      (isInsuN_add
        (isInsuN_add (isInsuN_add hP4 hQ4)
          (isInsuN_real_smul (1 / 2)
            (isInsuN_add (isInsuN_add (isInsuN_lieBracket hAB hQ3) (isInsuN_lieBracket hP2 hQ2))
              (isInsuN_lieBracket hP3 hCD))))
        (isInsuN_real_smul (1 / 12)
          (isInsuN_add
            (isInsuN_lieBracket (isInsuN_sub hP2 hQ2) (isInsuN_lieBracket hAB hCD))
            (isInsuN_lieBracket (isInsuN_sub hAB hCD)
              (isInsuN_add (isInsuN_lieBracket hAB hQ2) (isInsuN_lieBracket hP2 hCD))))))
      (isInsuN_bch2Term4 hAB hCD)

/-- Pure algebraic decomposition of `bch2Poly4 (bch2Poly4 A B) (bch2Poly4 C D) - (F₁ + F₂ + F₃ + F₄)`
    into 11 degree-`≥ 5` Lie-bracket remainder terms. -/
lemma bch2_comp_sub_bch4_eq {N : ℕ} (A B C D : Matrix (Fin N) (Fin N) ℂ) :
    let P := bch2Poly4 A B
    let Q := bch2Poly4 C D
    let P₁ := bch2Term1 A B
    let P₂ := bch2Term2 A B
    let P₃ := bch2Term3 A B
    let P₄ := bch2Term4 A B
    let Q₁ := bch2Term1 C D
    let Q₂ := bch2Term2 C D
    let Q₃ := bch2Term3 C D
    let Q₄ := bch2Term4 C D
    let Pge₂ := P₂ + P₃ + P₄
    let Pge₃ := P₃ + P₄
    let Qge₂ := Q₂ + Q₃ + Q₄
    let Qge₃ := Q₃ + Q₄
    let R2_br := lieBracket P₁ Q₄ + lieBracket P₂ Qge₃ + lieBracket P₃ Qge₂ + lieBracket P₄ Q
    let Br_ge4 := lieBracket P₁ Qge₃ + lieBracket P₂ Qge₂ + lieBracket Pge₃ Q
    let Br_ge3 := lieBracket P₁ Qge₂ + lieBracket Pge₂ Q
    let R3_br := lieBracket (P₁ - Q₁) Br_ge4 + lieBracket (P₂ - Q₂) Br_ge3 +
        lieBracket (Pge₃ - Qge₃) (lieBracket P Q)
    let R4_br := lieBracket Qge₂ (lieBracket P (lieBracket P Q)) +
        lieBracket Q₁ (lieBracket Pge₂ (lieBracket P Q)) +
        lieBracket Q₁ (lieBracket P₁ (lieBracket Pge₂ Q)) +
        lieBracket Q₁ (lieBracket P₁ (lieBracket P₁ Qge₂))
    let F := bch4Term1 A B C D + bch4Term2 A B C D + bch4Term3 A B C D + bch4Term4 A B C D
    bch2Poly4 P Q - F =
      (1 / 2 : ℂ) • R2_br + (1 / 12 : ℂ) • R3_br + (-(1 / 24 : ℂ)) • R4_br := by
  intro P Q P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ Pge₂ Pge₃ Qge₂ Qge₃ R2_br Br_ge4 Br_ge3 R3_br R4_br F
  have hP_eq : P = P₁ + Pge₂ := by dsimp only [P, bch2Poly4, P₁, Pge₂, P₂, P₃, P₄]; abel
  have hQ_eq : Q = Q₁ + Qge₂ := by dsimp only [Q, bch2Poly4, Q₁, Qge₂, Q₂, Q₃, Q₄]; abel
  have hBr_split1 : lieBracket P Q = lieBracket P₁ Q₁ + Br_ge3 := by
    rw [hP_eq, lieBracket_add_left, hQ_eq, lieBracket_add_right]
    dsimp only [Br_ge3]; rw [← hQ_eq]; abel
  have hBr_split2 : lieBracket P Q =
      lieBracket P₁ Q₁ + (lieBracket P₁ Q₂ + lieBracket P₂ Q₁) + Br_ge4 := by
    have hP12 : P = P₁ + P₂ + Pge₃ := by dsimp only [P, bch2Poly4, P₁, P₂, Pge₃, P₃, P₄]; abel
    have hQ12 : Q = Q₁ + Q₂ + Qge₃ := by dsimp only [Q, bch2Poly4, Q₁, Q₂, Qge₃, Q₃, Q₄]; abel
    calc lieBracket P Q
        = lieBracket P₁ Q + lieBracket P₂ Q + lieBracket Pge₃ Q := by
          rw [hP12, lieBracket_add_left, lieBracket_add_left]
      _ = (lieBracket P₁ Q₁ + lieBracket P₁ Q₂ + lieBracket P₁ Qge₃) +
          (lieBracket P₂ Q₁ + lieBracket P₂ Qge₂) + lieBracket Pge₃ Q := by
          have h1 : lieBracket P₁ Q = lieBracket P₁ Q₁ + lieBracket P₁ Q₂ + lieBracket P₁ Qge₃ := by
            rw [hQ12, lieBracket_add_right, lieBracket_add_right]
          have h2 : lieBracket P₂ Q = lieBracket P₂ Q₁ + lieBracket P₂ Qge₂ := by
            rw [hQ_eq, lieBracket_add_right]
          rw [h1, h2]
      _ = lieBracket P₁ Q₁ + (lieBracket P₁ Q₂ + lieBracket P₂ Q₁) + Br_ge4 := by
          dsimp only [Br_ge4]; abel
  have hBr_split3 : lieBracket P Q =
      lieBracket P₁ Q₁ + (lieBracket P₁ Q₂ + lieBracket P₂ Q₁) +
      (lieBracket P₁ Q₃ + lieBracket P₂ Q₂ + lieBracket P₃ Q₁) + R2_br := by
    have hP34 : Pge₃ = P₃ + P₄ := rfl
    have hQ34 : Qge₃ = Q₃ + Q₄ := rfl
    rw [hBr_split2]
    dsimp only [Br_ge4, R2_br]
    have h1 : lieBracket P₁ Qge₃ = lieBracket P₁ Q₃ + lieBracket P₁ Q₄ := by
      rw [hQ34, lieBracket_add_right]
    have h2 : lieBracket P₂ Qge₂ = lieBracket P₂ Q₂ + lieBracket P₂ Qge₃ := by
      have : Qge₂ = Q₂ + Qge₃ := by dsimp only [Qge₂, Qge₃]; abel
      rw [this, lieBracket_add_right]
    have h3 : lieBracket Pge₃ Q = lieBracket P₃ Q₁ + lieBracket P₃ Qge₂ + lieBracket P₄ Q := by
      rw [hP34, lieBracket_add_left, hQ_eq, lieBracket_add_right, ← hQ_eq]
    rw [h1, h2, h3]; abel
  have hT3_split : lieBracket (P - Q) (lieBracket P Q) =
      lieBracket (P₁ - Q₁) (lieBracket P₁ Q₁) +
      (lieBracket (P₂ - Q₂) (lieBracket P₁ Q₁) +
        lieBracket (P₁ - Q₁) (lieBracket P₁ Q₂ + lieBracket P₂ Q₁)) + R3_br := by
    have hsub : P - Q = (P₁ - Q₁) + (P₂ - Q₂) + (Pge₃ - Qge₃) := by
      dsimp only [P, Q, bch2Poly4, P₁, P₂, Pge₃, P₃, P₄, Q₁, Q₂, Qge₃, Q₃, Q₄]; abel
    calc lieBracket (P - Q) (lieBracket P Q)
        = lieBracket (P₁ - Q₁) (lieBracket P Q) + lieBracket (P₂ - Q₂) (lieBracket P Q) +
            lieBracket (Pge₃ - Qge₃) (lieBracket P Q) := by
          rw [hsub, lieBracket_add_left, lieBracket_add_left]
      _ = (lieBracket (P₁ - Q₁) (lieBracket P₁ Q₁) +
            lieBracket (P₁ - Q₁) (lieBracket P₁ Q₂ + lieBracket P₂ Q₁) +
            lieBracket (P₁ - Q₁) Br_ge4) +
          (lieBracket (P₂ - Q₂) (lieBracket P₁ Q₁) + lieBracket (P₂ - Q₂) Br_ge3) +
          lieBracket (Pge₃ - Qge₃) (lieBracket P Q) := by
          conv_lhs =>
            arg 1; arg 1; rw [hBr_split2, lieBracket_add_right, lieBracket_add_right]
          conv_lhs =>
            arg 1; arg 2; rw [hBr_split1, lieBracket_add_right]
      _ = _ := by dsimp only [R3_br]; abel
  have hT4_split : lieBracket Q (lieBracket P (lieBracket P Q)) =
      lieBracket Q₁ (lieBracket P₁ (lieBracket P₁ Q₁)) + R4_br := by
    calc lieBracket Q (lieBracket P (lieBracket P Q))
        = lieBracket Q₁ (lieBracket P (lieBracket P Q)) +
            lieBracket Qge₂ (lieBracket P (lieBracket P Q)) := by
          rw [hQ_eq, lieBracket_add_left, ← hQ_eq]
      _ = lieBracket Q₁ (lieBracket P₁ (lieBracket P Q)) +
            lieBracket Q₁ (lieBracket Pge₂ (lieBracket P Q)) +
            lieBracket Qge₂ (lieBracket P (lieBracket P Q)) := by
          conv_lhs => arg 1; rw [hP_eq, lieBracket_add_left, lieBracket_add_right, ← hP_eq]
      _ = lieBracket Q₁ (lieBracket P₁ (lieBracket P₁ Q)) +
            lieBracket Q₁ (lieBracket P₁ (lieBracket Pge₂ Q)) +
            lieBracket Q₁ (lieBracket Pge₂ (lieBracket P Q)) +
            lieBracket Qge₂ (lieBracket P (lieBracket P Q)) := by
          conv_lhs => arg 1; arg 1; rw [hP_eq, lieBracket_add_left, lieBracket_add_right, lieBracket_add_right]
      _ = lieBracket Q₁ (lieBracket P₁ (lieBracket P₁ Q₁)) +
            lieBracket Q₁ (lieBracket P₁ (lieBracket P₁ Qge₂)) +
            lieBracket Q₁ (lieBracket P₁ (lieBracket Pge₂ Q)) +
            lieBracket Q₁ (lieBracket Pge₂ (lieBracket P Q)) +
            lieBracket Qge₂ (lieBracket P (lieBracket P Q)) := by
          conv_lhs => arg 1; arg 1; arg 1; rw [hQ_eq, lieBracket_add_right, lieBracket_add_right, lieBracket_add_right]
      _ = _ := by dsimp only [R4_br]; abel
  unfold bch2Poly4 bch2Term1 bch2Term2 bch2Term3 bch2Term4
  rw [hT4_split, hT3_split, hBr_split3]
  dsimp only [F, bch4Term1, bch4Term2, bch4Term3, bch4Term4]
  have hPsum : P = P₁ + P₂ + P₃ + P₄ := rfl
  have hQsum : Q = Q₁ + Q₂ + Q₃ + Q₄ := rfl
  conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [hPsum, hQsum]
  dsimp only [P₁, P₂, P₃, P₄, Q₁, Q₂, Q₃, Q₄, bch2Term1, bch2Term2, bch2Term3, bch2Term4]
  simp only [smul_add]
  abel

/-- Layer-by-layer Frobenius norm bounds on `bch2Poly4 A B` for `‖A‖_F, ‖B‖_F ≤ δ ≤ 1 / 4`. -/
lemma frobNorm_bch2_layers_le {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (A B : Matrix (Fin N) (Fin N) ℂ) (hA : frobNorm A ≤ δ) (hB : frobNorm B ≤ δ) :
    frobNorm (bch2Term1 A B) ≤ 2 * δ ∧
    frobNorm (bch2Term2 A B) ≤ δ ^ 2 ∧
    frobNorm (bch2Term3 A B) ≤ (2 / 3 : ℝ) * δ ^ 3 ∧
    frobNorm (bch2Term4 A B) ≤ (1 / 3 : ℝ) * δ ^ 4 ∧
    frobNorm (bch2Term3 A B + bch2Term4 A B) ≤ (3 / 4 : ℝ) * δ ^ 3 ∧
    frobNorm (bch2Term2 A B + bch2Term3 A B + bch2Term4 A B) ≤ (6 / 5 : ℝ) * δ ^ 2 ∧
    frobNorm (bch2Poly4 A B) ≤ (23 / 10 : ℝ) * δ := by
  have h1 : frobNorm (bch2Term1 A B) ≤ 2 * δ :=
    le_trans (frobNorm_bch2Term1_le A B) (by linarith)
  have h2 : frobNorm (bch2Term2 A B) ≤ δ ^ 2 := by
    have := le_trans (frobNorm_bch2Term2_le A B)
      (mul_le_mul hA hB (frobNorm_nonneg B) hδ0)
    linarith
  have h3 : frobNorm (bch2Term3 A B) ≤ (2 / 3 : ℝ) * δ ^ 3 := by
    have hb := frobNorm_bch2Term3_le A B
    have hab : frobNorm A * frobNorm B ≤ δ ^ 2 := by
      have := mul_le_mul hA hB (frobNorm_nonneg B) hδ0; linarith
    have hs : frobNorm A + frobNorm B ≤ 2 * δ := by linarith
    have hm := mul_le_mul hs hab (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)) (by positivity)
    linarith
  have h4 : frobNorm (bch2Term4 A B) ≤ (1 / 3 : ℝ) * δ ^ 4 := by
    have hb := frobNorm_bch2Term4_le A B
    have ha2 : frobNorm A ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg A) hA 2
    have hb2 : frobNorm B ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg B) hB 2
    have hm := mul_le_mul ha2 hb2 (sq_nonneg _) (sq_nonneg δ)
    nlinarith
  have hge3 : frobNorm (bch2Term3 A B + bch2Term4 A B) ≤ (3 / 4 : ℝ) * δ ^ 3 := by
    have ht := frobNorm_add_le (bch2Term3 A B) (bch2Term4 A B)
    have h43 : δ ^ 4 ≤ (1 / 4 : ℝ) * δ ^ 3 := by
      calc δ ^ 4 = δ * δ ^ 3 := by ring
        _ ≤ (1 / 4 : ℝ) * δ ^ 3 := mul_le_mul_of_nonneg_right hδ (pow_nonneg hδ0 3)
    linarith
  have hge2 : frobNorm (bch2Term2 A B + bch2Term3 A B + bch2Term4 A B) ≤ (6 / 5 : ℝ) * δ ^ 2 := by
    have ht := BalabanBlockSpin.frobNorm_add3_le (bch2Term2 A B) (bch2Term3 A B) (bch2Term4 A B)
    have h32 : δ ^ 3 ≤ (1 / 4 : ℝ) * δ ^ 2 := by
      calc δ ^ 3 = δ * δ ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg δ)
    have h42 : δ ^ 4 ≤ (1 / 16 : ℝ) * δ ^ 2 := by
      have hd2 : δ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
      calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg δ)
        _ = (1 / 16 : ℝ) * δ ^ 2 := by ring
    linarith [sq_nonneg δ]
  have hall : frobNorm (bch2Poly4 A B) ≤ (23 / 10 : ℝ) * δ := by
    have heq : bch2Poly4 A B = bch2Term1 A B + (bch2Term2 A B + bch2Term3 A B + bch2Term4 A B) := by
      unfold bch2Poly4; abel
    rw [heq]
    have ht := frobNorm_add_le (bch2Term1 A B) (bch2Term2 A B + bch2Term3 A B + bch2Term4 A B)
    have h21 : δ ^ 2 ≤ (1 / 4 : ℝ) * δ := by nlinarith
    linarith
  exact ⟨h1, h2, h3, h4, hge3, hge2, hall⟩

lemma frobNorm_bch2Poly4_le_two {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ)
    (hP : frobNorm P ≤ 5 / 8) (hQ : frobNorm Q ≤ 5 / 8) :
    frobNorm (bch2Poly4 P Q) ≤ 2 := by
  have hPQ : frobNorm P + frobNorm Q ≤ 5 / 4 := by linarith
  have h1 := frobNorm_bch2Term1_le P Q
  have h2 := frobNorm_bch2Term2_le P Q
  have h3 := frobNorm_bch2Term3_le P Q
  have h4 := frobNorm_bch2Term4_le P Q
  have hmul : frobNorm P * frobNorm Q ≤ (5 / 8 : ℝ) ^ 2 :=
    le_trans (mul_le_mul hP hQ (frobNorm_nonneg Q) (by norm_num)) (by norm_num)
  have hp2 : frobNorm P ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg P) hP 2
  have hq2 : frobNorm Q ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg Q) hQ 2
  have hpq2 : frobNorm P ^ 2 * frobNorm Q ^ 2 ≤ (5 / 8 : ℝ) ^ 4 :=
    le_trans (mul_le_mul hp2 hq2 (sq_nonneg _) (by positivity)) (by norm_num)
  have h3b : (1 / 3 : ℝ) * (frobNorm P + frobNorm Q) * (frobNorm P * frobNorm Q) ≤
      (1 / 3 : ℝ) * (5 / 4 : ℝ) * (5 / 8 : ℝ) ^ 2 := by
    have := mul_le_mul hPQ hmul (mul_nonneg (frobNorm_nonneg P) (frobNorm_nonneg Q)) (by norm_num)
    linarith
  have htri : frobNorm (bch2Poly4 P Q) ≤
      frobNorm (bch2Term1 P Q) + frobNorm (bch2Term2 P Q) +
      frobNorm (bch2Term3 P Q) + frobNorm (bch2Term4 P Q) := by
    unfold bch2Poly4
    linarith [frobNorm_add_le (bch2Term1 P Q + bch2Term2 P Q + bch2Term3 P Q) (bch2Term4 P Q),
      BalabanBlockSpin.frobNorm_add3_le (bch2Term1 P Q) (bch2Term2 P Q) (bch2Term3 P Q)]
  linarith

/-- Quantitative norm bound on `bch2Poly4 (bch2Poly4 A B) (bch2Poly4 C D) - (F₁ + F₂ + F₃ + F₄)`
    for `0 ≤ δ ≤ 1 / 4`. -/
lemma frobNorm_bch2_comp_sub_bch4_le {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (A B C D : Matrix (Fin N) (Fin N) ℂ)
    (hA : frobNorm A ≤ δ) (hB : frobNorm B ≤ δ)
    (hC : frobNorm C ≤ δ) (hD : frobNorm D ≤ δ) :
    let P := bch2Poly4 A B
    let Q := bch2Poly4 C D
    let F := bch4Term1 A B C D + bch4Term2 A B C D + bch4Term3 A B C D + bch4Term4 A B C D
    frobNorm P ≤ (5 / 2 : ℝ) * δ ∧
    frobNorm Q ≤ (5 / 2 : ℝ) * δ ∧
    frobNorm (bch2Poly4 P Q) ≤ 2 ∧
    frobNorm (bch2Poly4 P Q - F) ≤ 32 * δ ^ 5 := by
  intro P Q F
  set P₁ := bch2Term1 A B
  set P₂ := bch2Term2 A B
  set P₃ := bch2Term3 A B
  set P₄ := bch2Term4 A B
  set Q₁ := bch2Term1 C D
  set Q₂ := bch2Term2 C D
  set Q₃ := bch2Term3 C D
  set Q₄ := bch2Term4 C D
  set Pge₂ := P₂ + P₃ + P₄
  set Pge₃ := P₃ + P₄
  set Qge₂ := Q₂ + Q₃ + Q₄
  set Qge₃ := Q₃ + Q₄
  obtain ⟨hP₁, hP₂, hP₃, hP₄, hPge₃, hPge₂, hP⟩ := frobNorm_bch2_layers_le hδ0 hδ A B hA hB
  obtain ⟨hQ₁, hQ₂, hQ₃, hQ₄, hQge₃, hQge₂, hQ⟩ := frobNorm_bch2_layers_le hδ0 hδ C D hC hD
  have hP52 : frobNorm P ≤ (5 / 2 : ℝ) * δ := by linarith only [hP, hδ0]
  have hQ52 : frobNorm Q ≤ (5 / 2 : ℝ) * δ := by linarith only [hQ, hδ0]
  have hW_le2 : frobNorm (bch2Poly4 P Q) ≤ 2 :=
    frobNorm_bch2Poly4_le_two P Q (by linarith only [hP52, hδ]) (by linarith only [hQ52, hδ])
  refine ⟨hP52, hQ52, hW_le2, ?_⟩
  set R2_br := lieBracket P₁ Q₄ + lieBracket P₂ Qge₃ + lieBracket P₃ Qge₂ + lieBracket P₄ Q
  set Br_ge4 := lieBracket P₁ Qge₃ + lieBracket P₂ Qge₂ + lieBracket Pge₃ Q
  set Br_ge3 := lieBracket P₁ Qge₂ + lieBracket Pge₂ Q
  set R3_br := lieBracket (P₁ - Q₁) Br_ge4 + lieBracket (P₂ - Q₂) Br_ge3 +
      lieBracket (Pge₃ - Qge₃) (lieBracket P Q)
  set R4_br := lieBracket Qge₂ (lieBracket P (lieBracket P Q)) +
      lieBracket Q₁ (lieBracket Pge₂ (lieBracket P Q)) +
      lieBracket Q₁ (lieBracket P₁ (lieBracket Pge₂ Q)) +
      lieBracket Q₁ (lieBracket P₁ (lieBracket P₁ Qge₂))
  have hWF_eq : bch2Poly4 P Q - F =
      (1 / 2 : ℂ) • R2_br + (1 / 12 : ℂ) • R3_br + (-(1 / 24 : ℂ)) • R4_br :=
    bch2_comp_sub_bch4_eq A B C D
  rw [hWF_eq]
  have hb_br_pow : ∀ (U V : Matrix (Fin N) (Fin N) ℂ) (k₁ k₂ : ℕ) (a b c : ℝ),
      0 ≤ a → 0 ≤ b → 2 * a * b ≤ c →
      frobNorm U ≤ a * δ ^ k₁ → frobNorm V ≤ b * δ ^ k₂ →
      frobNorm (lieBracket U V) ≤ c * δ ^ (k₁ + k₂) := by
    intro U V k₁ k₂ a b c ha hb hab hU hV
    calc frobNorm (lieBracket U V)
        ≤ 2 * frobNorm U * frobNorm V := frobNorm_lieBracket_le U V
      _ ≤ 2 * (a * δ ^ k₁) * (b * δ ^ k₂) := by
          have hm := mul_le_mul hU hV (frobNorm_nonneg V) (mul_nonneg ha (pow_nonneg hδ0 k₁))
          linarith only [hm]
      _ = (2 * a * b) * δ ^ (k₁ + k₂) := by rw [pow_add]; ring
      _ ≤ c * δ ^ (k₁ + k₂) := mul_le_mul_of_nonneg_right hab (pow_nonneg hδ0 (k₁ + k₂))
  have hP₁' : frobNorm P₁ ≤ 2 * δ ^ 1 := by simpa only [pow_one] using hP₁
  have hQ₁' : frobNorm Q₁ ≤ 2 * δ ^ 1 := by simpa only [pow_one] using hQ₁
  have hP₂' : frobNorm P₂ ≤ 1 * δ ^ 2 := by simpa only [one_mul] using hP₂
  have hP' : frobNorm P ≤ (23 / 10 : ℝ) * δ ^ 1 := by simpa only [pow_one] using hP
  have hQ' : frobNorm Q ≤ (23 / 10 : ℝ) * δ ^ 1 := by simpa only [pow_one] using hQ
  have hd4_nn : 0 ≤ δ ^ 4 := pow_nonneg hδ0 4
  have hd3_nn : 0 ≤ δ ^ 3 := pow_nonneg hδ0 3
  have hd5_nn : 0 ≤ δ ^ 5 := pow_nonneg hδ0 5
  have hR2_b : frobNorm R2_br ≤ 7 * δ ^ 5 := by
    have htri : frobNorm R2_br ≤
        frobNorm (lieBracket P₁ Q₄) + frobNorm (lieBracket P₂ Qge₃) +
        frobNorm (lieBracket P₃ Qge₂) + frobNorm (lieBracket P₄ Q) := by
      have ha := frobNorm_add_le (lieBracket P₁ Q₄ + lieBracket P₂ Qge₃ + lieBracket P₃ Qge₂)
        (lieBracket P₄ Q)
      have hb := BalabanBlockSpin.frobNorm_add3_le (lieBracket P₁ Q₄)
        (lieBracket P₂ Qge₃) (lieBracket P₃ Qge₂)
      dsimp only [R2_br]
      linarith only [ha, hb]
    have t1 : frobNorm (lieBracket P₁ Q₄) ≤ (4 / 3 : ℝ) * δ ^ 5 :=
      hb_br_pow P₁ Q₄ 1 4 2 (1 / 3) (4 / 3) (by norm_num) (by norm_num) (by norm_num) hP₁' hQ₄
    have t2 : frobNorm (lieBracket P₂ Qge₃) ≤ (3 / 2 : ℝ) * δ ^ 5 :=
      hb_br_pow P₂ Qge₃ 2 3 1 (3 / 4) (3 / 2) (by norm_num) (by norm_num) (by norm_num) hP₂' hQge₃
    have t3 : frobNorm (lieBracket P₃ Qge₂) ≤ (8 / 5 : ℝ) * δ ^ 5 :=
      hb_br_pow P₃ Qge₂ 3 2 (2 / 3) (6 / 5) (8 / 5) (by norm_num) (by norm_num) (by norm_num) hP₃ hQge₂
    have t4 : frobNorm (lieBracket P₄ Q) ≤ (23 / 15 : ℝ) * δ ^ 5 :=
      hb_br_pow P₄ Q 4 1 (1 / 3) (23 / 10) (23 / 15) (by norm_num) (by norm_num) (by norm_num) hP₄ hQ'
    linarith only [htri, t1, t2, t3, t4, hd5_nn]
  have hBr4_b : frobNorm Br_ge4 ≤ 9 * δ ^ 4 := by
    have htri := BalabanBlockSpin.frobNorm_add3_le (lieBracket P₁ Qge₃) (lieBracket P₂ Qge₂) (lieBracket Pge₃ Q)
    have t1 : frobNorm (lieBracket P₁ Qge₃) ≤ 3 * δ ^ 4 :=
      hb_br_pow P₁ Qge₃ 1 3 2 (3 / 4) 3 (by norm_num) (by norm_num) (by norm_num) hP₁' hQge₃
    have t2 : frobNorm (lieBracket P₂ Qge₂) ≤ (12 / 5 : ℝ) * δ ^ 4 :=
      hb_br_pow P₂ Qge₂ 2 2 1 (6 / 5) (12 / 5) (by norm_num) (by norm_num) (by norm_num) hP₂' hQge₂
    have t3 : frobNorm (lieBracket Pge₃ Q) ≤ (69 / 20 : ℝ) * δ ^ 4 :=
      hb_br_pow Pge₃ Q 3 1 (3 / 4) (23 / 10) (69 / 20) (by norm_num) (by norm_num) (by norm_num) hPge₃ hQ'
    dsimp only [Br_ge4]
    linarith only [htri, t1, t2, t3, hd4_nn]
  have hBr3_b : frobNorm Br_ge3 ≤ 11 * δ ^ 3 := by
    have htri := frobNorm_add_le (lieBracket P₁ Qge₂) (lieBracket Pge₂ Q)
    have t1 : frobNorm (lieBracket P₁ Qge₂) ≤ (24 / 5 : ℝ) * δ ^ 3 :=
      hb_br_pow P₁ Qge₂ 1 2 2 (6 / 5) (24 / 5) (by norm_num) (by norm_num) (by norm_num) hP₁' hQge₂
    have t2 : frobNorm (lieBracket Pge₂ Q) ≤ (138 / 25 : ℝ) * δ ^ 3 :=
      hb_br_pow Pge₂ Q 2 1 (6 / 5) (23 / 10) (138 / 25) (by norm_num) (by norm_num) (by norm_num) hPge₂ hQ'
    dsimp only [Br_ge3]
    linarith only [htri, t1, t2, hd3_nn]
  have hBrPQ_s : frobNorm (lieBracket P Q) ≤ (106 / 10 : ℝ) * δ ^ 2 :=
    hb_br_pow P Q 1 1 (23 / 10) (23 / 10) (106 / 10) (by norm_num) (by norm_num) (by norm_num) hP' hQ'
  have hR3_b : frobNorm R3_br ≤ 148 * δ ^ 5 := by
    have htri := BalabanBlockSpin.frobNorm_add3_le
      (lieBracket (P₁ - Q₁) Br_ge4) (lieBracket (P₂ - Q₂) Br_ge3)
      (lieBracket (Pge₃ - Qge₃) (lieBracket P Q))
    have hd1 : frobNorm (P₁ - Q₁) ≤ 4 * δ ^ 1 := by
      have hsub := BalabanBlockSpin.frobNorm_sub_le P₁ Q₁
      rw [pow_one]; linarith only [hsub, hP₁, hQ₁]
    have hd2 : frobNorm (P₂ - Q₂) ≤ 2 * δ ^ 2 := by
      have hsub := BalabanBlockSpin.frobNorm_sub_le P₂ Q₂
      linarith only [hsub, hP₂, hQ₂]
    have hd3 : frobNorm (Pge₃ - Qge₃) ≤ (3 / 2 : ℝ) * δ ^ 3 := by
      have hsub := BalabanBlockSpin.frobNorm_sub_le Pge₃ Qge₃
      linarith only [hsub, hPge₃, hQge₃]
    have t1 : frobNorm (lieBracket (P₁ - Q₁) Br_ge4) ≤ 72 * δ ^ 5 :=
      hb_br_pow (P₁ - Q₁) Br_ge4 1 4 4 9 72 (by norm_num) (by norm_num) (by norm_num) hd1 hBr4_b
    have t2 : frobNorm (lieBracket (P₂ - Q₂) Br_ge3) ≤ 44 * δ ^ 5 :=
      hb_br_pow (P₂ - Q₂) Br_ge3 2 3 2 11 44 (by norm_num) (by norm_num) (by norm_num) hd2 hBr3_b
    have t3 : frobNorm (lieBracket (Pge₃ - Qge₃) (lieBracket P Q)) ≤ 32 * δ ^ 5 :=
      hb_br_pow (Pge₃ - Qge₃) (lieBracket P Q) 3 2 (3 / 2) (106 / 10) 32
        (by norm_num) (by norm_num) (by norm_num) hd3 hBrPQ_s
    dsimp only [R3_br]
    linarith only [htri, t1, t2, t3]
  have hR4_b : frobNorm R4_br ≤ 388 * δ ^ 5 := by
    have htri : frobNorm R4_br ≤
        frobNorm (lieBracket Qge₂ (lieBracket P (lieBracket P Q))) +
        frobNorm (lieBracket Q₁ (lieBracket Pge₂ (lieBracket P Q))) +
        frobNorm (lieBracket Q₁ (lieBracket P₁ (lieBracket Pge₂ Q))) +
        frobNorm (lieBracket Q₁ (lieBracket P₁ (lieBracket P₁ Qge₂))) := by
      have ha := frobNorm_add_le
        (lieBracket Qge₂ (lieBracket P (lieBracket P Q)) +
          lieBracket Q₁ (lieBracket Pge₂ (lieBracket P Q)) +
          lieBracket Q₁ (lieBracket P₁ (lieBracket Pge₂ Q)))
        (lieBracket Q₁ (lieBracket P₁ (lieBracket P₁ Qge₂)))
      have hb := BalabanBlockSpin.frobNorm_add3_le
        (lieBracket Qge₂ (lieBracket P (lieBracket P Q)))
        (lieBracket Q₁ (lieBracket Pge₂ (lieBracket P Q)))
        (lieBracket Q₁ (lieBracket P₁ (lieBracket Pge₂ Q)))
      dsimp only [R4_br]
      linarith only [ha, hb]
    have hPPQ_s : frobNorm (lieBracket P (lieBracket P Q)) ≤ 49 * δ ^ 3 :=
      hb_br_pow P (lieBracket P Q) 1 2 (23 / 10) (106 / 10) 49
        (by norm_num) (by norm_num) (by norm_num) hP' hBrPQ_s
    have t1_s : frobNorm (lieBracket Qge₂ (lieBracket P (lieBracket P Q))) ≤ 118 * δ ^ 5 :=
      hb_br_pow Qge₂ (lieBracket P (lieBracket P Q)) 2 3 (6 / 5) 49 118
        (by norm_num) (by norm_num) (by norm_num) hQge₂ hPPQ_s
    have hP2PQ_s : frobNorm (lieBracket Pge₂ (lieBracket P Q)) ≤ (255 / 10 : ℝ) * δ ^ 4 :=
      hb_br_pow Pge₂ (lieBracket P Q) 2 2 (6 / 5) (106 / 10) (255 / 10)
        (by norm_num) (by norm_num) (by norm_num) hPge₂ hBrPQ_s
    have t2_s : frobNorm (lieBracket Q₁ (lieBracket Pge₂ (lieBracket P Q))) ≤ 102 * δ ^ 5 :=
      hb_br_pow Q₁ (lieBracket Pge₂ (lieBracket P Q)) 1 4 2 (255 / 10) 102
        (by norm_num) (by norm_num) (by norm_num) hQ₁' hP2PQ_s
    have hP2Q' : frobNorm (lieBracket Pge₂ Q) ≤ (56 / 10 : ℝ) * δ ^ 3 :=
      hb_br_pow Pge₂ Q 2 1 (6 / 5) (23 / 10) (56 / 10)
        (by norm_num) (by norm_num) (by norm_num) hPge₂ hQ'
    have hP1P2Q' : frobNorm (lieBracket P₁ (lieBracket Pge₂ Q)) ≤ (224 / 10 : ℝ) * δ ^ 4 :=
      hb_br_pow P₁ (lieBracket Pge₂ Q) 1 3 2 (56 / 10) (224 / 10)
        (by norm_num) (by norm_num) (by norm_num) hP₁' hP2Q'
    have t3' : frobNorm (lieBracket Q₁ (lieBracket P₁ (lieBracket Pge₂ Q))) ≤ 90 * δ ^ 5 :=
      hb_br_pow Q₁ (lieBracket P₁ (lieBracket Pge₂ Q)) 1 4 2 (224 / 10) 90
        (by norm_num) (by norm_num) (by norm_num) hQ₁' hP1P2Q'
    have hP1Q2' : frobNorm (lieBracket P₁ Qge₂) ≤ (24 / 5 : ℝ) * δ ^ 3 :=
      hb_br_pow P₁ Qge₂ 1 2 2 (6 / 5) (24 / 5)
        (by norm_num) (by norm_num) (by norm_num) hP₁' hQge₂
    have hP1P1Q2' : frobNorm (lieBracket P₁ (lieBracket P₁ Qge₂)) ≤ (96 / 5 : ℝ) * δ ^ 4 :=
      hb_br_pow P₁ (lieBracket P₁ Qge₂) 1 3 2 (24 / 5) (96 / 5)
        (by norm_num) (by norm_num) (by norm_num) hP₁' hP1Q2'
    have t4' : frobNorm (lieBracket Q₁ (lieBracket P₁ (lieBracket P₁ Qge₂))) ≤ 77 * δ ^ 5 :=
      hb_br_pow Q₁ (lieBracket P₁ (lieBracket P₁ Qge₂)) 1 4 2 (96 / 5) 77
        (by norm_num) (by norm_num) (by norm_num) hQ₁' hP1P1Q2'
    linarith only [htri, t1_s, t2_s, t3', t4', hd5_nn]
  have htri_tot := BalabanBlockSpin.frobNorm_add3_le
    ((1 / 2 : ℂ) • R2_br) ((1 / 12 : ℂ) • R3_br) ((-(1 / 24 : ℂ)) • R4_br)
  rw [BalabanBlockSpin.frobNorm_smul, BalabanBlockSpin.frobNorm_smul,
    BalabanBlockSpin.frobNorm_smul] at htri_tot
  have hn2 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hn12 : ‖(1 / 12 : ℂ)‖ = (1 / 12 : ℝ) := by norm_num
  have hn24 : ‖(-(1 / 24 : ℂ))‖ = (1 / 24 : ℝ) := by norm_num
  rw [hn2, hn12, hn24] at htri_tot
  linarith only [htri_tot, hR2_b, hR3_b, hR4_b]

/-- Norm bounds on the four 4-factor BCH curvature layers `F₁, F₂, F₃, F₄`. -/
lemma frobNorm_bch4Terms_le {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (A B C D : Matrix (Fin N) (Fin N) ℂ)
    (hA : frobNorm A ≤ δ) (hB : frobNorm B ≤ δ)
    (hC : frobNorm C ≤ δ) (hD : frobNorm D ≤ δ) :
    frobNorm (bch4Term1 A B C D) ≤ 4 * δ ∧
    frobNorm (bch4Term2 A B C D) ≤ 6 * δ ^ 2 ∧
    frobNorm (bch4Term3 A B C D) ≤ (32 / 3 : ℝ) * δ ^ 3 ∧
    frobNorm (bch4Term4 A B C D) ≤ (53 / 3 : ℝ) * δ ^ 4 := by
  set P₁ := A + B
  set Q₁ := C + D
  set P₂ := bch2Term2 A B
  set Q₂ := bch2Term2 C D
  set P₃ := bch2Term3 A B
  set Q₃ := bch2Term3 C D
  set P₄ := bch2Term4 A B
  set Q₄ := bch2Term4 C D
  have hP₁ : frobNorm P₁ ≤ 2 * δ := le_trans (frobNorm_add_le A B) (by linarith)
  have hQ₁ : frobNorm Q₁ ≤ 2 * δ := le_trans (frobNorm_add_le C D) (by linarith)
  have hP₂ : frobNorm P₂ ≤ δ ^ 2 := by
    have := le_trans (frobNorm_bch2Term2_le A B) (mul_le_mul hA hB (frobNorm_nonneg B) hδ0); linarith
  have hQ₂ : frobNorm Q₂ ≤ δ ^ 2 := by
    have := le_trans (frobNorm_bch2Term2_le C D) (mul_le_mul hC hD (frobNorm_nonneg D) hδ0); linarith
  have hP₃ : frobNorm P₃ ≤ (2 / 3 : ℝ) * δ ^ 3 := by
    have h1 := frobNorm_bch2Term3_le A B
    have hab : frobNorm A * frobNorm B ≤ δ ^ 2 := by
      have := mul_le_mul hA hB (frobNorm_nonneg B) hδ0; linarith
    have hs : frobNorm A + frobNorm B ≤ 2 * δ := by linarith
    have hm := mul_le_mul hs hab (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)) (by positivity)
    linarith
  have hQ₃ : frobNorm Q₃ ≤ (2 / 3 : ℝ) * δ ^ 3 := by
    have h1 := frobNorm_bch2Term3_le C D
    have hcd : frobNorm C * frobNorm D ≤ δ ^ 2 := by
      have := mul_le_mul hC hD (frobNorm_nonneg D) hδ0; linarith
    have hs : frobNorm C + frobNorm D ≤ 2 * δ := by linarith
    have hm := mul_le_mul hs hcd (mul_nonneg (frobNorm_nonneg C) (frobNorm_nonneg D)) (by positivity)
    linarith
  have hP₄ : frobNorm P₄ ≤ (1 / 3 : ℝ) * δ ^ 4 := by
    have h1 := frobNorm_bch2Term4_le A B
    have ha2 : frobNorm A ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg A) hA 2
    have hb2 : frobNorm B ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg B) hB 2
    have hm := mul_le_mul ha2 hb2 (sq_nonneg _) (sq_nonneg δ)
    nlinarith
  have hQ₄ : frobNorm Q₄ ≤ (1 / 3 : ℝ) * δ ^ 4 := by
    have h1 := frobNorm_bch2Term4_le C D
    have hc2 : frobNorm C ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg C) hC 2
    have hd2 : frobNorm D ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg D) hD 2
    have hm := mul_le_mul hc2 hd2 (sq_nonneg _) (sq_nonneg δ)
    nlinarith
  have hb_br : ∀ (U V : Matrix (Fin N) (Fin N) ℂ) (a b : ℝ),
      0 ≤ a → 0 ≤ b → frobNorm U ≤ a → frobNorm V ≤ b →
      frobNorm (lieBracket U V) ≤ 2 * a * b := by
    intro U V a b ha hb hU hV
    have h1 := frobNorm_lieBracket_le U V
    have h2 := mul_le_mul hU hV (frobNorm_nonneg V) ha
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (frobNorm_add_le P₁ Q₁) (by linarith)
  · unfold bch4Term2
    have ht := BalabanBlockSpin.frobNorm_add3_le P₂ Q₂ (bch2Term2 P₁ Q₁)
    have hPQ : frobNorm (bch2Term2 P₁ Q₁) ≤ 4 * δ ^ 2 := by
      have := le_trans (frobNorm_bch2Term2_le P₁ Q₁)
        (mul_le_mul hP₁ hQ₁ (frobNorm_nonneg Q₁) (by positivity))
      linarith
    linarith
  · unfold bch4Term3
    have ht : frobNorm (P₃ + Q₃ + (1 / 2 : ℂ) • (lieBracket P₁ Q₂ + lieBracket P₂ Q₁) +
          bch2Term3 P₁ Q₁) ≤
        frobNorm P₃ + frobNorm Q₃ +
        (1 / 2 : ℝ) * (frobNorm (lieBracket P₁ Q₂) + frobNorm (lieBracket P₂ Q₁)) +
        frobNorm (bch2Term3 P₁ Q₁) := by
      have h1 := frobNorm_add_le (P₃ + Q₃ + (1 / 2 : ℂ) • (lieBracket P₁ Q₂ + lieBracket P₂ Q₁))
        (bch2Term3 P₁ Q₁)
      have h2 := BalabanBlockSpin.frobNorm_add3_le P₃ Q₃
        ((1 / 2 : ℂ) • (lieBracket P₁ Q₂ + lieBracket P₂ Q₁))
      rw [BalabanBlockSpin.frobNorm_smul] at h2
      have hn : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hn] at h2
      have h3 := frobNorm_add_le (lieBracket P₁ Q₂) (lieBracket P₂ Q₁)
      linarith
    have h12 : frobNorm (lieBracket P₁ Q₂) ≤ 4 * δ ^ 3 := by
      have := hb_br P₁ Q₂ (2 * δ) (δ ^ 2) (by positivity) (by positivity) hP₁ hQ₂; linarith
    have h21 : frobNorm (lieBracket P₂ Q₁) ≤ 4 * δ ^ 3 := by
      have := hb_br P₂ Q₁ (δ ^ 2) (2 * δ) (by positivity) (by positivity) hP₂ hQ₁; linarith
    have h3PQ : frobNorm (bch2Term3 P₁ Q₁) ≤ (16 / 3 : ℝ) * δ ^ 3 := by
      have h1 := frobNorm_bch2Term3_le P₁ Q₁
      have hpq : frobNorm P₁ * frobNorm Q₁ ≤ 4 * δ ^ 2 := by
        have := mul_le_mul hP₁ hQ₁ (frobNorm_nonneg Q₁) (by positivity); linarith
      have hs : frobNorm P₁ + frobNorm Q₁ ≤ 4 * δ := by linarith
      have hm := mul_le_mul hs hpq (mul_nonneg (frobNorm_nonneg P₁) (frobNorm_nonneg Q₁)) (by positivity)
      linarith
    linarith
  · unfold bch4Term4
    have ht : frobNorm (P₄ + Q₄ +
          (1 / 2 : ℂ) • (lieBracket P₁ Q₃ + lieBracket P₂ Q₂ + lieBracket P₃ Q₁) +
          (1 / 12 : ℂ) • (lieBracket (P₂ - Q₂) (lieBracket P₁ Q₁) +
            lieBracket (P₁ - Q₁) (lieBracket P₁ Q₂ + lieBracket P₂ Q₁)) +
          bch2Term4 P₁ Q₁) ≤
        frobNorm P₄ + frobNorm Q₄ +
        (1 / 2 : ℝ) * (frobNorm (lieBracket P₁ Q₃) + frobNorm (lieBracket P₂ Q₂) +
          frobNorm (lieBracket P₃ Q₁)) +
        (1 / 12 : ℝ) * (frobNorm (lieBracket (P₂ - Q₂) (lieBracket P₁ Q₁)) +
          frobNorm (lieBracket (P₁ - Q₁) (lieBracket P₁ Q₂ + lieBracket P₂ Q₁))) +
        frobNorm (bch2Term4 P₁ Q₁) := by
      have h1 := frobNorm_add_le
        (P₄ + Q₄ + (1 / 2 : ℂ) • (lieBracket P₁ Q₃ + lieBracket P₂ Q₂ + lieBracket P₃ Q₁) +
          (1 / 12 : ℂ) • (lieBracket (P₂ - Q₂) (lieBracket P₁ Q₁) +
            lieBracket (P₁ - Q₁) (lieBracket P₁ Q₂ + lieBracket P₂ Q₁)))
        (bch2Term4 P₁ Q₁)
      have h2 := frobNorm_add_le
        (P₄ + Q₄ + (1 / 2 : ℂ) • (lieBracket P₁ Q₃ + lieBracket P₂ Q₂ + lieBracket P₃ Q₁))
        ((1 / 12 : ℂ) • (lieBracket (P₂ - Q₂) (lieBracket P₁ Q₁) +
          lieBracket (P₁ - Q₁) (lieBracket P₁ Q₂ + lieBracket P₂ Q₁)))
      have h3 := BalabanBlockSpin.frobNorm_add3_le P₄ Q₄
        ((1 / 2 : ℂ) • (lieBracket P₁ Q₃ + lieBracket P₂ Q₂ + lieBracket P₃ Q₁))
      rw [BalabanBlockSpin.frobNorm_smul] at h2 h3
      have hn2 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      have hn12 : ‖(1 / 12 : ℂ)‖ = (1 / 12 : ℝ) := by norm_num
      rw [hn12] at h2; rw [hn2] at h3
      have h4 := BalabanBlockSpin.frobNorm_add3_le (lieBracket P₁ Q₃) (lieBracket P₂ Q₂) (lieBracket P₃ Q₁)
      have h5 := frobNorm_add_le (lieBracket (P₂ - Q₂) (lieBracket P₁ Q₁))
        (lieBracket (P₁ - Q₁) (lieBracket P₁ Q₂ + lieBracket P₂ Q₁))
      linarith
    have ha1 : frobNorm (lieBracket P₁ Q₃) ≤ (8 / 3 : ℝ) * δ ^ 4 := by
      have := hb_br P₁ Q₃ (2 * δ) ((2 / 3 : ℝ) * δ ^ 3) (by positivity) (by positivity) hP₁ hQ₃
      linarith
    have ha2 : frobNorm (lieBracket P₂ Q₂) ≤ 2 * δ ^ 4 := by
      have := hb_br P₂ Q₂ (δ ^ 2) (δ ^ 2) (by positivity) (by positivity) hP₂ hQ₂; linarith
    have ha3 : frobNorm (lieBracket P₃ Q₁) ≤ (8 / 3 : ℝ) * δ ^ 4 := by
      have := hb_br P₃ Q₁ ((2 / 3 : ℝ) * δ ^ 3) (2 * δ) (by positivity) (by positivity) hP₃ hQ₁
      linarith
    have hb1 : frobNorm (lieBracket (P₂ - Q₂) (lieBracket P₁ Q₁)) ≤ 32 * δ ^ 4 := by
      have hd : frobNorm (P₂ - Q₂) ≤ 2 * δ ^ 2 :=
        le_trans (BalabanBlockSpin.frobNorm_sub_le P₂ Q₂) (by linarith)
      have hbr : frobNorm (lieBracket P₁ Q₁) ≤ 8 * δ ^ 2 := by
        have := hb_br P₁ Q₁ (2 * δ) (2 * δ) (by positivity) (by positivity) hP₁ hQ₁; linarith
      have := hb_br _ _ (2 * δ ^ 2) (8 * δ ^ 2) (by positivity) (by positivity) hd hbr
      linarith
    have hb2 : frobNorm (lieBracket (P₁ - Q₁) (lieBracket P₁ Q₂ + lieBracket P₂ Q₁)) ≤ 64 * δ ^ 4 := by
      have hd : frobNorm (P₁ - Q₁) ≤ 4 * δ :=
        le_trans (BalabanBlockSpin.frobNorm_sub_le P₁ Q₁) (by linarith)
      have h12 : frobNorm (lieBracket P₁ Q₂) ≤ 4 * δ ^ 3 := by
        have := hb_br P₁ Q₂ (2 * δ) (δ ^ 2) (by positivity) (by positivity) hP₁ hQ₂; linarith
      have h21 : frobNorm (lieBracket P₂ Q₁) ≤ 4 * δ ^ 3 := by
        have := hb_br P₂ Q₁ (δ ^ 2) (2 * δ) (by positivity) (by positivity) hP₂ hQ₁; linarith
      have hsum : frobNorm (lieBracket P₁ Q₂ + lieBracket P₂ Q₁) ≤ 8 * δ ^ 3 :=
        le_trans (frobNorm_add_le _ _) (by linarith)
      have := hb_br _ _ (4 * δ) (8 * δ ^ 3) (by positivity) (by positivity) hd hsum
      linarith
    have hc4 : frobNorm (bch2Term4 P₁ Q₁) ≤ (16 / 3 : ℝ) * δ ^ 4 := by
      have h1 := frobNorm_bch2Term4_le P₁ Q₁
      have hp2 : frobNorm P₁ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg P₁) hP₁ 2
      have hq2 : frobNorm Q₁ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg Q₁) hQ₁ 2
      have hm := mul_le_mul hp2 hq2 (sq_nonneg _) (by positivity)
      nlinarith
    linarith

/-- **Core 4-Exponential 3rd- and 4th-Order BCH Theorem**:
    For `0 ≤ δ ≤ 1 / 4` and `‖A‖_F, ‖B‖_F, ‖C‖_F, ‖D‖_F ≤ δ`:
    (1) `‖e^A e^B e^C e^D - exp(F₁ + F₂ + F₃ + F₄)‖_F ≤ 4096 δ⁵`;
    (2) `‖e^A e^B e^C e^D - expPolyTrunc4(F₁, F₂, F₃, F₄)‖_F ≤ 8192 δ⁵`;
    (3) `‖e^A e^B e^C e^D - exp(F₁ + F₂ + F₃)‖_F ≤ 2048 δ⁴`;
    (4) `‖e^A e^B e^C e^D - expPolyTrunc3(F₁, F₂, F₃)‖_F ≤ 2048 δ⁴`. -/
theorem four_exp_fourth_order_bch {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (A B C D : Matrix (Fin N) (Fin N) ℂ)
    (hA : frobNorm A ≤ δ) (hB : frobNorm B ≤ δ)
    (hC : frobNorm C ≤ δ) (hD : frobNorm D ≤ δ) :
    let F₁ := bch4Term1 A B C D
    let F₂ := bch4Term2 A B C D
    let F₃ := bch4Term3 A B C D
    let F₄ := bch4Term4 A B C D
    let U := NormedSpace.exp A * NormedSpace.exp B * NormedSpace.exp C * NormedSpace.exp D
    frobNorm (U - NormedSpace.exp (F₁ + F₂ + F₃ + F₄)) ≤ 4096 * δ ^ 5 ∧
    frobNorm (U - expPolyTrunc4 F₁ F₂ F₃ F₄) ≤ 8192 * δ ^ 5 ∧
    frobNorm (U - NormedSpace.exp (F₁ + F₂ + F₃)) ≤ 2048 * δ ^ 4 ∧
    frobNorm (U - expPolyTrunc3 F₁ F₂ F₃) ≤ 2048 * δ ^ 4 := by
  intro F₁ F₂ F₃ F₄ U
  set P := bch2Poly4 A B
  set Q := bch2Poly4 C D
  set W := bch2Poly4 P Q
  set F := F₁ + F₂ + F₃ + F₄
  have hcomp := frobNorm_bch2_comp_sub_bch4_le hδ0 hδ A B C D hA hB hC hD
  dsimp only at hcomp
  obtain ⟨hP, hQ, hWle2, hWF⟩ := hcomp
  have hFterms := frobNorm_bch4Terms_le hδ0 A B C D hA hB hC hD
  obtain ⟨hF₁, hF₂, hF₃, hF₄⟩ := hFterms
  -- Step 1: ‖e^A e^B - e^P‖ ≤ 32 δ⁵ and ‖e^C e^D - e^Q‖ ≤ 32 δ⁵
  have hAB_err : frobNorm (NormedSpace.exp A * NormedSpace.exp B - NormedSpace.exp P) ≤ 32 * δ ^ 5 := by
    have h1 := frobNorm_exp_mul_sub_exp_bch2Poly4_le A B (by linarith)
    have h2 : (frobNorm A + frobNorm B) ^ 5 ≤ (2 * δ) ^ 5 :=
      pow_le_pow_left₀ (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)) (by linarith) 5
    linarith
  have hCD_err : frobNorm (NormedSpace.exp C * NormedSpace.exp D - NormedSpace.exp Q) ≤ 32 * δ ^ 5 := by
    have h1 := frobNorm_exp_mul_sub_exp_bch2Poly4_le C D (by linarith)
    have h2 : (frobNorm C + frobNorm D) ^ 5 ≤ (2 * δ) ^ 5 :=
      pow_le_pow_left₀ (add_nonneg (frobNorm_nonneg C) (frobNorm_nonneg D)) (by linarith) 5
    linarith
  -- Step 2: ‖U - e^P e^Q‖ ≤ 256 δ⁵ (without bounding ‖1‖_F!)
  have hUPQ : frobNorm (U - NormedSpace.exp P * NormedSpace.exp Q) ≤ 256 * δ ^ 5 := by
    set Δ₁ := NormedSpace.exp A * NormedSpace.exp B - NormedSpace.exp P
    set Δ₂ := NormedSpace.exp C * NormedSpace.exp D - NormedSpace.exp Q
    set E_CD := NormedSpace.exp C * NormedSpace.exp D - 1
    set E_P := NormedSpace.exp P - 1
    have hrew : U - NormedSpace.exp P * NormedSpace.exp Q =
        Δ₁ + Δ₁ * E_CD + Δ₂ + E_P * Δ₂ := by
      have h1 : NormedSpace.exp A * NormedSpace.exp B = NormedSpace.exp P + Δ₁ := by simp [Δ₁]
      have h2 : NormedSpace.exp C * NormedSpace.exp D = 1 + E_CD := by simp [E_CD]
      have h3 : NormedSpace.exp P = 1 + E_P := by simp [E_P]
      have h4 : NormedSpace.exp C * NormedSpace.exp D = NormedSpace.exp Q + Δ₂ := by simp [Δ₂]
      dsimp only [U]
      rw [Matrix.mul_assoc (NormedSpace.exp A * NormedSpace.exp B)]
      calc (NormedSpace.exp A * NormedSpace.exp B) * (NormedSpace.exp C * NormedSpace.exp D) -
              NormedSpace.exp P * NormedSpace.exp Q
          = Δ₁ * (NormedSpace.exp C * NormedSpace.exp D) + NormedSpace.exp P * Δ₂ := by
            rw [h1, add_mul, h4, mul_add]; abel
        _ = Δ₁ * (1 + E_CD) + (1 + E_P) * Δ₂ := by rw [h2, h3]
        _ = Δ₁ + Δ₁ * E_CD + Δ₂ + E_P * Δ₂ := by simp only [mul_add, add_mul, mul_one, one_mul]; abel
    rw [hrew]
    have hEC : frobNorm (NormedSpace.exp C - 1) ≤ 1 := by
      have := frobNorm_exp_sub_one_le C (by linarith); linarith
    have hED : frobNorm (NormedSpace.exp D - 1) ≤ 1 := by
      have := frobNorm_exp_sub_one_le D (by linarith); linarith
    have hECD : frobNorm E_CD ≤ 3 := by
      have hsp : E_CD = (NormedSpace.exp C - 1) + (NormedSpace.exp D - 1) +
          (NormedSpace.exp C - 1) * (NormedSpace.exp D - 1) := by
        dsimp only [E_CD]; simp only [mul_sub, sub_mul, mul_one, one_mul]; abel
      rw [hsp]
      have htri := BalabanBlockSpin.frobNorm_add3_le (NormedSpace.exp C - 1) (NormedSpace.exp D - 1)
        ((NormedSpace.exp C - 1) * (NormedSpace.exp D - 1))
      have hm := le_trans (frobNorm_mul_le _ _)
        (mul_le_mul hEC hED (frobNorm_nonneg _) zero_le_one)
      linarith
    have hEP : frobNorm E_P ≤ 3 := by
      have := frobNorm_exp_sub_one_le P (by linarith); linarith
    have ht1 : frobNorm (Δ₁ * E_CD) ≤ 96 * δ ^ 5 := by
      have := le_trans (frobNorm_mul_le Δ₁ E_CD)
        (mul_le_mul hAB_err hECD (frobNorm_nonneg _) (by positivity))
      linarith
    have ht2 : frobNorm (E_P * Δ₂) ≤ 96 * δ ^ 5 := by
      have := le_trans (frobNorm_mul_le E_P Δ₂)
        (mul_le_mul hEP hCD_err (frobNorm_nonneg _) (by norm_num))
      linarith
    have htri : frobNorm (Δ₁ + Δ₁ * E_CD + Δ₂ + E_P * Δ₂) ≤
        frobNorm Δ₁ + frobNorm (Δ₁ * E_CD) + frobNorm Δ₂ + frobNorm (E_P * Δ₂) := by
      linarith [frobNorm_add_le (Δ₁ + Δ₁ * E_CD + Δ₂) (E_P * Δ₂),
        BalabanBlockSpin.frobNorm_add3_le Δ₁ (Δ₁ * E_CD) Δ₂]
    linarith
  -- Step 3: ‖e^P e^Q - e^W‖ ≤ (5 δ)⁵ = 3125 δ⁵
  have hPQW : frobNorm (NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp W) ≤ 3125 * δ ^ 5 := by
    have h1 := frobNorm_exp_mul_sub_exp_bch2Poly4_le P Q (by linarith)
    have h2 : (frobNorm P + frobNorm Q) ^ 5 ≤ (5 * δ) ^ 5 :=
      pow_le_pow_left₀ (add_nonneg (frobNorm_nonneg P) (frobNorm_nonneg Q)) (by linarith) 5
    linarith
  -- Step 4: ‖e^W - e^F‖ ≤ 8 ‖W - F‖ ≤ 256 δ⁵
  have hFle2 : frobNorm F ≤ 2 := by
    have htri : frobNorm F ≤ frobNorm F₁ + frobNorm F₂ + frobNorm F₃ + frobNorm F₄ := by
      dsimp only [F]
      linarith [frobNorm_add_le (F₁ + F₂ + F₃) F₄, BalabanBlockSpin.frobNorm_add3_le F₁ F₂ F₃]
    have hd2 : δ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
    have hd3 : δ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hδ0 hδ 3
    have hd4 : δ ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hδ0 hδ 4
    linarith
  have hWFe : frobNorm (NormedSpace.exp W - NormedSpace.exp F) ≤ 256 * δ ^ 5 := by
    have h1 := frobNorm_exp_sub_exp_le W F hWle2 hFle2
    linarith
  -- Combine Steps 2-4 -> Part (1): ‖U - exp F‖ ≤ (256 + 3125 + 256) δ⁵ = 3637 δ⁵ ≤ 4096 δ⁵
  have hPart1 : frobNorm (U - NormedSpace.exp F) ≤ 4096 * δ ^ 5 := by
    have hrew : U - NormedSpace.exp F =
        (U - NormedSpace.exp P * NormedSpace.exp Q) +
        (NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp W) +
        (NormedSpace.exp W - NormedSpace.exp F) := by abel
    rw [hrew]
    have htri := BalabanBlockSpin.frobNorm_add3_le
      (U - NormedSpace.exp P * NormedSpace.exp Q)
      (NormedSpace.exp P * NormedSpace.exp Q - NormedSpace.exp W)
      (NormedSpace.exp W - NormedSpace.exp F)
    linarith [pow_nonneg hδ0 5]
  -- Step 5: ‖exp F - expPolyTrunc4 F₁ F₂ F₃ F₄‖ ≤ 1024 δ⁵ -> Part (2)
  have hFtrunc4 : frobNorm (NormedSpace.exp F - expPolyTrunc4 F₁ F₂ F₃ F₄) ≤ 1024 * δ ^ 5 := by
    have h1 := frobNorm_exp_sub_expPolyTrunc4_le F₁ F₂ F₃ F₄
      δ (1 / 4) 4 6 (32 / 3) (53 / 3) hδ0 hδ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hF₁ hF₂ hF₃ hF₄ (by norm_num)
    dsimp only at h1
    have hnum : ((1 / 60 : ℝ) * (4 + 6 * (1 / 4) + 32 / 3 * (1 / 4) ^ 2 + 53 / 3 * (1 / 4) ^ 3) ^ 5 +
        1 / 2 * (2 * 6 * (32 / 3) + (32 / 3) ^ 2 * (1 / 4) +
          2 * (4 + 6 * (1 / 4) + 32 / 3 * (1 / 4) ^ 2) * (53 / 3) +
          (53 / 3) ^ 2 * (1 / 4) ^ 3) +
        1 / 6 * (3 * 4 ^ 2 * (32 / 3 + 53 / 3 * (1 / 4)) +
          3 * 4 * (6 + 32 / 3 * (1 / 4) + 53 / 3 * (1 / 4) ^ 2) ^ 2 +
          (6 + 32 / 3 * (1 / 4) + 53 / 3 * (1 / 4) ^ 2) ^ 3 * (1 / 4)) +
        1 / 24 * (((4 + 6 * (1 / 4) + 32 / 3 * (1 / 4) ^ 2 + 53 / 3 * (1 / 4) ^ 3) ^ 3 +
          (4 + 6 * (1 / 4) + 32 / 3 * (1 / 4) ^ 2 + 53 / 3 * (1 / 4) ^ 3) ^ 2 * 4 +
          (4 + 6 * (1 / 4) + 32 / 3 * (1 / 4) ^ 2 + 53 / 3 * (1 / 4) ^ 3) * 4 ^ 2 + 4 ^ 3) *
          (6 + 32 / 3 * (1 / 4) + 53 / 3 * (1 / 4) ^ 2))) ≤ 1024 := by norm_num
    exact le_trans h1 (mul_le_mul_of_nonneg_right hnum (pow_nonneg hδ0 5))
  have hPart2 : frobNorm (U - expPolyTrunc4 F₁ F₂ F₃ F₄) ≤ 8192 * δ ^ 5 := by
    have hrew : U - expPolyTrunc4 F₁ F₂ F₃ F₄ =
        (U - NormedSpace.exp F) + (NormedSpace.exp F - expPolyTrunc4 F₁ F₂ F₃ F₄) := by abel
    rw [hrew]
    exact le_trans (frobNorm_add_le _ _) (by linarith [pow_nonneg hδ0 5])
  -- Step 6: Part (3) ‖U - exp(F₁ + F₂ + F₃)‖ ≤ 2048 δ⁴
  have hPart3 : frobNorm (U - NormedSpace.exp (F₁ + F₂ + F₃)) ≤ 2048 * δ ^ 4 := by
    have hF3le2 : frobNorm (F₁ + F₂ + F₃) ≤ 2 := by
      have htri := BalabanBlockSpin.frobNorm_add3_le F₁ F₂ F₃
      have hd2 : δ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hδ0 hδ 2
      have hd3 : δ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hδ0 hδ 3
      linarith
    have hdiff_exp : frobNorm (NormedSpace.exp F - NormedSpace.exp (F₁ + F₂ + F₃)) ≤
        8 * frobNorm F₄ := by
      have hsub : F - (F₁ + F₂ + F₃) = F₄ := by dsimp only [F]; abel
      have hlip := frobNorm_exp_sub_exp_le F (F₁ + F₂ + F₃) hFle2 hF3le2
      rwa [hsub] at hlip
    have hrew : U - NormedSpace.exp (F₁ + F₂ + F₃) =
        (U - NormedSpace.exp F) + (NormedSpace.exp F - NormedSpace.exp (F₁ + F₂ + F₃)) := by abel
    rw [hrew]
    have hd54 : δ ^ 5 ≤ (1 / 4 : ℝ) * δ ^ 4 := by
      have : δ ^ 5 = δ * δ ^ 4 := by ring
      nlinarith [pow_nonneg hδ0 4]
    exact le_trans (frobNorm_add_le _ _) (by linarith [pow_nonneg hδ0 4])
  -- Step 7: Part (4) ‖U - expPolyTrunc3 F₁ F₂ F₃‖ ≤ 2048 δ⁴
  have hPart4 : frobNorm (U - expPolyTrunc3 F₁ F₂ F₃) ≤ 2048 * δ ^ 4 := by
    have hrew : U - expPolyTrunc3 F₁ F₂ F₃ =
        (U - expPolyTrunc4 F₁ F₂ F₃ F₄) +
        (F₄ + (1 / 2 : ℂ) • (F₂ * F₂ + F₁ * F₃ + F₃ * F₁) +
          (1 / 6 : ℂ) • (F₁ * F₁ * F₂ + F₁ * F₂ * F₁ + F₂ * F₁ * F₁) +
          (1 / 24 : ℂ) • (F₁ * F₁ * F₁ * F₁)) := by
      unfold expPolyTrunc4; abel
    rw [hrew]
    have hdeg4 : frobNorm (F₄ + (1 / 2 : ℂ) • (F₂ * F₂ + F₁ * F₃ + F₃ * F₁) +
          (1 / 6 : ℂ) • (F₁ * F₁ * F₂ + F₁ * F₂ * F₁ + F₂ * F₁ * F₁) +
          (1 / 24 : ℂ) • (F₁ * F₁ * F₁ * F₁)) ≤ 256 * δ ^ 4 := by
      have htri : frobNorm (F₄ + (1 / 2 : ℂ) • (F₂ * F₂ + F₁ * F₃ + F₃ * F₁) +
            (1 / 6 : ℂ) • (F₁ * F₁ * F₂ + F₁ * F₂ * F₁ + F₂ * F₁ * F₁) +
            (1 / 24 : ℂ) • (F₁ * F₁ * F₁ * F₁)) ≤
          frobNorm F₄ + (1 / 2 : ℝ) * frobNorm (F₂ * F₂ + F₁ * F₃ + F₃ * F₁) +
            (1 / 6 : ℝ) * frobNorm (F₁ * F₁ * F₂ + F₁ * F₂ * F₁ + F₂ * F₁ * F₁) +
            (1 / 24 : ℝ) * frobNorm (F₁ * F₁ * F₁ * F₁) := by
        have h1 := frobNorm_add_le
          (F₄ + (1 / 2 : ℂ) • (F₂ * F₂ + F₁ * F₃ + F₃ * F₁) +
            (1 / 6 : ℂ) • (F₁ * F₁ * F₂ + F₁ * F₂ * F₁ + F₂ * F₁ * F₁))
          ((1 / 24 : ℂ) • (F₁ * F₁ * F₁ * F₁))
        have h2 := BalabanBlockSpin.frobNorm_add3_le F₄
          ((1 / 2 : ℂ) • (F₂ * F₂ + F₁ * F₃ + F₃ * F₁))
          ((1 / 6 : ℂ) • (F₁ * F₁ * F₂ + F₁ * F₂ * F₁ + F₂ * F₁ * F₁))
        rw [BalabanBlockSpin.frobNorm_smul] at h1 h2
        rw [BalabanBlockSpin.frobNorm_smul] at h2
        have hn2 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
        have hn6 : ‖(1 / 6 : ℂ)‖ = (1 / 6 : ℝ) := by norm_num
        have hn24 : ‖(1 / 24 : ℂ)‖ = (1 / 24 : ℝ) := by norm_num
        rw [hn2, hn6] at h2; rw [hn24] at h1; linarith
      have ha : frobNorm (F₂ * F₂ + F₁ * F₃ + F₃ * F₁) ≤ 128 * δ ^ 4 := by
        have ht := BalabanBlockSpin.frobNorm_add3_le (F₂ * F₂) (F₁ * F₃) (F₃ * F₁)
        have h22 : frobNorm (F₂ * F₂) ≤ 36 * δ ^ 4 := by
          have := le_trans (frobNorm_mul_le F₂ F₂) (mul_le_mul hF₂ hF₂ (frobNorm_nonneg _) (by positivity))
          linarith
        have h13 : frobNorm (F₁ * F₃) ≤ (128 / 3 : ℝ) * δ ^ 4 := by
          have := le_trans (frobNorm_mul_le F₁ F₃) (mul_le_mul hF₁ hF₃ (frobNorm_nonneg _) (by positivity))
          linarith
        have h31 : frobNorm (F₃ * F₁) ≤ (128 / 3 : ℝ) * δ ^ 4 := by
          have := le_trans (frobNorm_mul_le F₃ F₁) (mul_le_mul hF₃ hF₁ (frobNorm_nonneg _) (by positivity))
          linarith
        linarith [pow_nonneg hδ0 4]
      have hb : frobNorm (F₁ * F₁ * F₂ + F₁ * F₂ * F₁ + F₂ * F₁ * F₁) ≤ 288 * δ ^ 4 := by
        have ht := BalabanBlockSpin.frobNorm_add3_le (F₁ * F₁ * F₂) (F₁ * F₂ * F₁) (F₂ * F₁ * F₁)
        have h11 : frobNorm (F₁ * F₁) ≤ 16 * δ ^ 2 := by
          have := le_trans (frobNorm_mul_le F₁ F₁) (mul_le_mul hF₁ hF₁ (frobNorm_nonneg _) (by positivity))
          linarith
        have h12 : frobNorm (F₁ * F₂) ≤ 24 * δ ^ 3 := by
          have := le_trans (frobNorm_mul_le F₁ F₂) (mul_le_mul hF₁ hF₂ (frobNorm_nonneg _) (by positivity))
          linarith
        have h21 : frobNorm (F₂ * F₁) ≤ 24 * δ ^ 3 := by
          have := le_trans (frobNorm_mul_le F₂ F₁) (mul_le_mul hF₂ hF₁ (frobNorm_nonneg _) (by positivity))
          linarith
        have hp1 : frobNorm (F₁ * F₁ * F₂) ≤ 96 * δ ^ 4 := by
          have := le_trans (frobNorm_mul_le (F₁ * F₁) F₂) (mul_le_mul h11 hF₂ (frobNorm_nonneg _) (by positivity))
          linarith
        have hp2 : frobNorm (F₁ * F₂ * F₁) ≤ 96 * δ ^ 4 := by
          have := le_trans (frobNorm_mul_le (F₁ * F₂) F₁) (mul_le_mul h12 hF₁ (frobNorm_nonneg _) (by positivity))
          linarith
        have hp3 : frobNorm (F₂ * F₁ * F₁) ≤ 96 * δ ^ 4 := by
          have := le_trans (frobNorm_mul_le (F₂ * F₁) F₁) (mul_le_mul h21 hF₁ (frobNorm_nonneg _) (by positivity))
          linarith
        linarith
      have hc : frobNorm (F₁ * F₁ * F₁ * F₁) ≤ 256 * δ ^ 4 := by
        have : F₁ * F₁ * F₁ * F₁ = F₁ ^ 4 := by rw [pow_succ, pow_succ, pow_two]
        rw [this]
        have h1 := le_trans (frobNorm_pow_le F₁ 4 (by omega))
          (pow_le_pow_left₀ (frobNorm_nonneg F₁) hF₁ 4)
        linarith
      linarith [pow_nonneg hδ0 4]
    have hPart2_tight : frobNorm (U - expPolyTrunc4 F₁ F₂ F₃ F₄) ≤ 5120 * δ ^ 5 := by
      have hrew2 : U - expPolyTrunc4 F₁ F₂ F₃ F₄ =
          (U - NormedSpace.exp F) + (NormedSpace.exp F - expPolyTrunc4 F₁ F₂ F₃ F₄) := by abel
      rw [hrew2]
      exact le_trans (frobNorm_add_le _ _) (by linarith)
    have hd54 : δ ^ 5 ≤ (1 / 4 : ℝ) * δ ^ 4 := by
      have : δ ^ 5 = δ * δ ^ 4 := by ring
      nlinarith [pow_nonneg hδ0 4]
    exact le_trans (frobNorm_add_le _ _) (by linarith [pow_nonneg hδ0 4])
  exact ⟨hPart1, hPart2, hPart3, hPart4⟩

/-! ## Part 6: Plaquette Holonomy & Wilson Density Expansion with Explicit `V₃`, `V₄` -/

lemma normalized_re_trace_le_frobNorm {N : ℕ} (hN : 2 ≤ N) (R : Matrix (Fin N) (Fin N) ℂ) :
    ((1 : ℝ) / (N : ℝ)) * |(Matrix.trace R).re| ≤ frobNorm R := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hN
  have hre_le : |(Matrix.trace R).re| ≤ Real.sqrt (N : ℝ) * frobNorm R :=
    le_trans (Complex.abs_re_le_norm _) (norm_trace_le_sqrt_mul_frobNorm R)
  have hsqrt_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num) hN
    have hsq : Real.sqrt (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hNpos)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  calc ((1 : ℝ) / (N : ℝ)) * |(Matrix.trace R).re|
      ≤ ((1 : ℝ) / (N : ℝ)) * (Real.sqrt (N : ℝ) * frobNorm R) :=
        mul_le_mul_of_nonneg_left hre_le (by positivity)
    _ = (Real.sqrt (N : ℝ) / (N : ℝ)) * frobNorm R := by ring
    _ ≤ 1 * frobNorm R :=
        mul_le_mul_of_nonneg_right ((div_le_one hNpos).mpr hsqrt_le_N) (frobNorm_nonneg R)
    _ = frobNorm R := one_mul _

/-- **Main 4th-Order Plaquette Holonomy & Wilson Density Theorem** (directly on `plaquetteHolonomy`
    and `wilsonPlaquetteDensity` from `YangMillsMassGap.Defs`). -/
theorem small_field_plaquette_fourth_order {N : ℕ} (hN : 2 ≤ N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (A : Link → Matrix (Fin N) (Fin N) ℂ) (hA : ∀ l, LoopEquations.IsInsuN (A l))
    (p : Plaquette)
    (hb₁ : frobNorm (A ⟨p.site, p.dir1⟩) ≤ δ)
    (hb₂ : frobNorm (A ⟨shiftSite p.site p.dir1, p.dir2⟩) ≤ δ)
    (hb₃ : frobNorm (A ⟨shiftSite p.site p.dir2, p.dir1⟩) ≤ δ)
    (hb₄ : frobNorm (A ⟨p.site, p.dir2⟩) ≤ δ) :
    let U := expLinkConfig A hA
    let F₁ := plaqFieldCurv1 A p
    let F₂ := plaqFieldCurv2 A p
    let F₃ := plaqFieldCurv3 A p
    let F₄ := plaqFieldCurv4 A p
    let V₂ := plaqFieldVertex2 A p
    let V₃ := plaqFieldVertex3 A p
    let V₄ := plaqFieldVertex4 A p
    (LoopEquations.IsInsuN F₁ ∧ LoopEquations.IsInsuN F₂ ∧
      LoopEquations.IsInsuN F₃ ∧ LoopEquations.IsInsuN F₄) ∧
    (frobNorm ((plaquetteHolonomy U p).1 - expPolyTrunc3 F₁ F₂ F₃) ≤ 2048 * δ ^ 4 ∧
      frobNorm ((plaquetteHolonomy U p).1 - NormedSpace.exp (F₁ + F₂ + F₃)) ≤ 2048 * δ ^ 4 ∧
      |wilsonPlaquetteDensity U p - (V₂ + V₃)| ≤ 2048 * δ ^ 4) ∧
    (frobNorm ((plaquetteHolonomy U p).1 - expPolyTrunc4 F₁ F₂ F₃ F₄) ≤ 8192 * δ ^ 5 ∧
      frobNorm ((plaquetteHolonomy U p).1 - NormedSpace.exp (F₁ + F₂ + F₃ + F₄)) ≤ 4096 * δ ^ 5 ∧
      |wilsonPlaquetteDensity U p - (V₂ + V₃ + V₄)| ≤ 8192 * δ ^ 5) := by
  intro U F₁ F₂ F₃ F₄ V₂ V₃ V₄
  set X₁ := A ⟨p.site, p.dir1⟩
  set X₂ := A ⟨shiftSite p.site p.dir1, p.dir2⟩
  set X₃ := A ⟨shiftSite p.site p.dir2, p.dir1⟩
  set X₄ := A ⟨p.site, p.dir2⟩
  have hX₁ := hA ⟨p.site, p.dir1⟩
  have hX₂ := hA ⟨shiftSite p.site p.dir1, p.dir2⟩
  have hX₃ := hA ⟨shiftSite p.site p.dir2, p.dir1⟩
  have hX₄ := hA ⟨p.site, p.dir2⟩
  have hUp_val : (plaquetteHolonomy U p).1 =
      NormedSpace.exp X₁ * NormedSpace.exp X₂ * NormedSpace.exp (-X₃) * NormedSpace.exp (-X₄) := by
    change (LatticeSchwingerDyson.expSU X₁ hX₁ 1).1 *
        (LatticeSchwingerDyson.expSU X₂ hX₂ 1).1 *
        ((LatticeSchwingerDyson.expSU X₃ hX₃ 1)⁻¹).1 *
        ((LatticeSchwingerDyson.expSU X₄ hX₄ 1)⁻¹).1 = _
    rw [LatticeSchwingerDyson.expSU_val, LatticeSchwingerDyson.expSU_val, one_smul, one_smul,
      BalabanBlockSpin.expSU_inv_val X₃ hX₃, BalabanBlockSpin.expSU_inv_val X₄ hX₄]
  have hF₁_eq : bch4Term1 X₁ X₂ (-X₃) (-X₄) = F₁ := bch4Term1_eq_plaqCurv1 X₁ X₂ X₃ X₄
  have hsu := isInsuN_bch4Terms hX₁ hX₂ (isInsuN_neg hX₃) (isInsuN_neg hX₄)
  rw [hF₁_eq] at hsu
  have hsu' : LoopEquations.IsInsuN F₁ ∧ LoopEquations.IsInsuN F₂ ∧
      LoopEquations.IsInsuN F₃ ∧ LoopEquations.IsInsuN F₄ := hsu
  have hfour := four_exp_fourth_order_bch hδ0 hδ X₁ X₂ (-X₃) (-X₄)
    hb₁ hb₂ (by rwa [BalabanBlockSpin.frobNorm_neg]) (by rwa [BalabanBlockSpin.frobNorm_neg])
  dsimp only at hfour
  rw [hF₁_eq, ← hUp_val] at hfour
  obtain ⟨hExp4, hTrunc4, hExp3, hTrunc3⟩ := hfour
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  -- 3rd-order Wilson density bound
  have hDens3 : |wilsonPlaquetteDensity U p - (V₂ + V₃)| ≤ 2048 * δ ^ 4 := by
    set R₃ := (plaquetteHolonomy U p).1 - expPolyTrunc3 F₁ F₂ F₃
    have hsplit : (plaquetteHolonomy U p).1 = expPolyTrunc3 F₁ F₂ F₃ + R₃ := by
      dsimp only [R₃]; abel
    have htr : (Matrix.trace (plaquetteHolonomy U p).1).re =
        (N : ℝ) - (1 / 2 : ℝ) * BalabanSmallField.frobNormSq F₁ - frobInner F₁ F₂ +
          (Matrix.trace R₃).re := by
      rw [hsplit, Matrix.trace_add, Complex.add_re,
        re_trace_expPolyTrunc3 F₁ F₂ F₃ hsu'.1 hsu'.2.1 hsu'.2.2.1]
    have hdiff : wilsonPlaquetteDensity U p - (V₂ + V₃) =
        -((1 : ℝ) / (N : ℝ)) * (Matrix.trace R₃).re := by
      unfold wilsonPlaquetteDensity
      dsimp only [V₂, V₃, plaqFieldVertex2, plaqFieldVertex3, plaqVertex2, plaqVertex3]
      change 1 - (1 : ℝ) / (N : ℝ) * (Matrix.trace (plaquetteHolonomy U p).1).re -
        ((1 : ℝ) / (2 * (N : ℝ)) * BalabanSmallField.frobNormSq F₁ +
          (1 : ℝ) / (N : ℝ) * frobInner F₁ F₂) = _
      rw [htr]
      field_simp [hNne]
      ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ) / (N : ℝ))]
    exact le_trans (normalized_re_trace_le_frobNorm hN R₃) hTrunc3
  -- 4th-order Wilson density bound
  have hDens4 : |wilsonPlaquetteDensity U p - (V₂ + V₃ + V₄)| ≤ 8192 * δ ^ 5 := by
    set R₄ := (plaquetteHolonomy U p).1 - expPolyTrunc4 F₁ F₂ F₃ F₄
    have hsplit : (plaquetteHolonomy U p).1 = expPolyTrunc4 F₁ F₂ F₃ F₄ + R₄ := by
      dsimp only [R₄]; abel
    have htr : (Matrix.trace (plaquetteHolonomy U p).1).re =
        (N : ℝ) - (1 / 2 : ℝ) * BalabanSmallField.frobNormSq F₁ - frobInner F₁ F₂ -
          (1 / 2 : ℝ) * BalabanSmallField.frobNormSq F₂ - frobInner F₁ F₃ +
          (1 / 24 : ℝ) * BalabanSmallField.frobNormSq (F₁ * F₁) +
          (Matrix.trace R₄).re := by
      rw [hsplit, Matrix.trace_add, Complex.add_re,
        re_trace_expPolyTrunc4 F₁ F₂ F₃ F₄ hsu'.1 hsu'.2.1 hsu'.2.2.1 hsu'.2.2.2]
    have hdiff : wilsonPlaquetteDensity U p - (V₂ + V₃ + V₄) =
        -((1 : ℝ) / (N : ℝ)) * (Matrix.trace R₄).re := by
      unfold wilsonPlaquetteDensity
      dsimp only [V₂, V₃, V₄, plaqFieldVertex2, plaqFieldVertex3, plaqFieldVertex4,
        plaqVertex2, plaqVertex3, plaqVertex4]
      change 1 - (1 : ℝ) / (N : ℝ) * (Matrix.trace (plaquetteHolonomy U p).1).re -
        (((1 : ℝ) / (2 * (N : ℝ)) * BalabanSmallField.frobNormSq F₁ +
          (1 : ℝ) / (N : ℝ) * frobInner F₁ F₂) +
          ((1 : ℝ) / (2 * (N : ℝ)) * BalabanSmallField.frobNormSq F₂ +
            (1 : ℝ) / (N : ℝ) * frobInner F₁ F₃ -
            (1 : ℝ) / (24 * (N : ℝ)) * BalabanSmallField.frobNormSq (F₁ * F₁))) = _
      rw [htr]
      field_simp [hNne]
      ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ) / (N : ℝ))]
    exact le_trans (normalized_re_trace_le_frobNorm hN R₄) hTrunc4
  exact ⟨hsu', ⟨hTrunc3, hExp3, hDens3⟩, ⟨hTrunc4, hExp4, hDens4⟩⟩

/-! ## Part 7: Homogeneity, Abelian Limit, Constant-Field Law & `SU(2)` Non-Vacuity -/

lemma bch2Term2_smul {N : ℕ} (c : ℂ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    bch2Term2 (c • X) (c • Y) = (c ^ 2) • bch2Term2 X Y := by
  unfold bch2Term2
  rw [lieBracket_smul_left, lieBracket_smul_right, smul_smul, smul_smul, smul_smul]
  have hc : (1 / 2 : ℂ) * c * c = c ^ 2 * (1 / 2 : ℂ) := by ring
  rw [hc]

lemma bch2Term3_smul {N : ℕ} (c : ℂ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    bch2Term3 (c • X) (c • Y) = (c ^ 3) • bch2Term3 X Y := by
  unfold bch2Term3
  rw [← smul_sub, lieBracket_smul_left, lieBracket_smul_right, lieBracket_smul_left,
    lieBracket_smul_right, lieBracket_smul_right, smul_smul, smul_smul, smul_smul, smul_smul]
  have hc : (1 / 12 : ℂ) * c * c * c = c ^ 3 * (1 / 12 : ℂ) := by ring
  rw [hc]

lemma plaqCurv_smul {N : ℕ} (ε : ℝ) (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) :
    let c : ℂ := (ε : ℂ)
    plaqCurv1 (c • X₁) (c • X₂) (c • X₃) (c • X₄) = c • plaqCurv1 X₁ X₂ X₃ X₄ ∧
    plaqCurv2 (c • X₁) (c • X₂) (c • X₃) (c • X₄) = (c ^ 2) • plaqCurv2 X₁ X₂ X₃ X₄ ∧
    plaqCurv3 (c • X₁) (c • X₂) (c • X₃) (c • X₄) = (c ^ 3) • plaqCurv3 X₁ X₂ X₃ X₄ := by
  intro c
  have h1 : c • X₁ + c • X₂ = c • (X₁ + X₂) := (smul_add c X₁ X₂).symm
  have h2 : -(c • X₃) = c • (-X₃) := (smul_neg c X₃).symm
  have h3 : -(c • X₄) = c • (-X₄) := (smul_neg c X₄).symm
  have h4 : c • (-X₃) + c • (-X₄) = c • (-X₃ + -X₄) := (smul_add c (-X₃) (-X₄)).symm
  refine ⟨?_, ?_, ?_⟩
  · unfold plaqCurv1
    simp only [smul_add, smul_sub]
  · unfold plaqCurv2 bch4Term2
    rw [h1, h2, h3, h4, bch2Term2_smul, bch2Term2_smul, bch2Term2_smul]
    simp only [smul_add]
  · unfold plaqCurv3 bch4Term3
    have hmid : (1 / 2 : ℂ) •
          (lieBracket (c • (X₁ + X₂)) (c ^ 2 • bch2Term2 (-X₃) (-X₄)) +
            lieBracket (c ^ 2 • bch2Term2 X₁ X₂) (c • (-X₃ + -X₄))) =
        c ^ 3 • ((1 / 2 : ℂ) •
          (lieBracket (X₁ + X₂) (bch2Term2 (-X₃) (-X₄)) +
            lieBracket (bch2Term2 X₁ X₂) (-X₃ + -X₄))) := by
      rw [lieBracket_smul_left, lieBracket_smul_right, lieBracket_smul_left, lieBracket_smul_right,
        smul_smul, smul_smul, show c * c ^ 2 = c ^ 3 by ring, show c ^ 2 * c = c ^ 3 by ring,
        ← smul_add, smul_smul, smul_smul, mul_comm (1 / 2 : ℂ) (c ^ 3)]
    rw [h1, h2, h3, h4, bch2Term3_smul, bch2Term3_smul, bch2Term3_smul,
      bch2Term2_smul, bch2Term2_smul, hmid, ← smul_add, ← smul_add, ← smul_add]

/-- Exact perturbative coupling-order homogeneity (`ε²`, `ε³`, `ε⁴`) of `V₂`, `V₃`, `V₄`. -/
theorem plaqVertices_homogeneity {N : ℕ} (ε : ℝ) (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) :
    let c : ℂ := (ε : ℂ)
    plaqVertex2 (c • X₁) (c • X₂) (c • X₃) (c • X₄) = ε ^ 2 * plaqVertex2 X₁ X₂ X₃ X₄ ∧
    plaqVertex3 (c • X₁) (c • X₂) (c • X₃) (c • X₄) = ε ^ 3 * plaqVertex3 X₁ X₂ X₃ X₄ ∧
    plaqVertex4 (c • X₁) (c • X₂) (c • X₃) (c • X₄) = ε ^ 4 * plaqVertex4 X₁ X₂ X₃ X₄ := by
  intro c
  obtain ⟨h1, h2, h3⟩ := plaqCurv_smul ε X₁ X₂ X₃ X₄
  have hc2 : c ^ 2 = ((ε ^ 2 : ℝ) : ℂ) := by dsimp only [c]; push_cast; rfl
  have hc3 : c ^ 3 = ((ε ^ 3 : ℝ) : ℂ) := by dsimp only [c]; push_cast; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold plaqVertex2
    rw [h1, frobNormSq_real_smul]; ring
  · unfold plaqVertex3
    rw [h1, h2, hc2, frobInner_smul_left, frobInner_smul_right]; ring
  · unfold plaqVertex4
    rw [h1, h2, h3, hc2, hc3, frobNormSq_real_smul, frobInner_smul_left, frobInner_smul_right,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hc2, frobNormSq_real_smul]
    ring

/-- Abelian vanishing: when all 4 link generators commute pairwise, `F₂ = F₃ = F₄ = 0`,
    the cubic 3-gluon vertex `V₃` vanishes identically, and `V₄` reduces purely to the
    Abelian cosine correction `-(1 / (24 N)) ‖F₁²‖_F²`. -/
theorem plaqVertices_abelian_vanishing {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ)
    (h12 : lieBracket X₁ X₂ = 0) (h13 : lieBracket X₁ X₃ = 0) (h14 : lieBracket X₁ X₄ = 0)
    (h23 : lieBracket X₂ X₃ = 0) (h24 : lieBracket X₂ X₄ = 0) (h34 : lieBracket X₃ X₄ = 0) :
    plaqCurv2 X₁ X₂ X₃ X₄ = 0 ∧
    plaqCurv3 X₁ X₂ X₃ X₄ = 0 ∧
    plaqCurv4 X₁ X₂ X₃ X₄ = 0 ∧
    plaqVertex3 X₁ X₂ X₃ X₄ = 0 ∧
    plaqVertex4 X₁ X₂ X₃ X₄ =
      -((1 : ℝ) / (24 * (N : ℝ))) *
        BalabanSmallField.frobNormSq (plaqCurv1 X₁ X₂ X₃ X₄ * plaqCurv1 X₁ X₂ X₃ X₄) := by
  have hneg34 : lieBracket (-X₃) (-X₄) = 0 := by
    rw [lieBracket_neg_left, lieBracket_neg_right, neg_neg, h34]
  have hS12 : lieBracket (X₁ + X₂) (-X₃ + -X₄) = 0 := by
    rw [lieBracket_add_left, lieBracket_add_right, lieBracket_add_right,
      lieBracket_neg_right, lieBracket_neg_right, lieBracket_neg_right, lieBracket_neg_right,
      h13, h14, h23, h24]
    simp
  have hp2 : bch2Term2 X₁ X₂ = 0 := by unfold bch2Term2; rw [h12, smul_zero]
  have hq2 : bch2Term2 (-X₃) (-X₄) = 0 := by unfold bch2Term2; rw [hneg34, smul_zero]
  have hp3 : bch2Term3 X₁ X₂ = 0 := by unfold bch2Term3; rw [h12, lieBracket_zero_right, smul_zero]
  have hq3 : bch2Term3 (-X₃) (-X₄) = 0 := by unfold bch2Term3; rw [hneg34, lieBracket_zero_right, smul_zero]
  have hp4 : bch2Term4 X₁ X₂ = 0 := by
    unfold bch2Term4; rw [h12, lieBracket_zero_right, lieBracket_zero_right, smul_zero]
  have hq4 : bch2Term4 (-X₃) (-X₄) = 0 := by
    unfold bch2Term4; rw [hneg34, lieBracket_zero_right, lieBracket_zero_right, smul_zero]
  have hF2 : plaqCurv2 X₁ X₂ X₃ X₄ = 0 := by
    unfold plaqCurv2 bch4Term2 bch2Term2
    rw [h12, hneg34, hS12]; simp
  have hF3 : plaqCurv3 X₁ X₂ X₃ X₄ = 0 := by
    unfold plaqCurv3 bch4Term3
    rw [hp3, hq3, hp2, hq2]
    unfold bch2Term3
    simp [hS12, lieBracket_zero_left, lieBracket_zero_right]
  have hF4 : plaqCurv4 X₁ X₂ X₃ X₄ = 0 := by
    unfold plaqCurv4 bch4Term4
    rw [hp4, hq4, hp3, hq3, hp2, hq2]
    unfold bch2Term4
    simp [hS12, lieBracket_zero_left, lieBracket_zero_right]
  refine ⟨hF2, hF3, hF4, ?_, ?_⟩
  · unfold plaqVertex3; rw [hF2, frobInner_zero_right, mul_zero]
  · unfold plaqVertex4; rw [hF2, hF3, frobInner_zero_right, mul_zero]
    have h0 : BalabanSmallField.frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
      simp [BalabanSmallField.frobNormSq]
    rw [h0]; ring

/-- Constant non-Abelian field Yang–Mills quartic commutator law:
    for `X₁ = X₃ = X` and `X₂ = X₄ = Y`, `F₁ = 0`, `F₂ = [X, Y]`, `V₂ = V₃ = 0`, and
    `V₄ = (1 / (2 N)) ‖[X, Y]‖_F²`. -/
theorem plaqVertices_constant_nonabelian {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    plaqCurv1 X Y X Y = 0 ∧
    plaqCurv2 X Y X Y = lieBracket X Y ∧
    plaqVertex2 X Y X Y = 0 ∧
    plaqVertex3 X Y X Y = 0 ∧
    plaqVertex4 X Y X Y = ((1 : ℝ) / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (lieBracket X Y) := by
  have hF1 : plaqCurv1 X Y X Y = 0 := by unfold plaqCurv1; abel
  have hF2 : plaqCurv2 X Y X Y = lieBracket X Y := by
    unfold plaqCurv2 bch4Term2 bch2Term2
    have hneg : -X + -Y = -(X + Y) := by abel
    have h1 : lieBracket (-X) (-Y) = lieBracket X Y := by
      rw [lieBracket_neg_left, lieBracket_neg_right, neg_neg]
    have h2 : lieBracket (X + Y) (-X + -Y) = 0 := by
      rw [hneg, lieBracket_neg_right, lieBracket_self, neg_zero]
    rw [h1, h2, smul_zero, add_zero, ← add_smul]
    norm_num
  have h0sq : BalabanSmallField.frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
    simp [BalabanSmallField.frobNormSq]
  refine ⟨hF1, hF2, ?_, ?_, ?_⟩
  · unfold plaqVertex2; rw [hF1, h0sq, mul_zero]
  · unfold plaqVertex3; rw [hF1, frobInner_zero_left, mul_zero]
  · unfold plaqVertex4; rw [hF1, hF2, frobInner_zero_left, mul_zero, zero_mul, h0sq]; ring

/-- Explicit `SU(2)` non-vanishing of both the cubic 3-gluon vertex `V₃` and the
    quartic 4-gluon vertex `V₄` on the canonical `su(2)` generators `T₁, T₂, T₃`. -/
theorem su2_vertices_nonvanishing :
    plaqVertex3 LoopEquations.T₁ LoopEquations.T₂ (-LoopEquations.T₃) 0 = 1 / 8 ∧
    plaqVertex4 LoopEquations.T₁ LoopEquations.T₂ LoopEquations.T₁ LoopEquations.T₂ = 1 / 8 := by
  have hT1 := LoopEquations.T₁_mem_su2
  have hT2 := LoopEquations.T₂_mem_su2
  have hT3 := LoopEquations.T₃_mem_su2
  have horth := LoopEquations.su2_trace_orthonormality
  have hbr12 : lieBracket LoopEquations.T₁ LoopEquations.T₂ = LoopEquations.T₃ :=
    LoopEquations.comm_T₁_T₂
  have hbr23 : lieBracket LoopEquations.T₂ LoopEquations.T₃ = LoopEquations.T₁ :=
    LoopEquations.comm_T₂_T₃
  have hbr31 : lieBracket LoopEquations.T₃ LoopEquations.T₁ = LoopEquations.T₂ :=
    LoopEquations.comm_T₃_T₁
  have hbr13 : lieBracket LoopEquations.T₁ LoopEquations.T₃ = -LoopEquations.T₂ := by
    unfold lieBracket at hbr31 ⊢
    rw [← hbr31]; abel
  have hsq1 : BalabanSmallField.frobNormSq LoopEquations.T₁ = 1 / 2 := by
    have h := re_trace_sq_eq_neg_frobNormSq hT1.1
    rw [horth.1] at h
    norm_num at h
    linarith
  have hsq2 : BalabanSmallField.frobNormSq LoopEquations.T₂ = 1 / 2 := by
    have h := re_trace_sq_eq_neg_frobNormSq hT2.1
    rw [horth.2.1] at h
    norm_num at h
    linarith
  have hsq3 : BalabanSmallField.frobNormSq LoopEquations.T₃ = 1 / 2 := by
    have h := re_trace_sq_eq_neg_frobNormSq hT3.1
    rw [horth.2.2.1] at h
    norm_num at h
    linarith
  refine ⟨?_, ?_⟩
  · have hF1 : plaqCurv1 LoopEquations.T₁ LoopEquations.T₂ (-LoopEquations.T₃) 0 =
        LoopEquations.T₁ + LoopEquations.T₂ + LoopEquations.T₃ := by
      unfold plaqCurv1; abel
    have hF2 : plaqCurv2 LoopEquations.T₁ LoopEquations.T₂ (-LoopEquations.T₃) 0 =
        (1 / 2 : ℂ) • (LoopEquations.T₁ - LoopEquations.T₂ + LoopEquations.T₃) := by
      unfold plaqCurv2 bch4Term2 bch2Term2
      simp only [neg_neg, neg_zero, add_zero, lieBracket_zero_right, smul_zero]
      rw [hbr12, lieBracket_add_left, hbr13, hbr23]
      simp only [smul_add, smul_sub, smul_neg]
      abel
    have hin : frobInner (LoopEquations.T₁ + LoopEquations.T₂ + LoopEquations.T₃)
        ((1 / 2 : ℂ) • (LoopEquations.T₁ - LoopEquations.T₂ + LoopEquations.T₃)) = 1 / 4 := by
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, frobInner_smul_right]
      have hstar : star (LoopEquations.T₁ + LoopEquations.T₂ + LoopEquations.T₃) =
          -(LoopEquations.T₁ + LoopEquations.T₂ + LoopEquations.T₃) := by
        rw [star_add, star_add, hT1.1, hT2.1, hT3.1]; abel
      unfold frobInner
      rw [hstar, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
      have hexp : Matrix.trace ((LoopEquations.T₁ + LoopEquations.T₂ + LoopEquations.T₃) *
          (LoopEquations.T₁ - LoopEquations.T₂ + LoopEquations.T₃)) = -(1 / 2 : ℂ) := by
        simp only [add_mul, mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub]
        have h21 : Matrix.trace (LoopEquations.T₂ * LoopEquations.T₁) = 0 := by
          rw [Matrix.trace_mul_comm, horth.2.2.2.1]
        have h32 : Matrix.trace (LoopEquations.T₃ * LoopEquations.T₂) = 0 := by
          rw [Matrix.trace_mul_comm, horth.2.2.2.2.1]
        have h13 : Matrix.trace (LoopEquations.T₁ * LoopEquations.T₃) = 0 := by
          rw [Matrix.trace_mul_comm, horth.2.2.2.2.2]
        rw [horth.1, horth.2.1, horth.2.2.1, horth.2.2.2.1, horth.2.2.2.2.1,
          horth.2.2.2.2.2, h21, h32, h13]
        ring
      rw [hexp]
      norm_num
    unfold plaqVertex3
    rw [hF1, hF2, hin]
    norm_num
  · have hc := (plaqVertices_constant_nonabelian LoopEquations.T₁ LoopEquations.T₂).2.2.2.2
    rw [hc, hbr12, hsq3]
    norm_num

/-! ## Part 8: Canonical Gap Statement (`YM-W615`) -/

/-- **Gap YM-W615 (Balaban Quantitative 4th-Order BCH Plaquette Expansion & Non-Abelian Vertices)**:
    Extends `YM-RG06` (`BalabanBlockSpin.Stmt_SmallFieldBCHCurvatureExpansion`) to 3rd and 4th
    order in Frobenius norm:
    (a) Exact order-3 (`(1/12) δ⁴`) and order-4 (`(1/60) δ⁵`) matrix exponential Taylor
        remainder bounds for `‖X‖_F ≤ δ ≤ 1/4`, plus Frobenius Lipschitz stability on `‖·‖_F ≤ 2`;
    (b) Quantitative 2-factor 3rd-order (`O((‖X‖_F + ‖Y‖_F)⁴)`) and 4th-order (`O((‖X‖_F + ‖Y‖_F)⁵)`)
        Baker–Campbell–Hausdorff bounds in both polynomial and Lie-exponential forms;
    (c) Full 3rd- and 4th-order BCH curvature expansion of `plaquetteHolonomy` and
        `wilsonPlaquetteDensity` on any `su(N)` gauge field (`N ≥ 2`, `0 ≤ δ ≤ 1/4`), proving
        `F₁, F₂, F₃, F₄ ∈ su(N)` and isolating the exact cubic 3-gluon commutator vertex `V₃`
        (`O(δ⁴)` remainder) and quartic 4-gluon commutator + Wilson-cosine vertex `V₄`
        (`8192 δ⁵` remainder);
    (d) Coupling-order homogeneity (`ε²`, `ε³`, `ε⁴`), Abelian vanishing of commutator vertices,
        constant non-Abelian Yang–Mills quartic law `V₄(X, Y, X, Y) = (1/(2N)) ‖[X, Y]‖_F²`,
        and explicit `SU(2)` non-vanishing witnesses `V₃ = 1/8` and `V₄ = 1/8`. -/
def Stmt_SmallFieldBCHFourthOrderVertices : Prop :=
  (∀ (N : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 4 →
    ∀ (X : Matrix (Fin N) (Fin N) ℂ), frobNorm X ≤ δ →
      frobNorm (NormedSpace.exp X - expPoly3 X) ≤ (1 / 12 : ℝ) * δ ^ 4 ∧
      frobNorm (NormedSpace.exp X - expPoly4 X) ≤ (1 / 60 : ℝ) * δ ^ 5) ∧
  (∀ (N : ℕ) (X Y : Matrix (Fin N) (Fin N) ℂ),
    frobNorm X ≤ 2 → frobNorm Y ≤ 2 →
    frobNorm (NormedSpace.exp X - NormedSpace.exp Y) ≤ 8 * frobNorm (X - Y)) ∧
  (∀ (N : ℕ) (X Y : Matrix (Fin N) (Fin N) ℂ),
    frobNorm X ≤ 1 / 4 → frobNorm Y ≤ 1 / 4 →
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y -
        expPolyTrunc3 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y)) ≤
      2 * (frobNorm X + frobNorm Y) ^ 4 ∧
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y -
        expPolyTrunc4 (bch2Term1 X Y) (bch2Term2 X Y) (bch2Term3 X Y) (bch2Term4 X Y)) ≤
      (1 / 2 : ℝ) * (frobNorm X + frobNorm Y) ^ 5 ∧
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (bch2Poly4 X Y)) ≤
      (frobNorm X + frobNorm Y) ^ 5) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 4 →
    ∀ (A : Link → Matrix (Fin N) (Fin N) ℂ) (hA : ∀ l, LoopEquations.IsInsuN (A l))
      (p : Plaquette),
      frobNorm (A ⟨p.site, p.dir1⟩) ≤ δ →
      frobNorm (A ⟨shiftSite p.site p.dir1, p.dir2⟩) ≤ δ →
      frobNorm (A ⟨shiftSite p.site p.dir2, p.dir1⟩) ≤ δ →
      frobNorm (A ⟨p.site, p.dir2⟩) ≤ δ →
      let U := expLinkConfig A hA
      let F₁ := plaqFieldCurv1 A p
      let F₂ := plaqFieldCurv2 A p
      let F₃ := plaqFieldCurv3 A p
      let F₄ := plaqFieldCurv4 A p
      let V₂ := plaqFieldVertex2 A p
      let V₃ := plaqFieldVertex3 A p
      let V₄ := plaqFieldVertex4 A p
      (LoopEquations.IsInsuN F₁ ∧ LoopEquations.IsInsuN F₂ ∧
        LoopEquations.IsInsuN F₃ ∧ LoopEquations.IsInsuN F₄) ∧
      (frobNorm ((plaquetteHolonomy U p).1 - expPolyTrunc3 F₁ F₂ F₃) ≤ 2048 * δ ^ 4 ∧
        frobNorm ((plaquetteHolonomy U p).1 - NormedSpace.exp (F₁ + F₂ + F₃)) ≤ 2048 * δ ^ 4 ∧
        |wilsonPlaquetteDensity U p - (V₂ + V₃)| ≤ 2048 * δ ^ 4) ∧
      (frobNorm ((plaquetteHolonomy U p).1 - expPolyTrunc4 F₁ F₂ F₃ F₄) ≤ 8192 * δ ^ 5 ∧
        frobNorm ((plaquetteHolonomy U p).1 - NormedSpace.exp (F₁ + F₂ + F₃ + F₄)) ≤ 4096 * δ ^ 5 ∧
        |wilsonPlaquetteDensity U p - (V₂ + V₃ + V₄)| ≤ 8192 * δ ^ 5)) ∧
  ((∀ (N : ℕ) (ε : ℝ) (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ),
      plaqVertex2 ((ε : ℂ) • X₁) ((ε : ℂ) • X₂) ((ε : ℂ) • X₃) ((ε : ℂ) • X₄) =
        ε ^ 2 * plaqVertex2 X₁ X₂ X₃ X₄ ∧
      plaqVertex3 ((ε : ℂ) • X₁) ((ε : ℂ) • X₂) ((ε : ℂ) • X₃) ((ε : ℂ) • X₄) =
        ε ^ 3 * plaqVertex3 X₁ X₂ X₃ X₄ ∧
      plaqVertex4 ((ε : ℂ) • X₁) ((ε : ℂ) • X₂) ((ε : ℂ) • X₃) ((ε : ℂ) • X₄) =
        ε ^ 4 * plaqVertex4 X₁ X₂ X₃ X₄) ∧
    (∀ (N : ℕ) (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ),
      lieBracket X₁ X₂ = 0 → lieBracket X₁ X₃ = 0 → lieBracket X₁ X₄ = 0 →
      lieBracket X₂ X₃ = 0 → lieBracket X₂ X₄ = 0 → lieBracket X₃ X₄ = 0 →
      plaqCurv2 X₁ X₂ X₃ X₄ = 0 ∧ plaqCurv3 X₁ X₂ X₃ X₄ = 0 ∧ plaqCurv4 X₁ X₂ X₃ X₄ = 0 ∧
      plaqVertex3 X₁ X₂ X₃ X₄ = 0 ∧
      plaqVertex4 X₁ X₂ X₃ X₄ =
        -((1 : ℝ) / (24 * (N : ℝ))) *
          BalabanSmallField.frobNormSq (plaqCurv1 X₁ X₂ X₃ X₄ * plaqCurv1 X₁ X₂ X₃ X₄)) ∧
    (∀ (N : ℕ) (X Y : Matrix (Fin N) (Fin N) ℂ),
      plaqCurv1 X Y X Y = 0 ∧ plaqCurv2 X Y X Y = lieBracket X Y ∧
      plaqVertex2 X Y X Y = 0 ∧ plaqVertex3 X Y X Y = 0 ∧
      plaqVertex4 X Y X Y = ((1 : ℝ) / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (lieBracket X Y)) ∧
    (plaqVertex3 LoopEquations.T₁ LoopEquations.T₂ (-LoopEquations.T₃) 0 = 1 / 8 ∧
      plaqVertex4 LoopEquations.T₁ LoopEquations.T₂ LoopEquations.T₁ LoopEquations.T₂ = 1 / 8))

theorem small_field_bch_fourth_order_vertices : Stmt_SmallFieldBCHFourthOrderVertices := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N δ hδ0 hδ X hX
    have hX2 : frobNorm X ≤ 2 := by linarith
    refine ⟨?_, ?_⟩
    · exact le_trans (frobNorm_exp_sub_expPoly3_le X hX2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNorm_nonneg X) hX 4) (by norm_num))
    · exact le_trans (frobNorm_exp_sub_expPoly4_le X hX2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNorm_nonneg X) hX 5) (by norm_num))
  · intro N X Y hX hY
    exact frobNorm_exp_sub_exp_le X Y hX hY
  · intro N X Y hX hY
    have hXY : frobNorm X + frobNorm Y ≤ 5 / 4 := by linarith
    exact ⟨frobNorm_exp_mul_sub_bch2Trunc3_le X Y hXY,
      frobNorm_exp_mul_sub_bch2Trunc4_le X Y hXY,
      frobNorm_exp_mul_sub_exp_bch2Poly4_le X Y hXY⟩
  · intro N hN δ hδ0 hδ A hA p hb₁ hb₂ hb₃ hb₄
    exact small_field_plaquette_fourth_order hN hδ0 hδ A hA p hb₁ hb₂ hb₃ hb₄
  · refine ⟨?_, ?_, ?_, su2_vertices_nonvanishing⟩
    · intro N ε X₁ X₂ X₃ X₄
      exact plaqVertices_homogeneity ε X₁ X₂ X₃ X₄
    · intro N X₁ X₂ X₃ X₄ h12 h13 h14 h23 h24 h34
      exact plaqVertices_abelian_vanishing X₁ X₂ X₃ X₄ h12 h13 h14 h23 h24 h34
    · intro N X Y
      exact plaqVertices_constant_nonabelian X Y

end YangMillsMassGap.Research.BalabanBCHFourthOrder
