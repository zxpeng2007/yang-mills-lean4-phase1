import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.LatticeSchwingerDyson
import YangMillsMassGap.Research.MultiLinkLoopEq
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.WilsonHessianBakryEmery
import YangMillsMassGap.Research.HelfferSjostrandDecay
import YangMillsMassGap.Research.LatticeOSTransfer
import YangMillsMassGap.Research.MultiSlabTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Temporal-Axial Gauge Bakry–Émery Break Past `N² / 48` to `N² / (4 (4 + 2 √7))` (`YM-W819`)

Formalizes the 4D `SU(N)` Wilson Hessian in temporal axial gauge (`U_{x, 0} = 1` on any
`SymmetricBox Λ`, where only spatial links fluctuate and the Haar Jacobian is identically `1`),
applies the exact all-`N` 2-term Frobenius Young orthant-corner cancellation in each 3D spatial
slice (`k = 3, r = 7`), and unconditionally proves:

1. **Quantitative Break Beyond `N² / 48` (`+29.15%`) and `18×` Sharper Weighted-HS Rate**:
   `37.16 < 4 * (4 + 2 * √7) < 37.17 < 40 < 48`, extending strict volume-uniform Bakry–Émery
   curvature positivity from `β < N² / 48` (`YM-W516`) to `β < N² / (4 * (4 + 2 * √7))`
   (more than `1.29×` wider), while replacing `YM-W601`'s `3 * (1 + 3 e^α)` weighted Hessian
   prefactor by `3 + 2 * √7 + cosh α` (giving an `18×` sharper argument `N² / (2 β)` vs
   `N² / (36 β)` inside the strong-coupling mass-gap logarithm).
2. **Exact Temporal-Axial 4D Wilson Hessian Bound (`(4 + 2 √7) β / N`)**:
   Each 3D spatial slice contributes at most `(2 + 2 √7) β / N` via 3D octant-corner cancellation
   plus opposite-link bounds, and the 2-link temporal plaquettes `U_{k, l} U_{k+1, l}⁻¹` contribute
   at most `2 β / N` (or `(1 + cosh α) β / N` in the exponentially weighted bilinear Hessian).
3. **Volume-Uniform Temporal-Axial Bakry–Émery, Gibbs Lichnerowicz & Unconditional Poincaré**:
   On `0 ≤ β < N² / (4 * (4 + 2 * √7))`, every `IsAxialC3` observable obeys pointwise
   `κ * axialGamma F S ≤ axialWilsonGamma2 β Λ F S` with `κ = N / 4 - (4 + 2 √7) β / N > 0`,
   the Gibbs-integrated Lichnerowicz bound, and the unconditional volume-uniform Poincaré spectral
   gap on the Langevin image `axialWilsonLangevinOp β Λ F`.
4. **Sharpened Temporal-Axial Weighted Helffer–Sjöstrand Exponential Decay**:
   Whenever `κ_α = N / 4 - (β / N) * (3 + 2 * √7 + cosh α) > 0`, every smooth pair `(F, G)`
   supported in `x₀ ≤ tF` and `x₀ ≥ tG` with Poisson solution `u ∈ IsAxialC3` obeys
   `|axialWilsonCov N β Λ F G| ≤ κ_α⁻¹ exp(-α (tG - tF)) √(E_F) √(E_G)`.
5. **Exact Bridge to Canonical `Defs.wilsonOSConnectedTwoPoint`**:
   Via `MultiSlabTransfer.temporal_gauge_reduction_integral` and exact commutation of
   `Defs.timeReflectConfig` with `temporalGaugeBoxConfig`, every pair of box-supported
   gauge-invariant continuous observables has identical OS connected two-point function in
   the canonical 4D Wilson measure and in temporal axial gauge.
-/

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology YangMillsMassGap

namespace YangMillsMassGap.Research.TemporalAxialBakryEmeryBreak

open ChatterjeeRecursion BakryEmerySUN MultiLinkLoopEq WilsonHessianBakryEmery
open HelfferSjostrandDecay MultiSlabTransfer

/-! ## 1. Exact All-`N` 2-Term Frobenius Young Lemma, 3-Link Corner Bound & Threshold Estimates -/

/-- Real trace of the conjugate transpose equals real trace of the matrix. -/
lemma re_trace_star {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace (star M)).re = (Matrix.trace M).re := by
  have htr : Matrix.trace (star M) = star (Matrix.trace M) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.star_apply, star_sum]
  rw [htr, Complex.star_def, Complex.conj_re]

/-- Frobenius norm squared is invariant under conjugate transpose. -/
lemma frobNormSq_star {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (star M) = frobNormSq M := by
  rw [frobNormSq_eq_re_trace_star_mul, frobNormSq_eq_re_trace_star_mul, star_star,
    Matrix.trace_mul_comm]

/-- Frobenius norm squared scales quadratically under complex scalars. -/
lemma frobNormSq_smul {N : ℕ} (z : ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (z • M) = ‖z‖ ^ 2 * frobNormSq M := by
  unfold frobNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Expansion of `frobNormSq` for a real linear combination of two matrices. -/
lemma frobNormSq_real_linear_comb {N : ℕ} (a b : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq ((a : ℂ) • A + (b : ℂ) • B) =
      a ^ 2 * frobNormSq A + b ^ 2 * frobNormSq B +
        2 * a * b * (Matrix.trace (star A * B)).re := by
  rw [frobNormSq_eq_re_trace_star_mul, frobNormSq_eq_re_trace_star_mul,
    frobNormSq_eq_re_trace_star_mul]
  have hstar : star ((a : ℂ) • A + (b : ℂ) • B) = (a : ℂ) • star A + (b : ℂ) • star B := by
    simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal]
  have hmul :
      ((a : ℂ) • star A + (b : ℂ) • star B) * ((a : ℂ) • A + (b : ℂ) • B) =
      ((a * a : ℝ) : ℂ) • (star A * A) + ((a * b : ℝ) : ℂ) • (star A * B) +
        ((b * a : ℝ) : ℂ) • (star B * A) + ((b * b : ℝ) : ℂ) • (star B * B) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
      Complex.ofReal_mul]
    rw [mul_comm (b : ℂ) (a : ℂ)]
    abel
  have hba : (Matrix.trace (star B * A)).re = (Matrix.trace (star A * B)).re := by
    have h1 : star (star B * A) = star A * B := by rw [star_mul, star_star]
    rw [← re_trace_star (star B * A), h1]
  rw [hstar, hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Complex.add_re, Complex.add_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    hba]
  ring

/-- Expansion of `frobNormSq (A + B + C)` for three matrices. -/
lemma frobNormSq_add3 {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A + B + C) =
      frobNormSq A + frobNormSq B + frobNormSq C +
        2 * ((Matrix.trace (star A * B)).re + (Matrix.trace (star A * C)).re +
          (Matrix.trace (star B * C)).re) := by
  have h1 := frobNormSq_real_linear_comb 1 1 (A + B) C
  have h2 := frobNormSq_real_linear_comb 1 1 A B
  simp only [Complex.ofReal_one, one_smul, one_pow, one_mul, mul_one] at h1 h2
  have htr : (Matrix.trace (star (A + B) * C)).re =
      (Matrix.trace (star A * C)).re + (Matrix.trace (star B * C)).re := by
    rw [star_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rw [h1, h2, htr]
  ring

/-- Weighted Frobenius Young inequality with unitary factor `W ∈ SU(N)`:
    `|Re Tr(M^* W P)| ≤ (t / 2) ‖M‖_F² + (1 / (2 t)) ‖P‖_F²` for all `t > 0`. -/
lemma abs_re_trace_star_mul_sun_mul_le_young {N : ℕ}
    (M P : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) {t : ℝ} (ht : 0 < t) :
    |(Matrix.trace (star M * W.1 * P)).re| ≤
      (t / 2) * frobNormSq M + (1 / (2 * t)) * frobNormSq P := by
  rw [Matrix.mul_assoc]
  have hcs := abs_re_trace_mul_le_sqrt_frobNormSq (star M) (W.1 * P)
  rw [frobNormSq_star, frobNormSq_sun_mul W P] at hcs
  have hsq : 0 ≤ (Real.sqrt t * Real.sqrt (frobNormSq M) -
      (1 / Real.sqrt t) * Real.sqrt (frobNormSq P)) ^ 2 := sq_nonneg _
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hst2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hM : (Real.sqrt (frobNormSq M)) ^ 2 = frobNormSq M := Real.sq_sqrt (frobNormSq_nonneg M)
  have hP : (Real.sqrt (frobNormSq P)) ^ 2 = frobNormSq P := Real.sq_sqrt (frobNormSq_nonneg P)
  have hexp : (Real.sqrt t * Real.sqrt (frobNormSq M) -
        (1 / Real.sqrt t) * Real.sqrt (frobNormSq P)) ^ 2 =
      t * frobNormSq M + (1 / t) * frobNormSq P -
        2 * (Real.sqrt (frobNormSq M) * Real.sqrt (frobNormSq P)) := by
    rw [sub_sq, mul_pow, mul_pow, one_div, inv_pow, hst2, hM, hP]
    have hcancel : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hst
    calc t * frobNormSq M -
          2 * (Real.sqrt t * Real.sqrt (frobNormSq M)) * ((Real.sqrt t)⁻¹ * Real.sqrt (frobNormSq P)) +
          t⁻¹ * frobNormSq P
        = t * frobNormSq M + t⁻¹ * frobNormSq P -
            2 * (Real.sqrt t * (Real.sqrt t)⁻¹) *
              (Real.sqrt (frobNormSq M) * Real.sqrt (frobNormSq P)) := by ring
      _ = t * frobNormSq M + (1 / t) * frobNormSq P -
            2 * (Real.sqrt (frobNormSq M) * Real.sqrt (frobNormSq P)) := by
          rw [hcancel, one_div]; ring
  rw [hexp] at hsq
  have hrew : (1 / (2 * t)) * frobNormSq P = (1 / 2) * ((1 / t) * frobNormSq P) := by ring
  linarith

/-- Corner quadratic kernel `q_corner(A, B, W) = (1/N) Re Tr((1/2) A^* W A + (1/2) B^* W B - 2 A^* W B)`. -/
def qCorner {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) : ℝ :=
  ((1 : ℝ) / (N : ℝ)) *
    (Matrix.trace ((1 / 2 : ℂ) • (star A * W.1 * A) +
      (1 / 2 : ℂ) • (star B * W.1 * B) -
      (2 : ℂ) • (star A * W.1 * B))).re

/-- Exact symmetry `qCorner A B W⁻¹ = qCorner B A W` for every `W ∈ SU(N)`. -/
lemma qCorner_inv_eq_swap {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) :
    qCorner A B W⁻¹ = qCorner B A W := by
  unfold qCorner
  refine congrArg (fun x => ((1 : ℝ) / (N : ℝ)) * x) ?_
  have hWinv : (W⁻¹).1 = star W.1 := rfl
  have hstar :
      star ((1 / 2 : ℂ) • (star A * (W⁻¹).1 * A) + (1 / 2 : ℂ) • (star B * (W⁻¹).1 * B) -
        (2 : ℂ) • (star A * (W⁻¹).1 * B)) =
      (1 / 2 : ℂ) • (star B * W.1 * B) + (1 / 2 : ℂ) • (star A * W.1 * A) -
        (2 : ℂ) • (star B * W.1 * A) := by
    have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
      simp [Complex.star_def]
    have htwo : star ((2 : ℂ)) = (2 : ℂ) := by
      simp [Complex.star_def]
    rw [hWinv, star_sub, star_add, star_smul, star_smul, star_smul, hhalf, htwo]
    simp only [star_mul, star_star, Matrix.mul_assoc]
    abel
  rw [← re_trace_star, hstar]

/-- **Exact All-`N` 2-Term Frobenius Young Corner Pair Bound**:
    for every `N`, `A, B ∈ M_N(ℂ)`, `W ∈ SU(N)`, and `r > 0`,
    `|Re Tr((1/2) A^* W A + (1/2) B^* W B - 2 A^* W B)|
      ≤ ((r + 5) / (4 √r)) (‖A‖_F² + ‖B‖_F²) - (2 / √r) Re Tr(A^* B)`. -/
theorem abs_qCorner_unscaled_le {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) {r : ℝ} (hr : 0 < r) :
    |(Matrix.trace ((1 / 2 : ℂ) • (star A * W.1 * A) +
        (1 / 2 : ℂ) • (star B * W.1 * B) -
        (2 : ℂ) • (star A * W.1 * B))).re| ≤
      ((r + 5) / (4 * Real.sqrt r)) * (frobNormSq A + frobNormSq B) -
        (2 / Real.sqrt r) * (Matrix.trace (star A * B)).re := by
  let P1 : Matrix (Fin N) (Fin N) ℂ := (1 / 2 : ℂ) • (((1 : ℝ) : ℂ) • A + ((-2 : ℝ) : ℂ) • B)
  let M2 : Matrix (Fin N) (Fin N) ℂ := (1 / 2 : ℂ) • (((-2 : ℝ) : ℂ) • A + ((1 : ℝ) : ℂ) • B)
  have hsplit :
      (1 / 2 : ℂ) • (star A * W.1 * A) + (1 / 2 : ℂ) • (star B * W.1 * B) -
        (2 : ℂ) • (star A * W.1 * B) =
      star A * W.1 * P1 + star M2 * W.1 * B := by
    have hM2star : star M2 = (1 / 2 : ℂ) • (((-2 : ℂ) • star A) + star B) := by
      dsimp only [M2]
      rw [star_smul, star_add, star_smul, star_smul]
      simp
    dsimp only [P1]
    rw [hM2star]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat, one_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, Matrix.trace_add, Complex.add_re]
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have ht1 : 0 < Real.sqrt r / 2 := by positivity
  have ht2 : 0 < 2 / Real.sqrt r := by positivity
  have hb1 := abs_re_trace_star_mul_sun_mul_le_young A P1 W ht1
  have hb2 := abs_re_trace_star_mul_sun_mul_le_young M2 B W ht2
  have hnorm_half : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_ofNat]
    norm_num
  have hP1 : frobNormSq P1 =
      (1 / 4 : ℝ) * (frobNormSq A + 4 * frobNormSq B - 4 * (Matrix.trace (star A * B)).re) := by
    dsimp only [P1]
    rw [frobNormSq_smul, hnorm_half, frobNormSq_real_linear_comb 1 (-2) A B]
    ring
  have hM2 : frobNormSq M2 =
      (1 / 4 : ℝ) * (4 * frobNormSq A + frobNormSq B - 4 * (Matrix.trace (star A * B)).re) := by
    dsimp only [M2]
    rw [frobNormSq_smul, hnorm_half, frobNormSq_real_linear_comb (-2) 1 A B]
    ring
  rw [hP1] at hb1
  rw [hM2] at hb2
  have htri := abs_add_le (Matrix.trace (star A * W.1 * P1)).re (Matrix.trace (star M2 * W.1 * B)).re
  have hsr_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have halg :
      ((Real.sqrt r / 2) / 2 * frobNormSq A +
        1 / (2 * (Real.sqrt r / 2)) *
          ((1 / 4 : ℝ) * (frobNormSq A + 4 * frobNormSq B - 4 * (Matrix.trace (star A * B)).re))) +
      ((2 / Real.sqrt r) / 2 *
          ((1 / 4 : ℝ) * (4 * frobNormSq A + frobNormSq B - 4 * (Matrix.trace (star A * B)).re)) +
        1 / (2 * (2 / Real.sqrt r)) * frobNormSq B) =
      ((r + 5) / (4 * Real.sqrt r)) * (frobNormSq A + frobNormSq B) -
        (2 / Real.sqrt r) * (Matrix.trace (star A * B)).re := by
    have hsr_ne : Real.sqrt r ≠ 0 := hsr_pos.ne'
    field_simp [hsr_ne]
    rw [Real.sq_sqrt hr.le]
    ring
  linarith

/-- Scaled corner pair bound for `|qCorner A B W|`, plus nonnegativity of its RHS. -/
theorem abs_qCorner_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (W : SUN N)
    {r : ℝ} (hr : 0 < r) :
    |qCorner A B W| ≤
      ((1 : ℝ) / (N : ℝ)) *
        (((r + 5) / (4 * Real.sqrt r)) * (frobNormSq A + frobNormSq B) -
          (2 / Real.sqrt r) * (Matrix.trace (star A * B)).re) := by
  unfold qCorner
  have hN_nn : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hN_nn]
  exact mul_le_mul_of_nonneg_left (abs_qCorner_unscaled_le A B W hr) hN_nn

/-- Nonnegativity of the corner pair bound RHS (so absent boundary plaquettes contribute `0 ≤ RHS`). -/
lemma qCorner_rhs_nonneg {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) {r : ℝ} (hr : 0 < r) :
    0 ≤ ((1 : ℝ) / (N : ℝ)) *
      (((r + 5) / (4 * Real.sqrt r)) * (frobNormSq A + frobNormSq B) -
        (2 / Real.sqrt r) * (Matrix.trace (star A * B)).re) :=
  (abs_nonneg (qCorner A B (1 : SUN N))).trans (abs_qCorner_le A B 1 hr)

/-- **Sharp All-`N` 3-Link Orthant Corner Bound (`k = 3, r = 7`)**:
    for any 3 vectors `A : Fin 3 → su(N)`, arbitrary `W_q ∈ SU(N)`, and arbitrary boundary
    presence mask `present`, summing over the 3 pairs `i < j` gives `≤ (√7 / (2 N)) ∑_i g₁(A_i)`. -/
theorem sum_orthantCorner3_le {N : ℕ}
    (A : Fin 3 → Matrix (Fin N) (Fin N) ℂ) (hA : ∀ i, LoopEquations.IsInsuN (A i))
    (present : { q : Fin 3 × Fin 3 // q.1 < q.2 } → Prop) [DecidablePred present]
    (W : { q : Fin 3 × Fin 3 // q.1 < q.2 } → SUN N) :
    ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
        (if present q then |qCorner (A q.1.1) (A q.1.2) (W q)| else 0) ≤
      (Real.sqrt 7 / (2 * (N : ℝ))) * ∑ i : Fin 3, g1NormSq (A i) := by
  have h7 : (0 : ℝ) < 7 := by norm_num
  have hstep :
      ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (if present q then |qCorner (A q.1.1) (A q.1.2) (W q)| else 0) ≤
      ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
        ((1 : ℝ) / (N : ℝ)) *
          (((7 + 5 : ℝ) / (4 * Real.sqrt 7)) * (frobNormSq (A q.1.1) + frobNormSq (A q.1.2)) -
            (2 / Real.sqrt 7) * (Matrix.trace (star (A q.1.1) * A q.1.2)).re) := by
    refine Finset.sum_le_sum fun q _ => ?_
    split_ifs
    · exact abs_qCorner_le (A q.1.1) (A q.1.2) (W q) h7
    · exact qCorner_rhs_nonneg (A q.1.1) (A q.1.2) h7
  -- Explicitly enumerate the 3 pairs `(0, 1), (0, 2), (1, 2)`
  let q01 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
  let q02 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 2), by decide⟩
  let q12 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(1, 2), by decide⟩
  have huniv : (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }) = {q01, q02, q12} := by
    decide
  have hsum3 :
      (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
        ((1 : ℝ) / (N : ℝ)) *
          (((7 + 5 : ℝ) / (4 * Real.sqrt 7)) * (frobNormSq (A q.1.1) + frobNormSq (A q.1.2)) -
            (2 / Real.sqrt 7) * (Matrix.trace (star (A q.1.1) * A q.1.2)).re)) =
      ((1 : ℝ) / (N : ℝ)) *
        ((6 / Real.sqrt 7) * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2)) -
          (2 / Real.sqrt 7) * ((Matrix.trace (star (A 0) * A 1)).re +
            (Matrix.trace (star (A 0) * A 2)).re +
            (Matrix.trace (star (A 1) * A 2)).re)) := by
    rw [huniv]
    have h01_02 : q01 ≠ q02 := by decide
    have h01_12 : q01 ≠ q12 := by decide
    have h02_12 : q02 ≠ q12 := by decide
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01_02, h01_12, h02_12,
      or_self, not_false_eq_true, Finset.sum_singleton, q01, q02, q12]
    ring
  have hnn_sum3 : 0 ≤ frobNormSq (A 0 + A 1 + A 2) := frobNormSq_nonneg _
  rw [frobNormSq_add3] at hnn_sum3
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr h7
  have hs7_sq : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt h7.le
  have hinner :
      (6 / Real.sqrt 7) * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2)) -
        (2 / Real.sqrt 7) * ((Matrix.trace (star (A 0) * A 1)).re +
          (Matrix.trace (star (A 0) * A 2)).re +
          (Matrix.trace (star (A 1) * A 2)).re) ≤
      Real.sqrt 7 * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2)) := by
    have hinv_nn : 0 ≤ (1 / Real.sqrt 7 : ℝ) := by positivity
    have hmul := mul_nonneg hinv_nn hnn_sum3
    have h7eq : (7 / Real.sqrt 7 : ℝ) = Real.sqrt 7 := by
      field_simp [hs7_pos.ne']
      linarith [hs7_sq]
    have hdist : (1 / Real.sqrt 7 : ℝ) *
        (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2) +
          2 * ((Matrix.trace (star (A 0) * A 1)).re + (Matrix.trace (star (A 0) * A 2)).re +
            (Matrix.trace (star (A 1) * A 2)).re)) =
        (7 / Real.sqrt 7) * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2)) -
        ((6 / Real.sqrt 7) * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2)) -
          (2 / Real.sqrt 7) * ((Matrix.trace (star (A 0) * A 1)).re +
            (Matrix.trace (star (A 0) * A 2)).re +
            (Matrix.trace (star (A 1) * A 2)).re)) := by ring
    have h7A : (7 / Real.sqrt 7) * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2)) =
        Real.sqrt 7 * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2)) := by
      rw [h7eq]
    linarith
  have hN_nn : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
  have hbound :
      ((1 : ℝ) / (N : ℝ)) *
        ((6 / Real.sqrt 7) * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2)) -
          (2 / Real.sqrt 7) * ((Matrix.trace (star (A 0) * A 1)).re +
            (Matrix.trace (star (A 0) * A 2)).re +
            (Matrix.trace (star (A 1) * A 2)).re)) ≤
      (Real.sqrt 7 / (2 * (N : ℝ))) * ∑ i : Fin 3, g1NormSq (A i) := by
    have hg1 : ∑ i : Fin 3, g1NormSq (A i) =
        2 * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2)) := by
      rw [Fin.sum_univ_three, g1NormSq_eq_two_mul_frobNormSq (hA 0),
        g1NormSq_eq_two_mul_frobNormSq (hA 1), g1NormSq_eq_two_mul_frobNormSq (hA 2)]
      ring
    rw [hg1]
    have hrhs_eq : (Real.sqrt 7 / (2 * (N : ℝ))) *
        (2 * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2))) =
        ((1 : ℝ) / (N : ℝ)) *
          (Real.sqrt 7 * (frobNormSq (A 0) + frobNormSq (A 1) + frobNormSq (A 2))) := by
      ring
    rw [hrhs_eq]
    exact mul_le_mul_of_nonneg_left hinner hN_nn
  exact hstep.trans (hsum3.le.trans hbound)

/-! ### Quantitative Threshold Lemmas (`37.16 < 4(4 + 2√7) < 37.17 < 48` & `18×` Weighted-HS Gain) -/

lemma four_mul_four_add_two_sqrt_seven_bounds :
    (3716 / 100 : ℝ) < 4 * (4 + 2 * Real.sqrt 7) ∧
    4 * (4 + 2 * Real.sqrt 7) < (3717 / 100 : ℝ) := by
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

lemma axial_threshold_breaks_N2_div_48 {N : ℕ} (hN : 2 ≤ N) :
    (129 / 100 : ℝ) * ((N : ℝ) ^ 2 / 48) < (N : ℝ) ^ 2 / (4 * (4 + 2 * Real.sqrt 7)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have ⟨hlo, hhi⟩ := four_mul_four_add_two_sqrt_seven_bounds
  have hden_pos : 0 < 4 * (4 + 2 * Real.sqrt 7) := by linarith
  rw [lt_div_iff₀ hden_pos]
  nlinarith [mul_lt_mul_of_pos_left hhi hNpos]

lemma weighted_hs_18x_log_threshold {N : ℕ} (hN : 2 ≤ N) {β α : ℝ}
    (hβ : 0 < β) (hα : 0 ≤ α)
    (hexp : Real.exp α < (N : ℝ) ^ 2 / (2 * β) - (7 + 4 * Real.sqrt 7)) :
    0 < (N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hneg : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcosh : Real.cosh α ≤ (Real.exp α + 1) / 2 := by
    rw [Real.cosh_eq]
    linarith
  have hstep : 3 + 2 * Real.sqrt 7 + Real.cosh α < (N : ℝ) ^ 2 / (4 * β) := by
    have : (Real.exp α + 1) / 2 < (N : ℝ) ^ 2 / (4 * β) - (3 + 2 * Real.sqrt 7) := by
      have hdiv : (N : ℝ) ^ 2 / (2 * β) = 2 * ((N : ℝ) ^ 2 / (4 * β)) := by ring
      linarith
    linarith
  have hmul : (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α) <
      (β / (N : ℝ)) * ((N : ℝ) ^ 2 / (4 * β)) :=
    mul_lt_mul_of_pos_left hstep (div_pos hβ hNpos)
  have hsimpl : (β / (N : ℝ)) * ((N : ℝ) ^ 2 / (4 * β)) = (N : ℝ) / 4 := by
    field_simp [hβ.ne', hNpos.ne']
  linarith

/-! ## 2. 3D Spatial Slice Corner-Opposite Decomposition & `(2 + 2√7) / N` Bound -/

/-- Backward spatial shift `y ↦ y - e_i` in 3D. -/
def unshiftSpatialSite (y : Fin 3 → ℤ) (i : Fin 3) : Fin 3 → ℤ :=
  fun j => y j - if j = i then 1 else 0

lemma shiftSpatialSite_unshiftSpatialSite (y : Fin 3 → ℤ) (i : Fin 3) :
    shiftSpatialSite (unshiftSpatialSite y i) i = y := by
  funext j
  simp only [shiftSpatialSite, unshiftSpatialSite]
  split_ifs <;> ring

lemma unshiftSpatialSite_shiftSpatialSite (y : Fin 3 → ℤ) (i : Fin 3) :
    unshiftSpatialSite (shiftSpatialSite y i) i = y := by
  funext j
  simp only [shiftSpatialSite, unshiftSpatialSite]
  split_ifs <;> ring

lemma shiftSpatialSite_comm (y : Fin 3 → ℤ) (i j : Fin 3) :
    shiftSpatialSite (shiftSpatialSite y i) j = shiftSpatialSite (shiftSpatialSite y j) i := by
  funext m
  simp only [shiftSpatialSite]
  ring

lemma unshiftSpatialSite_shiftSpatialSite_ne (y : Fin 3 → ℤ) {i j : Fin 3} (_hij : i ≠ j) :
    unshiftSpatialSite (shiftSpatialSite y j) i = shiftSpatialSite (unshiftSpatialSite y i) j := by
  funext m
  simp only [shiftSpatialSite, unshiftSpatialSite]
  split_ifs <;> ring

/-- Extend a 3D slice gauge configuration to all `(y, i)` by `1` outside `sliceLinks Ls`. -/
def extSliceCfg {N : ℕ} {Ls : ℕ} (A : SliceConfig N Ls) (y : Fin 3 → ℤ) (i : Fin 3) : SUN N :=
  if h : (y, i) ∈ sliceLinks Ls then A ⟨(y, i), h⟩ else 1

/-- Extend a 3D slice tangent field to all `(y, i)` by `0` outside `sliceLinks Ls`. -/
def extSliceVec {N : ℕ} {Ls : ℕ} (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (y : Fin 3 → ℤ) (i : Fin 3) : Matrix (Fin N) (Fin N) ℂ :=
  if h : (y, i) ∈ sliceLinks Ls then X ⟨(y, i), h⟩ else 0

lemma isInsuN_extSliceVec {N : ℕ} {Ls : ℕ}
    {X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (y : Fin 3 → ℤ) (i : Fin 3) : LoopEquations.IsInsuN (extSliceVec X y i) := by
  unfold extSliceVec
  split_ifs with h
  · exact hX ⟨(y, i), h⟩
  · exact isInsuN_zero

/-- Endpoint-transported 3D tangent vector at site `y`, axis `i`, and sign `s` (`true = +i`, `false = -i`). -/
def endpointVec3D {N : ℕ} {Ls : ℕ} (A : SliceConfig N Ls)
    (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (y : Fin 3 → ℤ) (i : Fin 3) (s : Bool) : Matrix (Fin N) (Fin N) ℂ :=
  if s then extSliceVec X y i
  else
    let y' := unshiftSpatialSite y i;
    -((extSliceCfg A y' i)⁻¹.1 * extSliceVec X y' i * (extSliceCfg A y' i).1)

lemma isInsuN_endpointVec3D {N : ℕ} {Ls : ℕ} (A : SliceConfig N Ls)
    {X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (y : Fin 3 → ℤ) (i : Fin 3) (s : Bool) :
    LoopEquations.IsInsuN (endpointVec3D A X y i s) := by
  unfold endpointVec3D
  cases s
  · dsimp only
    have hc := isInsuN_conj_sun (extSliceCfg A (unshiftSpatialSite y i) i)⁻¹
      (isInsuN_extSliceVec hX (unshiftSpatialSite y i) i)
    rw [inv_inv] at hc
    exact isInsuN_neg hc
  · exact isInsuN_extSliceVec hX y i

lemma g1NormSq_endpointVec3D_true {N : ℕ} {Ls : ℕ} (A : SliceConfig N Ls)
    (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ) (y : Fin 3 → ℤ) (i : Fin 3) :
    g1NormSq (endpointVec3D A X y i true) = g1NormSq (extSliceVec X y i) := rfl

lemma g1NormSq_endpointVec3D_false {N : ℕ} {Ls : ℕ} (A : SliceConfig N Ls)
    {X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (y : Fin 3 → ℤ) (i : Fin 3) :
    g1NormSq (endpointVec3D A X y i false) =
      g1NormSq (extSliceVec X (unshiftSpatialSite y i) i) := by
  rw [g1NormSq_eq_two_mul_frobNormSq (isInsuN_endpointVec3D A hX y i false),
    g1NormSq_eq_two_mul_frobNormSq (isInsuN_extSliceVec hX (unshiftSpatialSite y i) i)]
  unfold endpointVec3D
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [frobNormSq_neg]
  have hc := frobNormSq_conj_sun (extSliceCfg A (unshiftSpatialSite y i) i)⁻¹
    (extSliceVec X (unshiftSpatialSite y i) i)
  rw [inv_inv] at hc
  rw [hc]

/-- Exact 4-link plaquette Hessian decomposition into 4 corners plus 2 opposite-link terms,
    for arbitrary `g1..g4 ∈ SU(N)` and `X1..X4 ∈ su(N)`. -/
theorem plaq4_hess_eq_four_corners_add_opposites {N : ℕ}
    (g1 g2 g3 g4 : SUN N) (X1 X2 X3 X4 : Matrix (Fin N) (Fin N) ℂ)
    (hX1 : LoopEquations.IsInsuN X1) (hX2 : LoopEquations.IsInsuN X2)
    (hX3 : LoopEquations.IsInsuN X3) (hX4 : LoopEquations.IsInsuN X4) :
    let Up : SUN N := g1 * g2 * g3⁻¹ * g4⁻¹;
    let Y1 := X1;
    let Y2 := g1.1 * X2 * (g1⁻¹).1;
    let W3 : SUN N := g1 * g2 * g3⁻¹;
    let Y3 := -(W3.1 * X3 * (W3⁻¹).1);
    let Y4 := -(Up.1 * X4 * (Up⁻¹).1);
    let ker := Y1 * Y1 + Y2 * Y2 + Y3 * Y3 + Y4 * Y4 +
      (2 : ℂ) • (Y1 * Y2 + Y1 * Y3 + Y1 * Y4 + Y2 * Y3 + Y2 * Y4 + Y3 * Y4);
    -((1 : ℝ) / (N : ℝ)) * (Matrix.trace (ker * Up.1)).re =
      qCorner X1 X4 Up +
      qCorner (-(g1⁻¹.1 * X1 * g1.1)) X2 (g1⁻¹ * Up * g1)⁻¹ +
      qCorner (-(g3⁻¹.1 * X3 * g3.1)) (-(g2⁻¹.1 * X2 * g2.1)) ((g1 * g2)⁻¹ * Up * (g1 * g2)) +
      qCorner X3 (-(g4⁻¹.1 * X4 * g4.1)) (g4⁻¹ * Up * g4)⁻¹ +
      (-((2 : ℝ) / (N : ℝ)) * (Matrix.trace ((Y1 * Y3 + Y2 * Y4) * Up.1)).re) := by
  intro Up Y1 Y2 W3 Y3 Y4 ker
  have hmul_inv : ∀ g : SUN N, g.1 * (g⁻¹).1 = 1 := fun g => by
    change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
  have hinv_mul : ∀ g : SUN N, (g⁻¹).1 * g.1 = 1 := fun g => by
    change (g⁻¹ * g).1 = 1; rw [inv_mul_cancel]; rfl
  -- Helper: trace invariance under `SU(N)` conjugation
  have htr_conj : ∀ (g : SUN N) (M : Matrix (Fin N) (Fin N) ℂ),
      Matrix.trace (g.1 * M * (g⁻¹).1) = Matrix.trace M := fun g M => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv_mul g, Matrix.one_mul]
  -- Evaluate Corner 0: `qCorner X1 X4 Up`
  have hc0 : qCorner X1 X4 Up =
      -((1 : ℝ) / (N : ℝ)) *
        ((1 / 2 : ℝ) * (Matrix.trace (Y1 * Y1 * Up.1)).re +
         (1 / 2 : ℝ) * (Matrix.trace (Y4 * Y4 * Up.1)).re +
         2 * (Matrix.trace (Y1 * Y4 * Up.1)).re) := by
    unfold qCorner
    have h1 : Matrix.trace (star X1 * Up.1 * X1) = -Matrix.trace (Y1 * Y1 * Up.1) := by
      rw [hX1.1, Matrix.trace_mul_comm (-(X1) * Up.1) X1]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc, Y1]
    have h4 : Matrix.trace (star X4 * Up.1 * X4) = -Matrix.trace (Y4 * Y4 * Up.1) := by
      have hY4sq : Y4 * Y4 * Up.1 = Up.1 * (X4 * X4) := by
        dsimp only [Y4]
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Up⁻¹).1 Up.1, hinv_mul Up, Matrix.one_mul, Matrix.mul_one]
      rw [hX4.1, hY4sq, Matrix.trace_mul_comm Up.1 (X4 * X4),
        Matrix.trace_mul_comm (-X4 * Up.1) X4]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
    have h14 : Matrix.trace (star X1 * Up.1 * X4) = Matrix.trace (Y1 * Y4 * Up.1) := by
      have hY14 : Y1 * Y4 * Up.1 = -X1 * Up.1 * X4 := by
        dsimp only [Y1, Y4]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        rw [hinv_mul Up, Matrix.mul_one]
      rw [hX1.1, hY14]
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, h1, h4, h14]
    have hhalf : ((1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
    have htwo : ((2 : ℂ)) = (((2 : ℝ) : ℂ)) := by norm_num
    rw [hhalf, htwo, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.neg_re, Complex.neg_re]
    ring
  -- Evaluate Corner 1: `qCorner (-(g1⁻¹ X1 g1)) X2 (g1⁻¹ Up g1)⁻¹ = qCorner X2 (-(g1⁻¹ X1 g1)) (g1⁻¹ Up g1)`
  have hc1 : qCorner (-(g1⁻¹.1 * X1 * g1.1)) X2 (g1⁻¹ * Up * g1)⁻¹ =
      -((1 : ℝ) / (N : ℝ)) *
        ((1 / 2 : ℝ) * (Matrix.trace (Y1 * Y1 * Up.1)).re +
         (1 / 2 : ℝ) * (Matrix.trace (Y2 * Y2 * Up.1)).re +
         2 * (Matrix.trace (Y1 * Y2 * Up.1)).re) := by
    rw [qCorner_inv_eq_swap]
    unfold qCorner
    set A1 := -(g1⁻¹.1 * X1 * g1.1)
    have hA1 : LoopEquations.IsInsuN A1 := by
      have hc := isInsuN_conj_sun g1⁻¹ hX1
      rw [inv_inv] at hc
      exact isInsuN_neg hc
    have hW1 : (g1⁻¹ * Up * g1).1 = (g1⁻¹).1 * Up.1 * g1.1 := by
      simp only [Submonoid.coe_mul]
    have h2 : Matrix.trace (star X2 * (g1⁻¹ * Up * g1).1 * X2) = -Matrix.trace (Y2 * Y2 * Up.1) := by
      rw [hX2.1, hW1, ← htr_conj g1 (-X2 * ((g1⁻¹).1 * Up.1 * g1.1) * X2)]
      have heq : g1.1 * (-X2 * ((g1⁻¹).1 * Up.1 * g1.1) * X2) * (g1⁻¹).1 =
          -(Y2 * Up.1 * Y2) := by
        dsimp only [Y2]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [heq, Matrix.trace_neg, Matrix.trace_mul_comm (Y2 * Up.1) Y2, ← Matrix.mul_assoc]
    have h1 : Matrix.trace (star A1 * (g1⁻¹ * Up * g1).1 * A1) = -Matrix.trace (Y1 * Y1 * Up.1) := by
      rw [hA1.1, hW1, ← htr_conj g1 (-A1 * ((g1⁻¹).1 * Up.1 * g1.1) * A1)]
      have heq : g1.1 * (-A1 * ((g1⁻¹).1 * Up.1 * g1.1) * A1) * (g1⁻¹).1 =
          -(Y1 * Up.1 * Y1) := by
        dsimp only [A1, Y1]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc g1.1 (g1⁻¹).1, hmul_inv g1, Matrix.one_mul,
          ← Matrix.mul_assoc g1.1 (g1⁻¹).1, hmul_inv g1, Matrix.one_mul,
          ← Matrix.mul_assoc g1.1 (g1⁻¹).1, hmul_inv g1, Matrix.one_mul, Matrix.mul_one]
      rw [heq, Matrix.trace_neg, Matrix.trace_mul_comm (Y1 * Up.1) Y1, ← Matrix.mul_assoc]
    have h12 : Matrix.trace (star X2 * (g1⁻¹ * Up * g1).1 * A1) = Matrix.trace (Y1 * Y2 * Up.1) := by
      rw [hX2.1, hW1, ← htr_conj g1 (-X2 * ((g1⁻¹).1 * Up.1 * g1.1) * A1)]
      have heq : g1.1 * (-X2 * ((g1⁻¹).1 * Up.1 * g1.1) * A1) * (g1⁻¹).1 = Y2 * Up.1 * Y1 := by
        dsimp only [A1, Y1, Y2]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc g1.1 (g1⁻¹).1, hmul_inv g1, Matrix.one_mul, Matrix.mul_one]
      rw [heq, Matrix.trace_mul_comm (Y2 * Up.1) Y1, ← Matrix.mul_assoc]
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, h2, h1, h12]
    have hhalf : ((1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
    have htwo : ((2 : ℂ)) = (((2 : ℝ) : ℂ)) := by norm_num
    rw [hhalf, htwo, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.neg_re, Complex.neg_re]
    ring
  -- Evaluate Corner 2: `qCorner (-(g3⁻¹ X3 g3)) (-(g2⁻¹ X2 g2)) ((g1 * g2)⁻¹ * Up * (g1 * g2))`
  have hc2 : qCorner (-(g3⁻¹.1 * X3 * g3.1)) (-(g2⁻¹.1 * X2 * g2.1))
        ((g1 * g2)⁻¹ * Up * (g1 * g2)) =
      -((1 : ℝ) / (N : ℝ)) *
        ((1 / 2 : ℝ) * (Matrix.trace (Y2 * Y2 * Up.1)).re +
         (1 / 2 : ℝ) * (Matrix.trace (Y3 * Y3 * Up.1)).re +
         2 * (Matrix.trace (Y2 * Y3 * Up.1)).re) := by
    unfold qCorner
    set A2 := -(g3⁻¹.1 * X3 * g3.1)
    set B2 := -(g2⁻¹.1 * X2 * g2.1)
    have hA2 : LoopEquations.IsInsuN A2 := by
      have hc := isInsuN_conj_sun g3⁻¹ hX3; rw [inv_inv] at hc; exact isInsuN_neg hc
    have hB2 : LoopEquations.IsInsuN B2 := by
      have hc := isInsuN_conj_sun g2⁻¹ hX2; rw [inv_inv] at hc; exact isInsuN_neg hc
    let g12 : SUN N := g1 * g2
    have hA2conj : g12.1 * A2 * (g12⁻¹).1 = Y3 := by
      have hW3 : W3 = g12 * g3⁻¹ := rfl
      have hW3inv : W3⁻¹ = g3 * g12⁻¹ := by rw [hW3, mul_inv_rev, inv_inv]
      dsimp only [A2, Y3]
      rw [hW3, hW3inv]
      simp only [Submonoid.coe_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have hB2conj : g12.1 * B2 * (g12⁻¹).1 = -Y2 := by
      have h12inv : (g12⁻¹).1 = (g2⁻¹).1 * (g1⁻¹).1 := by
        change ((g1 * g2)⁻¹).1 = _; rw [mul_inv_rev]; rfl
      dsimp only [B2, Y2, g12]
      rw [h12inv]
      simp only [Submonoid.coe_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g2.1 (g2⁻¹).1, hmul_inv g2, Matrix.one_mul,
        ← Matrix.mul_assoc g2.1 (g2⁻¹).1, hmul_inv g2, Matrix.one_mul]
    have hW2 : (g12⁻¹ * Up * g12).1 = (g12⁻¹).1 * Up.1 * g12.1 := by
      simp only [Submonoid.coe_mul]
    have h3 : Matrix.trace (star A2 * (g12⁻¹ * Up * g12).1 * A2) = -Matrix.trace (Y3 * Y3 * Up.1) := by
      rw [hA2.1, hW2, ← htr_conj g12 (-A2 * ((g12⁻¹).1 * Up.1 * g12.1) * A2)]
      have heq : g12.1 * (-A2 * ((g12⁻¹).1 * Up.1 * g12.1) * A2) * (g12⁻¹).1 =
          -((g12.1 * A2 * (g12⁻¹).1) * Up.1 * (g12.1 * A2 * (g12⁻¹).1)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [heq, hA2conj, Matrix.trace_neg, Matrix.trace_mul_comm (Y3 * Up.1) Y3, ← Matrix.mul_assoc]
    have h2 : Matrix.trace (star B2 * (g12⁻¹ * Up * g12).1 * B2) = -Matrix.trace (Y2 * Y2 * Up.1) := by
      rw [hB2.1, hW2, ← htr_conj g12 (-B2 * ((g12⁻¹).1 * Up.1 * g12.1) * B2)]
      have heq : g12.1 * (-B2 * ((g12⁻¹).1 * Up.1 * g12.1) * B2) * (g12⁻¹).1 =
          -((g12.1 * B2 * (g12⁻¹).1) * Up.1 * (g12.1 * B2 * (g12⁻¹).1)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [heq, hB2conj]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg]
      rw [Matrix.trace_mul_comm (Y2 * Up.1) Y2, ← Matrix.mul_assoc]
    have h23 : Matrix.trace (star A2 * (g12⁻¹ * Up * g12).1 * B2) = Matrix.trace (Y2 * Y3 * Up.1) := by
      rw [hA2.1, hW2, ← htr_conj g12 (-A2 * ((g12⁻¹).1 * Up.1 * g12.1) * B2)]
      have heq : g12.1 * (-A2 * ((g12⁻¹).1 * Up.1 * g12.1) * B2) * (g12⁻¹).1 =
          -((g12.1 * A2 * (g12⁻¹).1) * Up.1 * (g12.1 * B2 * (g12⁻¹).1)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [heq, hA2conj, hB2conj]
      simp only [Matrix.mul_neg, neg_neg]
      rw [Matrix.trace_mul_comm (Y3 * Up.1) Y2, ← Matrix.mul_assoc]
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, h3, h2, h23]
    have hhalf : ((1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
    have htwo : ((2 : ℂ)) = (((2 : ℝ) : ℂ)) := by norm_num
    rw [hhalf, htwo, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.neg_re, Complex.neg_re]
    ring
  -- Evaluate Corner 3: `qCorner X3 (-(g4⁻¹ X4 g4)) (g4⁻¹ Up g4)⁻¹ = qCorner (-(g4⁻¹ X4 g4)) X3 (g4⁻¹ Up g4)`
  have hc3 : qCorner X3 (-(g4⁻¹.1 * X4 * g4.1)) (g4⁻¹ * Up * g4)⁻¹ =
      -((1 : ℝ) / (N : ℝ)) *
        ((1 / 2 : ℝ) * (Matrix.trace (Y3 * Y3 * Up.1)).re +
         (1 / 2 : ℝ) * (Matrix.trace (Y4 * Y4 * Up.1)).re +
         2 * (Matrix.trace (Y3 * Y4 * Up.1)).re) := by
    rw [qCorner_inv_eq_swap]
    unfold qCorner
    set B3 := -(g4⁻¹.1 * X4 * g4.1)
    have hB3 : LoopEquations.IsInsuN B3 := by
      have hc := isInsuN_conj_sun g4⁻¹ hX4; rw [inv_inv] at hc; exact isInsuN_neg hc
    have hUp_eq : Up = W3 * g4⁻¹ := rfl
    have hW3_eq : g4⁻¹ * Up * g4 = g4⁻¹ * W3 := by
      rw [hUp_eq, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    have hW3val : (g4⁻¹ * Up * g4).1 = (g4⁻¹).1 * W3.1 := by
      rw [hW3_eq]; rfl
    have hB3_eval : Matrix.trace (star B3 * (g4⁻¹ * Up * g4).1 * B3) = -Matrix.trace (Y4 * Y4 * Up.1) := by
      rw [hB3.1, ← htr_conj g4 (-B3 * (g4⁻¹ * Up * g4).1 * B3)]
      have hUp4 : (g4⁻¹ * Up * g4).1 = (g4⁻¹).1 * Up.1 * g4.1 := by simp only [Submonoid.coe_mul]
      rw [hUp4]
      have heq : g4.1 * (-B3 * ((g4⁻¹).1 * Up.1 * g4.1) * B3) * (g4⁻¹).1 = -(X4 * Up.1 * X4) := by
        dsimp only [B3]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc g4.1 (g4⁻¹).1, hmul_inv g4, Matrix.one_mul,
          ← Matrix.mul_assoc g4.1 (g4⁻¹).1, hmul_inv g4, Matrix.one_mul,
          ← Matrix.mul_assoc g4.1 (g4⁻¹).1, hmul_inv g4, Matrix.one_mul, Matrix.mul_one]
      have hY4sq : Y4 * Y4 * Up.1 = Up.1 * (X4 * X4) := by
        dsimp only [Y4]
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Up⁻¹).1 Up.1, hinv_mul Up, Matrix.one_mul, Matrix.mul_one]
      rw [heq, hY4sq, Matrix.trace_neg, Matrix.trace_mul_comm (X4 * Up.1) X4,
        Matrix.trace_mul_comm Up.1 (X4 * X4), Matrix.mul_assoc]
    have hA3_eval : Matrix.trace (star X3 * (g4⁻¹ * Up * g4).1 * X3) = -Matrix.trace (Y3 * Y3 * Up.1) := by
      rw [hX3.1, hW3val]
      have hY3sq : Y3 * Y3 * Up.1 = W3.1 * (X3 * X3) * (g4⁻¹).1 := by
        dsimp only [Y3]
        rw [hUp_eq]
        simp only [Submonoid.coe_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (W3⁻¹).1 W3.1, hinv_mul W3, Matrix.one_mul,
          ← Matrix.mul_assoc (W3⁻¹).1 W3.1, hinv_mul W3, Matrix.one_mul]
      rw [hY3sq, Matrix.trace_mul_comm (-X3 * ((g4⁻¹).1 * W3.1)) X3]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      refine congrArg Neg.neg ?_
      calc Matrix.trace (X3 * (X3 * ((g4⁻¹).1 * W3.1)))
          = Matrix.trace ((X3 * X3 * (g4⁻¹).1) * W3.1) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (W3.1 * (X3 * X3 * (g4⁻¹).1)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (W3.1 * (X3 * (X3 * (g4⁻¹).1))) := by simp only [Matrix.mul_assoc]
    have h34_eval : Matrix.trace (star B3 * (g4⁻¹ * Up * g4).1 * X3) = Matrix.trace (Y3 * Y4 * Up.1) := by
      rw [hB3.1, hW3val]
      have h1 : -B3 * ((g4⁻¹).1 * W3.1) * X3 = (g4⁻¹).1 * X4 * W3.1 * X3 := by
        dsimp only [B3]
        simp only [neg_neg, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc g4.1 (g4⁻¹).1, hmul_inv g4, Matrix.one_mul]
      have h2 : Y3 * Y4 * Up.1 = W3.1 * X3 * (g4⁻¹).1 * X4 := by
        dsimp only [Y3, Y4]
        rw [hUp_eq]
        simp only [Submonoid.coe_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (W3⁻¹).1 W3.1, hinv_mul W3, Matrix.one_mul]
        have hUpinv : ((W3 * g4⁻¹)⁻¹).1 * (W3.1 * (g4⁻¹).1) = 1 := by
          change ((W3 * g4⁻¹)⁻¹ * (W3 * g4⁻¹)).1 = 1; rw [inv_mul_cancel]; rfl
        rw [hUpinv, Matrix.mul_one]
      rw [h1, h2]
      calc Matrix.trace ((g4⁻¹).1 * X4 * W3.1 * X3)
          = Matrix.trace (((g4⁻¹).1 * X4) * (W3.1 * X3)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((W3.1 * X3) * ((g4⁻¹).1 * X4)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (W3.1 * X3 * (g4⁻¹).1 * X4) := by simp only [Matrix.mul_assoc]
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hB3_eval, hA3_eval, h34_eval]
    have hhalf : ((1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
    have htwo : ((2 : ℂ)) = (((2 : ℝ) : ℂ)) := by norm_num
    rw [hhalf, htwo, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.neg_re, Complex.neg_re]
    ring
  -- Expand LHS trace linearly and sum the 4 corners + 2 opposite-link pairs
  have hlhs :
      (Matrix.trace (ker * Up.1)).re =
      (Matrix.trace (Y1 * Y1 * Up.1)).re + (Matrix.trace (Y2 * Y2 * Up.1)).re +
      (Matrix.trace (Y3 * Y3 * Up.1)).re + (Matrix.trace (Y4 * Y4 * Up.1)).re +
      2 * ((Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re +
        (Matrix.trace (Y1 * Y4 * Up.1)).re + (Matrix.trace (Y2 * Y3 * Up.1)).re +
        (Matrix.trace (Y2 * Y4 * Up.1)).re + (Matrix.trace (Y3 * Y4 * Up.1)).re) := by
    dsimp only [ker]
    have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [htwo]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
  have hopp :
      (Matrix.trace ((Y1 * Y3 + Y2 * Y4) * Up.1)).re =
      (Matrix.trace (Y1 * Y3 * Up.1)).re + (Matrix.trace (Y2 * Y4 * Up.1)).re := by
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rw [hlhs, hc0, hc1, hc2, hc3, hopp]
  ring

/-- Base site of the 3D plaquette spanned by site `y`, ordered axes `i < j`, and signs `si, sj`. -/
def cornerBase3D (y : Fin 3 → ℤ) (i j : Fin 3) (si sj : Bool) : Fin 3 → ℤ :=
  let y1 := if si then y else unshiftSpatialSite y i
  if sj then y1 else unshiftSpatialSite y1 j

/-- Plaquette `(cornerBase3D y q.1.1 q.1.2 (σ q.1.1) (σ q.1.2), q)` attached to octant `(y, σ)` and pair `q`. -/
def cornerPlaq3D (y : Fin 3 → ℤ) (σ : Fin 3 → Bool)
    (q : { q : Fin 3 × Fin 3 // q.1 < q.2 }) :
    (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 } :=
  (cornerBase3D y q.1.1 q.1.2 (σ q.1.1) (σ q.1.2), q)

/-- Cyclic holonomy attached to corner `(y, q, si, sj)` of its 3D plaquette. -/
def cornerHolonomy3D {N : ℕ} {Ls : ℕ} (A : SliceConfig N Ls)
    (y : Fin 3 → ℤ) (q : { q : Fin 3 × Fin 3 // q.1 < q.2 }) (si sj : Bool) : SUN N :=
  let x := cornerBase3D y q.1.1 q.1.2 si sj
  let g1 := extSliceCfg A x q.1.1
  let g2 := extSliceCfg A (shiftSpatialSite x q.1.1) q.1.2
  let g3 := extSliceCfg A (shiftSpatialSite x q.1.2) q.1.1
  let g4 := extSliceCfg A x q.1.2
  let Up := g1 * g2 * g3⁻¹ * g4⁻¹
  match si, sj with
  | true, true => Up
  | false, true => (g1⁻¹ * Up * g1)⁻¹
  | false, false => (g1 * g2)⁻¹ * Up * (g1 * g2)
  | true, false => (g4⁻¹ * Up * g4)⁻¹

/-- Parallel-transported 3D spatial plaquette variations `Y1..Y4` on a single time slice. -/
def slicePlaqPT1 {N : ℕ} {Ls : ℕ}
    (_A : SliceConfig N Ls) (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) : Matrix (Fin N) (Fin N) ℂ :=
  extSliceVec X p.1 p.2.1.1

def slicePlaqPT2 {N : ℕ} {Ls : ℕ}
    (A : SliceConfig N Ls) (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) : Matrix (Fin N) (Fin N) ℂ :=
  let g1 := extSliceCfg A p.1 p.2.1.1
  g1.1 * extSliceVec X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 * (g1⁻¹).1

def slicePlaqPT3 {N : ℕ} {Ls : ℕ}
    (A : SliceConfig N Ls) (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) : Matrix (Fin N) (Fin N) ℂ :=
  let g1 := extSliceCfg A p.1 p.2.1.1;
  let g2 := extSliceCfg A (shiftSpatialSite p.1 p.2.1.1) p.2.1.2;
  let g3 := extSliceCfg A (shiftSpatialSite p.1 p.2.1.2) p.2.1.1;
  let W := g1 * g2 * g3⁻¹;
  -(W.1 * extSliceVec X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1 * (W⁻¹).1)

def slicePlaqHol {N : ℕ} {Ls : ℕ} (A : SliceConfig N Ls)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) : SUN N :=
  extSliceCfg A p.1 p.2.1.1 *
  extSliceCfg A (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 *
  (extSliceCfg A (shiftSpatialSite p.1 p.2.1.2) p.2.1.1)⁻¹ *
  (extSliceCfg A p.1 p.2.1.2)⁻¹

def slicePlaqPT4 {N : ℕ} {Ls : ℕ}
    (A : SliceConfig N Ls) (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) : Matrix (Fin N) (Fin N) ℂ :=
  let Up := slicePlaqHol A p;
  -(Up.1 * extSliceVec X p.1 p.2.1.2 * (Up⁻¹).1)

/-- Second-order Hessian kernel for a single 3D spatial plaquette. -/
def slicePlaqHessKernel {N : ℕ} {Ls : ℕ}
    (A : SliceConfig N Ls) (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) : Matrix (Fin N) (Fin N) ℂ :=
  let Y1 := slicePlaqPT1 A X p
  let Y2 := slicePlaqPT2 A X p
  let Y3 := slicePlaqPT3 A X p
  let Y4 := slicePlaqPT4 A X p
  Y1 * Y1 + Y2 * Y2 + Y3 * Y3 + Y4 * Y4 +
    (2 : ℂ) • (Y1 * Y2 + Y1 * Y3 + Y1 * Y4 + Y2 * Y3 + Y2 * Y4 + Y3 * Y4)

/-- 3D spatial link touches a 3D spatial plaquette. -/
def slicePlaqTouchesLink
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) (l : (Fin 3 → ℤ) × Fin 3) : Prop :=
  l = (p.1, p.2.1.1) ∨
  l = (shiftSpatialSite p.1 p.2.1.1, p.2.1.2) ∨
  l = (shiftSpatialSite p.1 p.2.1.2, p.2.1.1) ∨
  l = (p.1, p.2.1.2)

instance (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) (l : (Fin 3 → ℤ) × Fin 3) :
    Decidable (slicePlaqTouchesLink p l) := by
  unfold slicePlaqTouchesLink; infer_instance

/-- Every 3D spatial link touches at most `4` spatial plaquettes in `slicePlaquettes Ls`. -/
lemma card_touchingSlicePlaquettes_le_four (Ls : ℕ) (l : (Fin 3 → ℤ) × Fin 3) :
    (slicePlaquettes Ls |>.filter fun p => slicePlaqTouchesLink p l).card ≤ 4 := by
  let S := (slicePlaquettes Ls).filter fun p => slicePlaqTouchesLink p l
  let T : Finset ({ d : Fin 3 // d ≠ l.2 } × Bool) := Finset.univ
  have hTcard : T.card = 4 := by
    simp only [T, Finset.card_univ, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_unique, Fintype.card_fin, Fintype.card_bool]
  rw [← hTcard]
  refine Finset.card_le_card_of_injOn
    (f := fun p =>
      if h1 : l.2 = p.2.1.1 then
        (⟨p.2.1.2, by rw [h1]; exact (ne_of_lt p.2.2).symm⟩, decide (p.1 = l.1))
      else
        (⟨p.2.1.1, by intro heq; exact h1 heq.symm⟩, decide (p.1 = l.1)))
    (fun _ _ => Finset.mem_univ _) ?_
  intro p hp q hq heq
  have hpT : slicePlaqTouchesLink p l := (Finset.mem_filter.mp hp).2
  have hqT : slicePlaqTouchesLink q l := (Finset.mem_filter.mp hq).2
  have hdir_p : l.2 = p.2.1.1 ∨ l.2 = p.2.1.2 := by
    rcases hpT with h | h | h | h <;> simp [h]
  have hdir_q : l.2 = q.2.1.1 ∨ l.2 = q.2.1.2 := by
    rcases hqT with h | h | h | h <;> simp [h]
  have hne_p : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  have hne_q : q.2.1.1 ≠ q.2.1.2 := ne_of_lt q.2.2
  -- Extract equality of unordered direction pair `{d1, d2}`, hence ordered `p.2 = q.2`
  have hpair : p.2 = q.2 := by
    apply Subtype.ext
    by_cases hp1 : l.2 = p.2.1.1 <;> by_cases hq1 : l.2 = q.2.1.1
    · dsimp only at heq
      rw [dif_pos hp1, dif_pos hq1] at heq
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
      exact Prod.ext (hp1.symm.trans hq1) heq.1
    · have hq2 : l.2 = q.2.1.2 := hdir_q.resolve_left hq1
      dsimp only at heq
      rw [dif_pos hp1, dif_neg hq1] at heq
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
      exfalso
      have h1 : p.2.1.1 < p.2.1.2 := p.2.2
      have h2 : q.2.1.1 < q.2.1.2 := q.2.2
      rw [← hp1, heq.1] at h1
      rw [← hq2] at h2
      exact lt_asymm h1 h2
    · have hp2 : l.2 = p.2.1.2 := hdir_p.resolve_left hp1
      dsimp only at heq
      rw [dif_neg hp1, dif_pos hq1] at heq
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
      exfalso
      have h1 : p.2.1.1 < p.2.1.2 := p.2.2
      have h2 : q.2.1.1 < q.2.1.2 := q.2.2
      rw [← hp2] at h1
      rw [← hq1, ← heq.1] at h2
      exact lt_asymm h1 h2
    · have hp2 : l.2 = p.2.1.2 := hdir_p.resolve_left hp1
      have hq2 : l.2 = q.2.1.2 := hdir_q.resolve_left hq1
      dsimp only at heq
      rw [dif_neg hp1, dif_neg hq1] at heq
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
      exact Prod.ext heq.1 (hp2.symm.trans hq2)
  -- Extract equality of base sites `p.1 = q.1` using the Bool flag
  have hbool : decide (p.1 = l.1) = decide (q.1 = l.1) := by
    by_cases hp1 : l.2 = p.2.1.1
    · have hq1 : l.2 = q.2.1.1 := by rw [← hpair]; exact hp1
      dsimp only at heq
      rw [dif_pos hp1, dif_pos hq1] at heq
      exact (Prod.mk.injEq _ _ _ _ |>.mp heq).2
    · have hq1 : ¬ l.2 = q.2.1.1 := by rw [← hpair]; exact hp1
      dsimp only at heq
      rw [dif_neg hp1, dif_neg hq1] at heq
      exact (Prod.mk.injEq _ _ _ _ |>.mp heq).2
  have hsite : p.1 = q.1 := by
    by_cases hpl : p.1 = l.1
    · have hql : q.1 = l.1 := by
        have := hbool; simp [hpl] at this; exact this
      exact hpl.trans hql.symm
    · have hql : q.1 ≠ l.1 := by
        have := hbool; simp [hpl] at this; exact this
      by_cases hp1 : l.2 = p.2.1.1
      · have hq1 : l.2 = q.2.1.1 := by rw [← hpair]; exact hp1
        have hp_sh : l.1 = shiftSpatialSite p.1 p.2.1.2 := by
          rcases hpT with h | h | h | h
          · exact absurd (congrArg Prod.fst h).symm hpl
          · exact absurd (hp1.symm.trans (congrArg Prod.snd h)) hne_p
          · exact congrArg Prod.fst h
          · exact absurd (hp1.symm.trans (congrArg Prod.snd h)) hne_p
        have hq_sh : l.1 = shiftSpatialSite q.1 q.2.1.2 := by
          rcases hqT with h | h | h | h
          · exact absurd (congrArg Prod.fst h).symm hql
          · exact absurd (hq1.symm.trans (congrArg Prod.snd h)) hne_q
          · exact congrArg Prod.fst h
          · exact absurd (hq1.symm.trans (congrArg Prod.snd h)) hne_q
        rw [← hpair] at hq_sh
        have heq_sh : shiftSpatialSite p.1 p.2.1.2 = shiftSpatialSite q.1 p.2.1.2 :=
          hp_sh.symm.trans hq_sh
        rw [← unshiftSpatialSite_shiftSpatialSite p.1 p.2.1.2, heq_sh,
          unshiftSpatialSite_shiftSpatialSite]
      · have hp2 : l.2 = p.2.1.2 := hdir_p.resolve_left hp1
        have hq2 : l.2 = q.2.1.2 := by rw [← hpair]; exact hp2
        have hp_sh : l.1 = shiftSpatialSite p.1 p.2.1.1 := by
          rcases hpT with h | h | h | h
          · exact absurd (congrArg Prod.snd h) hp1
          · exact congrArg Prod.fst h
          · exact absurd (congrArg Prod.snd h) hp1
          · exact absurd (congrArg Prod.fst h).symm hpl
        have hq_sh : l.1 = shiftSpatialSite q.1 q.2.1.1 := by
          rcases hqT with h | h | h | h
          · exact absurd (by rw [hpair]; exact congrArg Prod.snd h) hp1
          · exact congrArg Prod.fst h
          · exact absurd (by rw [hpair]; exact congrArg Prod.snd h) hp1
          · exact absurd (congrArg Prod.fst h).symm hql
        rw [← hpair] at hq_sh
        have heq_sh : shiftSpatialSite p.1 p.2.1.1 = shiftSpatialSite q.1 p.2.1.1 :=
          hp_sh.symm.trans hq_sh
        rw [← unshiftSpatialSite_shiftSpatialSite p.1 p.2.1.1, heq_sh,
          unshiftSpatialSite_shiftSpatialSite]
  exact Prod.ext hsite hpair

/-- Opposite-link sum over a 3D spatial slice is bounded by `(2 / N) ∑_l g₁(X_l)`. -/
lemma abs_sliceSpatial_opposites_le {N : ℕ} (Ls : ℕ)
    (A : SliceConfig N Ls) (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) :
    ∑ p ∈ slicePlaquettes Ls,
        |-((2 : ℝ) / (N : ℝ)) *
          (Matrix.trace ((slicePlaqPT1 A X p * slicePlaqPT3 A X p +
            slicePlaqPT2 A X p * slicePlaqPT4 A X p) * (slicePlaqHol A p).1)).re| ≤
      (2 / (N : ℝ)) * ∑ l : sliceLinks Ls, g1NormSq (X l) := by
  have hsingle : ∀ p ∈ slicePlaquettes Ls,
      |-((2 : ℝ) / (N : ℝ)) *
          (Matrix.trace ((slicePlaqPT1 A X p * slicePlaqPT3 A X p +
            slicePlaqPT2 A X p * slicePlaqPT4 A X p) * (slicePlaqHol A p).1)).re| ≤
      (1 / (2 * (N : ℝ))) *
        ∑ l : sliceLinks Ls, if slicePlaqTouchesLink p l.1 then g1NormSq (X l) else 0 := by
    intro p hp
    have hY1 : LoopEquations.IsInsuN (slicePlaqPT1 A X p) := isInsuN_extSliceVec hX _ _
    have hY2 : LoopEquations.IsInsuN (slicePlaqPT2 A X p) :=
      isInsuN_conj_sun _ (isInsuN_extSliceVec hX _ _)
    have hY3 : LoopEquations.IsInsuN (slicePlaqPT3 A X p) :=
      isInsuN_neg (isInsuN_conj_sun _ (isInsuN_extSliceVec hX _ _))
    have hY4 : LoopEquations.IsInsuN (slicePlaqPT4 A X p) :=
      isInsuN_neg (isInsuN_conj_sun _ (isInsuN_extSliceVec hX _ _))
    have hg1 : g1NormSq (slicePlaqPT1 A X p) = g1NormSq (extSliceVec X p.1 p.2.1.1) := rfl
    have hg2 : g1NormSq (slicePlaqPT2 A X p) =
        g1NormSq (extSliceVec X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) := by
      rw [g1NormSq_eq_two_mul_frobNormSq hY2, g1NormSq_eq_two_mul_frobNormSq (isInsuN_extSliceVec hX _ _)]
      unfold slicePlaqPT2; rw [frobNormSq_conj_sun]
    have hg3 : g1NormSq (slicePlaqPT3 A X p) =
        g1NormSq (extSliceVec X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1) := by
      rw [g1NormSq_eq_two_mul_frobNormSq hY3, g1NormSq_eq_two_mul_frobNormSq (isInsuN_extSliceVec hX _ _)]
      unfold slicePlaqPT3; rw [frobNormSq_neg, frobNormSq_conj_sun]
    have hg4 : g1NormSq (slicePlaqPT4 A X p) = g1NormSq (extSliceVec X p.1 p.2.1.2) := by
      rw [g1NormSq_eq_two_mul_frobNormSq hY4, g1NormSq_eq_two_mul_frobNormSq (isInsuN_extSliceVec hX _ _)]
      unfold slicePlaqPT4; rw [frobNormSq_neg, frobNormSq_conj_sun]
    have hb13 := abs_re_trace_mul_mul_sun_le hY1 hY3 (slicePlaqHol A p)
    have hb24 := abs_re_trace_mul_mul_sun_le hY2 hY4 (slicePlaqHol A p)
    have ham13 : Real.sqrt (g1NormSq (slicePlaqPT1 A X p)) *
        Real.sqrt (g1NormSq (slicePlaqPT3 A X p)) ≤
        (1 / 2 : ℝ) * (g1NormSq (slicePlaqPT1 A X p) + g1NormSq (slicePlaqPT3 A X p)) := by
      nlinarith [sq_nonneg (Real.sqrt (g1NormSq (slicePlaqPT1 A X p)) -
          Real.sqrt (g1NormSq (slicePlaqPT3 A X p))),
        Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY1),
        Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY3)]
    have ham24 : Real.sqrt (g1NormSq (slicePlaqPT2 A X p)) *
        Real.sqrt (g1NormSq (slicePlaqPT4 A X p)) ≤
        (1 / 2 : ℝ) * (g1NormSq (slicePlaqPT2 A X p) + g1NormSq (slicePlaqPT4 A X p)) := by
      nlinarith [sq_nonneg (Real.sqrt (g1NormSq (slicePlaqPT2 A X p)) -
          Real.sqrt (g1NormSq (slicePlaqPT4 A X p))),
        Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY2),
        Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY4)]
    have htr_abs :
        |(Matrix.trace ((slicePlaqPT1 A X p * slicePlaqPT3 A X p +
            slicePlaqPT2 A X p * slicePlaqPT4 A X p) * (slicePlaqHol A p).1)).re| ≤
        (1 / 4 : ℝ) * (g1NormSq (extSliceVec X p.1 p.2.1.1) +
          g1NormSq (extSliceVec X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) +
          g1NormSq (extSliceVec X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1) +
          g1NormSq (extSliceVec X p.1 p.2.1.2)) := by
      rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have htri := abs_add_le
        (Matrix.trace (slicePlaqPT1 A X p * slicePlaqPT3 A X p * (slicePlaqHol A p).1)).re
        (Matrix.trace (slicePlaqPT2 A X p * slicePlaqPT4 A X p * (slicePlaqHol A p).1)).re
      rw [hg1, hg3] at ham13
      rw [hg2, hg4] at ham24
      rw [hg1, hg3] at hb13
      rw [hg2, hg4] at hb24
      linarith
    -- Match the 4 boundary links with `∑ l : sliceLinks Ls, if slicePlaqTouchesLink p l.1`
    obtain ⟨h0, h1, h2, h12⟩ := (mem_slicePlaquettes_iff Ls p).mp hp
    have hl1 : (p.1, p.2.1.1) ∈ sliceLinks Ls := (mem_sliceLinks_iff Ls _).mpr ⟨h0, h1⟩
    have hl2 : (shiftSpatialSite p.1 p.2.1.1, p.2.1.2) ∈ sliceLinks Ls :=
      (mem_sliceLinks_iff Ls _).mpr ⟨h1, h12⟩
    have hl3 : (shiftSpatialSite p.1 p.2.1.2, p.2.1.1) ∈ sliceLinks Ls := by
      refine (mem_sliceLinks_iff Ls _).mpr ⟨h2, ?_⟩
      rw [shiftSpatialSite_comm]; exact h12
    have hl4 : (p.1, p.2.1.2) ∈ sliceLinks Ls := (mem_sliceLinks_iff Ls _).mpr ⟨h0, h2⟩
    have h4_eq :
        g1NormSq (extSliceVec X p.1 p.2.1.1) +
        g1NormSq (extSliceVec X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) +
        g1NormSq (extSliceVec X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1) +
        g1NormSq (extSliceVec X p.1 p.2.1.2) =
        ∑ l : sliceLinks Ls, if slicePlaqTouchesLink p l.1 then g1NormSq (X l) else 0 := by
      let l1' : sliceLinks Ls := ⟨(p.1, p.2.1.1), hl1⟩
      let l2' : sliceLinks Ls := ⟨(shiftSpatialSite p.1 p.2.1.1, p.2.1.2), hl2⟩
      let l3' : sliceLinks Ls := ⟨(shiftSpatialSite p.1 p.2.1.2, p.2.1.1), hl3⟩
      let l4' : sliceLinks Ls := ⟨(p.1, p.2.1.2), hl4⟩
      have hne_dir : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
      have hne12 : l1' ≠ l2' := fun h => hne_dir (congrArg (fun x => x.1.2) h)
      have hne14 : l1' ≠ l4' := fun h => hne_dir (congrArg (fun x => x.1.2) h)
      have hne32 : l3' ≠ l2' := fun h => hne_dir (congrArg (fun x => x.1.2) h)
      have hne34 : l3' ≠ l4' := fun h => hne_dir (congrArg (fun x => x.1.2) h)
      have hne13 : l1' ≠ l3' := by
        intro h
        have hs := congrArg (fun x => x.1.1 p.2.1.2) h
        simp [l1', l3', shiftSpatialSite] at hs
      have hne24 : l2' ≠ l4' := by
        intro h
        have hs := congrArg (fun x => x.1.1 p.2.1.1) h
        simp [l2', l4', shiftSpatialSite] at hs
      have hfilt : (Finset.univ.filter fun l : sliceLinks Ls => slicePlaqTouchesLink p l.1) =
          {l1', l2', l3', l4'} := by
        ext l
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, slicePlaqTouchesLink, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff, l1', l2', l3', l4']
      rw [← Finset.sum_filter, hfilt]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne12, hne13, hne14,
        hne32.symm, hne24, hne34, or_self, not_false_eq_true, Finset.sum_singleton, extSliceVec,
        hl1, hl2, hl3, hl4, ↓reduceDIte, l1', l2', l3', l4']
      ring
    have h2N_nn : (0 : ℝ) ≤ (2 : ℝ) / (N : ℝ) := by positivity
    rw [abs_mul, abs_neg, abs_of_nonneg h2N_nn]
    rw [h4_eq] at htr_abs
    calc (2 / (N : ℝ)) * |(Matrix.trace ((slicePlaqPT1 A X p * slicePlaqPT3 A X p +
            slicePlaqPT2 A X p * slicePlaqPT4 A X p) * (slicePlaqHol A p).1)).re|
        ≤ (2 / (N : ℝ)) * ((1 / 4 : ℝ) * ∑ l : sliceLinks Ls,
            if slicePlaqTouchesLink p l.1 then g1NormSq (X l) else 0) :=
          mul_le_mul_of_nonneg_left htr_abs h2N_nn
      _ = (1 / (2 * (N : ℝ))) * ∑ l : sliceLinks Ls,
            if slicePlaqTouchesLink p l.1 then g1NormSq (X l) else 0 := by ring
  have hswap :
      ∑ p ∈ slicePlaquettes Ls,
        (∑ l : sliceLinks Ls, if slicePlaqTouchesLink p l.1 then g1NormSq (X l) else 0) ≤
      4 * ∑ l : sliceLinks Ls, g1NormSq (X l) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((slicePlaquettes Ls).filter fun p => slicePlaqTouchesLink p l.1).card : ℝ) ≤ 4 := by
      exact_mod_cast card_touchingSlicePlaquettes_le_four Ls l.1
    exact mul_le_mul_of_nonneg_right hcard (g1NormSq_nonneg_of_isInsuN (hX l))
  have hc_nn : (0 : ℝ) ≤ (1 : ℝ) / (2 * (N : ℝ)) := by positivity
  calc ∑ p ∈ slicePlaquettes Ls, |-((2 : ℝ) / (N : ℝ)) * _|
      ≤ ∑ p ∈ slicePlaquettes Ls, (1 / (2 * (N : ℝ))) *
          (∑ l : sliceLinks Ls, if slicePlaqTouchesLink p l.1 then g1NormSq (X l) else 0) :=
        Finset.sum_le_sum hsingle
    _ = (1 / (2 * (N : ℝ))) * ∑ p ∈ slicePlaquettes Ls,
          (∑ l : sliceLinks Ls, if slicePlaqTouchesLink p l.1 then g1NormSq (X l) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (2 * (N : ℝ))) * (4 * ∑ l : sliceLinks Ls, g1NormSq (X l)) :=
        mul_le_mul_of_nonneg_left hswap hc_nn
    _ = (2 / (N : ℝ)) * ∑ l : sliceLinks Ls, g1NormSq (X l) := by ring

/-- Exact 2-fold octant double counting of all 4 corners of every 3D spatial plaquette. -/
lemma sum_octants_eq_two_mul_corners {N : ℕ} (Ls : ℕ)
    (A : SliceConfig N Ls) (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ) :
    ∑ y ∈ sliceSites Ls, ∑ σ : Fin 3 → Bool, ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
        (if cornerPlaq3D y σ q ∈ slicePlaquettes Ls then
          |qCorner (endpointVec3D A X y q.1.1 (σ q.1.1))
            (endpointVec3D A X y q.1.2 (σ q.1.2))
            (cornerHolonomy3D A y q (σ q.1.1) (σ q.1.2))|
         else 0) =
      2 * ∑ p ∈ slicePlaquettes Ls,
        (|qCorner (endpointVec3D A X p.1 p.2.1.1 true)
            (endpointVec3D A X p.1 p.2.1.2 true)
            (cornerHolonomy3D A p.1 p.2 true true)| +
         |qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 true)
            (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.1) p.2 false true)| +
         |qCorner (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.2 false)
            (cornerHolonomy3D A (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2 false false)| +
         |qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1 true)
            (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.2 false)
            (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.2) p.2 true false)|) := by
  let term : (Fin 3 → ℤ) → { q : Fin 3 × Fin 3 // q.1 < q.2 } → Bool → Bool → ℝ :=
    fun y q si sj =>
      |qCorner (endpointVec3D A X y q.1.1 si) (endpointVec3D A X y q.1.2 sj)
        (cornerHolonomy3D A y q si sj)|
  -- Swap `q` to the inside and group `σ : Fin 3 → Bool` by `(σ q.1.1, σ q.1.2)` (multiplicity 2)
  have hσ_group : ∀ (y : Fin 3 → ℤ) (q : { q : Fin 3 × Fin 3 // q.1 < q.2 }),
      ∑ σ : Fin 3 → Bool,
          (if cornerPlaq3D y σ q ∈ slicePlaquettes Ls then term y q (σ q.1.1) (σ q.1.2) else 0) =
      2 * ∑ b : Bool × Bool,
          (if (cornerBase3D y q.1.1 q.1.2 b.1 b.2, q) ∈ slicePlaquettes Ls then
            term y q b.1 b.2 else 0) := by
    intro y q
    have hcount : ∀ b : Bool × Bool,
        ((Finset.univ.filter fun σ : Fin 3 → Bool => (σ q.1.1, σ q.1.2) = b).card : ℝ) = 2 := by
      intro b
      have hcard : (Finset.univ.filter fun σ : Fin 3 → Bool => (σ q.1.1, σ q.1.2) = b).card = 2 := by
        rcases q with ⟨⟨i, j⟩, hij⟩
        rcases b with ⟨b1, b2⟩
        have hij_ne : j ≠ i := ne_of_gt hij
        have hk : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ t : Fin 3, t = i ∨ t = j ∨ t = k := by
          have hi3 := i.isLt
          have hj3 := j.isLt
          have hijv : i.val < j.val := hij
          by_cases h0 : i.val = 0
          · by_cases h1 : j.val = 1
            · refine ⟨2, ?_, ?_, fun t => ?_⟩
              · intro h; have := congrArg Fin.val h; omega
              · intro h; have := congrArg Fin.val h; omega
              · have ht := t.isLt
                by_cases ht0 : t.val = 0
                · left; exact Fin.ext (by omega)
                · by_cases ht1 : t.val = 1
                  · right; left; exact Fin.ext (by omega)
                  · right; right; exact Fin.ext (by omega)
            · refine ⟨1, ?_, ?_, fun t => ?_⟩
              · intro h; have := congrArg Fin.val h; omega
              · intro h; have := congrArg Fin.val h; omega
              · have ht := t.isLt
                by_cases ht0 : t.val = 0
                · left; exact Fin.ext (by omega)
                · by_cases ht2 : t.val = 2
                  · right; left; exact Fin.ext (by omega)
                  · right; right; exact Fin.ext (by omega)
          · refine ⟨0, ?_, ?_, fun t => ?_⟩
            · intro h; have := congrArg Fin.val h; omega
            · intro h; have := congrArg Fin.val h; omega
            · have ht := t.isLt
              by_cases ht1 : t.val = 1
              · left; exact Fin.ext (by omega)
              · by_cases ht2 : t.val = 2
                · right; left; exact Fin.ext (by omega)
                · right; right; exact Fin.ext (by omega)
        rcases hk with ⟨k, hki, hkj, hcov⟩
        let f : Bool → (Fin 3 → Bool) := fun c t => if t = i then b1 else if t = j then b2 else c
        have hne : f false ≠ f true := by
          intro h
          have hk_eq := congrFun h k
          simp [f, hki, hkj] at hk_eq
        have hset : (Finset.univ.filter fun σ : Fin 3 → Bool => (σ i, σ j) = (b1, b2)) =
            {f false, f true} := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2⟩
            cases hσk : σ k
            · left
              funext t
              rcases hcov t with rfl | rfl | rfl <;> simp [f, h1, h2, hσk, hki, hkj, hij_ne]
            · right
              funext t
              rcases hcov t with rfl | rfl | rfl <;> simp [f, h1, h2, hσk, hki, hkj, hij_ne]
          · rintro (rfl | rfl) <;> simp [f, hij_ne]
        rw [hset, Finset.card_pair hne]
      exact_mod_cast hcard
    rw [Finset.mul_sum]
    calc ∑ σ : Fin 3 → Bool,
            (if cornerPlaq3D y σ q ∈ slicePlaquettes Ls then term y q (σ q.1.1) (σ q.1.2) else 0)
        = ∑ b : Bool × Bool, ∑ σ ∈ Finset.univ.filter (fun σ : Fin 3 → Bool => (σ q.1.1, σ q.1.2) = b),
            (if cornerPlaq3D y σ q ∈ slicePlaquettes Ls then term y q (σ q.1.1) (σ q.1.2) else 0) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin 3 → Bool => (σ q.1.1, σ q.1.2))
            (fun _ _ => Finset.mem_univ _)]
      _ = ∑ b : Bool × Bool, 2 *
            (if (cornerBase3D y q.1.1 q.1.2 b.1 b.2, q) ∈ slicePlaquettes Ls then
              term y q b.1 b.2 else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Fin 3 → Bool => (σ q.1.1, σ q.1.2) = b),
              (if cornerPlaq3D y σ q ∈ slicePlaquettes Ls then term y q (σ q.1.1) (σ q.1.2) else 0) =
              ∑ _σ ∈ Finset.univ.filter (fun σ : Fin 3 → Bool => (σ q.1.1, σ q.1.2) = b),
              (if (cornerBase3D y q.1.1 q.1.2 b.1 b.2, q) ∈ slicePlaquettes Ls then
                term y q b.1 b.2 else 0) := by
            refine Finset.sum_congr rfl fun σ hσ => ?_
            have hb := (Finset.mem_filter.mp hσ).2
            have h1 : σ q.1.1 = b.1 := congrArg Prod.fst hb
            have h2 : σ q.1.2 = b.2 := congrArg Prod.snd hb
            simp only [cornerPlaq3D, h1, h2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcount b]
  have h1 :
      ∑ y ∈ sliceSites Ls, ∑ σ : Fin 3 → Bool, ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (if cornerPlaq3D y σ q ∈ slicePlaquettes Ls then term y q (σ q.1.1) (σ q.1.2) else 0) =
      2 * ∑ b : Bool × Bool, ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, ∑ y ∈ sliceSites Ls,
          (if (cornerBase3D y q.1.1 q.1.2 b.1 b.2, q) ∈ slicePlaquettes Ls then
            term y q b.1 b.2 else 0) := by
    have hsw1 : ∀ y ∈ sliceSites Ls,
        (∑ σ : Fin 3 → Bool, ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (if cornerPlaq3D y σ q ∈ slicePlaquettes Ls then term y q (σ q.1.1) (σ q.1.2) else 0)) =
        2 * ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, ∑ b : Bool × Bool,
          (if (cornerBase3D y q.1.1 q.1.2 b.1 b.2, q) ∈ slicePlaquettes Ls then
            term y q b.1 b.2 else 0) := fun y _ => by
      rw [Finset.sum_comm]
      simp_rw [hσ_group y, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hsw1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun q _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
  -- For each corner sign `(si, sj)`, reindex `y ↦ cornerBase3D y i j si sj` bijectively to `slicePlaquettes Ls`
  let cornerOffset : (Fin 3 → ℤ) → Fin 3 → Fin 3 → Bool → Bool → (Fin 3 → ℤ) :=
    fun x i j si sj =>
      let x1 := if si then x else shiftSpatialSite x i
      if sj then x1 else shiftSpatialSite x1 j
  have hbase_off : ∀ (x : Fin 3 → ℤ) (i j : Fin 3) (_hij : i ≠ j) (si sj : Bool),
      cornerBase3D (cornerOffset x i j si sj) i j si sj = x := by
    intro x i j _hij si sj
    funext m
    unfold cornerBase3D cornerOffset
    cases si <;> cases sj <;>
      simp only [Bool.false_eq_true, ↓reduceIte, shiftSpatialSite, unshiftSpatialSite] <;>
      split_ifs <;> ring
  have hoff_base : ∀ (y : Fin 3 → ℤ) (i j : Fin 3) (_hij : i ≠ j) (si sj : Bool),
      cornerOffset (cornerBase3D y i j si sj) i j si sj = y := by
    intro y i j _hij si sj
    funext m
    unfold cornerBase3D cornerOffset
    cases si <;> cases sj <;>
      simp only [Bool.false_eq_true, ↓reduceIte, shiftSpatialSite, unshiftSpatialSite] <;>
      split_ifs <;> ring
  have hbij : ∀ (b : Bool × Bool),
      ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, ∑ y ∈ sliceSites Ls,
        (if (cornerBase3D y q.1.1 q.1.2 b.1 b.2, q) ∈ slicePlaquettes Ls then
          term y q b.1 b.2 else 0) =
      ∑ p ∈ slicePlaquettes Ls, term (cornerOffset p.1 p.2.1.1 p.2.1.2 b.1 b.2) p.2 b.1 b.2 := by
    intro b
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun r => (cornerBase3D r.2 r.1.1.1 r.1.1.2 b.1 b.2, r.1))
      (fun p => (p.2, cornerOffset p.1 p.2.1.1 p.2.1.2 b.1 b.2))
      ?_ ?_ ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product]
      obtain ⟨h0, h1, h2, h12⟩ := (mem_slicePlaquettes_iff Ls p).mp hp
      have hoff_mem : cornerOffset p.1 p.2.1.1 p.2.1.2 b.1 b.2 ∈ sliceSites Ls := by
        unfold cornerOffset
        cases b.1 <;> cases b.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact h12
        · exact h1
        · exact h2
        · exact h0
      refine ⟨⟨Finset.mem_univ _, hoff_mem⟩, ?_⟩
      rw [hbase_off p.1 p.2.1.1 p.2.1.2 (ne_of_lt p.2.2) b.1 b.2]
      exact hp
    · intro r _
      exact Prod.ext rfl (hoff_base r.2 r.1.1.1 r.1.1.2 (ne_of_lt r.1.2) b.1 b.2)
    · intro p _
      exact Prod.ext (hbase_off p.1 p.2.1.1 p.2.1.2 (ne_of_lt p.2.2) b.1 b.2) rfl
    · intro r _
      dsimp only
      rw [hoff_base r.2 r.1.1.1 r.1.1.2 (ne_of_lt r.1.2) b.1 b.2]
  change (∑ y ∈ sliceSites Ls, ∑ σ : Fin 3 → Bool, ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
      if cornerPlaq3D y σ q ∈ slicePlaquettes Ls then term y q (σ q.1.1) (σ q.1.2) else 0) = _
  rw [h1]
  congr 1
  simp_rw [hbij]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [cornerOffset, ↓reduceIte, Bool.false_eq_true, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

/-- Exact 8-fold octant multiplicity of each 3D spatial link's `g₁`-norm squared. -/
lemma sum_octants_g1NormSq_eq_eight_mul {N : ℕ} (Ls : ℕ)
    (A : SliceConfig N Ls) (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) :
    ∑ y ∈ sliceSites Ls, ∑ σ : Fin 3 → Bool, ∑ i : Fin 3,
        g1NormSq (endpointVec3D A X y i (σ i)) =
      8 * ∑ l : sliceLinks Ls, g1NormSq (X l) := by
  have hσ_split : ∀ (y : Fin 3 → ℤ) (i : Fin 3),
      ∑ σ : Fin 3 → Bool, g1NormSq (endpointVec3D A X y i (σ i)) =
        4 * g1NormSq (extSliceVec X y i) +
        4 * g1NormSq (extSliceVec X (unshiftSpatialSite y i) i) := by
    intro y i
    have hcard : ∀ b : Bool,
        ((Finset.univ.filter fun σ : Fin 3 → Bool => σ i = b).card : ℝ) = 4 := by
      intro b
      have hc : (Finset.univ.filter fun σ : Fin 3 → Bool => σ i = b).card = 4 := by
        fin_cases i <;> cases b <;> decide
      exact_mod_cast hc
    calc ∑ σ : Fin 3 → Bool, g1NormSq (endpointVec3D A X y i (σ i))
        = ∑ b : Bool, ∑ σ ∈ Finset.univ.filter (fun σ : Fin 3 → Bool => σ i = b),
            g1NormSq (endpointVec3D A X y i (σ i)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin 3 → Bool => σ i)
            (fun _ _ => Finset.mem_univ _)]
      _ = ∑ b : Bool, 4 * g1NormSq (endpointVec3D A X y i b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Fin 3 → Bool => σ i = b),
              g1NormSq (endpointVec3D A X y i (σ i)) =
              ∑ _σ ∈ Finset.univ.filter (fun σ : Fin 3 → Bool => σ i = b),
              g1NormSq (endpointVec3D A X y i b) :=
            Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard b]
      _ = 4 * g1NormSq (extSliceVec X y i) +
          4 * g1NormSq (extSliceVec X (unshiftSpatialSite y i) i) := by
          rw [Fintype.sum_bool, g1NormSq_endpointVec3D_true, g1NormSq_endpointVec3D_false A hX]
  have hsum_pos :
      ∑ y ∈ sliceSites Ls, ∑ i : Fin 3, g1NormSq (extSliceVec X y i) =
        ∑ l : sliceLinks Ls, g1NormSq (X l) := by
    rw [← Finset.sum_product']
    have hzero : ∀ r ∈ sliceSites Ls ×ˢ (Finset.univ : Finset (Fin 3)),
        r ∉ sliceLinks Ls → g1NormSq (extSliceVec X r.1 r.2) = 0 := by
      intro r _ hr
      simp [extSliceVec, hr, g1NormSq_zero]
    rw [← Finset.sum_subset (show sliceLinks Ls ⊆ sliceSites Ls ×ˢ Finset.univ from
      Finset.filter_subset _ _) hzero]
    rw [← Finset.sum_attach (sliceLinks Ls)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [extSliceVec, l.2]
  have hsum_neg :
      ∑ y ∈ sliceSites Ls, ∑ i : Fin 3, g1NormSq (extSliceVec X (unshiftSpatialSite y i) i) =
        ∑ l : sliceLinks Ls, g1NormSq (X l) := by
    rw [← Finset.sum_product']
    have hfilt :
        ∑ r ∈ sliceSites Ls ×ˢ (Finset.univ : Finset (Fin 3)),
          g1NormSq (extSliceVec X (unshiftSpatialSite r.1 r.2) r.2) =
        ∑ r ∈ (sliceSites Ls ×ˢ (Finset.univ : Finset (Fin 3))).filter
            (fun r => (unshiftSpatialSite r.1 r.2, r.2) ∈ sliceLinks Ls),
          g1NormSq (extSliceVec X (unshiftSpatialSite r.1 r.2) r.2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hr
      · rfl
      · simp [extSliceVec, hr, g1NormSq_zero]
    rw [hfilt]
    refine Finset.sum_bij
      (fun r hr => ⟨(unshiftSpatialSite r.1 r.2, r.2), (Finset.mem_filter.mp hr).2⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have hd : r₁.2 = r₂.2 := congrArg (fun x => x.1.2) heq
      have hs : unshiftSpatialSite r₁.1 r₁.2 = unshiftSpatialSite r₂.1 r₂.2 :=
        congrArg (fun x => x.1.1) heq
      rw [← hd] at hs
      have hsite : r₁.1 = r₂.1 := by
        rw [← shiftSpatialSite_unshiftSpatialSite r₁.1 r₁.2, hs,
          shiftSpatialSite_unshiftSpatialSite]
      exact Prod.ext hsite hd
    · intro l _
      refine ⟨(shiftSpatialSite l.1.1 l.1.2, l.1.2), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨((mem_sliceLinks_iff Ls l.1).mp l.2).2, Finset.mem_univ _⟩, ?_⟩
        rw [unshiftSpatialSite_shiftSpatialSite]
        exact l.2
      · apply Subtype.ext
        exact Prod.ext (unshiftSpatialSite_shiftSpatialSite l.1.1 l.1.2) rfl
    · intro r hr
      simp [extSliceVec, (Finset.mem_filter.mp hr).2]
  calc ∑ y ∈ sliceSites Ls, ∑ σ : Fin 3 → Bool, ∑ i : Fin 3,
          g1NormSq (endpointVec3D A X y i (σ i))
      = ∑ y ∈ sliceSites Ls, ∑ i : Fin 3, ∑ σ : Fin 3 → Bool,
          g1NormSq (endpointVec3D A X y i (σ i)) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y ∈ sliceSites Ls, ∑ i : Fin 3,
          (4 * g1NormSq (extSliceVec X y i) +
            4 * g1NormSq (extSliceVec X (unshiftSpatialSite y i) i)) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => hσ_split y i
    _ = 4 * (∑ y ∈ sliceSites Ls, ∑ i : Fin 3, g1NormSq (extSliceVec X y i)) +
        4 * (∑ y ∈ sliceSites Ls, ∑ i : Fin 3,
          g1NormSq (extSliceVec X (unshiftSpatialSite y i) i)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 8 * ∑ l : sliceLinks Ls, g1NormSq (X l) := by
        rw [hsum_pos, hsum_neg]; ring

/-- **Exact 3D Spatial-Slice Orthant-Corner Hessian Bound (`(2 + 2√7) / N`)**:
    for any 3D slice configuration `A : SliceConfig N Ls` and `su(N)` tangent field `X`,
    `|∑_{p ∈ slicePlaquettes Ls} -(1/N) Re Tr(slicePlaqHessKernel A X p * U_p)|
      ≤ ((2 + 2 √7) / N) ∑_{l : sliceLinks Ls} g₁(X_l)`. -/
theorem abs_sliceSpatial_hessian_le {N : ℕ} (Ls : ℕ)
    (A : SliceConfig N Ls) (X : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) :
    |∑ p ∈ slicePlaquettes Ls,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqHessKernel A X p * (slicePlaqHol A p).1)).re)| ≤
      ((2 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : sliceLinks Ls, g1NormSq (X l) := by
  -- Step 1: Decompose each spatial plaquette into its 4 corners + opposite-link term
  have hdecomp : ∀ p ∈ slicePlaquettes Ls,
      |-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqHessKernel A X p * (slicePlaqHol A p).1)).re| ≤
      (|qCorner (endpointVec3D A X p.1 p.2.1.1 true)
          (endpointVec3D A X p.1 p.2.1.2 true)
          (cornerHolonomy3D A p.1 p.2 true true)| +
       |qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.1 false)
          (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 true)
          (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.1) p.2 false true)| +
       |qCorner (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.1 false)
          (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.2 false)
          (cornerHolonomy3D A (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2 false false)| +
       |qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1 true)
          (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.2 false)
          (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.2) p.2 true false)|) +
      |-((2 : ℝ) / (N : ℝ)) *
          (Matrix.trace ((slicePlaqPT1 A X p * slicePlaqPT3 A X p +
            slicePlaqPT2 A X p * slicePlaqPT4 A X p) * (slicePlaqHol A p).1)).re| := by
    intro p _
    have h4 := plaq4_hess_eq_four_corners_add_opposites
      (extSliceCfg A p.1 p.2.1.1)
      (extSliceCfg A (shiftSpatialSite p.1 p.2.1.1) p.2.1.2)
      (extSliceCfg A (shiftSpatialSite p.1 p.2.1.2) p.2.1.1)
      (extSliceCfg A p.1 p.2.1.2)
      (extSliceVec X p.1 p.2.1.1)
      (extSliceVec X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2)
      (extSliceVec X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1)
      (extSliceVec X p.1 p.2.1.2)
      (isInsuN_extSliceVec hX _ _)
      (isInsuN_extSliceVec hX _ _)
      (isInsuN_extSliceVec hX _ _)
      (isInsuN_extSliceVec hX _ _)
    have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
    -- Simplify `cornerBase3D` and `unshiftSpatialSite` at the 4 corners of `p`
    have hcb0 : cornerBase3D p.1 p.2.1.1 p.2.1.2 true true = p.1 := rfl
    have hcb1 : cornerBase3D (shiftSpatialSite p.1 p.2.1.1) p.2.1.1 p.2.1.2 false true = p.1 := by
      simp [cornerBase3D, unshiftSpatialSite_shiftSpatialSite]
    have hcb2 : cornerBase3D (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2)
        p.2.1.1 p.2.1.2 false false = p.1 := by
      simp only [cornerBase3D, Bool.false_eq_true, ↓reduceIte]
      rw [unshiftSpatialSite_shiftSpatialSite_ne _ hne, unshiftSpatialSite_shiftSpatialSite,
        unshiftSpatialSite_shiftSpatialSite]
    have hcb3 : cornerBase3D (shiftSpatialSite p.1 p.2.1.2) p.2.1.1 p.2.1.2 true false = p.1 := by
      simp [cornerBase3D, unshiftSpatialSite_shiftSpatialSite]
    have hu1 : unshiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.1 = p.1 :=
      unshiftSpatialSite_shiftSpatialSite _ _
    have hu2a : unshiftSpatialSite (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.1 =
        shiftSpatialSite p.1 p.2.1.2 := by
      rw [unshiftSpatialSite_shiftSpatialSite_ne _ hne, unshiftSpatialSite_shiftSpatialSite]
    have hu2b : unshiftSpatialSite (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.2 =
        shiftSpatialSite p.1 p.2.1.1 :=
      unshiftSpatialSite_shiftSpatialSite _ _
    have hu3 : unshiftSpatialSite (shiftSpatialSite p.1 p.2.1.2) p.2.1.2 = p.1 :=
      unshiftSpatialSite_shiftSpatialSite _ _
    have hmatch :
        -((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqHessKernel A X p * (slicePlaqHol A p).1)).re =
        qCorner (endpointVec3D A X p.1 p.2.1.1 true)
          (endpointVec3D A X p.1 p.2.1.2 true)
          (cornerHolonomy3D A p.1 p.2 true true) +
        qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.1 false)
          (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 true)
          (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.1) p.2 false true) +
        qCorner (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.1 false)
          (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.2 false)
          (cornerHolonomy3D A (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2 false false) +
        qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1 true)
          (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.2 false)
          (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.2) p.2 true false) +
        (-((2 : ℝ) / (N : ℝ)) *
          (Matrix.trace ((slicePlaqPT1 A X p * slicePlaqPT3 A X p +
            slicePlaqPT2 A X p * slicePlaqPT4 A X p) * (slicePlaqHol A p).1)).re) := by
      simpa only [slicePlaqHessKernel, slicePlaqHol, slicePlaqPT1, slicePlaqPT2, slicePlaqPT3,
        slicePlaqPT4, endpointVec3D, cornerHolonomy3D, hcb0, hcb1, hcb2, hcb3, hu1, hu2a, hu2b,
        hu3, ↓reduceIte, Bool.false_eq_true] using h4
    rw [hmatch]
    linarith [abs_add_le
        (qCorner (endpointVec3D A X p.1 p.2.1.1 true) (endpointVec3D A X p.1 p.2.1.2 true)
            (cornerHolonomy3D A p.1 p.2 true true) +
          qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 true)
            (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.1) p.2 false true) +
          qCorner (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.2 false)
            (cornerHolonomy3D A (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2 false false) +
          qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1 true)
            (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.2 false)
            (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.2) p.2 true false))
        (-((2 : ℝ) / (N : ℝ)) *
          (Matrix.trace ((slicePlaqPT1 A X p * slicePlaqPT3 A X p +
            slicePlaqPT2 A X p * slicePlaqPT4 A X p) * (slicePlaqHol A p).1)).re),
      abs_add_le
        (qCorner (endpointVec3D A X p.1 p.2.1.1 true) (endpointVec3D A X p.1 p.2.1.2 true)
            (cornerHolonomy3D A p.1 p.2 true true) +
          qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 true)
            (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.1) p.2 false true) +
          qCorner (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.2 false)
            (cornerHolonomy3D A (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2 false false))
        (qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1 true)
            (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.2 false)
            (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.2) p.2 true false)),
      abs_add_le
        (qCorner (endpointVec3D A X p.1 p.2.1.1 true) (endpointVec3D A X p.1 p.2.1.2 true)
            (cornerHolonomy3D A p.1 p.2 true true) +
          qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 true)
            (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.1) p.2 false true))
        (qCorner (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.2 false)
            (cornerHolonomy3D A (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2 false false)),
      abs_add_le
        (qCorner (endpointVec3D A X p.1 p.2.1.1 true) (endpointVec3D A X p.1 p.2.1.2 true)
            (cornerHolonomy3D A p.1 p.2 true true))
        (qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 true)
            (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.1) p.2 false true))]
  -- Step 2: Bound the corner sum by `(2 √7 / N) ∑ g₁(X_l)` via 3D octants
  have hcorners :
      ∑ p ∈ slicePlaquettes Ls,
        (|qCorner (endpointVec3D A X p.1 p.2.1.1 true)
            (endpointVec3D A X p.1 p.2.1.2 true)
            (cornerHolonomy3D A p.1 p.2 true true)| +
         |qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 true)
            (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.1) p.2 false true)| +
         |qCorner (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.1 false)
            (endpointVec3D A X (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2.1.2 false)
            (cornerHolonomy3D A (shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) p.2 false false)| +
         |qCorner (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.1 true)
            (endpointVec3D A X (shiftSpatialSite p.1 p.2.1.2) p.2.1.2 false)
            (cornerHolonomy3D A (shiftSpatialSite p.1 p.2.1.2) p.2 true false)|) ≤
      (2 * Real.sqrt 7 / (N : ℝ)) * ∑ l : sliceLinks Ls, g1NormSq (X l) := by
    have hoct :
        ∑ y ∈ sliceSites Ls, ∑ σ : Fin 3 → Bool, ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (if cornerPlaq3D y σ q ∈ slicePlaquettes Ls then
            |qCorner (endpointVec3D A X y q.1.1 (σ q.1.1))
              (endpointVec3D A X y q.1.2 (σ q.1.2))
              (cornerHolonomy3D A y q (σ q.1.1) (σ q.1.2))|
           else 0) ≤
        (Real.sqrt 7 / (2 * (N : ℝ))) * (8 * ∑ l : sliceLinks Ls, g1NormSq (X l)) := by
      calc _ ≤ ∑ y ∈ sliceSites Ls, ∑ σ : Fin 3 → Bool,
              (Real.sqrt 7 / (2 * (N : ℝ))) * ∑ i : Fin 3,
                g1NormSq (endpointVec3D A X y i (σ i)) := by
            refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun σ _ => ?_
            exact sum_orthantCorner3_le
              (fun i => endpointVec3D A X y i (σ i))
              (fun i => isInsuN_endpointVec3D A hX y i (σ i))
              (fun q => cornerPlaq3D y σ q ∈ slicePlaquettes Ls)
              (fun q => cornerHolonomy3D A y q (σ q.1.1) (σ q.1.2))
        _ = (Real.sqrt 7 / (2 * (N : ℝ))) *
              ∑ y ∈ sliceSites Ls, ∑ σ : Fin 3 → Bool, ∑ i : Fin 3,
                g1NormSq (endpointVec3D A X y i (σ i)) := by
            simp_rw [← Finset.mul_sum]
        _ = (Real.sqrt 7 / (2 * (N : ℝ))) * (8 * ∑ l : sliceLinks Ls, g1NormSq (X l)) := by
            rw [sum_octants_g1NormSq_eq_eight_mul Ls A X hX]
    rw [sum_octants_eq_two_mul_corners Ls A X] at hoct
    have hrew : (Real.sqrt 7 / (2 * (N : ℝ))) * (8 * ∑ l : sliceLinks Ls, g1NormSq (X l)) =
        2 * ((2 * Real.sqrt 7 / (N : ℝ)) * ∑ l : sliceLinks Ls, g1NormSq (X l)) := by ring
    rw [hrew] at hoct
    linarith
  -- Step 3: Combine corners `(2 √7 / N)` + opposite links `(2 / N)`
  have hopp := abs_sliceSpatial_opposites_le Ls A X hX
  have htri : |∑ p ∈ slicePlaquettes Ls,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqHessKernel A X p * (slicePlaqHol A p).1)).re)| ≤
      ∑ p ∈ slicePlaquettes Ls,
        |-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqHessKernel A X p * (slicePlaqHol A p).1)).re| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsum_le := Finset.sum_le_sum hdecomp
  rw [Finset.sum_add_distrib] at hsum_le
  have hcomb : (2 * Real.sqrt 7 / (N : ℝ)) * ∑ l : sliceLinks Ls, g1NormSq (X l) +
      (2 / (N : ℝ)) * ∑ l : sliceLinks Ls, g1NormSq (X l) =
      ((2 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : sliceLinks Ls, g1NormSq (X l) := by ring
  linarith

/-! ## 3. Temporal-Axial Configuration Space, Smoothness, Operators & Multi-Slice Haar IBP -/

/-- Spatial link index of `SymmetricBox Λ`: `Fin (2 * Λ.Lt + 1) × sliceLinks Λ.Ls`. -/
abbrev AxialLinkIdx (Λ : SymmetricBox) :=
  Fin (2 * Λ.Lt + 1) × sliceLinks Λ.Ls

/-- Ambient matrix representation of a temporal-axial `MultiSliceConfig N Λ`. -/
def axialMatrixVal {N : ℕ} {Λ : SymmetricBox} (S : MultiSliceConfig N Λ) :
    BoxMatSpace (AxialLinkIdx Λ) N :=
  fun l => (S l.1 l.2).1

lemma continuous_axialMatrixVal {N : ℕ} {Λ : SymmetricBox} :
    Continuous (axialMatrixVal (N := N) (Λ := Λ)) := by
  refine continuous_pi fun l => ?_
  have h1 : Continuous (fun S : MultiSliceConfig N Λ => S l.1 l.2) :=
    (continuous_apply l.2 : Continuous fun A : SliceConfig N Λ.Ls => A l.2).comp
      (continuous_apply l.1 : Continuous fun S : MultiSliceConfig N Λ => S l.1)
  have h2 : Continuous (fun g : SUN N => (g.1 : Fin N → Fin N → ℂ)) := continuous_subtype_val
  exact h2.comp h1

/-- Left-multiply a single spatial link `l` of `S : MultiSliceConfig N Λ` by `g ∈ SU(N)`. -/
def perturbAxialLink {N : ℕ} {Λ : SymmetricBox} (S : MultiSliceConfig N Λ)
    (l : AxialLinkIdx Λ) (g : SUN N) : MultiSliceConfig N Λ :=
  fun k sl => if (k, sl) = l then g * S k sl else S k sl

@[simp] lemma perturbAxialLink_self {N : ℕ} {Λ : SymmetricBox} (S : MultiSliceConfig N Λ)
    (l : AxialLinkIdx Λ) (g : SUN N) :
    perturbAxialLink S l g l.1 l.2 = g * S l.1 l.2 := by
  simp [perturbAxialLink]

lemma perturbAxialLink_ne {N : ℕ} {Λ : SymmetricBox} (S : MultiSliceConfig N Λ)
    (l : AxialLinkIdx Λ) (k : Fin (2 * Λ.Lt + 1)) (sl : sliceLinks Λ.Ls)
    (h : (k, sl) ≠ l) (g : SUN N) :
    perturbAxialLink S l g k sl = S k sl := by
  simp [perturbAxialLink, h]

@[simp] lemma perturbAxialLink_one {N : ℕ} {Λ : SymmetricBox} (S : MultiSliceConfig N Λ)
    (l : AxialLinkIdx Λ) :
    perturbAxialLink S l 1 = S := by
  funext k sl
  unfold perturbAxialLink
  split_ifs <;> simp

lemma perturbAxialLink_mul {N : ℕ} {Λ : SymmetricBox} (S : MultiSliceConfig N Λ)
    (l : AxialLinkIdx Λ) (g₁ g₂ : SUN N) :
    perturbAxialLink (perturbAxialLink S l g₁) l g₂ = perturbAxialLink S l (g₂ * g₁) := by
  funext k sl
  unfold perturbAxialLink
  split_ifs with h
  · simp [mul_assoc]
  · rfl

/-- Temporal-axial smoothness classes `IsAxialC1`, `IsAxialC2`, `IsAxialC3`. -/
def IsAxialC1 (N : ℕ) (Λ : SymmetricBox) (F : MultiSliceConfig N Λ → ℝ) : Prop :=
  ∃ F_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ,
    ContDiff ℝ 1 F_amb ∧ ∀ S : MultiSliceConfig N Λ, F S = F_amb (axialMatrixVal S)

def IsAxialC2 (N : ℕ) (Λ : SymmetricBox) (F : MultiSliceConfig N Λ → ℝ) : Prop :=
  ∃ F_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ,
    ContDiff ℝ 2 F_amb ∧ ∀ S : MultiSliceConfig N Λ, F S = F_amb (axialMatrixVal S)

def IsAxialC3 (N : ℕ) (Λ : SymmetricBox) (F : MultiSliceConfig N Λ → ℝ) : Prop :=
  ∃ F_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ,
    ContDiff ℝ 3 F_amb ∧ ∀ S : MultiSliceConfig N Λ, F S = F_amb (axialMatrixVal S)

lemma isAxialC2_to_isAxialC1 {N : ℕ} {Λ : SymmetricBox} {F : MultiSliceConfig N Λ → ℝ}
    (hF : IsAxialC2 N Λ F) : IsAxialC1 N Λ F := by
  rcases hF with ⟨F_amb, hF2, hExt⟩
  exact ⟨F_amb, hF2.of_le (by norm_num), hExt⟩

lemma isAxialC3_to_isAxialC2 {N : ℕ} {Λ : SymmetricBox} {F : MultiSliceConfig N Λ → ℝ}
    (hF : IsAxialC3 N Λ F) : IsAxialC2 N Λ F := by
  rcases hF with ⟨F_amb, hF3, hExt⟩
  exact ⟨F_amb, hF3.of_le (by norm_num), hExt⟩

lemma isAxialC3_to_isAxialC1 {N : ℕ} {Λ : SymmetricBox} {F : MultiSliceConfig N Λ → ℝ}
    (hF : IsAxialC3 N Λ F) : IsAxialC1 N Λ F :=
  isAxialC2_to_isAxialC1 (isAxialC3_to_isAxialC2 hF)

lemma continuous_axial_of_amb {N : ℕ} {Λ : SymmetricBox}
    {F : MultiSliceConfig N Λ → ℝ} {F_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ}
    (hcont : Continuous F_amb) (hExt : ∀ S, F S = F_amb (axialMatrixVal S)) :
    Continuous F := by
  have heq : F = fun S => F_amb (axialMatrixVal S) := funext hExt
  rw [heq]
  exact hcont.comp continuous_axialMatrixVal

/-- Temporal-axial 4D Wilson action on `MultiSliceConfig N Λ`:
    sum of 3D spatial slice actions plus 2-link inter-slice temporal plaquette actions. -/
def axialWilsonAction {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (S : MultiSliceConfig N Λ) : ℝ :=
  (∑ k : Fin (2 * Λ.Lt + 1), sliceSpatialAction β Λ.Ls (S k)) +
  (∑ k : Fin (2 * Λ.Lt), interSliceTemporalAction β Λ.Ls (S k.castSucc) (S k.succ))

/-- Temporal-axial Wilson Boltzmann weight `exp(-S_W^{ax}(β, Λ; S))`. -/
def axialWilsonWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (S : MultiSliceConfig N Λ) : ℝ :=
  Real.exp (-axialWilsonAction β Λ S)

lemma axialWilsonWeight_nonneg {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (S : MultiSliceConfig N Λ) :
    0 ≤ axialWilsonWeight β Λ S :=
  (Real.exp_pos _).le

lemma axialWilsonWeight_eq_boxWilsonWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) :
    axialWilsonWeight β Λ S = boxWilsonWeight β Λ (temporalGaugeBoxConfig Λ S) := by
  rw [boxWilsonWeight_temporalGaugeBoxConfig, chainWeight_eq_exp]
  rfl

lemma axialWilsonAction_eq_wilsonAction {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) :
    axialWilsonAction β Λ S =
      wilsonAction β Λ.boxPlaquettes (extendBoxConfig (temporalGaugeBoxConfig Λ S)) := by
  have h := axialWilsonWeight_eq_boxWilsonWeight β Λ S
  unfold axialWilsonWeight boxWilsonWeight at h
  linarith [Real.exp_injective h]

/-! ### Ambient Smooth Temporal-Axial Wilson Action -/

/-- Ambient matrix extraction at slice `k` and 3D link `sl`, returning `1` outside `sliceLinks Λ.Ls`. -/
def extendSliceMat {N : ℕ} {Λ : SymmetricBox} (V : BoxMatSpace (AxialLinkIdx Λ) N)
    (k : Fin (2 * Λ.Lt + 1)) (sl : (Fin 3 → ℤ) × Fin 3) : Fin N → Fin N → ℂ :=
  if h : sl ∈ sliceLinks Λ.Ls then V (k, ⟨sl, h⟩) else (1 : Matrix (Fin N) (Fin N) ℂ)

lemma contDiff_extendSliceMat {N : ℕ} {Λ : SymmetricBox}
    (k : Fin (2 * Λ.Lt + 1)) (sl : (Fin 3 → ℤ) × Fin 3) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun V : BoxMatSpace (AxialLinkIdx Λ) N => extendSliceMat V k sl) := by
  by_cases h : sl ∈ sliceLinks Λ.Ls
  · have hfun : (fun V : BoxMatSpace (AxialLinkIdx Λ) N => extendSliceMat V k sl) =
        fun V => V (k, ⟨sl, h⟩) := funext fun V => by simp [extendSliceMat, h]
    rw [hfun]
    exact contDiff_apply ℝ (fun _ : AxialLinkIdx Λ => Fin N → Fin N → ℂ) (k, ⟨sl, h⟩)
  · have hfun : (fun V : BoxMatSpace (AxialLinkIdx Λ) N => extendSliceMat V k sl) =
        fun _ => (1 : Matrix (Fin N) (Fin N) ℂ) := funext fun V => by
      simp only [extendSliceMat, h, ↓reduceDIte]; rfl
    rw [hfun]
    exact contDiff_const

/-- Smooth ambient extension of `axialWilsonAction β Λ` to `BoxMatSpace (AxialLinkIdx Λ) N`. -/
def axialWilsonActionAmb {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (V : BoxMatSpace (AxialLinkIdx Λ) N) : ℝ :=
  β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
      (1 - ((1 : ℝ) / (N : ℝ)) *
        (∑ i : Fin N,
          matMulAmb
            (matMulAmb
              (matMulAmb (extendSliceMat V k (p.1, p.2.1.1))
                (extendSliceMat V k (shiftSpatialSite p.1 p.2.1.1, p.2.1.2)))
              (matStarAmb (extendSliceMat V k (shiftSpatialSite p.1 p.2.1.2, p.2.1.1))))
            (matStarAmb (extendSliceMat V k (p.1, p.2.1.2))) i i).re)) +
    (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
      (1 - ((1 : ℝ) / (N : ℝ)) *
        (∑ i : Fin N,
          matMulAmb (V (k.castSucc, sl)) (matStarAmb (V (k.succ, sl))) i i).re)))

lemma contDiff_axialWilsonActionAmb {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (n : WithTop ℕ∞) :
    ContDiff ℝ n (axialWilsonActionAmb (N := N) β Λ) := by
  unfold axialWilsonActionAmb
  refine contDiff_const.mul ((ContDiff.sum fun k _ => ContDiff.sum fun p _ => ?_).add
    (ContDiff.sum fun k _ => ContDiff.sum fun sl _ => ?_))
  · refine contDiff_const.sub (contDiff_const.mul (Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => ?_)))
    have h1 := contDiff_extendSliceMat (N := N) (Λ := Λ) k (p.1, p.2.1.1) n
    have h2 := contDiff_extendSliceMat (N := N) (Λ := Λ) k (shiftSpatialSite p.1 p.2.1.1, p.2.1.2) n
    have h3 := contDiff_matStarAmb (contDiff_extendSliceMat (N := N) (Λ := Λ) k (shiftSpatialSite p.1 p.2.1.2, p.2.1.1) n)
    have h4 := contDiff_matStarAmb (contDiff_extendSliceMat (N := N) (Λ := Λ) k (p.1, p.2.1.2) n)
    have hm := contDiff_matMulAmb (contDiff_matMulAmb (contDiff_matMulAmb h1 h2) h3) h4
    exact (contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ i).comp hm)
  · refine contDiff_const.sub (contDiff_const.mul (Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => ?_)))
    have h1 := contDiff_apply ℝ (fun _ : AxialLinkIdx Λ => Fin N → Fin N → ℂ) (k.castSucc, sl)
      |>.of_le (le_top : n ≤ ⊤)
    have h2 := contDiff_matStarAmb
      ((contDiff_apply ℝ (fun _ : AxialLinkIdx Λ => Fin N → Fin N → ℂ) (k.succ, sl)).of_le (le_top : n ≤ ⊤))
    have hm := contDiff_matMulAmb h1 h2
    exact (contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ i).comp hm)

lemma axialWilsonActionAmb_axialMatrixVal {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) :
    axialWilsonActionAmb β Λ (axialMatrixVal S) = axialWilsonAction β Λ S := by
  unfold axialWilsonActionAmb axialWilsonAction
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold sliceSpatialAction
    refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
    obtain ⟨h0, h1, h2, h12⟩ := (mem_slicePlaquettes_iff Λ.Ls p).mp hp
    have hl1 : (p.1, p.2.1.1) ∈ sliceLinks Λ.Ls := (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h0, h1⟩
    have hl2 : (shiftSpatialSite p.1 p.2.1.1, p.2.1.2) ∈ sliceLinks Λ.Ls :=
      (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h1, h12⟩
    have hl3 : (shiftSpatialSite p.1 p.2.1.2, p.2.1.1) ∈ sliceLinks Λ.Ls := by
      refine (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h2, ?_⟩
      rw [shiftSpatialSite_comm]; exact h12
    have hl4 : (p.1, p.2.1.2) ∈ sliceLinks Λ.Ls := (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h0, h2⟩
    unfold wilsonPlaquetteDensity plaquetteHolonomy embedPlaquette
    simp only [shiftSite_embedSite_embedDir]
    change 1 - (1 / (N : ℝ)) * _ =
      1 - (1 / (N : ℝ)) * (Matrix.trace
        (extendSlice (S k) (MultiSlabTransfer.embedLink 0 (p.1, p.2.1.1)) *
         extendSlice (S k) (MultiSlabTransfer.embedLink 0 (shiftSpatialSite p.1 p.2.1.1, p.2.1.2)) *
         (extendSlice (S k) (MultiSlabTransfer.embedLink 0 (shiftSpatialSite p.1 p.2.1.2, p.2.1.1)))⁻¹ *
         (extendSlice (S k) (MultiSlabTransfer.embedLink 0 (p.1, p.2.1.2)))⁻¹).1).re
    rw [extendSlice_embedLink (S k) 0 ⟨_, hl1⟩, extendSlice_embedLink (S k) 0 ⟨_, hl2⟩,
      extendSlice_embedLink (S k) 0 ⟨_, hl3⟩, extendSlice_embedLink (S k) 0 ⟨_, hl4⟩]
    simp only [extendSliceMat, hl1, hl2, hl3, hl4, ↓reduceDIte, axialMatrixVal]
    rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold interSliceTemporalAction
    refine congrArg (β * ·) (Finset.sum_congr rfl fun sl _ => ?_)
    rfl

lemma continuous_axialWilsonAction {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    Continuous (axialWilsonAction (N := N) β Λ) :=
  continuous_axial_of_amb (contDiff_axialWilsonActionAmb β Λ 0).continuous
    (fun S => (axialWilsonActionAmb_axialMatrixVal β Λ S).symm)

lemma continuous_axialWilsonWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    Continuous (axialWilsonWeight (N := N) β Λ) :=
  Real.continuous_exp.comp (continuous_axialWilsonAction β Λ).neg

/-- Temporal-axial partition function `Z_{Λ,β}^{ax} = ∫ exp(-S_W^{ax}) dμ_Haar`. -/
def axialWilsonPartitionFn (N : ℕ) (β : ℝ) (Λ : SymmetricBox) : ℝ :=
  ∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S ∂(multiSliceHaarMeasure N Λ)

/-- Exact equality of temporal-axial and full 4D box Wilson partition functions (Jacobian = 1). -/
theorem axialWilsonPartitionFn_eq_boxWilsonPartitionFn (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    axialWilsonPartitionFn N β Λ = boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ := by
  have hC := temporal_gauge_reduction_integral N β Λ (fun _ => (1 : ℂ))
    (fun _ _ => rfl) (fun _ _ _ => rfl) continuous_const
  simp only [mul_one] at hC
  have hre := congrArg Complex.re hC
  have hlhs : (∫ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U : ℂ)
      ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)).re =
      boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ := by
    rw [show (∫ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U : ℂ)
        ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
        ((∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U
          ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) : ℝ) : ℂ) from
        integral_ofReal, Complex.ofReal_re]
    rfl
  have hrhs : (∫ S : MultiSliceConfig N Λ, (boxWilsonWeight β Λ (temporalGaugeBoxConfig Λ S) : ℂ)
      ∂(multiSliceHaarMeasure N Λ)).re = axialWilsonPartitionFn N β Λ := by
    simp_rw [← axialWilsonWeight_eq_boxWilsonWeight β Λ]
    rw [show (∫ S : MultiSliceConfig N Λ, (axialWilsonWeight β Λ S : ℂ)
        ∂(multiSliceHaarMeasure N Λ)) =
        ((∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S
          ∂(multiSliceHaarMeasure N Λ) : ℝ) : ℂ) from integral_ofReal, Complex.ofReal_re]
    rfl
  rw [hlhs, hrhs] at hre
  exact hre.symm

lemma axialWilsonPartitionFn_pos (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    0 < axialWilsonPartitionFn N β Λ := by
  rw [axialWilsonPartitionFn_eq_boxWilsonPartitionFn]
  exact SUNHaar.wilsonPartitionFunction_pos (N := N) (Λ := Λ.boxLinks) β Λ.boxPlaquettes

/-- Normalized Radon–Nikodym density of the temporal-axial Wilson Gibbs measure. -/
def axialWilsonDensity (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (S : MultiSliceConfig N Λ) : ℝ :=
  (axialWilsonPartitionFn N β Λ)⁻¹ * axialWilsonWeight β Λ S

/-- Genuine Borel probability measure for 4D `SU(N)` Wilson theory in temporal axial gauge. -/
def axialWilsonMeasure (N : ℕ) (β : ℝ) (Λ : SymmetricBox) : Measure (MultiSliceConfig N Λ) :=
  (multiSliceHaarMeasure N Λ).withDensity (fun S => ENNReal.ofReal (axialWilsonDensity N β Λ S))

lemma continuous_axialWilsonDensity (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    Continuous (axialWilsonDensity N β Λ) :=
  continuous_const.mul (continuous_axialWilsonWeight β Λ)

lemma axialWilsonDensity_nonneg (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (S : MultiSliceConfig N Λ) :
    0 ≤ axialWilsonDensity N β Λ S :=
  mul_nonneg (inv_nonneg.mpr (axialWilsonPartitionFn_pos N β Λ).le) (Real.exp_pos _).le

lemma integral_axialWilsonDensity_eq_one (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    ∫ S : MultiSliceConfig N Λ, axialWilsonDensity N β Λ S ∂(multiSliceHaarMeasure N Λ) = 1 := by
  unfold axialWilsonDensity
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (axialWilsonPartitionFn_pos N β Λ).ne'

instance instIsProbabilityMeasure_axialWilsonMeasure (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    IsProbabilityMeasure (axialWilsonMeasure N β Λ) where
  measure_univ := by
    unfold axialWilsonMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_continuous_compact _ (continuous_axialWilsonDensity N β Λ))
        (Eventually.of_forall (axialWilsonDensity_nonneg N β Λ)),
      integral_axialWilsonDensity_eq_one, ENNReal.ofReal_one]

theorem integral_axialWilsonMeasure_eq (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (f : MultiSliceConfig N Λ → ℝ) :
    ∫ S : MultiSliceConfig N Λ, f S ∂(axialWilsonMeasure N β Λ) =
      (axialWilsonPartitionFn N β Λ)⁻¹ *
        ∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * f S
          ∂(multiSliceHaarMeasure N Λ) := by
  unfold axialWilsonMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun S => ENNReal.ofReal (axialWilsonDensity N β Λ S))
    (ENNReal.continuous_ofReal.comp (continuous_axialWilsonDensity N β Λ)).measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun S : MultiSliceConfig N Λ =>
      (ENNReal.ofReal (axialWilsonDensity N β Λ S)).toReal • f S) =
      fun S => (axialWilsonPartitionFn N β Λ)⁻¹ * (axialWilsonWeight β Λ S * f S) := by
    funext S
    rw [ENNReal.toReal_ofReal (axialWilsonDensity_nonneg N β Λ S), smul_eq_mul]
    unfold axialWilsonDensity; ring
  rw [hrew, integral_const_mul]

/-- Temporal-axial variance `Var_{Λ,β}^{ax}(F)`. -/
def axialWilsonVar (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (F : MultiSliceConfig N Λ → ℝ) : ℝ :=
  ∫ S : MultiSliceConfig N Λ,
    (F S - ∫ V, F V ∂(axialWilsonMeasure N β Λ)) ^ 2 ∂(axialWilsonMeasure N β Λ)

/-- Temporal-axial connected real covariance `Cov_{Λ,β}^{ax}(F, G)`. -/
def axialWilsonCov (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (F G : MultiSliceConfig N Λ → ℝ) : ℝ :=
  ∫ S : MultiSliceConfig N Λ,
    (F S - ∫ V, F V ∂(axialWilsonMeasure N β Λ)) *
      (G S - ∫ V, G V ∂(axialWilsonMeasure N β Λ)) ∂(axialWilsonMeasure N β Λ)

/-- Intrinsic single-link left-invariant Gell-Mann derivative on `MultiSliceConfig N Λ`. -/
def axialDeriv {N : ℕ} (Λ : SymmetricBox) (l : AxialLinkIdx Λ) (a : GellMannIndex N)
    (F : MultiSliceConfig N Λ → ℝ) (S : MultiSliceConfig N Λ) : ℝ :=
  deriv (fun t : ℝ => F (perturbAxialLink S l
    (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))) 0

/-- Intrinsic temporal-axial bilinear carré du champ `Γ^{ax}(F, G)`. -/
def axialGammaBilin (N : ℕ) (Λ : SymmetricBox) (F G : MultiSliceConfig N Λ → ℝ)
    (S : MultiSliceConfig N Λ) : ℝ :=
  ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N, axialDeriv Λ l a F S * axialDeriv Λ l a G S

/-- Intrinsic temporal-axial carré du champ `Γ^{ax}(F, F)`. -/
def axialGamma (N : ℕ) (Λ : SymmetricBox) (F : MultiSliceConfig N Λ → ℝ)
    (S : MultiSliceConfig N Λ) : ℝ :=
  axialGammaBilin N Λ F F S

/-- Intrinsic temporal-axial product Casimir Laplacian `Δ^{ax} F`. -/
def axialLaplacian (N : ℕ) (Λ : SymmetricBox) (F : MultiSliceConfig N Λ → ℝ)
    (S : MultiSliceConfig N Λ) : ℝ :=
  ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N, axialDeriv Λ l a (axialDeriv Λ l a F) S

/-- Intrinsic temporal-axial Langevin generator `L_{Λ,β}^{ax} F = Δ^{ax} F - Γ^{ax}(S_W^{ax}, F)`. -/
def axialWilsonLangevinOp {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : MultiSliceConfig N Λ → ℝ) (S : MultiSliceConfig N Λ) : ℝ :=
  axialLaplacian N Λ F S - axialGammaBilin N Λ (axialWilsonAction β Λ) F S

/-- Intrinsic temporal-axial Bakry–Émery iterated carré du champ `Γ₂^{ax, Λ, β}(F)`. -/
def axialWilsonGamma2 {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : MultiSliceConfig N Λ → ℝ) (S : MultiSliceConfig N Λ) : ℝ :=
  (1 / 2 : ℝ) * axialWilsonLangevinOp β Λ (axialGamma N Λ F) S -
    axialGammaBilin N Λ F (axialWilsonLangevinOp β Λ F) S

/-! ### Intrinsic-to-Ambient Bridge on `MultiSliceConfig N Λ` -/

lemma hasDerivAt_perturbAxialLink_of_amb {N : ℕ} {Λ : SymmetricBox}
    (l : AxialLinkIdx Λ) (a : GellMannIndex N) {F : MultiSliceConfig N Λ → ℝ}
    {F_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ} (hF : ContDiff ℝ 1 F_amb)
    (hExt : ∀ S : MultiSliceConfig N Λ, F S = F_amb (axialMatrixVal S))
    (S : MultiSliceConfig N Λ) :
    HasDerivAt
      (fun t : ℝ => F (perturbAxialLink S l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
      (boxLeftDerivAmb l a F_amb (axialMatrixVal S)) 0 := by
  let γl : ℝ → (Fin N → Fin N → ℂ) := fun t =>
    (NormedSpace.exp (t • gellMann N a) * (S l.1 l.2).1 : Matrix (Fin N) (Fin N) ℂ)
  have hpath : (fun t : ℝ => axialMatrixVal (perturbAxialLink S l
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))) =
      fun t : ℝ => WilsonHessianBakryEmery.embedLink (axialMatrixVal S) l (γl t) := by
    funext t m
    by_cases hm : m = l
    · subst hm
      change (perturbAxialLink S m
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t) m.1 m.2).1 =
        Function.update (axialMatrixVal S) m (γl t) m
      rw [perturbAxialLink_self, Function.update_self]; rfl
    · change (perturbAxialLink S l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t) m.1 m.2).1 =
        Function.update (axialMatrixVal S) l (γl t) m
      rw [perturbAxialLink_ne S l m.1 m.2 hm, Function.update_of_ne hm]; rfl
  have hfun : (fun t : ℝ => F (perturbAxialLink S l
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))) =
      fun t : ℝ => F_amb (WilsonHessianBakryEmery.embedLink (axialMatrixVal S) l (γl t)) := by
    funext t; rw [hExt]; exact congrArg F_amb (congrFun hpath t)
  rw [hfun]
  have hmat : HasDerivAt γl
      ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (S l.1 l.2).1 :
        Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℂ) 0 :=
    LatticeSchwingerDyson.hasDerivAt_expMat_mul (gellMann N a) (S l.1 l.2).1 0
  have hemb : HasDerivAt (fun t : ℝ => WilsonHessianBakryEmery.embedLink (axialMatrixVal S) l (γl t))
      (singleLinkEmbedCLM l
        ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (S l.1 l.2).1 :
          Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℂ)) 0 :=
    (hasFDerivAt_embedLink (axialMatrixVal S) l (γl 0)).comp_hasDerivAt 0 hmat
  have h0 : γl 0 = axialMatrixVal S l := by
    change (NormedSpace.exp ((0 : ℝ) • gellMann N a) * (S l.1 l.2).1 : Matrix (Fin N) (Fin N) ℂ) =
      (S l.1 l.2).1
    simp [NormedSpace.exp_zero]
  have h0emb : WilsonHessianBakryEmery.embedLink (axialMatrixVal S) l (γl 0) = axialMatrixVal S := by
    rw [h0]; exact Function.update_eq_self l (axialMatrixVal S)
  have hdir : singleLinkEmbedCLM l
      ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (S l.1 l.2).1 :
        Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℂ) =
      singleLinkLeftMulCLM l (gellMann N a) (axialMatrixVal S) := by
    have hmul : ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (S l.1 l.2).1 :
        Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℂ) =
        leftMulCLM (gellMann N a) (axialMatrixVal S l) := by
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; rfl
    rw [hmul]
    have hs := singleLinkEmbedCLM_leftMul (axialMatrixVal S) l (gellMann N a) (axialMatrixVal S l)
    have hupd : WilsonHessianBakryEmery.embedLink (axialMatrixVal S) l (axialMatrixVal S l) =
        axialMatrixVal S := Function.update_eq_self l (axialMatrixVal S)
    rw [hupd] at hs
    exact hs
  have hcomp := (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hemb
  rw [h0emb, hdir] at hcomp
  exact hcomp

lemma axialDeriv_eq_amb {N : ℕ} {Λ : SymmetricBox}
    (l : AxialLinkIdx Λ) (a : GellMannIndex N) {F : MultiSliceConfig N Λ → ℝ}
    {F_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ} (hF : ContDiff ℝ 1 F_amb)
    (hExt : ∀ S, F S = F_amb (axialMatrixVal S)) (S : MultiSliceConfig N Λ) :
    axialDeriv Λ l a F S = boxLeftDerivAmb l a F_amb (axialMatrixVal S) :=
  (hasDerivAt_perturbAxialLink_of_amb l a hF hExt S).deriv

lemma axialGammaBilin_eq_amb {N : ℕ} {Λ : SymmetricBox}
    {F G : MultiSliceConfig N Λ → ℝ} {F_amb G_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ}
    (hF : ContDiff ℝ 1 F_amb) (hG : ContDiff ℝ 1 G_amb)
    (hExtF : ∀ S, F S = F_amb (axialMatrixVal S)) (hExtG : ∀ S, G S = G_amb (axialMatrixVal S))
    (S : MultiSliceConfig N Λ) :
    axialGammaBilin N Λ F G S = boxGammaBilinAmb F_amb G_amb (axialMatrixVal S) := by
  unfold axialGammaBilin boxGammaBilinAmb
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  rw [axialDeriv_eq_amb l a hF hExtF S, axialDeriv_eq_amb l a hG hExtG S]

lemma axialGamma_eq_amb {N : ℕ} {Λ : SymmetricBox}
    {F : MultiSliceConfig N Λ → ℝ} {F_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ}
    (hF : ContDiff ℝ 1 F_amb) (hExtF : ∀ S, F S = F_amb (axialMatrixVal S))
    (S : MultiSliceConfig N Λ) :
    axialGamma N Λ F S = boxGammaAmb F_amb (axialMatrixVal S) :=
  axialGammaBilin_eq_amb hF hF hExtF hExtF S

lemma axialLaplacian_eq_amb {N : ℕ} {Λ : SymmetricBox}
    {F : MultiSliceConfig N Λ → ℝ} {F_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ}
    (hF : ContDiff ℝ 2 F_amb) (hExtF : ∀ S, F S = F_amb (axialMatrixVal S))
    (S : MultiSliceConfig N Λ) :
    axialLaplacian N Λ F S = boxLaplacianAmb F_amb (axialMatrixVal S) := by
  unfold axialLaplacian boxLaplacianAmb boxSingleLinkLapAmb
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  have hF1 : ContDiff ℝ 1 F_amb := hF.of_le (by norm_num)
  have hDa1 : ContDiff ℝ 1 (boxLeftDerivAmb l a F_amb) := contDiff_boxLeftDerivAmb l a hF (by norm_num)
  exact axialDeriv_eq_amb l a hDa1 (fun V => axialDeriv_eq_amb l a hF1 hExtF V) S

lemma axialWilsonLangevinOp_eq_amb {N : ℕ} (β : ℝ) {Λ : SymmetricBox}
    {F : MultiSliceConfig N Λ → ℝ} {F_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ}
    (hF : ContDiff ℝ 2 F_amb) (hExtF : ∀ S, F S = F_amb (axialMatrixVal S))
    (S : MultiSliceConfig N Λ) :
    axialWilsonLangevinOp β Λ F S = langevinAmb (axialWilsonActionAmb β Λ) F_amb (axialMatrixVal S) := by
  unfold axialWilsonLangevinOp langevinAmb
  have hS1 : ContDiff ℝ 1 (axialWilsonActionAmb (N := N) β Λ) := contDiff_axialWilsonActionAmb β Λ 1
  rw [axialLaplacian_eq_amb hF hExtF S,
    axialGammaBilin_eq_amb (F := axialWilsonAction β Λ) hS1 (hF.of_le (by norm_num))
      (fun V => (axialWilsonActionAmb_axialMatrixVal β Λ V).symm) hExtF S]

lemma axialWilsonGamma2_eq_amb {N : ℕ} (β : ℝ) {Λ : SymmetricBox}
    {F : MultiSliceConfig N Λ → ℝ} {F_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ}
    (hF : ContDiff ℝ 3 F_amb) (hExtF : ∀ S, F S = F_amb (axialMatrixVal S))
    (S : MultiSliceConfig N Λ) :
    axialWilsonGamma2 β Λ F S = gamma2DriftAmb (axialWilsonActionAmb β Λ) F_amb (axialMatrixVal S) := by
  unfold axialWilsonGamma2 gamma2DriftAmb
  have hS3 : ContDiff ℝ 3 (axialWilsonActionAmb (N := N) β Λ) := contDiff_axialWilsonActionAmb β Λ 3
  have hGam2 : ContDiff ℝ 2 (boxGammaAmb F_amb) := contDiff_boxGammaAmb hF (by norm_num)
  have hLang1 : ContDiff ℝ 1 (langevinAmb (axialWilsonActionAmb β Λ) F_amb) :=
    contDiff_langevinAmb hS3 hF (by norm_num)
  rw [axialWilsonLangevinOp_eq_amb β hGam2
      (fun V => axialGamma_eq_amb (hF.of_le (by norm_num)) hExtF V) S,
    axialGammaBilin_eq_amb (hF.of_le (by norm_num)) hLang1 hExtF
      (fun V => axialWilsonLangevinOp_eq_amb β (hF.of_le (by norm_num)) hExtF V) S]

/-! ### Multi-Slice Haar & Gibbs Integration by Parts -/

/-- Measurable equivalence `S ↦ perturbAxialLink S l₀ g` preserving `multiSliceHaarMeasure N Λ`. -/
def perturbAxialLinkEquiv {N : ℕ} (Λ : SymmetricBox) (l₀ : AxialLinkIdx Λ) (g : SUN N) :
    MultiSliceConfig N Λ ≃ᵐ MultiSliceConfig N Λ where
  toFun S := perturbAxialLink S l₀ g
  invFun S := perturbAxialLink S l₀ g⁻¹
  left_inv S := by dsimp only; rw [perturbAxialLink_mul, inv_mul_cancel, perturbAxialLink_one]
  right_inv S := by dsimp only; rw [perturbAxialLink_mul, mul_inv_cancel, perturbAxialLink_one]
  measurable_toFun := by
    change Measurable fun S : MultiSliceConfig N Λ => perturbAxialLink S l₀ g
    rw [measurable_pi_iff]; intro k; rw [measurable_pi_iff]; intro sl
    unfold perturbAxialLink
    have hcoord : Continuous fun S : MultiSliceConfig N Λ => S k sl :=
      (continuous_apply sl : Continuous fun A : SliceConfig N Λ.Ls => A sl).comp
        (continuous_apply k : Continuous fun S : MultiSliceConfig N Λ => S k)
    split_ifs
    · exact (continuous_const.mul hcoord).measurable
    · exact hcoord.measurable
  measurable_invFun := by
    change Measurable fun S : MultiSliceConfig N Λ => perturbAxialLink S l₀ g⁻¹
    rw [measurable_pi_iff]; intro k; rw [measurable_pi_iff]; intro sl
    unfold perturbAxialLink
    have hcoord : Continuous fun S : MultiSliceConfig N Λ => S k sl :=
      (continuous_apply sl : Continuous fun A : SliceConfig N Λ.Ls => A sl).comp
        (continuous_apply k : Continuous fun S : MultiSliceConfig N Λ => S k)
    split_ifs
    · exact (continuous_const.mul hcoord).measurable
    · exact hcoord.measurable

lemma measurePreserving_perturbAxialLink {N : ℕ} (Λ : SymmetricBox) (l₀ : AxialLinkIdx Λ) (g : SUN N) :
    MeasurePreserving (fun S : MultiSliceConfig N Λ => perturbAxialLink S l₀ g)
      (multiSliceHaarMeasure N Λ) (multiSliceHaarMeasure N Λ) := by
  have hslice : ∀ k : Fin (2 * Λ.Lt + 1),
      MeasurePreserving
        (fun A : SliceConfig N Λ.Ls => fun sl => if (k, sl) = l₀ then g * A sl else A sl)
        (sliceHaarMeasure N Λ.Ls) (sliceHaarMeasure N Λ.Ls) := fun k => by
    unfold sliceHaarMeasure
    refine MeasureTheory.measurePreserving_pi
      (fun _ : sliceLinks Λ.Ls => SUNHaar.sunHaarMeasure N)
      (fun _ : sliceLinks Λ.Ls => SUNHaar.sunHaarMeasure N)
      (f := fun sl u => if (k, sl) = l₀ then g * u else u) fun sl => ?_
    by_cases h : (k, sl) = l₀
    · simp only [h, ↓reduceIte]
      exact MeasureTheory.measurePreserving_mul_left (SUNHaar.sunHaarMeasure N) g
    · simp only [h, ↓reduceIte]
      exact MeasurePreserving.id _
  unfold multiSliceHaarMeasure
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin (2 * Λ.Lt + 1) => sliceHaarMeasure N Λ.Ls)
    (fun _ : Fin (2 * Λ.Lt + 1) => sliceHaarMeasure N Λ.Ls)
    (f := fun k A sl => if (k, sl) = l₀ then g * A sl else A sl) hslice

lemma integral_perturbAxialLink_eq_self {N : ℕ} {Λ : SymmetricBox}
    (l₀ : AxialLinkIdx Λ) (g : SUN N) (Φ : MultiSliceConfig N Λ → ℂ) :
    ∫ S : MultiSliceConfig N Λ, Φ (perturbAxialLink S l₀ g) ∂(multiSliceHaarMeasure N Λ) =
      ∫ S : MultiSliceConfig N Λ, Φ S ∂(multiSliceHaarMeasure N Λ) :=
  (measurePreserving_perturbAxialLink Λ l₀ g).integral_comp
    (perturbAxialLinkEquiv Λ l₀ g).measurableEmbedding Φ

lemma continuous_perturbAxialLink_right {N : ℕ} {Λ : SymmetricBox}
    (l₀ : AxialLinkIdx Λ) (g : SUN N) :
    Continuous (fun S : MultiSliceConfig N Λ => perturbAxialLink S l₀ g) := by
  refine continuous_pi fun k => continuous_pi fun sl => ?_
  unfold perturbAxialLink
  have hcoord : Continuous fun S : MultiSliceConfig N Λ => S k sl :=
    (continuous_apply sl : Continuous fun A : SliceConfig N Λ.Ls => A sl).comp
      (continuous_apply k : Continuous fun S : MultiSliceConfig N Λ => S k)
  split_ifs
  · exact continuous_const.mul hcoord
  · exact hcoord

lemma continuous_perturbAxialLink_expSU {N : ℕ} {Λ : SymmetricBox}
    (l₀ : AxialLinkIdx Λ) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    Continuous (fun p : ℝ × MultiSliceConfig N Λ =>
      perturbAxialLink p.2 l₀ (LatticeSchwingerDyson.expSU X hX p.1)) := by
  refine continuous_pi fun k => continuous_pi fun sl => ?_
  unfold perturbAxialLink
  have hcoord : Continuous fun p : ℝ × MultiSliceConfig N Λ => p.2 k sl :=
    ((continuous_apply sl : Continuous fun A : SliceConfig N Λ.Ls => A sl).comp
      (continuous_apply k : Continuous fun S : MultiSliceConfig N Λ => S k)).comp continuous_snd
  split_ifs
  · exact ((LatticeSchwingerDyson.continuous_expSU X hX).comp continuous_fst).mul hcoord
  · exact hcoord

/-- Exact single-link Haar integration by parts on `MultiSliceConfig N Λ`. -/
theorem multiSlice_haar_integration_by_parts {N : ℕ} {Λ : SymmetricBox}
    (l₀ : AxialLinkIdx Λ) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
    (Φ DΦ : MultiSliceConfig N Λ → ℂ) (hΦ : Continuous Φ) (hDΦ : Continuous DΦ)
    (hderiv : ∀ S : MultiSliceConfig N Λ,
      HasDerivAt (fun t : ℝ => Φ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX t))) (DΦ S) 0) :
    ∫ S : MultiSliceConfig N Λ, DΦ S ∂(multiSliceHaarMeasure N Λ) = 0 := by
  have hpath := continuous_perturbAxialLink_expSU (N := N) (Λ := Λ) l₀ X hX
  have hG'cont : Continuous (fun p : ℝ × MultiSliceConfig N Λ =>
      DΦ (perturbAxialLink p.2 l₀ (LatticeSchwingerDyson.expSU X hX p.1))) := hDΦ.comp hpath
  have hGcont : ∀ s : ℝ, Continuous (fun S : MultiSliceConfig N Λ =>
      Φ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX s))) := fun s =>
    hΦ.comp (continuous_perturbAxialLink_right l₀ (LatticeSchwingerDyson.expSU X hX s))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set (MultiSliceConfig N Λ)))).exists_bound_of_continuousOn
    hG'cont.continuousOn
  have hG0_int : Integrable (fun S : MultiSliceConfig N Λ =>
      Φ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX 0))) (multiSliceHaarMeasure N Λ) :=
    integrable_continuous_compact _ (hGcont 0)
  have hG'0_cont : Continuous (fun S : MultiSliceConfig N Λ =>
      DΦ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX 0))) :=
    hDΦ.comp (continuous_perturbAxialLink_right l₀ (LatticeSchwingerDyson.expSU X hX 0))
  have hall : ∀ (S : MultiSliceConfig N Λ) (s : ℝ),
      HasDerivAt (fun t : ℝ => Φ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX t)))
        (DΦ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX s))) s := by
    intro S s
    let V := perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX s)
    have hV := hderiv V
    have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
    have hV' : HasDerivAt (fun t : ℝ => Φ (perturbAxialLink V l₀ (LatticeSchwingerDyson.expSU X hX t)))
        (DΦ V) ((fun t : ℝ => t - s) s) := by simpa only [sub_self] using hV
    have hcomp := HasDerivAt.scomp (h := fun t : ℝ => t - s) s hV' hsub
    change HasDerivAt
      (fun t : ℝ => Φ (perturbAxialLink V l₀ (LatticeSchwingerDyson.expSU X hX (t - s))))
      ((1 : ℝ) • DΦ V) s at hcomp
    have heq : (fun t : ℝ => Φ (perturbAxialLink V l₀ (LatticeSchwingerDyson.expSU X hX (t - s)))) =
        fun t : ℝ => Φ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX t)) := by
      funext t
      dsimp only [V]
      rw [perturbAxialLink_mul, ← MultiLinkLoopEq.expSU_add, sub_add_cancel]
    rw [heq, one_smul] at hcomp
    exact hcomp
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := multiSliceHaarMeasure N Λ)
    (F := fun s S => Φ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX s)))
    (F' := fun s S => DΦ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX s)))
    (x₀ := 0) (bound := fun _ => C) (s := Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun s => (hGcont s).aestronglyMeasurable)
    hG0_int hG'0_cont.aestronglyMeasurable
    (ae_of_all _ fun S s hs => hC (s, S) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ _⟩)
    (integrable_const C)
    (ae_of_all _ fun S s _ => hall S s)
  have hconst :
      (fun s : ℝ => ∫ S : MultiSliceConfig N Λ,
        Φ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX s)) ∂(multiSliceHaarMeasure N Λ)) =
      fun _ => ∫ S : MultiSliceConfig N Λ, Φ S ∂(multiSliceHaarMeasure N Λ) :=
    funext fun s => integral_perturbAxialLink_eq_self l₀ (LatticeSchwingerDyson.expSU X hX s) Φ
  have h0 := key.2
  rw [hconst] at h0
  have h1 := h0.unique (hasDerivAt_const 0 _)
  have hG0 : (fun S : MultiSliceConfig N Λ =>
      DΦ (perturbAxialLink S l₀ (LatticeSchwingerDyson.expSU X hX 0))) = DΦ :=
    funext fun S => by simp [MultiLinkLoopEq.expSU_zero, perturbAxialLink_one]
  rw [hG0] at h1
  exact h1

/-- Single-link temporal-axial Gibbs integration by parts. -/
theorem integral_axialWilsonWeight_mul_axialDeriv_mul {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (l : AxialLinkIdx Λ) (a : GellMannIndex N)
    {G H : MultiSliceConfig N Λ → ℝ}
    {G_amb H_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ}
    (hG : ContDiff ℝ 1 G_amb) (hH : ContDiff ℝ 1 H_amb)
    (hExtG : ∀ S, G S = G_amb (axialMatrixVal S))
    (hExtH : ∀ S, H S = H_amb (axialMatrixVal S)) :
    ∫ S : MultiSliceConfig N Λ,
      axialWilsonWeight β Λ S * (axialDeriv Λ l a G S * H S) ∂(multiSliceHaarMeasure N Λ) =
    -∫ S : MultiSliceConfig N Λ,
      axialWilsonWeight β Λ S *
        (G S * (axialDeriv Λ l a H S - axialDeriv Λ l a (axialWilsonAction β Λ) S * H S))
      ∂(multiSliceHaarMeasure N Λ) := by
  have hS1 : ContDiff ℝ 1 (axialWilsonActionAmb (N := N) β Λ) := contDiff_axialWilsonActionAmb β Λ 1
  have hSext : ∀ S : MultiSliceConfig N Λ,
      axialWilsonAction β Λ S = axialWilsonActionAmb β Λ (axialMatrixVal S) :=
    fun S => (axialWilsonActionAmb_axialMatrixVal β Λ S).symm
  let Φ : MultiSliceConfig N Λ → ℂ := fun S => ((axialWilsonWeight β Λ S * (G S * H S) : ℝ) : ℂ)
  let DΦ_real : MultiSliceConfig N Λ → ℝ := fun S =>
    axialWilsonWeight β Λ S * (axialDeriv Λ l a G S * H S) +
    axialWilsonWeight β Λ S *
      (G S * (axialDeriv Λ l a H S - axialDeriv Λ l a (axialWilsonAction β Λ) S * H S))
  let DΦ : MultiSliceConfig N Λ → ℂ := fun S => (DΦ_real S : ℂ)
  have hw_cont : Continuous (axialWilsonWeight (N := N) β Λ) := continuous_axialWilsonWeight β Λ
  have hG_cont : Continuous G := continuous_axial_of_amb hG.continuous hExtG
  have hH_cont : Continuous H := continuous_axial_of_amb hH.continuous hExtH
  have hDG_cont : Continuous (axialDeriv Λ l a G) :=
    continuous_axial_of_amb (contDiff_boxLeftDerivAmb l a hG (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialDeriv_eq_amb l a hG hExtG S)
  have hDH_cont : Continuous (axialDeriv Λ l a H) :=
    continuous_axial_of_amb (contDiff_boxLeftDerivAmb l a hH (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialDeriv_eq_amb l a hH hExtH S)
  have hDS_cont : Continuous (axialDeriv Λ l a (axialWilsonAction β Λ)) :=
    continuous_axial_of_amb (contDiff_boxLeftDerivAmb l a hS1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialDeriv_eq_amb l a hS1 hSext S)
  have hΦ_cont : Continuous Φ := Complex.continuous_ofReal.comp (hw_cont.mul (hG_cont.mul hH_cont))
  have hDΦ_real_cont : Continuous DΦ_real :=
    (hw_cont.mul (hDG_cont.mul hH_cont)).add
      (hw_cont.mul (hG_cont.mul (hDH_cont.sub (hDS_cont.mul hH_cont))))
  have hDΦ_cont : Continuous DΦ := Complex.continuous_ofReal.comp hDΦ_real_cont
  have hzero : ∫ S : MultiSliceConfig N Λ, DΦ S ∂(multiSliceHaarMeasure N Λ) = 0 := by
    refine multiSlice_haar_integration_by_parts l (gellMann N a) (gellMann_isInsuN N a) Φ DΦ
      hΦ_cont hDΦ_cont fun S => ?_
    have hdG : HasDerivAt (fun t : ℝ => G (perturbAxialLink S l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (axialDeriv Λ l a G S) 0 := by
      rw [axialDeriv_eq_amb l a hG hExtG S]
      exact hasDerivAt_perturbAxialLink_of_amb l a hG hExtG S
    have hdH : HasDerivAt (fun t : ℝ => H (perturbAxialLink S l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (axialDeriv Λ l a H S) 0 := by
      rw [axialDeriv_eq_amb l a hH hExtH S]
      exact hasDerivAt_perturbAxialLink_of_amb l a hH hExtH S
    have hdS : HasDerivAt (fun t : ℝ => axialWilsonAction β Λ (perturbAxialLink S l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (axialDeriv Λ l a (axialWilsonAction β Λ) S) 0 := by
      rw [axialDeriv_eq_amb l a hS1 hSext S]
      exact hasDerivAt_perturbAxialLink_of_amb l a hS1 hSext S
    have hdW : HasDerivAt (fun t : ℝ => axialWilsonWeight β Λ (perturbAxialLink S l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (-(axialDeriv Λ l a (axialWilsonAction β Λ) S) * axialWilsonWeight β Λ S) 0 := by
      have h := hdS.fun_neg.exp
      have hval : Real.exp (-axialWilsonAction β Λ
          (perturbAxialLink S l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0))) *
          -(axialDeriv Λ l a (axialWilsonAction β Λ) S) =
          -(axialDeriv Λ l a (axialWilsonAction β Λ) S) * axialWilsonWeight β Λ S := by
        simp only [MultiLinkLoopEq.expSU_zero, perturbAxialLink_one, axialWilsonWeight]; ring
      rw [hval] at h; exact h
    have hdR := hdW.fun_mul (hdG.fun_mul hdH)
    have hRval :
        -(axialDeriv Λ l a (axialWilsonAction β Λ) S) * axialWilsonWeight β Λ S *
          (G (perturbAxialLink S l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
           H (perturbAxialLink S l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0))) +
        axialWilsonWeight β Λ (perturbAxialLink S l
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
          (axialDeriv Λ l a G S *
             H (perturbAxialLink S l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) +
           G (perturbAxialLink S l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
             axialDeriv Λ l a H S) = DΦ_real S := by
      simp only [MultiLinkLoopEq.expSU_zero, perturbAxialLink_one, DΦ_real]; ring
    rw [hRval] at hdR
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hdR
  have hre : ∫ S : MultiSliceConfig N Λ, DΦ_real S ∂(multiSliceHaarMeasure N Λ) = 0 := by
    have h := integral_re (integrable_continuous_compact (multiSliceHaarMeasure N Λ) hDΦ_cont)
    change ∫ S, DΦ_real S ∂(multiSliceHaarMeasure N Λ) = (∫ S, DΦ S ∂(multiSliceHaarMeasure N Λ)).re at h
    rw [h, hzero, Complex.zero_re]
  have hint1 : Integrable (fun S => axialWilsonWeight β Λ S * (axialDeriv Λ l a G S * H S))
      (multiSliceHaarMeasure N Λ) :=
    integrable_continuous_compact _ (hw_cont.mul (hDG_cont.mul hH_cont))
  have hint2 : Integrable (fun S => axialWilsonWeight β Λ S *
      (G S * (axialDeriv Λ l a H S - axialDeriv Λ l a (axialWilsonAction β Λ) S * H S)))
      (multiSliceHaarMeasure N Λ) :=
    integrable_continuous_compact _ (hw_cont.mul (hG_cont.mul (hDH_cont.sub (hDS_cont.mul hH_cont))))
  change ∫ S, (axialWilsonWeight β Λ S * (axialDeriv Λ l a G S * H S) +
    axialWilsonWeight β Λ S *
      (G S * (axialDeriv Λ l a H S - axialDeriv Λ l a (axialWilsonAction β Λ) S * H S)))
    ∂(multiSliceHaarMeasure N Λ) = 0 at hre
  rw [integral_add hint1 hint2] at hre
  linarith

/-- Symmetric Gibbs integration-by-parts identity for `axialWilsonLangevinOp`. -/
theorem integral_axialWilsonWeight_mul_axialGammaBilin {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {H G : MultiSliceConfig N Λ → ℝ}
    {H_amb G_amb : BoxMatSpace (AxialLinkIdx Λ) N → ℝ}
    (hH : ContDiff ℝ 1 H_amb) (hG : ContDiff ℝ 2 G_amb)
    (hExtH : ∀ S, H S = H_amb (axialMatrixVal S))
    (hExtG : ∀ S, G S = G_amb (axialMatrixVal S)) :
    ∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * axialGammaBilin N Λ H G S
      ∂(multiSliceHaarMeasure N Λ) =
    -∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * (H S * axialWilsonLangevinOp β Λ G S)
      ∂(multiSliceHaarMeasure N Λ) := by
  have hS1 : ContDiff ℝ 1 (axialWilsonActionAmb (N := N) β Λ) := contDiff_axialWilsonActionAmb β Λ 1
  have hSext : ∀ S : MultiSliceConfig N Λ,
      axialWilsonAction β Λ S = axialWilsonActionAmb β Λ (axialMatrixVal S) :=
    fun S => (axialWilsonActionAmb_axialMatrixVal β Λ S).symm
  have hw_cont : Continuous (axialWilsonWeight (N := N) β Λ) := continuous_axialWilsonWeight β Λ
  have hH_cont : Continuous H := continuous_axial_of_amb hH.continuous hExtH
  have hG1 : ContDiff ℝ 1 G_amb := hG.of_le (by norm_num)
  have hDGa1 : ∀ (l : AxialLinkIdx Λ) (a : GellMannIndex N),
      ContDiff ℝ 1 (boxLeftDerivAmb l a G_amb) := fun l a =>
    contDiff_boxLeftDerivAmb l a hG (by norm_num)
  have hint_lhs : ∀ (l : AxialLinkIdx Λ) (a : GellMannIndex N),
      Integrable (fun S => axialWilsonWeight β Λ S * (axialDeriv Λ l a H S * axialDeriv Λ l a G S))
        (multiSliceHaarMeasure N Λ) := by
    intro l a
    have h1 := continuous_axial_of_amb
      (contDiff_boxLeftDerivAmb l a hH (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialDeriv_eq_amb l a hH hExtH S)
    have h2 := continuous_axial_of_amb (hDGa1 l a).continuous (fun S => axialDeriv_eq_amb l a hG1 hExtG S)
    exact integrable_continuous_compact _ (hw_cont.mul (h1.mul h2))
  have hint_rhs : ∀ (l : AxialLinkIdx Λ) (a : GellMannIndex N),
      Integrable (fun S => axialWilsonWeight β Λ S *
        (H S * (axialDeriv Λ l a (axialDeriv Λ l a G) S -
          axialDeriv Λ l a (axialWilsonAction β Λ) S * axialDeriv Λ l a G S)))
        (multiSliceHaarMeasure N Λ) := by
    intro l a
    have h1 := continuous_axial_of_amb
      (contDiff_boxLeftDerivAmb l a (hDGa1 l a) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialDeriv_eq_amb l a (hDGa1 l a) (fun V => axialDeriv_eq_amb l a hG1 hExtG V) S)
    have h2 := continuous_axial_of_amb
      (contDiff_boxLeftDerivAmb l a hS1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialDeriv_eq_amb l a hS1 hSext S)
    have h3 := continuous_axial_of_amb (hDGa1 l a).continuous (fun S => axialDeriv_eq_amb l a hG1 hExtG S)
    exact integrable_continuous_compact _ (hw_cont.mul (hH_cont.mul (h1.sub (h2.mul h3))))
  have hlhs_eq :
      (fun S => axialWilsonWeight β Λ S * axialGammaBilin N Λ H G S) =
      fun S => ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        axialWilsonWeight β Λ S * (axialDeriv Λ l a H S * axialDeriv Λ l a G S) := by
    funext S; unfold axialGammaBilin; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
  have hrhs_eq :
      (fun S => axialWilsonWeight β Λ S * (H S * axialWilsonLangevinOp β Λ G S)) =
      fun S => ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        axialWilsonWeight β Λ S *
          (H S * (axialDeriv Λ l a (axialDeriv Λ l a G) S -
            axialDeriv Λ l a (axialWilsonAction β Λ) S * axialDeriv Λ l a G S)) := by
    funext S; unfold axialWilsonLangevinOp axialLaplacian axialGammaBilin
    rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hlhs_eq, hrhs_eq,
    integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_lhs l a,
    integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_rhs l a,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun a _ => hint_lhs l a, integral_finsetSum _ fun a _ => hint_rhs l a,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ =>
    integral_axialWilsonWeight_mul_axialDeriv_mul β Λ l a hH (hDGa1 l a) hExtH
      (fun S => axialDeriv_eq_amb l a hG1 hExtG S)

/-- Gibbs-integrated Bochner identity in temporal axial gauge:
    `∫ w · Γ₂^{ax, Λ, β}(F) dμ = ∫ w · (L_{Λ,β}^{ax} F)² dμ`. -/
theorem integral_axialWilsonWeight_mul_axialWilsonGamma2_eq {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {F : MultiSliceConfig N Λ → ℝ} (hF : IsAxialC3 N Λ F) :
    ∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * axialWilsonGamma2 β Λ F S
      ∂(multiSliceHaarMeasure N Λ) =
    ∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * (axialWilsonLangevinOp β Λ F S) ^ 2
      ∂(multiSliceHaarMeasure N Λ) := by
  rcases hF with ⟨F_amb, hF3, hExtF⟩
  have hS3 : ContDiff ℝ 3 (axialWilsonActionAmb (N := N) β Λ) := contDiff_axialWilsonActionAmb β Λ 3
  have hGam2 : ContDiff ℝ 2 (boxGammaAmb F_amb) := contDiff_boxGammaAmb hF3 (by norm_num)
  have hLang1 : ContDiff ℝ 1 (langevinAmb (axialWilsonActionAmb β Λ) F_amb) :=
    contDiff_langevinAmb hS3 hF3 (by norm_num)
  have hw_cont : Continuous (axialWilsonWeight (N := N) β Λ) := continuous_axialWilsonWeight β Λ
  have hPart1 : ∫ S : MultiSliceConfig N Λ,
      axialWilsonWeight β Λ S * axialWilsonLangevinOp β Λ (axialGamma N Λ F) S
      ∂(multiSliceHaarMeasure N Λ) = 0 := by
    have h1 := integral_axialWilsonWeight_mul_axialGammaBilin β Λ (H := fun _ => (1 : ℝ))
      (G := axialGamma N Λ F) (H_amb := fun _ => (1 : ℝ)) (G_amb := boxGammaAmb F_amb)
      contDiff_const hGam2 (fun _ => rfl)
      (fun S => axialGamma_eq_amb (hF3.of_le (by norm_num)) hExtF S)
    have hzero_gam : ∀ S, axialGammaBilin N Λ (fun _ => (1 : ℝ)) (axialGamma N Λ F) S = 0 := by
      intro S; unfold axialGammaBilin
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun a _ => ?_
      have hd0 : axialDeriv Λ l a (fun _ => (1 : ℝ)) S = 0 := by unfold axialDeriv; simp
      rw [hd0, zero_mul]
    simp_rw [hzero_gam, mul_zero, integral_zero, one_mul] at h1
    linarith
  have hPart2 : ∫ S : MultiSliceConfig N Λ,
      axialWilsonWeight β Λ S * axialGammaBilin N Λ F (axialWilsonLangevinOp β Λ F) S
      ∂(multiSliceHaarMeasure N Λ) =
    -∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * (axialWilsonLangevinOp β Λ F S) ^ 2
      ∂(multiSliceHaarMeasure N Λ) := by
    have hcomm : ∀ S, axialGammaBilin N Λ F (axialWilsonLangevinOp β Λ F) S =
        axialGammaBilin N Λ (axialWilsonLangevinOp β Λ F) F S := fun S => by
      unfold axialGammaBilin
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    simp_rw [hcomm]
    have h2 := integral_axialWilsonWeight_mul_axialGammaBilin β Λ
      (H := axialWilsonLangevinOp β Λ F) (G := F)
      (H_amb := langevinAmb (axialWilsonActionAmb β Λ) F_amb) (G_amb := F_amb)
      hLang1 (hF3.of_le (by norm_num))
      (fun S => axialWilsonLangevinOp_eq_amb β (hF3.of_le (by norm_num)) hExtF S) hExtF
    have hsq : ∀ S, axialWilsonWeight β Λ S * (axialWilsonLangevinOp β Λ F S * axialWilsonLangevinOp β Λ F S) =
        axialWilsonWeight β Λ S * (axialWilsonLangevinOp β Λ F S) ^ 2 := fun S => by rw [sq]
    simpa only [hsq] using h2
  have hint1 : Integrable (fun S =>
      (1 / 2 : ℝ) * (axialWilsonWeight β Λ S * axialWilsonLangevinOp β Λ (axialGamma N Λ F) S))
      (multiSliceHaarMeasure N Λ) := by
    have hc := continuous_axial_of_amb
      (contDiff_langevinAmb (hS3.of_le (by norm_num)) hGam2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
      (fun S => axialWilsonLangevinOp_eq_amb β hGam2
        (fun V => axialGamma_eq_amb (hF3.of_le (by norm_num)) hExtF V) S)
    exact integrable_continuous_compact _ (continuous_const.mul (hw_cont.mul hc))
  have hint2 : Integrable (fun S =>
      axialWilsonWeight β Λ S * axialGammaBilin N Λ F (axialWilsonLangevinOp β Λ F) S)
      (multiSliceHaarMeasure N Λ) := by
    have hc := continuous_axial_of_amb
      (contDiff_boxGammaBilinAmb (hF3.of_le (by norm_num)) hLang1
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialGammaBilin_eq_amb (hF3.of_le (by norm_num)) hLang1 hExtF
        (fun V => axialWilsonLangevinOp_eq_amb β (hF3.of_le (by norm_num)) hExtF V) S)
    exact integrable_continuous_compact _ (hw_cont.mul hc)
  have hsplit : (fun S => axialWilsonWeight β Λ S * axialWilsonGamma2 β Λ F S) =
      fun S => (1 / 2 : ℝ) * (axialWilsonWeight β Λ S * axialWilsonLangevinOp β Λ (axialGamma N Λ F) S) -
        axialWilsonWeight β Λ S * axialGammaBilin N Λ F (axialWilsonLangevinOp β Λ F) S := by
    funext S; unfold axialWilsonGamma2; ring
  rw [hsplit, integral_sub hint1 hint2, integral_const_mul, hPart1, hPart2]
  ring


/-! ## 4. Exact Temporal-Axial Bilinear & Quadratic Hessians and Sharp Bounds -/

/-- Two-parameter spatial plaquette holonomy curve on a single 3D time slice `k`. -/
def slicePlaqBilinCurveMat {N : ℕ} {Ls : ℕ}
    (A : SliceConfig N Ls) (Z W : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) (s t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let g1 := extSliceCfg A p.1 p.2.1.1
  let g2 := extSliceCfg A (shiftSpatialSite p.1 p.2.1.1) p.2.1.2
  let g3 := extSliceCfg A (shiftSpatialSite p.1 p.2.1.2) p.2.1.1
  let g4 := extSliceCfg A p.1 p.2.1.2
  let Z1 := extSliceVec Z p.1 p.2.1.1
  let Z2 := extSliceVec Z (shiftSpatialSite p.1 p.2.1.1) p.2.1.2
  let Z3 := extSliceVec Z (shiftSpatialSite p.1 p.2.1.2) p.2.1.1
  let Z4 := extSliceVec Z p.1 p.2.1.2
  let W1 := extSliceVec W p.1 p.2.1.1
  let W2 := extSliceVec W (shiftSpatialSite p.1 p.2.1.1) p.2.1.2
  let W3 := extSliceVec W (shiftSpatialSite p.1 p.2.1.2) p.2.1.1
  let W4 := extSliceVec W p.1 p.2.1.2
  (NormedSpace.exp (t • W1) * NormedSpace.exp (s • Z1) * g1.1) *
  (NormedSpace.exp (t • W2) * NormedSpace.exp (s • Z2) * g2.1) *
  ((g3⁻¹).1 * NormedSpace.exp ((-s) • Z3) * NormedSpace.exp ((-t) • W3)) *
  ((g4⁻¹).1 * NormedSpace.exp ((-s) • Z4) * NormedSpace.exp ((-t) • W4))

/-- Bilinear parallel-transported Hessian kernel for a 3D spatial plaquette. -/
def slicePlaqBilinKernel {N : ℕ} {Ls : ℕ}
    (A : SliceConfig N Ls) (Z W : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) :
    Matrix (Fin N) (Fin N) ℂ :=
  let Z1 := slicePlaqPT1 A Z p
  let Z2 := slicePlaqPT2 A Z p
  let Z3 := slicePlaqPT3 A Z p
  let Z4 := slicePlaqPT4 A Z p
  let W1 := slicePlaqPT1 A W p
  let W2 := slicePlaqPT2 A W p
  let W3 := slicePlaqPT3 A W p
  let W4 := slicePlaqPT4 A W p
  W1 * Z1 + W2 * Z2 + Z3 * W3 + Z4 * W4 +
    (W1 * Z2 + Z1 * W2) + (W1 * Z3 + Z1 * W3) + (W1 * Z4 + Z1 * W4) +
    (W2 * Z3 + Z2 * W3) + (W2 * Z4 + Z2 * W4) + (W3 * Z4 + Z3 * W4)

/-- Exact parallel-transport factorization of `slicePlaqBilinCurveMat`. -/
lemma slicePlaqBilinCurveMat_eq_exp_pt {N : ℕ} {Ls : ℕ}
    (A : SliceConfig N Ls) (Z W : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) (s t : ℝ) :
    slicePlaqBilinCurveMat A Z W p s t =
      (NormedSpace.exp (t • slicePlaqPT1 A W p) * NormedSpace.exp (s • slicePlaqPT1 A Z p)) *
      (NormedSpace.exp (t • slicePlaqPT2 A W p) * NormedSpace.exp (s • slicePlaqPT2 A Z p)) *
      (NormedSpace.exp (s • slicePlaqPT3 A Z p) * NormedSpace.exp (t • slicePlaqPT3 A W p)) *
      (NormedSpace.exp (s • slicePlaqPT4 A Z p) * NormedSpace.exp (t • slicePlaqPT4 A W p)) *
      (slicePlaqHol A p).1 := by
  let g1 : SUN N := extSliceCfg A p.1 p.2.1.1
  let g2 : SUN N := extSliceCfg A (shiftSpatialSite p.1 p.2.1.1) p.2.1.2
  let g3 : SUN N := extSliceCfg A (shiftSpatialSite p.1 p.2.1.2) p.2.1.1
  let g4 : SUN N := extSliceCfg A p.1 p.2.1.2
  let W3 : SUN N := g1 * g2 * g3⁻¹
  let W4 : SUN N := slicePlaqHol A p
  have h2 : NormedSpace.exp (t • slicePlaqPT2 A W p) * NormedSpace.exp (s • slicePlaqPT2 A Z p) =
      g1.1 * (NormedSpace.exp (t • extSliceVec W (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) *
        NormedSpace.exp (s • extSliceVec Z (shiftSpatialSite p.1 p.2.1.1) p.2.1.2)) * (g1⁻¹).1 := by
    rw [exp_mul_exp_conj_sun g1]
    congr 2
    · change t • (g1.1 * extSliceVec W _ _ * (g1⁻¹).1) = _; simp only [Matrix.smul_mul, Matrix.mul_smul]
    · change s • (g1.1 * extSliceVec Z _ _ * (g1⁻¹).1) = _; simp only [Matrix.smul_mul, Matrix.mul_smul]
  have h3 : NormedSpace.exp (s • slicePlaqPT3 A Z p) * NormedSpace.exp (t • slicePlaqPT3 A W p) =
      W3.1 * (NormedSpace.exp ((-s) • extSliceVec Z (shiftSpatialSite p.1 p.2.1.2) p.2.1.1) *
        NormedSpace.exp ((-t) • extSliceVec W (shiftSpatialSite p.1 p.2.1.2) p.2.1.1)) * (W3⁻¹).1 := by
    rw [exp_mul_exp_conj_sun W3]
    congr 2
    · change s • -(W3.1 * extSliceVec Z _ _ * (W3⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
    · change t • -(W3.1 * extSliceVec W _ _ * (W3⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have h4 : NormedSpace.exp (s • slicePlaqPT4 A Z p) * NormedSpace.exp (t • slicePlaqPT4 A W p) =
      W4.1 * (NormedSpace.exp ((-s) • extSliceVec Z p.1 p.2.1.2) *
        NormedSpace.exp ((-t) • extSliceVec W p.1 p.2.1.2)) * (W4⁻¹).1 := by
    rw [exp_mul_exp_conj_sun W4]
    congr 2
    · change s • -(W4.1 * extSliceVec Z _ _ * (W4⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
    · change t • -(W4.1 * extSliceVec W _ _ * (W4⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have hW4invW4 : (W4⁻¹).1 * W4.1 = 1 := by change (W4⁻¹ * W4).1 = 1; rw [inv_mul_cancel]; rfl
  have hW3invW4 : (W3⁻¹).1 * W4.1 = (g4⁻¹).1 := by
    change (W3⁻¹ * (W3 * g4⁻¹)).1 = (g4⁻¹).1; rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hg1invW3 : (g1⁻¹).1 * W3.1 = (g2 * g3⁻¹).1 := by
    change (g1⁻¹ * (g1 * g2 * g3⁻¹)).1 = (g2 * g3⁻¹).1
    rw [mul_assoc g1 g2 g3⁻¹, ← mul_assoc g1⁻¹ g1, inv_mul_cancel, one_mul]
  rw [h2, h3, h4]
  change _ = (NormedSpace.exp (t • extSliceVec W p.1 p.2.1.1) *
      NormedSpace.exp (s • extSliceVec Z p.1 p.2.1.1)) *
    (g1.1 * (NormedSpace.exp (t • extSliceVec W (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) *
      NormedSpace.exp (s • extSliceVec Z (shiftSpatialSite p.1 p.2.1.1) p.2.1.2)) * (g1⁻¹).1) *
    (W3.1 * (NormedSpace.exp ((-s) • extSliceVec Z (shiftSpatialSite p.1 p.2.1.2) p.2.1.1) *
      NormedSpace.exp ((-t) • extSliceVec W (shiftSpatialSite p.1 p.2.1.2) p.2.1.1)) * (W3⁻¹).1) *
    (W4.1 * (NormedSpace.exp ((-s) • extSliceVec Z p.1 p.2.1.2) *
      NormedSpace.exp ((-t) • extSliceVec W p.1 p.2.1.2)) * (W4⁻¹).1) * W4.1
  calc slicePlaqBilinCurveMat A Z W p s t
      = (NormedSpace.exp (t • extSliceVec W p.1 p.2.1.1) *
          NormedSpace.exp (s • extSliceVec Z p.1 p.2.1.1) * g1.1) *
        (NormedSpace.exp (t • extSliceVec W (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) *
          NormedSpace.exp (s • extSliceVec Z (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) * (g2 * g3⁻¹).1) *
        (NormedSpace.exp ((-s) • extSliceVec Z (shiftSpatialSite p.1 p.2.1.2) p.2.1.1) *
          NormedSpace.exp ((-t) • extSliceVec W (shiftSpatialSite p.1 p.2.1.2) p.2.1.1) * (g4⁻¹).1) *
        (NormedSpace.exp ((-s) • extSliceVec Z p.1 p.2.1.2) *
          NormedSpace.exp ((-t) • extSliceVec W p.1 p.2.1.2)) := by
          unfold slicePlaqBilinCurveMat
          dsimp only [g1, g2, g3, g4]
          simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = (NormedSpace.exp (t • extSliceVec W p.1 p.2.1.1) *
          NormedSpace.exp (s • extSliceVec Z p.1 p.2.1.1)) *
        (g1.1 * (NormedSpace.exp (t • extSliceVec W (shiftSpatialSite p.1 p.2.1.1) p.2.1.2) *
          NormedSpace.exp (s • extSliceVec Z (shiftSpatialSite p.1 p.2.1.1) p.2.1.2)) *
          ((g1⁻¹).1 * W3.1)) *
        (NormedSpace.exp ((-s) • extSliceVec Z (shiftSpatialSite p.1 p.2.1.2) p.2.1.1) *
          NormedSpace.exp ((-t) • extSliceVec W (shiftSpatialSite p.1 p.2.1.2) p.2.1.1) *
          ((W3⁻¹).1 * W4.1)) *
        (NormedSpace.exp ((-s) • extSliceVec Z p.1 p.2.1.2) *
          NormedSpace.exp ((-t) • extSliceVec W p.1 p.2.1.2) * ((W4⁻¹).1 * W4.1)) := by
          rw [hg1invW3, hW3invW4, hW4invW4, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Constant-time exponential rescaling cancels identically on every 3D spatial plaquette:
    `slicePlaqBilinKernel A (c • V) (c⁻¹ • V) p = slicePlaqHessKernel A V p` for `c ≠ 0`! -/
lemma slicePlaqBilinKernel_const_scale {N : ℕ} {Ls : ℕ}
    (A : SliceConfig N Ls) (V : sliceLinks Ls → Matrix (Fin N) (Fin N) ℂ)
    {r : ℝ} (hr : r ≠ 0) (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) :
    slicePlaqBilinKernel A (fun l => r • V l) (fun l => r⁻¹ • V l) p =
      slicePlaqHessKernel A V p := by
  have hext : ∀ (c : ℝ) (y : Fin 3 → ℤ) (i : Fin 3),
      extSliceVec (fun l => c • V l) y i = c • extSliceVec V y i := fun c y i => by
    unfold extSliceVec; split_ifs <;> simp
  have h1 : ∀ c : ℝ, slicePlaqPT1 A (fun l => c • V l) p = c • slicePlaqPT1 A V p := fun c => hext c _ _
  have h2 : ∀ c : ℝ, slicePlaqPT2 A (fun l => c • V l) p = c • slicePlaqPT2 A V p := fun c => by
    unfold slicePlaqPT2; rw [hext]; simp only [Matrix.mul_smul, Matrix.smul_mul]
  have h3 : ∀ c : ℝ, slicePlaqPT3 A (fun l => c • V l) p = c • slicePlaqPT3 A V p := fun c => by
    unfold slicePlaqPT3; dsimp only; rw [hext]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  have h4 : ∀ c : ℝ, slicePlaqPT4 A (fun l => c • V l) p = c • slicePlaqPT4 A V p := fun c => by
    unfold slicePlaqPT4; dsimp only; rw [hext]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  have hmul_cancel : ∀ (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ),
      (r⁻¹ • M₁) * (r • M₂) = M₁ * M₂ := fun M₁ M₂ => by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hmul_cancel' : ∀ (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ),
      (r • M₁) * (r⁻¹ • M₂) = M₁ * M₂ := fun M₁ M₂ => by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr, one_smul]
  unfold slicePlaqBilinKernel slicePlaqHessKernel
  dsimp only
  rw [h1, h2, h3, h4, h1, h2, h3, h4]
  simp only [hmul_cancel, hmul_cancel']
  rw [two_smul]
  abel

/-- Parallel-transported upper-slice tangent vector on a 2-link temporal plaquette `(A, B)`:
    `-(A B⁻¹) X_B (A B⁻¹)⁻¹`. -/
def tempPlaqPT2 {N : ℕ} (A B : SUN N) (XB : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let U := A * B⁻¹;
  -(U.1 * XB * (U⁻¹).1)

/-- Bilinear Hessian kernel for a 2-link temporal plaquette `1 - (1/N) Re Tr(A B⁻¹)`. -/
def tempPlaqBilinKernel {N : ℕ} (A B : SUN N)
    (ZA ZB WA WB : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let Z2 := tempPlaqPT2 A B ZB
  let W2 := tempPlaqPT2 A B WB
  WA * ZA + Z2 * W2 + (WA * Z2 + ZA * W2)

/-- Two-parameter 2-link temporal plaquette holonomy along `A(s,t) = e^{t WA} e^{s ZA} A`,
    `B(s,t) = e^{t WB} e^{s ZB} B`. -/
def tempPlaqBilinCurveMat {N : ℕ} (A B : SUN N)
    (ZA ZB WA WB : Matrix (Fin N) (Fin N) ℂ) (s t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (NormedSpace.exp (t • WA) * NormedSpace.exp (s • ZA) * A.1) *
  ((B⁻¹).1 * NormedSpace.exp ((-s) • ZB) * NormedSpace.exp ((-t) • WB))

lemma tempPlaqBilinCurveMat_eq_exp_pt {N : ℕ} (A B : SUN N)
    (ZA ZB WA WB : Matrix (Fin N) (Fin N) ℂ) (s t : ℝ) :
    tempPlaqBilinCurveMat A B ZA ZB WA WB s t =
      (NormedSpace.exp (t • WA) * NormedSpace.exp (s • ZA)) *
      (NormedSpace.exp (s • tempPlaqPT2 A B ZB) * NormedSpace.exp (t • tempPlaqPT2 A B WB)) *
      (A * B⁻¹).1 := by
  let U : SUN N := A * B⁻¹
  have h2 : NormedSpace.exp (s • tempPlaqPT2 A B ZB) * NormedSpace.exp (t • tempPlaqPT2 A B WB) =
      U.1 * (NormedSpace.exp ((-s) • ZB) * NormedSpace.exp ((-t) • WB)) * (U⁻¹).1 := by
    rw [exp_mul_exp_conj_sun U]
    congr 2
    · change s • -(U.1 * ZB * (U⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
    · change t • -(U.1 * WB * (U⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have hUinvU : (U⁻¹).1 * U.1 = 1 := by change (U⁻¹ * U).1 = 1; rw [inv_mul_cancel]; rfl
  rw [h2]
  unfold tempPlaqBilinCurveMat
  have hAB : A.1 * (B⁻¹).1 = U.1 := rfl
  calc (NormedSpace.exp (t • WA) * NormedSpace.exp (s • ZA) * A.1) *
        ((B⁻¹).1 * NormedSpace.exp ((-s) • ZB) * NormedSpace.exp ((-t) • WB))
      = (NormedSpace.exp (t • WA) * NormedSpace.exp (s • ZA)) *
        ((A.1 * (B⁻¹).1) * (NormedSpace.exp ((-s) • ZB) * NormedSpace.exp ((-t) • WB))) := by
        simp only [Matrix.mul_assoc]
    _ = (NormedSpace.exp (t • WA) * NormedSpace.exp (s • ZA)) *
        (U.1 * (NormedSpace.exp ((-s) • ZB) * NormedSpace.exp ((-t) • WB)) * ((U⁻¹).1 * U.1)) := by
        rw [hAB, hUinvU, Matrix.mul_one]
    _ = _ := by dsimp only [U]; simp only [Matrix.mul_assoc]

/-- Exact mixed derivative `(∂_s|_{s=0})(∂_t|_{t=0})` of a 2-link temporal plaquette density. -/
lemma hasMixedDeriv_temporalPlaqDensity {N : ℕ}
    (Z1 Z2 W1 W2 U : Matrix (Fin N) (Fin N) ℂ) :
    ∃ g' : ℝ → ℝ,
      (∀ s : ℝ, HasDerivAt
        (fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (
            (NormedSpace.exp (t • W1) * NormedSpace.exp (s • Z1)) *
            (NormedSpace.exp (s • Z2) * NormedSpace.exp (t • W2)) * U)).re)
        (g' s) 0) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace ((W1 * Z1 + Z2 * W2 + (W1 * Z2 + Z1 * W2)) * U)).re) 0 := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  let E1 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Z1)
  let E2 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Z2)
  let M : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s =>
    ((W1 * E1 s) * E2 s + E1 s * (E2 s * W2)) * U
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => -((1 : ℝ) / (N : ℝ)) * (Matrix.trace A).re
        map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]; ring
        map_smul' := fun r A => by
          simp only [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, RingHom.id_apply,
            smul_eq_mul]
          ring }
  refine ⟨fun s => L (M s), fun s => ?_, ?_⟩
  · have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) W1 0).mul_const (E1 s)
    have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) W2 0).const_mul (E2 s)
    have h12 := (h1.fun_mul h2).mul_const U
    have hstep := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      (L.hasFDerivAt.comp_hasDerivAt 0 h12)
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, zero_add] at hstep
    refine hstep.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change 1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace
      ((NormedSpace.exp (t • W1) * E1 s) * (E2 s * NormedSpace.exp (t • W2)) * U)).re =
      1 + (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace
      ((NormedSpace.exp (t • W1) * E1 s) * (E2 s * NormedSpace.exp (t • W2)) * U)).re)
    ring
  · have hE1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z1 0
    have hE2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z2 0
    have hM := (((hE1.const_mul W1).fun_mul hE2).fun_add (hE1.fun_mul (hE2.mul_const W2))).mul_const U
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one] at hM
    have hker :
        ((W1 * Z1 + W1 * Z2 + (Z1 * W2 + Z2 * W2)) * U) =
        (W1 * Z1 + Z2 * W2 + (W1 * Z2 + Z1 * W2)) * U := by
      congr 1; abel
    rw [hker] at hM
    exact L.hasFDerivAt.comp_hasDerivAt 0 hM

/-- `axialWilsonActionAmb` evaluated along `γ(s, t)_l = exp(t W_l) exp(s Z_l) (S l).1`. -/
lemma axialWilsonActionAmb_along_bilin_geodesic {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) (Z W : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ)
    (hZ : ∀ l, LoopEquations.IsInsuN (Z l)) (hW : ∀ l, LoopEquations.IsInsuN (W l)) (s t : ℝ) :
    axialWilsonActionAmb β Λ
        (fun l => NormedSpace.exp (t • W l) * (NormedSpace.exp (s • Z l) * (S l.1 l.2).1)) =
      β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
          (1 - ((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (slicePlaqBilinCurveMat (S k)
              (fun sl => Z (k, sl)) (fun sl => W (k, sl)) p s t)).re)) +
        (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
          (1 - ((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (tempPlaqBilinCurveMat (S k.castSucc sl) (S k.succ sl)
              (Z (k.castSucc, sl)) (Z (k.succ, sl))
              (W (k.castSucc, sl)) (W (k.succ, sl)) s t)).re))) := by
  have hstar : ∀ (k : Fin (2 * Λ.Lt + 1)) (sl : sliceLinks Λ.Ls),
      matStarAmb (NormedSpace.exp (t • W (k, sl)) * (NormedSpace.exp (s • Z (k, sl)) * (S k sl).1)) =
        ((S k sl)⁻¹).1 * NormedSpace.exp ((-s) • Z (k, sl)) * NormedSpace.exp ((-t) • W (k, sl)) := by
    intro k sl
    change star (NormedSpace.exp (t • W (k, sl)) * (NormedSpace.exp (s • Z (k, sl)) * (S k sl).1)) = _
    rw [star_mul, star_mul, exp_neg_smul_eq_star_exp_smul (hZ (k, sl)) s,
      exp_neg_smul_eq_star_exp_smul (hW (k, sl)) t]
    rfl
  have hassoc : ∀ (k : Fin (2 * Λ.Lt + 1)) (sl : sliceLinks Λ.Ls),
      NormedSpace.exp (t • W (k, sl)) * (NormedSpace.exp (s • Z (k, sl)) * (S k sl).1) =
        NormedSpace.exp (t • W (k, sl)) * NormedSpace.exp (s • Z (k, sl)) * (S k sl).1 := fun k sl =>
    (Matrix.mul_assoc _ _ _).symm
  have hmul_eq : ∀ (A B : Matrix (Fin N) (Fin N) ℂ), matMulAmb A B = A * B := fun _ _ => rfl
  have htr_eq : ∀ (M : Matrix (Fin N) (Fin N) ℂ), (∑ i : Fin N, M i i) = Matrix.trace M := fun _ => rfl
  unfold axialWilsonActionAmb
  refine congrArg (β * ·) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h0, h1, h2, h12⟩ := (mem_slicePlaquettes_iff Λ.Ls p).mp hp
    have hl1 : (p.1, p.2.1.1) ∈ sliceLinks Λ.Ls := (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h0, h1⟩
    have hl2 : (shiftSpatialSite p.1 p.2.1.1, p.2.1.2) ∈ sliceLinks Λ.Ls :=
      (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h1, h12⟩
    have hl3 : (shiftSpatialSite p.1 p.2.1.2, p.2.1.1) ∈ sliceLinks Λ.Ls := by
      refine (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h2, ?_⟩; rw [shiftSpatialSite_comm]; exact h12
    have hl4 : (p.1, p.2.1.2) ∈ sliceLinks Λ.Ls := (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h0, h2⟩
    refine congrArg (fun z : ℂ => 1 - ((1 : ℝ) / (N : ℝ)) * z.re) ?_
    unfold slicePlaqBilinCurveMat extendSliceMat extSliceCfg extSliceVec
    simp only [hl1, hl2, hl3, hl4, ↓reduceDIte]
    simp only [hstar]
    simp only [hassoc, hmul_eq]
    exact htr_eq _
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun sl _ => ?_
    refine congrArg (fun z : ℂ => 1 - ((1 : ℝ) / (N : ℝ)) * z.re) ?_
    unfold tempPlaqBilinCurveMat
    simp only [hstar]
    simp only [hassoc, hmul_eq]
    exact htr_eq _

/-- **Exact Bilinear Identification of the Temporal-Axial 4D Wilson Hessian**:
    splits cleanly into 3D spatial-slice plaquettes and 2-link inter-slice temporal plaquettes. -/
theorem sum_boxLeftDerivAmb_axialWilsonActionAmb_eq {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) (z w : AxialLinkIdx Λ → GellMannIndex N → ℝ) :
    let Z : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ :=
      fun k => ∑ b : GellMannIndex N, z k b • gellMann N b
    let W : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ :=
      fun l => ∑ a : GellMannIndex N, w l a • gellMann N a
    ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
      z k b * w l a *
        boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S) =
    β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqBilinKernel (S k)
            (fun sl => Z (k, sl)) (fun sl => W (k, sl)) p * (slicePlaqHol (S k) p).1)).re)) +
      (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
            (Z (k.castSucc, sl)) (Z (k.succ, sl))
            (W (k.castSucc, sl)) (W (k.succ, sl)) *
            (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re))) := by
  intro Z W
  have hZ : ∀ k, LoopEquations.IsInsuN (Z k) := fun k =>
    isInsuN_sum_real_smul Finset.univ (z k) (gellMann N) (fun b _ => gellMann_isInsuN N b)
  have hW : ∀ l, LoopEquations.IsInsuN (W l) := fun l =>
    isInsuN_sum_real_smul Finset.univ (w l) (gellMann N) (fun a _ => gellMann_isInsuN N a)
  have hS3 : ContDiff ℝ 3 (axialWilsonActionAmb (N := N) β Λ) := contDiff_axialWilsonActionAmb β Λ 3
  have hS1 : ContDiff ℝ 1 (axialWilsonActionAmb (N := N) β Λ) := hS3.of_le (by norm_num)
  have hsp : ∀ (k : Fin (2 * Λ.Lt + 1))
      (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }), ∃ g' : ℝ → ℝ,
      (∀ s : ℝ, HasDerivAt
        (fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqBilinCurveMat (S k)
            (fun sl => Z (k, sl)) (fun sl => W (k, sl)) p s t)).re)
        (g' s) 0) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqBilinKernel (S k)
            (fun sl => Z (k, sl)) (fun sl => W (k, sl)) p * (slicePlaqHol (S k) p).1)).re) 0 := by
    intro k p
    obtain ⟨g', hg1, hg2⟩ := hasMixedDeriv_plaquetteDensity (N := N)
      (slicePlaqPT1 (S k) (fun sl => Z (k, sl)) p)
      (slicePlaqPT2 (S k) (fun sl => Z (k, sl)) p)
      (slicePlaqPT3 (S k) (fun sl => Z (k, sl)) p)
      (slicePlaqPT4 (S k) (fun sl => Z (k, sl)) p)
      (slicePlaqPT1 (S k) (fun sl => W (k, sl)) p)
      (slicePlaqPT2 (S k) (fun sl => W (k, sl)) p)
      (slicePlaqPT3 (S k) (fun sl => W (k, sl)) p)
      (slicePlaqPT4 (S k) (fun sl => W (k, sl)) p)
      (slicePlaqHol (S k) p).1
    refine ⟨g', fun s => ?_, hg2⟩
    have heq : (fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (slicePlaqBilinCurveMat (S k)
          (fun sl => Z (k, sl)) (fun sl => W (k, sl)) p s t)).re) =
        fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (
          (NormedSpace.exp (t • slicePlaqPT1 (S k) (fun sl => W (k, sl)) p) *
            NormedSpace.exp (s • slicePlaqPT1 (S k) (fun sl => Z (k, sl)) p)) *
          (NormedSpace.exp (t • slicePlaqPT2 (S k) (fun sl => W (k, sl)) p) *
            NormedSpace.exp (s • slicePlaqPT2 (S k) (fun sl => Z (k, sl)) p)) *
          (NormedSpace.exp (s • slicePlaqPT3 (S k) (fun sl => Z (k, sl)) p) *
            NormedSpace.exp (t • slicePlaqPT3 (S k) (fun sl => W (k, sl)) p)) *
          (NormedSpace.exp (s • slicePlaqPT4 (S k) (fun sl => Z (k, sl)) p) *
            NormedSpace.exp (t • slicePlaqPT4 (S k) (fun sl => W (k, sl)) p)) *
          (slicePlaqHol (S k) p).1)).re :=
      funext fun t => by rw [slicePlaqBilinCurveMat_eq_exp_pt]
    rw [heq]; exact hg1 s
  have htm : ∀ (k : Fin (2 * Λ.Lt)) (sl : sliceLinks Λ.Ls), ∃ h' : ℝ → ℝ,
      (∀ s : ℝ, HasDerivAt
        (fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (tempPlaqBilinCurveMat (S k.castSucc sl) (S k.succ sl)
            (Z (k.castSucc, sl)) (Z (k.succ, sl))
            (W (k.castSucc, sl)) (W (k.succ, sl)) s t)).re)
        (h' s) 0) ∧
      HasDerivAt h'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
            (Z (k.castSucc, sl)) (Z (k.succ, sl))
            (W (k.castSucc, sl)) (W (k.succ, sl)) *
            (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re) 0 := by
    intro k sl
    obtain ⟨h', hh1, hh2⟩ := hasMixedDeriv_temporalPlaqDensity (N := N)
      (Z (k.castSucc, sl)) (tempPlaqPT2 (S k.castSucc sl) (S k.succ sl) (Z (k.succ, sl)))
      (W (k.castSucc, sl)) (tempPlaqPT2 (S k.castSucc sl) (S k.succ sl) (W (k.succ, sl)))
      (S k.castSucc sl * (S k.succ sl)⁻¹).1
    refine ⟨h', fun s => ?_, hh2⟩
    have heq : (fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (tempPlaqBilinCurveMat (S k.castSucc sl) (S k.succ sl)
          (Z (k.castSucc, sl)) (Z (k.succ, sl))
          (W (k.castSucc, sl)) (W (k.succ, sl)) s t)).re) =
        fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (
          (NormedSpace.exp (t • W (k.castSucc, sl)) * NormedSpace.exp (s • Z (k.castSucc, sl))) *
          (NormedSpace.exp (s • tempPlaqPT2 (S k.castSucc sl) (S k.succ sl) (Z (k.succ, sl))) *
            NormedSpace.exp (t • tempPlaqPT2 (S k.castSucc sl) (S k.succ sl) (W (k.succ, sl)))) *
          (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re :=
      funext fun t => by rw [tempPlaqBilinCurveMat_eq_exp_pt]
    rw [heq]; exact hh1 s
  choose g' hg1 hg2 using hsp
  choose h' hh1 hh2 using htm
  have hmatch_s : ∀ s : ℝ,
      (∑ l : AxialLinkIdx Λ, boxLeftDerivMatAmb l (W l) (axialWilsonActionAmb β Λ)
        (fun m => NormedSpace.exp (s • Z m) * (S m.1 m.2).1)) =
      β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls, g' k p s) +
           (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls, h' k sl s)) := by
    intro s
    let Vs : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ :=
      fun m => NormedSpace.exp (s • Z m) * (S m.1 m.2).1
    have hd_lhs : HasDerivAt
        (fun t : ℝ => axialWilsonActionAmb β Λ (fun m => NormedSpace.exp (t • W m) * Vs m))
        (∑ l : AxialLinkIdx Λ, boxLeftDerivMatAmb l (W l) (axialWilsonActionAmb β Λ) Vs) 0 := by
      have h := hasDerivAt_comp_boxGeodesic Vs W hS1 0
      have h0 : (fun m : AxialLinkIdx Λ => NormedSpace.exp ((0 : ℝ) • W m) * Vs m) = Vs := by
        funext m; simp [NormedSpace.exp_zero]
      rw [h0] at h; exact h
    have hd_rhs : HasDerivAt
        (fun t : ℝ => axialWilsonActionAmb β Λ (fun m => NormedSpace.exp (t • W m) * Vs m))
        (β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls, g' k p s) +
              (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls, h' k sl s))) 0 := by
      have hfun : (fun t : ℝ => axialWilsonActionAmb β Λ (fun m => NormedSpace.exp (t • W m) * Vs m)) =
          fun t : ℝ => β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
            (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (slicePlaqBilinCurveMat (S k)
              (fun sl => Z (k, sl)) (fun sl => W (k, sl)) p s t)).re)) +
            (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
            (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (tempPlaqBilinCurveMat (S k.castSucc sl) (S k.succ sl)
              (Z (k.castSucc, sl)) (Z (k.succ, sl))
              (W (k.castSucc, sl)) (W (k.succ, sl)) s t)).re))) :=
        funext fun t => axialWilsonActionAmb_along_bilin_geodesic β Λ S Z W hZ hW s t
      rw [hfun]
      exact ((HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun p _ => hg1 k p s).add
        (HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun sl _ => hh1 k sl s)).const_mul β
    exact hd_lhs.unique hd_rhs
  have hG1 : ContDiff ℝ 1 (fun V : BoxMatSpace (AxialLinkIdx Λ) N =>
      ∑ l : AxialLinkIdx Λ, boxLeftDerivMatAmb l (W l) (axialWilsonActionAmb β Λ) V) :=
    ContDiff.sum fun l _ => contDiff_boxLeftDerivMatAmb l (W l) hS3 (by norm_num)
  have hd_s_lhs : HasDerivAt
      (fun s : ℝ => ∑ l : AxialLinkIdx Λ, boxLeftDerivMatAmb l (W l) (axialWilsonActionAmb β Λ)
        (fun m => NormedSpace.exp (s • Z m) * (S m.1 m.2).1))
      (∑ k : AxialLinkIdx Λ, boxLeftDerivMatAmb k (Z k)
        (fun V => ∑ l : AxialLinkIdx Λ, boxLeftDerivMatAmb l (W l) (axialWilsonActionAmb β Λ) V)
        (axialMatrixVal S)) 0 := by
    have h := hasDerivAt_comp_boxGeodesic (fun l => (S l.1 l.2).1) Z hG1 0
    have h0 : (fun m : AxialLinkIdx Λ => NormedSpace.exp ((0 : ℝ) • Z m) * (S m.1 m.2).1) =
        axialMatrixVal S := by funext m; simp [axialMatrixVal, NormedSpace.exp_zero]
    rw [h0] at h; exact h
  have hd_s_rhs : HasDerivAt
      (fun s : ℝ => β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls, g' k p s) +
        (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls, h' k sl s)))
      (β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
          (-((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (slicePlaqBilinKernel (S k)
              (fun sl => Z (k, sl)) (fun sl => W (k, sl)) p * (slicePlaqHol (S k) p).1)).re)) +
        (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
          (-((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
              (Z (k.castSucc, sl)) (Z (k.succ, sl))
              (W (k.castSucc, sl)) (W (k.succ, sl)) *
              (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re)))) 0 :=
    ((HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun p _ => hg2 k p).add
      (HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun sl _ => hh2 k sl)).const_mul β
  rw [funext hmatch_s] at hd_s_lhs
  have heq_main := hd_s_lhs.unique hd_s_rhs
  have hWl1 : ∀ l : AxialLinkIdx Λ,
      ContDiff ℝ 1 (boxLeftDerivMatAmb l (W l) (axialWilsonActionAmb β Λ)) := fun l =>
    contDiff_boxLeftDerivMatAmb l (W l) hS3 (by norm_num)
  have hDla1 : ∀ (l : AxialLinkIdx Λ) (a : GellMannIndex N),
      ContDiff ℝ 1 (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) := fun l a =>
    contDiff_boxLeftDerivAmb l a hS3 (by norm_num)
  have hexpand :
      ∑ k : AxialLinkIdx Λ, boxLeftDerivMatAmb k (Z k)
        (fun V => ∑ l : AxialLinkIdx Λ, boxLeftDerivMatAmb l (W l) (axialWilsonActionAmb β Λ) V)
        (axialMatrixVal S) =
      ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        z k b * w l a *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [boxLeftDerivMatAmb_sum_mat k Finset.univ (fun b => z k b • gellMann N b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [boxLeftDerivMatAmb_smul_mat, boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
      (fun l => boxLeftDerivMatAmb l (W l) (axialWilsonActionAmb β Λ)) (fun l _ => hWl1 l),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hinner : boxLeftDerivMatAmb l (W l) (axialWilsonActionAmb β Λ) =
        fun V => ∑ a : GellMannIndex N, w l a * boxLeftDerivAmb l a (axialWilsonActionAmb β Λ) V := by
      funext V
      rw [boxLeftDerivMatAmb_sum_mat l Finset.univ (fun a => w l a • gellMann N a)]
      exact Finset.sum_congr rfl fun a _ => boxLeftDerivMatAmb_smul_mat l (w l a) (gellMann N a) _ V
    rw [hinner, boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
      (fun a V => w l a * boxLeftDerivAmb l a (axialWilsonActionAmb β Λ) V)
      (fun a _ => contDiff_const.mul (hDla1 l a)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [boxLeftDerivMatAmb_const_mul k (gellMann N b) (w l a) (hDla1 l a)]
    change z k b * (w l a * boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ))
      (axialMatrixVal S)) = _
    ring
  rw [← hexpand]
  exact heq_main

/-- **Sharp Weighted 2-Link Temporal Plaquette Bound (`(1 + cosh α) / (2 N)`)**:
    for `Z_A = e^{α t} V_A, W_A = e^{-α t} V_A, Z_B = e^{α (t+1)} V_B, W_B = e^{-α (t+1)} V_B`,
    the single temporal cross term carries exact factor `e^α + e^{-α} = 2 cosh α`. -/
lemma abs_weighted_tempPlaq_le {N : ℕ} (α : ℝ) (t : ℤ) (A B : SUN N)
    {VA VB : Matrix (Fin N) (Fin N) ℂ}
    (hVA : LoopEquations.IsInsuN VA) (hVB : LoopEquations.IsInsuN VB) :
    |-((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (tempPlaqBilinKernel A B
          (Real.exp (α * (t : ℝ)) • VA) (Real.exp (α * ((t + 1 : ℤ) : ℝ)) • VB)
          (Real.exp (-α * (t : ℝ)) • VA) (Real.exp (-α * ((t + 1 : ℤ) : ℝ)) • VB) *
          (A * B⁻¹).1)).re| ≤
      ((1 + Real.cosh α) / (2 * (N : ℝ))) * (g1NormSq VA + g1NormSq VB) := by
  let U : SUN N := A * B⁻¹
  let VB' := tempPlaqPT2 A B VB
  have hVB' : LoopEquations.IsInsuN VB' := isInsuN_neg (isInsuN_conj_sun U hVB)
  have hgVB' : g1NormSq VB' = g1NormSq VB := by
    rw [g1NormSq_eq_two_mul_frobNormSq hVB', g1NormSq_eq_two_mul_frobNormSq hVB]
    unfold VB' tempPlaqPT2
    rw [frobNormSq_neg, frobNormSq_conj_sun]
  have hpt_scale : ∀ c : ℝ, tempPlaqPT2 A B (c • VB) = c • VB' := fun c => by
    change -((A * B⁻¹).1 * (c • VB) * ((A * B⁻¹)⁻¹).1) = c • -((A * B⁻¹).1 * VB * ((A * B⁻¹)⁻¹).1)
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  have h1 : Real.exp (α * (t : ℝ)) * Real.exp (-α * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.exp (-α * ((t + 1 : ℤ) : ℝ)) * Real.exp (α * ((t + 1 : ℤ) : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  have h12 : Real.exp (α * ((t + 1 : ℤ) : ℝ)) * Real.exp (-α * (t : ℝ)) = Real.exp α := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h21 : Real.exp (-α * ((t + 1 : ℤ) : ℝ)) * Real.exp (α * (t : ℝ)) = Real.exp (-α) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hker :
      tempPlaqBilinKernel A B
        (Real.exp (α * (t : ℝ)) • VA) (Real.exp (α * ((t + 1 : ℤ) : ℝ)) • VB)
        (Real.exp (-α * (t : ℝ)) • VA) (Real.exp (-α * ((t + 1 : ℤ) : ℝ)) • VB) =
      VA * VA + VB' * VB' + (2 * Real.cosh α) • (VA * VB') := by
    unfold tempPlaqBilinKernel
    dsimp only
    rw [hpt_scale, hpt_scale]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, h2, h12, h21, one_smul]
    have hcosh : (Real.exp α) • (VA * VB') + (Real.exp (-α)) • (VA * VB') =
        (2 * Real.cosh α) • (VA * VB') := by
      rw [← add_smul, Real.cosh_eq]
      congr 1; ring
    rw [hcosh]
  rw [hker, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Complex.real_smul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul]
  have hbA : |(Matrix.trace (VA * VA * U.1)).re| ≤ (1 / 2 : ℝ) * g1NormSq VA := by
    have h := abs_re_trace_mul_mul_sun_le hVA hVA U
    exact h.trans_eq (by rw [mul_assoc, Real.mul_self_sqrt (g1NormSq_nonneg_of_isInsuN hVA)])
  have hbB : |(Matrix.trace (VB' * VB' * U.1)).re| ≤ (1 / 2 : ℝ) * g1NormSq VB := by
    have h := abs_re_trace_mul_mul_sun_le hVB' hVB' U
    exact h.trans_eq (by rw [mul_assoc, Real.mul_self_sqrt (g1NormSq_nonneg_of_isInsuN hVB'), hgVB'])
  have hbAB : |(Matrix.trace (VA * VB' * U.1)).re| ≤ (1 / 4 : ℝ) * (g1NormSq VA + g1NormSq VB) := by
    have h := abs_re_trace_mul_mul_sun_le hVA hVB' U
    rw [hgVB'] at h
    have ham : Real.sqrt (g1NormSq VA) * Real.sqrt (g1NormSq VB) ≤
        (1 / 2 : ℝ) * (g1NormSq VA + g1NormSq VB) := by
      nlinarith [sq_nonneg (Real.sqrt (g1NormSq VA) - Real.sqrt (g1NormSq VB)),
        Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hVA),
        Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hVB)]
    linarith
  have hcosh_nn : 0 ≤ 2 * Real.cosh α := by linarith [Real.cosh_pos α]
  have hcross : |2 * Real.cosh α * (Matrix.trace (VA * VB' * U.1)).re| ≤
      (Real.cosh α / 2) * (g1NormSq VA + g1NormSq VB) := by
    rw [abs_mul, abs_of_nonneg hcosh_nn]
    have h := mul_le_mul_of_nonneg_left hbAB hcosh_nn
    linarith
  have htri :
      |(Matrix.trace (VA * VA * U.1)).re + (Matrix.trace (VB' * VB' * U.1)).re +
        2 * Real.cosh α * (Matrix.trace (VA * VB' * U.1)).re| ≤
      ((1 + Real.cosh α) / 2) * (g1NormSq VA + g1NormSq VB) := by
    have h1' := abs_add_le
      ((Matrix.trace (VA * VA * U.1)).re + (Matrix.trace (VB' * VB' * U.1)).re)
      (2 * Real.cosh α * (Matrix.trace (VA * VB' * U.1)).re)
    have h2' := abs_add_le (Matrix.trace (VA * VA * U.1)).re (Matrix.trace (VB' * VB' * U.1)).re
    linarith
  have hN_nn : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
  rw [abs_mul, abs_neg, abs_of_nonneg hN_nn]
  refine (mul_le_mul_of_nonneg_left htri hN_nn).trans_eq ?_
  ring

/-- **Global Sharpened Weighted Temporal-Axial 4D Wilson Hessian Bound**:
    for every `β ≥ 0`, `α : ℝ`, and coefficient field `d : AxialLinkIdx Λ → GellMannIndex N → ℝ`:
    `|∑_{k,b,l,a} e^{2α t(k)} d_{k,b} d_{l,a} D_{k,b} D_{l,a} S_W^{ax}(S)|
      ≤ (β / N) (3 + 2 √7 + cosh α) ∑_{l,a} e^{2α t(l)} d_{l,a}²`. -/
theorem abs_weighted_axialWilsonHessian_le {N : ℕ} (Λ : SymmetricBox) {β : ℝ} (hβ : 0 ≤ β)
    (α : ℝ) (S : MultiSliceConfig N Λ) (d : AxialLinkIdx Λ → GellMannIndex N → ℝ) :
    |∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
      Real.exp (2 * α * (sliceTime Λ k.1 : ℝ)) * d k b * d l a *
        boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S)| ≤
    (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α) *
      ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        Real.exp (2 * α * (sliceTime Λ l.1 : ℝ)) * (d l a) ^ 2 := by
  let c : AxialLinkIdx Λ → GellMannIndex N → ℝ := fun l a =>
    Real.exp (α * (sliceTime Λ l.1 : ℝ)) * d l a
  let z : AxialLinkIdx Λ → GellMannIndex N → ℝ := fun k b =>
    Real.exp (α * (sliceTime Λ k.1 : ℝ)) * c k b
  let w : AxialLinkIdx Λ → GellMannIndex N → ℝ := fun l a =>
    Real.exp (-α * (sliceTime Λ l.1 : ℝ)) * c l a
  let V : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ := fun l =>
    ∑ a : GellMannIndex N, c l a • gellMann N a
  have hV : ∀ l, LoopEquations.IsInsuN (V l) := fun l =>
    isInsuN_sum_real_smul Finset.univ (c l) (gellMann N) (fun a _ => gellMann_isInsuN N a)
  have hzw : ∀ (k : AxialLinkIdx Λ) (b : GellMannIndex N) (l : AxialLinkIdx Λ) (a : GellMannIndex N),
      Real.exp (2 * α * (sliceTime Λ k.1 : ℝ)) * d k b * d l a = z k b * w l a := by
    intro k b l a
    have hk : Real.exp (α * (sliceTime Λ k.1 : ℝ)) * Real.exp (α * (sliceTime Λ k.1 : ℝ)) =
        Real.exp (2 * α * (sliceTime Λ k.1 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hl : Real.exp (-α * (sliceTime Λ l.1 : ℝ)) * Real.exp (α * (sliceTime Λ l.1 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp only [z, w, c]
    calc Real.exp (2 * α * (sliceTime Λ k.1 : ℝ)) * d k b * d l a
        = (Real.exp (α * (sliceTime Λ k.1 : ℝ)) * Real.exp (α * (sliceTime Λ k.1 : ℝ))) * d k b *
            ((Real.exp (-α * (sliceTime Λ l.1 : ℝ)) * Real.exp (α * (sliceTime Λ l.1 : ℝ))) * d l a) := by
          rw [hk, hl, one_mul]
      _ = _ := by ring
  have hlhs_eq :
      (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        Real.exp (2 * α * (sliceTime Λ k.1 : ℝ)) * d k b * d l a *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S)) =
      ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        z k b * w l a *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [hzw]
  rw [hlhs_eq, sum_boxLeftDerivAmb_axialWilsonActionAmb_eq β Λ S z w]
  have hZ_eq : ∀ l : AxialLinkIdx Λ,
      (∑ b : GellMannIndex N, z l b • gellMann N b) = Real.exp (α * (sliceTime Λ l.1 : ℝ)) • V l := by
    intro l; dsimp only [z, V]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => (smul_smul _ _ _).symm
  have hW_eq : ∀ l : AxialLinkIdx Λ,
      (∑ a : GellMannIndex N, w l a • gellMann N a) = Real.exp (-α * (sliceTime Λ l.1 : ℝ)) • V l := by
    intro l; dsimp only [w, V]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => (smul_smul _ _ _).symm
  simp_rw [hZ_eq, hW_eq]
  -- Bound spatial slices using `abs_sliceSpatial_hessian_le` (exact cancellation of `e^{±α t}`)
  have hsp_bound :
      |∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqBilinKernel (S k)
            (fun sl => Real.exp (α * (sliceTime Λ k : ℝ)) • V (k, sl))
            (fun sl => Real.exp (-α * (sliceTime Λ k : ℝ)) • V (k, sl)) p *
            (slicePlaqHol (S k) p).1)).re)| ≤
      ((2 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (V l) := by
    calc |∑ k : Fin (2 * Λ.Lt + 1), _|
        ≤ ∑ k : Fin (2 * Λ.Lt + 1), |∑ p ∈ slicePlaquettes Λ.Ls, _| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2 * Λ.Lt + 1),
            ((2 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ sl : sliceLinks Λ.Ls, g1NormSq (V (k, sl)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hker_eq : ∀ p ∈ slicePlaquettes Λ.Ls,
              slicePlaqBilinKernel (S k)
                (fun sl => Real.exp (α * (sliceTime Λ k : ℝ)) • V (k, sl))
                (fun sl => Real.exp (-α * (sliceTime Λ k : ℝ)) • V (k, sl)) p =
              slicePlaqHessKernel (S k) (fun sl => V (k, sl)) p := by
            intro p _
            have hinv : Real.exp (-α * (sliceTime Λ k : ℝ)) = (Real.exp (α * (sliceTime Λ k : ℝ)))⁻¹ := by
              rw [← Real.exp_neg]; congr 1; ring
            simp_rw [hinv]
            exact slicePlaqBilinKernel_const_scale (S k) (fun sl => V (k, sl)) (Real.exp_pos _).ne' p
          have hsum_eq :
              (∑ p ∈ slicePlaquettes Λ.Ls, (-((1 : ℝ) / (N : ℝ)) *
                (Matrix.trace (slicePlaqBilinKernel (S k)
                  (fun sl => Real.exp (α * (sliceTime Λ k : ℝ)) • V (k, sl))
                  (fun sl => Real.exp (-α * (sliceTime Λ k : ℝ)) • V (k, sl)) p *
                  (slicePlaqHol (S k) p).1)).re)) =
              ∑ p ∈ slicePlaquettes Λ.Ls, (-((1 : ℝ) / (N : ℝ)) *
                (Matrix.trace (slicePlaqHessKernel (S k) (fun sl => V (k, sl)) p *
                  (slicePlaqHol (S k) p).1)).re) :=
            Finset.sum_congr rfl fun p hp => by rw [hker_eq p hp]
          rw [hsum_eq]
          exact abs_sliceSpatial_hessian_le Λ.Ls (S k) (fun sl => V (k, sl)) (fun sl => hV (k, sl))
      _ = ((2 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (V l) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
  -- Bound temporal slabs using `abs_weighted_tempPlaq_le` (`(1 + cosh α) / N`)
  have htm_bound :
      |∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
            (Real.exp (α * (sliceTime Λ k.castSucc : ℝ)) • V (k.castSucc, sl))
            (Real.exp (α * (sliceTime Λ k.succ : ℝ)) • V (k.succ, sl))
            (Real.exp (-α * (sliceTime Λ k.castSucc : ℝ)) • V (k.castSucc, sl))
            (Real.exp (-α * (sliceTime Λ k.succ : ℝ)) • V (k.succ, sl)) *
            (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re)| ≤
      ((1 + Real.cosh α) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (V l) := by
    have hslab : ∀ (k : Fin (2 * Λ.Lt)) (sl : sliceLinks Λ.Ls),
        |-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
            (Real.exp (α * (sliceTime Λ k.castSucc : ℝ)) • V (k.castSucc, sl))
            (Real.exp (α * (sliceTime Λ k.succ : ℝ)) • V (k.succ, sl))
            (Real.exp (-α * (sliceTime Λ k.castSucc : ℝ)) • V (k.castSucc, sl))
            (Real.exp (-α * (sliceTime Λ k.succ : ℝ)) • V (k.succ, sl)) *
            (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re| ≤
        ((1 + Real.cosh α) / (2 * (N : ℝ))) *
          (g1NormSq (V (k.castSucc, sl)) + g1NormSq (V (k.succ, sl))) := by
      intro k sl
      rw [sliceTime_succ Λ k]
      exact abs_weighted_tempPlaq_le α (sliceTime Λ k.castSucc)
        (S k.castSucc sl) (S k.succ sl) (hV (k.castSucc, sl)) (hV (k.succ, sl))
    have hcount :
        ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
          (g1NormSq (V (k.castSucc, sl)) + g1NormSq (V (k.succ, sl))) ≤
        2 * ∑ l : AxialLinkIdx Λ, g1NormSq (V l) := by
      have h1 : ∀ sl : sliceLinks Λ.Ls,
          ∑ k : Fin (2 * Λ.Lt), g1NormSq (V (k.castSucc, sl)) ≤
            ∑ j : Fin (2 * Λ.Lt + 1), g1NormSq (V (j, sl)) := fun sl => by
        rw [Fin.sum_univ_castSucc]
        linarith [g1NormSq_nonneg_of_isInsuN (hV (Fin.last (2 * Λ.Lt), sl))]
      have h2 : ∀ sl : sliceLinks Λ.Ls,
          ∑ k : Fin (2 * Λ.Lt), g1NormSq (V (k.succ, sl)) ≤
            ∑ j : Fin (2 * Λ.Lt + 1), g1NormSq (V (j, sl)) := fun sl => by
        rw [Fin.sum_univ_succ]
        linarith [g1NormSq_nonneg_of_isInsuN (hV (0, sl))]
      calc ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
              (g1NormSq (V (k.castSucc, sl)) + g1NormSq (V (k.succ, sl)))
          = (∑ sl : sliceLinks Λ.Ls, ∑ k : Fin (2 * Λ.Lt), g1NormSq (V (k.castSucc, sl))) +
            (∑ sl : sliceLinks Λ.Ls, ∑ k : Fin (2 * Λ.Lt), g1NormSq (V (k.succ, sl))) := by
            simp_rw [Finset.sum_add_distrib]
            exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
        _ ≤ (∑ sl : sliceLinks Λ.Ls, ∑ j : Fin (2 * Λ.Lt + 1), g1NormSq (V (j, sl))) +
            (∑ sl : sliceLinks Λ.Ls, ∑ j : Fin (2 * Λ.Lt + 1), g1NormSq (V (j, sl))) :=
            add_le_add (Finset.sum_le_sum fun sl _ => h1 sl) (Finset.sum_le_sum fun sl _ => h2 sl)
        _ = 2 * ∑ l : AxialLinkIdx Λ, g1NormSq (V l) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]; ring
    have hc_nn : (0 : ℝ) ≤ (1 + Real.cosh α) / (2 * (N : ℝ)) := by
      have := Real.cosh_pos α; positivity
    calc |∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls, _|
        ≤ ∑ k : Fin (2 * Λ.Lt), |∑ sl : sliceLinks Λ.Ls, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls, |-((1 : ℝ) / (N : ℝ)) * _| :=
          Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
            ((1 + Real.cosh α) / (2 * (N : ℝ))) *
              (g1NormSq (V (k.castSucc, sl)) + g1NormSq (V (k.succ, sl))) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun sl _ => hslab k sl
      _ = ((1 + Real.cosh α) / (2 * (N : ℝ))) *
            ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
              (g1NormSq (V (k.castSucc, sl)) + g1NormSq (V (k.succ, sl))) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ ((1 + Real.cosh α) / (2 * (N : ℝ))) * (2 * ∑ l : AxialLinkIdx Λ, g1NormSq (V l)) :=
          mul_le_mul_of_nonneg_left hcount hc_nn
      _ = ((1 + Real.cosh α) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (V l) := by ring
  have hnorm : ∑ l : AxialLinkIdx Λ, g1NormSq (V l) =
      ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        Real.exp (2 * α * (sliceTime Λ l.1 : ℝ)) * (d l a) ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [g1NormSq_sum_gellMann (c l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [c]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [abs_mul, abs_of_nonneg hβ]
  set Ssp := ∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
    (-((1 : ℝ) / (N : ℝ)) *
      (Matrix.trace (slicePlaqBilinKernel (S k)
        (fun sl => Real.exp (α * (sliceTime Λ k : ℝ)) • V (k, sl))
        (fun sl => Real.exp (-α * (sliceTime Λ k : ℝ)) • V (k, sl)) p *
        (slicePlaqHol (S k) p).1)).re)
  set Stm := ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
    (-((1 : ℝ) / (N : ℝ)) *
      (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
        (Real.exp (α * (sliceTime Λ k.castSucc : ℝ)) • V (k.castSucc, sl))
        (Real.exp (α * (sliceTime Λ k.succ : ℝ)) • V (k.succ, sl))
        (Real.exp (-α * (sliceTime Λ k.castSucc : ℝ)) • V (k.castSucc, sl))
        (Real.exp (-α * (sliceTime Λ k.succ : ℝ)) • V (k.succ, sl)) *
        (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re)
  have htri : |Ssp + Stm| ≤ |Ssp| + |Stm| := abs_add_le Ssp Stm
  have hsum_le : |Ssp| + |Stm| ≤
      ((3 + 2 * Real.sqrt 7 + Real.cosh α) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (V l) := by
    have hcomb :
        ((2 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (V l) +
        ((1 + Real.cosh α) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (V l) =
        ((3 + 2 * Real.sqrt 7 + Real.cosh α) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (V l) := by
      ring
    linarith [hsp_bound, htm_bound]
  calc β * |Ssp + Stm|
      ≤ β * (((3 + 2 * Real.sqrt 7 + Real.cosh α) / (N : ℝ)) *
          ∑ l : AxialLinkIdx Λ, g1NormSq (V l)) :=
        mul_le_mul_of_nonneg_left (htri.trans hsum_le) hβ
    _ = (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α) *
          ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
            Real.exp (2 * α * (sliceTime Λ l.1 : ℝ)) * (d l a) ^ 2 := by
        rw [hnorm]; ring

/-! ### Intrinsic Temporal-Axial Geodesic Hessian & Unweighted `(4 + 2√7) β / N` Bound -/

/-- Temporal-axial 4D Wilson action along the simultaneous spatial geodesic `t ↦ exp(t X_l) S_l`. -/
def axialWilsonActionAlongGeodesic {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) (X : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : ℝ :=
  β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
      (1 - ((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (slicePlaqBilinCurveMat (S k)
          (fun sl => X (k, sl)) (fun _ => 0) p t 0)).re)) +
    (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
      (1 - ((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (tempPlaqBilinCurveMat (S k.castSucc sl) (S k.succ sl)
          (X (k.castSucc, sl)) (X (k.succ, sl)) 0 0 t 0)).re)))

/-- **Riemannian Hessian quadratic form of the temporal-axial 4D Wilson action**:
    `Hess_{M_Λ^{ax}} S_W^{ax}(β, Λ; S)[X, X] = d²/dt²|_{t=0} S_W^{ax}(β, Λ; t ↦ exp(t X_l) S_l)`. -/
def axialWilsonHessian {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) (X : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  deriv (deriv (axialWilsonActionAlongGeodesic β Λ S X)) 0

/-- Along any `su(N)` tangent field `X`, `axialWilsonActionAlongGeodesic` equals the exact
    `axialWilsonAction` along `t ↦ expSU (X l) t * S l`. -/
theorem axialWilsonActionAlongGeodesic_eq_axialWilsonAction {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) (X : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (t : ℝ) :
    axialWilsonActionAlongGeodesic β Λ S X t =
      axialWilsonAction β Λ
        (fun k sl => LatticeSchwingerDyson.expSU (X (k, sl)) (hX (k, sl)) t * S k sl) := by
  have h1 := axialWilsonActionAmb_along_bilin_geodesic β Λ S X (fun _ => 0) hX (fun _ => isInsuN_zero) t 0
  have h0 : (fun l : AxialLinkIdx Λ =>
      NormedSpace.exp ((0 : ℝ) • (0 : Matrix (Fin N) (Fin N) ℂ)) *
        (NormedSpace.exp (t • X l) * (S l.1 l.2).1)) =
      axialMatrixVal (fun k sl => LatticeSchwingerDyson.expSU (X (k, sl)) (hX (k, sl)) t * S k sl) := by
    funext l; simp [axialMatrixVal, NormedSpace.exp_zero]
  rw [h0, axialWilsonActionAmb_axialMatrixVal] at h1
  exact h1.symm

/-- Exact second derivative of a 2-link temporal plaquette density along a geodesic. -/
lemma hasSecondDeriv_temporalPlaqDensity {N : ℕ} (Y1 Y2 U : Matrix (Fin N) (Fin N) ℂ) :
    ∃ g' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (NormedSpace.exp (s • Y1) * NormedSpace.exp (s • Y2) * U)).re)
        (g' t) t) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace ((Y1 * Y1 + Y2 * Y2 + (2 : ℂ) • (Y1 * Y2)) * U)).re) 0 := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  let E1 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Y1)
  let E2 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Y2)
  have hE1 : ∀ t, HasDerivAt E1 (E1 t * Y1) t := fun t => hasDerivAt_exp_smul_const (𝕂 := ℝ) Y1 t
  have hE2 : ∀ t, HasDerivAt E2 (E2 t * Y2) t := fun t => hasDerivAt_exp_smul_const (𝕂 := ℝ) Y2 t
  have hE1_2 : HasDerivAt (fun s => E1 s * Y1) (E1 0 * Y1 * Y1) 0 := (hE1 0).mul_const Y1
  have hE2_2 : HasDerivAt (fun s => E2 s * Y2) (E2 0 * Y2 * Y2) 0 := (hE2 0).mul_const Y2
  let P' : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => (E1 s * Y1 * E2 s + E1 s * (E2 s * Y2)) * U
  have hP1 : ∀ t, HasDerivAt (fun s => (E1 s * E2 s) * U) (P' t) t := fun t =>
    ((hE1 t).fun_mul (hE2 t)).mul_const U
  have hP2 : HasDerivAt P'
      (((E1 0 * Y1 * Y1 * E2 0 + E1 0 * Y1 * (E2 0 * Y2)) +
        (E1 0 * Y1 * (E2 0 * Y2) + E1 0 * (E2 0 * Y2 * Y2))) * U) 0 :=
    ((hE1_2.fun_mul (hE2 0)).fun_add ((hE1 0).fun_mul hE2_2)).mul_const U
  have hker :
      (E1 0 * Y1 * Y1 * E2 0 + E1 0 * Y1 * (E2 0 * Y2)) +
        (E1 0 * Y1 * (E2 0 * Y2) + E1 0 * (E2 0 * Y2 * Y2)) =
      Y1 * Y1 + Y2 * Y2 + (2 : ℂ) • (Y1 * Y2) := by
    simp only [E1, E2, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, two_smul]
    abel
  rw [hker] at hP2
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => -((1 : ℝ) / (N : ℝ)) * (Matrix.trace M).re
        map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]; ring
        map_smul' := fun c A => by
          simp only [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, RingHom.id_apply,
            smul_eq_mul]
          ring }
  refine ⟨fun s => L (P' s), fun t => ?_, L.hasFDerivAt.comp_hasDerivAt 0 hP2⟩
  have hstep := (hasDerivAt_const t (1 : ℝ)).fun_add (L.hasFDerivAt.comp_hasDerivAt t (hP1 t))
  change HasDerivAt (fun s : ℝ => (1 : ℝ) + L ((E1 s * E2 s) * U)) (0 + L (P' t)) t at hstep
  have hfun : (fun s : ℝ => (1 : ℝ) + L ((E1 s * E2 s) * U)) =
      fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (NormedSpace.exp (s • Y1) * NormedSpace.exp (s • Y2) * U)).re := by
    funext s; change 1 + (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace ((E1 s * E2 s) * U)).re) = _
    simp only [E1, E2]; ring
  rw [hfun, zero_add] at hstep; exact hstep

/-- Exact parallel-transported formula for `axialWilsonHessian β Λ S X`. -/
theorem axialWilsonHessian_eq_sum {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) (X : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ) :
    axialWilsonHessian β Λ S X =
      β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
          (-((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (slicePlaqHessKernel (S k) (fun sl => X (k, sl)) p *
              (slicePlaqHol (S k) p).1)).re)) +
        (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
          (-((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
              (X (k.castSucc, sl)) (X (k.succ, sl))
              (X (k.castSucc, sl)) (X (k.succ, sl)) *
              (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re))) := by
  have hsp : ∀ (k : Fin (2 * Λ.Lt + 1))
      (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }), ∃ g' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqBilinCurveMat (S k) (fun sl => X (k, sl)) (fun _ => 0) p s 0)).re)
        (g' t) t) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqHessKernel (S k) (fun sl => X (k, sl)) p *
            (slicePlaqHol (S k) p).1)).re) 0 := by
    intro k p
    obtain ⟨g', hg1, hg2⟩ := hasSecondDeriv_plaquetteDensity (N := N)
      (slicePlaqPT1 (S k) (fun sl => X (k, sl)) p)
      (slicePlaqPT2 (S k) (fun sl => X (k, sl)) p)
      (slicePlaqPT3 (S k) (fun sl => X (k, sl)) p)
      (slicePlaqPT4 (S k) (fun sl => X (k, sl)) p)
      (slicePlaqHol (S k) p).1
    refine ⟨g', fun t => ?_, hg2⟩
    have heq : (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (slicePlaqBilinCurveMat (S k) (fun sl => X (k, sl)) (fun _ => 0) p s 0)).re) =
        fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (NormedSpace.exp (s • slicePlaqPT1 (S k) (fun sl => X (k, sl)) p) *
            NormedSpace.exp (s • slicePlaqPT2 (S k) (fun sl => X (k, sl)) p) *
            NormedSpace.exp (s • slicePlaqPT3 (S k) (fun sl => X (k, sl)) p) *
            NormedSpace.exp (s • slicePlaqPT4 (S k) (fun sl => X (k, sl)) p) *
            (slicePlaqHol (S k) p).1)).re := by
      funext s
      rw [slicePlaqBilinCurveMat_eq_exp_pt]
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
    rw [heq]; exact hg1 t
  have htm : ∀ (k : Fin (2 * Λ.Lt)) (sl : sliceLinks Λ.Ls), ∃ h' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (tempPlaqBilinCurveMat (S k.castSucc sl) (S k.succ sl)
            (X (k.castSucc, sl)) (X (k.succ, sl)) 0 0 s 0)).re)
        (h' t) t) ∧
      HasDerivAt h'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
            (X (k.castSucc, sl)) (X (k.succ, sl))
            (X (k.castSucc, sl)) (X (k.succ, sl)) *
            (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re) 0 := by
    intro k sl
    obtain ⟨h', hh1, hh2⟩ := hasSecondDeriv_temporalPlaqDensity (N := N)
      (X (k.castSucc, sl)) (tempPlaqPT2 (S k.castSucc sl) (S k.succ sl) (X (k.succ, sl)))
      (S k.castSucc sl * (S k.succ sl)⁻¹).1
    refine ⟨h', fun t => ?_, ?_⟩
    · have heq : (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (tempPlaqBilinCurveMat (S k.castSucc sl) (S k.succ sl)
            (X (k.castSucc, sl)) (X (k.succ, sl)) 0 0 s 0)).re) =
          fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (NormedSpace.exp (s • X (k.castSucc, sl)) *
              NormedSpace.exp (s • tempPlaqPT2 (S k.castSucc sl) (S k.succ sl) (X (k.succ, sl))) *
              (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re := by
        funext s
        rw [tempPlaqBilinCurveMat_eq_exp_pt]
        simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
      rw [heq]; exact hh1 t
    · have hker :
          X (k.castSucc, sl) * X (k.castSucc, sl) +
          tempPlaqPT2 (S k.castSucc sl) (S k.succ sl) (X (k.succ, sl)) *
            tempPlaqPT2 (S k.castSucc sl) (S k.succ sl) (X (k.succ, sl)) +
          (2 : ℂ) • (X (k.castSucc, sl) *
            tempPlaqPT2 (S k.castSucc sl) (S k.succ sl) (X (k.succ, sl))) =
          tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
            (X (k.castSucc, sl)) (X (k.succ, sl))
            (X (k.castSucc, sl)) (X (k.succ, sl)) := by
        unfold tempPlaqBilinKernel; dsimp only; rw [two_smul]
      rw [hker] at hh2; exact hh2
  choose g' hg1 hg2 using hsp
  choose h' hh1 hh2 using htm
  have h1 : ∀ t : ℝ, HasDerivAt (axialWilsonActionAlongGeodesic β Λ S X)
      (β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls, g' k p t) +
            (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls, h' k sl t))) t := fun t =>
    ((HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun p _ => hg1 k p t).add
      (HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun sl _ => hh1 k sl t)).const_mul β
  have hderiv1 : deriv (axialWilsonActionAlongGeodesic β Λ S X) =
      fun t => β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls, g' k p t) +
        (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls, h' k sl t)) :=
    funext fun t => (h1 t).deriv
  have h2 : HasDerivAt
      (fun t => β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls, g' k p t) +
        (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls, h' k sl t)))
      (β * ((∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
          (-((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (slicePlaqHessKernel (S k) (fun sl => X (k, sl)) p *
              (slicePlaqHol (S k) p).1)).re)) +
        (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
          (-((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
              (X (k.castSucc, sl)) (X (k.succ, sl))
              (X (k.castSucc, sl)) (X (k.succ, sl)) *
              (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re)))) 0 :=
    ((HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun p _ => hg2 k p).fun_add
      (HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun sl _ => hh2 k sl)).const_mul β
  unfold axialWilsonHessian
  rw [hderiv1]
  exact h2.deriv

/-- **Main Sharpened Temporal-Axial 4D Wilson Hessian Bound (`(4 + 2√7) β / N`)**:
    unconditionally valid for every `N`, `Λ : SymmetricBox`, `β ≥ 0`, `S`, and `su(N)` tangent `X`. -/
theorem abs_axialWilsonHessian_le {N : ℕ} (Λ : SymmetricBox) {β : ℝ} (hβ : 0 ≤ β)
    (S : MultiSliceConfig N Λ) (X : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) :
    |axialWilsonHessian β Λ S X| ≤
      ((4 + 2 * Real.sqrt 7) * β / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) := by
  rw [axialWilsonHessian_eq_sum, abs_mul, abs_of_nonneg hβ]
  have hsp :
      |∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (slicePlaqHessKernel (S k) (fun sl => X (k, sl)) p *
            (slicePlaqHol (S k) p).1)).re)| ≤
      ((2 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) := by
    calc |∑ k : Fin (2 * Λ.Lt + 1), _|
        ≤ ∑ k : Fin (2 * Λ.Lt + 1), |∑ p ∈ slicePlaquettes Λ.Ls, _| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2 * Λ.Lt + 1),
            ((2 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ sl : sliceLinks Λ.Ls, g1NormSq (X (k, sl)) :=
          Finset.sum_le_sum fun k _ =>
            abs_sliceSpatial_hessian_le Λ.Ls (S k) (fun sl => X (k, sl)) (fun sl => hX (k, sl))
      _ = ((2 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have htm :
      |∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
            (X (k.castSucc, sl)) (X (k.succ, sl))
            (X (k.castSucc, sl)) (X (k.succ, sl)) *
            (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re)| ≤
      (2 / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) := by
    have hslab : ∀ (k : Fin (2 * Λ.Lt)) (sl : sliceLinks Λ.Ls),
        |-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
            (X (k.castSucc, sl)) (X (k.succ, sl))
            (X (k.castSucc, sl)) (X (k.succ, sl)) *
            (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re| ≤
        (1 / (N : ℝ)) * (g1NormSq (X (k.castSucc, sl)) + g1NormSq (X (k.succ, sl))) := by
      intro k sl
      have h0 := abs_weighted_tempPlaq_le 0 0 (S k.castSucc sl) (S k.succ sl)
        (hX (k.castSucc, sl)) (hX (k.succ, sl))
      simp only [zero_mul, neg_zero, Real.exp_zero, one_smul, Real.cosh_zero] at h0
      have hrew : (1 + (1 : ℝ)) / (2 * (N : ℝ)) = 1 / (N : ℝ) := by ring
      rw [hrew] at h0
      exact h0
    have hcount :
        ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
          (g1NormSq (X (k.castSucc, sl)) + g1NormSq (X (k.succ, sl))) ≤
        2 * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) := by
      have h1 : ∀ sl : sliceLinks Λ.Ls,
          ∑ k : Fin (2 * Λ.Lt), g1NormSq (X (k.castSucc, sl)) ≤
            ∑ j : Fin (2 * Λ.Lt + 1), g1NormSq (X (j, sl)) := fun sl => by
        rw [Fin.sum_univ_castSucc]
        linarith [g1NormSq_nonneg_of_isInsuN (hX (Fin.last (2 * Λ.Lt), sl))]
      have h2 : ∀ sl : sliceLinks Λ.Ls,
          ∑ k : Fin (2 * Λ.Lt), g1NormSq (X (k.succ, sl)) ≤
            ∑ j : Fin (2 * Λ.Lt + 1), g1NormSq (X (j, sl)) := fun sl => by
        rw [Fin.sum_univ_succ]
        linarith [g1NormSq_nonneg_of_isInsuN (hX (0, sl))]
      calc ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
              (g1NormSq (X (k.castSucc, sl)) + g1NormSq (X (k.succ, sl)))
          = (∑ sl : sliceLinks Λ.Ls, ∑ k : Fin (2 * Λ.Lt), g1NormSq (X (k.castSucc, sl))) +
            (∑ sl : sliceLinks Λ.Ls, ∑ k : Fin (2 * Λ.Lt), g1NormSq (X (k.succ, sl))) := by
            simp_rw [Finset.sum_add_distrib]
            exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
        _ ≤ (∑ sl : sliceLinks Λ.Ls, ∑ j : Fin (2 * Λ.Lt + 1), g1NormSq (X (j, sl))) +
            (∑ sl : sliceLinks Λ.Ls, ∑ j : Fin (2 * Λ.Lt + 1), g1NormSq (X (j, sl))) :=
            add_le_add (Finset.sum_le_sum fun sl _ => h1 sl) (Finset.sum_le_sum fun sl _ => h2 sl)
        _ = 2 * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]; ring
    have hc_nn : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
    calc |∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls, _|
        ≤ ∑ k : Fin (2 * Λ.Lt), |∑ sl : sliceLinks Λ.Ls, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls, |-((1 : ℝ) / (N : ℝ)) * _| :=
          Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
            (1 / (N : ℝ)) * (g1NormSq (X (k.castSucc, sl)) + g1NormSq (X (k.succ, sl))) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun sl _ => hslab k sl
      _ = (1 / (N : ℝ)) * ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
            (g1NormSq (X (k.castSucc, sl)) + g1NormSq (X (k.succ, sl))) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (1 / (N : ℝ)) * (2 * ∑ l : AxialLinkIdx Λ, g1NormSq (X l)) :=
          mul_le_mul_of_nonneg_left hcount hc_nn
      _ = (2 / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) := by ring
  set Ssp := ∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
    (-((1 : ℝ) / (N : ℝ)) *
      (Matrix.trace (slicePlaqHessKernel (S k) (fun sl => X (k, sl)) p *
        (slicePlaqHol (S k) p).1)).re)
  set Stm := ∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
    (-((1 : ℝ) / (N : ℝ)) *
      (Matrix.trace (tempPlaqBilinKernel (S k.castSucc sl) (S k.succ sl)
        (X (k.castSucc, sl)) (X (k.succ, sl))
        (X (k.castSucc, sl)) (X (k.succ, sl)) *
        (S k.castSucc sl * (S k.succ sl)⁻¹).1)).re)
  have htri : |Ssp + Stm| ≤ |Ssp| + |Stm| := abs_add_le Ssp Stm
  have hsum : |Ssp| + |Stm| ≤
      ((4 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) := by
    have hcomb :
        ((2 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) +
        (2 / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) =
        ((4 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) := by ring
    linarith [hsp, htm]
  calc β * |Ssp + Stm|
      ≤ β * (((4 + 2 * Real.sqrt 7) / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l)) :=
        mul_le_mul_of_nonneg_left (htri.trans hsum) hβ
    _ = ((4 + 2 * Real.sqrt 7) * β / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l) := by ring

/-! ## 5. Temporal-Axial Bakry–Émery Positivity, Gibbs Lichnerowicz & Unconditional Poincaré -/

/-- **Volume-Uniform Pointwise Temporal-Axial Bakry–Émery Curvature Bound**:
    `((N / 4) - (4 + 2 √7) β / N) * axialGamma N Λ F S ≤ axialWilsonGamma2 β Λ F S`,
    strictly positive for all `0 ≤ β < N² / (4 * (4 + 2 √7)) ≈ N² / 37.17`! -/
theorem axialWilsonGamma2_ge_bakry_emery {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {β : ℝ} (hβ : 0 ≤ β) {F : MultiSliceConfig N Λ → ℝ} (hF : IsAxialC3 N Λ F)
    (S : MultiSliceConfig N Λ) :
    ((N : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / (N : ℝ)) * axialGamma N Λ F S ≤
      axialWilsonGamma2 β Λ F S := by
  rcases hF with ⟨F_amb, hF3, hExtF⟩
  have hS3 : ContDiff ℝ 3 (axialWilsonActionAmb (N := N) β Λ) := contDiff_axialWilsonActionAmb β Λ 3
  rw [axialWilsonGamma2_eq_amb β hF3 hExtF S,
    axialGamma_eq_amb (hF3.of_le (by norm_num)) hExtF S,
    gamma2DriftAmb_eq_add_hessian hS3 hF3 (axialMatrixVal S)]
  have hricci := boxGamma2Amb_ge_ricci (by omega) hF3 (axialMatrixVal S)
  have hhess0 := abs_weighted_axialWilsonHessian_le Λ hβ 0 S
    (fun l a => boxLeftDerivAmb l a F_amb (axialMatrixVal S))
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, Real.cosh_zero] at hhess0
  have hgam :
      (∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        (boxLeftDerivAmb l a F_amb (axialMatrixVal S)) ^ 2) =
      boxGammaAmb F_amb (axialMatrixVal S) := by
    unfold boxGammaAmb boxGammaBilinAmb
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => sq _
  rw [hgam] at hhess0
  have hneg := (abs_le.mp hhess0).1
  have hcoeff : (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + 1) =
      (4 + 2 * Real.sqrt 7) * β / (N : ℝ) := by ring
  rw [hcoeff] at hneg
  linarith

/-- **Temporal-Axial Gibbs-Integrated Lichnerowicz Inequality** (`0 ≤ β < N² / (4 (4 + 2 √7))`). -/
theorem axial_gibbs_lichnerowicz_ineq {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {β : ℝ} (hβ : 0 ≤ β) {F : MultiSliceConfig N Λ → ℝ} (hF : IsAxialC3 N Λ F) :
    ((N : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / (N : ℝ)) *
      ∫ S : MultiSliceConfig N Λ, axialGamma N Λ F S ∂(axialWilsonMeasure N β Λ) ≤
    ∫ S : MultiSliceConfig N Λ, (axialWilsonLangevinOp β Λ F S) ^ 2 ∂(axialWilsonMeasure N β Λ) := by
  rw [integral_axialWilsonMeasure_eq, integral_axialWilsonMeasure_eq]
  have hZpos : 0 < axialWilsonPartitionFn N β Λ := axialWilsonPartitionFn_pos N β Λ
  have hZinv_nn : 0 ≤ (axialWilsonPartitionFn N β Λ)⁻¹ := inv_nonneg.mpr hZpos.le
  rcases hF with ⟨F_amb, hF3, hExtF⟩
  have hS3 : ContDiff ℝ 3 (axialWilsonActionAmb (N := N) β Λ) := contDiff_axialWilsonActionAmb β Λ 3
  have hw_cont : Continuous (axialWilsonWeight (N := N) β Λ) := continuous_axialWilsonWeight β Λ
  have hGam_cont : Continuous (axialGamma N Λ F) :=
    continuous_axial_of_amb (contDiff_boxGammaAmb hF3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous
      (fun S => axialGamma_eq_amb (hF3.of_le (by norm_num)) hExtF S)
  have hGam2_cont : Continuous (axialWilsonGamma2 β Λ F) := by
    have hGam2 : ContDiff ℝ 2 (boxGammaAmb F_amb) := contDiff_boxGammaAmb hF3 (by norm_num)
    have hLang1 : ContDiff ℝ 1 (langevinAmb (axialWilsonActionAmb β Λ) F_amb) :=
      contDiff_langevinAmb hS3 hF3 (by norm_num)
    have hc1 := (contDiff_langevinAmb (hS3.of_le (by norm_num)) hGam2
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
    have hc2 := (contDiff_boxGammaBilinAmb (hF3.of_le (by norm_num)) hLang1
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    exact continuous_axial_of_amb ((continuous_const.mul hc1).sub hc2)
      (fun S => axialWilsonGamma2_eq_amb β hF3 hExtF S)
  have hint_gam : Integrable (fun S =>
      ((N : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / (N : ℝ)) *
        (axialWilsonWeight β Λ S * axialGamma N Λ F S)) (multiSliceHaarMeasure N Λ) :=
    integrable_continuous_compact _ (continuous_const.mul (hw_cont.mul hGam_cont))
  have hint_gam2 : Integrable (fun S =>
      axialWilsonWeight β Λ S * axialWilsonGamma2 β Λ F S) (multiSliceHaarMeasure N Λ) :=
    integrable_continuous_compact _ (hw_cont.mul hGam2_cont)
  have hmono :
      ((N : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / (N : ℝ)) *
        ∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * axialGamma N Λ F S
          ∂(multiSliceHaarMeasure N Λ) ≤
      ∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * axialWilsonGamma2 β Λ F S
        ∂(multiSliceHaarMeasure N Λ) := by
    rw [← integral_const_mul]
    refine integral_mono hint_gam hint_gam2 fun S => ?_
    have hbe := axialWilsonGamma2_ge_bakry_emery hN Λ hβ ⟨F_amb, hF3, hExtF⟩ S
    have hmul := mul_le_mul_of_nonneg_left hbe (axialWilsonWeight_nonneg β Λ S)
    linarith
  rw [integral_axialWilsonWeight_mul_axialWilsonGamma2_eq β Λ ⟨F_amb, hF3, hExtF⟩] at hmono
  have hstep := mul_le_mul_of_nonneg_left hmono hZinv_nn
  linarith

/-- Integral Cauchy–Schwarz inequality for continuous nonnegative observables against
    `axialWilsonWeight β Λ S dμ_Haar`. -/
lemma integral_axialWilsonWeight_mul_sqrt_le {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {f g : MultiSliceConfig N Λ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_nn : ∀ S, 0 ≤ f S) (hg_nn : ∀ S, 0 ≤ g S) :
    ∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * (Real.sqrt (f S) * Real.sqrt (g S))
      ∂(multiSliceHaarMeasure N Λ) ≤
    Real.sqrt (∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * f S
      ∂(multiSliceHaarMeasure N Λ)) *
    Real.sqrt (∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * g S
      ∂(multiSliceHaarMeasure N Λ)) := by
  have hw_cont : Continuous (axialWilsonWeight (N := N) β Λ) := continuous_axialWilsonWeight β Λ
  have hint_f : Integrable (fun S => axialWilsonWeight β Λ S * f S) (multiSliceHaarMeasure N Λ) :=
    integrable_continuous_compact _ (hw_cont.mul hf)
  have hint_g : Integrable (fun S => axialWilsonWeight β Λ S * g S) (multiSliceHaarMeasure N Λ) :=
    integrable_continuous_compact _ (hw_cont.mul hg)
  have hint_fg : Integrable (fun S => axialWilsonWeight β Λ S * (Real.sqrt (f S) * Real.sqrt (g S)))
      (multiSliceHaarMeasure N Λ) :=
    integrable_continuous_compact _
      (hw_cont.mul ((Real.continuous_sqrt.comp hf).mul (Real.continuous_sqrt.comp hg)))
  have ha : 0 ≤ ∫ S, axialWilsonWeight β Λ S * f S ∂(multiSliceHaarMeasure N Λ) :=
    integral_nonneg fun S => mul_nonneg (Real.exp_pos _).le (hf_nn S)
  have hc : 0 ≤ ∫ S, axialWilsonWeight β Λ S * g S ∂(multiSliceHaarMeasure N Λ) :=
    integral_nonneg fun S => mul_nonneg (Real.exp_pos _).le (hg_nn S)
  refine le_sqrt_mul_sqrt_of_quadratic_nonneg ha hc fun t => ?_
  have hint_nn : 0 ≤ ∫ S, axialWilsonWeight β Λ S * (t * Real.sqrt (f S) - Real.sqrt (g S)) ^ 2
      ∂(multiSliceHaarMeasure N Λ) :=
    integral_nonneg fun S => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hexpand : (fun S : MultiSliceConfig N Λ =>
      axialWilsonWeight β Λ S * (t * Real.sqrt (f S) - Real.sqrt (g S)) ^ 2) =
      fun S => (t ^ 2 * (axialWilsonWeight β Λ S * f S) -
        (2 * t) * (axialWilsonWeight β Λ S * (Real.sqrt (f S) * Real.sqrt (g S)))) +
        axialWilsonWeight β Λ S * g S := by
    funext S
    have hsf : (Real.sqrt (f S)) ^ 2 = f S := Real.sq_sqrt (hf_nn S)
    have hsg : (Real.sqrt (g S)) ^ 2 = g S := Real.sq_sqrt (hg_nn S)
    have hsq : (t * Real.sqrt (f S) - Real.sqrt (g S)) ^ 2 =
        t ^ 2 * f S - 2 * t * (Real.sqrt (f S) * Real.sqrt (g S)) + g S := by
      rw [sub_sq, mul_pow, hsf, hsg]; ring
    rw [hsq]; ring
  have h1 : Integrable (fun S => t ^ 2 * (axialWilsonWeight β Λ S * f S)) (multiSliceHaarMeasure N Λ) :=
    hint_f.const_mul (t ^ 2)
  have h2 : Integrable (fun S => (2 * t) * (axialWilsonWeight β Λ S * (Real.sqrt (f S) * Real.sqrt (g S))))
      (multiSliceHaarMeasure N Λ) := hint_fg.const_mul (2 * t)
  have h12 : Integrable (fun S => t ^ 2 * (axialWilsonWeight β Λ S * f S) -
      (2 * t) * (axialWilsonWeight β Λ S * (Real.sqrt (f S) * Real.sqrt (g S))))
      (multiSliceHaarMeasure N Λ) := h1.sub h2
  rw [hexpand, integral_add h12 hint_g, integral_sub h1 h2,
    integral_const_mul, integral_const_mul] at hint_nn
  linarith

lemma axialGamma_nonneg {N : ℕ} (Λ : SymmetricBox) (F : MultiSliceConfig N Λ → ℝ)
    (S : MultiSliceConfig N Λ) : 0 ≤ axialGamma N Λ F S := by
  unfold axialGamma axialGammaBilin
  exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _

lemma abs_axialGammaBilin_le_sqrt {N : ℕ} (Λ : SymmetricBox) (F G : MultiSliceConfig N Λ → ℝ)
    (S : MultiSliceConfig N Λ) :
    |axialGammaBilin N Λ F G S| ≤
      Real.sqrt (axialGamma N Λ F S) * Real.sqrt (axialGamma N Λ G S) := by
  let I := Finset.univ (α := AxialLinkIdx Λ × GellMannIndex N)
  have hsum : axialGammaBilin N Λ F G S =
      ∑ p ∈ I, axialDeriv Λ p.1 p.2 F S * axialDeriv Λ p.1 p.2 G S := by
    unfold axialGammaBilin; rw [← Fintype.sum_prod_type']
  have hF : ∑ p ∈ I, (axialDeriv Λ p.1 p.2 F S) ^ 2 = axialGamma N Λ F S := by
    unfold axialGamma axialGammaBilin; rw [← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun p _ => sq _
  have hG : ∑ p ∈ I, (axialDeriv Λ p.1 p.2 G S) ^ 2 = axialGamma N Λ G S := by
    unfold axialGamma axialGammaBilin; rw [← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun p _ => sq _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
    (fun p => axialDeriv Λ p.1 p.2 F S) (fun p => axialDeriv Λ p.1 p.2 G S)
  rw [← hsum, hF, hG] at hcs
  rw [← Real.sqrt_mul (axialGamma_nonneg Λ F S), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- **Unconditional Volume-Uniform Temporal-Axial Poincaré Spectral Gap on the Langevin Range**
    (`0 ≤ β < N² / (4 * (4 + 2 √7))`, zero Poisson existence hypothesis!). -/
theorem axial_poincare_langevin_image {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) (hβ_lt : β < (N : ℝ) ^ 2 / (4 * (4 + 2 * Real.sqrt 7)))
    {u : MultiSliceConfig N Λ → ℝ} (hu : IsAxialC3 N Λ u) :
    (∫ S : MultiSliceConfig N Λ, axialWilsonLangevinOp β Λ u S ∂(axialWilsonMeasure N β Λ) = 0) ∧
    axialWilsonVar N β Λ (axialWilsonLangevinOp β Λ u) ≤
      ((N : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / (N : ℝ))⁻¹ *
        ∫ S : MultiSliceConfig N Λ,
          axialGamma N Λ (axialWilsonLangevinOp β Λ u) S ∂(axialWilsonMeasure N β Λ) := by
  set κ := (N : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcpos : (0 : ℝ) < 4 * (4 + 2 * Real.sqrt 7) := by
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < 7 by norm_num); positivity
  have hκ_pos : 0 < κ := by
    have hmul := mul_lt_mul_of_pos_right hβ_lt hcpos
    rw [div_mul_cancel₀ _ hcpos.ne'] at hmul
    have hdiv : (4 + 2 * Real.sqrt 7) * β / (N : ℝ) < (N : ℝ) / 4 := by
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    exact sub_pos.mpr hdiv
  rcases hu with ⟨u_amb, hu3, hExtu⟩
  have hS3 : ContDiff ℝ 3 (axialWilsonActionAmb (N := N) β Λ) := contDiff_axialWilsonActionAmb β Λ 3
  have hu2 : ContDiff ℝ 2 u_amb := hu3.of_le (by norm_num)
  have hLu1 : ContDiff ℝ 1 (langevinAmb (axialWilsonActionAmb β Λ) u_amb) :=
    contDiff_langevinAmb hS3 hu3 (by norm_num)
  have hExtLu : ∀ S, axialWilsonLangevinOp β Λ u S =
      langevinAmb (axialWilsonActionAmb β Λ) u_amb (axialMatrixVal S) :=
    fun S => axialWilsonLangevinOp_eq_amb β hu2 hExtu S
  -- Step 1: Mean of `L u` is `0` by Gibbs IBP with `H = 1`
  have hmean0 : ∫ S, axialWilsonLangevinOp β Λ u S ∂(axialWilsonMeasure N β Λ) = 0 := by
    rw [integral_axialWilsonMeasure_eq]
    have hibp := integral_axialWilsonWeight_mul_axialGammaBilin β Λ (H := fun _ => (1 : ℝ)) (G := u)
      (H_amb := fun _ => (1 : ℝ)) (G_amb := u_amb) contDiff_const hu2 (fun _ => rfl) hExtu
    have hzero : ∀ S, axialGammaBilin N Λ (fun _ => (1 : ℝ)) u S = 0 := by
      intro S; unfold axialGammaBilin
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun a _ => ?_
      have hd0 : axialDeriv Λ l a (fun _ => (1 : ℝ)) S = 0 := by unfold axialDeriv; simp
      rw [hd0, zero_mul]
    simp_rw [hzero, mul_zero, integral_zero, one_mul] at hibp
    have hint0 : ∫ S, axialWilsonWeight β Λ S * axialWilsonLangevinOp β Λ u S
        ∂(multiSliceHaarMeasure N Λ) = 0 := by linarith
    rw [hint0, mul_zero]
  refine ⟨hmean0, ?_⟩
  -- Step 2: `Var(L u) = ∫ (L u)² = -∫ Γ(L u, u) ≤ √(∫ Γ(L u)) √(∫ Γ(u))`
  set Lu := axialWilsonLangevinOp β Λ u
  have hvar_eq : axialWilsonVar N β Λ Lu =
      ∫ S, (Lu S) ^ 2 ∂(axialWilsonMeasure N β Λ) := by
    unfold axialWilsonVar; simp only [hmean0, sub_zero]
  have hZpos : 0 < axialWilsonPartitionFn N β Λ := axialWilsonPartitionFn_pos N β Λ
  have hZinv_nn : 0 ≤ (axialWilsonPartitionFn N β Λ)⁻¹ := inv_nonneg.mpr hZpos.le
  have hw_cont : Continuous (axialWilsonWeight (N := N) β Λ) := continuous_axialWilsonWeight β Λ
  have hGamLu_cont : Continuous (axialGamma N Λ Lu) :=
    continuous_axial_of_amb (contDiff_boxGammaAmb hLu1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialGamma_eq_amb hLu1 hExtLu S)
  have hGamu_cont : Continuous (axialGamma N Λ u) :=
    continuous_axial_of_amb (contDiff_boxGammaAmb (hu3.of_le (by norm_num))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialGamma_eq_amb (hu3.of_le (by norm_num)) hExtu S)
  have hBil_cont : Continuous (axialGammaBilin N Λ Lu u) :=
    continuous_axial_of_amb (contDiff_boxGammaBilinAmb hLu1 (hu3.of_le (by norm_num))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialGammaBilin_eq_amb hLu1 (hu3.of_le (by norm_num)) hExtLu hExtu S)
  have hsq_eq_ibp :
      ∫ S, axialWilsonWeight β Λ S * (Lu S) ^ 2 ∂(multiSliceHaarMeasure N Λ) =
      -∫ S, axialWilsonWeight β Λ S * axialGammaBilin N Λ Lu u S ∂(multiSliceHaarMeasure N Λ) := by
    have hibp := integral_axialWilsonWeight_mul_axialGammaBilin β Λ hLu1 hu2 hExtLu hExtu
    have hsq : ∀ S, axialWilsonWeight β Λ S * (Lu S * axialWilsonLangevinOp β Λ u S) =
        axialWilsonWeight β Λ S * (Lu S) ^ 2 := fun S => by rw [sq]
    simp_rw [hsq] at hibp
    linarith
  have hvar_nn : 0 ≤ axialWilsonVar N β Λ Lu := by
    rw [hvar_eq, integral_axialWilsonMeasure_eq]
    exact mul_nonneg hZinv_nn (integral_nonneg fun S => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hELu_nn : 0 ≤ ∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ) := by
    rw [integral_axialWilsonMeasure_eq]
    exact mul_nonneg hZinv_nn
      (integral_nonneg fun S => mul_nonneg (Real.exp_pos _).le (axialGamma_nonneg Λ Lu S))
  have hEu_nn : 0 ≤ ∫ S, axialGamma N Λ u S ∂(axialWilsonMeasure N β Λ) := by
    rw [integral_axialWilsonMeasure_eq]
    exact mul_nonneg hZinv_nn
      (integral_nonneg fun S => mul_nonneg (Real.exp_pos _).le (axialGamma_nonneg Λ u S))
  have hcs_var : (axialWilsonVar N β Λ Lu) ^ 2 ≤
      (∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ)) *
      (∫ S, axialGamma N Λ u S ∂(axialWilsonMeasure N β Λ)) := by
    have hint1 : Integrable (fun S => |axialWilsonWeight β Λ S * axialGammaBilin N Λ Lu u S|)
        (multiSliceHaarMeasure N Λ) :=
      integrable_continuous_compact _ (hw_cont.mul hBil_cont).abs
    have hint2 : Integrable (fun S => axialWilsonWeight β Λ S *
        (Real.sqrt (axialGamma N Λ Lu S) * Real.sqrt (axialGamma N Λ u S)))
        (multiSliceHaarMeasure N Λ) :=
      integrable_continuous_compact _
        (hw_cont.mul ((Real.continuous_sqrt.comp hGamLu_cont).mul (Real.continuous_sqrt.comp hGamu_cont)))
    have hle_raw :
        ∫ S, axialWilsonWeight β Λ S * (Lu S) ^ 2 ∂(multiSliceHaarMeasure N Λ) ≤
        Real.sqrt (∫ S, axialWilsonWeight β Λ S * axialGamma N Λ Lu S ∂(multiSliceHaarMeasure N Λ)) *
        Real.sqrt (∫ S, axialWilsonWeight β Λ S * axialGamma N Λ u S ∂(multiSliceHaarMeasure N Λ)) := by
      have h1 : ∫ S, axialWilsonWeight β Λ S * (Lu S) ^ 2 ∂(multiSliceHaarMeasure N Λ) ≤
          |∫ S, axialWilsonWeight β Λ S * axialGammaBilin N Λ Lu u S ∂(multiSliceHaarMeasure N Λ)| := by
        rw [hsq_eq_ibp, ← abs_neg]; exact le_abs_self _
      have h2 : |∫ S, axialWilsonWeight β Λ S * axialGammaBilin N Λ Lu u S ∂(multiSliceHaarMeasure N Λ)| ≤
          ∫ S, |axialWilsonWeight β Λ S * axialGammaBilin N Λ Lu u S| ∂(multiSliceHaarMeasure N Λ) :=
        abs_integral_le_integral_abs
      have h3 : ∫ S, |axialWilsonWeight β Λ S * axialGammaBilin N Λ Lu u S| ∂(multiSliceHaarMeasure N Λ) ≤
          ∫ S, axialWilsonWeight β Λ S * (Real.sqrt (axialGamma N Λ Lu S) * Real.sqrt (axialGamma N Λ u S))
            ∂(multiSliceHaarMeasure N Λ) := by
        refine integral_mono hint1 hint2 fun S => ?_
        rw [abs_mul, abs_of_nonneg (axialWilsonWeight_nonneg β Λ S)]
        exact mul_le_mul_of_nonneg_left (abs_axialGammaBilin_le_sqrt Λ Lu u S)
          (axialWilsonWeight_nonneg β Λ S)
      exact ((h1.trans h2).trans h3).trans
        (integral_axialWilsonWeight_mul_sqrt_le β Λ hGamLu_cont hGamu_cont
          (axialGamma_nonneg Λ Lu) (axialGamma_nonneg Λ u))
    have hvar_le_sqrt : axialWilsonVar N β Λ Lu ≤
        Real.sqrt (∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ)) *
        Real.sqrt (∫ S, axialGamma N Λ u S ∂(axialWilsonMeasure N β Λ)) := by
      rw [hvar_eq, integral_axialWilsonMeasure_eq, integral_axialWilsonMeasure_eq,
        integral_axialWilsonMeasure_eq, Real.sqrt_mul hZinv_nn, Real.sqrt_mul hZinv_nn]
      have hsqZ : Real.sqrt (axialWilsonPartitionFn N β Λ)⁻¹ *
          Real.sqrt (axialWilsonPartitionFn N β Λ)⁻¹ = (axialWilsonPartitionFn N β Λ)⁻¹ :=
        Real.mul_self_sqrt hZinv_nn
      calc (axialWilsonPartitionFn N β Λ)⁻¹ * ∫ S, axialWilsonWeight β Λ S * (Lu S) ^ 2
              ∂(multiSliceHaarMeasure N Λ)
          ≤ (axialWilsonPartitionFn N β Λ)⁻¹ *
              (Real.sqrt (∫ S, axialWilsonWeight β Λ S * axialGamma N Λ Lu S ∂(multiSliceHaarMeasure N Λ)) *
               Real.sqrt (∫ S, axialWilsonWeight β Λ S * axialGamma N Λ u S ∂(multiSliceHaarMeasure N Λ))) :=
            mul_le_mul_of_nonneg_left hle_raw hZinv_nn
        _ = (Real.sqrt (axialWilsonPartitionFn N β Λ)⁻¹ *
              Real.sqrt (axialWilsonPartitionFn N β Λ)⁻¹) *
              (Real.sqrt (∫ S, axialWilsonWeight β Λ S * axialGamma N Λ Lu S ∂(multiSliceHaarMeasure N Λ)) *
               Real.sqrt (∫ S, axialWilsonWeight β Λ S * axialGamma N Λ u S ∂(multiSliceHaarMeasure N Λ))) := by
            rw [hsqZ]
        _ = _ := by ring
    have hsq := mul_self_le_mul_self hvar_nn hvar_le_sqrt
    rw [← sq] at hsq
    calc (axialWilsonVar N β Λ Lu) ^ 2
        ≤ (Real.sqrt (∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ)) *
            Real.sqrt (∫ S, axialGamma N Λ u S ∂(axialWilsonMeasure N β Λ))) *
          (Real.sqrt (∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ)) *
            Real.sqrt (∫ S, axialGamma N Λ u S ∂(axialWilsonMeasure N β Λ))) := hsq
      _ = (Real.sqrt (∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ)) *
            Real.sqrt (∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ))) *
          (Real.sqrt (∫ S, axialGamma N Λ u S ∂(axialWilsonMeasure N β Λ)) *
            Real.sqrt (∫ S, axialGamma N Λ u S ∂(axialWilsonMeasure N β Λ))) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hELu_nn, Real.mul_self_sqrt hEu_nn]
  -- Step 3: Combine with `axial_gibbs_lichnerowicz_ineq` and divide by `Var(L u)`
  have hlich : κ * ∫ S, axialGamma N Λ u S ∂(axialWilsonMeasure N β Λ) ≤ axialWilsonVar N β Λ Lu := by
    rw [hvar_eq]
    exact axial_gibbs_lichnerowicz_ineq hN Λ hβ ⟨u_amb, hu3, hExtu⟩
  by_cases hv0 : axialWilsonVar N β Λ Lu = 0
  · rw [hv0]; exact mul_nonneg (inv_nonneg.mpr hκ_pos.le) hELu_nn
  · have hv_pos : 0 < axialWilsonVar N β Λ Lu := lt_of_le_of_ne hvar_nn (Ne.symm hv0)
    have hmul : κ * (axialWilsonVar N β Λ Lu) ^ 2 ≤
        (∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ)) * axialWilsonVar N β Λ Lu := by
      calc κ * (axialWilsonVar N β Λ Lu) ^ 2
          ≤ κ * ((∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ)) *
              (∫ S, axialGamma N Λ u S ∂(axialWilsonMeasure N β Λ))) :=
            mul_le_mul_of_nonneg_left hcs_var hκ_pos.le
        _ = (∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ)) *
              (κ * ∫ S, axialGamma N Λ u S ∂(axialWilsonMeasure N β Λ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlich hELu_nn
    have hstep : κ * axialWilsonVar N β Λ Lu ≤
        ∫ S, axialGamma N Λ Lu S ∂(axialWilsonMeasure N β Λ) := by nlinarith
    have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hκ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul] at hdiv
    exact hdiv

/-! ## 6. Sharpened Temporal-Axial Weighted Helffer–Sjöstrand Decay (`cosh α` Factor) -/

/-- Exponentially weighted gradient norm squared on `MultiSliceConfig N Λ`. -/
def axialWeightedGradSq {N : ℕ} (Λ : SymmetricBox) (α : ℝ)
    (u : MultiSliceConfig N Λ → ℝ) (S : MultiSliceConfig N Λ) : ℝ :=
  ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
    Real.exp (2 * α * (sliceTime Λ l.1 : ℝ)) * (axialDeriv Λ l a u S) ^ 2

/-- Exponentially weighted gradient inner product on `MultiSliceConfig N Λ`. -/
def axialWeightedGradBilin {N : ℕ} (Λ : SymmetricBox) (α : ℝ)
    (u F : MultiSliceConfig N Λ → ℝ) (S : MultiSliceConfig N Λ) : ℝ :=
  ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
    Real.exp (2 * α * (sliceTime Λ l.1 : ℝ)) * axialDeriv Λ l a u S * axialDeriv Λ l a F S

lemma axialWeightedGradSq_nonneg {N : ℕ} (Λ : SymmetricBox) (α : ℝ)
    (u : MultiSliceConfig N Λ → ℝ) (S : MultiSliceConfig N Λ) :
    0 ≤ axialWeightedGradSq Λ α u S := by
  unfold axialWeightedGradSq
  exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- **Sharpened Temporal-Axial Weighted Witten Laplacian Coercivity**:
    `((N / 4) - (β / N) (3 + 2 √7 + cosh α)) * ∫ w ‖e^{α t} ∇u‖² ≤ ∫ w ⟨e^{α t} ∇u, e^{α t} ∇F⟩`. -/
theorem axial_weighted_witten_coercivity {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) (α : ℝ) {F u : MultiSliceConfig N Λ → ℝ}
    (hF : IsAxialC1 N Λ F) (hu : IsAxialC3 N Λ u)
    (hPoisson : ∀ S : MultiSliceConfig N Λ,
      -axialWilsonLangevinOp β Λ u S = F S - ∫ V, F V ∂(axialWilsonMeasure N β Λ)) :
    ((N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α)) *
      ∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * axialWeightedGradSq Λ α u S
        ∂(multiSliceHaarMeasure N Λ) ≤
    ∫ S : MultiSliceConfig N Λ, axialWilsonWeight β Λ S * axialWeightedGradBilin Λ α u F S
      ∂(multiSliceHaarMeasure N Λ) := by
  rcases hF with ⟨F_amb, hF1, hExtF⟩
  rcases hu with ⟨u_amb, hu3, hExtu⟩
  have hS3 : ContDiff ℝ 3 (axialWilsonActionAmb (N := N) β Λ) := contDiff_axialWilsonActionAmb β Λ 3
  have hu1 : ContDiff ℝ 1 u_amb := hu3.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u_amb := hu3.of_le (by norm_num)
  have hLang1 : ContDiff ℝ 1 (langevinAmb (axialWilsonActionAmb β Λ) u_amb) :=
    contDiff_langevinAmb hS3 hu3 (by norm_num)
  have hw_cont : Continuous (axialWilsonWeight (N := N) β Λ) := continuous_axialWilsonWeight β Λ
  let ω : AxialLinkIdx Λ → ℝ := fun k => Real.exp (2 * α * (sliceTime Λ k.1 : ℝ))
  -- Differentiate `-L u = F - E[F]`
  have hDF_eq : ∀ (k : AxialLinkIdx Λ) (b : GellMannIndex N) (S : MultiSliceConfig N Λ),
      axialDeriv Λ k b F S =
        -boxLeftDerivAmb k b (langevinAmb (axialWilsonActionAmb β Λ) u_amb) (axialMatrixVal S) := by
    intro k b S
    set mF := ∫ V, F V ∂(axialWilsonMeasure N β Λ)
    have hfun : (fun V : MultiSliceConfig N Λ => F V - mF) = fun V => -axialWilsonLangevinOp β Λ u V :=
      funext fun V => (hPoisson V).symm
    have hd_lhs : axialDeriv Λ k b (fun V => F V - mF) S = axialDeriv Λ k b F S := by
      rw [axialDeriv_eq_amb k b (hF1.sub contDiff_const) (fun V => by rw [hExtF V]) S,
        axialDeriv_eq_amb k b hF1 hExtF S]
      unfold boxLeftDerivAmb
      rw [boxLeftDerivMatAmb_sub k (gellMann N b) hF1 contDiff_const (axialMatrixVal S)]
      have h0 : boxLeftDerivMatAmb k (gellMann N b) (fun _ => mF) (axialMatrixVal S) = 0 := by
        unfold boxLeftDerivMatAmb; simp
      rw [h0, sub_zero]
    have hd_rhs : axialDeriv Λ k b (fun V => -axialWilsonLangevinOp β Λ u V) S =
        -boxLeftDerivAmb k b (langevinAmb (axialWilsonActionAmb β Λ) u_amb) (axialMatrixVal S) := by
      have hExtNeg : ∀ V, -axialWilsonLangevinOp β Λ u V =
          -(langevinAmb (axialWilsonActionAmb β Λ) u_amb (axialMatrixVal V)) :=
        fun V => by rw [axialWilsonLangevinOp_eq_amb β hu2 hExtu V]
      rw [axialDeriv_eq_amb k b hLang1.neg hExtNeg S]
      unfold boxLeftDerivAmb boxLeftDerivMatAmb
      have hd := (hLang1.differentiable one_ne_zero (axialMatrixVal S)).hasFDerivAt.neg.fderiv
      change fderiv ℝ (-(langevinAmb (axialWilsonActionAmb β Λ) u_amb)) (axialMatrixVal S)
          (singleLinkLeftMulCLM k (gellMann N b) (axialMatrixVal S)) = _
      rw [hd]; rfl
    rw [← hd_lhs, hfun, hd_rhs]
  -- Pointwise weighted Witten identity at `axialMatrixVal S` (reusing `HelfferSjostrandDecay.weighted_witten_pointwise`!)
  have hpt : ∀ S : MultiSliceConfig N Λ,
      axialWeightedGradBilin Λ α u F S =
      (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
        ω k * (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S))) +
      (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        ω k * boxLeftDerivAmb k b u_amb (axialMatrixVal S) *
          boxLeftDerivAmb l a u_amb (axialMatrixVal S) *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S)) := by
    intro S
    have hwit := weighted_witten_pointwise ω hS3 hu3 (axialMatrixVal S)
    have hlhs : axialWeightedGradBilin Λ α u F S =
        ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * boxLeftDerivAmb k b u_amb (axialMatrixVal S) *
            (-boxLeftDerivAmb k b (langevinAmb (axialWilsonActionAmb β Λ) u_amb) (axialMatrixVal S)) := by
      unfold axialWeightedGradBilin
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
      rw [axialDeriv_eq_amb k b hu1 hExtu S, hDF_eq k b S]
    have ht1 : (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * boxLeftDerivAmb k b u_amb (axialMatrixVal S) *
            (-langevinAmb (axialWilsonActionAmb β Λ) (boxLeftDerivAmb k b u_amb) (axialMatrixVal S))) =
        ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S)) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
      have hDkb2 : ContDiff ℝ 2 (boxLeftDerivAmb k b u_amb) := contDiff_boxLeftDerivAmb k b hu3 (by norm_num)
      rw [axialDeriv_eq_amb k b hu1 hExtu S,
        axialWilsonLangevinOp_eq_amb β hDkb2 (fun V => axialDeriv_eq_amb k b hu1 hExtu V) S]
      ring
    rw [hlhs, hwit, ht1]
  have hT1_cont : ∀ (k : AxialLinkIdx Λ) (b : GellMannIndex N),
      Continuous (fun S : MultiSliceConfig N Λ =>
        axialWilsonWeight β Λ S *
          (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S))) := by
    intro k b
    have hDkb2 : ContDiff ℝ 2 (boxLeftDerivAmb k b u_amb) := contDiff_boxLeftDerivAmb k b hu3 (by norm_num)
    have h1 := continuous_axial_of_amb hDkb2.continuous (fun S => axialDeriv_eq_amb k b hu1 hExtu S)
    have h2 := continuous_axial_of_amb
      (contDiff_langevinAmb (hS3.of_le (by norm_num)) hDkb2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
      (fun S => axialWilsonLangevinOp_eq_amb β hDkb2 (fun V => axialDeriv_eq_amb k b hu1 hExtu V) S)
    exact hw_cont.mul (h1.mul h2.neg)
  have hT2_cont : Continuous (fun S : MultiSliceConfig N Λ =>
      axialWilsonWeight β Λ S *
        ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
          ω k * boxLeftDerivAmb k b u_amb (axialMatrixVal S) *
            boxLeftDerivAmb l a u_amb (axialMatrixVal S) *
            boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S)) := by
    refine hw_cont.mul (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ?_)
    have h1 := (contDiff_boxLeftDerivAmb k b hu3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous.comp
      continuous_axialMatrixVal
    have h2 := (contDiff_boxLeftDerivAmb l a hu3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous.comp
      continuous_axialMatrixVal
    have h3 := (contDiff_boxLeftDerivAmb k b (contDiff_boxLeftDerivAmb l a hS3
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.comp
      continuous_axialMatrixVal
    exact ((continuous_const.mul h1).mul h2).mul h3
  have hGamD_cont : ∀ (k : AxialLinkIdx Λ) (b : GellMannIndex N),
      Continuous (fun S : MultiSliceConfig N Λ =>
        axialWilsonWeight β Λ S * axialGamma N Λ (axialDeriv Λ k b u) S) := by
    intro k b
    have hDkb1 : ContDiff ℝ 1 (boxLeftDerivAmb k b u_amb) :=
      contDiff_boxLeftDerivAmb k b hu3 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)
    have hc := continuous_axial_of_amb (contDiff_boxGammaAmb hDkb1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialGamma_eq_amb hDkb1 (fun V => axialDeriv_eq_amb k b hu1 hExtu V) S)
    exact hw_cont.mul hc
  have hibp_kb : ∀ (k : AxialLinkIdx Λ) (b : GellMannIndex N),
      ∫ S, axialWilsonWeight β Λ S *
          (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S))
        ∂(multiSliceHaarMeasure N Λ) =
      ∫ S, axialWilsonWeight β Λ S * axialGamma N Λ (axialDeriv Λ k b u) S
        ∂(multiSliceHaarMeasure N Λ) := by
    intro k b
    have hDkb2 : ContDiff ℝ 2 (boxLeftDerivAmb k b u_amb) := contDiff_boxLeftDerivAmb k b hu3 (by norm_num)
    have hDkb1 : ContDiff ℝ 1 (boxLeftDerivAmb k b u_amb) := hDkb2.of_le (by norm_num)
    have hExt_kb : ∀ S, axialDeriv Λ k b u S = boxLeftDerivAmb k b u_amb (axialMatrixVal S) :=
      fun S => axialDeriv_eq_amb k b hu1 hExtu S
    have h := integral_axialWilsonWeight_mul_axialGammaBilin β Λ hDkb1 hDkb2 hExt_kb hExt_kb
    have hneg : (fun S => axialWilsonWeight β Λ S *
        (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S))) =
        fun S => -(axialWilsonWeight β Λ S *
          (axialDeriv Λ k b u S * axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S)) := by
      funext S; ring
    rw [hneg, integral_neg]; exact h.symm
  have hT1_int_eq :
      ∫ S, axialWilsonWeight β Λ S *
          (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
            ω k * (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S)))
        ∂(multiSliceHaarMeasure N Λ) =
      ∫ S, axialWilsonWeight β Λ S *
          (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
            ω k * axialGamma N Λ (axialDeriv Λ k b u) S)
        ∂(multiSliceHaarMeasure N Λ) := by
    have hrew1 : (fun S => axialWilsonWeight β Λ S *
        (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S)))) =
        fun S => ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * (axialWilsonWeight β Λ S *
            (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S))) := by
      funext S; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun b _ => by ring
    have hrew2 : (fun S => axialWilsonWeight β Λ S *
        (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * axialGamma N Λ (axialDeriv Λ k b u) S)) =
        fun S => ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * (axialWilsonWeight β Λ S * axialGamma N Λ (axialDeriv Λ k b u) S) := by
      funext S; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [hrew1, hrew2,
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ =>
        (integrable_continuous_compact _ (hT1_cont k b)).const_mul (ω k),
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ =>
        (integrable_continuous_compact _ (hGamD_cont k b)).const_mul (ω k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun b _ =>
        (integrable_continuous_compact _ (hT1_cont k b)).const_mul (ω k),
      integral_finsetSum _ fun b _ =>
        (integrable_continuous_compact _ (hGamD_cont k b)).const_mul (ω k)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, integral_const_mul]
    exact congrArg (ω k * ·) (hibp_kb k b)
  have hsplit_int :
      ∫ S, axialWilsonWeight β Λ S * axialWeightedGradBilin Λ α u F S ∂(multiSliceHaarMeasure N Λ) =
      ∫ S, (axialWilsonWeight β Λ S *
          (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
            ω k * axialGamma N Λ (axialDeriv Λ k b u) S) +
        axialWilsonWeight β Λ S *
          (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
            ω k * boxLeftDerivAmb k b u_amb (axialMatrixVal S) *
              boxLeftDerivAmb l a u_amb (axialMatrixVal S) *
              boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S)))
        ∂(multiSliceHaarMeasure N Λ) := by
    have hfun : (fun S => axialWilsonWeight β Λ S * axialWeightedGradBilin Λ α u F S) =
        fun S => axialWilsonWeight β Λ S *
          (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
            ω k * (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S))) +
          axialWilsonWeight β Λ S *
          (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
            ω k * boxLeftDerivAmb k b u_amb (axialMatrixVal S) *
              boxLeftDerivAmb l a u_amb (axialMatrixVal S) *
              boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S)) :=
      funext fun S => by rw [hpt S, mul_add]
    have hintT1 : Integrable (fun S => axialWilsonWeight β Λ S *
        (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S))))
        (multiSliceHaarMeasure N Λ) := by
      have hc : Continuous (fun S => ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * (axialWilsonWeight β Λ S *
            (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S)))) :=
        continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul (hT1_cont k b)
      have heq : (fun S => axialWilsonWeight β Λ S *
          (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
            ω k * (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S)))) =
          fun S => ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
            ω k * (axialWilsonWeight β Λ S *
              (axialDeriv Λ k b u S * (-axialWilsonLangevinOp β Λ (axialDeriv Λ k b u) S))) := by
        funext S; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun b _ => by ring
      rw [heq]; exact integrable_continuous_compact _ hc
    have hintGam : Integrable (fun S => axialWilsonWeight β Λ S *
        (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * axialGamma N Λ (axialDeriv Λ k b u) S))
        (multiSliceHaarMeasure N Λ) := by
      have hc : Continuous (fun S => ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          ω k * (axialWilsonWeight β Λ S * axialGamma N Λ (axialDeriv Λ k b u) S)) :=
        continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul (hGamD_cont k b)
      have heq : (fun S => axialWilsonWeight β Λ S *
          (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
            ω k * axialGamma N Λ (axialDeriv Λ k b u) S)) =
          fun S => ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
            ω k * (axialWilsonWeight β Λ S * axialGamma N Λ (axialDeriv Λ k b u) S) := by
        funext S; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun b _ => by ring
      rw [heq]; exact integrable_continuous_compact _ hc
    rw [hfun, integral_add hintT1 (integrable_continuous_compact _ hT2_cont),
      integral_add hintGam (integrable_continuous_compact _ hT2_cont)]
    exact congrArg (· + _) hT1_int_eq
  rw [hsplit_int, ← integral_const_mul]
  have hwg_cont : Continuous (axialWeightedGradSq Λ α u) := by
    unfold axialWeightedGradSq
    refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ?_
    have hc := continuous_axial_of_amb
      (contDiff_boxLeftDerivAmb l a hu3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous
      (fun S => axialDeriv_eq_amb l a hu1 hExtu S)
    exact continuous_const.mul (hc.pow 2)
  have hint_lhs : Integrable (fun S =>
      ((N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α)) *
        (axialWilsonWeight β Λ S * axialWeightedGradSq Λ α u S)) (multiSliceHaarMeasure N Λ) :=
    integrable_continuous_compact _ (continuous_const.mul (hw_cont.mul hwg_cont))
  have hint_rhs : Integrable (fun S =>
      axialWilsonWeight β Λ S *
        (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ω k * axialGamma N Λ (axialDeriv Λ k b u) S) +
      axialWilsonWeight β Λ S *
        (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
          ω k * boxLeftDerivAmb k b u_amb (axialMatrixVal S) *
            boxLeftDerivAmb l a u_amb (axialMatrixVal S) *
            boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S)))
      (multiSliceHaarMeasure N Λ) := by
    have hc1 : Continuous (fun S => axialWilsonWeight β Λ S *
        (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ω k * axialGamma N Λ (axialDeriv Λ k b u) S)) := by
      have heq : (fun S => axialWilsonWeight β Λ S *
          (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ω k * axialGamma N Λ (axialDeriv Λ k b u) S)) =
          fun S => ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
            ω k * (axialWilsonWeight β Λ S * axialGamma N Λ (axialDeriv Λ k b u) S) := by
        funext S; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun b _ => by ring
      rw [heq]
      exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
        continuous_const.mul (hGamD_cont k b)
    exact integrable_continuous_compact _ (hc1.add hT2_cont)
  refine integral_mono hint_lhs hint_rhs fun S => ?_
  have hw_nn : 0 ≤ axialWilsonWeight β Λ S := (Real.exp_pos _).le
  -- Bound 1: Ricci lower bound `(N / 4)` via `single_link_second_deriv_ge_ricci`
  have hricci : ((N : ℝ) / 4) * axialWeightedGradSq Λ α u S ≤
      ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ω k * axialGamma N Λ (axialDeriv Λ k b u) S := by
    have hwg_eq : axialWeightedGradSq Λ α u S =
        ∑ k : AxialLinkIdx Λ, ω k * ∑ b : GellMannIndex N,
          (boxLeftDerivAmb k b u_amb (axialMatrixVal S)) ^ 2 := by
      unfold axialWeightedGradSq
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [axialDeriv_eq_amb k b hu1 hExtu S]
    rw [hwg_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    have hgam_eq : ∑ b : GellMannIndex N, axialGamma N Λ (axialDeriv Λ k b u) S =
        ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
          (boxLeftDerivAmb l a (boxLeftDerivAmb k b u_amb) (axialMatrixVal S)) ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hDkb1 : ContDiff ℝ 1 (boxLeftDerivAmb k b u_amb) := contDiff_boxLeftDerivAmb k b hu3 (by norm_num)
      rw [axialGamma_eq_amb hDkb1 (fun V => axialDeriv_eq_amb k b hu1 hExtu V) S]
      unfold boxGammaAmb boxGammaBilinAmb
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => (sq _).symm
    rw [hgam_eq]
    have hlink := single_link_second_deriv_ge_ricci (by omega) hu3 (axialMatrixVal S) k
    have hω_nn : 0 ≤ ω k := (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hlink hω_nn
    linarith
  -- Bound 2: Sharpened weighted temporal-axial Hessian lower bound
  have hhess : -(((β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α)) *
      axialWeightedGradSq Λ α u S) ≤
      ∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        ω k * boxLeftDerivAmb k b u_amb (axialMatrixVal S) *
          boxLeftDerivAmb l a u_amb (axialMatrixVal S) *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S) := by
    have h := (abs_le.mp (abs_weighted_axialWilsonHessian_le Λ hβ α S
      (fun l a => boxLeftDerivAmb l a u_amb (axialMatrixVal S)))).1
    have hwg_eq : axialWeightedGradSq Λ α u S =
        ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
          Real.exp (2 * α * (sliceTime Λ l.1 : ℝ)) *
            (boxLeftDerivAmb l a u_amb (axialMatrixVal S)) ^ 2 := by
      unfold axialWeightedGradSq
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by
        rw [axialDeriv_eq_amb l a hu1 hExtu S]
    rw [← hwg_eq] at h
    exact h
  have hcomb : ((N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α)) *
      axialWeightedGradSq Λ α u S ≤
      (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ω k * axialGamma N Λ (axialDeriv Λ k b u) S) +
      (∑ k : AxialLinkIdx Λ, ∑ b : GellMannIndex N, ∑ l : AxialLinkIdx Λ, ∑ a : GellMannIndex N,
        ω k * boxLeftDerivAmb k b u_amb (axialMatrixVal S) *
          boxLeftDerivAmb l a u_amb (axialMatrixVal S) *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (axialWilsonActionAmb β Λ)) (axialMatrixVal S)) := by
    linarith
  calc ((N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α)) *
        (axialWilsonWeight β Λ S * axialWeightedGradSq Λ α u S)
      = axialWilsonWeight β Λ S *
          (((N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α)) *
            axialWeightedGradSq Λ α u S) := by ring
    _ ≤ axialWilsonWeight β Λ S * _ := mul_le_mul_of_nonneg_left hcomb hw_nn
    _ = _ := by ring

lemma axialWeightedGradBilin_le_of_support_le {N : ℕ} (Λ : SymmetricBox) {α : ℝ} (hα : 0 ≤ α)
    (tF : ℤ) {u F : MultiSliceConfig N Λ → ℝ}
    (hsuppF : ∀ l : AxialLinkIdx Λ, tF < sliceTime Λ l.1 → ∀ a S, axialDeriv Λ l a F S = 0)
    (S : MultiSliceConfig N Λ) :
    axialWeightedGradBilin Λ α u F S ≤
      Real.exp (α * (tF : ℝ)) *
        Real.sqrt (axialWeightedGradSq Λ α u S) * Real.sqrt (axialGamma N Λ F S) := by
  let I := Finset.univ (α := AxialLinkIdx Λ × GellMannIndex N)
  let x : AxialLinkIdx Λ × GellMannIndex N → ℝ := fun p =>
    Real.exp (α * (sliceTime Λ p.1.1 : ℝ)) * axialDeriv Λ p.1 p.2 u S
  let y : AxialLinkIdx Λ × GellMannIndex N → ℝ := fun p =>
    Real.exp (α * (sliceTime Λ p.1.1 : ℝ)) * axialDeriv Λ p.1 p.2 F S
  have hsum_eq : axialWeightedGradBilin Λ α u F S = ∑ p ∈ I, x p * y p := by
    unfold axialWeightedGradBilin; rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [x, y]
    have hexp : Real.exp (α * (sliceTime Λ p.1.1 : ℝ)) * Real.exp (α * (sliceTime Λ p.1.1 : ℝ)) =
        Real.exp (2 * α * (sliceTime Λ p.1.1 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (2 * α * (sliceTime Λ p.1.1 : ℝ)) * axialDeriv Λ p.1 p.2 u S * axialDeriv Λ p.1 p.2 F S
        = (Real.exp (α * (sliceTime Λ p.1.1 : ℝ)) * Real.exp (α * (sliceTime Λ p.1.1 : ℝ))) *
            axialDeriv Λ p.1 p.2 u S * axialDeriv Λ p.1 p.2 F S := by rw [hexp]
      _ = _ := by ring
  have hx_eq : ∑ p ∈ I, (x p) ^ 2 = axialWeightedGradSq Λ α u S := by
    unfold axialWeightedGradSq; rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [x]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hy_le : ∑ p ∈ I, (y p) ^ 2 ≤ Real.exp (2 * α * (tF : ℝ)) * axialGamma N Λ F S := by
    unfold axialGamma axialGammaBilin; rw [← Fintype.sum_prod_type', Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp only [y]
    by_cases hgt : tF < sliceTime Λ p.1.1
    · rw [hsuppF p.1 hgt p.2 S]; simp
    · have hgt' : sliceTime Λ p.1.1 ≤ tF := not_lt.mp hgt
      have hle : (sliceTime Λ p.1.1 : ℝ) ≤ (tF : ℝ) := by exact_mod_cast hgt'
      have hexp : Real.exp (2 * α * (sliceTime Λ p.1.1 : ℝ)) ≤ Real.exp (2 * α * (tF : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [mul_pow, ← Real.exp_nat_mul, ← sq]
      have hrew : (2 : ℕ) * (α * (sliceTime Λ p.1.1 : ℝ)) = 2 * α * (sliceTime Λ p.1.1 : ℝ) := by
        push_cast; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I x y
  rw [hx_eq] at hcs
  have hprod_le : (∑ p ∈ I, x p * y p) ^ 2 ≤
      axialWeightedGradSq Λ α u S * (Real.exp (2 * α * (tF : ℝ)) * axialGamma N Λ F S) :=
    hcs.trans (mul_le_mul_of_nonneg_left hy_le (axialWeightedGradSq_nonneg Λ α u S))
  have hsqrt : ∑ p ∈ I, x p * y p ≤
      Real.sqrt (axialWeightedGradSq Λ α u S * (Real.exp (2 * α * (tF : ℝ)) * axialGamma N Λ F S)) := by
    calc ∑ p ∈ I, x p * y p ≤ |∑ p ∈ I, x p * y p| := le_abs_self _
      _ = Real.sqrt ((∑ p ∈ I, x p * y p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hprod_le
  rw [Real.sqrt_mul (axialWeightedGradSq_nonneg Λ α u S), Real.sqrt_mul (Real.exp_pos _).le] at hsqrt
  have hexp_sq : Real.sqrt (Real.exp (2 * α * (tF : ℝ))) = Real.exp (α * (tF : ℝ)) := by
    have h2 : Real.exp (2 * α * (tF : ℝ)) = (Real.exp (α * (tF : ℝ))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hexp_sq] at hsqrt
  rw [hsum_eq]; linarith

lemma abs_axialGammaBilin_le_of_support_ge {N : ℕ} (Λ : SymmetricBox) {α : ℝ} (hα : 0 ≤ α)
    (tG : ℤ) {u G : MultiSliceConfig N Λ → ℝ}
    (hsuppG : ∀ l : AxialLinkIdx Λ, sliceTime Λ l.1 < tG → ∀ a S, axialDeriv Λ l a G S = 0)
    (S : MultiSliceConfig N Λ) :
    |axialGammaBilin N Λ G u S| ≤
      Real.exp (-α * (tG : ℝ)) *
        Real.sqrt (axialWeightedGradSq Λ α u S) * Real.sqrt (axialGamma N Λ G S) := by
  let I := Finset.univ (α := AxialLinkIdx Λ × GellMannIndex N)
  let x : AxialLinkIdx Λ × GellMannIndex N → ℝ := fun p =>
    Real.exp (α * (sliceTime Λ p.1.1 : ℝ)) * axialDeriv Λ p.1 p.2 u S
  let y : AxialLinkIdx Λ × GellMannIndex N → ℝ := fun p =>
    Real.exp (-α * (sliceTime Λ p.1.1 : ℝ)) * axialDeriv Λ p.1 p.2 G S
  have hsum_eq : axialGammaBilin N Λ G u S = ∑ p ∈ I, x p * y p := by
    unfold axialGammaBilin; rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [x, y]
    have hexp : Real.exp (α * (sliceTime Λ p.1.1 : ℝ)) * Real.exp (-α * (sliceTime Λ p.1.1 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc axialDeriv Λ p.1 p.2 G S * axialDeriv Λ p.1 p.2 u S
        = (Real.exp (α * (sliceTime Λ p.1.1 : ℝ)) * Real.exp (-α * (sliceTime Λ p.1.1 : ℝ))) *
            axialDeriv Λ p.1 p.2 u S * axialDeriv Λ p.1 p.2 G S := by rw [hexp]; ring
      _ = _ := by ring
  have hx_eq : ∑ p ∈ I, (x p) ^ 2 = axialWeightedGradSq Λ α u S := by
    unfold axialWeightedGradSq; rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [x]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hy_le : ∑ p ∈ I, (y p) ^ 2 ≤ Real.exp (-2 * α * (tG : ℝ)) * axialGamma N Λ G S := by
    unfold axialGamma axialGammaBilin; rw [← Fintype.sum_prod_type', Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp only [y]
    by_cases hlt : sliceTime Λ p.1.1 < tG
    · rw [hsuppG p.1 hlt p.2 S]; simp
    · have hlt' : tG ≤ sliceTime Λ p.1.1 := not_lt.mp hlt
      have hge : (tG : ℝ) ≤ (sliceTime Λ p.1.1 : ℝ) := by exact_mod_cast hlt'
      have hexp : Real.exp (-2 * α * (sliceTime Λ p.1.1 : ℝ)) ≤ Real.exp (-2 * α * (tG : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [mul_pow, ← Real.exp_nat_mul, ← sq]
      have hrew : (2 : ℕ) * (-α * (sliceTime Λ p.1.1 : ℝ)) = -2 * α * (sliceTime Λ p.1.1 : ℝ) := by
        push_cast; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I x y
  rw [hx_eq] at hcs
  have hprod_le : (∑ p ∈ I, x p * y p) ^ 2 ≤
      axialWeightedGradSq Λ α u S * (Real.exp (-2 * α * (tG : ℝ)) * axialGamma N Λ G S) :=
    hcs.trans (mul_le_mul_of_nonneg_left hy_le (axialWeightedGradSq_nonneg Λ α u S))
  have hsqrt : |∑ p ∈ I, x p * y p| ≤
      Real.sqrt (axialWeightedGradSq Λ α u S * (Real.exp (-2 * α * (tG : ℝ)) * axialGamma N Λ G S)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hprod_le
  rw [Real.sqrt_mul (axialWeightedGradSq_nonneg Λ α u S), Real.sqrt_mul (Real.exp_pos _).le] at hsqrt
  have hexp_sq : Real.sqrt (Real.exp (-2 * α * (tG : ℝ))) = Real.exp (-α * (tG : ℝ)) := by
    have h2 : Real.exp (-2 * α * (tG : ℝ)) = (Real.exp (-α * (tG : ℝ))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hexp_sq] at hsqrt
  rw [hsum_eq]; linarith

/-- **Main Theorem 4 — Sharpened Temporal-Axial Weighted Helffer–Sjöstrand Exponential Decay**:
    whenever `κ_α := N / 4 - (β / N) (3 + 2 √7 + cosh α) > 0`, every smooth pair `(F, G)`
    supported in `t ≤ tF` and `t ≥ tG` with Poisson solution `u ∈ IsAxialC3` obeys
    `|axialWilsonCov N β Λ F G| ≤ κ_α⁻¹ exp(-α (tG - tF)) √(E_F) √(E_G)`. -/
theorem axial_weighted_helffer_sjostrand_decay {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hκ : 0 < (N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α))
    {F G u : MultiSliceConfig N Λ → ℝ} (tF tG : ℤ)
    (hF : IsAxialC1 N Λ F) (hG : IsAxialC1 N Λ G) (hu : IsAxialC3 N Λ u)
    (hPoisson : ∀ S : MultiSliceConfig N Λ,
      -axialWilsonLangevinOp β Λ u S = F S - ∫ V, F V ∂(axialWilsonMeasure N β Λ))
    (hsuppF : ∀ l : AxialLinkIdx Λ, tF < sliceTime Λ l.1 → ∀ a S, axialDeriv Λ l a F S = 0)
    (hsuppG : ∀ l : AxialLinkIdx Λ, sliceTime Λ l.1 < tG → ∀ a S, axialDeriv Λ l a G S = 0) :
    |axialWilsonCov N β Λ F G| ≤
      ((N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α))⁻¹ *
        Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
        Real.sqrt (∫ S, axialGamma N Λ F S ∂(axialWilsonMeasure N β Λ)) *
        Real.sqrt (∫ S, axialGamma N Λ G S ∂(axialWilsonMeasure N β Λ)) := by
  set κ := (N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α)
  set Z := axialWilsonPartitionFn N β Λ
  have hZpos : 0 < Z := axialWilsonPartitionFn_pos N β Λ
  have hZinv_nn : 0 ≤ Z⁻¹ := inv_nonneg.mpr hZpos.le
  rcases hF with ⟨F_amb, hF1, hExtF⟩
  rcases hG with ⟨G_amb, hG1, hExtG⟩
  rcases hu with ⟨u_amb, hu3, hExtu⟩
  have hu1 : ContDiff ℝ 1 u_amb := hu3.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u_amb := hu3.of_le (by norm_num)
  have hw_cont : Continuous (axialWilsonWeight (N := N) β Λ) := continuous_axialWilsonWeight β Λ
  have hF_cont : Continuous F := continuous_axial_of_amb hF1.continuous hExtF
  have hG_cont : Continuous G := continuous_axial_of_amb hG1.continuous hExtG
  have hGamF_cont : Continuous (axialGamma N Λ F) :=
    continuous_axial_of_amb (contDiff_boxGammaAmb hF1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialGamma_eq_amb hF1 hExtF S)
  have hGamG_cont : Continuous (axialGamma N Λ G) :=
    continuous_axial_of_amb (contDiff_boxGammaAmb hG1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialGamma_eq_amb hG1 hExtG S)
  have hwg_cont : Continuous (axialWeightedGradSq Λ α u) := by
    unfold axialWeightedGradSq
    refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ?_
    have hc := continuous_axial_of_amb
      (contDiff_boxLeftDerivAmb l a hu3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous
      (fun S => axialDeriv_eq_amb l a hu1 hExtu S)
    exact continuous_const.mul (hc.pow 2)
  have hwgb_cont : Continuous (axialWeightedGradBilin Λ α u F) := by
    unfold axialWeightedGradBilin
    refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ?_
    have hc1 := continuous_axial_of_amb
      (contDiff_boxLeftDerivAmb l a hu3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous
      (fun S => axialDeriv_eq_amb l a hu1 hExtu S)
    have hc2 := continuous_axial_of_amb
      (contDiff_boxLeftDerivAmb l a hF1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialDeriv_eq_amb l a hF1 hExtF S)
    exact (continuous_const.mul hc1).mul hc2
  have hGamGu_cont : Continuous (axialGammaBilin N Λ G u) :=
    continuous_axial_of_amb (contDiff_boxGammaBilinAmb hG1 hu1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun S => axialGammaBilin_eq_amb hG1 hu1 hExtG hExtu S)
  set Au := ∫ S, axialWilsonWeight β Λ S * axialWeightedGradSq Λ α u S ∂(multiSliceHaarMeasure N Λ)
  set EF := ∫ S, axialWilsonWeight β Λ S * axialGamma N Λ F S ∂(multiSliceHaarMeasure N Λ)
  set EG := ∫ S, axialWilsonWeight β Λ S * axialGamma N Λ G S ∂(multiSliceHaarMeasure N Λ)
  have hAu_nn : 0 ≤ Au := integral_nonneg fun S =>
    mul_nonneg (Real.exp_pos _).le (axialWeightedGradSq_nonneg Λ α u S)
  have hEF_nn : 0 ≤ EF := integral_nonneg fun S =>
    mul_nonneg (Real.exp_pos _).le (axialGamma_nonneg Λ F S)
  have hEG_nn : 0 ≤ EG := integral_nonneg fun S =>
    mul_nonneg (Real.exp_pos _).le (axialGamma_nonneg Λ G S)
  -- Step 1: Bound `√Au` via weighted Witten coercivity + Cauchy–Schwarz
  have hcoerc := axial_weighted_witten_coercivity hN Λ hβ α ⟨F_amb, hF1, hExtF⟩ ⟨u_amb, hu3, hExtu⟩ hPoisson
  have hrhs_le :
      ∫ S, axialWilsonWeight β Λ S * axialWeightedGradBilin Λ α u F S ∂(multiSliceHaarMeasure N Λ) ≤
      Real.exp (α * (tF : ℝ)) * (Real.sqrt Au * Real.sqrt EF) := by
    have hint1 : Integrable (fun S => axialWilsonWeight β Λ S * axialWeightedGradBilin Λ α u F S)
        (multiSliceHaarMeasure N Λ) := integrable_continuous_compact _ (hw_cont.mul hwgb_cont)
    have hint2 : Integrable (fun S => Real.exp (α * (tF : ℝ)) *
        (axialWilsonWeight β Λ S * (Real.sqrt (axialWeightedGradSq Λ α u S) * Real.sqrt (axialGamma N Λ F S))))
        (multiSliceHaarMeasure N Λ) :=
      integrable_continuous_compact _ (continuous_const.mul (hw_cont.mul
        ((Real.continuous_sqrt.comp hwg_cont).mul (Real.continuous_sqrt.comp hGamF_cont))))
    have hmono :
        ∫ S, axialWilsonWeight β Λ S * axialWeightedGradBilin Λ α u F S ∂(multiSliceHaarMeasure N Λ) ≤
        ∫ S, Real.exp (α * (tF : ℝ)) *
          (axialWilsonWeight β Λ S * (Real.sqrt (axialWeightedGradSq Λ α u S) * Real.sqrt (axialGamma N Λ F S)))
          ∂(multiSliceHaarMeasure N Λ) := by
      refine integral_mono hint1 hint2 fun S => ?_
      have hpt := axialWeightedGradBilin_le_of_support_le Λ hα tF (u := u) hsuppF S
      calc axialWilsonWeight β Λ S * axialWeightedGradBilin Λ α u F S
          ≤ axialWilsonWeight β Λ S * (Real.exp (α * (tF : ℝ)) *
              Real.sqrt (axialWeightedGradSq Λ α u S) * Real.sqrt (axialGamma N Λ F S)) :=
            mul_le_mul_of_nonneg_left hpt (axialWilsonWeight_nonneg β Λ S)
        _ = _ := by ring
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (integral_axialWilsonWeight_mul_sqrt_le β Λ hwg_cont hGamF_cont
        (axialWeightedGradSq_nonneg Λ α u) (axialGamma_nonneg Λ F)) (Real.exp_pos _).le)
  have hAu_bound : Real.sqrt Au ≤ κ⁻¹ * Real.exp (α * (tF : ℝ)) * Real.sqrt EF := by
    have hmain : κ * (Real.sqrt Au * Real.sqrt Au) ≤
        Real.exp (α * (tF : ℝ)) * (Real.sqrt Au * Real.sqrt EF) := by
      rw [Real.mul_self_sqrt hAu_nn]; exact hcoerc.trans hrhs_le
    by_cases h0 : Real.sqrt Au = 0
    · rw [h0]; exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hκ.le) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    · have hpos : 0 < Real.sqrt Au := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hdiv : κ * Real.sqrt Au ≤ Real.exp (α * (tF : ℝ)) * Real.sqrt EF := by nlinarith
      have hinv := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hκ.le)
      rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at hinv; linarith
  -- Step 2: Express `axialWilsonCov N β Λ F G = Z⁻¹ * ∫ w * axialGammaBilin G u`
  have hcov_eq :
      axialWilsonCov N β Λ F G =
      Z⁻¹ * ∫ S, axialWilsonWeight β Λ S * axialGammaBilin N Λ G u S ∂(multiSliceHaarMeasure N Λ) := by
    set mF := ∫ V, F V ∂(axialWilsonMeasure N β Λ)
    set mG := ∫ V, G V ∂(axialWilsonMeasure N β Λ)
    have hmean_zero : ∫ S, (F S - mF) ∂(axialWilsonMeasure N β Λ) = 0 := by
      rw [integral_sub (integrable_continuous_compact _ hF_cont) (integrable_const mF),
        integral_const, probReal_univ, one_smul, sub_self]
    have hcov_simp : axialWilsonCov N β Λ F G =
        ∫ S, (F S - mF) * G S ∂(axialWilsonMeasure N β Λ) := by
      unfold axialWilsonCov
      have hsplit : (fun S : MultiSliceConfig N Λ => (F S - mF) * (G S - mG)) =
          fun S => (F S - mF) * G S - mG * (F S - mF) := by funext S; ring
      have hIntA : Integrable (fun S => (F S - mF) * G S) (axialWilsonMeasure N β Λ) :=
        integrable_continuous_compact _ ((hF_cont.sub continuous_const).mul hG_cont)
      have hIntB : Integrable (fun S => mG * (F S - mF)) (axialWilsonMeasure N β Λ) :=
        integrable_continuous_compact _ (continuous_const.mul (hF_cont.sub continuous_const))
      rw [hsplit, integral_sub hIntA hIntB, integral_const_mul, hmean_zero, mul_zero, sub_zero]
    rw [hcov_simp, integral_axialWilsonMeasure_eq]
    refine congrArg (Z⁻¹ * ·) ?_
    have hibp := integral_axialWilsonWeight_mul_axialGammaBilin β Λ hG1 hu2 hExtG hExtu
    have hsub : (fun S => axialWilsonWeight β Λ S * ((F S - mF) * G S)) =
        fun S => -(axialWilsonWeight β Λ S * (G S * axialWilsonLangevinOp β Λ u S)) := by
      funext S; rw [← hPoisson S]; ring
    rw [hsub, integral_neg, ← hibp]
  -- Step 3: Bound `|∫ w * axialGammaBilin G u|` using `hsuppG` + integral Cauchy–Schwarz
  have hcov_abs_int :
      |∫ S, axialWilsonWeight β Λ S * axialGammaBilin N Λ G u S ∂(multiSliceHaarMeasure N Λ)| ≤
      Real.exp (-α * (tG : ℝ)) * (Real.sqrt Au * Real.sqrt EG) := by
    have hint1 : Integrable (fun S => |axialWilsonWeight β Λ S * axialGammaBilin N Λ G u S|)
        (multiSliceHaarMeasure N Λ) := integrable_continuous_compact _ (hw_cont.mul hGamGu_cont).abs
    have hint2 : Integrable (fun S => Real.exp (-α * (tG : ℝ)) *
        (axialWilsonWeight β Λ S * (Real.sqrt (axialWeightedGradSq Λ α u S) * Real.sqrt (axialGamma N Λ G S))))
        (multiSliceHaarMeasure N Λ) :=
      integrable_continuous_compact _ (continuous_const.mul (hw_cont.mul
        ((Real.continuous_sqrt.comp hwg_cont).mul (Real.continuous_sqrt.comp hGamG_cont))))
    have hmono :
        ∫ S, |axialWilsonWeight β Λ S * axialGammaBilin N Λ G u S| ∂(multiSliceHaarMeasure N Λ) ≤
        ∫ S, Real.exp (-α * (tG : ℝ)) *
          (axialWilsonWeight β Λ S * (Real.sqrt (axialWeightedGradSq Λ α u S) * Real.sqrt (axialGamma N Λ G S)))
          ∂(multiSliceHaarMeasure N Λ) := by
      refine integral_mono hint1 hint2 fun S => ?_
      rw [abs_mul, abs_of_nonneg (axialWilsonWeight_nonneg β Λ S)]
      have hpt := abs_axialGammaBilin_le_of_support_ge Λ hα tG (u := u) hsuppG S
      calc axialWilsonWeight β Λ S * |axialGammaBilin N Λ G u S|
          ≤ axialWilsonWeight β Λ S * (Real.exp (-α * (tG : ℝ)) *
              Real.sqrt (axialWeightedGradSq Λ α u S) * Real.sqrt (axialGamma N Λ G S)) :=
            mul_le_mul_of_nonneg_left hpt (axialWilsonWeight_nonneg β Λ S)
        _ = _ := by ring
    rw [integral_const_mul] at hmono
    exact (abs_integral_le_integral_abs.trans hmono).trans (mul_le_mul_of_nonneg_left
      (integral_axialWilsonWeight_mul_sqrt_le β Λ hwg_cont hGamG_cont
        (axialWeightedGradSq_nonneg Λ α u) (axialGamma_nonneg Λ G)) (Real.exp_pos _).le)
  -- Step 4: Combine everything and match `Z⁻¹ = √(Z⁻¹) * √(Z⁻¹)`
  rw [hcov_eq, abs_mul, abs_of_nonneg hZinv_nn,
    integral_axialWilsonMeasure_eq N β Λ (axialGamma N Λ F),
    integral_axialWilsonMeasure_eq N β Λ (axialGamma N Λ G),
    Real.sqrt_mul hZinv_nn, Real.sqrt_mul hZinv_nn]
  have hexp_comb : Real.exp (-α * (tG : ℝ)) * Real.exp (α * (tF : ℝ)) =
      Real.exp (-α * ((tG - tF : ℤ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hsqZ : Real.sqrt Z⁻¹ * Real.sqrt Z⁻¹ = Z⁻¹ := Real.mul_self_sqrt hZinv_nn
  have hstep1 : Real.sqrt Au * Real.sqrt EG ≤
      κ⁻¹ * Real.exp (α * (tF : ℝ)) * Real.sqrt EF * Real.sqrt EG :=
    mul_le_mul_of_nonneg_right hAu_bound (Real.sqrt_nonneg _)
  have hstep2 : Real.exp (-α * (tG : ℝ)) * (Real.sqrt Au * Real.sqrt EG) ≤
      κ⁻¹ * Real.exp (-α * ((tG - tF : ℤ) : ℝ)) * Real.sqrt EF * Real.sqrt EG := by
    calc Real.exp (-α * (tG : ℝ)) * (Real.sqrt Au * Real.sqrt EG)
        ≤ Real.exp (-α * (tG : ℝ)) * (κ⁻¹ * Real.exp (α * (tF : ℝ)) * Real.sqrt EF * Real.sqrt EG) :=
          mul_le_mul_of_nonneg_left hstep1 (Real.exp_pos _).le
      _ = κ⁻¹ * (Real.exp (-α * (tG : ℝ)) * Real.exp (α * (tF : ℝ))) * Real.sqrt EF * Real.sqrt EG := by ring
      _ = κ⁻¹ * Real.exp (-α * ((tG - tF : ℤ) : ℝ)) * Real.sqrt EF * Real.sqrt EG := by rw [hexp_comb]
  calc Z⁻¹ * |∫ S, axialWilsonWeight β Λ S * axialGammaBilin N Λ G u S ∂(multiSliceHaarMeasure N Λ)|
      ≤ Z⁻¹ * (κ⁻¹ * Real.exp (-α * ((tG - tF : ℤ) : ℝ)) * Real.sqrt EF * Real.sqrt EG) :=
        mul_le_mul_of_nonneg_left (hcov_abs_int.trans hstep2) hZinv_nn
    _ = κ⁻¹ * Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
          ((Real.sqrt Z⁻¹ * Real.sqrt Z⁻¹) * (Real.sqrt EF * Real.sqrt EG)) := by
        rw [hsqZ]; ring
    _ = κ⁻¹ * Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
          (Real.sqrt Z⁻¹ * Real.sqrt EF) * (Real.sqrt Z⁻¹ * Real.sqrt EG) := by ring

/-! ## 7. Exact Temporal-Axial Time Reflection & Bridge to `Defs.wilsonOSConnectedTwoPoint` -/

/-- Euclidean time reflection on temporal-axial `MultiSliceConfig N Λ`: reverses the `2 Lt + 1` time slices. -/
def axialTimeReflect {N : ℕ} {Λ : SymmetricBox} (S : MultiSliceConfig N Λ) : MultiSliceConfig N Λ :=
  fun k sl => S k.rev sl

lemma sliceTime_rev (Λ : SymmetricBox) (k : Fin (2 * Λ.Lt + 1)) :
    sliceTime Λ k.rev = -(sliceTime Λ k) := by
  unfold sliceTime
  have hrev : (k.rev : ℕ) = 2 * Λ.Lt - (k : ℕ) := by
    simp only [Fin.val_rev]; omega
  omega

lemma timeReflectSite_embedSite (t : ℤ) (y : Fin 3 → ℤ) :
    timeReflectSite (embedSite t y) = embedSite (-t) y := by
  funext μ
  refine Fin.cases ?_ ?_ μ
  · simp [timeReflectSite, embedSite]
  · intro i; simp [timeReflectSite, embedSite]

/-- Exact global commutation of `Defs.timeReflectConfig` with `temporalGaugeBoxConfig` (`1⁻¹ = 1`). -/
theorem timeReflectConfig_temporalGaugeBoxConfig {N : ℕ} (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) :
    timeReflectConfig (extendBoxConfig (temporalGaugeBoxConfig Λ S)) =
      extendBoxConfig (temporalGaugeBoxConfig Λ (axialTimeReflect S)) := by
  funext l
  by_cases hdir : l.dir = 0
  · unfold timeReflectConfig
    simp only [hdir, ↓reduceIte]
    rw [temporalGaugeBoxConfig_temporal Λ S _ rfl, inv_one,
      temporalGaugeBoxConfig_temporal Λ (axialTimeReflect S) l hdir]
  · unfold timeReflectConfig
    simp only [hdir, ↓reduceIte]
    let i : Fin 3 := l.dir.pred hdir
    have hi : embedDir i = l.dir := Fin.succ_pred l.dir hdir
    let sl : (Fin 3 → ℤ) × Fin 3 := (spatialCoords l.site, i)
    have hl_eq : l = MultiSlabTransfer.embedLink (l.site 0) sl := by
      cases l with
      | mk x d =>
        change Link.mk x d = Link.mk (embedSite (x 0) (spatialCoords x)) (embedDir i)
        rw [embedSite_spatialCoords, hi]
    have hrl_eq : (⟨timeReflectSite l.site, l.dir⟩ : Link) = MultiSlabTransfer.embedLink (-(l.site 0)) sl := by
      have hx : timeReflectSite l.site = embedSite (-(l.site 0)) (spatialCoords l.site) := by
        rw [← timeReflectSite_embedSite, embedSite_spatialCoords]
      exact (Link.mk.injEq _ _ _ _).mpr ⟨hx, hi.symm⟩
    by_cases hmem : l ∈ Λ.boxLinks
    · have hmem_emb : MultiSlabTransfer.embedLink (l.site 0) sl ∈ Λ.boxLinks := hl_eq ▸ hmem
      obtain ⟨ht, hsl⟩ := (embedLink_mem_boxLinks_iff Λ (l.site 0) sl).mp hmem_emb
      let k := timeToSliceIdx Λ (l.site 0) ht
      have hk_time : sliceTime Λ k = l.site 0 := sliceTime_timeToSliceIdx Λ (l.site 0) ht
      have hkr_time : sliceTime Λ k.rev = -(l.site 0) := by rw [sliceTime_rev, hk_time]
      have hL := congrFun (extractSlice_temporalGaugeBoxConfig Λ S k.rev) ⟨sl, hsl⟩
      have hR := congrFun (extractSlice_temporalGaugeBoxConfig Λ (axialTimeReflect S) k) ⟨sl, hsl⟩
      dsimp only [extractSlice, axialTimeReflect] at hL hR
      rw [hrl_eq, ← hkr_time, hL, ← hR, hk_time, ← hl_eq]
    · have hmem_r : (⟨timeReflectSite l.site, l.dir⟩ : Link) ∉ Λ.boxLinks := by
        intro hmem'
        have hrf : LatticeOSTransfer.reflectLink l = ⟨timeReflectSite l.site, l.dir⟩ := by
          simp [LatticeOSTransfer.reflectLink, hdir]
        rw [← hrf, LatticeOSTransfer.reflectLink_mem_boxLinks_iff] at hmem'
        exact hmem hmem'
      simp only [extendBoxConfig, hmem, hmem_r, ↓reduceDIte]

/-- Exact intertwining of `Defs.timeReflectConfig` with `Defs.gaugeAct`. -/
lemma timeReflectConfig_gaugeAct {N : ℕ} (g : GaugeTransform N) (U : GaugeConfig N) :
    timeReflectConfig (gaugeAct g U) =
      gaugeAct (fun x => g (timeReflectSite x)) (timeReflectConfig U) := by
  funext l
  by_cases hdir : l.dir = 0
  · unfold timeReflectConfig gaugeAct
    simp only [hdir, ↓reduceIte]
    rw [LatticeOSTransfer.shiftSite_timeReflectSite_shift_zero, mul_inv_rev, mul_inv_rev, inv_inv,
      ← mul_assoc]
  · unfold timeReflectConfig gaugeAct
    simp only [hdir, ↓reduceIte]
    rw [LatticeOSTransfer.shiftSite_timeReflectSite_of_ne hdir]

/-- Normalized complex temporal-axial Wilson expectation `E_{Λ,β}^{ax}[f]`. -/
def axialWilsonExpectation (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (f : MultiSliceConfig N Λ → ℂ) : ℂ :=
  ((axialWilsonPartitionFn N β Λ : ℂ))⁻¹ *
    ∫ S : MultiSliceConfig N Λ, (axialWilsonWeight β Λ S : ℂ) * f S
      ∂(multiSliceHaarMeasure N Λ)

/-- Temporal-axial Osterwalder–Schrader connected two-point expectation. -/
def axialOSConnectedTwoPoint (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (f g : MultiSliceConfig N Λ → ℂ) : ℝ :=
  (axialWilsonExpectation N β Λ (fun S => star (f (axialTimeReflect S)) * g S) -
    star (axialWilsonExpectation N β Λ (fun S => f (axialTimeReflect S))) *
      axialWilsonExpectation N β Λ g).re

/-- Exact temporal-axial expectation reduction for any box-supported gauge-invariant continuous observable. -/
theorem boxWilsonExpectation_eq_axial (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ)
    (hGauge : ∀ g : GaugeTransform N, ∀ U : GaugeConfig N, F (gaugeAct g U) = F U)
    (hLoc : ∀ U V : GaugeConfig N, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V)
    (hCont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ F =
      axialWilsonExpectation N β Λ
        (fun S => F (extendBoxConfig (temporalGaugeBoxConfig Λ S))) := by
  unfold boxWilsonExpectation axialWilsonExpectation
  rw [← axialWilsonPartitionFn_eq_boxWilsonPartitionFn N β Λ,
    temporal_gauge_reduction_integral N β Λ F hGauge hLoc hCont]
  simp_rw [← axialWilsonWeight_eq_boxWilsonWeight β Λ]

/-- **Exact Bridge to Canonical `Defs.wilsonOSConnectedTwoPoint`**:
    for any box-supported gauge-invariant continuous observables `F, G`, the canonical 4D Wilson OS
    connected two-point function equals `axialOSConnectedTwoPoint` in temporal axial gauge. -/
theorem wilsonOSConnectedTwoPoint_eq_axial (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ)
    (hGaugeF : ∀ g U, F (gaugeAct g U) = F U) (hGaugeG : ∀ g U, G (gaugeAct g U) = G U)
    (hLocF : ∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V)
    (hLocG : ∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) → G U = G V)
    (hContF : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hContG : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U))) :
    wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure N) β Λ F G =
      axialOSConnectedTwoPoint N β Λ
        (fun S => F (extendBoxConfig (temporalGaugeBoxConfig Λ S)))
        (fun S => G (extendBoxConfig (temporalGaugeBoxConfig Λ S))) := by
  -- Reflection preserves gauge invariance, box-support locality, and continuity
  have hGaugeFθ : ∀ g U, F (timeReflectConfig (gaugeAct g U)) = F (timeReflectConfig U) :=
    fun g U => by rw [timeReflectConfig_gaugeAct, hGaugeF]
  have hLocFθ : ∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) →
      F (timeReflectConfig U) = F (timeReflectConfig V) := by
    intro U V hUV
    refine hLocF _ _ fun l hl => ?_
    rw [LatticeOSTransfer.timeReflectConfig_apply, LatticeOSTransfer.timeReflectConfig_apply]
    have hrl : LatticeOSTransfer.reflectLink l ∈ Λ.boxLinks :=
      (LatticeOSTransfer.reflectLink_mem_boxLinks_iff Λ l).mpr hl
    rw [hUV _ hrl]
  have hContFθ : Continuous (fun U : FiniteBoxConfig N Λ => F (timeReflectConfig (extendBoxConfig U))) := by
    let θBox : FiniteBoxConfig N Λ → FiniteBoxConfig N Λ := fun U l =>
      if l.1.dir = 0 then
        (U ⟨LatticeOSTransfer.reflectLink l.1,
          (LatticeOSTransfer.reflectLink_mem_boxLinks_iff Λ l.1).mpr l.2⟩)⁻¹
      else
        U ⟨LatticeOSTransfer.reflectLink l.1,
          (LatticeOSTransfer.reflectLink_mem_boxLinks_iff Λ l.1).mpr l.2⟩
    have hθ_cont : Continuous θBox := by
      refine continuous_pi fun l => ?_
      dsimp only [θBox]
      split_ifs
      · exact (continuous_apply _).inv
      · exact continuous_apply _
    have hfun : (fun U : FiniteBoxConfig N Λ => F (timeReflectConfig (extendBoxConfig U))) =
        fun U => F (extendBoxConfig (θBox U)) := by
      funext U
      refine hLocF _ _ fun l hl => ?_
      rw [LatticeOSTransfer.timeReflectConfig_apply]
      have hrl : LatticeOSTransfer.reflectLink l ∈ Λ.boxLinks :=
        (LatticeOSTransfer.reflectLink_mem_boxLinks_iff Λ l).mpr hl
      simp only [extendBoxConfig, hl, hrl, ↓reduceDIte, θBox]
    rw [hfun]
    exact hContF.comp hθ_cont
  have hGaugeP : ∀ g U, star (F (timeReflectConfig (gaugeAct g U))) * G (gaugeAct g U) =
      star (F (timeReflectConfig U)) * G U := fun g U => by rw [hGaugeFθ, hGaugeG]
  have hLocP : ∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) →
      star (F (timeReflectConfig U)) * G U = star (F (timeReflectConfig V)) * G V :=
    fun U V hUV => by rw [hLocFθ U V hUV, hLocG U V hUV]
  have hContP : Continuous (fun U : FiniteBoxConfig N Λ =>
      star (F (timeReflectConfig (extendBoxConfig U))) * G (extendBoxConfig U)) :=
    (Complex.conjCLE.continuous.comp hContFθ).mul hContG
  unfold wilsonOSConnectedTwoPoint axialOSConnectedTwoPoint
  rw [boxWilsonExpectation_eq_axial N β Λ (fun U => star (F (timeReflectConfig U)) * G U)
      hGaugeP hLocP hContP,
    boxWilsonExpectation_eq_axial N β Λ (fun U => F (timeReflectConfig U))
      hGaugeFθ hLocFθ hContFθ,
    boxWilsonExpectation_eq_axial N β Λ G hGaugeG hLocG hContG]
  simp_rw [timeReflectConfig_temporalGaugeBoxConfig]

/-! ## 8. Canonical Statement (`YM-W819`) & Complete Proof -/

/-- **Gap `YM-W819` Canonical Statement**:
    Temporal-axial gauge Bakry–Émery curvature breaking past `N² / 48` to
    `β < N² / (4 * (4 + 2 * √7)) ≈ N² / 37.17` (`> +29%`), paired with the `18×` sharper
    weighted Helffer–Sjöstrand `cosh α` decay theorem and exact `Defs.wilsonOSConnectedTwoPoint`
    equivalence for box-supported gauge-invariant observables. -/
def Stmt_TemporalAxialBakryEmeryN2Div37 : Prop :=
  -- (0) Quantitative threshold break beyond `N² / 48` (`> 1.29×` wider, `37.16 < 4(4+2√7) < 37.17`)
  --     and `18×` sharper strong-coupling HS log factor `N² / (2 β)` via `cosh α`
  ((3716 / 100 : ℝ) < 4 * (4 + 2 * Real.sqrt 7) ∧
    4 * (4 + 2 * Real.sqrt 7) < (3717 / 100 : ℝ)) ∧
  (∀ (N : ℕ), 2 ≤ N →
    (129 / 100 : ℝ) * ((N : ℝ) ^ 2 / 48) < (N : ℝ) ^ 2 / (4 * (4 + 2 * Real.sqrt 7)) ∧
    (∀ (β α : ℝ), 0 < β → 0 ≤ α →
      Real.exp α < (N : ℝ) ^ 2 / (2 * β) - (7 + 4 * Real.sqrt 7) →
      0 < (N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α))) ∧
  ∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β →
    -- (1) Exact sharpened temporal-axial 4D Wilson Hessian bound: `(4 + 2√7) β / N`
    (∀ (S : MultiSliceConfig N Λ) (X : AxialLinkIdx Λ → Matrix (Fin N) (Fin N) ℂ),
      (∀ l, LoopEquations.IsInsuN (X l)) →
      |axialWilsonHessian β Λ S X| ≤
        ((4 + 2 * Real.sqrt 7) * β / (N : ℝ)) * ∑ l : AxialLinkIdx Λ, g1NormSq (X l)) ∧
    -- (2) Volume-uniform Bakry–Émery, Gibbs Lichnerowicz & unconditional Langevin-image Poincaré
    --     for all `0 ≤ β < N² / (4 * (4 + 2√7))`
    (β < (N : ℝ) ^ 2 / (4 * (4 + 2 * Real.sqrt 7)) →
      ∀ (F : MultiSliceConfig N Λ → ℝ), IsAxialC3 N Λ F →
        (∀ S, ((N : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / (N : ℝ)) * axialGamma N Λ F S ≤
            axialWilsonGamma2 β Λ F S) ∧
        (((N : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / (N : ℝ)) *
          ∫ S, axialGamma N Λ F S ∂(axialWilsonMeasure N β Λ) ≤
          ∫ S, (axialWilsonLangevinOp β Λ F S) ^ 2 ∂(axialWilsonMeasure N β Λ)) ∧
        (∫ S, axialWilsonLangevinOp β Λ F S ∂(axialWilsonMeasure N β Λ) = 0 ∧
          axialWilsonVar N β Λ (axialWilsonLangevinOp β Λ F) ≤
            ((N : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / (N : ℝ))⁻¹ *
              ∫ S, axialGamma N Λ (axialWilsonLangevinOp β Λ F) S
                ∂(axialWilsonMeasure N β Λ))) ∧
    -- (3) Sharpened temporal-axial weighted Helffer–Sjöstrand decay with `κ_α = N/4 - (β/N)(3 + 2√7 + cosh α)`
    (∀ (α : ℝ), 0 ≤ α →
      0 < (N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α) →
      ∀ (F G u : MultiSliceConfig N Λ → ℝ) (tF tG : ℤ),
        IsAxialC1 N Λ F → IsAxialC1 N Λ G → IsAxialC3 N Λ u →
        (∀ S, -axialWilsonLangevinOp β Λ u S = F S - ∫ V, F V ∂(axialWilsonMeasure N β Λ)) →
        (∀ l : AxialLinkIdx Λ, tF < sliceTime Λ l.1 → ∀ a S, axialDeriv Λ l a F S = 0) →
        (∀ l : AxialLinkIdx Λ, sliceTime Λ l.1 < tG → ∀ a S, axialDeriv Λ l a G S = 0) →
        |axialWilsonCov N β Λ F G| ≤
          ((N : ℝ) / 4 - (β / (N : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh α))⁻¹ *
            Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
            Real.sqrt (∫ S, axialGamma N Λ F S ∂(axialWilsonMeasure N β Λ)) *
            Real.sqrt (∫ S, axialGamma N Λ G S ∂(axialWilsonMeasure N β Λ))) ∧
    -- (4) Exact bridge to canonical `Defs.wilsonOSConnectedTwoPoint` for box-supported gauge-invariant observables
    (∀ (F G : GaugeConfig N → ℂ),
      (∀ g U, F (gaugeAct g U) = F U) →
      (∀ g U, G (gaugeAct g U) = G U) →
      (∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V) →
      (∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) → G U = G V) →
      Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) →
      Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)) →
      wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure N) β Λ F G =
        axialOSConnectedTwoPoint N β Λ
          (fun S => F (extendBoxConfig (temporalGaugeBoxConfig Λ S)))
          (fun S => G (extendBoxConfig (temporalGaugeBoxConfig Λ S))))

theorem temporalAxialBakryEmeryN2Div37 : Stmt_TemporalAxialBakryEmeryN2Div37 := by
  refine ⟨four_mul_four_add_two_sqrt_seven_bounds,
    fun N hN => ⟨axial_threshold_breaks_N2_div_48 hN,
      fun β α hβ hα hexp => weighted_hs_18x_log_threshold hN hβ hα hexp⟩,
    fun N hN Λ β hβ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro S X hX
    exact abs_axialWilsonHessian_le Λ hβ S X hX
  · intro hβ_lt F hF
    refine ⟨fun S => axialWilsonGamma2_ge_bakry_emery hN Λ hβ hF S,
      axial_gibbs_lichnerowicz_ineq hN Λ hβ hF,
      axial_poincare_langevin_image hN Λ hβ hβ_lt hF⟩
  · intro α hα hκ F G u tF tG hF hG hu hPoisson hsuppF hsuppG
    exact axial_weighted_helffer_sjostrand_decay hN Λ hβ hα hκ tF tG hF hG hu hPoisson hsuppF hsuppG
  · intro F G hGF hGG hLF hLG hCF hCG
    exact wilsonOSConnectedTwoPoint_eq_axial N β Λ F G hGF hGG hLF hLG hCF hCG

end YangMillsMassGap.Research.TemporalAxialBakryEmeryBreak
