import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.MultiLinkLoopEq
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.WilsonHessianBakryEmery

/-!
# 4D Orthant-Corner Hessian Sharpening & Bakry–Émery Curvature Positivity (`YM-W818`)

Replaces the naive single-plaquette triangle-inequality Hessian bound (`12 β / N` in
`WilsonHessianBakryEmery`, `YM-W516`) with an exact 2-term Frobenius Young orthant-corner
cancellation on every finite time-reflection-symmetric box `Λ : SymmetricBox` and every `N ≥ 2`:

1. **Exact All-`N` 2-Term Frobenius Young Corner Bound (`abs_qCornerRaw_le`)**:
   For `qCornerRaw A B W := (1/2) Re Tr(A† W A + B† W B - 4 A† W B)` and any `s > 0`,
   `|qCornerRaw A B W| ≤ ((s² + 5) / (4 s)) (‖A‖_F² + ‖B‖_F²) - (2 / s) Re⟨A, B⟩_F`.
2. **Sharp General `k`-Link Orthant Corner Bound (`sum_orthantCorner_masked_le`)**:
   Summing over all `i < j` in `Fin k` (`k ≥ 2`) and choosing the AM–GM minimizer
   `s = √((5k - 1)/(k - 1))` gives the sharp bound `(√((k - 1)(5k - 1)) / 4) ∑_i g₁(A_i)`,
   specializing to `(√7 / 2) ∑ g₁` at `k = 3` and `(√57 / 4) ∑ g₁` at `k = 4`.
3. **Exact Single-Plaquette Corner + Opposite-Link Decomposition**:
   Every plaquette Hessian splits exactly into four endpoint-transported corner forms
   `qCornerRaw` plus the two opposite-link cross terms `-2 Re Tr((Y₁ Y₃ + Y₂ Y₄) U_p)`.
4. **Sharpened Unfixed Global 4D Wilson Hessian & Bakry–Émery Threshold**:
   Summing across all `16` orthants at every box site (each plaquette corner appearing in
   `4` orthants and each link in `16` orthants) plus the opposite-link bound `3 β / N` proves
   `|wilsonActionHessian β Λ U X| ≤ ((3 + √57) β / N) ∑_l g₁(X_l)` (`3 + √57 ≈ 10.55 < 12`),
   extending strict volume-uniform unfixed Bakry–Émery curvature positivity and the
   Gibbs-integrated Lichnerowicz inequality to `0 ≤ β < N² / (4 * (3 + √57)) ≈ N² / 42.20`
   (+13.7% beyond `YM-W516`'s `N² / 48`) without gauge fixing.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory YangMillsMassGap

namespace YangMillsMassGap.Research.OrthantCornerHessianSharpening

open ChatterjeeRecursion BakryEmerySUN MultiLinkLoopEq WilsonHessianBakryEmery

/-! ## 1. Real Frobenius Inner Product, Norm Expansion & Weighted Young Inequality -/

/-- Real part of the Frobenius / Hilbert–Schmidt inner product `Re⟨A, B⟩_F = Re Tr(A† B)`. -/
def frobInnerRe {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Matrix.trace (star A * B)).re

lemma frobInnerRe_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobInnerRe A A = frobNormSq A :=
  (frobNormSq_eq_re_trace_star_mul A).symm

lemma frobInnerRe_zero_left {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInnerRe (0 : Matrix (Fin N) (Fin N) ℂ) B = 0 := by
  unfold frobInnerRe
  simp

lemma frobInnerRe_zero_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobInnerRe A (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  unfold frobInnerRe
  simp

lemma re_trace_star {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace (star M)).re = (Matrix.trace M).re := by
  change (Matrix.trace M.conjTranspose).re = (Matrix.trace M).re
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

lemma frobInnerRe_comm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInnerRe A B = frobInnerRe B A := by
  unfold frobInnerRe
  rw [← re_trace_star (star A * B), star_mul, star_star]

lemma frobNormSq_star {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (star M) = frobNormSq M := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ‖star (M i j)‖ ^ 2 = ‖M i j‖ ^ 2
  rw [norm_star]

lemma star_real_smul_mat {N : ℕ} (a : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    star (a • M) = a • star M := by
  ext i j
  simp [Matrix.star_apply, Complex.real_smul]

lemma frobNormSq_linear_comb {N : ℕ} (a b : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (a • A + b • B) =
      a ^ 2 * frobNormSq A + 2 * a * b * frobInnerRe A B + b ^ 2 * frobNormSq B := by
  rw [frobNormSq_eq_re_trace_star_mul, star_add, star_real_smul_mat, star_real_smul_mat]
  have hexp :
      (a • star A + b • star B) * (a • A + b • B) =
        (a * a) • (star A * A) + (a * b) • (star A * B) +
        ((b * a) • (star B * A) + (b * b) • (star B * B)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, mul_comm b a]
    abel
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul]
  change (a * a) * frobInnerRe A A + (a * b) * frobInnerRe A B +
      ((b * a) * frobInnerRe B A + (b * b) * frobInnerRe B B) = _
  rw [frobInnerRe_self, frobInnerRe_self, frobInnerRe_comm B A]
  ring

/-- Weighted unitary-invariant Frobenius Young inequality:
    for all matrices `P, Q`, `W ∈ SU(N)`, and `t > 0`,
    `|Re Tr(P† W Q)| ≤ (1 / 2) (t ‖P‖_F² + t⁻¹ ‖Q‖_F²)`. -/
theorem abs_re_trace_star_mul_sun_mul_le_young {N : ℕ}
    (P Q : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) {t : ℝ} (ht : 0 < t) :
    |(Matrix.trace (star P * W.1 * Q)).re| ≤
      (1 / 2 : ℝ) * (t * frobNormSq P + t⁻¹ * frobNormSq Q) := by
  rw [Matrix.mul_assoc]
  have hcs := abs_re_trace_mul_le_sqrt_frobNormSq (star P) (W.1 * Q)
  rw [frobNormSq_star, frobNormSq_sun_mul W Q] at hcs
  have hP : 0 ≤ frobNormSq P := frobNormSq_nonneg P
  have hQ : 0 ≤ frobNormSq Q := frobNormSq_nonneg Q
  have hsq : 0 ≤ (t * Real.sqrt (frobNormSq P) - Real.sqrt (frobNormSq Q)) ^ 2 := sq_nonneg _
  have hmul : 2 * t * (Real.sqrt (frobNormSq P) * Real.sqrt (frobNormSq Q)) ≤
      t ^ 2 * frobNormSq P + frobNormSq Q := by
    have h1 : (t * Real.sqrt (frobNormSq P)) ^ 2 = t ^ 2 * frobNormSq P := by
      rw [mul_pow, Real.sq_sqrt hP]
    have h2 : (Real.sqrt (frobNormSq Q)) ^ 2 = frobNormSq Q := Real.sq_sqrt hQ
    nlinarith
  have hyoung : Real.sqrt (frobNormSq P) * Real.sqrt (frobNormSq Q) ≤
      (1 / 2 : ℝ) * (t * frobNormSq P + t⁻¹ * frobNormSq Q) := by
    have h2t : 0 < 2 * t := by linarith
    have hrhs : (t ^ 2 * frobNormSq P + frobNormSq Q) / (2 * t) =
        (1 / 2 : ℝ) * (t * frobNormSq P + t⁻¹ * frobNormSq Q) := by
      field_simp [ht.ne']
    rw [← hrhs, le_div_iff₀ h2t]
    linarith
  exact hcs.trans hyoung

/-! ## 2. Exact All-`N` 2-Term Corner Pair Bound & General `k`-Link Orthant Bound -/

/-- Unnormalized single-corner quadratic form:
    `qCornerRaw A B W = (1 / 2) Re Tr(A† W A) + (1 / 2) Re Tr(B† W B) - 2 Re Tr(A† W B)`. -/
def qCornerRaw {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace (star A * W.1 * A)).re +
  (1 / 2 : ℝ) * (Matrix.trace (star B * W.1 * B)).re -
  2 * (Matrix.trace (star A * W.1 * B)).re

/-- Normalized single-corner quadratic form `qCorner A B W = (1 / N) * qCornerRaw A B W`. -/
def qCorner {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) : ℝ :=
  ((1 : ℝ) / (N : ℝ)) * qCornerRaw A B W

/-- Exact 2-term matrix factorization of `qCornerRaw`:
    `qCornerRaw A B W = (1/2) Re Tr(A† W (A - 2 B)) + (1/2) Re Tr((-2 A + B)† W B)`. -/
lemma qCornerRaw_eq_two_terms {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) :
    qCornerRaw A B W =
      (1 / 2 : ℝ) * (Matrix.trace (star A * W.1 * ((1 : ℝ) • A + (-2 : ℝ) • B))).re +
      (1 / 2 : ℝ) * (Matrix.trace (star ((-2 : ℝ) • A + (1 : ℝ) • B) * W.1 * B)).re := by
  unfold qCornerRaw
  have h1 : star A * W.1 * ((1 : ℝ) • A + (-2 : ℝ) • B) =
      star A * W.1 * A + (-2 : ℝ) • (star A * W.1 * B) := by
    rw [Matrix.mul_add, one_smul, Matrix.mul_smul]
  have h2 : star ((-2 : ℝ) • A + (1 : ℝ) • B) * W.1 * B =
      (-2 : ℝ) • (star A * W.1 * B) + star B * W.1 * B := by
    rw [star_add, star_real_smul_mat, one_smul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul]
  rw [h1, h2]
  simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul]
  ring

/-- **Exact All-`N` 2-Term Explicit Frobenius Young Corner Pair Bound**:
    for all `A, B ∈ M_N(ℂ)`, `W ∈ SU(N)`, and `s > 0` (`s = √r`),
    `|qCornerRaw A B W| ≤ ((s² + 5) / (4 s)) (‖A‖_F² + ‖B‖_F²) - (2 / s) Re⟨A, B⟩_F`. -/
theorem abs_qCornerRaw_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (W : SUN N)
    {s : ℝ} (hs : 0 < s) :
    |qCornerRaw A B W| ≤
      ((s ^ 2 + 5) / (4 * s)) * (frobNormSq A + frobNormSq B) -
        (2 / s) * frobInnerRe A B := by
  rw [qCornerRaw_eq_two_terms]
  have htri := abs_add_le
    ((1 / 2 : ℝ) * (Matrix.trace (star A * W.1 * ((1 : ℝ) • A + (-2 : ℝ) • B))).re)
    ((1 / 2 : ℝ) * (Matrix.trace (star ((-2 : ℝ) • A + (1 : ℝ) • B) * W.1 * B)).re)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
  have hy1 := abs_re_trace_star_mul_sun_mul_le_young A ((1 : ℝ) • A + (-2 : ℝ) • B) W hs
  have hy2 := abs_re_trace_star_mul_sun_mul_le_young ((-2 : ℝ) • A + (1 : ℝ) • B) B W
    (inv_pos.mpr hs)
  rw [inv_inv] at hy2
  have hn1 := frobNormSq_linear_comb (1 : ℝ) (-2 : ℝ) A B
  have hn2 := frobNormSq_linear_comb (-2 : ℝ) (1 : ℝ) A B
  rw [hn1] at hy1
  rw [hn2] at hy2
  have hsum :
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (s * frobNormSq A +
        s⁻¹ * ((1 : ℝ) ^ 2 * frobNormSq A + 2 * 1 * (-2) * frobInnerRe A B +
          (-2 : ℝ) ^ 2 * frobNormSq B))) +
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (s⁻¹ * ((-2 : ℝ) ^ 2 * frobNormSq A +
        2 * (-2) * 1 * frobInnerRe A B + (1 : ℝ) ^ 2 * frobNormSq B) +
        s * frobNormSq B)) =
      ((s ^ 2 + 5) / (4 * s)) * (frobNormSq A + frobNormSq B) -
        (2 / s) * frobInnerRe A B := by
    field_simp [hs.ne']
    ring
  linarith

/-- Expansion of the squared Frobenius norm of a `Fin k` matrix sum into diagonal plus `2 ×` strict pairs. -/
lemma frobNormSq_fin_sum {N k : ℕ} (A : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (∑ i : Fin k, A i) =
      ∑ i : Fin k, frobNormSq (A i) +
        2 * ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
          frobInnerRe (A p.1) (A p.2) := by
  have htot : frobNormSq (∑ i : Fin k, A i) =
      ∑ p : Fin k × Fin k, frobInnerRe (A p.1) (A p.2) := by
    rw [frobNormSq_eq_re_trace_star_mul, star_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rfl
  rw [htot]
  let S_eq := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2)
  let S_ne := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => ¬ p.1 = p.2)
  let S_lt := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)
  let S_gt := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.2 < p.1)
  have hsplit1 : (∑ p : Fin k × Fin k, frobInnerRe (A p.1) (A p.2)) =
      (∑ p ∈ S_eq, frobInnerRe (A p.1) (A p.2)) + (∑ p ∈ S_ne, frobInnerRe (A p.1) (A p.2)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin k × Fin k => p.1 = p.2) _).symm
  have hSne_eq : S_ne = S_lt ∪ S_gt := by
    ext p
    simp only [S_ne, S_lt, S_gt, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdiag : (∑ p ∈ S_eq, frobInnerRe (A p.1) (A p.2)) = ∑ i : Fin k, frobNormSq (A i) := by
    symm
    refine Finset.sum_nbij (fun i => (i, i)) ?_ ?_ ?_ ?_
    · intro i _; simp [S_eq]
    · intro i _ j _ h; exact (Prod.mk.inj h).1
    · intro p hp
      simp only [Finset.mem_coe, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.1, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      cases p
      exact Prod.ext rfl hp
    · intro i _; exact (frobInnerRe_self (A i)).symm
  have hswap : (∑ p ∈ S_gt, frobInnerRe (A p.1) (A p.2)) =
      ∑ p ∈ S_lt, frobInnerRe (A p.1) (A p.2) := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _ q _ h; exact Prod.swap_injective h
    · intro p hp
      simp only [Finset.mem_coe, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_coe, S_gt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp
    · intro p _; exact frobInnerRe_comm (A p.1) (A p.2)
  rw [hsplit1, hdiag, hSne_eq, Finset.sum_union hdisj, hswap]
  ring

/-- Combinatorial identity: summing `f i + f j` over all strict pairs `i < j` in `Fin k`
    yields `(k - 1) * ∑ i, f i`. -/
lemma sum_pair_add_eq {k : ℕ} (f : Fin k → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
      (f p.1 + f p.2) =
    ((k : ℝ) - 1) * ∑ i : Fin k, f i := by
  let S_eq := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2)
  let S_ne := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => ¬ p.1 = p.2)
  let S_lt := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)
  let S_gt := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.2 < p.1)
  have hswap : (∑ p ∈ S_lt, f p.2) = ∑ p ∈ S_gt, f p.1 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _ q _ h; exact Prod.swap_injective h
    · intro p hp
      simp only [Finset.mem_coe, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_coe, S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp
    · intro p _; rfl
  have hSne_eq : S_ne = S_lt ∪ S_gt := by
    ext p
    simp only [S_ne, S_lt, S_gt, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hsplit : (∑ p : Fin k × Fin k, f p.1) =
      (∑ p ∈ S_eq, f p.1) + (∑ p ∈ S_ne, f p.1) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin k × Fin k => p.1 = p.2) _).symm
  have htot : (∑ p : Fin k × Fin k, f p.1) = (k : ℝ) * ∑ i : Fin k, f i := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  have hdiag : (∑ p ∈ S_eq, f p.1) = ∑ i : Fin k, f i := by
    symm
    refine Finset.sum_nbij (fun i => (i, i)) ?_ ?_ ?_ ?_
    · intro i _; simp [S_eq]
    · intro i _ j _ h; exact (Prod.mk.inj h).1
    · intro p hp
      simp only [Finset.mem_coe, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.1, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      cases p
      exact Prod.ext rfl hp
    · intro i _; rfl
  have hlhs : (∑ p ∈ S_lt, (f p.1 + f p.2)) = ∑ p ∈ S_ne, f p.1 := by
    rw [Finset.sum_add_distrib, hswap, hSne_eq, Finset.sum_union hdisj]
  linarith

/-- **Sharp General `k`-Link Orthant Corner Bound (with boundary-zero mask)**:
    for any `k ≥ 2`, `A : Fin k → su(N)`, arbitrary `W : Fin k → Fin k → SU(N)`, and any
    mask predicate `P` that can be false only when one of the two incident vectors vanishes,
    `∑_{i < j} (if P i j then |qCornerRaw (A i) (A j) (W i j)| else 0) ≤ (√((k - 1)(5k - 1)) / 4) ∑_i g₁(A i)`. -/
theorem sum_orthantCorner_masked_le {N k : ℕ} (hk : 2 ≤ k)
    (A : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i, LoopEquations.IsInsuN (A i))
    (W : Fin k → Fin k → SUN N)
    (P : Fin k → Fin k → Prop) [DecidableRel P]
    (hP : ∀ i j, ¬ P i j → A i = 0 ∨ A j = 0) :
    ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
      (if P p.1 p.2 then |qCornerRaw (A p.1) (A p.2) (W p.1 p.2)| else 0) ≤
      (Real.sqrt (((k : ℝ) - 1) * (5 * (k : ℝ) - 1)) / 4) *
        ∑ i : Fin k, g1NormSq (A i) := by
  let S_lt := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h5k1_pos : (0 : ℝ) < 5 * (k : ℝ) - 1 := by linarith
  let r : ℝ := (5 * (k : ℝ) - 1) / ((k : ℝ) - 1)
  have hr_pos : 0 < r := div_pos h5k1_pos hk1_pos
  let s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hs_sq : s ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hterm : ∀ p ∈ S_lt,
      (if P p.1 p.2 then |qCornerRaw (A p.1) (A p.2) (W p.1 p.2)| else 0) ≤
        ((s ^ 2 + 5) / (4 * s)) * (frobNormSq (A p.1) + frobNormSq (A p.2)) -
          (2 / s) * frobInnerRe (A p.1) (A p.2) := by
    intro p _
    split_ifs with hp
    · exact abs_qCornerRaw_le (A p.1) (A p.2) (W p.1 p.2) hs_pos
    · rcases hP p.1 p.2 hp with h0 | h0
      · rw [h0, frobInnerRe_zero_left, mul_zero, sub_zero]
        exact mul_nonneg (by positivity) (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
      · rw [h0, frobInnerRe_zero_right, mul_zero, sub_zero]
        exact mul_nonneg (by positivity) (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
  have hsum1 :
      (∑ p ∈ S_lt, (if P p.1 p.2 then |qCornerRaw (A p.1) (A p.2) (W p.1 p.2)| else 0)) ≤
      ((s ^ 2 + 5) / (4 * s)) * (((k : ℝ) - 1) * ∑ i : Fin k, frobNormSq (A i)) -
        (2 / s) * ∑ p ∈ S_lt, frobInnerRe (A p.1) (A p.2) := by
    calc ∑ p ∈ S_lt, (if P p.1 p.2 then |qCornerRaw (A p.1) (A p.2) (W p.1 p.2)| else 0)
        ≤ ∑ p ∈ S_lt,
            (((s ^ 2 + 5) / (4 * s)) * (frobNormSq (A p.1) + frobNormSq (A p.2)) -
              (2 / s) * frobInnerRe (A p.1) (A p.2)) := Finset.sum_le_sum hterm
      _ = ((s ^ 2 + 5) / (4 * s)) * (∑ p ∈ S_lt, (frobNormSq (A p.1) + frobNormSq (A p.2))) -
            (2 / s) * ∑ p ∈ S_lt, frobInnerRe (A p.1) (A p.2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [sum_pair_add_eq (fun i => frobNormSq (A i))]
  have hinner_ge : -(∑ i : Fin k, frobNormSq (A i)) ≤
      2 * ∑ p ∈ S_lt, frobInnerRe (A p.1) (A p.2) := by
    have hnn := frobNormSq_nonneg (∑ i : Fin k, A i)
    rw [frobNormSq_fin_sum A] at hnn
    linarith
  have hneg_inner : -(2 / s) * ∑ p ∈ S_lt, frobInnerRe (A p.1) (A p.2) ≤
      (1 / s) * ∑ i : Fin k, frobNormSq (A i) := by
    have h1 := mul_le_mul_of_nonneg_left hinner_ge (by positivity : (0 : ℝ) ≤ 1 / s)
    have hl : (1 / s) * -(∑ i : Fin k, frobNormSq (A i)) =
        -((1 / s) * ∑ i : Fin k, frobNormSq (A i)) := by ring
    have hr : (1 / s) * (2 * ∑ p ∈ S_lt, frobInnerRe (A p.1) (A p.2)) =
        (2 / s) * ∑ p ∈ S_lt, frobInnerRe (A p.1) (A p.2) := by ring
    linarith
  have hcoeff : ((s ^ 2 + 5) / (4 * s)) * ((k : ℝ) - 1) + (1 / s) =
      Real.sqrt (((k : ℝ) - 1) * (5 * (k : ℝ) - 1)) / 2 := by
    have hnum : ((s ^ 2 + 5) / (4 * s)) * ((k : ℝ) - 1) + (1 / s) =
        (2 * (5 * (k : ℝ) - 1)) / (4 * s) := by
      rw [hs_sq]
      dsimp only [r]
      field_simp [hs_pos.ne', hk1_pos.ne']
      ring
    rw [hnum]
    have hmul_sqrt : Real.sqrt (((k : ℝ) - 1) * (5 * (k : ℝ) - 1)) * s = 5 * (k : ℝ) - 1 := by
      dsimp only [s, r]
      rw [← Real.sqrt_mul (mul_nonneg hk1_pos.le h5k1_pos.le)]
      have hprod : ((k : ℝ) - 1) * (5 * (k : ℝ) - 1) * ((5 * (k : ℝ) - 1) / ((k : ℝ) - 1)) =
          (5 * (k : ℝ) - 1) ^ 2 := by
        field_simp [hk1_pos.ne']
      rw [hprod, Real.sqrt_sq h5k1_pos.le]
    have h4s : 4 * s ≠ 0 := by positivity
    rw [div_eq_div_iff h4s (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hfrob_eq_g1 : ∑ i : Fin k, frobNormSq (A i) = (1 / 2 : ℝ) * ∑ i : Fin k, g1NormSq (A i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [g1NormSq_eq_two_mul_frobNormSq (hA i)]
    ring
  calc ∑ p ∈ S_lt, (if P p.1 p.2 then |qCornerRaw (A p.1) (A p.2) (W p.1 p.2)| else 0)
      ≤ ((s ^ 2 + 5) / (4 * s)) * (((k : ℝ) - 1) * ∑ i : Fin k, frobNormSq (A i)) +
          (1 / s) * ∑ i : Fin k, frobNormSq (A i) := by linarith
    _ = (((s ^ 2 + 5) / (4 * s)) * ((k : ℝ) - 1) + (1 / s)) * ∑ i : Fin k, frobNormSq (A i) := by
        ring
    _ = (Real.sqrt (((k : ℝ) - 1) * (5 * (k : ℝ) - 1)) / 2) *
          ((1 / 2 : ℝ) * ∑ i : Fin k, g1NormSq (A i)) := by rw [hcoeff, hfrob_eq_g1]
    _ = (Real.sqrt (((k : ℝ) - 1) * (5 * (k : ℝ) - 1)) / 4) * ∑ i : Fin k, g1NormSq (A i) := by
        ring

/-- Unmasked sharp general `k`-link orthant corner bound (in normalized `qCorner` form,
    reusable across 3D axial and 4D unfixed analyses). -/
theorem sum_orthantCorner_le {N k : ℕ} (hk : 2 ≤ k)
    (A : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i, LoopEquations.IsInsuN (A i))
    (W : Fin k → Fin k → SUN N) :
    ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
      |qCorner (A p.1) (A p.2) (W p.1 p.2)| ≤
      (Real.sqrt (((k : ℝ) - 1) * (5 * (k : ℝ) - 1)) / (4 * (N : ℝ))) *
        ∑ i : Fin k, g1NormSq (A i) := by
  have hraw := sum_orthantCorner_masked_le hk A hA W (fun _ _ => True) (fun _ _ h => absurd trivial h)
  simp only [↓reduceIte] at hraw
  have hN_nn : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
  calc ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
        |qCorner (A p.1) (A p.2) (W p.1 p.2)|
      = ((1 : ℝ) / (N : ℝ)) *
          ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
            |qCornerRaw (A p.1) (A p.2) (W p.1 p.2)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold qCorner
        rw [abs_mul, abs_of_nonneg hN_nn]
    _ ≤ ((1 : ℝ) / (N : ℝ)) *
          ((Real.sqrt (((k : ℝ) - 1) * (5 * (k : ℝ) - 1)) / 4) * ∑ i : Fin k, g1NormSq (A i)) :=
        mul_le_mul_of_nonneg_left hraw hN_nn
    _ = _ := by ring

/-- Exact 3-link orthant corner specialization (`k = 3`, sharp constant `√7 / (2 N)`). -/
theorem sum_orthantCorner_le_three {N : ℕ}
    (A : Fin 3 → Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i, LoopEquations.IsInsuN (A i))
    (W : Fin 3 → Fin 3 → SUN N) :
    ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2),
      |qCorner (A p.1) (A p.2) (W p.1 p.2)| ≤
      (Real.sqrt 7 / (2 * (N : ℝ))) * ∑ i : Fin 3, g1NormSq (A i) := by
  have h := sum_orthantCorner_le (k := 3) (by decide) A hA W
  push_cast at h
  have h28 : Real.sqrt (((3 : ℝ) - 1) * (5 * (3 : ℝ) - 1)) = 2 * Real.sqrt 7 := by
    have hrew : ((3 : ℝ) - 1) * (5 * (3 : ℝ) - 1) = (2 : ℝ) ^ 2 * 7 := by norm_num
    rw [hrew, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h28] at h
  have hsimp : 2 * Real.sqrt 7 / (4 * (N : ℝ)) = Real.sqrt 7 / (2 * (N : ℝ)) := by ring
  rwa [hsimp] at h

/-- Exact 4-link masked orthant corner specialization (`k = 4`, sharp constant `√57 / 4`). -/
theorem sum_orthantCorner_masked_le_four {N : ℕ}
    (A : Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i, LoopEquations.IsInsuN (A i))
    (W : Fin 4 → Fin 4 → SUN N)
    (P : Fin 4 → Fin 4 → Prop) [DecidableRel P]
    (hP : ∀ i j, ¬ P i j → A i = 0 ∨ A j = 0) :
    ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2),
      (if P p.1 p.2 then |qCornerRaw (A p.1) (A p.2) (W p.1 p.2)| else 0) ≤
      (Real.sqrt 57 / 4) * ∑ i : Fin 4, g1NormSq (A i) := by
  have h := sum_orthantCorner_masked_le (k := 4) (by decide) A hA W P hP
  push_cast at h
  have h57 : ((4 : ℝ) - 1) * (5 * (4 : ℝ) - 1) = 57 := by norm_num
  rwa [h57] at h

/-! ## 3. Endpoint-Transported Tangent Vectors & Exact Single-Plaquette Corner Decomposition -/

/-- Shift site `v` by `+e_ρ` (`s = true`) or `-e_ρ` (`s = false`). -/
def signedShift (v : Site) (ρ : Fin 4) (s : Bool) : Site :=
  if s then shiftSite v ρ else unshiftSite v ρ

/-- The oriented box link incident to `v` in direction `+ρ` (`s = true`) or `-ρ` (`s = false`). -/
def signedLink (v : Site) (ρ : Fin 4) (s : Bool) : Link :=
  if s then ⟨v, ρ⟩ else ⟨unshiftSite v ρ, ρ⟩

/-- Directed `SU(N)` parallel transport leaving `v` along `(ρ, s)`. -/
def directedLink {N : ℕ} (V : GaugeConfig N) (v : Site) (ρ : Fin 4) (s : Bool) : SUN N :=
  if s then V ⟨v, ρ⟩ else (V ⟨unshiftSite v ρ, ρ⟩)⁻¹

/-- Oriented corner plaquette holonomy based at `v`, traversing `(μ, sμ)`, `(ν, sν)`,
    `(μ, !sμ)`, `(ν, !sν)`. -/
def cornerHolonomy {N : ℕ} (V : GaugeConfig N) (v : Site) (μ ν : Fin 4)
    (sμ sν : Bool) : SUN N :=
  directedLink V v μ sμ *
  directedLink V (signedShift v μ sμ) ν sν *
  (directedLink V (signedShift v ν sν) μ sμ)⁻¹ *
  (directedLink V v ν sν)⁻¹

/-- Endpoint-transported tangent vector in `su(N)` at site `v` along signed direction `(ρ, s)`:
    `X_{v, +ρ} := X'(v, ρ)` and `X_{v, -ρ} := -U_{v-e_ρ, ρ}⁻¹ X'(v-e_ρ, ρ) U_{v-e_ρ, ρ}`. -/
def endpointVec {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (v : Site) (ρ : Fin 4) (s : Bool) : Matrix (Fin N) (Fin N) ℂ :=
  let V := extendBoxConfig U
  let X' := extendBoxVec X
  if s then X' ⟨v, ρ⟩
  else -(((V ⟨unshiftSite v ρ, ρ⟩)⁻¹).1 * X' ⟨unshiftSite v ρ, ρ⟩ * (V ⟨unshiftSite v ρ, ρ⟩).1)

lemma shiftSite_unshiftSite (x : Site) (μ : Fin 4) :
    shiftSite (unshiftSite x μ) μ = x := by
  funext ρ
  simp [shiftSite, unshiftSite]

lemma unshiftSite_comm (x : Site) (μ ν : Fin 4) :
    unshiftSite (unshiftSite x μ) ν = unshiftSite (unshiftSite x ν) μ := by
  funext ρ
  simp only [unshiftSite]
  ring

lemma shiftSite_unshiftSite_comm (x : Site) (μ ν : Fin 4) :
    shiftSite (unshiftSite x μ) ν = unshiftSite (shiftSite x ν) μ := by
  funext ρ
  simp only [shiftSite, unshiftSite]
  ring

lemma isInsuN_endpointVec {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ}
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (v : Site) (ρ : Fin 4) (s : Bool) :
    LoopEquations.IsInsuN (endpointVec U X v ρ s) := by
  cases s
  · simp only [endpointVec, Bool.false_eq_true, ↓reduceIte]
    have hconj := isInsuN_conj_sun (extendBoxConfig U ⟨unshiftSite v ρ, ρ⟩)⁻¹
      (isInsuN_extendBoxVec hX ⟨unshiftSite v ρ, ρ⟩)
    rw [inv_inv] at hconj
    exact isInsuN_neg hconj
  · exact isInsuN_extendBoxVec hX ⟨v, ρ⟩

lemma endpointVec_eq_zero_of_not_mem {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (v : Site) (ρ : Fin 4) (s : Bool) (hnot : signedLink v ρ s ∉ Λ.boxLinks) :
    endpointVec U X v ρ s = 0 := by
  cases s
  · simp only [signedLink, Bool.false_eq_true, ↓reduceIte] at hnot
    simp only [endpointVec, Bool.false_eq_true, ↓reduceIte, extendBoxVec, hnot, ↓reduceDIte,
      Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  · simp only [signedLink, ↓reduceIte] at hnot
    simp only [endpointVec, ↓reduceIte, extendBoxVec, hnot, ↓reduceDIte]

lemma g1NormSq_endpointVec {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ}
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (v : Site) (ρ : Fin 4) (s : Bool) :
    g1NormSq (endpointVec U X v ρ s) = g1NormSq (extendBoxVec X (signedLink v ρ s)) := by
  cases s
  · have his := isInsuN_endpointVec U hX v ρ false
    rw [g1NormSq_eq_two_mul_frobNormSq his,
      g1NormSq_eq_two_mul_frobNormSq (isInsuN_extendBoxVec hX _)]
    simp only [endpointVec, signedLink, Bool.false_eq_true, ↓reduceIte]
    rw [frobNormSq_neg]
    have hconj := frobNormSq_conj_sun (extendBoxConfig U ⟨unshiftSite v ρ, ρ⟩)⁻¹
      (extendBoxVec X ⟨unshiftSite v ρ, ρ⟩)
    rw [inv_inv] at hconj
    rw [hconj]
  · rfl

/-- The four corner sites of a plaquette `p` indexed by `(sμ, sν) : Bool × Bool`. -/
def plaqCornerSite (p : Plaquette) (sμ sν : Bool) : Site :=
  match sμ, sν with
  | true, true   => p.site
  | false, true  => shiftSite p.site p.dir1
  | false, false => shiftSite (shiftSite p.site p.dir1) p.dir2
  | true, false  => shiftSite p.site p.dir2

/-- Compact corner quadratic form for plaquette `p` at corner `(sμ, sν)`. -/
def plaqCornerVal {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette) (sμ sν : Bool) : ℝ :=
  qCornerRaw
    (endpointVec U X (plaqCornerSite p sμ sν) p.dir1 sμ)
    (endpointVec U X (plaqCornerSite p sμ sν) p.dir2 sν)
    (cornerHolonomy (extendBoxConfig U) (plaqCornerSite p sμ sν) p.dir1 p.dir2 sμ sν)

-- Abstract group-theoretic cyclic plaquette holonomy identities (avoiding `SUN` unfolding in `group`)
private lemma grp_w1 {G : Type*} [Group G] (g1 g2 g3 g4 : G) :
    g1⁻¹ * g4 * g3 * g2⁻¹ = (g1⁻¹ * (g1 * g2 * g3⁻¹ * g4⁻¹) * g1)⁻¹ := by group

private lemma grp_w2 {G : Type*} [Group G] (g1 g2 g3 g4 : G) :
    g3⁻¹ * g4⁻¹ * g1 * g2 = (g1 * g2)⁻¹ * (g1 * g2 * g3⁻¹ * g4⁻¹) * (g1 * g2) := by group

private lemma grp_w3 {G : Type*} [Group G] (g1 g2 g3 g4 : G) :
    g3 * g2⁻¹ * g1⁻¹ * g4 = (g4⁻¹ * (g1 * g2 * g3⁻¹ * g4⁻¹) * g4)⁻¹ := by group

private lemma grp_w2_w1 {G : Type*} [Group G] (g1 g2 Up : G) :
    (g1 * g2)⁻¹ * Up * (g1 * g2) = g2⁻¹ * (g1⁻¹ * Up * g1) * g2 := by group

private lemma grp_w2_w3 {G : Type*} [Group G] (g1 g2 g3 g4 : G) :
    (g1 * g2)⁻¹ * (g1 * g2 * g3⁻¹ * g4⁻¹) * (g1 * g2) =
      g3⁻¹ * (g4⁻¹ * (g1 * g2 * g3⁻¹ * g4⁻¹) * g4) * g3 := by group

private lemma grp_w3_fac {G : Type*} [Group G] (g1 g2 g3 g4 : G) :
    g4⁻¹ * (g1 * g2 * g3⁻¹ * g4⁻¹) * g4 = g4⁻¹ * (g1 * g2 * g3⁻¹) := by group

private lemma grp_inv_prod3 {G : Type*} [Group G] (g1 g2 g3 : G) :
    (g1 * g2 * g3⁻¹)⁻¹ = g3 * (g1 * g2)⁻¹ := by group

private lemma grp_inv_prod3' {G : Type*} [Group G] (g1 g2 g3 : G) :
    (g1 * g2 * g3⁻¹)⁻¹ = g3 * g2⁻¹ * g1⁻¹ := by group

private lemma grp_w2_expand {G : Type*} [Group G] (g1 g2 Up : G) :
    (g1 * g2)⁻¹ * Up * (g1 * g2) = g2⁻¹ * g1⁻¹ * Up * g1 * g2 := by group

private lemma grp_u_fac {G : Type*} [Group G] (g1 g2 g3 g4 : G) :
    (g1 * g2 * g3⁻¹)⁻¹ * (g1 * g2 * g3⁻¹ * g4⁻¹) = g4⁻¹ := by group

private lemma sun_mul_inv_coe {N : ℕ} (g : SUN N) : g.1 * (g⁻¹).1 = 1 := by
  change (g * g⁻¹).1 = 1
  rw [mul_inv_cancel]; rfl

private lemma sun_inv_mul_coe {N : ℕ} (g : SUN N) : (g⁻¹).1 * g.1 = 1 := by
  change (g⁻¹ * g).1 = 1
  rw [inv_mul_cancel]; rfl

private lemma re_trace_star_mul_sun_mul_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : LoopEquations.IsInsuN A) (W : SUN N) :
    (Matrix.trace (star A * W.1 * A)).re = -(Matrix.trace (A * A * W.1)).re := by
  rw [hA.1, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re,
    Matrix.mul_assoc, Matrix.trace_mul_comm A (W.1 * A), Matrix.mul_assoc,
    Matrix.trace_mul_comm W.1 (A * A)]

private lemma re_trace_star_mul_sun_inv_mul {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) :
    (Matrix.trace (star A * (W⁻¹).1 * B)).re = (Matrix.trace (star B * W.1 * A)).re := by
  rw [← re_trace_star (star A * (W⁻¹).1 * B)]
  have hinv : (W⁻¹).1 = star W.1 := rfl
  rw [hinv, star_mul, star_mul, star_star, star_star, Matrix.mul_assoc]

private lemma re_trace_star_mul_sun_inv_mul_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : LoopEquations.IsInsuN A) (W : SUN N) :
    (Matrix.trace (star A * (W⁻¹).1 * A)).re = -(Matrix.trace (A * A * W.1)).re := by
  rw [re_trace_star_mul_sun_inv_mul, re_trace_star_mul_sun_mul_self hA W]

private lemma trace_conj_inv_diag {N : ℕ} (g W : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace ((((g⁻¹).1 * M * g.1) * ((g⁻¹).1 * M * g.1)) * ((g⁻¹).1 * W.1 * g.1)) =
      Matrix.trace (M * M * W.1) := by
  have h1 : (((g⁻¹).1 * M * g.1) * ((g⁻¹).1 * M * g.1)) * ((g⁻¹).1 * W.1 * g.1) =
      (g⁻¹).1 * (M * M * W.1) * g.1 := by
    calc (((g⁻¹).1 * M * g.1) * ((g⁻¹).1 * M * g.1)) * ((g⁻¹).1 * W.1 * g.1)
        = (g⁻¹).1 * M * (g.1 * (g⁻¹).1) * M * (g.1 * (g⁻¹).1) * W.1 * g.1 := by
            simp only [Matrix.mul_assoc]
      _ = (g⁻¹).1 * (M * M * W.1) * g.1 := by
            rw [sun_mul_inv_coe, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm ((g⁻¹).1 * (M * M * W.1)) g.1, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, sun_mul_inv_coe, Matrix.one_mul]

private lemma trace_conj_diag {N : ℕ} (g W : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace ((g.1 * M * (g⁻¹).1) * (g.1 * M * (g⁻¹).1) * W.1) =
      Matrix.trace (M * M * ((g⁻¹).1 * W.1 * g.1)) := by
  have h := trace_conj_inv_diag g⁻¹ (g⁻¹ * W * g) M
  have hinv : ((g⁻¹)⁻¹ : SUN N) = g := inv_inv g
  have hW : g.1 * (g⁻¹ * W * g).1 * (g⁻¹).1 = W.1 := by
    change (g * (g⁻¹ * W * g) * g⁻¹).1 = W.1
    simp [mul_assoc]
  have hW' : (g⁻¹ * W * g).1 = (g⁻¹).1 * W.1 * g.1 := rfl
  rw [hinv] at h
  rw [← hW']
  have hstep : Matrix.trace (g.1 * M * (g⁻¹).1 * (g.1 * M * (g⁻¹).1) *
      (g.1 * (g⁻¹ * W * g).1 * (g⁻¹).1)) =
      Matrix.trace (M * M * (g⁻¹ * W * g).1) := h
  rw [hW] at hstep
  exact hstep

private lemma plaqCornerVal_tt {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (p : Plaquette) :
    plaqCornerVal U X p true true =
      (1 / 2 : ℝ) * (-(Matrix.trace (plaqPT1 U X p * plaqPT1 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re) +
      (1 / 2 : ℝ) * (-(Matrix.trace (plaqPT4 U X p * plaqPT4 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re) -
      2 * (Matrix.trace (plaqPT1 U X p * plaqPT4 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re := by
  let V := extendBoxConfig U
  let X1 := extendBoxVec X ⟨p.site, p.dir1⟩
  let X4 := extendBoxVec X ⟨p.site, p.dir2⟩
  let Up := plaquetteHolonomy V p
  have hX1 : LoopEquations.IsInsuN X1 := isInsuN_extendBoxVec hX _
  have hX4 : LoopEquations.IsInsuN X4 := isInsuN_extendBoxVec hX _
  have hW0 : cornerHolonomy V (plaqCornerSite p true true) p.dir1 p.dir2 true true = Up := rfl
  have hD1 : (Matrix.trace (star X1 * Up.1 * X1)).re = -(Matrix.trace (plaqPT1 U X p * plaqPT1 U X p * Up.1)).re :=
    re_trace_star_mul_sun_mul_self hX1 Up
  have hD4 : (Matrix.trace (star X4 * Up.1 * X4)).re = -(Matrix.trace (plaqPT4 U X p * plaqPT4 U X p * Up.1)).re := by
    rw [re_trace_star_mul_sun_mul_self hX4 Up]
    refine congrArg Neg.neg (congrArg Complex.re ?_)
    have hY4sq : plaqPT4 U X p * plaqPT4 U X p * Up.1 = Up.1 * (X4 * X4) := by
      unfold plaqPT4
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      simp only [Matrix.mul_assoc]
      change Up.1 * (X4 * ((Up⁻¹).1 * (Up.1 * (X4 * ((Up⁻¹).1 * Up.1))))) = Up.1 * (X4 * X4)
      rw [sun_inv_mul_coe, Matrix.mul_one, ← Matrix.mul_assoc (Up⁻¹).1 Up.1, sun_inv_mul_coe,
        Matrix.one_mul]
    rw [hY4sq, Matrix.trace_mul_comm]
  have hC0 : (Matrix.trace (star X1 * Up.1 * X4)).re =
      (Matrix.trace (plaqPT1 U X p * plaqPT4 U X p * Up.1)).re := by
    refine congrArg Complex.re ?_
    rw [hX1.1]
    have hY4U : plaqPT4 U X p * Up.1 = -(Up.1 * X4) := by
      unfold plaqPT4
      change -(Up.1 * X4 * (Up⁻¹).1) * Up.1 = -(Up.1 * X4)
      rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, sun_inv_mul_coe, Matrix.mul_one]
    have heq : plaqPT1 U X p * plaqPT4 U X p * Up.1 = -X1 * Up.1 * X4 := by
      rw [Matrix.mul_assoc, hY4U, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
      rfl
    rw [heq]
  unfold plaqCornerVal qCornerRaw
  rw [hW0]
  change (1 / 2 : ℝ) * (Matrix.trace (star X1 * Up.1 * X1)).re +
    (1 / 2 : ℝ) * (Matrix.trace (star X4 * Up.1 * X4)).re -
    2 * (Matrix.trace (star X1 * Up.1 * X4)).re = _
  rw [hD1, hD4, hC0]

private lemma plaqCornerVal_ft {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (p : Plaquette) :
    plaqCornerVal U X p false true =
      (1 / 2 : ℝ) * (-(Matrix.trace (plaqPT1 U X p * plaqPT1 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re) +
      (1 / 2 : ℝ) * (-(Matrix.trace (plaqPT2 U X p * plaqPT2 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re) -
      2 * (Matrix.trace (plaqPT1 U X p * plaqPT2 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re := by
  let V := extendBoxConfig U
  let g1 : SUN N := V ⟨p.site, p.dir1⟩
  let g2 : SUN N := V ⟨shiftSite p.site p.dir1, p.dir2⟩
  let g3 : SUN N := V ⟨shiftSite p.site p.dir2, p.dir1⟩
  let g4 : SUN N := V ⟨p.site, p.dir2⟩
  let X1 := extendBoxVec X ⟨p.site, p.dir1⟩
  let X2 := extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩
  let Up : SUN N := plaquetteHolonomy V p
  let W1 : SUN N := g1⁻¹ * Up * g1
  have hX1 : LoopEquations.IsInsuN X1 := isInsuN_extendBoxVec hX _
  have hX2 : LoopEquations.IsInsuN X2 := isInsuN_extendBoxVec hX _
  have hW1 : cornerHolonomy V (plaqCornerSite p false true) p.dir1 p.dir2 false true = W1⁻¹ := by
    unfold cornerHolonomy directedLink signedShift plaqCornerSite
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsh : unshiftSite (shiftSite (shiftSite p.site p.dir1) p.dir2) p.dir1 =
        shiftSite p.site p.dir2 := by
      rw [shiftSite_comm, unshiftSite_shiftSite]
    rw [unshiftSite_shiftSite, hsh, inv_inv]
    exact grp_w1 g1 g2 g3 g4
  have hD1 : (Matrix.trace (star (-((g1⁻¹).1 * X1 * g1.1)) * (W1⁻¹).1 *
      (-((g1⁻¹).1 * X1 * g1.1)))).re = -(Matrix.trace (plaqPT1 U X p * plaqPT1 U X p * Up.1)).re := by
    have his : LoopEquations.IsInsuN (-((g1⁻¹).1 * X1 * g1.1)) := by
      have hc := isInsuN_conj_sun g1⁻¹ hX1
      rw [inv_inv] at hc
      exact isInsuN_neg hc
    rw [re_trace_star_mul_sun_inv_mul_self his W1]
    refine congrArg Neg.neg (congrArg Complex.re ?_)
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact trace_conj_inv_diag g1 Up X1
  have hD2 : (Matrix.trace (star X2 * (W1⁻¹).1 * X2)).re =
      -(Matrix.trace (plaqPT2 U X p * plaqPT2 U X p * Up.1)).re := by
    rw [re_trace_star_mul_sun_inv_mul_self hX2 W1]
    refine congrArg Neg.neg (congrArg Complex.re ?_)
    have hW1_coe : W1.1 = (g1⁻¹).1 * Up.1 * g1.1 := rfl
    rw [hW1_coe]
    exact (trace_conj_diag g1 Up X2).symm
  have hC1 : (Matrix.trace (star (-((g1⁻¹).1 * X1 * g1.1)) * (W1⁻¹).1 * X2)).re =
      (Matrix.trace (plaqPT1 U X p * plaqPT2 U X p * Up.1)).re := by
    rw [re_trace_star_mul_sun_inv_mul]
    refine congrArg Complex.re ?_
    rw [hX2.1, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hW1_coe : W1.1 = (g1⁻¹).1 * Up.1 * g1.1 := rfl
    rw [hW1_coe]
    have hl : X2 * ((g1⁻¹).1 * Up.1 * g1.1) * ((g1⁻¹).1 * X1 * g1.1) =
        (X2 * (g1⁻¹).1 * Up.1) * (X1 * g1.1) := by
      calc X2 * ((g1⁻¹).1 * Up.1 * g1.1) * ((g1⁻¹).1 * X1 * g1.1)
          = X2 * (g1⁻¹).1 * Up.1 * (g1.1 * (g1⁻¹).1) * X1 * g1.1 := by simp only [Matrix.mul_assoc]
        _ = (X2 * (g1⁻¹).1 * Up.1) * (X1 * g1.1) := by
            rw [sun_mul_inv_coe, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hl, Matrix.trace_mul_comm]
    unfold plaqPT1 plaqPT2
    simp only [Matrix.mul_assoc]
    rfl
  unfold plaqCornerVal qCornerRaw
  rw [hW1]
  simp only [endpointVec, plaqCornerSite, Bool.false_eq_true, ↓reduceIte, unshiftSite_shiftSite]
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg _ hD1) (congrArg _ hD2)) (congrArg _ hC1)

private lemma plaqCornerVal_ff {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (p : Plaquette) :
    plaqCornerVal U X p false false =
      (1 / 2 : ℝ) * (-(Matrix.trace (plaqPT3 U X p * plaqPT3 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re) +
      (1 / 2 : ℝ) * (-(Matrix.trace (plaqPT2 U X p * plaqPT2 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re) -
      2 * (Matrix.trace (plaqPT2 U X p * plaqPT3 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re := by
  let V := extendBoxConfig U
  let g1 : SUN N := V ⟨p.site, p.dir1⟩
  let g2 : SUN N := V ⟨shiftSite p.site p.dir1, p.dir2⟩
  let g3 : SUN N := V ⟨shiftSite p.site p.dir2, p.dir1⟩
  let g4 : SUN N := V ⟨p.site, p.dir2⟩
  let X2 := extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩
  let X3 := extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩
  let Up : SUN N := plaquetteHolonomy V p
  let W1 : SUN N := g1⁻¹ * Up * g1
  let W2 : SUN N := (g1 * g2)⁻¹ * Up * (g1 * g2)
  have hX2 : LoopEquations.IsInsuN X2 := isInsuN_extendBoxVec hX _
  have hX3 : LoopEquations.IsInsuN X3 := isInsuN_extendBoxVec hX _
  have hsh1 : unshiftSite (shiftSite (shiftSite p.site p.dir1) p.dir2) p.dir1 =
      shiftSite p.site p.dir2 := by
    rw [shiftSite_comm, unshiftSite_shiftSite]
  have hsh2 : unshiftSite (shiftSite (shiftSite p.site p.dir1) p.dir2) p.dir2 =
      shiftSite p.site p.dir1 := unshiftSite_shiftSite _ _
  have hW2 : cornerHolonomy V (plaqCornerSite p false false) p.dir1 p.dir2 false false = W2 := by
    unfold cornerHolonomy directedLink signedShift plaqCornerSite
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsh1, hsh2, unshiftSite_shiftSite, unshiftSite_shiftSite, inv_inv, inv_inv]
    exact grp_w2 g1 g2 g3 g4
  have hD2 : (Matrix.trace (star (-((g2⁻¹).1 * X2 * g2.1)) * W2.1 *
      (-((g2⁻¹).1 * X2 * g2.1)))).re = -(Matrix.trace (plaqPT2 U X p * plaqPT2 U X p * Up.1)).re := by
    have his : LoopEquations.IsInsuN (-((g2⁻¹).1 * X2 * g2.1)) := by
      have hc := isInsuN_conj_sun g2⁻¹ hX2
      rw [inv_inv] at hc
      exact isInsuN_neg hc
    rw [re_trace_star_mul_sun_mul_self his W2]
    refine congrArg Neg.neg (congrArg Complex.re ?_)
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hW2_eq : W2.1 = (g2⁻¹).1 * W1.1 * g2.1 := by
      rw [show W2 = g2⁻¹ * W1 * g2 from grp_w2_w1 g1 g2 Up]; rfl
    rw [hW2_eq, trace_conj_inv_diag g2 W1 X2]
    have hW1_coe : W1.1 = (g1⁻¹).1 * Up.1 * g1.1 := rfl
    rw [hW1_coe]
    exact (trace_conj_diag g1 Up X2).symm
  have hD3 : (Matrix.trace (star (-((g3⁻¹).1 * X3 * g3.1)) * W2.1 *
      (-((g3⁻¹).1 * X3 * g3.1)))).re = -(Matrix.trace (plaqPT3 U X p * plaqPT3 U X p * Up.1)).re := by
    have his : LoopEquations.IsInsuN (-((g3⁻¹).1 * X3 * g3.1)) := by
      have hc := isInsuN_conj_sun g3⁻¹ hX3
      rw [inv_inv] at hc
      exact isInsuN_neg hc
    rw [re_trace_star_mul_sun_mul_self his W2]
    refine congrArg Neg.neg (congrArg Complex.re ?_)
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hY3_eq : plaqPT3 U X p = -((g1 * g2).1 * ((g3⁻¹).1 * X3 * g3.1) * ((g1 * g2)⁻¹).1) := by
      unfold plaqPT3
      refine congrArg Neg.neg ?_
      have h1 : (g1 * g2 * g3⁻¹).1 = (g1 * g2).1 * (g3⁻¹).1 := rfl
      have h2 : ((g1 * g2 * g3⁻¹)⁻¹).1 = g3.1 * ((g1 * g2)⁻¹).1 := by
        rw [grp_inv_prod3 g1 g2 g3]; rfl
      change (g1 * g2 * g3⁻¹).1 * X3 * ((g1 * g2 * g3⁻¹)⁻¹).1 = _
      rw [h1, h2]
      simp only [Matrix.mul_assoc]
    rw [hY3_eq, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hW2_coe : W2.1 = ((g1 * g2)⁻¹).1 * Up.1 * (g1 * g2).1 := rfl
    rw [hW2_coe]
    exact (trace_conj_diag (g1 * g2) Up ((g3⁻¹).1 * X3 * g3.1)).symm
  have hC2 : (Matrix.trace (star (-((g3⁻¹).1 * X3 * g3.1)) * W2.1 *
      (-((g2⁻¹).1 * X2 * g2.1)))).re =
      (Matrix.trace (plaqPT2 U X p * plaqPT3 U X p * Up.1)).re := by
    refine congrArg Complex.re ?_
    have hst : star (-((g3⁻¹).1 * X3 * g3.1)) = (g3⁻¹).1 * X3 * g3.1 := by
      have his := isInsuN_conj_sun g3⁻¹ hX3
      rw [inv_inv] at his
      rw [star_neg, his.1, neg_neg]
    rw [hst, Matrix.mul_neg, Matrix.trace_neg]
    have hW2_coe : W2.1 = (g2⁻¹).1 * (g1⁻¹).1 * Up.1 * g1.1 * g2.1 := by
      rw [show W2 = g2⁻¹ * g1⁻¹ * Up * g1 * g2 from grp_w2_expand g1 g2 Up]; rfl
    rw [hW2_coe]
    have hY3_coe : plaqPT3 U X p = -(g1.1 * g2.1 * (g3⁻¹).1 * X3 * g3.1 * (g2⁻¹).1 * (g1⁻¹).1) := by
      unfold plaqPT3
      refine congrArg Neg.neg ?_
      have h1' : (g1 * g2 * g3⁻¹).1 = g1.1 * g2.1 * (g3⁻¹).1 := rfl
      have h2' : ((g1 * g2 * g3⁻¹)⁻¹).1 = g3.1 * (g2⁻¹).1 * (g1⁻¹).1 := by
        rw [grp_inv_prod3' g1 g2 g3]; rfl
      change (g1 * g2 * g3⁻¹).1 * X3 * ((g1 * g2 * g3⁻¹)⁻¹).1 = _
      rw [h1', h2']
      simp only [Matrix.mul_assoc]
    rw [hY3_coe, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
    refine congrArg Neg.neg ?_
    have hl : ((g3⁻¹).1 * X3 * g3.1) * ((g2⁻¹).1 * (g1⁻¹).1 * Up.1 * g1.1 * g2.1) *
        ((g2⁻¹).1 * X2 * g2.1) =
        ((g3⁻¹).1 * X3 * g3.1 * (g2⁻¹).1 * (g1⁻¹).1 * Up.1) * (g1.1 * X2 * g2.1) := by
      calc ((g3⁻¹).1 * X3 * g3.1) * ((g2⁻¹).1 * (g1⁻¹).1 * Up.1 * g1.1 * g2.1) *
            ((g2⁻¹).1 * X2 * g2.1)
          = (g3⁻¹).1 * X3 * g3.1 * (g2⁻¹).1 * (g1⁻¹).1 * Up.1 * g1.1 * (g2.1 * (g2⁻¹).1) * X2 * g2.1 := by
              simp only [Matrix.mul_assoc]
        _ = ((g3⁻¹).1 * X3 * g3.1 * (g2⁻¹).1 * (g1⁻¹).1 * Up.1) * (g1.1 * X2 * g2.1) := by
              rw [sun_mul_inv_coe, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hr : plaqPT2 U X p * (g1.1 * g2.1 * (g3⁻¹).1 * X3 * g3.1 * (g2⁻¹).1 * (g1⁻¹).1) * Up.1 =
        (g1.1 * X2 * g2.1) * ((g3⁻¹).1 * X3 * g3.1 * (g2⁻¹).1 * (g1⁻¹).1 * Up.1) := by
      unfold plaqPT2
      calc (g1.1 * X2 * (g1⁻¹).1) * (g1.1 * g2.1 * (g3⁻¹).1 * X3 * g3.1 * (g2⁻¹).1 * (g1⁻¹).1) * Up.1
          = g1.1 * X2 * ((g1⁻¹).1 * g1.1) * g2.1 * (g3⁻¹).1 * X3 * g3.1 * (g2⁻¹).1 * (g1⁻¹).1 * Up.1 := by
              simp only [Matrix.mul_assoc]
        _ = (g1.1 * X2 * g2.1) * ((g3⁻¹).1 * X3 * g3.1 * (g2⁻¹).1 * (g1⁻¹).1 * Up.1) := by
              rw [sun_inv_mul_coe, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hl, hr, Matrix.trace_mul_comm]
  unfold plaqCornerVal qCornerRaw
  rw [hW2]
  simp only [endpointVec, plaqCornerSite, Bool.false_eq_true, ↓reduceIte]
  rw [hsh1, hsh2]
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg _ hD3) (congrArg _ hD2)) (congrArg _ hC2)

private lemma plaqCornerVal_tf {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (p : Plaquette) :
    plaqCornerVal U X p true false =
      (1 / 2 : ℝ) * (-(Matrix.trace (plaqPT3 U X p * plaqPT3 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re) +
      (1 / 2 : ℝ) * (-(Matrix.trace (plaqPT4 U X p * plaqPT4 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re) -
      2 * (Matrix.trace (plaqPT3 U X p * plaqPT4 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re := by
  let V := extendBoxConfig U
  let g1 : SUN N := V ⟨p.site, p.dir1⟩
  let g2 : SUN N := V ⟨shiftSite p.site p.dir1, p.dir2⟩
  let g3 : SUN N := V ⟨shiftSite p.site p.dir2, p.dir1⟩
  let g4 : SUN N := V ⟨p.site, p.dir2⟩
  let X3 := extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩
  let X4 := extendBoxVec X ⟨p.site, p.dir2⟩
  let Up : SUN N := plaquetteHolonomy V p
  let W2 : SUN N := (g1 * g2)⁻¹ * Up * (g1 * g2)
  let W3 : SUN N := g4⁻¹ * Up * g4
  have hX3 : LoopEquations.IsInsuN X3 := isInsuN_extendBoxVec hX _
  have hX4 : LoopEquations.IsInsuN X4 := isInsuN_extendBoxVec hX _
  have hW3 : cornerHolonomy V (plaqCornerSite p true false) p.dir1 p.dir2 true false = W3⁻¹ := by
    unfold cornerHolonomy directedLink signedShift plaqCornerSite
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsh : unshiftSite (shiftSite (shiftSite p.site p.dir2) p.dir1) p.dir2 =
        shiftSite p.site p.dir1 := by
      rw [shiftSite_comm, unshiftSite_shiftSite]
    rw [unshiftSite_shiftSite, hsh, inv_inv]
    exact grp_w3 g1 g2 g3 g4
  have hD3 : (Matrix.trace (star X3 * (W3⁻¹).1 * X3)).re =
      -(Matrix.trace (plaqPT3 U X p * plaqPT3 U X p * Up.1)).re := by
    rw [re_trace_star_mul_sun_inv_mul_self hX3 W3]
    refine congrArg Neg.neg (congrArg Complex.re ?_)
    have hW2_g3 : W2 = g3⁻¹ * W3 * g3 := grp_w2_w3 g1 g2 g3 g4
    rw [← trace_conj_inv_diag g3 W3 X3]
    have hY3_eq : plaqPT3 U X p = -((g1 * g2).1 * ((g3⁻¹).1 * X3 * g3.1) * ((g1 * g2)⁻¹).1) := by
      unfold plaqPT3
      refine congrArg Neg.neg ?_
      have h1' : (g1 * g2 * g3⁻¹).1 = (g1 * g2).1 * (g3⁻¹).1 := rfl
      have h2' : ((g1 * g2 * g3⁻¹)⁻¹).1 = g3.1 * ((g1 * g2)⁻¹).1 := by
        rw [grp_inv_prod3 g1 g2 g3]; rfl
      change (g1 * g2 * g3⁻¹).1 * X3 * ((g1 * g2 * g3⁻¹)⁻¹).1 = _
      rw [h1', h2']
      simp only [Matrix.mul_assoc]
    rw [hY3_eq, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hW2_coe : (g3⁻¹).1 * W3.1 * g3.1 = ((g1 * g2)⁻¹).1 * Up.1 * (g1 * g2).1 := by
      change (g3⁻¹ * W3 * g3).1 = W2.1
      rw [hW2_g3]
    rw [hW2_coe]
    exact (trace_conj_diag (g1 * g2) Up ((g3⁻¹).1 * X3 * g3.1)).symm
  have hD4 : (Matrix.trace (star (-((g4⁻¹).1 * X4 * g4.1)) * (W3⁻¹).1 *
      (-((g4⁻¹).1 * X4 * g4.1)))).re = -(Matrix.trace (plaqPT4 U X p * plaqPT4 U X p * Up.1)).re := by
    have his : LoopEquations.IsInsuN (-((g4⁻¹).1 * X4 * g4.1)) := by
      have hc := isInsuN_conj_sun g4⁻¹ hX4
      rw [inv_inv] at hc
      exact isInsuN_neg hc
    rw [re_trace_star_mul_sun_inv_mul_self his W3]
    refine congrArg Neg.neg (congrArg Complex.re ?_)
    have hW3_coe : W3.1 = (g4⁻¹).1 * Up.1 * g4.1 := rfl
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hW3_coe, trace_conj_inv_diag g4 Up X4]
    have hY4sq : plaqPT4 U X p * plaqPT4 U X p * Up.1 = Up.1 * (X4 * X4) := by
      unfold plaqPT4
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      simp only [Matrix.mul_assoc]
      change Up.1 * (X4 * ((Up⁻¹).1 * (Up.1 * (X4 * ((Up⁻¹).1 * Up.1))))) = Up.1 * (X4 * X4)
      rw [sun_inv_mul_coe, Matrix.mul_one, ← Matrix.mul_assoc (Up⁻¹).1 Up.1, sun_inv_mul_coe,
        Matrix.one_mul]
    rw [hY4sq, Matrix.trace_mul_comm]
  have hC3 : (Matrix.trace (star X3 * (W3⁻¹).1 * (-((g4⁻¹).1 * X4 * g4.1)))).re =
      (Matrix.trace (plaqPT3 U X p * plaqPT4 U X p * Up.1)).re := by
    rw [re_trace_star_mul_sun_inv_mul]
    refine congrArg Complex.re ?_
    have hst : star (-((g4⁻¹).1 * X4 * g4.1)) = (g4⁻¹).1 * X4 * g4.1 := by
      have his := isInsuN_conj_sun g4⁻¹ hX4
      rw [inv_inv] at his
      rw [star_neg, his.1, neg_neg]
    rw [hst]
    have hW3_coe : W3.1 = (g4⁻¹).1 * (g1 * g2 * g3⁻¹).1 := by
      rw [show W3 = g4⁻¹ * (g1 * g2 * g3⁻¹) from grp_w3_fac g1 g2 g3 g4]; rfl
    rw [hW3_coe]
    have hl : ((g4⁻¹).1 * X4 * g4.1) * ((g4⁻¹).1 * (g1 * g2 * g3⁻¹).1) * X3 =
        ((g4⁻¹).1 * X4) * ((g1 * g2 * g3⁻¹).1 * X3) := by
      calc ((g4⁻¹).1 * X4 * g4.1) * ((g4⁻¹).1 * (g1 * g2 * g3⁻¹).1) * X3
          = (g4⁻¹).1 * X4 * (g4.1 * (g4⁻¹).1) * (g1 * g2 * g3⁻¹).1 * X3 := by
              simp only [Matrix.mul_assoc]
        _ = ((g4⁻¹).1 * X4) * ((g1 * g2 * g3⁻¹).1 * X3) := by
              rw [sun_mul_inv_coe, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hY34 : plaqPT3 U X p * plaqPT4 U X p * Up.1 =
        ((g1 * g2 * g3⁻¹).1 * X3) * ((g4⁻¹).1 * X4) := by
      change -((g1 * g2 * g3⁻¹).1 * X3 * ((g1 * g2 * g3⁻¹)⁻¹).1) *
          -(Up.1 * X4 * (Up⁻¹).1) * Up.1 = _
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      have hU_fac : ((g1 * g2 * g3⁻¹)⁻¹).1 * Up.1 = (g4⁻¹).1 :=
        congrArg Subtype.val (grp_u_fac g1 g2 g3 g4)
      simp only [Matrix.mul_assoc]
      rw [sun_inv_mul_coe, Matrix.mul_one, ← Matrix.mul_assoc ((g1 * g2 * g3⁻¹)⁻¹).1 Up.1,
        hU_fac]
    rw [hl, hY34, Matrix.trace_mul_comm]
  unfold plaqCornerVal qCornerRaw
  rw [hW3]
  simp only [endpointVec, plaqCornerSite, Bool.false_eq_true, ↓reduceIte, unshiftSite_shiftSite]
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg _ hD3) (congrArg _ hD4)) (congrArg _ hC3)

/-- **Exact Single-Plaquette Corner + Opposite-Link Decomposition**:
    for every `p : Plaquette` and `su(N)` field `X`,
    `-Re Tr(plaqHessKernel U X p * U_p) = ∑_{sμ, sν} plaqCornerVal U X p sμ sν
      - 2 Re Tr(Y₁ Y₃ U_p) - 2 Re Tr(Y₂ Y₄ U_p)`. -/
theorem singlePlaqHess_eq_four_corners_add_opposites {N : ℕ} (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (p : Plaquette) :
    -(Matrix.trace (plaqHessKernel U X p * (plaquetteHolonomy (extendBoxConfig U) p).1)).re =
      (∑ sμ : Bool, ∑ sν : Bool, plaqCornerVal U X p sμ sν) -
      2 * (Matrix.trace (plaqPT1 U X p * plaqPT3 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re -
      2 * (Matrix.trace (plaqPT2 U X p * plaqPT4 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re := by
  let Up := plaquetteHolonomy (extendBoxConfig U) p
  let Y1 := plaqPT1 U X p
  let Y2 := plaqPT2 U X p
  let Y3 := plaqPT3 U X p
  let Y4 := plaqPT4 U X p
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    plaqCornerVal_tt U X hX p, plaqCornerVal_ft U X hX p,
    plaqCornerVal_ff U X hX p, plaqCornerVal_tf U X hX p]
  have htr :
      (Matrix.trace (plaqHessKernel U X p * Up.1)).re =
      (Matrix.trace (Y1 * Y1 * Up.1)).re + (Matrix.trace (Y2 * Y2 * Up.1)).re +
      (Matrix.trace (Y3 * Y3 * Up.1)).re + (Matrix.trace (Y4 * Y4 * Up.1)).re +
      2 * ((Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re +
           (Matrix.trace (Y1 * Y4 * Up.1)).re + (Matrix.trace (Y2 * Y3 * Up.1)).re +
           (Matrix.trace (Y2 * Y4 * Up.1)).re + (Matrix.trace (Y3 * Y4 * Up.1)).re) := by
    unfold plaqHessKernel
    simp only [Y1, Y2, Y3, Y4, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, smul_eq_mul]
    have h2re : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z => by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, Complex.re_ofReal_mul]
    rw [h2re]
    simp only [Complex.add_re]
  rw [htr]
  ring

/-! ## 4. 4D Orthant Geometry, Boundary Closure & Multiplicity Identities -/

/-- Equivalence `(Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool` for fast orthant summation. -/
private def equivFin4Bool : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun σ := (σ 0, σ 1, σ 2, σ 3)
  invFun t i :=
    match i with
    | ⟨0, _⟩ => t.1
    | ⟨1, _⟩ => t.2.1
    | ⟨2, _⟩ => t.2.2.1
    | ⟨3, _⟩ => t.2.2.2
  left_inv σ := by
    funext i
    fin_cases i <;> rfl
  right_inv t := by
    rcases t with ⟨a, b, c, d⟩
    rfl

/-- Every strict direction pair `(μ < ν)` fixes 2 signs out of 4, so summing over all 16 orthants
    multiplies the 4 sign combinations `(b1, b2)` by exact multiplicity `4`. -/
lemma sum_orthant_pair {μ ν : Fin 4} (hlt : μ < ν) (f : Bool → Bool → ℝ) :
    (∑ σ : Fin 4 → Bool, f (σ μ) (σ ν)) = 4 * ∑ b1 : Bool, ∑ b2 : Bool, f b1 b2 := by
  rw [Fintype.sum_equiv equivFin4Bool _ (fun t => f (equivFin4Bool.symm t μ) (equivFin4Bool.symm t ν))
    (fun σ => by simp)]
  fin_cases μ <;> fin_cases ν <;> simp_all [equivFin4Bool, Fintype.sum_prod_type] <;> ring

/-- Every single direction `μ : Fin 4` fixes 1 sign out of 4, so summing over all 16 orthants
    multiplies the 2 signs `b : Bool` by exact multiplicity `8`. -/
lemma sum_orthant_single (μ : Fin 4) (f : Bool → ℝ) :
    (∑ σ : Fin 4 → Bool, f (σ μ)) = 8 * ∑ b : Bool, f b := by
  rw [Fintype.sum_equiv equivFin4Bool _ (fun t => f (equivFin4Bool.symm t μ))
    (fun σ => by simp)]
  fin_cases μ <;> simp [equivFin4Bool, Fintype.sum_prod_type] <;> ring

lemma signedShift_mem_boxSites_of_mem_boxLinks {Λ : SymmetricBox} {v : Site} {ρ : Fin 4} {s : Bool}
    (hl : signedLink v ρ s ∈ Λ.boxLinks) :
    v ∈ Λ.boxSites ∧ signedShift v ρ s ∈ Λ.boxSites := by
  cases s
  · simp only [signedLink, signedShift, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    rw [mem_boxLinks_iff, shiftSite_unshiftSite] at hl
    exact ⟨hl.2, hl.1⟩
  · simp only [signedLink, signedShift, ↓reduceIte] at hl ⊢
    rw [mem_boxLinks_iff] at hl
    exact hl

lemma signedShift_apply_ne (v : Site) {μ ρ : Fin 4} (h : ρ ≠ μ) (s : Bool) :
    signedShift v μ s ρ = v ρ := by
  cases s <;> simp [signedShift, shiftSite, unshiftSite, unitStep, h]

/-- Cartesian-product closure of `Λ.boxSites`: if `v + sμ e_μ` and `v + sν e_ν`
    lie in `Λ.boxSites` (`μ ≠ ν`), then the fourth corner `v + sμ e_μ + sν e_ν` also lies in `Λ.boxSites`. -/
lemma signedShift_twice_mem_boxSites {Λ : SymmetricBox} {v : Site} {μ ν : Fin 4}
    (hμν : μ ≠ ν) {sμ sν : Bool}
    (hμ : signedShift v μ sμ ∈ Λ.boxSites)
    (hν : signedShift v ν sν ∈ Λ.boxSites) :
    signedShift (signedShift v μ sμ) ν sν ∈ Λ.boxSites := by
  unfold SymmetricBox.boxSites at hμ hν ⊢
  rw [Fintype.mem_piFinset] at hμ hν ⊢
  intro ρ
  by_cases hρν : ρ = ν
  · subst hρν
    have hcoord : signedShift (signedShift v μ sμ) ρ sν ρ = signedShift v ρ sν ρ := by
      cases sν
      · change signedShift v μ sμ ρ - unitStep ρ ρ = v ρ - unitStep ρ ρ
        rw [signedShift_apply_ne v hμν.symm sμ]
      · change signedShift v μ sμ ρ + unitStep ρ ρ = v ρ + unitStep ρ ρ
        rw [signedShift_apply_ne v hμν.symm sμ]
    rw [hcoord]
    exact hν ρ
  · rw [signedShift_apply_ne (signedShift v μ sμ) hρν sν]
    exact hμ ρ

/-- Reconstruct the unique positively-oriented plaquette whose `(sμ, sν)` corner sits at `v`. -/
def cornerPlaq (v : Site) (μ ν : Fin 4) (sμ sν : Bool) (hlt : μ < ν) : Plaquette :=
  let x0 : Site :=
    match sμ, sν with
    | true, true   => v
    | false, true  => unshiftSite v μ
    | false, false => unshiftSite (unshiftSite v μ) ν
    | true, false  => unshiftSite v ν
  ⟨x0, μ, ν, ne_of_lt hlt⟩

lemma plaqCornerSite_cornerPlaq (v : Site) {μ ν : Fin 4} (sμ sν : Bool) (hlt : μ < ν) :
    plaqCornerSite (cornerPlaq v μ ν sμ sν hlt) sμ sν = v := by
  cases sμ <;> cases sν <;> simp only [plaqCornerSite, cornerPlaq]
  · rw [shiftSite_unshiftSite_comm, shiftSite_unshiftSite, shiftSite_unshiftSite]
  · exact shiftSite_unshiftSite v μ
  · exact shiftSite_unshiftSite v ν

lemma cornerPlaq_plaqCornerSite (p : Plaquette) {μ ν : Fin 4}
    (h1 : p.dir1 = μ) (h2 : p.dir2 = ν) (sμ sν : Bool) (hlt : μ < ν) :
    cornerPlaq (plaqCornerSite p sμ sν) μ ν sμ sν hlt = p := by
  cases p with
  | mk x d1 d2 hne =>
    dsimp only at h1 h2
    subst h1; subst h2
    cases sμ <;> cases sν <;> simp only [cornerPlaq, plaqCornerSite]
    · congr 1
      rw [shiftSite_comm, unshiftSite_shiftSite, unshiftSite_shiftSite]
    · congr 1
      exact unshiftSite_shiftSite x d1
    · congr 1
      exact unshiftSite_shiftSite x d2

/-- Characterization of plaquette membership in `Λ.boxPlaquettes`. -/
lemma mem_boxPlaquettes_iff {Λ : SymmetricBox} {p : Plaquette} :
    p ∈ Λ.boxPlaquettes ↔
      p.dir1 < p.dir2 ∧
      p.site ∈ Λ.boxSites ∧
      shiftSite p.site p.dir1 ∈ Λ.boxSites ∧
      shiftSite p.site p.dir2 ∈ Λ.boxSites ∧
      shiftSite (shiftSite p.site p.dir1) p.dir2 ∈ Λ.boxSites := by
  unfold SymmetricBox.boxPlaquettes
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩, hmem, hmk⟩, h1, h2, h12⟩
    rw [Finset.mem_product] at hmem
    cases hmk
    exact ⟨hlt, hmem.1, h1, h2, h12⟩
  · rintro ⟨hlt, hs, h1, h2, h12⟩
    refine ⟨⟨(p.site, ⟨(p.dir1, p.dir2), hlt⟩),
      Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, ?_⟩, h1, h2, h12⟩
    cases p
    rfl

lemma cornerPlaq_mem_boxPlaquettes {Λ : SymmetricBox} {v : Site} {μ ν : Fin 4}
    (hlt : μ < ν) {sμ sν : Bool}
    (hμ : signedLink v μ sμ ∈ Λ.boxLinks)
    (hν : signedLink v ν sν ∈ Λ.boxLinks) :
    cornerPlaq v μ ν sμ sν hlt ∈ Λ.boxPlaquettes := by
  have ⟨hv, hvμ⟩ := signedShift_mem_boxSites_of_mem_boxLinks hμ
  have ⟨_, hvν⟩ := signedShift_mem_boxSites_of_mem_boxLinks hν
  have hvμν := signedShift_twice_mem_boxSites (ne_of_lt hlt) hvμ hvν
  rw [mem_boxPlaquettes_iff]
  cases sμ <;> cases sν <;> simp only [cornerPlaq, signedShift, Bool.false_eq_true, ↓reduceIte] at hvμ hvν hvμν ⊢
  · refine ⟨hlt, hvμν, ?_, ?_, ?_⟩
    · rw [shiftSite_unshiftSite_comm, shiftSite_unshiftSite]; exact hvν
    · rw [shiftSite_unshiftSite]; exact hvμ
    · rw [shiftSite_unshiftSite_comm, shiftSite_unshiftSite, shiftSite_unshiftSite]; exact hv
  · refine ⟨hlt, hvμ, ?_, hvμν, ?_⟩
    · rw [shiftSite_unshiftSite]; exact hv
    · rw [shiftSite_unshiftSite]; exact hvν
  · refine ⟨hlt, hvν, ?_, ?_, ?_⟩
    · rw [shiftSite_unshiftSite_comm]; exact hvμν
    · rw [shiftSite_unshiftSite]; exact hv
    · rw [shiftSite_unshiftSite_comm, shiftSite_unshiftSite]; exact hvμ
  · exact ⟨hlt, hv, hvμ, hvν, hvμν⟩

lemma plaqCorner_links_mem {Λ : SymmetricBox} {p : Plaquette} (hp : p ∈ Λ.boxPlaquettes)
    (sμ sν : Bool) :
    plaqCornerSite p sμ sν ∈ Λ.boxSites ∧
    signedLink (plaqCornerSite p sμ sν) p.dir1 sμ ∈ Λ.boxLinks ∧
    signedLink (plaqCornerSite p sμ sν) p.dir2 sν ∈ Λ.boxLinks := by
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hp
  have ⟨_, hs, h1, h2, h12⟩ := mem_boxPlaquettes_iff.mp hp
  cases sμ <;> cases sν <;> simp only [plaqCornerSite, signedLink, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨h12, ?_, ?_⟩
    · rw [shiftSite_comm, unshiftSite_shiftSite]; exact hl3
    · rw [unshiftSite_shiftSite]; exact hl2
  · refine ⟨h1, ?_, hl2⟩
    rw [unshiftSite_shiftSite]; exact hl1
  · refine ⟨h2, hl3, ?_⟩
    rw [unshiftSite_shiftSite]; exact hl4
  · exact ⟨hs, hl1, hl4⟩

/-- Active-corner term at site `v`, directions `μ, ν`, and signs `sμ, sν`. -/
def cornerTerm {N : ℕ} (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ)
    (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (v : Site) (μ ν : Fin 4) (sμ sν : Bool) : ℝ :=
  if signedLink v μ sμ ∈ Λ.boxLinks ∧ signedLink v ν sν ∈ Λ.boxLinks then
    |qCornerRaw (endpointVec U X v μ sμ) (endpointVec U X v ν sν)
      (cornerHolonomy (extendBoxConfig U) v μ ν sμ sν)|
  else 0

/-- Exact bijection between active corner sites `v ∈ Λ.boxSites` and box plaquettes
    in plane `(μ, ν)` for fixed signs `(sμ, sν)`. -/
lemma sum_boxSites_cornerTerm_eq_sum_plaq_plane {N : ℕ} (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    {μ ν : Fin 4} (hlt : μ < ν) (sμ sν : Bool) :
    (∑ v ∈ Λ.boxSites, cornerTerm Λ U X v μ ν sμ sν) =
      ∑ p ∈ Λ.boxPlaquettes.filter (fun p => p.dir1 = μ ∧ p.dir2 = ν),
        |plaqCornerVal U X p sμ sν| := by
  unfold cornerTerm
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun v => cornerPlaq v μ ν sμ sν hlt) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨cornerPlaq_mem_boxPlaquettes hlt hv.2.1 hv.2.2, rfl, rfl⟩
  · intro v1 _ v2 _ heq
    have := congrArg (fun p => plaqCornerSite p sμ sν) heq
    rwa [plaqCornerSite_cornerPlaq, plaqCornerSite_cornerPlaq] at this
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    have ⟨hv, hlμ, hlν⟩ := plaqCorner_links_mem hp.1 sμ sν
    rw [hp.2.1] at hlμ
    rw [hp.2.2] at hlν
    refine ⟨plaqCornerSite p sμ sν, ?_, cornerPlaq_plaqCornerSite p hp.2.1 hp.2.2 sμ sν hlt⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hv, hlμ, hlν⟩
  · intro v _
    unfold plaqCornerVal
    rw [plaqCornerSite_cornerPlaq]
    rfl

/-- Rewrite a subtype sum over `Λ.boxLinks` as a finset sum via `extendBoxVec`. -/
private lemma sum_boxLinks_eq_sum_extendBoxVec {N : ℕ} (Λ : SymmetricBox)
    (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) :
    (∑ l : Λ.boxLinks, g1NormSq (X l)) =
      ∑ l ∈ Λ.boxLinks, g1NormSq (extendBoxVec X l) := by
  rw [← Finset.sum_attach (s := Λ.boxLinks) (f := fun l => g1NormSq (extendBoxVec X l))]
  refine Finset.sum_nbij (fun l => l) ?_ ?_ ?_ ?_
  · intro l _; exact Finset.mem_attach _ l
  · intro _ _ _ _ h; exact h
  · intro l _; exact ⟨l, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro l _; simp [extendBoxVec, l.2]

/-- Exact link-sum identity for positive endpoints `(v, +μ)` over `Λ.boxSites × Fin 4`. -/
lemma sum_boxSites_pos_link_g1 {N : ℕ} (Λ : SymmetricBox)
    (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) :
    (∑ v ∈ Λ.boxSites, ∑ μ : Fin 4, g1NormSq (extendBoxVec X ⟨v, μ⟩)) =
      ∑ l : Λ.boxLinks, g1NormSq (X l) := by
  rw [sum_boxLinks_eq_sum_extendBoxVec]
  rw [← Finset.sum_product (s := Λ.boxSites) (t := (Finset.univ : Finset (Fin 4)))
    (f := fun p : Site × Fin 4 => g1NormSq (extendBoxVec X ⟨p.1, p.2⟩))]
  have hzero : ∀ p ∈ Λ.boxSites ×ˢ (Finset.univ : Finset (Fin 4)),
      (⟨p.1, p.2⟩ : Link) ∉ Λ.boxLinks → g1NormSq (extendBoxVec X ⟨p.1, p.2⟩) = 0 := by
    intro p _ hnot
    simp [extendBoxVec, hnot, g1NormSq_zero]
  rw [← Finset.sum_filter_of_ne (p := fun p : Site × Fin 4 => (⟨p.1, p.2⟩ : Link) ∈ Λ.boxLinks)
    (fun p hp hne => by by_contra hnot; exact hne (hzero p hp hnot))]
  refine Finset.sum_nbij (fun p : Site × Fin 4 => (⟨p.1, p.2⟩ : Link)) ?_ ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p _ q _ h
    cases p; cases q
    have hmk := Link.mk.inj h
    exact Prod.ext hmk.1 hmk.2
  · intro l hl
    rw [Finset.mem_coe] at hl
    refine ⟨(l.site, l.dir), ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨(mem_boxLinks_iff.mp hl).1, Finset.mem_univ _⟩, hl⟩
  · intro _ _; rfl

/-- Exact link-sum identity for negative endpoints `(v, -μ)` over `Λ.boxSites × Fin 4`. -/
lemma sum_boxSites_neg_link_g1 {N : ℕ} (Λ : SymmetricBox)
    (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) :
    (∑ v ∈ Λ.boxSites, ∑ μ : Fin 4, g1NormSq (extendBoxVec X ⟨unshiftSite v μ, μ⟩)) =
      ∑ l : Λ.boxLinks, g1NormSq (X l) := by
  rw [sum_boxLinks_eq_sum_extendBoxVec]
  rw [← Finset.sum_product (s := Λ.boxSites) (t := (Finset.univ : Finset (Fin 4)))
    (f := fun p : Site × Fin 4 => g1NormSq (extendBoxVec X ⟨unshiftSite p.1 p.2, p.2⟩))]
  have hzero : ∀ p ∈ Λ.boxSites ×ˢ (Finset.univ : Finset (Fin 4)),
      (⟨unshiftSite p.1 p.2, p.2⟩ : Link) ∉ Λ.boxLinks →
      g1NormSq (extendBoxVec X ⟨unshiftSite p.1 p.2, p.2⟩) = 0 := by
    intro p _ hnot
    simp [extendBoxVec, hnot, g1NormSq_zero]
  rw [← Finset.sum_filter_of_ne
    (p := fun p : Site × Fin 4 => (⟨unshiftSite p.1 p.2, p.2⟩ : Link) ∈ Λ.boxLinks)
    (fun p hp hne => by by_contra hnot; exact hne (hzero p hp hnot))]
  refine Finset.sum_nbij (fun p : Site × Fin 4 => (⟨unshiftSite p.1 p.2, p.2⟩ : Link)) ?_ ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p _ q _ h
    cases p with | mk vp μp =>
    cases q with | mk vq μq =>
    have hmk := Link.mk.inj h
    dsimp only at hmk
    have hμ : μp = μq := hmk.2
    subst hμ
    have hv : vp = vq := by
      have hs := congrArg (fun x => shiftSite x μp) hmk.1
      rwa [shiftSite_unshiftSite, shiftSite_unshiftSite] at hs
    exact Prod.ext hv rfl
  · intro l hl
    rw [Finset.mem_coe] at hl
    refine ⟨(shiftSite l.site l.dir, l.dir), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨(mem_boxLinks_iff.mp hl).2, Finset.mem_univ _⟩, ?_⟩
      simpa only [unshiftSite_shiftSite] using hl
    · cases l
      simp only [unshiftSite_shiftSite]
  · intro _ _; rfl

/-! ## 5. Global 4D Orthant-Corner Sum, Opposite-Link Bound & Sharpened Wilson Hessian -/

/-- **Global 4D Orthant-Corner Bound**:
    summing the absolute value of all four corner forms across every plaquette in
    `Λ.boxPlaquettes` is bounded uniformly in `Λ` by `√57 ∑_{l ∈ E_Λ} g₁(X_l)`. -/
theorem sum_all_plaq_corners_le {N : ℕ} (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) :
    (∑ p ∈ Λ.boxPlaquettes, ∑ sμ : Bool, ∑ sν : Bool, |plaqCornerVal U X p sμ sν|) ≤
      Real.sqrt 57 * ∑ l : Λ.boxLinks, g1NormSq (X l) := by
  let S_lt := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun q => q.1 < q.2)
  let orthSum : ℝ :=
    ∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool, ∑ q ∈ S_lt,
      cornerTerm Λ U X v q.1 q.2 (σ q.1) (σ q.2)
  -- Step A: Exact evaluation `orthSum = 4 * ∑_p ∑_{sμ, sν} |plaqCornerVal U X p sμ sν|`
  have hlhs : orthSum =
      4 * ∑ p ∈ Λ.boxPlaquettes, ∑ sμ : Bool, ∑ sν : Bool, |plaqCornerVal U X p sμ sν| := by
    have hswap1 : orthSum =
        ∑ q ∈ S_lt, ∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool,
          cornerTerm Λ U X v q.1 q.2 (σ q.1) (σ q.2) := by
      dsimp only [orthSum]
      calc ∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool, ∑ q ∈ S_lt,
              cornerTerm Λ U X v q.1 q.2 (σ q.1) (σ q.2)
          = ∑ v ∈ Λ.boxSites, ∑ q ∈ S_lt, ∑ σ : Fin 4 → Bool,
              cornerTerm Λ U X v q.1 q.2 (σ q.1) (σ q.2) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ q ∈ S_lt, ∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool,
              cornerTerm Λ U X v q.1 q.2 (σ q.1) (σ q.2) := Finset.sum_comm
    rw [hswap1]
    have hq_term : ∀ q ∈ S_lt,
        (∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool, cornerTerm Λ U X v q.1 q.2 (σ q.1) (σ q.2)) =
        4 * ∑ p ∈ Λ.boxPlaquettes.filter (fun p => (p.dir1, p.dir2) = q),
          ∑ sμ : Bool, ∑ sν : Bool, |plaqCornerVal U X p sμ sν| := by
      intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have h4 : (∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool, cornerTerm Λ U X v q.1 q.2 (σ q.1) (σ q.2)) =
          4 * ∑ v ∈ Λ.boxSites, ∑ sμ : Bool, ∑ sν : Bool, cornerTerm Λ U X v q.1 q.2 sμ sν := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => sum_orthant_pair hlt (fun b1 b2 =>
          cornerTerm Λ U X v q.1 q.2 b1 b2)
      rw [h4]
      refine congrArg (4 * ·) ?_
      have hswap2 :
          (∑ v ∈ Λ.boxSites, ∑ sμ : Bool, ∑ sν : Bool, cornerTerm Λ U X v q.1 q.2 sμ sν) =
          ∑ sμ : Bool, ∑ sν : Bool, ∑ v ∈ Λ.boxSites, cornerTerm Λ U X v q.1 q.2 sμ sν := by
        calc ∑ v ∈ Λ.boxSites, ∑ sμ : Bool, ∑ sν : Bool, cornerTerm Λ U X v q.1 q.2 sμ sν
            = ∑ sμ : Bool, ∑ v ∈ Λ.boxSites, ∑ sν : Bool, cornerTerm Λ U X v q.1 q.2 sμ sν :=
              Finset.sum_comm
          _ = ∑ sμ : Bool, ∑ sν : Bool, ∑ v ∈ Λ.boxSites, cornerTerm Λ U X v q.1 q.2 sμ sν :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap2]
      have hfilt_eq : Λ.boxPlaquettes.filter (fun p => p.dir1 = q.1 ∧ p.dir2 = q.2) =
          Λ.boxPlaquettes.filter (fun p => (p.dir1, p.dir2) = q) := by
        ext p
        simp [Prod.ext_iff]
      simp_rw [sum_boxSites_cornerTerm_eq_sum_plaq_plane Λ U X hlt, hfilt_eq]
      calc ∑ sμ : Bool, ∑ sν : Bool,
              ∑ p ∈ Λ.boxPlaquettes.filter (fun p => (p.dir1, p.dir2) = q),
                |plaqCornerVal U X p sμ sν|
          = ∑ sμ : Bool, ∑ p ∈ Λ.boxPlaquettes.filter (fun p => (p.dir1, p.dir2) = q),
              ∑ sν : Bool, |plaqCornerVal U X p sμ sν| :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p ∈ Λ.boxPlaquettes.filter (fun p => (p.dir1, p.dir2) = q),
              ∑ sμ : Bool, ∑ sν : Bool, |plaqCornerVal U X p sμ sν| :=
            Finset.sum_comm
    rw [Finset.sum_congr rfl hq_term, ← Finset.mul_sum]
    refine congrArg (4 * ·) ?_
    exact Finset.sum_fiberwise_of_maps_to (fun p hp => by
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact dir1_lt_dir2_of_mem_boxPlaquettes hp) _
  -- Step B: Upper bound `orthSum ≤ 4 √57 ∑_l g₁(X_l)` via 4-link orthant corner inequality
  have hrhs : orthSum ≤ 4 * (Real.sqrt 57 * ∑ l : Λ.boxLinks, g1NormSq (X l)) := by
    have hpt : ∀ v ∈ Λ.boxSites, ∀ σ : Fin 4 → Bool,
        (∑ q ∈ S_lt, cornerTerm Λ U X v q.1 q.2 (σ q.1) (σ q.2)) ≤
          (Real.sqrt 57 / 4) * ∑ μ : Fin 4, g1NormSq (endpointVec U X v μ (σ μ)) := by
      intro v _ σ
      exact sum_orthantCorner_masked_le_four
        (fun μ => endpointVec U X v μ (σ μ))
        (fun μ => isInsuN_endpointVec U hX v μ (σ μ))
        (fun μ ν => cornerHolonomy (extendBoxConfig U) v μ ν (σ μ) (σ ν))
        (fun μ ν => signedLink v μ (σ μ) ∈ Λ.boxLinks ∧ signedLink v ν (σ ν) ∈ Λ.boxLinks)
        (fun μ ν hnot => by
          rcases not_and_or.mp hnot with h1 | h2
          · exact Or.inl (endpointVec_eq_zero_of_not_mem U X v μ (σ μ) h1)
          · exact Or.inr (endpointVec_eq_zero_of_not_mem U X v ν (σ ν) h2))
    have hstep1 : orthSum ≤
        (Real.sqrt 57 / 4) *
          ∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool, ∑ μ : Fin 4,
            g1NormSq (endpointVec U X v μ (σ μ)) := by
      dsimp only [orthSum]
      calc ∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool, ∑ q ∈ S_lt,
              cornerTerm Λ U X v q.1 q.2 (σ q.1) (σ q.2)
          ≤ ∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool,
              (Real.sqrt 57 / 4) * ∑ μ : Fin 4, g1NormSq (endpointVec U X v μ (σ μ)) :=
            Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun σ _ => hpt v hv σ
        _ = (Real.sqrt 57 / 4) *
              ∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool, ∑ μ : Fin 4,
                g1NormSq (endpointVec U X v μ (σ μ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
    have hlink_eval :
        (∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool, ∑ μ : Fin 4,
          g1NormSq (endpointVec U X v μ (σ μ))) =
        16 * ∑ l : Λ.boxLinks, g1NormSq (X l) := by
      have hsw : (∑ v ∈ Λ.boxSites, ∑ σ : Fin 4 → Bool, ∑ μ : Fin 4,
            g1NormSq (endpointVec U X v μ (σ μ))) =
          ∑ v ∈ Λ.boxSites, ∑ μ : Fin 4, ∑ σ : Fin 4 → Bool,
            g1NormSq (endpointVec U X v μ (σ μ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw]
      have h8 : ∀ v ∈ Λ.boxSites, ∀ μ : Fin 4,
          (∑ σ : Fin 4 → Bool, g1NormSq (endpointVec U X v μ (σ μ))) =
          8 * (g1NormSq (extendBoxVec X ⟨v, μ⟩) +
            g1NormSq (extendBoxVec X ⟨unshiftSite v μ, μ⟩)) := by
        intro v _ μ
        rw [sum_orthant_single μ (fun b => g1NormSq (endpointVec U X v μ b)),
          Fintype.sum_bool, g1NormSq_endpointVec U hX v μ true,
          g1NormSq_endpointVec U hX v μ false]
        rfl
      calc ∑ v ∈ Λ.boxSites, ∑ μ : Fin 4, ∑ σ : Fin 4 → Bool,
              g1NormSq (endpointVec U X v μ (σ μ))
          = ∑ v ∈ Λ.boxSites, ∑ μ : Fin 4,
              8 * (g1NormSq (extendBoxVec X ⟨v, μ⟩) +
                g1NormSq (extendBoxVec X ⟨unshiftSite v μ, μ⟩)) :=
            Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun μ _ => h8 v hv μ
        _ = 8 * ((∑ v ∈ Λ.boxSites, ∑ μ : Fin 4, g1NormSq (extendBoxVec X ⟨v, μ⟩)) +
              (∑ v ∈ Λ.boxSites, ∑ μ : Fin 4, g1NormSq (extendBoxVec X ⟨unshiftSite v μ, μ⟩))) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 8 * ((∑ l : Λ.boxLinks, g1NormSq (X l)) + (∑ l : Λ.boxLinks, g1NormSq (X l))) := by
            rw [sum_boxSites_pos_link_g1 Λ X, sum_boxSites_neg_link_g1 Λ X]
        _ = 16 * ∑ l : Λ.boxLinks, g1NormSq (X l) := by ring
    rw [hlink_eval] at hstep1
    exact hstep1.trans_eq (by ring)
  rw [hlhs] at hrhs
  exact le_of_mul_le_mul_left hrhs (by norm_num : (0 : ℝ) < 4)

/-- Single-plaquette opposite-link cross-term bound:
    `|-2 Re Tr(Y₁ Y₃ U_p) - 2 Re Tr(Y₂ Y₄ U_p)| ≤ (1 / 2) ∑_{k=1}^4 g₁(X_{l_k})`. -/
lemma abs_single_plaq_opposites_le {N : ℕ} (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (p : Plaquette) :
    |-2 * (Matrix.trace (plaqPT1 U X p * plaqPT3 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re -
      2 * (Matrix.trace (plaqPT2 U X p * plaqPT4 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re| ≤
      (1 / 2 : ℝ) *
        (g1NormSq (extendBoxVec X ⟨p.site, p.dir1⟩) +
         g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩) +
         g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩) +
         g1NormSq (extendBoxVec X ⟨p.site, p.dir2⟩)) := by
  let Y1 := plaqPT1 U X p
  let Y2 := plaqPT2 U X p
  let Y3 := plaqPT3 U X p
  let Y4 := plaqPT4 U X p
  let Up := plaquetteHolonomy (extendBoxConfig U) p
  have hY1 := plaqPT1_isInsuN U hX p
  have hY2 := plaqPT2_isInsuN U hX p
  have hY3 := plaqPT3_isInsuN U hX p
  have hY4 := plaqPT4_isInsuN U hX p
  have h13 := abs_re_trace_mul_mul_sun_le hY1 hY3 Up
  have h24 := abs_re_trace_mul_mul_sun_le hY2 hY4 Up
  have ham13 : Real.sqrt (g1NormSq Y1) * Real.sqrt (g1NormSq Y3) ≤
      (1 / 2 : ℝ) * (g1NormSq Y1 + g1NormSq Y3) := by
    have h1 := Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY1)
    have h3 := Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY3)
    nlinarith [sq_nonneg (Real.sqrt (g1NormSq Y1) - Real.sqrt (g1NormSq Y3))]
  have ham24 : Real.sqrt (g1NormSq Y2) * Real.sqrt (g1NormSq Y4) ≤
      (1 / 2 : ℝ) * (g1NormSq Y2 + g1NormSq Y4) := by
    have h2 := Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY2)
    have h4 := Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY4)
    nlinarith [sq_nonneg (Real.sqrt (g1NormSq Y2) - Real.sqrt (g1NormSq Y4))]
  have htri : |-2 * (Matrix.trace (Y1 * Y3 * Up.1)).re - 2 * (Matrix.trace (Y2 * Y4 * Up.1)).re| ≤
      2 * |(Matrix.trace (Y1 * Y3 * Up.1)).re| + 2 * |(Matrix.trace (Y2 * Y4 * Up.1)).re| := by
    have hsub := abs_sub (-2 * (Matrix.trace (Y1 * Y3 * Up.1)).re)
      (2 * (Matrix.trace (Y2 * Y4 * Up.1)).re)
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsub
    exact hsub
  have hg1 : g1NormSq Y1 = g1NormSq (extendBoxVec X ⟨p.site, p.dir1⟩) := g1NormSq_plaqPT1 U hX p
  have hg2 : g1NormSq Y2 = g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩) :=
    g1NormSq_plaqPT2 U hX p
  have hg3 : g1NormSq Y3 = g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩) :=
    g1NormSq_plaqPT3 U hX p
  have hg4 : g1NormSq Y4 = g1NormSq (extendBoxVec X ⟨p.site, p.dir2⟩) := g1NormSq_plaqPT4 U hX p
  rw [← hg1, ← hg2, ← hg3, ← hg4]
  linarith

/-- Global sum of all opposite-link cross terms over `Λ.boxPlaquettes` is bounded by
    `3 ∑_{l ∈ E_Λ} g₁(X_l)` via `MultiLinkLoopEq.card_touchingPlaquettes_le_six`. -/
theorem sum_all_plaq_opposites_le {N : ℕ} (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) :
    (∑ p ∈ Λ.boxPlaquettes,
      |-2 * (Matrix.trace (plaqPT1 U X p * plaqPT3 U X p *
          (plaquetteHolonomy (extendBoxConfig U) p).1)).re -
        2 * (Matrix.trace (plaqPT2 U X p * plaqPT4 U X p *
          (plaquetteHolonomy (extendBoxConfig U) p).1)).re|) ≤
      3 * ∑ l : Λ.boxLinks, g1NormSq (X l) := by
  have hstep1 :
      (∑ p ∈ Λ.boxPlaquettes,
        |-2 * (Matrix.trace (plaqPT1 U X p * plaqPT3 U X p *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re -
          2 * (Matrix.trace (plaqPT2 U X p * plaqPT4 U X p *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re|) ≤
      (1 / 2 : ℝ) * ∑ p ∈ Λ.boxPlaquettes,
        (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (X l) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [← sum_touching_g1NormSq Λ X p hp]
    exact abs_single_plaq_opposites_le Λ U X hX p
  have hswap :
      (∑ p ∈ Λ.boxPlaquettes,
        ∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (X l) else 0) ≤
      6 * ∑ l : Λ.boxLinks, g1NormSq (X l) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hcount :
        (∑ p ∈ Λ.boxPlaquettes, if plaquetteTouchesLink p l.1 then g1NormSq (X l) else 0) =
        ((touchingPlaquettes Λ l.1).card : ℝ) * g1NormSq (X l) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hcount]
    have hcard : ((touchingPlaquettes Λ l.1).card : ℝ) ≤ 6 := by
      exact_mod_cast card_touchingPlaquettes_le_six Λ l.1
    exact mul_le_mul_of_nonneg_right hcard (g1NormSq_nonneg_of_isInsuN (hX l))
  linarith

/-- **Sharpened Unfixed Global 4D Wilson Hessian Bound** (uniform in box volume `Λ : SymmetricBox`):
    `|Hess S_W(β, Λ; U)[X, X]| ≤ ((3 + √57) β / N) ∑_{l ∈ E_Λ} g₁(X_l)`. -/
theorem abs_wilsonActionHessian_le_orthant {N : ℕ} (Λ : SymmetricBox) (β : ℝ) (hβ : 0 ≤ β)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) :
    |wilsonActionHessian β Λ U X| ≤
      ((3 + Real.sqrt 57) * β / (N : ℝ)) * ∑ l : Λ.boxLinks, g1NormSq (X l) := by
  rw [wilsonActionHessian_eq_sum_plaq]
  have hfactor :
      β * ∑ p ∈ Λ.boxPlaquettes,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaqHessKernel U X p *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re) =
      (β / (N : ℝ)) * ∑ p ∈ Λ.boxPlaquettes,
        (-(Matrix.trace (plaqHessKernel U X p *
          (plaquetteHolonomy (extendBoxConfig U) p).1)).re) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hfactor, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β / (N : ℝ))]
  let Csum : ℝ := ∑ p ∈ Λ.boxPlaquettes, ∑ sμ : Bool, ∑ sν : Bool, plaqCornerVal U X p sμ sν
  let Osum : ℝ := ∑ p ∈ Λ.boxPlaquettes,
    (-2 * (Matrix.trace (plaqPT1 U X p * plaqPT3 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re -
      2 * (Matrix.trace (plaqPT2 U X p * plaqPT4 U X p *
        (plaquetteHolonomy (extendBoxConfig U) p).1)).re)
  have hsplit :
      (∑ p ∈ Λ.boxPlaquettes,
        (-(Matrix.trace (plaqHessKernel U X p *
          (plaquetteHolonomy (extendBoxConfig U) p).1)).re)) = Csum + Osum := by
    dsimp only [Csum, Osum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [singlePlaqHess_eq_four_corners_add_opposites Λ U X hX p]
    ring
  rw [hsplit]
  have hcorners_abs : |Csum| ≤ Real.sqrt 57 * ∑ l : Λ.boxLinks, g1NormSq (X l) := by
    calc |Csum|
        ≤ ∑ p ∈ Λ.boxPlaquettes, |∑ sμ : Bool, ∑ sν : Bool, plaqCornerVal U X p sμ sν| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Λ.boxPlaquettes, ∑ sμ : Bool, ∑ sν : Bool, |plaqCornerVal U X p sμ sν| := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun sμ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ Real.sqrt 57 * ∑ l : Λ.boxLinks, g1NormSq (X l) := sum_all_plaq_corners_le Λ U X hX
  have hopp_abs : |Osum| ≤ 3 * ∑ l : Λ.boxLinks, g1NormSq (X l) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_all_plaq_opposites_le Λ U X hX)
  have hsum_le : |Csum + Osum| ≤ (3 + Real.sqrt 57) * ∑ l : Λ.boxLinks, g1NormSq (X l) := by
    have htri := abs_add_le Csum Osum
    linarith
  calc (β / (N : ℝ)) * |Csum + Osum|
      ≤ (β / (N : ℝ)) * ((3 + Real.sqrt 57) * ∑ l : Λ.boxLinks, g1NormSq (X l)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((3 + Real.sqrt 57) * β / (N : ℝ)) * ∑ l : Λ.boxLinks, g1NormSq (X l) := by ring

/-! ## 6. Sharpened Bakry–Émery Curvature Positivity, Gibbs Lichnerowicz & Threshold Bounds -/

/-- Strict numerical improvement of the orthant-corner constant over naive `12`:
    `3 + √57 < 12` (since `57 < 81 = 9²`). -/
lemma three_add_sqrt_57_lt_twelve : 3 + Real.sqrt 57 < 12 := by
  have hsq : Real.sqrt 57 < 9 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 9)]
    norm_num
  linarith

/-- Strict positivity of `3 + √57`. -/
lemma three_add_sqrt_57_pos : 0 < 3 + Real.sqrt 57 := by
  have hnn : 0 ≤ Real.sqrt 57 := Real.sqrt_nonneg 57
  linarith

/-- Rationalized form of the unfixed orthant-corner Bakry–Émery threshold:
    `N² / (4 * (3 + √57)) = (√57 - 3) * N² / 192`. -/
lemma orthant_threshold_eq_rationalized (N : ℕ) :
    (N : ℝ) ^ 2 / (4 * (3 + Real.sqrt 57)) =
      (Real.sqrt 57 - 3) * (N : ℝ) ^ 2 / 192 := by
  have hpos : 0 < 3 + Real.sqrt 57 := three_add_sqrt_57_pos
  have hden : 4 * (3 + Real.sqrt 57) ≠ 0 := by linarith
  rw [div_eq_div_iff hden (by norm_num : (192 : ℝ) ≠ 0)]
  have hsq : (Real.sqrt 57) ^ 2 = 57 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Strict quantitative breakthrough beyond `YM-W516`'s `N² / 48` for every `N ≥ 2`. -/
lemma orthant_threshold_gt_naive {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ 2 / 48 < (N : ℝ) ^ 2 / (4 * (3 + Real.sqrt 57)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNsq : 0 < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
  have hlt : 4 * (3 + Real.sqrt 57) < 48 := by linarith [three_add_sqrt_57_lt_twelve]
  have hpos : 0 < 4 * (3 + Real.sqrt 57) := by linarith [three_add_sqrt_57_pos]
  exact div_lt_div_of_pos_left hNsq hpos hlt

/-- Strict positivity of the sharpened Bakry–Émery curvature modulus whenever
    `β < N² / (4 * (3 + √57))`. -/
lemma orthant_curvature_modulus_pos {N : ℕ} (hN : 2 ≤ N) {β : ℝ}
    (hβ : β < (N : ℝ) ^ 2 / (4 * (3 + Real.sqrt 57))) :
    0 < (N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hden_pos : 0 < 4 * (3 + Real.sqrt 57) := by linarith [three_add_sqrt_57_pos]
  have hmul : β * (4 * (3 + Real.sqrt 57)) < (N : ℝ) ^ 2 := (lt_div_iff₀ hden_pos).mp hβ
  rw [sub_pos, div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]
  nlinarith

/-- **Sharpened Volume-Uniform Pointwise Bakry–Émery Curvature Positivity**:
    for every `N ≥ 2`, `Λ : SymmetricBox`, `β ≥ 0`, and `F ∈ IsBoxC3`,
    `(N / 4 - (3 + √57) β / N) * boxGamma N Λ F U ≤ wilsonGamma2 β Λ F U`,
    strictly positive across `0 ≤ β < N² / (4 * (3 + √57)) ≈ N² / 42.20` without gauge fixing. -/
theorem wilsonGamma2_ge_orthant_bakry_emery {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ)
    (hβ : 0 ≤ β) {F : FiniteBoxConfig N Λ → ℝ} (hF : IsBoxC3 N Λ F) (U : FiniteBoxConfig N Λ) :
    ((N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ)) * boxGamma N Λ F U ≤
      wilsonGamma2 β Λ F U := by
  rcases hF with ⟨F_amb, hF3, hExtF⟩
  have hS3 : ContDiff ℝ 3 (wilsonActionAmb (N := N) β Λ) :=
    contDiff_wilsonActionAmb β Λ 3
  rw [wilsonGamma2_eq_amb β hF3 hExtF U,
    boxGamma_eq_amb (hF3.of_le (by norm_num)) hExtF U,
    gamma2DriftAmb_eq_add_hessian hS3 hF3 (boxMatrixVal U)]
  have hricci := boxGamma2Amb_ge_ricci (by omega) hF3 (boxMatrixVal U)
  let c : Λ.boxLinks → GellMannIndex N → ℝ := fun l a =>
    boxLeftDerivAmb l a F_amb (boxMatrixVal U)
  let X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun l =>
    ∑ a : GellMannIndex N, c l a • gellMann N a
  have hX : ∀ l, LoopEquations.IsInsuN (X l) := fun l =>
    isInsuN_sum_real_smul Finset.univ (c l) (gellMann N) (fun a _ => gellMann_isInsuN N a)
  have hbilin := wilsonActionHessian_eq_amb_bilinear β Λ U c
  have hhess_bound := abs_wilsonActionHessian_le_orthant Λ β hβ U X hX
  have hnorm : ∑ l : Λ.boxLinks, g1NormSq (X l) = boxGammaAmb F_amb (boxMatrixVal U) := by
    unfold boxGammaAmb boxGammaBilinAmb
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [g1NormSq_sum_gellMann (c l)]
    exact Finset.sum_congr rfl fun a _ => sq _
  rw [hnorm] at hhess_bound
  have hneg : -(((3 + Real.sqrt 57) * β / (N : ℝ)) * boxGammaAmb F_amb (boxMatrixVal U)) ≤
      wilsonActionHessian β Λ U X := (abs_le.mp hhess_bound).1
  rw [hbilin] at hneg
  linarith

/-- **Sharpened Volume-Uniform Gibbs-Integrated Lichnerowicz Inequality**:
    `((N / 4) - (3 + √57) β / N) * E_{Λ,β}[Γ(F)] ≤ E_{Λ,β}[(L_{Λ,β} F)²]`. -/
theorem gibbs_lichnerowicz_ineq_orthant {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ)
    (hβ : 0 ≤ β) {F : FiniteBoxConfig N Λ → ℝ} (hF : IsBoxC3 N Λ F) :
    ((N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ)) *
      (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (boxGamma N Λ F (restrictBox V) : ℂ))).re ≤
    (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => ((wilsonLangevinOp β Λ F (restrictBox V)) ^ 2 : ℂ))).re := by
  simp_rw [← Complex.ofReal_pow]
  rw [re_boxWilsonExpectation_ofReal β Λ (boxGamma N Λ F),
    re_boxWilsonExpectation_ofReal β Λ (fun U => (wilsonLangevinOp β Λ F U) ^ 2)]
  have hZpos : 0 < boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ :=
    SUNHaar.wilsonPartitionFunction_pos (N := N) (Λ := Λ.boxLinks) β Λ.boxPlaquettes
  have hZinv_nn : 0 ≤ (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ :=
    inv_nonneg.mpr hZpos.le
  rcases hF with ⟨F_amb, hF3, hExtF⟩
  have hS3 : ContDiff ℝ 3 (wilsonActionAmb (N := N) β Λ) :=
    contDiff_wilsonActionAmb β Λ 3
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) := continuous_boxWilsonWeight β Λ
  have hGam_cont : Continuous (boxGamma N Λ F) :=
    continuous_of_amb (contDiff_boxGammaAmb hF3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous
      (fun U => boxGamma_eq_amb (hF3.of_le (by norm_num)) hExtF U)
  have hGam2_cont : Continuous (wilsonGamma2 β Λ F) := by
    have hGam2 : ContDiff ℝ 2 (boxGammaAmb F_amb) := contDiff_boxGammaAmb hF3 (by norm_num)
    have hLang1 : ContDiff ℝ 1 (langevinAmb (wilsonActionAmb β Λ) F_amb) :=
      contDiff_langevinAmb hS3 hF3 (by norm_num)
    have hc1 := (contDiff_langevinAmb (hS3.of_le (by norm_num)) hGam2
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
    have hc2 := (contDiff_boxGammaBilinAmb (hF3.of_le (by norm_num)) hLang1
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    exact continuous_of_amb ((continuous_const.mul hc1).sub hc2)
      (fun U => wilsonGamma2_eq_amb β hF3 hExtF U)
  have hint_gam : Integrable (fun U : FiniteBoxConfig N Λ =>
      ((N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ)) *
        (boxWilsonWeight β Λ U * boxGamma N Λ F U))
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks)
      (continuous_const.mul (hw_cont.mul hGam_cont))
  have hint_gam2 : Integrable (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U * wilsonGamma2 β Λ F U)
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks) (hw_cont.mul hGam2_cont)
  have hmono :
      ((N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ)) *
        ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGamma N Λ F U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) ≤
      ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * wilsonGamma2 β Λ F U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
    rw [← integral_const_mul]
    refine integral_mono hint_gam hint_gam2 fun U => ?_
    have hpt := wilsonGamma2_ge_orthant_bakry_emery hN Λ β hβ ⟨F_amb, hF3, hExtF⟩ U
    have hw_nn : 0 ≤ boxWilsonWeight β Λ U := (Real.exp_pos _).le
    calc ((N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ)) *
            (boxWilsonWeight β Λ U * boxGamma N Λ F U)
        = boxWilsonWeight β Λ U *
            (((N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ)) * boxGamma N Λ F U) := by ring
      _ ≤ boxWilsonWeight β Λ U * wilsonGamma2 β Λ F U := mul_le_mul_of_nonneg_left hpt hw_nn
  rw [integral_boxWilsonWeight_mul_wilsonGamma2_eq β Λ ⟨F_amb, hF3, hExtF⟩] at hmono
  calc ((N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ)) *
        ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
          ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGamma N Λ F U
            ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)))
      = (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        (((N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ)) *
          ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGamma N Λ F U
            ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) := by ring
    _ ≤ (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * (wilsonLangevinOp β Λ F U) ^ 2
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
      mul_le_mul_of_nonneg_left hmono hZinv_nn

/-! ## 7. Canonical Gap Statement and Proof (`YM-W818`) -/

/-- **Gap YM-W818**: Exact 2-term Frobenius Young orthant-corner sharpening of the unfixed 4D
    Wilson Hessian from `12 β / N` (`YM-W516`) to `(3 + √57) β / N ≈ 10.55 β / N`, proving
    strict volume-uniform Bakry–Émery curvature positivity and Gibbs Lichnerowicz across
    `0 ≤ β < N² / (4 * (3 + √57)) ≈ N² / 42.20` (+13.7% beyond `N² / 48`) without gauge fixing. -/
def Stmt_OrthantCornerBakryEmerySharpening : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β →
    (∀ (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ),
      (∀ l, LoopEquations.IsInsuN (X l)) →
      |WilsonHessianBakryEmery.wilsonActionHessian β Λ U X| ≤
        ((3 + Real.sqrt 57) * β / (N : ℝ)) *
          ∑ l : Λ.boxLinks, WilsonHessianBakryEmery.g1NormSq (X l)) ∧
    ((N : ℝ) ^ 2 / 48 < (N : ℝ) ^ 2 / (4 * (3 + Real.sqrt 57))) ∧
    (β < (N : ℝ) ^ 2 / (4 * (3 + Real.sqrt 57)) →
      0 < (N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ) ∧
      ∀ (F : FiniteBoxConfig N Λ → ℝ), WilsonHessianBakryEmery.IsBoxC3 N Λ F →
        (∀ U : FiniteBoxConfig N Λ,
          ((N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ)) *
            WilsonHessianBakryEmery.boxGamma N Λ F U ≤
            WilsonHessianBakryEmery.wilsonGamma2 β Λ F U) ∧
        ((N : ℝ) / 4 - (3 + Real.sqrt 57) * β / (N : ℝ)) *
          (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => (WilsonHessianBakryEmery.boxGamma N Λ F
              (WilsonHessianBakryEmery.restrictBox V) : ℂ))).re ≤
          (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => ((WilsonHessianBakryEmery.wilsonLangevinOp β Λ F
              (WilsonHessianBakryEmery.restrictBox V)) ^ 2 : ℂ))).re)

theorem orthant_corner_bakry_emery_sharpening : Stmt_OrthantCornerBakryEmerySharpening := by
  intro N hN Λ β hβ
  refine ⟨fun U X hX => abs_wilsonActionHessian_le_orthant Λ β hβ U X hX,
    orthant_threshold_gt_naive hN,
    fun hlt => ⟨orthant_curvature_modulus_pos hN hlt,
      fun F hF => ⟨fun U => wilsonGamma2_ge_orthant_bakry_emery hN Λ β hβ hF U,
        gibbs_lichnerowicz_ineq_orthant hN Λ β hβ hF⟩⟩⟩

end YangMillsMassGap.Research.OrthantCornerHessianSharpening
