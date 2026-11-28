import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# YangMillsMassGap.Research.WeingartenSUN

First and second Haar moments of `SU(N)` for general `N ≥ 2`, computed against the
canonical normalised Haar probability measure `sunHaarMeasure N` of `Research.SUNHaar`.

* `sun_first_moment_zero`: `∫ U, U_{ij} dU = 0`.
* `sun_weingarten_orthogonality`:
  `∫ U, U_{ij} conj(U_{kl}) dU = δ_{ik} δ_{jl} / N` and the single-link gluing identity
  `∫ U, Tr(A U) Tr(U⁻¹ B) dU = Tr(A B) / N`.

Technique: signed monomial matrices `M(σ, s)_{ab} = [a = σ b] s_a` with unimodular `s`
and `sign σ * ∏ s = 1` lie in `SU(N)`; diagonal ones produce phase factors on rows and
columns, signed transpositions permute columns. Left / right Haar invariance then forces
the moments.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory YangMillsMassGap.Research.SUNHaar

namespace YangMillsMassGap.Research.WeingartenSUN

variable {N : ℕ}

/-! ## 1. Signed monomial elements of `SU(N)` -/

/-- Signed monomial matrix `M(σ, s)_{ab} = if a = σ b then s a else 0`. -/
def monMat (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => if a = σ b then s a else 0

theorem monMat_eq_submatrix (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ) :
    monMat σ s = (Matrix.diagonal s).submatrix id σ := by
  ext a b
  simp [monMat, Matrix.diagonal_apply]

theorem monMat_mem (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ)
    (hs : ∀ m, star (s m) * s m = 1)
    (hdet : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ m, s m = 1) :
    monMat σ s ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · ext a c
    simp only [Matrix.mul_apply, Matrix.star_apply, monMat, Matrix.of_apply, Matrix.one_apply]
    have : ∀ m : Fin N, star (if m = σ a then s m else 0) * (if m = σ c then s m else 0) =
        if m = σ a then (if σ a = σ c then 1 else 0) else 0 := by
      intro m
      by_cases hm : m = σ a
      · subst hm
        by_cases h : σ a = σ c
        · simpa [h] using hs (σ c)
        · simp [h]
      · simp [hm]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true, EmbeddingLike.apply_eq_iff_eq]
  · rw [monMat_eq_submatrix, Matrix.det_permute', Matrix.det_diagonal]
    simpa using hdet

/-- The element `M(σ, s) ∈ SU(N)`. -/
def monSU (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ)
    (hs : ∀ m, star (s m) * s m = 1)
    (hdet : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ m, s m = 1) : SUN N :=
  ⟨monMat σ s, monMat_mem σ s hs hdet⟩

theorem monSU_mul_entry (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ) (hs hdet) (U : SUN N)
    (a b : Fin N) :
    (monSU σ s hs hdet * U).1 a b = s a * U.1 (σ.symm a) b := by
  change (monMat σ s * U.1) a b = _
  simp only [Matrix.mul_apply, monMat, Matrix.of_apply, ite_mul, zero_mul]
  have : ∀ m : Fin N, (a = σ m) ↔ (m = σ.symm a) := by
    intro m
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem monSU_one_mul_entry (s : Fin N → ℂ) (hs hdet) (U : SUN N) (a b : Fin N) :
    (monSU 1 s hs hdet * U).1 a b = s a * U.1 a b :=
  monSU_mul_entry 1 s hs hdet U a b

theorem mul_monSU_entry (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ) (hs hdet) (U : SUN N)
    (a b : Fin N) :
    (U * monSU σ s hs hdet).1 a b = U.1 a (σ b) * s (σ b) := by
  change (U.1 * monMat σ s) a b = _
  simp only [Matrix.mul_apply, monMat, Matrix.of_apply, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Two-site phase vector: `a` at `i`, `b` at `k`, `1` elsewhere. -/
def twoPhase (i k : Fin N) (a b : ℂ) (m : Fin N) : ℂ :=
  (if m = i then a else 1) * (if m = k then b else 1)

theorem twoPhase_unit {i k : Fin N} {a b : ℂ} (ha : star a * a = 1) (hb : star b * b = 1)
    (m : Fin N) : star (twoPhase i k a b m) * twoPhase i k a b m = 1 := by
  unfold twoPhase
  rw [star_mul]
  by_cases h1 : m = i <;> by_cases h2 : m = k
  · rw [if_pos h1, if_pos h2]
    calc star b * star a * (a * b) = (star a * a) * (star b * b) := by ring
      _ = 1 := by rw [ha, hb, one_mul]
  · rw [if_pos h1, if_neg h2, star_one, one_mul, mul_one]; exact ha
  · rw [if_neg h1, if_pos h2, star_one, mul_one, one_mul]; exact hb
  · rw [if_neg h1, if_neg h2]; simp

theorem twoPhase_det {i k : Fin N} {a b : ℂ} (hab : a * b = 1) :
    ((Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) : ℤ) : ℂ) * ∏ m, twoPhase i k a b m = 1 := by
  simp only [twoPhase, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
  exact hab

theorem twoPhase_left {i k : Fin N} (hik : i ≠ k) (a b : ℂ) :
    twoPhase i k a b i = a := by
  simp [twoPhase, hik]

theorem twoPhase_right {i k : Fin N} (hik : i ≠ k) (a b : ℂ) :
    twoPhase i k a b k = b := by
  simp [twoPhase, hik.symm]

/-! ## 2. Continuity, boundedness, integrability -/

theorem continuous_entry (i j : Fin N) : Continuous (fun U : SUN N => U.1 i j) :=
  continuous_subtype_val.matrix_elem i j

theorem entry_norm_le_one (U : SUN N) (i j : Fin N) : ‖U.1 i j‖ ≤ 1 :=
  entry_norm_le_one_of_mem_specialUnitaryGroup U.2 i j

theorem integrable_entry (i j : Fin N) :
    Integrable (fun U : SUN N => U.1 i j) (sunHaarMeasure N) :=
  Integrable.of_bound (continuous_entry i j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun U => entry_norm_le_one U i j)

theorem integrable_entry_mul_star (i j k l : Fin N) :
    Integrable (fun U : SUN N => U.1 i j * star (U.1 k l)) (sunHaarMeasure N) := by
  refine Integrable.of_bound
    ((continuous_entry i j).mul (continuous_star.comp (continuous_entry k l))).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun U => ?_)
  rw [norm_mul, norm_star]
  have h1 := entry_norm_le_one U i j
  have h2 := entry_norm_le_one U k l
  nlinarith [norm_nonneg (U.1 i j), norm_nonneg (U.1 k l)]

theorem row_sq_sum (U : SUN N) (i : Fin N) :
    ∑ j, U.1 i j * star (U.1 i j) = 1 := by
  have hU : U.1 * star U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have hii : (U.1 * star U.1) i i = 1 := by rw [hU]; simp
  simpa [Matrix.mul_apply, Matrix.star_apply] using hii

theorem inv_val (U : SUN N) : (U⁻¹).1 = star U.1 := by
  have hU : U.1 * star U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have hmul : (U⁻¹).1 * U.1 = 1 := congrArg Subtype.val (inv_mul_cancel U)
  calc
    (U⁻¹).1 = (U⁻¹).1 * (U.1 * star U.1) := by rw [hU, Matrix.mul_one]
    _ = ((U⁻¹).1 * U.1) * star U.1 := (Matrix.mul_assoc _ _ _).symm
    _ = star U.1 := by rw [hmul, Matrix.one_mul]

/-- If `x = -x` in `ℂ` then `x = 0`. -/
theorem eq_zero_of_eq_neg {x : ℂ} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℂ) * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ## 3. Target statements -/

/-- **YM-PW01**: first Haar moment of `SU(N)` vanishes, `∫ U_{ij} dU = 0` (`N ≥ 2`). -/
def Stmt_SUNFirstMomentZero : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (i j : Fin N),
    ∫ U : SUN N, U.1 i j ∂(YangMillsMassGap.Research.SUNHaar.sunHaarMeasure N) = 0

/-- **YM-PW02**: `SU(N)` Weingarten orthogonality `∫ U_{ij} conj(U_{kl}) dU = δδ / N` and
the single-link gluing identity `∫ Tr(A U) Tr(U⁻¹ B) dU = Tr(A B) / N`. -/
def Stmt_SUNWeingartenOrthogonality : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    (∀ (i j k l : Fin N),
      ∫ U : SUN N, U.1 i j * star (U.1 k l)
          ∂(YangMillsMassGap.Research.SUNHaar.sunHaarMeasure N) =
        if i = k ∧ j = l then (1 / (N : ℂ)) else 0) ∧
    (∀ (A B : Matrix (Fin N) (Fin N) ℂ),
      ∫ U : SUN N, Matrix.trace (A * U.1) * Matrix.trace ((U⁻¹).1 * B)
          ∂(YangMillsMassGap.Research.SUNHaar.sunHaarMeasure N) =
        (1 / (N : ℂ)) * Matrix.trace (A * B))

/-! ## 4. Proofs -/

theorem exists_ne_of_two_le (hN : 2 ≤ N) (i : Fin N) : ∃ k : Fin N, k ≠ i := by
  by_cases h : (i : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun h' => by
      have := congrArg Fin.val h'; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h' => by
      have := congrArg Fin.val h'; simp at this; omega⟩

theorem sun_first_moment_zero : Stmt_SUNFirstMomentZero := by
  intro N hN i j
  obtain ⟨k, hk⟩ := exists_ne_of_two_le hN i
  have hik : i ≠ k := fun h => hk h.symm
  let D : SUN N := monSU 1 (twoPhase i k (-1) (-1))
    (twoPhase_unit (by simp) (by simp)) (twoPhase_det (by norm_num))
  have hshift := integral_mul_left_eq_self (μ := sunHaarMeasure N) (fun U : SUN N => U.1 i j) D
  have hpt : ∀ U : SUN N, (D * U).1 i j = -(U.1 i j) := by
    intro U
    simp only [D, monSU_one_mul_entry, twoPhase_left hik]
    ring
  simp only [hpt, integral_neg] at hshift
  exact eq_zero_of_eq_neg hshift.symm

theorem sun_entry_mul_star_row_ne {i k : Fin N} (hik : i ≠ k) (j l : Fin N) :
    ∫ U : SUN N, U.1 i j * star (U.1 k l) ∂(sunHaarMeasure N) = 0 := by
  let D : SUN N := monSU 1 (twoPhase i k Complex.I (-Complex.I))
    (twoPhase_unit (by simp) (by simp)) (twoPhase_det (by simp))
  have hshift := integral_mul_left_eq_self (μ := sunHaarMeasure N)
    (fun U : SUN N => U.1 i j * star (U.1 k l)) D
  have hpt : ∀ U : SUN N, (D * U).1 i j * star ((D * U).1 k l) = -(U.1 i j * star (U.1 k l)) := by
    intro U
    simp only [D, monSU_one_mul_entry, twoPhase_left hik, twoPhase_right hik, star_mul, star_neg, Complex.star_def, Complex.conj_I]
    linear_combination (U.1 i j * (starRingEnd ℂ) (U.1 k l)) * Complex.I_sq
  simp only [hpt, integral_neg] at hshift
  exact eq_zero_of_eq_neg hshift.symm

theorem sun_entry_mul_star_col_ne {j l : Fin N} (hjl : j ≠ l) (i k : Fin N) :
    ∫ U : SUN N, U.1 i j * star (U.1 k l) ∂(sunHaarMeasure N) = 0 := by
  let D : SUN N := monSU 1 (twoPhase j l Complex.I (-Complex.I))
    (twoPhase_unit (by simp) (by simp)) (twoPhase_det (by simp))
  have hshift := integral_mul_right_eq_self (μ := sunHaarMeasure N)
    (fun U : SUN N => U.1 i j * star (U.1 k l)) D
  have hpt : ∀ U : SUN N, (U * D).1 i j * star ((U * D).1 k l) = -(U.1 i j * star (U.1 k l)) := by
    intro U
    simp only [D, mul_monSU_entry, twoPhase_left hjl, twoPhase_right hjl,
      Equiv.Perm.one_apply, star_mul, star_neg, Complex.star_def, Complex.conj_I]
    linear_combination (U.1 i j * (starRingEnd ℂ) (U.1 k l)) * Complex.I_sq
  simp only [hpt, integral_neg] at hshift
  exact eq_zero_of_eq_neg hshift.symm

/-- Signed column transposition: all `∫ |U_{ij}|²` agree along a row. -/
theorem sun_sq_col_eq (i j l : Fin N) :
    ∫ U : SUN N, U.1 i l * star (U.1 i l) ∂(sunHaarMeasure N) =
      ∫ U : SUN N, U.1 i j * star (U.1 i j) ∂(sunHaarMeasure N) := by
  by_cases hjl : j = l
  · rw [hjl]
  let s : Fin N → ℂ := fun m => if m = l then -1 else 1
  have hs : ∀ m, star (s m) * s m = 1 := by
    intro m; by_cases h : m = l <;> simp [s, h]
  have hdet : ((Equiv.Perm.sign (Equiv.swap j l) : ℤ) : ℂ) * ∏ m, s m = 1 := by
    rw [Equiv.Perm.sign_swap hjl]
    simp [s, Finset.prod_ite_eq']
  let P : SUN N := monSU (Equiv.swap j l) s hs hdet
  have hshift := integral_mul_right_eq_self (μ := sunHaarMeasure N)
    (fun U : SUN N => U.1 i j * star (U.1 i j)) P
  have hpt : ∀ U : SUN N, (U * P).1 i j * star ((U * P).1 i j) = U.1 i l * star (U.1 i l) := by
    intro U
    simp only [P, mul_monSU_entry, Equiv.swap_apply_left, star_mul]
    have h1 : star (s l) * s l = 1 := hs l
    linear_combination (U.1 i l * star (U.1 i l)) * h1
  simp only [hpt] at hshift
  exact hshift

theorem sun_sq_eq_inv (hN : 1 ≤ N) (i j : Fin N) :
    ∫ U : SUN N, U.1 i j * star (U.1 i j) ∂(sunHaarMeasure N) = 1 / (N : ℂ) := by
  have hsum : ∑ l, ∫ U : SUN N, U.1 i l * star (U.1 i l) ∂(sunHaarMeasure N) = 1 := by
    rw [← integral_finsetSum _ (fun l _ => integrable_entry_mul_star i l i l)]
    simp only [row_sq_sum, integral_const, probReal_univ, one_smul]
  simp only [sun_sq_col_eq i j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp
  linear_combination hsum

theorem sun_entry_mul_star (hN : 1 ≤ N) (i j k l : Fin N) :
    ∫ U : SUN N, U.1 i j * star (U.1 k l) ∂(sunHaarMeasure N) =
      if i = k ∧ j = l then (1 / (N : ℂ)) else 0 := by
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl
      simp only [and_self, ite_true]
      exact sun_sq_eq_inv hN i j
    · simp only [hjl, and_false, ite_false]
      exact sun_entry_mul_star_col_ne hjl i i
  · simp only [hik, false_and, ite_false]
    exact sun_entry_mul_star_row_ne hik j l

theorem sun_glue_trace (hN : 1 ≤ N) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U : SUN N, Matrix.trace (A * U.1) * Matrix.trace ((U⁻¹).1 * B) ∂(sunHaarMeasure N) =
      (1 / (N : ℂ)) * Matrix.trace (A * B) := by
  have hfun : ∀ U : SUN N, Matrix.trace (A * U.1) * Matrix.trace ((U⁻¹).1 * B) =
      ∑ a, ∑ b, ∑ c, ∑ d, (A c d * B b a) * (U.1 d c * star (U.1 b a)) := by
    intro U
    rw [inv_val]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  simp_rw [hfun]
  have hint : ∀ a b c d : Fin N, Integrable
      (fun U : SUN N => (A c d * B b a) * (U.1 d c * star (U.1 b a))) (sunHaarMeasure N) :=
    fun a b c d => (integrable_entry_mul_star d c b a).const_mul _
  have h4 : ∀ a b c : Fin N,
      ∫ U : SUN N, ∑ d, (A c d * B b a) * (U.1 d c * star (U.1 b a)) ∂(sunHaarMeasure N) =
        ∑ d, (A c d * B b a) * (if d = b ∧ c = a then (1 / (N : ℂ)) else 0) := by
    intro a b c
    rw [integral_finsetSum _ (fun d _ => hint a b c d)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, sun_entry_mul_star hN]
  have h3 : ∀ a b : Fin N,
      ∫ U : SUN N, ∑ c, ∑ d, (A c d * B b a) * (U.1 d c * star (U.1 b a)) ∂(sunHaarMeasure N) =
        ∑ c, ∑ d, (A c d * B b a) * (if d = b ∧ c = a then (1 / (N : ℂ)) else 0) := by
    intro a b
    rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun d _ => hint a b c d)]
    exact Finset.sum_congr rfl fun c _ => h4 a b c
  have h2 : ∀ a : Fin N,
      ∫ U : SUN N, ∑ b, ∑ c, ∑ d, (A c d * B b a) * (U.1 d c * star (U.1 b a))
          ∂(sunHaarMeasure N) =
        ∑ b, ∑ c, ∑ d, (A c d * B b a) * (if d = b ∧ c = a then (1 / (N : ℂ)) else 0) := by
    intro a
    rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun d _ => hint a b c d)]
    exact Finset.sum_congr rfl fun b _ => h3 a b
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint a b c d)]
  rw [Finset.sum_congr rfl fun a _ => h2 a]
  simp only [ite_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **YM-PW02** proof. -/
theorem sun_weingarten_orthogonality : Stmt_SUNWeingartenOrthogonality := by
  intro N hN
  exact ⟨fun i j k l => sun_entry_mul_star (by omega) i j k l,
    fun A B => sun_glue_trace (by omega) A B⟩

end YangMillsMassGap.Research.WeingartenSUN
