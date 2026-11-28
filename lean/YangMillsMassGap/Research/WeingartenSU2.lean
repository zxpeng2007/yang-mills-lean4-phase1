import YangMillsMassGap.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# YangMillsMassGap.Research.WeingartenSU2

Exact `SU(2)` Weingarten / Schur Haar integration identities — the algebraic foundation
of the strong-coupling cluster expansion for 4D `SU(2)` Wilson lattice gauge theory.

## Main Definitions & Target Statements
- `negOneSU2`, `diagISU2`, `swapJSU2`: Explicit elements `-I₂`, `diag(i, -i)`, and
  `J = !![0, -1; 1, 0]` of `SUN 2 = Matrix.specialUnitaryGroup (Fin 2) ℂ`.
- `Stmt_SU2FirstMomentZero` (`YM-C01`): Exact vanishing of the first Haar moment
  `∫ U : SUN 2, U.1 i j ∂μ = 0` under `-I₂` left-invariance.
- `Stmt_SU2WeingartenOrthogonality` (`YM-C02`): Exact second-moment Weingarten orthogonality
  `∫ U : SUN 2, U.1 i j * star (U.1 k l) ∂μ = if i = k ∧ j = l then (1 / 2 : ℂ) else 0`
  for any bi-invariant Borel probability measure `μ` on `SUN 2`.

## Strong-Coupling Corollaries
- `su2_trace_first_moment_zero`: `∫ U, Tr(U) ∂μ = 0`.
- `su2_weingarten_trace_fusion`: `∫ U, Tr(A U) * star (Tr(B U)) ∂μ = (1/2) Tr(A B†)`.
- `su2_plaquette_glue_trace`: `∫ U, Tr(A U) * Tr(U⁻¹ B) ∂μ = (1/2) Tr(A B)` (exact
  single-link plaquette fusion identity for the `SU(2)` strong-coupling expansion).
- `su2_fund_character_norm_sq`: `∫ U, Tr(U) * star (Tr(U)) ∂μ = 1`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory

namespace YangMillsMassGap.Research.WeingartenSU2

/-! ## 1. Explicit `SU(2)` Symmetry Elements -/

/-- The central element `-I₂ ∈ SU(2)`. -/
def negOneSU2 : SUN 2 :=
  ⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨by simp, ?_⟩
    simp [Matrix.det_neg]⟩

/-- Underlying matrix of the diagonal phase element `diag(i, -i) ∈ SU(2)`. -/
def diagIMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 0; 0, -Complex.I]

/-- The diagonal phase matrix `diag(i, -i) ∈ SU(2)`. -/
def diagISU2 : SUN 2 :=
  ⟨diagIMat, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagIMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    · simp [diagIMat, Matrix.det_fin_two]⟩

/-- Phase character `i ↦ (if i = 0 then i else -i)` associated with `diagISU2`. -/
def su2Phase (i : Fin 2) : ℂ :=
  if i = 0 then Complex.I else -Complex.I

/-- Underlying matrix of the Weyl reflection `J = !![0, -1; 1, 0] ∈ SU(2)`. -/
def swapJMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), -1; 1, 0]

/-- The Weyl reflection `J = !![0, -1; 1, 0] ∈ SU(2)` swapping color indices `0 ↔ 1`. -/
def swapJSU2 : SUN 2 :=
  ⟨swapJMat, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [swapJMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    · simp [swapJMat, Matrix.det_fin_two]⟩

/-! ## 2. Entrywise Action & Unitarity Identities -/

theorem negOneSU2_mul_entry (U : SUN 2) (i j : Fin 2) :
    (negOneSU2 * U).1 i j = -(U.1 i j) := by
  change ((-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * U.1) i j = -(U.1 i j)
  simp

theorem diagISU2_mul_entry (U : SUN 2) (i j : Fin 2) :
    (diagISU2 * U).1 i j = su2Phase i * U.1 i j := by
  change (diagIMat * U.1) i j = su2Phase i * U.1 i j
  fin_cases i <;> simp [diagIMat, su2Phase, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_diagISU2_entry (U : SUN 2) (i j : Fin 2) :
    (U * diagISU2).1 i j = U.1 i j * su2Phase j := by
  change (U.1 * diagIMat) i j = U.1 i j * su2Phase j
  fin_cases j <;> simp [diagIMat, su2Phase, Matrix.mul_apply, Fin.sum_univ_two]

theorem su2Phase_mul_star_of_ne {i k : Fin 2} (h : i ≠ k) :
    su2Phase i * star (su2Phase k) = -1 := by
  fin_cases i <;> fin_cases k <;> simp_all [su2Phase]

theorem swapJSU2_mul_entry_zero (U : SUN 2) (j : Fin 2) :
    (swapJSU2 * U).1 0 j = -(U.1 1 j) := by
  change (swapJMat * U.1) 0 j = -(U.1 1 j)
  simp [swapJMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_swapJSU2_entry_zero (U : SUN 2) (i : Fin 2) :
    (U * swapJSU2).1 i 0 = U.1 i 1 := by
  change (U.1 * swapJMat) i 0 = U.1 i 1
  simp [swapJMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Unitarity row normalization: `|U_{i0}|² + |U_{i1}|² = 1` for every `U ∈ SU(2)`. -/
theorem su2_row_sq_sum (U : SUN 2) (i : Fin 2) :
    U.1 i 0 * star (U.1 i 0) + U.1 i 1 * star (U.1 i 1) = 1 := by
  have hU : U.1 * star U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have hii : (U.1 * star U.1) i i = 1 := by
    rw [hU]
    simp
  simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using hii

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

/-- Every matrix entry of `U ∈ SU(2)` has norm at most `1`. -/
theorem su2_entry_norm_le_one (U : SUN 2) (i j : Fin 2) :
    ‖U.1 i j‖ ≤ 1 := by
  have hrow := congrArg Complex.re (su2_row_sq_sum U i)
  have hre : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re, Complex.one_re, hre] at hrow
  have hsq : ‖U.1 i j‖ ^ 2 ≤ 1 := by
    rcases fin2_cases j with rfl | rfl
    · nlinarith [sq_nonneg ‖U.1 i 1‖]
    · nlinarith [sq_nonneg ‖U.1 i 0‖]
  nlinarith [norm_nonneg (U.1 i j)]

/-- For `U ∈ SU(2)`, the inverse matrix equals the conjugate transpose `star U.1`. -/
theorem su2_inv_val (U : SUN 2) : (U⁻¹).1 = star U.1 := by
  have hU : U.1 * star U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have hmul : (U⁻¹).1 * U.1 = 1 := congrArg Subtype.val (inv_mul_cancel U)
  calc
    (U⁻¹).1 = (U⁻¹).1 * 1 := (Matrix.mul_one _).symm
    _ = (U⁻¹).1 * (U.1 * star U.1) := by rw [hU]
    _ = ((U⁻¹).1 * U.1) * star U.1 := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * star U.1 := by rw [hmul]
    _ = star U.1 := Matrix.one_mul _

/-! ## 3. Continuity, Integrability, and Measure-Invariance Helpers -/

theorem continuous_su2_entry (i j : Fin 2) :
    Continuous (fun U : SUN 2 => U.1 i j) :=
  continuous_subtype_val.matrix_elem i j

theorem continuous_su2_entry_mul_star (i j k l : Fin 2) :
    Continuous (fun U : SUN 2 => U.1 i j * star (U.1 k l)) :=
  (continuous_su2_entry i j).mul (continuous_star.comp (continuous_su2_entry k l))

section MeasureHelpers

set_option linter.concreteInstances false

theorem su2_integrable_entry
    [MeasurableSpace (SUN 2)] [BorelSpace (SUN 2)]
    (μ : Measure (SUN 2)) [IsFiniteMeasure μ] (i j : Fin 2) :
    Integrable (fun U : SUN 2 => U.1 i j) μ :=
  Integrable.of_bound (continuous_su2_entry i j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun U => su2_entry_norm_le_one U i j)

theorem su2_integrable_entry_mul_star
    [MeasurableSpace (SUN 2)] [BorelSpace (SUN 2)]
    (μ : Measure (SUN 2)) [IsFiniteMeasure μ] (i j k l : Fin 2) :
    Integrable (fun U : SUN 2 => U.1 i j * star (U.1 k l)) μ := by
  refine Integrable.of_bound (continuous_su2_entry_mul_star i j k l).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun U => ?_)
  rw [norm_mul, norm_star]
  have h1 := su2_entry_norm_le_one U i j
  have h2 := su2_entry_norm_le_one U k l
  nlinarith [norm_nonneg (U.1 i j), norm_nonneg (U.1 k l)]

theorem integral_left_mul_eq
    [MeasurableSpace (SUN 2)] [BorelSpace (SUN 2)]
    {μ : Measure (SUN 2)} {g : SUN 2}
    (hg : Measure.map (fun U : SUN 2 => g * U) μ = μ)
    {f : SUN 2 → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫ U : SUN 2, f (g * U) ∂μ = ∫ U : SUN 2, f U ∂μ := by
  have hmeas : AEMeasurable (fun U : SUN 2 => g * U) μ :=
    (continuous_const.mul continuous_id).measurable.aemeasurable
  have hf' : AEStronglyMeasurable f (Measure.map (fun U : SUN 2 => g * U) μ) := by
    rwa [hg]
  rw [← integral_map hmeas hf', hg]

theorem integral_right_mul_eq
    [MeasurableSpace (SUN 2)] [BorelSpace (SUN 2)]
    {μ : Measure (SUN 2)} {g : SUN 2}
    (hg : Measure.map (fun U : SUN 2 => U * g) μ = μ)
    {f : SUN 2 → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫ U : SUN 2, f (U * g) ∂μ = ∫ U : SUN 2, f U ∂μ := by
  have hmeas : AEMeasurable (fun U : SUN 2 => U * g) μ :=
    (continuous_id.mul continuous_const).measurable.aemeasurable
  have hf' : AEStronglyMeasurable f (Measure.map (fun U : SUN 2 => U * g) μ) := by
    rwa [hg]
  rw [← integral_map hmeas hf', hg]

end MeasureHelpers

/-! ## 4. Canonical Target Statements (`YM-C01` and `YM-C02`) -/

/-- **Gap YM-C01**: Exact `SU(2)` Haar First-Moment Vanishing.
    For any Borel finite measure `μ` on `SU(2)` invariant under left multiplication by
    `-I₂ ∈ SU(2)`, every matrix entry integrates to zero: `∫ U, U_{ij} dμ = 0`. -/
def Stmt_SU2FirstMomentZero : Prop :=
  ∀ [MeasurableSpace (SUN 2)] [BorelSpace (SUN 2)]
    (μ : Measure (SUN 2)) [IsFiniteMeasure μ],
    Measure.map (fun U : SUN 2 => negOneSU2 * U) μ = μ →
    ∀ (i j : Fin 2), ∫ U : SUN 2, U.1 i j ∂μ = 0

/-- **Gap YM-C02**: Exact `SU(2)` Weingarten Orthogonality.
    For any bi-invariant Borel probability measure `μ` on `SU(2)` (in particular,
    normalized Haar measure), the matrix-element two-point integrals satisfy
    `∫ U, U_{ij} U*_{kl} dμ = (1 / 2) δ_{ik} δ_{jl}`. -/
def Stmt_SU2WeingartenOrthogonality : Prop :=
  ∀ [MeasurableSpace (SUN 2)] [BorelSpace (SUN 2)]
    (μ : Measure (SUN 2)) [IsProbabilityMeasure μ],
    (∀ g : SUN 2, Measure.map (fun U : SUN 2 => g * U) μ = μ) →
    (∀ g : SUN 2, Measure.map (fun U : SUN 2 => U * g) μ = μ) →
    ∀ (i j k l : Fin 2),
      ∫ U : SUN 2, U.1 i j * star (U.1 k l) ∂μ =
        if i = k ∧ j = l then (1 / 2 : ℂ) else 0

/-! ## 5. Reusable Proofs & Strong-Coupling Trace-Fusion Corollaries -/

theorem su2_first_moment_zero : Stmt_SU2FirstMomentZero := by
  intro _ _ μ _ hinv i j
  have hshift :=
    integral_left_mul_eq hinv (continuous_su2_entry i j).aestronglyMeasurable
  have hneg :
      ∫ U : SUN 2, (negOneSU2 * U).1 i j ∂μ = -∫ U : SUN 2, U.1 i j ∂μ := by
    simp_rw [negOneSU2_mul_entry]
    exact integral_neg _
  have heq : ∫ U : SUN 2, U.1 i j ∂μ = -∫ U : SUN 2, U.1 i j ∂μ :=
    hshift.symm.trans hneg
  have htwo : (2 : ℂ) * ∫ U : SUN 2, U.1 i j ∂μ = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

theorem su2_weingarten_orthogonality : Stmt_SU2WeingartenOrthogonality := by
  intro _ _ μ _ hL hR i j k l
  -- Step 1: Off-diagonal row indices vanish via left multiplication by `diag(i, -i)`.
  have h_row_ne : ∀ {a b c d : Fin 2}, a ≠ c →
      ∫ U : SUN 2, U.1 a b * star (U.1 c d) ∂μ = 0 := by
    intro a b c d hac
    have hshift :=
      integral_left_mul_eq (hL diagISU2)
        (continuous_su2_entry_mul_star a b c d).aestronglyMeasurable
    have hpoint : ∀ U : SUN 2,
        (diagISU2 * U).1 a b * star ((diagISU2 * U).1 c d) =
          -(U.1 a b * star (U.1 c d)) := by
      intro U
      rw [diagISU2_mul_entry, diagISU2_mul_entry, star_mul]
      have hphase := su2Phase_mul_star_of_ne hac
      calc
        su2Phase a * U.1 a b * (star (U.1 c d) * star (su2Phase c))
            = (su2Phase a * star (su2Phase c)) * (U.1 a b * star (U.1 c d)) := by ring
        _ = (-1) * (U.1 a b * star (U.1 c d)) := by rw [hphase]
        _ = -(U.1 a b * star (U.1 c d)) := by ring
    have hneg :
        ∫ U : SUN 2, (diagISU2 * U).1 a b * star ((diagISU2 * U).1 c d) ∂μ =
          -∫ U : SUN 2, U.1 a b * star (U.1 c d) ∂μ := by
      simp_rw [hpoint]
      exact integral_neg _
    have heq :
        ∫ U : SUN 2, U.1 a b * star (U.1 c d) ∂μ =
          -∫ U : SUN 2, U.1 a b * star (U.1 c d) ∂μ :=
      hshift.symm.trans hneg
    have htwo : (2 : ℂ) * ∫ U : SUN 2, U.1 a b * star (U.1 c d) ∂μ = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  -- Step 2: Off-diagonal column indices vanish via right multiplication by `diag(i, -i)`.
  have h_col_ne : ∀ {a b c d : Fin 2}, b ≠ d →
      ∫ U : SUN 2, U.1 a b * star (U.1 c d) ∂μ = 0 := by
    intro a b c d hbd
    have hshift :=
      integral_right_mul_eq (hR diagISU2)
        (continuous_su2_entry_mul_star a b c d).aestronglyMeasurable
    have hpoint : ∀ U : SUN 2,
        (U * diagISU2).1 a b * star ((U * diagISU2).1 c d) =
          -(U.1 a b * star (U.1 c d)) := by
      intro U
      rw [mul_diagISU2_entry, mul_diagISU2_entry, star_mul]
      have hphase := su2Phase_mul_star_of_ne hbd
      calc
        U.1 a b * su2Phase b * (star (su2Phase d) * star (U.1 c d))
            = (su2Phase b * star (su2Phase d)) * (U.1 a b * star (U.1 c d)) := by ring
        _ = (-1) * (U.1 a b * star (U.1 c d)) := by rw [hphase]
        _ = -(U.1 a b * star (U.1 c d)) := by ring
    have hneg :
        ∫ U : SUN 2, (U * diagISU2).1 a b * star ((U * diagISU2).1 c d) ∂μ =
          -∫ U : SUN 2, U.1 a b * star (U.1 c d) ∂μ := by
      simp_rw [hpoint]
      exact integral_neg _
    have heq :
        ∫ U : SUN 2, U.1 a b * star (U.1 c d) ∂μ =
          -∫ U : SUN 2, U.1 a b * star (U.1 c d) ∂μ :=
      hshift.symm.trans hneg
    have htwo : (2 : ℂ) * ∫ U : SUN 2, U.1 a b * star (U.1 c d) ∂μ = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  -- Step 3: All four diagonal integrals agree via left/right multiplication by `J`.
  have h_row_swap : ∀ b : Fin 2,
      ∫ U : SUN 2, U.1 1 b * star (U.1 1 b) ∂μ =
        ∫ U : SUN 2, U.1 0 b * star (U.1 0 b) ∂μ := by
    intro b
    have hshift :=
      integral_left_mul_eq (hL swapJSU2)
        (continuous_su2_entry_mul_star 0 b 0 b).aestronglyMeasurable
    have hpoint : ∀ U : SUN 2,
        (swapJSU2 * U).1 0 b * star ((swapJSU2 * U).1 0 b) =
          U.1 1 b * star (U.1 1 b) := by
      intro U
      rw [swapJSU2_mul_entry_zero, star_neg, neg_mul_neg]
    simpa only [hpoint] using hshift
  have h_col_swap : ∀ a : Fin 2,
      ∫ U : SUN 2, U.1 a 1 * star (U.1 a 1) ∂μ =
        ∫ U : SUN 2, U.1 a 0 * star (U.1 a 0) ∂μ := by
    intro a
    have hshift :=
      integral_right_mul_eq (hR swapJSU2)
        (continuous_su2_entry_mul_star a 0 a 0).aestronglyMeasurable
    have hpoint : ∀ U : SUN 2,
        (U * swapJSU2).1 a 0 * star ((U * swapJSU2).1 a 0) =
          U.1 a 1 * star (U.1 a 1) := by
      intro U
      rw [mul_swapJSU2_entry_zero]
    simpa only [hpoint] using hshift
  -- Step 4: Unitarity row sum `|U_{00}|² + |U_{01}|² = 1` fixes each diagonal integral to `1 / 2`.
  have h_sum_one :
      (∫ U : SUN 2, U.1 0 0 * star (U.1 0 0) ∂μ) +
        (∫ U : SUN 2, U.1 0 1 * star (U.1 0 1) ∂μ) = 1 := by
    rw [← integral_add (su2_integrable_entry_mul_star μ 0 0 0 0)
      (su2_integrable_entry_mul_star μ 0 1 0 1)]
    have h1 :
        (fun U : SUN 2 => U.1 0 0 * star (U.1 0 0) + U.1 0 1 * star (U.1 0 1)) =
          fun _ => (1 : ℂ) := by
      funext U
      exact su2_row_sq_sum U 0
    rw [h1, integral_const, probReal_univ, one_smul]
  have h00 : ∫ U : SUN 2, U.1 0 0 * star (U.1 0 0) ∂μ = (1 / 2 : ℂ) := by
    have h01 := h_col_swap 0
    rw [h01] at h_sum_one
    linear_combination h_sum_one / 2
  have hdiag : ∀ a b : Fin 2,
      ∫ U : SUN 2, U.1 a b * star (U.1 a b) ∂μ = (1 / 2 : ℂ) := by
    intro a b
    rcases fin2_cases a with rfl | rfl <;>
      rcases fin2_cases b with rfl | rfl
    · exact h00
    · rw [h_col_swap 0, h00]
    · rw [h_row_swap 0, h00]
    · rw [h_row_swap 1, h_col_swap 0, h00]
  -- Assemble all cases `(i, j, k, l)`.
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl
      simp only [and_self, ↓reduceIte]
      exact hdiag i j
    · simp only [hjl, and_false, ↓reduceIte]
      exact h_col_ne hjl
  · simp only [hik, false_and, ↓reduceIte]
    exact h_row_ne hik

section Corollaries

set_option linter.concreteInstances false

/-- Corollary: The Haar expectation of the fundamental `SU(2)` character vanishes:
    `∫ U, Tr(U) dμ = 0`. -/
theorem su2_trace_first_moment_zero
    [MeasurableSpace (SUN 2)] [BorelSpace (SUN 2)]
    (μ : Measure (SUN 2)) [IsFiniteMeasure μ]
    (hinv : Measure.map (fun U : SUN 2 => negOneSU2 * U) μ = μ) :
    ∫ U : SUN 2, Matrix.trace U.1 ∂μ = 0 := by
  have htr : (fun U : SUN 2 => Matrix.trace U.1) =
      fun U => U.1 0 0 + U.1 1 1 := by
    funext U
    simp [Matrix.trace, Fin.sum_univ_two]
  rw [htr, integral_add (su2_integrable_entry μ 0 0) (su2_integrable_entry μ 1 1),
    su2_first_moment_zero μ hinv 0 0, su2_first_moment_zero μ hinv 1 1, add_zero]

/-- Corollary (Schur / Weingarten Trace-Fusion Identity):
    For any `A B : Matrix (Fin 2) (Fin 2) ℂ` and any bi-invariant Borel probability measure `μ`,
    `∫ U, Tr(A U) * star (Tr(B U)) dμ = (1 / 2) * Tr(A B†)`. -/
theorem su2_weingarten_trace_fusion
    [MeasurableSpace (SUN 2)] [BorelSpace (SUN 2)]
    (μ : Measure (SUN 2)) [IsProbabilityMeasure μ]
    (hL : ∀ g : SUN 2, Measure.map (fun U : SUN 2 => g * U) μ = μ)
    (hR : ∀ g : SUN 2, Measure.map (fun U : SUN 2 => U * g) μ = μ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ U : SUN 2, Matrix.trace (A * U.1) * star (Matrix.trace (B * U.1)) ∂μ =
      (1 / 2 : ℂ) * Matrix.trace (A * star B) := by
  have hexpand : ∀ U : SUN 2,
      Matrix.trace (A * U.1) * star (Matrix.trace (B * U.1)) =
        ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
          (A p.1 p.2 * star (B q.1 q.2)) * (U.1 p.2 p.1 * star (U.1 q.2 q.1)) := by
    intro U
    have hA : Matrix.trace (A * U.1) = ∑ p : Fin 2 × Fin 2, A p.1 p.2 * U.1 p.2 p.1 := by
      simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
    have hB : star (Matrix.trace (B * U.1)) =
        ∑ q : Fin 2 × Fin 2, star (B q.1 q.2) * star (U.1 q.2 q.1) := by
      simp [Matrix.trace, Matrix.mul_apply, star_mul, mul_comm, Fintype.sum_prod_type]
    rw [hA, hB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp_rw [hexpand]
  have hint_inner : ∀ p : Fin 2 × Fin 2,
      Integrable (fun U : SUN 2 => ∑ q : Fin 2 × Fin 2,
        (A p.1 p.2 * star (B q.1 q.2)) * (U.1 p.2 p.1 * star (U.1 q.2 q.1))) μ := by
    intro p
    refine integrable_finsetSum _ fun q _ => ?_
    exact (su2_integrable_entry_mul_star μ p.2 p.1 q.2 q.1).const_mul _
  rw [integral_finsetSum _ fun p _ => hint_inner p]
  have hterm : ∀ p : Fin 2 × Fin 2,
      ∫ U : SUN 2, (∑ q : Fin 2 × Fin 2,
        (A p.1 p.2 * star (B q.1 q.2)) * (U.1 p.2 p.1 * star (U.1 q.2 q.1))) ∂μ =
      (1 / 2 : ℂ) * (A p.1 p.2 * star (B p.1 p.2)) := by
    intro p
    rw [integral_finsetSum _ fun q _ =>
      (su2_integrable_entry_mul_star μ p.2 p.1 q.2 q.1).const_mul _]
    have hq : ∀ q : Fin 2 × Fin 2,
        ∫ U : SUN 2, (A p.1 p.2 * star (B q.1 q.2)) * (U.1 p.2 p.1 * star (U.1 q.2 q.1)) ∂μ =
          if q = p then (1 / 2 : ℂ) * (A p.1 p.2 * star (B p.1 p.2)) else 0 := by
      intro q
      rw [integral_const_mul, su2_weingarten_orthogonality μ hL hR p.2 p.1 q.2 q.1]
      by_cases hqp : q = p
      · subst hqp
        simp only [and_self, ↓reduceIte]
        ring
      · have hne : ¬ (p.2 = q.2 ∧ p.1 = q.1) := by
          rintro ⟨h2, h1⟩
          exact hqp (Prod.ext h1.symm h2.symm)
        simp [hqp, hne]
    simp_rw [hq]
    simp
  simp_rw [hterm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Fintype.sum_prod_type, Finset.mul_sum]

/-- Corollary (Exact Single-Link Plaquette Gluing Identity for 4D `SU(2)` Strong Coupling):
    Integrating a single shared link `U ∈ SU(2)` connecting two Wilson loops gives
    `∫ U, Tr(A U) * Tr(U⁻¹ B) dμ = (1 / 2) * Tr(A B)`. -/
theorem su2_plaquette_glue_trace
    [MeasurableSpace (SUN 2)] [BorelSpace (SUN 2)]
    (μ : Measure (SUN 2)) [IsProbabilityMeasure μ]
    (hL : ∀ g : SUN 2, Measure.map (fun U : SUN 2 => g * U) μ = μ)
    (hR : ∀ g : SUN 2, Measure.map (fun U : SUN 2 => U * g) μ = μ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ U : SUN 2, Matrix.trace (A * U.1) * Matrix.trace ((U⁻¹).1 * B) ∂μ =
      (1 / 2 : ℂ) * Matrix.trace (A * B) := by
  have hrew : ∀ U : SUN 2,
      Matrix.trace ((U⁻¹).1 * B) = star (Matrix.trace (star B * U.1)) := by
    intro U
    rw [su2_inv_val]
    have hst : star (star B * U.1) = star U.1 * B := by
      rw [star_mul, star_star]
    rw [← hst, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp_rw [hrew]
  simpa [star_star] using su2_weingarten_trace_fusion μ hL hR A (star B)

/-- Corollary: The fundamental character `χ_{1/2}(U) = Tr(U)` of `SU(2)` has unit `L²` norm:
    `∫ U, Tr(U) * star (Tr(U)) dμ = 1`. -/
theorem su2_fund_character_norm_sq
    [MeasurableSpace (SUN 2)] [BorelSpace (SUN 2)]
    (μ : Measure (SUN 2)) [IsProbabilityMeasure μ]
    (hL : ∀ g : SUN 2, Measure.map (fun U : SUN 2 => g * U) μ = μ)
    (hR : ∀ g : SUN 2, Measure.map (fun U : SUN 2 => U * g) μ = μ) :
    ∫ U : SUN 2, Matrix.trace U.1 * star (Matrix.trace U.1) ∂μ = 1 := by
  have h := su2_weingarten_trace_fusion μ hL hR 1 1
  simp only [Matrix.one_mul, star_one, Matrix.trace_one, Fintype.card_fin] at h
  simpa using h

end Corollaries

/-! ## 6. Compact Topological Group Structure of `SU(2)` (Non-Vacuity) -/

/-- `SU(2)` is a compact space (closed bounded subset of `M₂(ℂ)`). -/
theorem su2_compactSpace : CompactSpace (SUN 2) := by
  have hset : (SUN 2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {A | A * star A = 1} ∩ {A | A.det = 1} := by
    ext A
    simp [SUN, Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have hclosed : IsClosed (SUN 2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [hset]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have hsub : (SUN 2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆
      (Metric.closedBall (0 : ℂ) 1).matrix := by
    intro A hA i j
    simpa [Metric.mem_closedBall, dist_zero_right] using
      su2_entry_norm_le_one ⟨A, hA⟩ i j
  exact isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset hclosed hsub)

/-- `SU(2)` is a topological group (inversion is conjugate transpose, hence continuous). -/
theorem su2_isTopologicalGroup : IsTopologicalGroup (SUN 2) :=
  { toContinuousMul := inferInstance
    continuous_inv := Continuous.subtype_mk (continuous_star.comp continuous_subtype_val) _ }

end YangMillsMassGap.Research.WeingartenSU2
