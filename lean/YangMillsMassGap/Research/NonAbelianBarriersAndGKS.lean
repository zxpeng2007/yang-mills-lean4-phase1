import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.WeingartenSU2
import YangMillsMassGap.Research.WeingartenSUN
import YangMillsMassGap.Research.AbelianObstruction
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.CharacterPositivity
import YangMillsMassGap.Research.CenterVortices
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Non-Abelian Structural Barriers, `SU(2)` GKS Failure, `RP²` Sign Problem & 4D Maxwell Witness

This module formalizes four sharp structural and obstruction theorems separating 4D non-Abelian
`SU(N)` Yang–Mills lattice gauge theory from Abelian `U(1)` theory and naive monotonicity methods:

1. **Exact `SU(2)` GKS-I and GKS-II Failure**:
   Against the normalized `SU(2)` Haar measure `sunHaarMeasure 2`,
   `∫ Re Tr(U) = 0`, `∫ Re Tr(U²) = -1 < 0` (GKS-I failure),
   `∫ Re Tr(U) Re Tr(U³) = -1 < 0` (single-plaquette GKS-II failure), and
   `∫∫ Re Tr(U V) Re Tr(U V⁻¹) = -1/2 < 0` (two-plaquette figure-8 GKS-II failure).
2. **Exact `SU(2)` Frobenius–Schur `RP²` Character Sign Problem**:
   `∫ Tr(U²) = -1`, the 3-plaquette `RP²` hemi-cube fundamental character integral evaluates to
   `-1/4 < 0`, and for every `0 < a < 1/2` the strictly positive character-positive weight
   `f_a(U) = 1 + a Re Tr(U)` yields `Z_hemi(f_a) = 1 - a³ / 4 < 1 = Z_hemi(1)`, disproving
   non-Abelian character-domination monotonicity.
3. **Exact Center Cardinality & Discrete Action-Gap Separation**:
   For every `N ≥ 1`, `Subgroup.center (SUN N)` consists precisely of the `N` elements
   `centerElement N hN k` (`k : Fin N`), is finite of cardinality `N`, and for `N ≥ 2` every
   non-trivial center element has single-plaquette Wilson density at least
   `1 - cos(2π / N) > 0`; by contrast, `Subgroup.center U1 = ⊤` is infinite with arbitrarily
   small positive Wilson density.
4. **Explicit 4D Gapless Maxwell `t⁻⁴` `QuantumTheoryV2` Witness**:
   Constructs a concrete non-trivial, unique-vacuum, strongly continuous `QuantumTheoryV2` on
   `ℓ²(ℕ)` having no positive mass gap (`∀ Δ, ¬ HasMassGap Q Δ`), no exponential clustering
   (`∀ m, ¬ HasExponentialClustering Q m`), and an explicit state `φ` whose connected two-point
   function obeys two-sided `Θ((t + 1)⁻⁴)` algebraic decay for all `t ≥ 1`.
-/

noncomputable section

open scoped BigOperators ENNReal
open YangMillsMassGap MeasureTheory Filter Topology
  YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.WeingartenSU2
  YangMillsMassGap.Research.WeingartenSUN
  YangMillsMassGap.Research.AbelianObstruction
  YangMillsMassGap.Research.CharacterExpansion
  YangMillsMassGap.Research.CharacterPositivity
  YangMillsMassGap.Research.CenterVortices

namespace YangMillsMassGap.Research.NonAbelianBarriersAndGKS

/-! ## Canonical Target Statement (`YM-W530`) -/

/-- **Gap YM-W530**: Combined non-Abelian structural and obstruction barrier theorem:
    (1) exact `SU(2)` GKS-I and GKS-II failure;
    (2) exact `SU(2)` Frobenius–Schur indicator, 3-plaquette `RP²` hemi-cube sign problem, and
        disproof of character-domination partition-function monotonicity;
    (3) exact center cardinality separation `|Z(SU(N))| = N` with discrete action gap vs.
        infinite continuous center of `U(1)` with zero action gap;
    (4) explicit non-trivial, unique-vacuum, strongly continuous 4D Maxwell `t⁻⁴` gapless
        `QuantumTheoryV2` witness. -/
def Stmt_NonAbelianBarriersGKSAndMaxwellV2 : Prop :=
  -- (1) Exact SU(2) GKS-I and GKS-II counterexamples
  (let μ := SUNHaar.sunHaarMeasure 2
   (∫ U : SUN 2, (Matrix.trace U.1).re ∂μ = 0) ∧
   (∫ U : SUN 2, (Matrix.trace (U * U).1).re ∂μ = -1) ∧
   (∫ U : SUN 2, (Matrix.trace U.1).re * (Matrix.trace (U * U * U).1).re ∂μ = -1) ∧
   (∫ p : SUN 2 × SUN 2,
      (Matrix.trace (p.1 * p.2).1).re * (Matrix.trace (p.1 * p.2⁻¹).1).re ∂(μ.prod μ) =
        -(1 / 2 : ℝ))) ∧
  -- (2) Exact SU(2) Frobenius–Schur indicator, RP² hemi-cube integral, and monotonicity disproof
  ((∫ U : SUN 2, Matrix.trace (U * U).1 ∂(SUNHaar.sunHaarMeasure 2) = -1) ∧
   (∫ X : Fin 3 → SUN 2,
      Matrix.trace (X 1 * (X 2)⁻¹).1 * Matrix.trace (X 0 * X 2).1 * Matrix.trace ((X 0)⁻¹ * X 1).1
      ∂(MeasureTheory.Measure.pi fun _ : Fin 3 => SUNHaar.sunHaarMeasure 2) = -(1 / 4 : ℂ)) ∧
   (∀ a : ℝ, 0 < a → a < 1 / 2 →
     (∀ U : SUN 2, 0 < 1 + a * (Matrix.trace U.1).re) ∧
     (∫ X : Fin 3 → SUN 2,
         (1 + a * (Matrix.trace (X 1 * (X 2)⁻¹).1).re) *
         (1 + a * (Matrix.trace (X 0 * X 2).1).re) *
         (1 + a * (Matrix.trace ((X 0)⁻¹ * X 1).1).re)
         ∂(MeasureTheory.Measure.pi fun _ : Fin 3 => SUNHaar.sunHaarMeasure 2)) =
       1 - a ^ 3 / 4 ∧
     1 - a ^ 3 / 4 < 1)) ∧
  -- (3) Exact center cardinality & discrete action-gap separation: Z(SU(N)) ≅ ℤ_N vs U(1)
  ((∀ (N : ℕ) (hN : 1 ≤ N),
      (∀ Z : SUN N, Z ∈ Subgroup.center (SUN N) ↔
        ∃ k : Fin N, Z = CenterVortices.centerElement N hN (k.val : ℤ)) ∧
      Finite (Subgroup.center (SUN N)) ∧
      Nat.card (Subgroup.center (SUN N)) = N) ∧
   (∀ (N : ℕ), 2 ≤ N → ∀ (Z : SUN N),
      Z ∈ Subgroup.center (SUN N) → Z ≠ 1 →
        0 < 1 - Real.cos (2 * Real.pi / (N : ℝ)) ∧
        1 - Real.cos (2 * Real.pi / (N : ℝ)) ≤
          CharacterExpansion.singlePlaquetteDensity Z) ∧
   (Subgroup.center AbelianObstruction.U1 = ⊤ ∧
      Infinite (Subgroup.center AbelianObstruction.U1) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ Z : AbelianObstruction.U1, Z ∈ Subgroup.center AbelianObstruction.U1 ∧ Z ≠ 1 ∧
          1 - (Matrix.trace Z.1).re < ε)) ∧
  -- (4) Explicit non-trivial, unique-vacuum, strongly continuous 4D Maxwell t⁻⁴ QuantumTheoryV2
  (∃ (Q : QuantumTheoryV2) (φ : Q.H),
    NonTrivialTheory Q.toQuantumTheory ∧
    (∀ (t : ℝ), 0 < t → ∀ (ψ : Q.H), Q.T t ψ = ψ → ψ = (inner ℂ Q.Ω ψ) • Q.Ω) ∧
    (∀ Δ : ℝ, ¬ HasMassGap Q.toQuantumTheory Δ) ∧
    (∀ m : ℝ, ¬ HasExponentialClustering Q.toQuantumTheory m) ∧
    (∀ t : ℝ, 1 ≤ t →
      Real.exp (-1) / (32 * (t + 1) ^ 4) ≤ connectedTwoPoint Q.toQuantumTheory φ t ∧
      connectedTwoPoint Q.toQuantumTheory φ t ≤ 3856 / (t + 1) ^ 4))

/-! ## Part 1: `SU(2)` Cayley–Hamilton, Quaternion Symmetry & Exact GKS-I / GKS-II Failure -/

section SU2GKSFailure

/-- For `U ∈ SU(2)`, `U_{11} = star(U_{00})` and `U_{10} = -star(U_{01})`. -/
lemma su2_entry_one_one (U : SUN 2) : U.1 1 1 = star (U.1 0 0) := by
  have h := AbelianObstruction.su2_star_eq_adjugate U
  rw [Matrix.adjugate_fin_two] at h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simpa [Matrix.star_apply] using h00.symm

lemma su2_entry_one_zero (U : SUN 2) : U.1 1 0 = -star (U.1 0 1) := by
  have h := AbelianObstruction.su2_star_eq_adjugate U
  rw [Matrix.adjugate_fin_two] at h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp only [Matrix.star_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  have hst := congrArg star h01
  simpa using hst

/-- The trace of any `U ∈ SU(2)` is purely real: `Tr(U) = 2 Re(U_{00})`. -/
lemma su2_trace_eq_two_re_zero_zero (U : SUN 2) :
    Matrix.trace U.1 = ((2 * (U.1 0 0).re : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  rw [su2_entry_one_one U]
  apply Complex.ext
  · simp; ring
  · simp

lemma su2_trace_im_eq_zero (U : SUN 2) : (Matrix.trace U.1).im = 0 := by
  rw [su2_trace_eq_two_re_zero_zero]; simp

lemma su2_ofReal_re_trace (U : SUN 2) : ((Matrix.trace U.1).re : ℂ) = Matrix.trace U.1 := by
  apply Complex.ext
  · simp
  · simp [su2_trace_im_eq_zero U]

lemma su2_re_trace_eq_two_re_zero_zero (U : SUN 2) :
    (Matrix.trace U.1).re = 2 * (U.1 0 0).re := by
  rw [su2_trace_eq_two_re_zero_zero]; simp

lemma su2_trace_inv (U : SUN 2) : Matrix.trace (U⁻¹).1 = Matrix.trace U.1 := by
  rw [CharacterPositivity.trace_inv]
  apply Complex.ext
  · simp
  · simp [su2_trace_im_eq_zero U]

/-- Cayley–Hamilton identity on `SU(2)`: `U² = (Tr U) U - I₂`. -/
lemma su2_cayley_hamilton (U : SUN 2) :
    (U * U).1 = Matrix.trace U.1 • U.1 - (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdet : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have h := ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).2
    rwa [Matrix.det_fin_two] at h
  change U.1 * U.1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

/-- `Tr(U²) = (Tr U)² - 2` for every `U ∈ SU(2)`. -/
lemma su2_trace_sq (U : SUN 2) :
    Matrix.trace (U * U).1 = Matrix.trace U.1 * Matrix.trace U.1 - 2 := by
  rw [su2_cayley_hamilton U, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one]
  norm_num

/-- `Tr(U³) = (Tr U)³ - 3 Tr(U)` for every `U ∈ SU(2)`. -/
lemma su2_trace_cube (U : SUN 2) :
    Matrix.trace (U * U * U).1 =
      Matrix.trace U.1 ^ 3 - 3 * Matrix.trace U.1 := by
  have hmul : (U * U * U).1 = (U * U).1 * U.1 := rfl
  rw [hmul, su2_cayley_hamilton U, sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hsq : Matrix.trace (U.1 * U.1) = Matrix.trace U.1 * Matrix.trace U.1 - 2 :=
    su2_trace_sq U
  rw [hsq]
  ring

/-- Unit quaternion matrix in `M₂(ℂ)`. -/
def quatMat (c₀ c₁ c₂ c₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c₀ : ℂ) + (c₃ : ℂ) * Complex.I, (c₂ : ℂ) + (c₁ : ℂ) * Complex.I;
     -(c₂ : ℂ) + (c₁ : ℂ) * Complex.I, (c₀ : ℂ) - (c₃ : ℂ) * Complex.I]

/-- Every unit quaternion `(c₀, c₁, c₂, c₃) ∈ S³` defines an element of `SU(2)`. -/
def quatSU2 (c₀ c₁ c₂ c₃ : ℝ) (h : c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 1) : SUN 2 :=
  ⟨quatMat c₀ c₁ c₂ c₃, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have hc : ((c₀ : ℂ) ^ 2 + (c₁ : ℂ) ^ 2 + (c₂ : ℂ) ^ 2 + (c₃ : ℂ) ^ 2) = 1 := by
      exact_mod_cast h
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quatMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
      · linear_combination hc - ((c₃ : ℂ) ^ 2 + (c₁ : ℂ) ^ 2) * Complex.I_sq
      · ring
      · ring
      · linear_combination hc - ((c₁ : ℂ) ^ 2 + (c₃ : ℂ) ^ 2) * Complex.I_sq
    · rw [Matrix.det_fin_two]
      simp only [quatMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination hc - ((c₃ : ℂ) ^ 2 + (c₁ : ℂ) ^ 2) * Complex.I_sq⟩

/-- The four real `S³` quaternion coordinates of `U ∈ SU(2)`. -/
def q0 (U : SUN 2) : ℝ := (U.1 0 0).re
def q1 (U : SUN 2) : ℝ := (U.1 0 1).im
def q2 (U : SUN 2) : ℝ := (U.1 0 1).re
def q3 (U : SUN 2) : ℝ := (U.1 0 0).im

lemma continuous_q0 : Continuous q0 := Complex.continuous_re.comp (continuous_entry 0 0)
lemma continuous_q1 : Continuous q1 := Complex.continuous_im.comp (continuous_entry 0 1)
lemma continuous_q2 : Continuous q2 := Complex.continuous_re.comp (continuous_entry 0 1)
lemma continuous_q3 : Continuous q3 := Complex.continuous_im.comp (continuous_entry 0 0)

/-- The four quaternion coordinates of `U ∈ SU(2)` lie on the unit 3-sphere `S³`. -/
lemma quat_sq_sum (U : SUN 2) :
    q0 U ^ 2 + q1 U ^ 2 + q2 U ^ 2 + q3 U ^ 2 = 1 := by
  have h := congrArg Complex.re (WeingartenSU2.su2_row_sq_sum U 0)
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im] at h
  unfold q0 q1 q2 q3
  linarith

lemma quatSU2_mul_coords (c₀ c₁ c₂ c₃ : ℝ) (h : c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 1)
    (U : SUN 2) :
    q0 (quatSU2 c₀ c₁ c₂ c₃ h * U) = c₀ * q0 U - c₃ * q3 U - c₂ * q2 U - c₁ * q1 U ∧
    q1 (quatSU2 c₀ c₁ c₂ c₃ h * U) = c₀ * q1 U + c₃ * q2 U - c₂ * q3 U + c₁ * q0 U ∧
    q2 (quatSU2 c₀ c₁ c₂ c₃ h * U) = c₀ * q2 U - c₃ * q1 U + c₂ * q0 U + c₁ * q3 U ∧
    q3 (quatSU2 c₀ c₁ c₂ c₃ h * U) = c₀ * q3 U + c₃ * q0 U + c₂ * q1 U - c₁ * q2 U := by
  have h10 := su2_entry_one_zero U
  have h11 := su2_entry_one_one U
  have h10_re : (U.1 1 0).re = -(U.1 0 1).re := by
    rw [h10]; simp
  have h10_im : (U.1 1 0).im = (U.1 0 1).im := by
    rw [h10]; simp
  have h11_re : (U.1 1 1).re = (U.1 0 0).re := by
    rw [h11]; simp
  have h11_im : (U.1 1 1).im = -(U.1 0 0).im := by
    rw [h11]; simp
  have h00 : (quatSU2 c₀ c₁ c₂ c₃ h * U).1 0 0 =
      ((c₀ : ℂ) + (c₃ : ℂ) * Complex.I) * U.1 0 0 +
      ((c₂ : ℂ) + (c₁ : ℂ) * Complex.I) * U.1 1 0 := by
    change (quatMat c₀ c₁ c₂ c₃ * U.1) 0 0 = _
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (quatSU2 c₀ c₁ c₂ c₃ h * U).1 0 1 =
      ((c₀ : ℂ) + (c₃ : ℂ) * Complex.I) * U.1 0 1 +
      ((c₂ : ℂ) + (c₁ : ℂ) * Complex.I) * U.1 1 1 := by
    change (quatMat c₀ c₁ c₂ c₃ * U.1) 0 1 = _
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two]
  unfold q0 q1 q2 q3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h00]; simp [h10_re, h10_im]; ring
  · rw [h01]; simp [h11_re, h11_im]; ring
  · rw [h01]; simp [h11_re, h11_im]; ring
  · rw [h00]; simp [h10_re, h10_im]; ring

/-- Purely algebraic Haar-invariance evaluation of the fourth moment `∫_{SU(2)} q₀⁴ dU = 1/8`. -/
theorem integral_q0_pow_four :
    ∫ U : SUN 2, q0 U ^ 4 ∂(sunHaarMeasure 2) = 1 / 8 := by
  set μ := sunHaarMeasure 2
  set I0 := ∫ U : SUN 2, q0 U ^ 4 ∂μ
  have hcont_pow4 : ∀ f : SUN 2 → ℝ, Continuous f → Integrable (fun U => f U ^ 4) μ :=
    fun f hf => integrable_of_cont (hf.pow 4)
  have hcont_sq2 : ∀ f g : SUN 2 → ℝ, Continuous f → Continuous g →
      Integrable (fun U => f U ^ 2 * g U ^ 2) μ :=
    fun f g hf hg => integrable_of_cont ((hf.pow 2).mul (hg.pow 2))
  -- Pauli matrices Q₁, Q₂, Q₃ ∈ SU(2) permute the squares `(q₀², q₁², q₂², q₃²)`
  let Q1 : SUN 2 := quatSU2 0 1 0 0 (by norm_num)
  let Q2 : SUN 2 := quatSU2 0 0 1 0 (by norm_num)
  let Q3 : SUN 2 := quatSU2 0 0 0 1 (by norm_num)
  have hQ1 : ∀ U, q0 (Q1 * U) = -q1 U ∧ q1 (Q1 * U) = q0 U ∧
      q2 (Q1 * U) = q3 U ∧ q3 (Q1 * U) = -q2 U := by
    intro U; have h := quatSU2_mul_coords 0 1 0 0 (by norm_num) U
    exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have hQ2 : ∀ U, q0 (Q2 * U) = -q2 U ∧ q1 (Q2 * U) = -q3 U ∧
      q2 (Q2 * U) = q0 U ∧ q3 (Q2 * U) = q1 U := by
    intro U; have h := quatSU2_mul_coords 0 0 1 0 (by norm_num) U
    exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have hQ3 : ∀ U, q0 (Q3 * U) = -q3 U ∧ q1 (Q3 * U) = q2 U ∧
      q2 (Q3 * U) = -q1 U ∧ q3 (Q3 * U) = q0 U := by
    intro U; have h := quatSU2_mul_coords 0 0 0 1 (by norm_num) U
    exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have hI1 : ∫ U, q1 U ^ 4 ∂μ = I0 := by
    have hs := integral_mul_left_eq_self (μ := μ) (fun U : SUN 2 => q0 U ^ 4) Q1
    have hpt : ∀ U, q0 (Q1 * U) ^ 4 = q1 U ^ 4 := fun U => by rw [(hQ1 U).1]; ring
    simp only [hpt] at hs; exact hs
  have hI2 : ∫ U, q2 U ^ 4 ∂μ = I0 := by
    have hs := integral_mul_left_eq_self (μ := μ) (fun U : SUN 2 => q0 U ^ 4) Q2
    have hpt : ∀ U, q0 (Q2 * U) ^ 4 = q2 U ^ 4 := fun U => by rw [(hQ2 U).1]; ring
    simp only [hpt] at hs; exact hs
  have hI3 : ∫ U, q3 U ^ 4 ∂μ = I0 := by
    have hs := integral_mul_left_eq_self (μ := μ) (fun U : SUN 2 => q0 U ^ 4) Q3
    have hpt : ∀ U, q0 (Q3 * U) ^ 4 = q3 U ^ 4 := fun U => by rw [(hQ3 U).1]; ring
    simp only [hpt] at hs; exact hs
  -- π/4 rotations mix `q₀` with each `q_a` (`a = 1, 2, 3`), giving `3 ∫ q₀² q_a² = I0`
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    simp only [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hs4 : s ^ 4 = 1 / 4 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (1 / 2) ^ 2 := by rw [hs2]
      _ = 1 / 4 := by norm_num
  have hcross_of_pair : ∀ (qa : SUN 2 → ℝ), Continuous qa → (∫ U, qa U ^ 4 ∂μ = I0) →
      (∃ Rp Rm : SUN 2, (∀ U, q0 (Rp * U) = s * (q0 U - qa U)) ∧
        (∀ U, q0 (Rm * U) = s * (q0 U + qa U))) →
      3 * ∫ U, q0 U ^ 2 * qa U ^ 2 ∂μ = I0 := by
    intro qa hqa hIa ⟨Rp, Rm, hRp, hRm⟩
    have h1 := integral_mul_left_eq_self (μ := μ) (fun U : SUN 2 => q0 U ^ 4) Rp
    have h2 := integral_mul_left_eq_self (μ := μ) (fun U : SUN 2 => q0 U ^ 4) Rm
    have hsum : (∫ U, q0 (Rp * U) ^ 4 ∂μ) + (∫ U, q0 (Rm * U) ^ 4 ∂μ) = 2 * I0 := by
      linarith
    have hpt : ∀ U, q0 (Rp * U) ^ 4 + q0 (Rm * U) ^ 4 =
        (1 / 2 : ℝ) * q0 U ^ 4 + 3 * (q0 U ^ 2 * qa U ^ 2) + (1 / 2 : ℝ) * qa U ^ 4 := by
      intro U
      rw [hRp U, hRm U]
      calc (s * (q0 U - qa U)) ^ 4 + (s * (q0 U + qa U)) ^ 4
          = s ^ 4 * (2 * q0 U ^ 4 + 12 * (q0 U ^ 2 * qa U ^ 2) + 2 * qa U ^ 4) := by ring
        _ = (1 / 4 : ℝ) * (2 * q0 U ^ 4 + 12 * (q0 U ^ 2 * qa U ^ 2) + 2 * qa U ^ 4) := by
            rw [hs4]
        _ = (1 / 2 : ℝ) * q0 U ^ 4 + 3 * (q0 U ^ 2 * qa U ^ 2) + (1 / 2 : ℝ) * qa U ^ 4 := by ring
    have hint_p : Integrable (fun U => q0 (Rp * U) ^ 4) μ :=
      integrable_of_cont ((continuous_q0.comp (continuous_const.mul continuous_id)).pow 4)
    have hint_m : Integrable (fun U => q0 (Rm * U) ^ 4) μ :=
      integrable_of_cont ((continuous_q0.comp (continuous_const.mul continuous_id)).pow 4)
    rw [← integral_add hint_p hint_m] at hsum
    simp_rw [hpt] at hsum
    have hA : Integrable (fun U : SUN 2 => (1 / 2 : ℝ) * q0 U ^ 4) μ :=
      (hcont_pow4 q0 continuous_q0).const_mul (1 / 2 : ℝ)
    have hB : Integrable (fun U : SUN 2 => 3 * (q0 U ^ 2 * qa U ^ 2)) μ :=
      (hcont_sq2 q0 qa continuous_q0 hqa).const_mul (3 : ℝ)
    have hC : Integrable (fun U : SUN 2 => (1 / 2 : ℝ) * qa U ^ 4) μ :=
      (hcont_pow4 qa hqa).const_mul (1 / 2 : ℝ)
    have hAB : Integrable (fun U : SUN 2 => (1 / 2 : ℝ) * q0 U ^ 4 + 3 * (q0 U ^ 2 * qa U ^ 2)) μ :=
      hA.add hB
    rw [integral_add hAB hC, integral_add hA hB,
      integral_const_mul, integral_const_mul, integral_const_mul, hIa] at hsum
    linarith
  have h01 : 3 * ∫ U, q0 U ^ 2 * q1 U ^ 2 ∂μ = I0 := by
    refine hcross_of_pair q1 continuous_q1 hI1
      ⟨quatSU2 s s 0 0 (by linarith [hs2]), quatSU2 s (-s) 0 0 (by nlinarith [hs2]), ?_, ?_⟩
    · intro U; have h := (quatSU2_mul_coords s s 0 0 (by linarith [hs2]) U).1; linarith
    · intro U; have h := (quatSU2_mul_coords s (-s) 0 0 (by nlinarith [hs2]) U).1; linarith
  have h02 : 3 * ∫ U, q0 U ^ 2 * q2 U ^ 2 ∂μ = I0 := by
    refine hcross_of_pair q2 continuous_q2 hI2
      ⟨quatSU2 s 0 s 0 (by linarith [hs2]), quatSU2 s 0 (-s) 0 (by nlinarith [hs2]), ?_, ?_⟩
    · intro U; have h := (quatSU2_mul_coords s 0 s 0 (by linarith [hs2]) U).1; linarith
    · intro U; have h := (quatSU2_mul_coords s 0 (-s) 0 (by nlinarith [hs2]) U).1; linarith
  have h03 : 3 * ∫ U, q0 U ^ 2 * q3 U ^ 2 ∂μ = I0 := by
    refine hcross_of_pair q3 continuous_q3 hI3
      ⟨quatSU2 s 0 0 s (by linarith [hs2]), quatSU2 s 0 0 (-s) (by nlinarith [hs2]), ?_, ?_⟩
    · intro U; have h := (quatSU2_mul_coords s 0 0 s (by linarith [hs2]) U).1; linarith
    · intro U; have h := (quatSU2_mul_coords s 0 0 (-s) (by nlinarith [hs2]) U).1; linarith
  -- Remaining three cross-terms via Q₁ and Q₂
  have h12 : ∫ U, q1 U ^ 2 * q2 U ^ 2 ∂μ = ∫ U, q0 U ^ 2 * q3 U ^ 2 ∂μ := by
    have hs := integral_mul_left_eq_self (μ := μ) (fun U : SUN 2 => q0 U ^ 2 * q3 U ^ 2) Q1
    have hpt : ∀ U, q0 (Q1 * U) ^ 2 * q3 (Q1 * U) ^ 2 = q1 U ^ 2 * q2 U ^ 2 := fun U => by
      rw [(hQ1 U).1, (hQ1 U).2.2.2]; ring
    simp only [hpt] at hs; exact hs
  have h13 : ∫ U, q1 U ^ 2 * q3 U ^ 2 ∂μ = ∫ U, q0 U ^ 2 * q2 U ^ 2 ∂μ := by
    have hs := integral_mul_left_eq_self (μ := μ) (fun U : SUN 2 => q0 U ^ 2 * q2 U ^ 2) Q1
    have hpt : ∀ U, q0 (Q1 * U) ^ 2 * q2 (Q1 * U) ^ 2 = q1 U ^ 2 * q3 U ^ 2 := fun U => by
      rw [(hQ1 U).1, (hQ1 U).2.2.1]; ring
    simp only [hpt] at hs; exact hs
  have h23 : ∫ U, q2 U ^ 2 * q3 U ^ 2 ∂μ = ∫ U, q0 U ^ 2 * q1 U ^ 2 ∂μ := by
    have hs := integral_mul_left_eq_self (μ := μ) (fun U : SUN 2 => q0 U ^ 2 * q1 U ^ 2) Q2
    have hpt : ∀ U, q0 (Q2 * U) ^ 2 * q1 (Q2 * U) ^ 2 = q2 U ^ 2 * q3 U ^ 2 := fun U => by
      rw [(hQ2 U).1, (hQ2 U).2.1]; ring
    simp only [hpt] at hs; exact hs
  -- Integrate `1 = (q₀² + q₁² + q₂² + q₃²)²`
  have hexpand : ∀ U : SUN 2, (1 : ℝ) =
      (q0 U ^ 4 + q1 U ^ 4 + q2 U ^ 4 + q3 U ^ 4) +
      2 * (q0 U ^ 2 * q1 U ^ 2 + q0 U ^ 2 * q2 U ^ 2 + q0 U ^ 2 * q3 U ^ 2 +
           q1 U ^ 2 * q2 U ^ 2 + q1 U ^ 2 * q3 U ^ 2 + q2 U ^ 2 * q3 U ^ 2) := by
    intro U
    have hsq := quat_sq_sum U
    have h1 : (q0 U ^ 2 + q1 U ^ 2 + q2 U ^ 2 + q3 U ^ 2) ^ 2 = 1 := by rw [hsq]; norm_num
    linarith [h1]
  have hone : ∫ _U : SUN 2, (1 : ℝ) ∂μ = 1 := by simp [integral_const]
  have hint_eq : ∫ _U : SUN 2, (1 : ℝ) ∂μ =
      (∫ U, q0 U ^ 4 ∂μ) + (∫ U, q1 U ^ 4 ∂μ) + (∫ U, q2 U ^ 4 ∂μ) + (∫ U, q3 U ^ 4 ∂μ) +
      2 * ((∫ U, q0 U ^ 2 * q1 U ^ 2 ∂μ) + (∫ U, q0 U ^ 2 * q2 U ^ 2 ∂μ) +
           (∫ U, q0 U ^ 2 * q3 U ^ 2 ∂μ) + (∫ U, q1 U ^ 2 * q2 U ^ 2 ∂μ) +
           (∫ U, q1 U ^ 2 * q3 U ^ 2 ∂μ) + (∫ U, q2 U ^ 2 * q3 U ^ 2 ∂μ)) := by
    have i0 := hcont_pow4 q0 continuous_q0
    have i1 := hcont_pow4 q1 continuous_q1
    have i2 := hcont_pow4 q2 continuous_q2
    have i3 := hcont_pow4 q3 continuous_q3
    have i01 : Integrable (fun U => q0 U ^ 4 + q1 U ^ 4) μ := i0.add i1
    have i012 : Integrable (fun U => q0 U ^ 4 + q1 U ^ 4 + q2 U ^ 4) μ := i01.add i2
    have i0123 : Integrable (fun U => q0 U ^ 4 + q1 U ^ 4 + q2 U ^ 4 + q3 U ^ 4) μ := i012.add i3
    have j01 := hcont_sq2 q0 q1 continuous_q0 continuous_q1
    have j02 := hcont_sq2 q0 q2 continuous_q0 continuous_q2
    have j03 := hcont_sq2 q0 q3 continuous_q0 continuous_q3
    have j12 := hcont_sq2 q1 q2 continuous_q1 continuous_q2
    have j13 := hcont_sq2 q1 q3 continuous_q1 continuous_q3
    have j23 := hcont_sq2 q2 q3 continuous_q2 continuous_q3
    have k1 : Integrable (fun U => q0 U ^ 2 * q1 U ^ 2 + q0 U ^ 2 * q2 U ^ 2) μ := j01.add j02
    have k2 : Integrable (fun U => q0 U ^ 2 * q1 U ^ 2 + q0 U ^ 2 * q2 U ^ 2 +
        q0 U ^ 2 * q3 U ^ 2) μ := k1.add j03
    have k3 : Integrable (fun U => q0 U ^ 2 * q1 U ^ 2 + q0 U ^ 2 * q2 U ^ 2 +
        q0 U ^ 2 * q3 U ^ 2 + q1 U ^ 2 * q2 U ^ 2) μ := k2.add j12
    have k4 : Integrable (fun U => q0 U ^ 2 * q1 U ^ 2 + q0 U ^ 2 * q2 U ^ 2 +
        q0 U ^ 2 * q3 U ^ 2 + q1 U ^ 2 * q2 U ^ 2 + q1 U ^ 2 * q3 U ^ 2) μ := k3.add j13
    have k5 : Integrable (fun U => q0 U ^ 2 * q1 U ^ 2 + q0 U ^ 2 * q2 U ^ 2 +
        q0 U ^ 2 * q3 U ^ 2 + q1 U ^ 2 * q2 U ^ 2 + q1 U ^ 2 * q3 U ^ 2 +
        q2 U ^ 2 * q3 U ^ 2) μ := k4.add j23
    have k5_2 : Integrable (fun U => 2 * (q0 U ^ 2 * q1 U ^ 2 + q0 U ^ 2 * q2 U ^ 2 +
        q0 U ^ 2 * q3 U ^ 2 + q1 U ^ 2 * q2 U ^ 2 + q1 U ^ 2 * q3 U ^ 2 +
        q2 U ^ 2 * q3 U ^ 2)) μ := k5.const_mul 2
    conv_lhs =>
      arg 2; ext U; rw [hexpand U]
    rw [integral_add i0123 k5_2, integral_add i012 i3, integral_add i01 i2, integral_add i0 i1,
      integral_const_mul, integral_add k4 j23, integral_add k3 j13, integral_add k2 j12,
      integral_add k1 j03, integral_add j01 j02]
  rw [hone, hI1, hI2, hI3, h12, h13, h23] at hint_eq
  linarith

/-- Exact `SU(2)` fourth trace moment: `∫ (Re Tr U)⁴ dU = 2`. -/
theorem su2_integral_re_trace_pow_four :
    ∫ U : SUN 2, (Matrix.trace U.1).re ^ 4 ∂(sunHaarMeasure 2) = 2 := by
  have hpt : ∀ U : SUN 2, (Matrix.trace U.1).re ^ 4 = 16 * q0 U ^ 4 := by
    intro U
    rw [su2_re_trace_eq_two_re_zero_zero U]
    unfold q0
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_q0_pow_four]
  norm_num

/-- Exact `SU(2)` first moment of `Re Tr(U)` vanishes. -/
theorem su2_integral_re_trace_zero :
    ∫ U : SUN 2, (Matrix.trace U.1).re ∂(sunHaarMeasure 2) = 0 := by
  have h := integral_re (μ := sunHaarMeasure 2) (integrable_trace_sun 2)
  simp only [RCLike.re_to_complex] at h
  rw [h, integral_trace_sun_eq_zero (by norm_num : 2 ≤ 2)]
  simp

/-- Exact `SU(2)` Frobenius–Schur indicator: `∫ Tr(U²) dU = -1`. -/
theorem su2_frobenius_schur_indicator :
    ∫ U : SUN 2, Matrix.trace (U * U).1 ∂(sunHaarMeasure 2) = -1 := by
  simp_rw [su2_trace_sq]
  have hint : Integrable (fun U : SUN 2 => Matrix.trace U.1 * Matrix.trace U.1)
      (sunHaarMeasure 2) :=
    integrable_of_cont ((continuous_trace_sun 2).mul (continuous_trace_sun 2))
  rw [integral_sub hint (integrable_const (2 : ℂ)),
    CharacterPositivity.integral_trace_sq (by norm_num : 2 ≤ 2)]
  simp [integral_const]
  norm_num

/-- Exact `SU(2)` GKS-I failure: `∫ Re Tr(U²) dU = -1`. -/
theorem su2_gks1_failure :
    ∫ U : SUN 2, (Matrix.trace (U * U).1).re ∂(sunHaarMeasure 2) = -1 := by
  have hint : Integrable (fun U : SUN 2 => Matrix.trace (U * U).1) (sunHaarMeasure 2) :=
    integrable_of_cont
      ((continuous_subtype_val.comp (continuous_id.mul continuous_id)).matrix_trace)
  have h := integral_re (μ := sunHaarMeasure 2) hint
  simp only [RCLike.re_to_complex] at h
  rw [h, su2_frobenius_schur_indicator]
  simp

/-- Exact `SU(2)` second moment of `Re Tr(U)`: `∫ (Re Tr U)² dU = 1`. -/
lemma su2_integral_re_trace_sq :
    ∫ U : SUN 2, (Matrix.trace U.1).re ^ 2 ∂(sunHaarMeasure 2) = 1 := by
  have hpt : ∀ U : SUN 2, (Matrix.trace U.1).re ^ 2 =
      (Matrix.trace U.1 * Matrix.trace U.1).re := by
    intro U
    rw [← su2_ofReal_re_trace U]
    norm_cast
    ring
  simp_rw [hpt]
  have hint : Integrable (fun U : SUN 2 => Matrix.trace U.1 * Matrix.trace U.1)
      (sunHaarMeasure 2) :=
    integrable_of_cont ((continuous_trace_sun 2).mul (continuous_trace_sun 2))
  have h := integral_re (μ := sunHaarMeasure 2) hint
  simp only [RCLike.re_to_complex] at h
  rw [h, CharacterPositivity.integral_trace_sq (by norm_num : 2 ≤ 2)]
  simp

/-- Exact `SU(2)` single-plaquette GKS-II failure: `∫ Re Tr(U) Re Tr(U³) dU = -1`. -/
theorem su2_gks2_single_plaquette_failure :
    ∫ U : SUN 2, (Matrix.trace U.1).re * (Matrix.trace (U * U * U).1).re
      ∂(sunHaarMeasure 2) = -1 := by
  have hpt : ∀ U : SUN 2,
      (Matrix.trace U.1).re * (Matrix.trace (U * U * U).1).re =
        (Matrix.trace U.1).re ^ 4 - 3 * (Matrix.trace U.1).re ^ 2 := by
    intro U
    have h3 : (Matrix.trace (U * U * U).1).re =
        (Matrix.trace U.1).re ^ 3 - 3 * (Matrix.trace U.1).re := by
      have hc := su2_trace_cube U
      rw [← su2_ofReal_re_trace U] at hc
      have hre := congrArg Complex.re hc
      simpa [← Complex.ofReal_pow] using hre
    rw [h3]; ring
  simp_rw [hpt]
  have i4 : Integrable (fun U : SUN 2 => (Matrix.trace U.1).re ^ 4) (sunHaarMeasure 2) :=
    integrable_of_cont ((continuous_re_trace 2).pow 4)
  have i2 : Integrable (fun U : SUN 2 => 3 * (Matrix.trace U.1).re ^ 2) (sunHaarMeasure 2) :=
    integrable_of_cont (continuous_const.mul ((continuous_re_trace 2).pow 2))
  rw [integral_sub i4 i2, integral_const_mul, su2_integral_re_trace_pow_four,
    su2_integral_re_trace_sq]
  norm_num

/-- Exact `SU(2)` two-plaquette figure-8 GKS-II failure:
    `∫∫ Re Tr(U V) Re Tr(U V⁻¹) dU dV = -1/2`. -/
theorem su2_gks2_figure8_failure :
    ∫ p : SUN 2 × SUN 2,
      (Matrix.trace (p.1 * p.2).1).re * (Matrix.trace (p.1 * p.2⁻¹).1).re
      ∂((sunHaarMeasure 2).prod (sunHaarMeasure 2)) = -(1 / 2 : ℝ) := by
  set μ := sunHaarMeasure 2
  have hpt : ∀ p : SUN 2 × SUN 2,
      (Matrix.trace (p.1 * p.2).1).re * (Matrix.trace (p.1 * p.2⁻¹).1).re =
        (Matrix.trace (p.1 * p.2).1 * Matrix.trace (p.1 * p.2⁻¹).1).re := by
    intro p
    rw [← su2_ofReal_re_trace (p.1 * p.2), ← su2_ofReal_re_trace (p.1 * p.2⁻¹)]
    norm_cast
  simp_rw [hpt]
  have hcontC : Continuous (fun p : SUN 2 × SUN 2 =>
      Matrix.trace (p.1 * p.2).1 * Matrix.trace (p.1 * p.2⁻¹).1) :=
    ((continuous_subtype_val.comp (continuous_fst.mul continuous_snd)).matrix_trace).mul
      ((continuous_subtype_val.comp (continuous_fst.mul continuous_snd.inv)).matrix_trace)
  have hintC : Integrable (fun p : SUN 2 × SUN 2 =>
      Matrix.trace (p.1 * p.2).1 * Matrix.trace (p.1 * p.2⁻¹).1) (μ.prod μ) :=
    hcontC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre := integral_re (μ := μ.prod μ) hintC
  simp only [RCLike.re_to_complex] at hre
  rw [hre]
  have hprod : ∫ p : SUN 2 × SUN 2,
      Matrix.trace (p.1 * p.2).1 * Matrix.trace (p.1 * p.2⁻¹).1 ∂(μ.prod μ) =
      -(1 / 2 : ℂ) := by
    rw [integral_prod_symm _ hintC]
    have hinner : ∀ V : SUN 2,
        ∫ U : SUN 2, Matrix.trace (U * V).1 * Matrix.trace (U * V⁻¹).1 ∂μ =
          (1 / 2 : ℂ) * Matrix.trace (V * V).1 := by
      intro V
      have hrew : ∀ U : SUN 2,
          Matrix.trace (U * V).1 * Matrix.trace (U * V⁻¹).1 =
            Matrix.trace (V.1 * U.1) * Matrix.trace ((U⁻¹).1 * V.1) := by
        intro U
        have h1 : Matrix.trace (U * V).1 = Matrix.trace (V.1 * U.1) :=
          Matrix.trace_mul_comm U.1 V.1
        have h2 : Matrix.trace (U * V⁻¹).1 = Matrix.trace ((U⁻¹).1 * V.1) := by
          rw [← su2_trace_inv (U * V⁻¹)]
          have hinv : (U * V⁻¹)⁻¹ = V * U⁻¹ := by simp [mul_inv_rev]
          rw [hinv]
          exact Matrix.trace_mul_comm V.1 (U⁻¹).1
        rw [h1, h2]
      simp_rw [hrew]
      simpa using WeingartenSUN.sun_glue_trace (N := 2) (by norm_num) V.1 V.1
    simp_rw [hinner]
    rw [integral_const_mul, su2_frobenius_schur_indicator]
    ring
  rw [hprod]
  norm_num

end SU2GKSFailure

/-! ## Part 2: Exact `SU(2)` Frobenius–Schur `RP²` Hemi-Cube Character Sign Problem -/

section RP2SignProblem

/-- Exact 3-plaquette `RP²` hemi-cube fundamental character integral:
    `∫_{SU(2)³} Tr(v w⁻¹) Tr(u w) Tr(u⁻¹ v) du dv dw = -1/4`. -/
theorem su2_rp2_hemicube_integral :
    ∫ X : Fin 3 → SUN 2,
      Matrix.trace (X 1 * (X 2)⁻¹).1 * Matrix.trace (X 0 * X 2).1 * Matrix.trace ((X 0)⁻¹ * X 1).1
      ∂(Measure.pi fun _ : Fin 3 => sunHaarMeasure 2) = -(1 / 4 : ℂ) := by
  set μ := sunHaarMeasure 2
  set μ3 := Measure.pi (fun _ : Fin 3 => μ)
  set μ2 := Measure.pi (fun _ : Fin 2 => μ)
  let F : (Fin 3 → SUN 2) → ℂ := fun X =>
    Matrix.trace (X 1 * (X 2)⁻¹).1 * Matrix.trace (X 0 * X 2).1 * Matrix.trace ((X 0)⁻¹ * X 1).1
  have hFc : Continuous F := by
    have h0 : Continuous (fun X : Fin 3 → SUN 2 => X 0) := continuous_apply 0
    have h1 : Continuous (fun X : Fin 3 → SUN 2 => X 1) := continuous_apply 1
    have h2 : Continuous (fun X : Fin 3 → SUN 2 => X 2) := continuous_apply 2
    exact (((continuous_subtype_val.comp (h1.mul h2.inv)).matrix_trace).mul
      ((continuous_subtype_val.comp (h0.mul h2)).matrix_trace)).mul
      ((continuous_subtype_val.comp (h0.inv.mul h1)).matrix_trace)
  have hFint : Integrable F μ3 :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Step 1: Split off coordinate `0` (`u = X 0`) and integrate out `u`
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => SUN 2) 0
  have hmp0 : MeasurePreserving e0 μ3 (μ.prod μ2) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  have hmp0s := MeasurePreserving.symm e0 hmp0
  have hG0int : Integrable (F ∘ e0.symm) (μ.prod μ2) :=
    (hmp0s.integrable_comp_emb e0.symm.measurableEmbedding).mpr hFint
  have hstep1 : ∫ X, F X ∂μ3 =
      ∫ Y : Fin 2 → SUN 2,
        (1 / 2 : ℂ) * (Matrix.trace (Y 0 * (Y 1)⁻¹).1 * Matrix.trace (Y 1 * Y 0).1) ∂μ2 := by
    calc ∫ X, F X ∂μ3
        = ∫ z, F (e0.symm z) ∂(μ.prod μ2) := (hmp0s.integral_comp' F).symm
      _ = ∫ Y : Fin 2 → SUN 2, ∫ u : SUN 2, F (e0.symm (u, Y)) ∂μ ∂μ2 :=
          integral_prod_symm _ hG0int
      _ = ∫ Y : Fin 2 → SUN 2,
            (1 / 2 : ℂ) * (Matrix.trace (Y 0 * (Y 1)⁻¹).1 * Matrix.trace (Y 1 * Y 0).1) ∂μ2 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
          have heq : ∀ u : SUN 2, F (e0.symm (u, Y)) =
              Matrix.trace (Y 0 * (Y 1)⁻¹).1 *
                (Matrix.trace ((Y 1).1 * u.1) * Matrix.trace ((u⁻¹).1 * (Y 0).1)) := by
            intro u
            have hc : e0.symm (u, Y) = Fin.cons u Y := by
              simp [e0, MeasurableEquiv.piFinSuccAbove_symm_apply]
            have h0 : e0.symm (u, Y) (0 : Fin 3) = u := by
              rw [hc]; exact Fin.cons_zero (α := fun _ => SUN 2) u Y
            have h1 : e0.symm (u, Y) (1 : Fin 3) = Y 0 := by
              rw [hc]; exact Fin.cons_succ (α := fun _ => SUN 2) u Y (0 : Fin 2)
            have h2 : e0.symm (u, Y) (2 : Fin 3) = Y 1 := by
              rw [hc]; exact Fin.cons_succ (α := fun _ => SUN 2) u Y (1 : Fin 2)
            simp only [F, h0, h1, h2]
            have htr : Matrix.trace (u * Y 1).1 = Matrix.trace ((Y 1).1 * u.1) :=
              Matrix.trace_mul_comm u.1 (Y 1).1
            have hmul : (u⁻¹ * Y 0).1 = (u⁻¹).1 * (Y 0).1 := rfl
            rw [htr, hmul]
            ring
          simp_rw [heq]
          rw [integral_const_mul, WeingartenSUN.sun_glue_trace (N := 2) (by norm_num) (Y 1).1 (Y 0).1]
          change _ = (1 / 2 : ℂ) * (Matrix.trace (Y 0 * (Y 1)⁻¹).1 * Matrix.trace ((Y 1).1 * (Y 0).1))
          ring
  rw [hstep1, integral_const_mul]
  -- Step 2: Split `(v, w) : Fin 2 → SUN 2` into `v = Y 0` and `w = Y 1`, integrate `w` then `v`
  let G : (Fin 2 → SUN 2) → ℂ := fun Y =>
    Matrix.trace (Y 0 * (Y 1)⁻¹).1 * Matrix.trace (Y 1 * Y 0).1
  have hGc : Continuous G := by
    have h0 : Continuous (fun Y : Fin 2 → SUN 2 => Y 0) := continuous_apply 0
    have h1 : Continuous (fun Y : Fin 2 → SUN 2 => Y 1) := continuous_apply 1
    exact ((continuous_subtype_val.comp (h0.mul h1.inv)).matrix_trace).mul
      ((continuous_subtype_val.comp (h1.mul h0)).matrix_trace)
  have hGint : Integrable G μ2 :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => SUN 2) 0
  have hmp1 : MeasurePreserving e1 μ2 (μ.prod (Measure.pi fun _ : Fin 1 => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  have hmp1s := MeasurePreserving.symm e1 hmp1
  have hH1int : Integrable (G ∘ e1.symm) (μ.prod (Measure.pi fun _ : Fin 1 => μ)) :=
    (hmp1s.integrable_comp_emb e1.symm.measurableEmbedding).mpr hGint
  let e2 : (Fin 1 → SUN 2) ≃ᵐ SUN 2 := MeasurableEquiv.funUnique (Fin 1) (SUN 2)
  have hmp2 : MeasurePreserving e2 (Measure.pi fun _ : Fin 1 => μ) μ :=
    measurePreserving_funUnique μ (Fin 1)
  have hmp2s := MeasurePreserving.symm e2 hmp2
  have hstep2 : ∫ Y : Fin 2 → SUN 2, G Y ∂μ2 = -(1 / 2 : ℂ) := by
    calc ∫ Y, G Y ∂μ2
        = ∫ z, G (e1.symm z) ∂(μ.prod (Measure.pi fun _ : Fin 1 => μ)) :=
          (hmp1s.integral_comp' G).symm
      _ = ∫ v : SUN 2, ∫ W : Fin 1 → SUN 2, G (e1.symm (v, W))
            ∂(Measure.pi fun _ : Fin 1 => μ) ∂μ :=
          integral_prod _ hH1int
      _ = ∫ v : SUN 2, ∫ w : SUN 2,
            Matrix.trace (v.1 * w.1) * Matrix.trace ((w⁻¹).1 * v.1) ∂μ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          dsimp only
          rw [(hmp2s.integral_comp' (fun W : Fin 1 → SUN 2 => G (e1.symm (v, W)))).symm]
          refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
          have hc : e1.symm (v, e2.symm w) = Fin.cons v (fun _ : Fin 1 => w) := by
            have he2 : e2.symm w = fun _ : Fin 1 => w := by
              funext i; fin_cases i; rfl
            rw [he2]
            simp [e1, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have h0 : e1.symm (v, e2.symm w) (0 : Fin 2) = v := by
            rw [hc]; exact Fin.cons_zero (α := fun _ => SUN 2) v (fun _ : Fin 1 => w)
          have h1 : e1.symm (v, e2.symm w) (1 : Fin 2) = w := by
            rw [hc]; exact Fin.cons_succ (α := fun _ => SUN 2) v (fun _ : Fin 1 => w) (0 : Fin 1)
          simp only [G, h0, h1]
          have htr1 : Matrix.trace (v * w⁻¹).1 = Matrix.trace ((w⁻¹).1 * v.1) :=
            Matrix.trace_mul_comm v.1 (w⁻¹).1
          have htr2 : Matrix.trace (w * v).1 = Matrix.trace (v.1 * w.1) :=
            Matrix.trace_mul_comm w.1 v.1
          rw [htr1, htr2, mul_comm]
      _ = ∫ v : SUN 2, (1 / 2 : ℂ) * Matrix.trace (v * v).1 ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          simpa using WeingartenSUN.sun_glue_trace (N := 2) (by norm_num) v.1 v.1
      _ = -(1 / 2 : ℂ) := by
          rw [integral_const_mul, su2_frobenius_schur_indicator]; ring
  rw [hstep2]
  ring

/-- Helper: if a continuous real function on `Fin 3 → SUN 2` integrates to `0` along some
    coordinate `k`, then its product-Haar integral vanishes. -/
lemma integral_pi3_eq_zero_of_coord (k : Fin 3) (f : (Fin 3 → SUN 2) → ℝ) (hf : Continuous f)
    (hcoord : ∀ rest : { i : Fin 3 // i ≠ k } → SUN 2,
      ∫ u : SUN 2, f ((CharacterExpansion.splitCoordEquiv k).symm (u, rest))
        ∂(sunHaarMeasure 2) = 0) :
    ∫ X : Fin 3 → SUN 2, f X ∂(Measure.pi fun _ : Fin 3 => sunHaarMeasure 2) = 0 := by
  set μ := sunHaarMeasure 2
  set e := CharacterExpansion.splitCoordEquiv (α := SUN 2) k
  have hmp := CharacterExpansion.measurePreserving_splitCoordEquiv_symm μ k
  have hfint : Integrable f (Measure.pi fun _ : Fin 3 => μ) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgint : Integrable (fun z => f (e.symm z))
      (μ.prod (Measure.pi fun _ : { i : Fin 3 // i ≠ k } => μ)) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hfint
  rw [(hmp.integral_comp' f).symm, integral_prod_symm (fun z => f (e.symm z)) hgint]
  simp_rw [hcoord]
  simp

lemma integral_re_trace_mul_const_zero (A : SUN 2) :
    ∫ u : SUN 2, (Matrix.trace (u * A).1).re ∂(sunHaarMeasure 2) = 0 := by
  have hs := integral_mul_right_eq_self (μ := sunHaarMeasure 2)
    (fun u : SUN 2 => (Matrix.trace u.1).re) A
  rw [hs, su2_integral_re_trace_zero]

lemma integral_re_trace_inv_mul_const_zero (A : SUN 2) :
    ∫ u : SUN 2, (Matrix.trace (u⁻¹ * A).1).re ∂(sunHaarMeasure 2) = 0 := by
  have hs := integral_inv_eq_self (fun u : SUN 2 => (Matrix.trace (u * A).1).re) (sunHaarMeasure 2)
  rw [hs, integral_re_trace_mul_const_zero A]

lemma integral_re_trace_const_mul_zero (A : SUN 2) :
    ∫ u : SUN 2, (Matrix.trace (A * u).1).re ∂(sunHaarMeasure 2) = 0 := by
  have hs := integral_mul_left_eq_self (μ := sunHaarMeasure 2)
    (fun u : SUN 2 => (Matrix.trace u.1).re) A
  rw [hs, su2_integral_re_trace_zero]

/-- Disproof of non-Abelian character-domination monotonicity on the 3-plaquette `RP²` hemi-cube:
    for `0 < a < 1/2`, `f_a(U) = 1 + a Re Tr(U) > 0` everywhere, yet
    `Z_hemi(f_a) = 1 - a³ / 4 < 1 = Z_hemi(1)`. -/
theorem su2_rp2_hemicube_monotonicity_disproof (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    (∀ U : SUN 2, 0 < 1 + a * (Matrix.trace U.1).re) ∧
    (∫ X : Fin 3 → SUN 2,
        (1 + a * (Matrix.trace (X 1 * (X 2)⁻¹).1).re) *
        (1 + a * (Matrix.trace (X 0 * X 2).1).re) *
        (1 + a * (Matrix.trace ((X 0)⁻¹ * X 1).1).re)
        ∂(Measure.pi fun _ : Fin 3 => sunHaarMeasure 2)) =
      1 - a ^ 3 / 4 ∧
    1 - a ^ 3 / 4 < 1 := by
  refine ⟨?_, ?_, by nlinarith [pow_pos ha0 3]⟩
  · intro U
    have hbd := abs_le.mp (CharacterExpansion.abs_re_trace_le_dim U)
    norm_num at hbd
    nlinarith
  · set μ3 := Measure.pi (fun _ : Fin 3 => sunHaarMeasure 2)
    let t1 : (Fin 3 → SUN 2) → ℝ := fun X => (Matrix.trace (X 1 * (X 2)⁻¹).1).re
    let t2 : (Fin 3 → SUN 2) → ℝ := fun X => (Matrix.trace (X 0 * X 2).1).re
    let t3 : (Fin 3 → SUN 2) → ℝ := fun X => (Matrix.trace ((X 0)⁻¹ * X 1).1).re
    have hc0 : Continuous (fun X : Fin 3 → SUN 2 => X 0) := continuous_apply 0
    have hc1 : Continuous (fun X : Fin 3 → SUN 2 => X 1) := continuous_apply 1
    have hc2 : Continuous (fun X : Fin 3 → SUN 2 => X 2) := continuous_apply 2
    have hct1 : Continuous t1 :=
      Complex.continuous_re.comp ((continuous_subtype_val.comp (hc1.mul hc2.inv)).matrix_trace)
    have hct2 : Continuous t2 :=
      Complex.continuous_re.comp ((continuous_subtype_val.comp (hc0.mul hc2)).matrix_trace)
    have hct3 : Continuous t3 :=
      Complex.continuous_re.comp ((continuous_subtype_val.comp (hc0.inv.mul hc1)).matrix_trace)
    have hint : ∀ f : (Fin 3 → SUN 2) → ℝ, Continuous f → Integrable f μ3 :=
      fun f hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    -- Vanishing of all 6 linear and quadratic cross-terms
    have h_t1 : ∫ X, t1 X ∂μ3 = 0 := by
      refine integral_pi3_eq_zero_of_coord 1 t1 hct1 fun rest => ?_
      have hpt : ∀ u : SUN 2, t1 ((CharacterExpansion.splitCoordEquiv 1).symm (u, rest)) =
          (Matrix.trace (u * (rest ⟨2, by decide⟩)⁻¹).1).re := fun u => by
        simp [t1, CharacterExpansion.splitCoordEquiv]
      simp_rw [hpt]
      exact integral_re_trace_mul_const_zero _
    have h_t2 : ∫ X, t2 X ∂μ3 = 0 := by
      refine integral_pi3_eq_zero_of_coord 0 t2 hct2 fun rest => ?_
      have hpt : ∀ u : SUN 2, t2 ((CharacterExpansion.splitCoordEquiv 0).symm (u, rest)) =
          (Matrix.trace (u * rest ⟨2, by decide⟩).1).re := fun u => by
        simp [t2, CharacterExpansion.splitCoordEquiv]
      simp_rw [hpt]
      exact integral_re_trace_mul_const_zero _
    have h_t3 : ∫ X, t3 X ∂μ3 = 0 := by
      refine integral_pi3_eq_zero_of_coord 0 t3 hct3 fun rest => ?_
      have hpt : ∀ u : SUN 2, t3 ((CharacterExpansion.splitCoordEquiv 0).symm (u, rest)) =
          (Matrix.trace (u⁻¹ * rest ⟨1, by decide⟩).1).re := fun u => by
        simp [t3, CharacterExpansion.splitCoordEquiv]
      simp_rw [hpt]
      exact integral_re_trace_inv_mul_const_zero _
    have h_t12 : ∫ X, t1 X * t2 X ∂μ3 = 0 := by
      refine integral_pi3_eq_zero_of_coord 0 (fun X => t1 X * t2 X) (hct1.mul hct2) fun rest => ?_
      have hpt : ∀ u : SUN 2,
          t1 ((CharacterExpansion.splitCoordEquiv 0).symm (u, rest)) *
          t2 ((CharacterExpansion.splitCoordEquiv 0).symm (u, rest)) =
          (Matrix.trace (rest ⟨1, by decide⟩ * (rest ⟨2, by decide⟩)⁻¹).1).re *
          (Matrix.trace (u * rest ⟨2, by decide⟩).1).re := fun u => by
        simp [t1, t2, CharacterExpansion.splitCoordEquiv]
      simp_rw [hpt]
      rw [integral_const_mul, integral_re_trace_mul_const_zero, mul_zero]
    have h_t13 : ∫ X, t1 X * t3 X ∂μ3 = 0 := by
      refine integral_pi3_eq_zero_of_coord 0 (fun X => t1 X * t3 X) (hct1.mul hct3) fun rest => ?_
      have hpt : ∀ u : SUN 2,
          t1 ((CharacterExpansion.splitCoordEquiv 0).symm (u, rest)) *
          t3 ((CharacterExpansion.splitCoordEquiv 0).symm (u, rest)) =
          (Matrix.trace (rest ⟨1, by decide⟩ * (rest ⟨2, by decide⟩)⁻¹).1).re *
          (Matrix.trace (u⁻¹ * rest ⟨1, by decide⟩).1).re := fun u => by
        simp [t1, t3, CharacterExpansion.splitCoordEquiv]
      simp_rw [hpt]
      rw [integral_const_mul, integral_re_trace_inv_mul_const_zero, mul_zero]
    have h_t23 : ∫ X, t2 X * t3 X ∂μ3 = 0 := by
      refine integral_pi3_eq_zero_of_coord 2 (fun X => t2 X * t3 X) (hct2.mul hct3) fun rest => ?_
      have hpt : ∀ u : SUN 2,
          t2 ((CharacterExpansion.splitCoordEquiv 2).symm (u, rest)) *
          t3 ((CharacterExpansion.splitCoordEquiv 2).symm (u, rest)) =
          (Matrix.trace ((rest ⟨0, by decide⟩)⁻¹ * rest ⟨1, by decide⟩).1).re *
          (Matrix.trace (rest ⟨0, by decide⟩ * u).1).re := fun u => by
        simp [t2, t3, CharacterExpansion.splitCoordEquiv, mul_comm]
      simp_rw [hpt]
      rw [integral_const_mul, integral_re_trace_const_mul_zero, mul_zero]
    -- Cubic term equals `-1/4` from `su2_rp2_hemicube_integral`
    have h_t123 : ∫ X, t1 X * t2 X * t3 X ∂μ3 = -(1 / 4 : ℝ) := by
      have hpt : ∀ X : Fin 3 → SUN 2, t1 X * t2 X * t3 X =
          (Matrix.trace (X 1 * (X 2)⁻¹).1 * Matrix.trace (X 0 * X 2).1 *
            Matrix.trace ((X 0)⁻¹ * X 1).1).re := by
        intro X
        simp only [t1, t2, t3]
        rw [← su2_ofReal_re_trace (X 1 * (X 2)⁻¹), ← su2_ofReal_re_trace (X 0 * X 2),
          ← su2_ofReal_re_trace ((X 0)⁻¹ * X 1)]
        norm_cast
      simp_rw [hpt]
      have hcontC : Continuous (fun X : Fin 3 → SUN 2 =>
          Matrix.trace (X 1 * (X 2)⁻¹).1 * Matrix.trace (X 0 * X 2).1 *
          Matrix.trace ((X 0)⁻¹ * X 1).1) :=
        (((continuous_subtype_val.comp (hc1.mul hc2.inv)).matrix_trace).mul
          ((continuous_subtype_val.comp (hc0.mul hc2)).matrix_trace)).mul
          ((continuous_subtype_val.comp (hc0.inv.mul hc1)).matrix_trace)
      have hintC : Integrable (fun X : Fin 3 → SUN 2 =>
          Matrix.trace (X 1 * (X 2)⁻¹).1 * Matrix.trace (X 0 * X 2).1 *
          Matrix.trace ((X 0)⁻¹ * X 1).1) μ3 :=
        hcontC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hre := integral_re (μ := μ3) hintC
      simp only [RCLike.re_to_complex] at hre
      rw [hre, su2_rp2_hemicube_integral]
      norm_num
    -- Expand product and integrate term-by-term
    have hexp : ∀ X : Fin 3 → SUN 2,
        (1 + a * t1 X) * (1 + a * t2 X) * (1 + a * t3 X) =
          1 + a * t1 X + a * t2 X + a * t3 X +
          a ^ 2 * (t1 X * t2 X) + a ^ 2 * (t1 X * t3 X) + a ^ 2 * (t2 X * t3 X) +
          a ^ 3 * (t1 X * t2 X * t3 X) := fun X => by ring
    change ∫ X, (1 + a * t1 X) * (1 + a * t2 X) * (1 + a * t3 X) ∂μ3 = 1 - a ^ 3 / 4
    simp_rw [hexp]
    have i0 : Integrable (fun _ : Fin 3 → SUN 2 => (1 : ℝ)) μ3 := integrable_const 1
    have i1 : Integrable (fun X => a * t1 X) μ3 := (hint t1 hct1).const_mul a
    have i2 : Integrable (fun X => a * t2 X) μ3 := (hint t2 hct2).const_mul a
    have i3 : Integrable (fun X => a * t3 X) μ3 := (hint t3 hct3).const_mul a
    have i12 : Integrable (fun X => a ^ 2 * (t1 X * t2 X)) μ3 := (hint _ (hct1.mul hct2)).const_mul (a ^ 2)
    have i13 : Integrable (fun X => a ^ 2 * (t1 X * t3 X)) μ3 := (hint _ (hct1.mul hct3)).const_mul (a ^ 2)
    have i23 : Integrable (fun X => a ^ 2 * (t2 X * t3 X)) μ3 := (hint _ (hct2.mul hct3)).const_mul (a ^ 2)
    have i123 : Integrable (fun X => a ^ 3 * (t1 X * t2 X * t3 X)) μ3 :=
      (hint _ ((hct1.mul hct2).mul hct3)).const_mul (a ^ 3)
    have s1 : Integrable (fun X => 1 + a * t1 X) μ3 := i0.add i1
    have s2 : Integrable (fun X => 1 + a * t1 X + a * t2 X) μ3 := s1.add i2
    have s3 : Integrable (fun X => 1 + a * t1 X + a * t2 X + a * t3 X) μ3 := s2.add i3
    have s4 : Integrable (fun X => 1 + a * t1 X + a * t2 X + a * t3 X + a ^ 2 * (t1 X * t2 X)) μ3 :=
      s3.add i12
    have s5 : Integrable (fun X => 1 + a * t1 X + a * t2 X + a * t3 X + a ^ 2 * (t1 X * t2 X) +
        a ^ 2 * (t1 X * t3 X)) μ3 := s4.add i13
    have s6 : Integrable (fun X => 1 + a * t1 X + a * t2 X + a * t3 X + a ^ 2 * (t1 X * t2 X) +
        a ^ 2 * (t1 X * t3 X) + a ^ 2 * (t2 X * t3 X)) μ3 := s5.add i23
    rw [integral_add s6 i123, integral_add s5 i23, integral_add s4 i13,
      integral_add s3 i12, integral_add s2 i3, integral_add s1 i2, integral_add i0 i1]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
      h_t1, h_t2, h_t3, h_t12, h_t13, h_t23, h_t123]
    ring

end RP2SignProblem

/-! ## Part 3: Exact Center Cardinality & Discrete Action-Gap Separation -/

section CenterSeparation

/-- Any `N`-th root of unity in `ℂ` (`N ≥ 1`) equals `centerPhase N k` for some `k : Fin N`. -/
lemma eq_centerPhase_of_pow_eq_one {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ^ N = 1) :
    ∃ k : Fin N, z = CenterVortices.centerPhase N (k.val : ℤ) := by
  have hnorm_pow : ‖z‖ ^ N = 1 := by
    rw [← norm_pow, hz, norm_one]
  have hnorm_one : ‖z‖ = 1 := by
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ N < 1 ^ N := pow_lt_pow_left₀ hlt hnn (by omega)
      rw [one_pow] at this; linarith
    · have : 1 ^ N < ‖z‖ ^ N := pow_lt_pow_left₀ hgt zero_le_one (by omega)
      rw [one_pow] at this; linarith
  have hexp_z : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm_one, Complex.ofReal_one, one_mul] at h
    exact h
  have hexp_one : Complex.exp (((N : ℂ) * ((Complex.arg z : ℂ) * Complex.I))) = 1 := by
    rw [Complex.exp_nat_mul, hexp_z, hz]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have harg : Complex.arg z = 2 * Real.pi * (m : ℝ) / (N : ℝ) := by
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    have hlin : (N : ℝ) * Complex.arg z = 2 * Real.pi * (m : ℝ) := by linarith
    rw [eq_div_iff hNpos.ne']
    linarith
  have hz_m : z = CenterVortices.centerPhase N m := by
    rw [← hexp_z, harg, CenterVortices.centerPhase_eq_exp_ofReal_mul_I]
  have hN_int_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (show 0 < N by omega)
  have hmod_nonneg : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m hN_int_pos.ne'
  have hmod_lt : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m hN_int_pos
  let k : Fin N := ⟨(m % (N : ℤ)).toNat, by omega⟩
  have hk_cast : (k.val : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hmodEq : (k.val : ℤ) ≡ m [ZMOD (N : ℤ)] := by
    rw [hk_cast]
    exact Int.mod_modEq m (N : ℤ)
  refine ⟨k, ?_⟩
  rw [hz_m, CenterVortices.centerPhase_eq_of_modEq hN hmodEq.symm]

/-- Injectivity of `k : Fin N ↦ centerPhase N (k.val : ℤ)`. -/
lemma centerPhase_fin_injective {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (fun k : Fin N => CenterVortices.centerPhase N (k.val : ℤ)) := by
  intro j k hjk
  dsimp only at hjk
  have hsub : CenterVortices.centerPhase N ((j.val : ℤ) - (k.val : ℤ)) = 1 := by
    rw [CenterVortices.centerPhase_sub, hjk, mul_inv_cancel₀]
    unfold CenterVortices.centerPhase
    exact Complex.exp_ne_zero _
  unfold CenterVortices.centerPhase at hsub
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hsub
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmul : (2 * (Real.pi : ℂ) * Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ)) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    calc 2 * (Real.pi : ℂ) * Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ)
        = (2 * (Real.pi : ℂ) * Complex.I * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) / (N : ℂ)) *
            (N : ℂ) := by field_simp [hN0]
      _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by rw [hm]
  have him := congrArg Complex.im hmul
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
    Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hreal : (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) = (m : ℝ) * (N : ℝ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlin : (2 * Real.pi) * (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℝ) =
        (2 * Real.pi) * ((m : ℝ) * (N : ℝ)) := by linarith
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hlin
  have hint : (j.val : ℤ) - (k.val : ℤ) = m * (N : ℤ) := by
    exact_mod_cast hreal
  have hjlt : (j.val : ℤ) < (N : ℤ) := by exact_mod_cast j.isLt
  have hklt : (k.val : ℤ) < (N : ℤ) := by exact_mod_cast k.isLt
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : m ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ m := by omega
      nlinarith
  rw [hm0, zero_mul] at hint
  have heq : j.val = k.val := by omega
  exact Fin.ext heq

/-- Exact characterization of `Subgroup.center (SUN N)` as `{ centerElement N hN k | k : Fin N }`. -/
theorem mem_center_sun_iff {N : ℕ} (hN : 1 ≤ N) (Z : SUN N) :
    Z ∈ Subgroup.center (SUN N) ↔
      ∃ k : Fin N, Z = CenterVortices.centerElement N hN (k.val : ℤ) := by
  constructor
  · intro hZ
    rw [Subgroup.mem_center_iff] at hZ
    by_cases hN1 : N = 1
    · subst hN1
      refine ⟨⟨0, by omega⟩, ?_⟩
      apply Subtype.ext
      ext i j
      fin_cases i; fin_cases j
      have hdet : Z.1.det = 1 := ((Matrix.mem_specialUnitaryGroup_iff).mp Z.2).2
      rw [Matrix.det_fin_one] at hdet
      simpa [CenterVortices.centerElement_val, CenterVortices.centerPhase_zero] using hdet
    · have hN2 : 2 ≤ N := by omega
      -- Step 1: Off-diagonal entries vanish by commuting with `diag(I at a, -I at b, 1 elsewhere)`
      have hoff : ∀ a b : Fin N, a ≠ b → Z.1 a b = 0 := by
        intro a b hab
        let s := twoPhase a b Complex.I (-Complex.I)
        let D : SUN N := monSU 1 s (twoPhase_unit (by simp) (by simp)) (twoPhase_det (by simp))
        have hcomm : (D * Z).1 a b = (Z * D).1 a b :=
          congrArg (fun M : SUN N => M.1 a b) (hZ D)
        rw [monSU_one_mul_entry, mul_monSU_entry, Equiv.Perm.one_apply] at hcomm
        simp only [s, twoPhase_left hab, twoPhase_right hab] at hcomm
        have h2I : (2 * Complex.I) * Z.1 a b = 0 := by linear_combination hcomm
        exact (mul_eq_zero.mp h2I).resolve_left (by simp [Complex.I_ne_zero])
      -- Step 2: Diagonal entries are all equal by conjugating with signed transposition
      have hdiag : ∀ a b : Fin N, Z.1 a a = Z.1 b b := by
        intro a b
        by_cases hab : a = b
        · rw [hab]
        let s := twoPhase a b (-1) 1
        have hs : ∀ m, star (s m) * s m = 1 := twoPhase_unit (by simp) (by simp)
        have hdet : ((Equiv.Perm.sign (Equiv.swap a b) : ℤ) : ℂ) * ∏ m, s m = 1 := by
          simp [s, twoPhase, Equiv.Perm.sign_swap hab]
        let P : SUN N := monSU (Equiv.swap a b) s hs hdet
        have hconj : P * Z * P⁻¹ = Z := by
          rw [hZ P, mul_inv_cancel_right]
        have he := congrArg (fun M : SUN N => M.1 a a) hconj
        rw [CharacterPositivity.monSU_conj_entry] at he
        have hsa : s a = -1 := twoPhase_left hab _ _
        simp [hsa] at he
        exact he.symm
      -- Step 3: `Z = z • 1` with `z^N = det Z = 1`
      let i0 : Fin N := ⟨0, by omega⟩
      let z : ℂ := Z.1 i0 i0
      have hZ_eq : Z.1 = z • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp [z, hdiag a i0]
        · simp [hab, hoff a b hab]
      have hz_pow : z ^ N = 1 := by
        have hdet : Z.1.det = 1 := ((Matrix.mem_specialUnitaryGroup_iff).mp Z.2).2
        rw [hZ_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
        exact hdet
      obtain ⟨k, hk⟩ := eq_centerPhase_of_pow_eq_one hN hz_pow
      refine ⟨k, Subtype.ext ?_⟩
      rw [hZ_eq, CenterVortices.centerElement_val, hk]
  · rintro ⟨k, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro g
    exact (CenterVortices.centerElement_mul_comm N hN (k.val : ℤ) g).symm

/-- Exact bijection `Fin N ≃ Subgroup.center (SUN N)` for `N ≥ 1`. -/
def centerEquivFin (N : ℕ) (hN : 1 ≤ N) : Fin N ≃ Subgroup.center (SUN N) :=
  Equiv.ofBijective
    (fun k : Fin N =>
      ⟨CenterVortices.centerElement N hN (k.val : ℤ),
        (mem_center_sun_iff hN _).mpr ⟨k, rfl⟩⟩)
    ⟨fun j k h => by
      have hval := congrArg (fun x : Subgroup.center (SUN N) =>
        x.1.1 ⟨0, by omega⟩ ⟨0, by omega⟩) h
      simp only [CenterVortices.centerElement_val, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at hval
      exact centerPhase_fin_injective hN hval,
     fun ⟨Z, hZ⟩ => by
      obtain ⟨k, hk⟩ := (mem_center_sun_iff hN Z).mp hZ
      exact ⟨k, Subtype.ext hk.symm⟩⟩

theorem center_sun_finite_and_card (N : ℕ) (hN : 1 ≤ N) :
    Finite (Subgroup.center (SUN N)) ∧ Nat.card (Subgroup.center (SUN N)) = N := by
  let e := centerEquivFin N hN
  refine ⟨Finite.of_equiv (Fin N) e, ?_⟩
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Strict discrete Wilson-density gap on non-trivial elements of `Z(SU(N))` (`N ≥ 2`). -/
theorem center_sun_discrete_density_gap (N : ℕ) (hN : 2 ≤ N) (Z : SUN N)
    (hZ : Z ∈ Subgroup.center (SUN N)) (hne : Z ≠ 1) :
    0 < 1 - Real.cos (2 * Real.pi / (N : ℝ)) ∧
    1 - Real.cos (2 * Real.pi / (N : ℝ)) ≤
      CharacterExpansion.singlePlaquetteDensity Z := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hθ1_pos : 0 < 2 * Real.pi / (N : ℝ) := div_pos (by positivity) hNpos
  have hθ1_le_pi : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]; nlinarith [Real.pi_pos]
  have hgap_pos : 0 < 1 - Real.cos (2 * Real.pi / (N : ℝ)) := by
    have hlt : Real.cos (2 * Real.pi / (N : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ1_pos.le, hθ1_le_pi⟩ hθ1_pos
    rw [Real.cos_zero] at hlt
    linarith
  obtain ⟨k, rfl⟩ := (mem_center_sun_iff hN1 Z).mp hZ
  have hk0 : k.val ≠ 0 := by
    intro h0
    apply hne
    rw [h0]
    exact CenterVortices.centerElement_zero N hN1
  have hdens : CharacterExpansion.singlePlaquetteDensity
      (CenterVortices.centerElement N hN1 (k.val : ℤ)) =
      1 - Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) := by
    unfold CharacterExpansion.singlePlaquetteDensity
    rw [CenterVortices.centerElement_val, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, CenterVortices.centerPhase_eq_exp_ofReal_mul_I]
    simp only [Int.cast_natCast, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    field_simp [hNpos.ne']
    ring
  rw [hdens]
  refine ⟨hgap_pos, ?_⟩
  suffices hcos : Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) ≤
      Real.cos (2 * Real.pi / (N : ℝ)) by linarith
  by_cases hhalf : 2 * k.val ≤ N
  · have h1 : 2 * Real.pi / (N : ℝ) ≤ 2 * Real.pi * (k.val : ℝ) / (N : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast (show 1 ≤ k.val by omega)
      rw [div_le_div_iff_of_pos_right hNpos]
      nlinarith [Real.pi_pos]
    have h2 : 2 * Real.pi * (k.val : ℝ) / (N : ℝ) ≤ Real.pi := by
      have hk2 : 2 * (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast hhalf
      rw [div_le_iff₀ hNpos]
      nlinarith [Real.pi_pos]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθ1_pos.le, hθ1_le_pi⟩
      ⟨le_trans hθ1_pos.le h1, h2⟩ h1
  · let k' : ℕ := N - k.val
    have hk'1 : 1 ≤ k' := by omega
    have hk'2 : 2 * k' ≤ N := by omega
    have hsub : 2 * Real.pi * (k.val : ℝ) / (N : ℝ) =
        2 * Real.pi - 2 * Real.pi * (k' : ℝ) / (N : ℝ) := by
      have hkcast : (k' : ℝ) = (N : ℝ) - (k.val : ℝ) := by
        simp [k', Nat.cast_sub k.isLt.le]
      rw [hkcast]
      field_simp [hNpos.ne']
      ring
    rw [hsub, Real.cos_two_pi_sub]
    have h1 : 2 * Real.pi / (N : ℝ) ≤ 2 * Real.pi * (k' : ℝ) / (N : ℝ) := by
      have hkr : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'1
      rw [div_le_div_iff_of_pos_right hNpos]
      nlinarith [Real.pi_pos]
    have h2 : 2 * Real.pi * (k' : ℝ) / (N : ℝ) ≤ Real.pi := by
      have hkr : 2 * (k' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk'2
      rw [div_le_iff₀ hNpos]
      nlinarith [Real.pi_pos]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθ1_pos.le, hθ1_le_pi⟩
      ⟨le_trans hθ1_pos.le h1, h2⟩ h1

/-- Explicit phase element `e^{iθ} ∈ U(1)`. -/
def u1Phase (θ : ℝ) : AbelianObstruction.U1 :=
  ⟨Matrix.of fun _ _ => Complex.exp ((θ : ℂ) * Complex.I), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Fin.sum_univ_one, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add]
    simp⟩

lemma u1Phase_re_trace (θ : ℝ) :
    (Matrix.trace (u1Phase θ).1).re = Real.cos θ := by
  simp [u1Phase, Matrix.trace_fin_one, Complex.exp_ofReal_mul_I_re]

/-- The center of `U(1)` is all of `U(1)`, is infinite, and has zero Wilson action gap. -/
theorem u1_center_infinite_zero_gap :
    Subgroup.center AbelianObstruction.U1 = ⊤ ∧
    Infinite (Subgroup.center AbelianObstruction.U1) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ Z : AbelianObstruction.U1, Z ∈ Subgroup.center AbelianObstruction.U1 ∧ Z ≠ 1 ∧
        1 - (Matrix.trace Z.1).re < ε := by
  have htop : Subgroup.center AbelianObstruction.U1 = ⊤ :=
    eq_top_iff.mpr fun Z _ =>
      Subgroup.mem_center_iff.mpr fun g => AbelianObstruction.u1_mul_comm g Z
  refine ⟨htop, ?_, ?_⟩
  · -- Inject `ℕ` into `Subgroup.center U1` via `n ↦ u1Phase (1 / (n + 1))`
    let f : ℕ → Subgroup.center AbelianObstruction.U1 :=
      fun n => ⟨u1Phase (1 / ((n : ℝ) + 1)), by rw [htop]; trivial⟩
    refine Infinite.of_injective f fun m n hmn => ?_
    have hre := congrArg (fun x : Subgroup.center AbelianObstruction.U1 =>
      (Matrix.trace x.1.1).re) hmn
    simp only [f, u1Phase_re_trace] at hre
    have hm_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hn_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hm_le_pi : 1 / ((m : ℝ) + 1) ≤ Real.pi := by
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith [Real.two_le_pi]
    have hn_le_pi : 1 / ((n : ℝ) + 1) ≤ Real.pi := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith [Real.two_le_pi]
    have heq := Real.strictAntiOn_cos.injOn ⟨hm_pos.le, hm_le_pi⟩ ⟨hn_pos.le, hn_le_pi⟩ hre
    have hnat : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      have h1 := congrArg Inv.inv heq
      simpa [one_div] using h1
    exact_mod_cast (show (m : ℝ) = (n : ℝ) by linarith)
  · intro ε hε
    let θ : ℝ := min 1 (Real.sqrt ε)
    have hθ_pos : 0 < θ := lt_min zero_lt_one (Real.sqrt_pos.mpr hε)
    have hθ_le_one : θ ≤ 1 := min_le_left _ _
    have hθ_le_sqrt : θ ≤ Real.sqrt ε := min_le_right _ _
    have hθ_le_pi : θ ≤ Real.pi := le_trans hθ_le_one (by linarith [Real.two_le_pi])
    refine ⟨u1Phase θ, by rw [htop]; trivial, ?_, ?_⟩
    · intro h1
      have hre := congrArg (fun Z : AbelianObstruction.U1 => (Matrix.trace Z.1).re) h1
      rw [u1Phase_re_trace] at hre
      have htr1 : (Matrix.trace (1 : AbelianObstruction.U1).1).re = 1 := by
        change (Matrix.trace (1 : Matrix (Fin 1) (Fin 1) ℂ)).re = 1
        simp
      rw [htr1] at hre
      have hlt : Real.cos θ < Real.cos 0 :=
        Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ_pos.le, hθ_le_pi⟩ hθ_pos
      rw [Real.cos_zero] at hlt
      linarith
    · rw [u1Phase_re_trace]
      have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
      have hsq : θ ^ 2 ≤ ε := by
        calc θ ^ 2 ≤ (Real.sqrt ε) ^ 2 := by nlinarith
          _ = ε := Real.sq_sqrt hε.le
      linarith

end CenterSeparation

/-! ## Part 4: Explicit 4D Gapless Maxwell `t⁻⁴` `QuantumTheoryV2` Witness -/

section MaxwellWitness

/-- Separable complex Hilbert space `ℓ²(ℕ)` hosting the gapless 4D Maxwell photon witness. -/
abbrev MaxwellH : Type := lp (fun _ : ℕ => ℂ) 2

lemma maxwellH_summable_sq (x : MaxwellH) : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
  have h := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).mp x.2
  simpa using h

lemma maxwellH_norm_sq (x : MaxwellH) : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) x
  simpa using h

/-- Bounded diagonal linear operator on `MaxwellH` defined by a bounded multiplier sequence `c`. -/
def maxwellDiagOp (c : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ n, ‖c n‖ ≤ M) :
    MaxwellH →L[ℂ] MaxwellH :=
  let mem : ∀ x : MaxwellH, (fun n : ℕ => c n * x n) ∈ lp (fun _ : ℕ => ℂ) 2 := fun x => by
    show Memℓp (fun n : ℕ => c n * x n) 2
    rw [memℓp_gen_iff (by norm_num)]
    have hdom : Summable (fun n : ℕ => M ^ 2 * ‖x n‖ ^ 2) :=
      (maxwellH_summable_sq x).mul_left (M ^ 2)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [norm_nonneg (c n)]) (hc n)) (sq_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => c n * x n, mem x⟩
      map_add' := fun x y => by
        ext n
        change c n * (x n + y n) = c n * x n + c n * y n
        ring
      map_smul' := fun a x => by
        ext n
        change c n * (a * x n) = a * (c n * x n)
        ring }
    M
    (fun x => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(⟨fun n => c n * x n, mem x⟩ : MaxwellH)‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
        rw [maxwellH_norm_sq, mul_pow, maxwellH_norm_sq, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n => ?_)
          (maxwellH_summable_sq _) ((maxwellH_summable_sq x).mul_left (M ^ 2))
        simp only [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [norm_nonneg (c n)]) (hc n)) (sq_nonneg _)
      exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg x)))

@[simp]
lemma maxwellDiagOp_apply (c : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ n, ‖c n‖ ≤ M)
    (x : MaxwellH) (n : ℕ) :
    maxwellDiagOp c M hM hc x n = c n * x n := rfl

/-- Standard orthonormal basis vector `e_k ∈ ℓ²(ℕ)`. -/
def maxwellBasis (k : ℕ) : MaxwellH :=
  lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)

@[simp]
lemma maxwellBasis_apply_self (k : ℕ) : maxwellBasis k k = 1 :=
  lp.single_apply_self (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)

lemma maxwellBasis_apply_ne (k : ℕ) {n : ℕ} (h : n ≠ k) : maxwellBasis k n = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) h

@[simp]
lemma maxwellBasis_norm (k : ℕ) : ‖maxwellBasis k‖ = 1 := by
  simp [maxwellBasis, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

lemma maxwellBasis_inner_left (k : ℕ) (x : MaxwellH) :
    inner ℂ (maxwellBasis k) x = x k := by
  change inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) x = x k
  rw [lp.inner_single_left]
  simp [RCLike.inner_apply]

/-- Gapless infrared energy spectrum `ω(0) = 0`, `ω(n) = 1 / n` (`n ≥ 1`). -/
def maxwellOmega (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / (n : ℝ)

lemma maxwellOmega_nonneg (n : ℕ) : 0 ≤ maxwellOmega n := by
  unfold maxwellOmega
  split_ifs
  · exact le_rfl
  · positivity

lemma maxwellOmega_le_one (n : ℕ) : maxwellOmega n ≤ 1 := by
  unfold maxwellOmega
  split_ifs with h
  · norm_num
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

/-- Euclidean time-translation contraction semigroup `T(t) = exp(-t H)` on `MaxwellH`. -/
def maxwellT (t : ℝ) : MaxwellH →L[ℂ] MaxwellH :=
  maxwellDiagOp
    (fun n => ((Real.exp (-maxwellOmega n * max t 0) : ℝ) : ℂ))
    1
    zero_le_one
    (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have h1 : 0 ≤ maxwellOmega n := maxwellOmega_nonneg n
      have h2 : 0 ≤ max t 0 := le_max_right t 0
      nlinarith)

/-- Spatial translation unitary group `U_space(a)` on `MaxwellH`. -/
def maxwellU (a : Fin 3 → ℝ) : MaxwellH →L[ℂ] MaxwellH :=
  maxwellDiagOp
    (fun n => Complex.exp (((maxwellOmega n * a 0 : ℝ) : ℂ) * Complex.I))
    1
    zero_le_one
    (fun n => by rw [Complex.norm_exp_ofReal_mul_I])

/-- Normalized vacuum vector `Ω = e₀ ∈ ℓ²(ℕ)`. -/
def maxwellOmegaVec : MaxwellH := maxwellBasis 0

lemma maxwellT_norm_sub_le {t : ℝ} (ht : 0 ≤ t) (x : MaxwellH) :
    ‖maxwellT t x - x‖ ≤ t * ‖x‖ := by
  have hsq : ‖maxwellT t x - x‖ ^ 2 ≤ (t * ‖x‖) ^ 2 := by
    rw [maxwellH_norm_sq, mul_pow, maxwellH_norm_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_)
      (maxwellH_summable_sq _) ((maxwellH_summable_sq x).mul_left (t ^ 2))
    have hcoord : (maxwellT t x - x) n =
        (((Real.exp (-maxwellOmega n * t) - 1 : ℝ) : ℂ)) * x n := by
      simp [maxwellT, max_eq_left ht, sub_mul]
    rw [hcoord, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have harg_nonneg : 0 ≤ maxwellOmega n * t := mul_nonneg (maxwellOmega_nonneg n) ht
    have harg_le : maxwellOmega n * t ≤ t := by
      nlinarith [maxwellOmega_le_one n]
    have habs : |Real.exp (-maxwellOmega n * t) - 1| ≤ t := by
      have hrew : -maxwellOmega n * t = -(maxwellOmega n * t) := by ring
      rw [hrew]
      exact (CharacterExpansion.abs_exp_neg_sub_one_le harg_nonneg).trans harg_le
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [abs_nonneg (Real.exp (-maxwellOmega n * t) - 1)]) habs)
      (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg ht (norm_nonneg x))

/-- Explicit concrete `QuantumTheoryV2` witness with unique vacuum and gapless 4D Maxwell decay. -/
def maxwellTheory : QuantumTheoryV2 where
  H := MaxwellH
  Ω := maxwellOmegaVec
  norm_Ω := maxwellBasis_norm 0
  T := maxwellT
  T_zero := by
    ext x n
    simp [maxwellT]
  T_add := fun {s t} hs ht => by
    ext x n
    simp only [ContinuousLinearMap.comp_apply, maxwellT, maxwellDiagOp_apply,
      max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -maxwellOmega n * (s + t) = -maxwellOmega n * s + -maxwellOmega n * t by ring]
  T_vacuum := fun {t} _ => by
    ext n
    simp only [maxwellT, maxwellDiagOp_apply, maxwellOmegaVec]
    by_cases hn : n = 0
    · subst hn; simp [maxwellOmega]
    · simp [maxwellBasis_apply_ne 0 hn]
  T_selfAdjoint := fun {t} _ x y => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; funext n
    simp only [maxwellT, maxwellDiagOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  T_pos := fun {t} _ x => by
    rw [lp.inner_eq_tsum]
    have hs := lp.summable_inner (𝕜 := ℂ) x (maxwellT t x)
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
    refine tsum_nonneg fun n => ?_
    simp only [Complex.reCLM_apply, maxwellT, maxwellDiagOp_apply, RCLike.inner_apply]
    have hre : (((Real.exp (-maxwellOmega n * max t 0) : ℝ) : ℂ) * x n * (starRingEnd ℂ) (x n)).re =
        Real.exp (-maxwellOmega n * max t 0) * ‖x n‖ ^ 2 := by
      have hmul : ((Real.exp (-maxwellOmega n * max t 0) : ℝ) : ℂ) * x n * (starRingEnd ℂ) (x n) =
          ((Real.exp (-maxwellOmega n * max t 0) : ℝ) : ℂ) * (x n * star (x n)) := by
        simp [mul_assoc]
      rw [hmul, Complex.re_ofReal_mul, SUNHaar.re_mul_star_eq_norm_sq]
    rw [hre]
    positivity
  T_contraction := fun {t} _ x => by
    have hop : ‖maxwellT t‖ ≤ 1 := by
      unfold maxwellT maxwellDiagOp
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    calc ‖maxwellT t x‖ ≤ ‖maxwellT t‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  T_stronglyContinuous := fun x => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨ε / (‖x‖ + 1), by positivity, fun t ht hmem => ?_⟩
    have ht0 : 0 ≤ t := hmem
    have ht_lt : t < ε / (‖x‖ + 1) := by
      simpa [Real.dist_eq, abs_of_nonneg ht0] using ht
    rw [dist_eq_norm]
    calc ‖maxwellT t x - x‖ ≤ t * ‖x‖ := maxwellT_norm_sub_le ht0 x
      _ < (ε / (‖x‖ + 1)) * (‖x‖ + 1) := by
          have h1 : t * ‖x‖ ≤ t * (‖x‖ + 1) := by nlinarith
          have h2 : t * (‖x‖ + 1) < (ε / (‖x‖ + 1)) * (‖x‖ + 1) :=
            mul_lt_mul_of_pos_right ht_lt (by positivity)
          linarith
      _ = ε := div_mul_cancel₀ ε (by positivity)
  U_space := maxwellU
  U_space_zero := by
    ext x n
    simp [maxwellU]
  U_space_add := fun a b => by
    ext x n
    simp only [ContinuousLinearMap.comp_apply, maxwellU, maxwellDiagOp_apply, Pi.add_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  U_space_isometry := fun a x => by
    have hsq : ‖maxwellU a x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [maxwellH_norm_sq, maxwellH_norm_sq]
      congr 1; funext n
      simp only [maxwellU, maxwellDiagOp_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  U_space_vacuum := fun a => by
    ext n
    simp only [maxwellU, maxwellDiagOp_apply, maxwellOmegaVec]
    by_cases hn : n = 0
    · subst hn; simp [maxwellOmega]
    · simp [maxwellBasis_apply_ne 0 hn]
  U_space_comm_T := fun a {t} _ => by
    ext x n
    simp only [ContinuousLinearMap.comp_apply, maxwellU, maxwellT, maxwellDiagOp_apply]
    ring

lemma maxwellTheory_nonTrivial : NonTrivialTheory maxwellTheory.toQuantumTheory := by
  refine ⟨maxwellBasis 1, ?_, ?_⟩
  · change inner ℂ (maxwellBasis 0) (maxwellBasis 1) = 0
    rw [maxwellBasis_inner_left]
    exact maxwellBasis_apply_ne 1 (by decide)
  · intro h
    change (maxwellBasis 1 : MaxwellH) = 0 at h
    have hnorm := congrArg norm h
    rw [maxwellBasis_norm, norm_zero] at hnorm
    norm_num at hnorm

lemma maxwellTheory_unique_vacuum :
    ∀ (t : ℝ), 0 < t → ∀ (ψ : maxwellTheory.H), maxwellTheory.T t ψ = ψ →
      ψ = (inner ℂ maxwellTheory.Ω ψ) • maxwellTheory.Ω := by
  intro t ht ψ hfix
  let φ : MaxwellH := ψ
  change φ = (inner ℂ (maxwellBasis 0) φ) • maxwellBasis 0
  refine Subtype.ext (funext fun n => ?_)
  by_cases hn : n = 0
  · subst hn
    change φ 0 = inner ℂ (maxwellBasis 0) φ * maxwellBasis 0 0
    rw [maxwellBasis_inner_left, maxwellBasis_apply_self, mul_one]
  · have hcoord : maxwellT t φ n = φ n := congrArg (fun v : MaxwellH => v n) hfix
    simp only [maxwellT, maxwellDiagOp_apply, max_eq_left ht.le] at hcoord
    have hωpos : 0 < maxwellOmega n := by
      unfold maxwellOmega; simp only [hn, ↓reduceIte]
      exact div_pos zero_lt_one (by exact_mod_cast Nat.pos_of_ne_zero hn)
    have hexp_lt : Real.exp (-maxwellOmega n * t) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith
    have hne1 : ((Real.exp (-maxwellOmega n * t) : ℝ) : ℂ) - 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    have hmul0 : (((Real.exp (-maxwellOmega n * t) : ℝ) : ℂ) - 1) * φ n = 0 := by
      linear_combination hcoord
    have hφn : φ n = 0 := (mul_eq_zero.mp hmul0).resolve_left hne1
    change φ n = inner ℂ (maxwellBasis 0) φ * maxwellBasis 0 n
    rw [hφn, maxwellBasis_apply_ne 0 hn, mul_zero]

lemma maxwellT_basis_one (k : ℕ) :
    maxwellT 1 (maxwellBasis (k + 1)) =
      ((Real.exp (-(1 / ((k : ℝ) + 1))) : ℝ) : ℂ) • maxwellBasis (k + 1) := by
  ext n
  simp only [maxwellT, maxwellDiagOp_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, max_eq_left zero_le_one, mul_one]
  by_cases hn : n = k + 1
  · subst hn
    simp [maxwellOmega, Nat.cast_add, Nat.cast_one]
  · simp [maxwellBasis_apply_ne (k + 1) hn]

lemma maxwellTheory_no_mass_gap :
    ∀ Δ : ℝ, ¬ HasMassGap maxwellTheory.toQuantumTheory Δ := by
  intro Δ ⟨hΔ, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / Δ)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hω_lt : 1 / ((k : ℝ) + 1) < Δ := by
    rw [div_lt_iff₀ hk1_pos]
    have h1 : 1 < (k : ℝ) * Δ := (div_lt_iff₀ hΔ).mp hk
    nlinarith
  let ψ : MaxwellH := maxwellBasis (k + 1)
  have horth : inner ℂ maxwellTheory.Ω ψ = 0 := by
    change inner ℂ (maxwellBasis 0) (maxwellBasis (k + 1)) = 0
    rw [maxwellBasis_inner_left]
    exact maxwellBasis_apply_ne (k + 1) (Nat.succ_ne_zero k).symm
  have hle : ‖maxwellT 1 ψ‖ ≤ Real.exp (-Δ * 1) * ‖ψ‖ := hbound 1 zero_le_one ψ horth
  rw [show ψ = maxwellBasis (k + 1) from rfl, maxwellT_basis_one k, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), maxwellBasis_norm,
    mul_one, mul_one, mul_one] at hle
  have hexp := Real.exp_le_exp.mp hle
  linarith

lemma maxwellTheory_no_exponential_clustering :
    ∀ m : ℝ, ¬ HasExponentialClustering maxwellTheory.toQuantumTheory m := by
  intro m ⟨hm, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / m)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hω_lt : 1 / ((k : ℝ) + 1) < m := by
    rw [div_lt_iff₀ hk1_pos]
    have h1 : 1 < (k : ℝ) * m := (div_lt_iff₀ hm).mp hk
    nlinarith
  let φ : MaxwellH := maxwellBasis (k + 1)
  have horth : inner ℂ (maxwellBasis 0) φ = 0 := by
    rw [maxwellBasis_inner_left]
    exact maxwellBasis_apply_ne (k + 1) (Nat.succ_ne_zero k).symm
  have hS2 : connectedTwoPoint maxwellTheory.toQuantumTheory φ 1 =
      Real.exp (-(1 / ((k : ℝ) + 1))) := by
    unfold connectedTwoPoint
    change (inner ℂ φ (maxwellT 1 φ)).re - ‖inner ℂ (maxwellBasis 0) φ‖ ^ 2 = _
    rw [horth, norm_zero, sq, mul_zero, sub_zero, show φ = maxwellBasis (k + 1) from rfl,
      maxwellT_basis_one k, inner_smul_right, maxwellBasis_inner_left, maxwellBasis_apply_self,
      mul_one, Complex.ofReal_re]
  have hle : |connectedTwoPoint maxwellTheory.toQuantumTheory φ 1| ≤
      Real.exp (-m * 1) * ‖φ‖ ^ 2 := hbound φ 1 zero_le_one
  rw [hS2, abs_of_pos (Real.exp_pos _), show φ = maxwellBasis (k + 1) from rfl,
    maxwellBasis_norm, one_pow, mul_one, mul_one] at hle
  have hexp := Real.exp_le_exp.mp hle
  linarith

/-- Explicit 4D Maxwell photon test vector `φ ∈ ℓ²(ℕ)` with `|φ_n|² = n⁻⁵` for `n ≥ 1`, `φ_0 = 0`. -/
def maxwellPhiFun (n : ℕ) : ℂ :=
  if n = 0 then 0 else ((1 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) : ℝ) : ℂ)

lemma maxwellPhiFun_norm_sq (n : ℕ) :
    ‖maxwellPhiFun n‖ ^ 2 = if n = 0 then 0 else ((n : ℝ) ^ 5)⁻¹ := by
  unfold maxwellPhiFun
  split_ifs with h
  · simp
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    congr 1
    ring

def maxwellPhi : MaxwellH :=
  ⟨maxwellPhiFun, by
    show Memℓp maxwellPhiFun 2
    rw [memℓp_gen_iff (by norm_num)]
    have h5 : Summable (fun n : ℕ => ((n : ℝ) ^ 5)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 5)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h5
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, maxwellPhiFun_norm_sq]
    split_ifs
    · positivity
    · exact le_rfl⟩

lemma maxwellPhi_connectedTwoPoint {t : ℝ} (ht : 0 ≤ t) :
    connectedTwoPoint maxwellTheory.toQuantumTheory maxwellPhi t =
      ∑' n : ℕ, ‖maxwellPhi n‖ ^ 2 * Real.exp (-maxwellOmega n * t) := by
  unfold connectedTwoPoint
  change (inner ℂ maxwellPhi (maxwellT t maxwellPhi)).re -
    ‖inner ℂ (maxwellBasis 0) maxwellPhi‖ ^ 2 = _
  have horth : inner ℂ (maxwellBasis 0) maxwellPhi = 0 := by
    rw [maxwellBasis_inner_left]
    simp [maxwellPhi, maxwellPhiFun]
  rw [horth, norm_zero, sq, mul_zero, sub_zero, lp.inner_eq_tsum]
  have hs := lp.summable_inner (𝕜 := ℂ) maxwellPhi (maxwellT t maxwellPhi)
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
  congr 1; funext n
  simp only [Complex.reCLM_apply, maxwellT, maxwellDiagOp_apply,
    max_eq_left ht, RCLike.inner_apply]
  have hmul : ((Real.exp (-maxwellOmega n * t) : ℝ) : ℂ) * maxwellPhi n *
      (starRingEnd ℂ) (maxwellPhi n) =
      ((Real.exp (-maxwellOmega n * t) : ℝ) : ℂ) * (maxwellPhi n * star (maxwellPhi n)) := by
    simp [mul_assoc]
  rw [hmul, Complex.re_ofReal_mul, SUNHaar.re_mul_star_eq_norm_sq, mul_comm]

/-- Elementary telescoping bound: `1 / (m + 1)^5 ≤ (1/4) (1 / m^4 - 1 / (m + 1)^4)` for `m ≥ 1`. -/
lemma inv_pow_five_le_quarter_diff {m : ℕ} (hm : 1 ≤ m) :
    (((m + 1 : ℕ) : ℝ) ^ 5)⁻¹ ≤
      (1 / 4 : ℝ) * (((m : ℝ) ^ 4)⁻¹ - (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hident : (1 / 4 : ℝ) * (((m : ℝ) ^ 4)⁻¹ - (((m : ℝ) + 1) ^ 4)⁻¹) -
      (((m : ℝ) + 1) ^ 5)⁻¹ =
      (10 * (m : ℝ) ^ 3 + 10 * (m : ℝ) ^ 2 + 5 * (m : ℝ) + 1) /
        (4 * (m : ℝ) ^ 4 * ((m : ℝ) + 1) ^ 5) := by
    field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]
    ring
  have hpos : 0 ≤ (10 * (m : ℝ) ^ 3 + 10 * (m : ℝ) ^ 2 + 5 * (m : ℝ) + 1) /
      (4 * (m : ℝ) ^ 4 * ((m : ℝ) + 1) ^ 5) := by positivity
  linarith

/-- Two-sided exact 4D Maxwell `Θ((t + 1)⁻⁴)` decay of `connectedTwoPoint maxwellTheory φ t`. -/
theorem maxwellPhi_two_sided_t_neg4 (t : ℝ) (ht : 1 ≤ t) :
    Real.exp (-1) / (32 * (t + 1) ^ 4) ≤
      connectedTwoPoint maxwellTheory.toQuantumTheory maxwellPhi t ∧
    connectedTwoPoint maxwellTheory.toQuantumTheory maxwellPhi t ≤
      3856 / (t + 1) ^ 4 := by
  have ht0 : 0 ≤ t := by linarith
  rw [maxwellPhi_connectedTwoPoint ht0]
  let f : ℕ → ℝ := fun n => ‖maxwellPhi n‖ ^ 2 * Real.exp (-maxwellOmega n * t)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by positivity
  have hf_summ : Summable f := by
    refine Summable.of_nonneg_of_le hf_nonneg (fun n => ?_) (maxwellH_summable_sq maxwellPhi)
    have hexp_le : Real.exp (-maxwellOmega n * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [maxwellOmega_nonneg n]
    simpa [f] using mul_le_mul_of_nonneg_left hexp_le (sq_nonneg ‖maxwellPhi n‖)
  let M : ℕ := Nat.ceil t
  have hM_ge1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have ht_le_M : t ≤ (M : ℝ) := Nat.le_ceil t
  have hM_lt : (M : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  constructor
  · -- Lower bound: sum over `n ∈ Finset.Ico M (2 * M)`
    have hsum_le : ∑ n ∈ Finset.Ico M (2 * M), f n ≤ ∑' n, f n :=
      hf_summ.sum_le_tsum (Finset.Ico M (2 * M)) (fun n _ => hf_nonneg n)
    have hterm : ∀ n ∈ Finset.Ico M (2 * M),
        ((2 * (M : ℝ)) ^ 5)⁻¹ * Real.exp (-1) ≤ f n := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_ge : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hn_le : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn.2.le
      have hnorm_ge : ((2 * (M : ℝ)) ^ 5)⁻¹ ≤ ‖maxwellPhi n‖ ^ 2 := by
        change ((2 * (M : ℝ)) ^ 5)⁻¹ ≤ ‖maxwellPhiFun n‖ ^ 2
        rw [maxwellPhiFun_norm_sq]
        simp only [hn0, ↓reduceIte]
        exact inv_anti₀ (pow_pos hn_pos 5) (pow_le_pow_left₀ hn_pos.le hn_le 5)
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-maxwellOmega n * t) := by
        apply Real.exp_le_exp.mpr
        unfold maxwellOmega
        simp only [hn0, ↓reduceIte]
        have hdiv : t / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; linarith
        linarith [show -(1 / (n : ℝ)) * t = -(t / (n : ℝ)) by ring]
      exact mul_le_mul hnorm_ge hexp_ge (Real.exp_pos _).le (by positivity)
    have hlower_sum :
        (M : ℝ) * (((2 * (M : ℝ)) ^ 5)⁻¹ * Real.exp (-1)) ≤
          ∑ n ∈ Finset.Ico M (2 * M), f n := by
      calc (M : ℝ) * (((2 * (M : ℝ)) ^ 5)⁻¹ * Real.exp (-1))
          = ∑ _n ∈ Finset.Ico M (2 * M), (((2 * (M : ℝ)) ^ 5)⁻¹ * Real.exp (-1)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have : 2 * M - M = M := by omega
            rw [this]
        _ ≤ ∑ n ∈ Finset.Ico M (2 * M), f n := Finset.sum_le_sum hterm
    have halg : (M : ℝ) * (((2 * (M : ℝ)) ^ 5)⁻¹ * Real.exp (-1)) =
        Real.exp (-1) / (32 * (M : ℝ) ^ 4) := by
      field_simp [hM_pos.ne']
      ring
    have hM_bound : Real.exp (-1) / (32 * (t + 1) ^ 4) ≤ Real.exp (-1) / (32 * (M : ℝ) ^ 4) := by
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      have hpow : (M : ℝ) ^ 4 ≤ (t + 1) ^ 4 :=
        pow_le_pow_left₀ hM_pos.le hM_lt.le 4
      linarith
    linarith
  · -- Upper bound: split at `M + 1`
    have hsplit : (∑ n ∈ Finset.range (M + 1), f n) + ∑' k : ℕ, f (k + (M + 1)) = ∑' n, f n :=
      hf_summ.sum_add_tsum_nat_add (M + 1)
    -- Finite sum bound (`0 ≤ n ≤ M`): `f 0 = 0`, and for `1 ≤ n ≤ M`, `f n ≤ 120 / t^5`
    have hfin_bound : ∑ n ∈ Finset.range (M + 1), f n ≤ 240 / t ^ 4 := by
      have hrange : ∑ n ∈ Finset.range (M + 1), f n =
          f 0 + ∑ n ∈ Finset.Ico 1 (M + 1), f n := by
        rw [← Finset.sum_range_add_sum_Ico f (show 1 ≤ M + 1 by omega)]
        simp
      have hf0 : f 0 = 0 := by
        simp [f, maxwellPhi, maxwellPhiFun]
      rw [hrange, hf0, zero_add]
      have hterm_fin : ∀ n ∈ Finset.Ico 1 (M + 1), f n ≤ 120 / t ^ 5 := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hn0 : n ≠ 0 := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hu_nonneg : 0 ≤ t / (n : ℝ) := by positivity
        have htaylor : (t / (n : ℝ)) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (t / (n : ℝ)) :=
          Real.pow_div_factorial_le_exp (t / (n : ℝ)) hu_nonneg 5
        have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
        rw [hfac5] at htaylor
        have hexp_le : Real.exp (-(t / (n : ℝ))) ≤ 120 * (n : ℝ) ^ 5 / t ^ 5 := by
          rw [Real.exp_neg]
          have hpos_lhs : 0 < (t / (n : ℝ)) ^ 5 / 120 := by positivity
          have hinv := inv_anti₀ hpos_lhs htaylor
          calc (Real.exp (t / (n : ℝ)))⁻¹ ≤ ((t / (n : ℝ)) ^ 5 / 120)⁻¹ := hinv
            _ = 120 * (n : ℝ) ^ 5 / t ^ 5 := by
              field_simp [hn_pos.ne', (show t ≠ 0 by linarith)]
        have hfn : f n = ((n : ℝ) ^ 5)⁻¹ * Real.exp (-(t / (n : ℝ))) := by
          simp only [f]
          have h1 : ‖maxwellPhi n‖ ^ 2 = ((n : ℝ) ^ 5)⁻¹ := by
            change ‖maxwellPhiFun n‖ ^ 2 = _
            rw [maxwellPhiFun_norm_sq]
            simp [hn0]
          have h2 : -maxwellOmega n * t = -(t / (n : ℝ)) := by
            unfold maxwellOmega; simp only [hn0, ↓reduceIte]; ring
          rw [h1, h2]
        rw [hfn]
        calc ((n : ℝ) ^ 5)⁻¹ * Real.exp (-(t / (n : ℝ)))
            ≤ ((n : ℝ) ^ 5)⁻¹ * (120 * (n : ℝ) ^ 5 / t ^ 5) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = 120 / t ^ 5 := by field_simp [hn_pos.ne']
      calc ∑ n ∈ Finset.Ico 1 (M + 1), f n
          ≤ ∑ _n ∈ Finset.Ico 1 (M + 1), (120 / t ^ 5) := Finset.sum_le_sum hterm_fin
        _ = (M : ℝ) * (120 / t ^ 5) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have : M + 1 - 1 = M := by omega
            rw [this]
        _ ≤ (2 * t) * (120 / t ^ 5) := by
            have hM2t : (M : ℝ) ≤ 2 * t := by linarith
            exact mul_le_mul_of_nonneg_right hM2t (by positivity)
        _ = 240 / t ^ 4 := by field_simp [(show t ≠ 0 by linarith)]; ring
    -- Tail sum bound (`n = k + M + 1`): telescope `1 / (m + 1)^5 ≤ (1/4) (1 / m^4 - 1 / (m + 1)^4)`
    have htail_bound : ∑' k : ℕ, f (k + (M + 1)) ≤ 1 / t ^ 4 := by
      let g : ℕ → ℝ := fun m => (1 / 4 : ℝ) * (((m + M : ℕ) : ℝ) ^ 4)⁻¹
      have hg_tendsto : Tendsto g atTop (nhds 0) := by
        have h1 : Tendsto (fun m : ℕ => (((m + M : ℕ) : ℝ) ^ 4)⁻¹) atTop (nhds 0) := by
          have hbase : Tendsto (fun m : ℕ => ((m + M : ℕ) : ℝ)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M))
          exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 4 ≠ 0) |>.comp hbase)
        simpa [g] using h1.const_mul (1 / 4 : ℝ)
      have htel : HasSum (fun k : ℕ => g k - g (k + 1)) (g 0) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, (g k - g (k + 1)) = g 0 - g n := by
            intro n
            induction n with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih]; ring
          simp_rw [hpart]
          simpa using tendsto_const_nhds.sub hg_tendsto
        · intro k
          simp only [g, sub_nonneg]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact inv_anti₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show k + M ≤ k + 1 + M by omega)) 4)
      have hterm_tail : ∀ k : ℕ, f (k + (M + 1)) ≤ g k - g (k + 1) := by
        intro k
        have hidx : k + (M + 1) = (k + M) + 1 := by omega
        have hf_le : f (k + (M + 1)) ≤ (((k + M + 1 : ℕ) : ℝ) ^ 5)⁻¹ := by
          have h1 : ‖maxwellPhi (k + (M + 1))‖ ^ 2 = (((k + M + 1 : ℕ) : ℝ) ^ 5)⁻¹ := by
            change ‖maxwellPhiFun (k + (M + 1))‖ ^ 2 = _
            rw [maxwellPhiFun_norm_sq]
            simp [hidx]
          have hexp_le : Real.exp (-maxwellOmega (k + (M + 1)) * t) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [maxwellOmega_nonneg (k + (M + 1))]
          calc f (k + (M + 1))
              = (((k + M + 1 : ℕ) : ℝ) ^ 5)⁻¹ * Real.exp (-maxwellOmega (k + (M + 1)) * t) := by
                simp only [f, h1]
            _ ≤ (((k + M + 1 : ℕ) : ℝ) ^ 5)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = (((k + M + 1 : ℕ) : ℝ) ^ 5)⁻¹ := mul_one _
        have hstep := inv_pow_five_le_quarter_diff (m := k + M) (by omega)
        have hgsub : g k - g (k + 1) =
            (1 / 4 : ℝ) * ((((k + M : ℕ) : ℝ) ^ 4)⁻¹ - (((k + M + 1 : ℕ) : ℝ) ^ 4)⁻¹) := by
          simp only [g, show k + 1 + M = k + M + 1 by omega]
          ring
        linarith
      have htsum_le : ∑' k : ℕ, f (k + (M + 1)) ≤ g 0 := by
        rw [← htel.tsum_eq]
        exact Summable.tsum_le_tsum hterm_tail
          (hf_summ.comp_injective (add_left_injective (M + 1))) htel.summable
      have hg0_le : g 0 ≤ 1 / t ^ 4 := by
        simp only [g, zero_add]
        have hpow : t ^ 4 ≤ (M : ℝ) ^ 4 := pow_le_pow_left₀ ht0 ht_le_M 4
        have hinv : ((M : ℝ) ^ 4)⁻¹ ≤ (t ^ 4)⁻¹ := inv_anti₀ (by positivity) hpow
        have h1 : (1 / 4 : ℝ) * ((M : ℝ) ^ 4)⁻¹ ≤ 1 * (t ^ 4)⁻¹ :=
          mul_le_mul (by norm_num) hinv (by positivity) zero_le_one
        have h2 : 1 / t ^ 4 = 1 * (t ^ 4)⁻¹ := by ring
        linarith
      exact htsum_le.trans hg0_le
    have htotal_t : ∑' n, f n ≤ 241 / t ^ 4 := by
      have : (240 / t ^ 4) + (1 / t ^ 4) = 241 / t ^ 4 := by ring
      linarith
    have hscale : 241 / t ^ 4 ≤ 3856 / (t + 1) ^ 4 := by
      have ht1_le : (t + 1) ^ 4 ≤ 16 * t ^ 4 := by
        have h2t : t + 1 ≤ 2 * t := by linarith
        calc (t + 1) ^ 4 ≤ (2 * t) ^ 4 := pow_le_pow_left₀ (by linarith) h2t 4
          _ = 16 * t ^ 4 := by ring
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact htotal_t.trans hscale

end MaxwellWitness

/-! ## Master Proof Assembly (`YM-W530`) -/

/-- Complete proof of **YM-W530** (`Stmt_NonAbelianBarriersGKSAndMaxwellV2`). -/
theorem nonabelian_barriers_gks_and_maxwell_v2 :
    Stmt_NonAbelianBarriersGKSAndMaxwellV2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨su2_integral_re_trace_zero, su2_gks1_failure,
      su2_gks2_single_plaquette_failure, su2_gks2_figure8_failure⟩
  · exact ⟨su2_frobenius_schur_indicator, su2_rp2_hemicube_integral,
      su2_rp2_hemicube_monotonicity_disproof⟩
  · exact ⟨fun N hN => ⟨mem_center_sun_iff hN, (center_sun_finite_and_card N hN).1,
        (center_sun_finite_and_card N hN).2⟩,
      center_sun_discrete_density_gap,
      u1_center_infinite_zero_gap⟩
  · exact ⟨maxwellTheory, maxwellPhi, maxwellTheory_nonTrivial,
      maxwellTheory_unique_vacuum, maxwellTheory_no_mass_gap,
      maxwellTheory_no_exponential_clustering, maxwellPhi_two_sided_t_neg4⟩

end YangMillsMassGap.Research.NonAbelianBarriersAndGKS
