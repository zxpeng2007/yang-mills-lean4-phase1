import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.LatticeSchwingerDyson
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Research Module: Casimir-Summed `SU(2)` Makeenko–Migdal & 4D Multi-Link Lattice Schwinger–Dyson

Closes Red-Team finding **RT-6(iii)** (and **RT-6(ii)**) by lifting the single-generator,
single-link Schwinger–Dyson equations (`YM-SD01`, `YM-SD02`) to:

1. **`YM-ML01` (`Stmt_SU2CasimirMakeenkoMigdal`)**:
   - Exact `su(2)` Fierz trace-merging identity over `[T₁, T₂, T₃]`.
   - Exact Casimir-summed, generator-free `SU(2)` Makeenko–Migdal loop equation on the
     canonical Haar probability measure `SUNHaar.sunHaarMeasure 2`, collapsing
     `∑_a Tr(B T_a² U) = -C_F(2) Tr(B U) = -(3/4) Tr(B U)` and converting the action
     variation into exact merged/backtracking/split Wilson loop traces.
   - Exact vanishing of the `1/N` split term when `A` is any finite sum of `SU(2)` staples.

2. **`YM-ML02` (`Stmt_Lattice4DStapleSchwingerDyson`)**:
   - **Intrinsic 4D finite-box lattice Haar integration by parts** on
     `(FiniteBoxConfig N Λ, Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))`
     along single-link left translations `t ↦ perturbLink U l₀ (expSU X hX t)` without
     requiring ambient `M_N(ℂ)` extensions.
   - **4D hypercubic staple geometry**: every link `l₀` touches at most `6` plaquettes
     in `Λ.boxPlaquettes`, and the derivative of the exact full 4D Wilson action
     `wilsonAction β Λ.boxPlaquettes (extendBoxConfig U)` along `expSU X hX t` at `l₀`
     equals `-(β / N) Re Tr(boxStapleSum Λ U l₀ * X * U l₀)`.
   - **Full 4D finite-box `SU(N)` Wilson Schwinger–Dyson equation** weighted by
     `boxWilsonWeight β Λ U = exp(-S_W(β, Λ; U))`.
   - **Full 4D finite-box `SU(2)` multi-link Makeenko–Migdal loop equation** weighted by
     `boxWilsonWeight β Λ U`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Topology Filter

namespace YangMillsMassGap.Research.MultiLinkLoopEq

/-! ## 1. `SU(2)` Fierz Trace-Merging, Anti-Hermitian Real-Part Identity, and Makeenko–Migdal (`YM-ML01`) -/

/-- Exact `su(2)` Fierz trace-merging identity with generators on the right:
    `∑_{T ∈ [T₁, T₂, T₃]} Tr(X T) Tr(Y T) = -(1/2) (Tr(X Y) - (1/2) Tr(X) Tr(Y))`. -/
theorem su2_fierz_trace_right (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ([LoopEquations.T₁, LoopEquations.T₂, LoopEquations.T₃].map
        (fun T => Matrix.trace (X * T) * Matrix.trace (Y * T))).sum =
      -(1 / 2 : ℂ) * (Matrix.trace (X * Y) - (1 / 2 : ℂ) * Matrix.trace X * Matrix.trace Y) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
  rw [Matrix.trace_mul_comm X LoopEquations.T₁, Matrix.trace_mul_comm Y LoopEquations.T₁,
      Matrix.trace_mul_comm X LoopEquations.T₂, Matrix.trace_mul_comm Y LoopEquations.T₂,
      Matrix.trace_mul_comm X LoopEquations.T₃, Matrix.trace_mul_comm Y LoopEquations.T₃]
  have h := LoopEquations.su2_makeenko_migdal_merge X Y
  rw [h]
  ring

/-- `star (Tr M) = Tr (star M)` for any square complex matrix `M`. -/
lemma star_trace_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    star (Matrix.trace M) = Matrix.trace (star M) := by
  simp [Matrix.trace, Matrix.diag, Matrix.star_apply]

/-- For any anti-Hermitian matrix `T` (`star T = -T`) and any matrix `M`,
    `(Re Tr(M T) : ℂ) = (1/2) * (Tr(M T) - Tr(star M * T))`. -/
lemma re_trace_mul_antiHermitian {N : ℕ} (M T : Matrix (Fin N) (Fin N) ℂ)
    (hT : star T = -T) :
    ((Matrix.trace (M * T)).re : ℂ) =
      (1 / 2 : ℂ) * (Matrix.trace (M * T) - Matrix.trace (star M * T)) := by
  have hre : ((Matrix.trace (M * T)).re : ℂ) =
      (1 / 2 : ℂ) * (Matrix.trace (M * T) + star (Matrix.trace (M * T))) := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [hre, star_trace_eq, star_mul, hT, neg_mul, Matrix.trace_neg,
    Matrix.trace_mul_comm T (star M)]
  ring

/-- The `SU(2)` quadratic Casimir operator equals `-(3/4) • I`. -/
lemma su2_casimir_sum :
    LoopEquations.T₁ * LoopEquations.T₁ +
      LoopEquations.T₂ * LoopEquations.T₂ +
      LoopEquations.T₃ * LoopEquations.T₃ =
    (-(3 / 4 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LoopEquations.T₁, LoopEquations.T₂, LoopEquations.T₃] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Pointwise Casimir collapse: `∑_a Tr(B T_a² U) = -(3/4) Tr(B U)`. -/
lemma su2_casimir_trace_collapse (B U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (B * LoopEquations.T₁ * LoopEquations.T₁ * U) +
      Matrix.trace (B * LoopEquations.T₂ * LoopEquations.T₂ * U) +
      Matrix.trace (B * LoopEquations.T₃ * LoopEquations.T₃ * U) =
    -(3 / 4 : ℂ) * Matrix.trace (B * U) := by
  have hlin :
      Matrix.trace (B * LoopEquations.T₁ * LoopEquations.T₁ * U) +
        Matrix.trace (B * LoopEquations.T₂ * LoopEquations.T₂ * U) +
        Matrix.trace (B * LoopEquations.T₃ * LoopEquations.T₃ * U) =
      Matrix.trace (B * (LoopEquations.T₁ * LoopEquations.T₁ +
        LoopEquations.T₂ * LoopEquations.T₂ +
        LoopEquations.T₃ * LoopEquations.T₃) * U) := by
    simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  rw [hlin, su2_casimir_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

/-- Pointwise Fierz collapse of the `SU(2)` action-variation sum for any unitary `U ∈ SU(2)`:
    `∑_a Tr(B T_a U) Re Tr(A T_a U) = (1/4) (Tr(B A†) - Tr(B U A U) + (1/2) Tr(B U) (Tr(A U) - Tr(A† U†)))`. -/
lemma su2_fierz_action_sum (A B : Matrix (Fin 2) (Fin 2) ℂ) (U : SUN 2) :
    Matrix.trace (B * LoopEquations.T₁ * U.1) * ((Matrix.trace (A * LoopEquations.T₁ * U.1)).re : ℂ) +
      Matrix.trace (B * LoopEquations.T₂ * U.1) * ((Matrix.trace (A * LoopEquations.T₂ * U.1)).re : ℂ) +
      Matrix.trace (B * LoopEquations.T₃ * U.1) * ((Matrix.trace (A * LoopEquations.T₃ * U.1)).re : ℂ) =
    (1 / 4 : ℂ) *
      (Matrix.trace (B * star A) -
        Matrix.trace (B * U.1 * A * U.1) +
        (1 / 2 : ℂ) * Matrix.trace (B * U.1) *
          (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1))) := by
  have hcycB : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (B * T * U.1) = Matrix.trace ((U.1 * B) * T) := fun T => by
    rw [Matrix.trace_mul_comm (B * T) U.1, Matrix.mul_assoc]
  have hcycA : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (A * T * U.1) = Matrix.trace ((U.1 * A) * T) := fun T => by
    rw [Matrix.trace_mul_comm (A * T) U.1, Matrix.mul_assoc]
  rw [hcycB LoopEquations.T₁, hcycB LoopEquations.T₂, hcycB LoopEquations.T₃,
      hcycA LoopEquations.T₁, hcycA LoopEquations.T₂, hcycA LoopEquations.T₃]
  rw [re_trace_mul_antiHermitian (U.1 * A) LoopEquations.T₁ LoopEquations.T₁_mem_su2.1,
      re_trace_mul_antiHermitian (U.1 * A) LoopEquations.T₂ LoopEquations.T₂_mem_su2.1,
      re_trace_mul_antiHermitian (U.1 * A) LoopEquations.T₃ LoopEquations.T₃_mem_su2.1]
  have hF1 := su2_fierz_trace_right (U.1 * B) (U.1 * A)
  have hF2 := su2_fierz_trace_right (U.1 * B) (star (U.1 * A))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc] at hF1 hF2
  have hsplit :
      Matrix.trace ((U.1 * B) * LoopEquations.T₁) *
          ((1 / 2 : ℂ) * (Matrix.trace ((U.1 * A) * LoopEquations.T₁) -
            Matrix.trace (star (U.1 * A) * LoopEquations.T₁))) +
        Matrix.trace ((U.1 * B) * LoopEquations.T₂) *
          ((1 / 2 : ℂ) * (Matrix.trace ((U.1 * A) * LoopEquations.T₂) -
            Matrix.trace (star (U.1 * A) * LoopEquations.T₂))) +
        Matrix.trace ((U.1 * B) * LoopEquations.T₃) *
          ((1 / 2 : ℂ) * (Matrix.trace ((U.1 * A) * LoopEquations.T₃) -
            Matrix.trace (star (U.1 * A) * LoopEquations.T₃))) =
      (1 / 2 : ℂ) *
        ((Matrix.trace ((U.1 * B) * LoopEquations.T₁) * Matrix.trace ((U.1 * A) * LoopEquations.T₁) +
          Matrix.trace ((U.1 * B) * LoopEquations.T₂) * Matrix.trace ((U.1 * A) * LoopEquations.T₂) +
          Matrix.trace ((U.1 * B) * LoopEquations.T₃) * Matrix.trace ((U.1 * A) * LoopEquations.T₃)) -
         (Matrix.trace ((U.1 * B) * LoopEquations.T₁) * Matrix.trace (star (U.1 * A) * LoopEquations.T₁) +
          Matrix.trace ((U.1 * B) * LoopEquations.T₂) * Matrix.trace (star (U.1 * A) * LoopEquations.T₂) +
          Matrix.trace ((U.1 * B) * LoopEquations.T₃) * Matrix.trace (star (U.1 * A) * LoopEquations.T₃))) := by
    ring
  rw [hsplit, hF1, hF2]
  have hUu : star U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have htr1 : Matrix.trace ((U.1 * B) * star (U.1 * A)) = Matrix.trace (B * star A) := by
    rw [star_mul, Matrix.mul_assoc, Matrix.trace_mul_comm U.1 (B * (star A * star U.1))]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hUu, Matrix.mul_one]
  have htr2 : Matrix.trace ((U.1 * B) * (U.1 * A)) = Matrix.trace (B * U.1 * A * U.1) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm U.1 (B * (U.1 * A))]
    simp only [Matrix.mul_assoc]
  have htr3 : Matrix.trace (U.1 * B) = Matrix.trace (B * U.1) := Matrix.trace_mul_comm U.1 B
  have htr4 : Matrix.trace (U.1 * A) = Matrix.trace (A * U.1) := Matrix.trace_mul_comm U.1 A
  have htr5 : Matrix.trace (star (U.1 * A)) = Matrix.trace (star A * star U.1) := by
    rw [star_mul]
  rw [htr1, htr2, htr3, htr4, htr5]
  ring

/-- Every `U ∈ SU(2)` has real trace: `Tr(star U) = Tr(U)`. -/
lemma su2_trace_star_eq (U : SUN 2) : Matrix.trace (star U.1) = Matrix.trace U.1 := by
  have hU := (Matrix.mem_specialUnitaryGroup_iff).mp U.2
  have hunit : U.1 * star U.1 = 1 := (Matrix.mem_unitaryGroup_iff).mp hU.1
  have hdet : U.1.det = 1 := hU.2
  have h00 : U.1 0 0 * star (U.1 0 0) + U.1 0 1 * star (U.1 0 1) = 1 := by
    have h := congrFun (congrFun hunit 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  have h10 : U.1 1 0 * star (U.1 0 0) + U.1 1 1 * star (U.1 0 1) = 0 := by
    have h := congrFun (congrFun hunit 1) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  have hdet2 : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hd : U.1 1 1 = star (U.1 0 0) := by
    calc U.1 1 1
        = U.1 1 1 * (U.1 0 0 * star (U.1 0 0) + U.1 0 1 * star (U.1 0 1)) -
            U.1 0 1 * (U.1 1 0 * star (U.1 0 0) + U.1 1 1 * star (U.1 0 1)) := by
          rw [h00, h10]; ring
      _ = (U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0) * star (U.1 0 0) := by ring
      _ = star (U.1 0 0) := by rw [hdet2, one_mul]
  have ha : star (U.1 1 1) = U.1 0 0 := by
    have := congrArg star hd
    simpa using this
  simp only [Matrix.trace, Matrix.diag, Matrix.star_apply, Fin.sum_univ_two]
  rw [← hd, ha, add_comm]

/-- For any finite sum `A = ∑ i, (S i).1` of `SU(2)` elements and any `U ∈ SU(2)`,
    `Tr(A U) - Tr(A† U†) = 0`. -/
lemma su2_staple_sum_trace_real {ι : Type*} (s : Finset ι) (S : ι → SUN 2) (U : SUN 2) :
    Matrix.trace ((∑ i ∈ s, (S i).1) * U.1) -
      Matrix.trace (star (∑ i ∈ s, (S i).1) * star U.1) = 0 := by
  have h1 : Matrix.trace ((∑ i ∈ s, (S i).1) * U.1) =
      ∑ i ∈ s, Matrix.trace ((S i * U).1) := by
    rw [Finset.sum_mul, Matrix.trace_sum]
    rfl
  have h2 : Matrix.trace (star (∑ i ∈ s, (S i).1) * star U.1) =
      ∑ i ∈ s, Matrix.trace (star (S i * U).1) := by
    rw [star_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change Matrix.trace (star (S i).1 * star U.1) = Matrix.trace (star ((S i).1 * U.1))
    rw [star_mul, Matrix.trace_mul_comm]
  rw [h1, h2]
  have heq : ∑ i ∈ s, Matrix.trace (star (S i * U).1) = ∑ i ∈ s, Matrix.trace ((S i * U).1) :=
    Finset.sum_congr rfl fun i _ => su2_trace_star_eq (S i * U)
  rw [heq, sub_self]

/-- Continuity of matrix trace on `Matrix (Fin N) (Fin N) ℂ`. -/
lemma continuous_matrix_trace {N : ℕ} :
    Continuous (Matrix.trace : Matrix (Fin N) (Fin N) ℂ → ℂ) := by
  change Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => ∑ i : Fin N, M i i)
  exact continuous_finsetSum Finset.univ fun i _ =>
    (continuous_apply i).comp (continuous_apply i)

/-- **Exact Casimir-Summed Generator-Free `SU(2)` Makeenko–Migdal Loop Equation** on
    `SUNHaar.sunHaarMeasure 2`. -/
theorem su2_casimir_makeenko_migdal (β : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ U : SUN 2,
      (-(3 / 4 : ℂ) * Matrix.trace (B * U.1) +
        ((β / 8 : ℝ) : ℂ) *
          (Matrix.trace (B * star A) -
            Matrix.trace (B * U.1 * A * U.1) +
            (1 / 2 : ℂ) * Matrix.trace (B * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / 2) * (Matrix.trace (A * U.1)).re) : ℂ)
      ∂(SUNHaar.sunHaarMeasure 2) = 0 := by
  let w : SUN 2 → ℂ := fun U => (Real.exp ((β / 2) * (Matrix.trace (A * U.1)).re) : ℂ)
  let f : Matrix (Fin 2) (Fin 2) ℂ → SUN 2 → ℂ := fun T U =>
    (Matrix.trace (B * T * T * U.1) +
      ((β / 2 : ℝ) : ℂ) * Matrix.trace (B * T * U.1) * ((Matrix.trace (A * T * U.1)).re : ℂ)) * w U
  have hf_int : ∀ T : Matrix (Fin 2) (Fin 2) ℂ, Integrable (f T) (SUNHaar.sunHaarMeasure 2) := by
    intro T
    have hcont : Continuous (f T) := by
      have hU : Continuous (fun U : SUN 2 => U.1) := continuous_subtype_val
      have h1 : Continuous (fun U : SUN 2 => Matrix.trace (B * T * T * U.1)) :=
        continuous_matrix_trace.comp (continuous_const.mul hU)
      have h2 : Continuous (fun U : SUN 2 => Matrix.trace (B * T * U.1)) :=
        continuous_matrix_trace.comp (continuous_const.mul hU)
      have h3 : Continuous (fun U : SUN 2 => ((Matrix.trace (A * T * U.1)).re : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Complex.continuous_re.comp (continuous_matrix_trace.comp (continuous_const.mul hU)))
      have hw : Continuous w :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (continuous_const.mul
              (Complex.continuous_re.comp
                (continuous_matrix_trace.comp (continuous_const.mul hU)))))
      exact (h1.add ((continuous_const.mul h2).mul h3)).mul hw
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : ∀ T, LoopEquations.IsInsuN T → ∫ U : SUN 2, f T U ∂(SUNHaar.sunHaarMeasure 2) = 0 := by
    intro T hT
    have h := LatticeSchwingerDyson.schwinger_dyson_wilson T hT β A (B * T)
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    simpa only [h2, f, w] using h
  have h1 := hzero LoopEquations.T₁ LoopEquations.T₁_mem_su2
  have h2 := hzero LoopEquations.T₂ LoopEquations.T₂_mem_su2
  have h3 := hzero LoopEquations.T₃ LoopEquations.T₃_mem_su2
  have hsum : ∫ U : SUN 2, (f LoopEquations.T₁ U + f LoopEquations.T₂ U + f LoopEquations.T₃ U)
      ∂(SUNHaar.sunHaarMeasure 2) = 0 := by
    have h12 : Integrable (fun U => f LoopEquations.T₁ U + f LoopEquations.T₂ U)
        (SUNHaar.sunHaarMeasure 2) := (hf_int LoopEquations.T₁).add (hf_int LoopEquations.T₂)
    rw [integral_add h12 (hf_int LoopEquations.T₃),
        integral_add (hf_int LoopEquations.T₁) (hf_int LoopEquations.T₂), h1, h2, h3]
    ring
  have hpt : ∀ U : SUN 2,
      f LoopEquations.T₁ U + f LoopEquations.T₂ U + f LoopEquations.T₃ U =
        (-(3 / 4 : ℂ) * Matrix.trace (B * U.1) +
          ((β / 8 : ℝ) : ℂ) *
            (Matrix.trace (B * star A) -
              Matrix.trace (B * U.1 * A * U.1) +
              (1 / 2 : ℂ) * Matrix.trace (B * U.1) *
                (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) * w U := by
    intro U
    have hcas := su2_casimir_trace_collapse B U.1
    have hfierz := su2_fierz_action_sum A B U
    have hrew : f LoopEquations.T₁ U + f LoopEquations.T₂ U + f LoopEquations.T₃ U =
        ((Matrix.trace (B * LoopEquations.T₁ * LoopEquations.T₁ * U.1) +
            Matrix.trace (B * LoopEquations.T₂ * LoopEquations.T₂ * U.1) +
            Matrix.trace (B * LoopEquations.T₃ * LoopEquations.T₃ * U.1)) +
          ((β / 2 : ℝ) : ℂ) *
            (Matrix.trace (B * LoopEquations.T₁ * U.1) * ((Matrix.trace (A * LoopEquations.T₁ * U.1)).re : ℂ) +
              Matrix.trace (B * LoopEquations.T₂ * U.1) * ((Matrix.trace (A * LoopEquations.T₂ * U.1)).re : ℂ) +
              Matrix.trace (B * LoopEquations.T₃ * U.1) * ((Matrix.trace (A * LoopEquations.T₃ * U.1)).re : ℂ))) * w U := by
      simp only [f]; ring
    rw [hrew, hcas, hfierz]
    push_cast
    ring
  simpa only [funext hpt, w] using hsum

/-- **Gap YM-ML01 Specification**: Exact `su(2)` Fierz trace-merging identity, exact
    Casimir-summed generator-free `SU(2)` Makeenko–Migdal loop equation on
    `SUNHaar.sunHaarMeasure 2`, and the pure loop-deformation specialization for any finite
    sum of `SU(2)` staples. -/
def Stmt_SU2CasimirMakeenkoMigdal : Prop :=
  (∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
    ([LoopEquations.T₁, LoopEquations.T₂, LoopEquations.T₃].map
        (fun T => Matrix.trace (X * T) * Matrix.trace (Y * T))).sum =
      -(1 / 2 : ℂ) * (Matrix.trace (X * Y) - (1 / 2 : ℂ) * Matrix.trace X * Matrix.trace Y)) ∧
  (∀ (β : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ),
    ∫ U : SUN 2,
      (-(3 / 4 : ℂ) * Matrix.trace (B * U.1) +
        ((β / 8 : ℝ) : ℂ) *
          (Matrix.trace (B * star A) -
            Matrix.trace (B * U.1 * A * U.1) +
            (1 / 2 : ℂ) * Matrix.trace (B * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / 2) * (Matrix.trace (A * U.1)).re) : ℂ)
      ∂(SUNHaar.sunHaarMeasure 2) = 0) ∧
  (∀ (β : ℝ) (k : ℕ) (S : Fin k → SUN 2) (B : Matrix (Fin 2) (Fin 2) ℂ),
    let A : Matrix (Fin 2) (Fin 2) ℂ := ∑ i : Fin k, (S i).1
    ∫ U : SUN 2,
      (-(3 / 4 : ℂ) * Matrix.trace (B * U.1) +
        ((β / 8 : ℝ) : ℂ) *
          (Matrix.trace (B * star A) - Matrix.trace (B * U.1 * A * U.1))) *
        (Real.exp ((β / 2) * (Matrix.trace (A * U.1)).re) : ℂ)
      ∂(SUNHaar.sunHaarMeasure 2) = 0)

theorem su2_casimir_makeenko_migdal_stmt : Stmt_SU2CasimirMakeenkoMigdal := by
  refine ⟨su2_fierz_trace_right, su2_casimir_makeenko_migdal, ?_⟩
  intro β k S B
  dsimp only
  have h := su2_casimir_makeenko_migdal β (∑ i : Fin k, (S i).1) B
  have hpt : ∀ U : SUN 2,
      (-(3 / 4 : ℂ) * Matrix.trace (B * U.1) +
        ((β / 8 : ℝ) : ℂ) *
          (Matrix.trace (B * star (∑ i : Fin k, (S i).1)) -
            Matrix.trace (B * U.1 * (∑ i : Fin k, (S i).1) * U.1) +
            (1 / 2 : ℂ) * Matrix.trace (B * U.1) *
              (Matrix.trace ((∑ i : Fin k, (S i).1) * U.1) -
                Matrix.trace (star (∑ i : Fin k, (S i).1) * star U.1)))) *
        (Real.exp ((β / 2) * (Matrix.trace ((∑ i : Fin k, (S i).1) * U.1)).re) : ℂ) =
      (-(3 / 4 : ℂ) * Matrix.trace (B * U.1) +
        ((β / 8 : ℝ) : ℂ) *
          (Matrix.trace (B * star (∑ i : Fin k, (S i).1)) -
            Matrix.trace (B * U.1 * (∑ i : Fin k, (S i).1) * U.1))) *
        (Real.exp ((β / 2) * (Matrix.trace ((∑ i : Fin k, (S i).1) * U.1)).re) : ℂ) := by
    intro U
    rw [su2_staple_sum_trace_real Finset.univ S U]
    ring
  simpa only [funext hpt] using h

/-! ## 2. 4D Finite-Box Single-Link Perturbation, Staple Geometry & Lattice Schwinger–Dyson (`YM-ML02`) -/

/-- Single-link left-translation perturbation on a finite 4D symmetric box `Λ`:
    replaces `U l₀` by `g * U l₀` and leaves all other links `l ≠ l₀` fixed. -/
def perturbLink {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) (g : SUN N) : FiniteBoxConfig N Λ :=
  Function.update U l₀ (g * U l₀)

@[simp] lemma perturbLink_self {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) (g : SUN N) :
    perturbLink U l₀ g l₀ = g * U l₀ := by
  simp [perturbLink]

lemma perturbLink_ne {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (l₀ l : Λ.boxLinks) (hl : l ≠ l₀) (g : SUN N) :
    perturbLink U l₀ g l = U l := by
  simp [perturbLink, hl]

@[simp] lemma perturbLink_one {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) :
    perturbLink U l₀ 1 = U := by
  funext l
  by_cases hl : l = l₀
  · subst hl; simp [perturbLink]
  · simp [perturbLink, hl]

lemma perturbLink_mul {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) (g h : SUN N) :
    perturbLink (perturbLink U l₀ g) l₀ h = perturbLink U l₀ (h * g) := by
  funext l
  by_cases hl : l = l₀
  · subst hl; simp [perturbLink, mul_assoc]
  · simp [perturbLink, hl]

/-- Group-homomorphism law `expSU X hX (t + s) = expSU X hX t * expSU X hX s`. -/
lemma expSU_add {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) (t s : ℝ) :
    LatticeSchwingerDyson.expSU X hX (t + s) =
      LatticeSchwingerDyson.expSU X hX t * LatticeSchwingerDyson.expSU X hX s := by
  apply Subtype.ext
  change NormedSpace.exp ((t + s) • X) = NormedSpace.exp (t • X) * NormedSpace.exp (s • X)
  rw [add_smul]
  exact Matrix.exp_add_of_commute (t • X) (s • X) (((Commute.refl X).smul_left t).smul_right s)

@[simp] lemma expSU_zero {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    LatticeSchwingerDyson.expSU X hX 0 = 1 := by
  apply Subtype.ext
  simp [LatticeSchwingerDyson.expSU, NormedSpace.exp_zero]

/-- Continuity of `(s, U) ↦ perturbLink U l₀ (expSU X hX s)`. -/
lemma continuous_perturbLink_expSU {N : ℕ} {Λ : SymmetricBox}
    (l₀ : Λ.boxLinks) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    Continuous (fun p : ℝ × FiniteBoxConfig N Λ =>
      perturbLink p.2 l₀ (LatticeSchwingerDyson.expSU X hX p.1)) := by
  refine continuous_pi fun l => ?_
  by_cases hl : l = l₀
  · subst hl
    have hfun : (fun p : ℝ × FiniteBoxConfig N Λ =>
        perturbLink p.2 l (LatticeSchwingerDyson.expSU X hX p.1) l) =
      (fun p : ℝ × FiniteBoxConfig N Λ =>
        LatticeSchwingerDyson.expSU X hX p.1 * p.2 l) := by
      funext p; simp [perturbLink]
    rw [hfun]
    exact ((LatticeSchwingerDyson.continuous_expSU X hX).comp continuous_fst).mul
      ((continuous_apply l).comp continuous_snd)
  · have hfun : (fun p : ℝ × FiniteBoxConfig N Λ =>
        perturbLink p.2 l₀ (LatticeSchwingerDyson.expSU X hX p.1) l) =
      (fun p : ℝ × FiniteBoxConfig N Λ => p.2 l) := by
      funext p; simp [perturbLink, hl]
    rw [hfun]
    exact (continuous_apply l).comp continuous_snd

/-- Exact single-link left-translation invariance of the 4D product Haar measure on `Λ.boxLinks`. -/
theorem integral_perturbLink_eq_self {N : ℕ} {Λ : SymmetricBox}
    (l₀ : Λ.boxLinks) (g : SUN N) (Φ : FiniteBoxConfig N Λ → ℂ) :
    ∫ U : FiniteBoxConfig N Λ, Φ (perturbLink U l₀ g)
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
    ∫ U : FiniteBoxConfig N Λ, Φ U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
  let gBox : FiniteBoxConfig N Λ := Function.update (1 : FiniteBoxConfig N Λ) l₀ g
  have hmul : ∀ U : FiniteBoxConfig N Λ, perturbLink U l₀ g = gBox * U := by
    intro U
    funext l
    by_cases hl : l = l₀
    · subst hl; simp [perturbLink, gBox]
    · simp [perturbLink, gBox, hl]
  simp_rw [hmul]
  exact integral_mul_left_eq_self (μ := SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) Φ gBox

/-- Single-link left-translation perturbation on any finite link set `E : Finset Link`. -/
def perturbFiniteLink {N : ℕ} {E : Finset Link}
    (U : SUNHaar.FiniteGaugeConfig N E) (l₀ : E) (g : SUN N) : SUNHaar.FiniteGaugeConfig N E :=
  Function.update U l₀ (g * U l₀)

@[simp] lemma perturbFiniteLink_one {N : ℕ} {E : Finset Link}
    (U : SUNHaar.FiniteGaugeConfig N E) (l₀ : E) :
    perturbFiniteLink U l₀ 1 = U := by
  funext l; by_cases hl : l = l₀ <;> simp [perturbFiniteLink, hl]

lemma perturbFiniteLink_mul {N : ℕ} {E : Finset Link}
    (U : SUNHaar.FiniteGaugeConfig N E) (l₀ : E) (g h : SUN N) :
    perturbFiniteLink (perturbFiniteLink U l₀ g) l₀ h = perturbFiniteLink U l₀ (h * g) := by
  funext l; by_cases hl : l = l₀ <;> simp [perturbFiniteLink, hl, mul_assoc]

lemma continuous_perturbFiniteLink_right {N : ℕ} {E : Finset Link}
    (l₀ : E) (g : SUN N) :
    Continuous (fun U : SUNHaar.FiniteGaugeConfig N E => perturbFiniteLink U l₀ g) := by
  refine continuous_pi fun l => ?_
  by_cases hl : l = l₀
  · subst hl
    have hfun : (fun U : SUNHaar.FiniteGaugeConfig N E => perturbFiniteLink U l g l) =
        fun U => g * U l := funext fun U => by simp [perturbFiniteLink]
    rw [hfun]
    exact (continuous_const_mul g).comp (continuous_apply l)
  · have hfun : (fun U : SUNHaar.FiniteGaugeConfig N E => perturbFiniteLink U l₀ g l) =
        fun U => U l := funext fun U => by simp [perturbFiniteLink, hl]
    rw [hfun]
    exact continuous_apply l

lemma continuous_perturbFiniteLink_expSU {N : ℕ} {E : Finset Link}
    (l₀ : E) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    Continuous (fun p : ℝ × SUNHaar.FiniteGaugeConfig N E =>
      perturbFiniteLink p.2 l₀ (LatticeSchwingerDyson.expSU X hX p.1)) := by
  refine continuous_pi fun l => ?_
  by_cases hl : l = l₀
  · subst hl
    have hfun : (fun p : ℝ × SUNHaar.FiniteGaugeConfig N E =>
        perturbFiniteLink p.2 l (LatticeSchwingerDyson.expSU X hX p.1) l) =
      (fun p => LatticeSchwingerDyson.expSU X hX p.1 * p.2 l) := by
      funext p; simp [perturbFiniteLink]
    rw [hfun]
    exact ((LatticeSchwingerDyson.continuous_expSU X hX).comp continuous_fst).mul
      ((continuous_apply l).comp continuous_snd)
  · have hfun : (fun p : ℝ × SUNHaar.FiniteGaugeConfig N E =>
        perturbFiniteLink p.2 l₀ (LatticeSchwingerDyson.expSU X hX p.1) l) =
      (fun p => p.2 l) := by
      funext p; simp [perturbFiniteLink, hl]
    rw [hfun]
    exact (continuous_apply l).comp continuous_snd

lemma integral_perturbFiniteLink_eq_self {N : ℕ} {E : Finset Link}
    (l₀ : E) (g : SUN N) (Φ : SUNHaar.FiniteGaugeConfig N E → ℂ) :
    ∫ U : SUNHaar.FiniteGaugeConfig N E, Φ (perturbFiniteLink U l₀ g)
      ∂(SUNHaar.finiteLatticeHaarMeasure N E) =
    ∫ U : SUNHaar.FiniteGaugeConfig N E, Φ U
      ∂(SUNHaar.finiteLatticeHaarMeasure N E) := by
  let gBox : SUNHaar.FiniteGaugeConfig N E :=
    Function.update (1 : SUNHaar.FiniteGaugeConfig N E) l₀ g
  have hmul : ∀ U : SUNHaar.FiniteGaugeConfig N E, perturbFiniteLink U l₀ g = gBox * U := fun U => by
    funext l; by_cases hl : l = l₀ <;> simp [perturbFiniteLink, gBox, hl]
  simp_rw [hmul]
  exact integral_mul_left_eq_self (μ := SUNHaar.finiteLatticeHaarMeasure N E) Φ gBox

lemma hasDerivAt_perturbFiniteLink_all {N : ℕ} {E : Finset Link}
    (l₀ : E) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
    (Φ DΦ : SUNHaar.FiniteGaugeConfig N E → ℂ)
    (hderiv : ∀ U : SUNHaar.FiniteGaugeConfig N E,
      HasDerivAt
        (fun t : ℝ => Φ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX t)))
        (DΦ U) 0)
    (U : SUNHaar.FiniteGaugeConfig N E) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ => Φ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX t)))
      (DΦ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX s))) s := by
  let V := perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX s)
  have hV := hderiv V
  have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
  have hcomp : HasDerivAt (fun t : ℝ =>
      Φ (perturbFiniteLink V l₀ (LatticeSchwingerDyson.expSU X hX (t - s)))) ((1 : ℝ) • DΦ V) s := by
    have hV' : HasDerivAt
        (fun t : ℝ => Φ (perturbFiniteLink V l₀ (LatticeSchwingerDyson.expSU X hX t)))
        (DΦ V) ((fun t : ℝ => t - s) s) := by
      simpa only [sub_self] using hV
    exact HasDerivAt.scomp (h := fun t : ℝ => t - s) s hV' hsub
  have heq : (fun t : ℝ => Φ (perturbFiniteLink V l₀ (LatticeSchwingerDyson.expSU X hX (t - s)))) =
      (fun t : ℝ => Φ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX t))) := by
    funext t
    change Φ (perturbFiniteLink (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX s)) l₀
      (LatticeSchwingerDyson.expSU X hX (t - s))) = _
    rw [perturbFiniteLink_mul, ← expSU_add, sub_add_cancel]
  rw [heq, one_smul] at hcomp
  exact hcomp

/-- Generic finite-link-set Haar integration by parts (parameterized by an opaque `E : Finset Link`
    so typeclass synthesis never unfolds `SymmetricBox.boxLinks`). -/
theorem finiteLinks_haar_integration_by_parts {N : ℕ} {E : Finset Link}
    (l₀ : E) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
    (Φ DΦ : SUNHaar.FiniteGaugeConfig N E → ℂ) (hΦ : Continuous Φ) (hDΦ : Continuous DΦ)
    (hderiv : ∀ U : SUNHaar.FiniteGaugeConfig N E,
      HasDerivAt
        (fun t : ℝ => Φ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX t)))
        (DΦ U) 0) :
    ∫ U : SUNHaar.FiniteGaugeConfig N E, DΦ U
      ∂(SUNHaar.finiteLatticeHaarMeasure N E) = 0 := by
  have hpath := continuous_perturbFiniteLink_expSU (N := N) (E := E) l₀ X hX
  have hG'cont : Continuous (fun p : ℝ × SUNHaar.FiniteGaugeConfig N E =>
      DΦ (perturbFiniteLink p.2 l₀ (LatticeSchwingerDyson.expSU X hX p.1))) :=
    hDΦ.comp hpath
  have hGcont : ∀ s : ℝ, Continuous (fun U : SUNHaar.FiniteGaugeConfig N E =>
      Φ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX s))) := fun s =>
    hΦ.comp (continuous_perturbFiniteLink_right l₀ (LatticeSchwingerDyson.expSU X hX s))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set (SUNHaar.FiniteGaugeConfig N E)))).exists_bound_of_continuousOn
    hG'cont.continuousOn
  have hG0_int : Integrable (fun U : SUNHaar.FiniteGaugeConfig N E =>
      Φ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX 0)))
      (SUNHaar.finiteLatticeHaarMeasure N E) :=
    (hGcont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG'0_cont : Continuous (fun U : SUNHaar.FiniteGaugeConfig N E =>
      DΦ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX 0))) :=
    hDΦ.comp (continuous_perturbFiniteLink_right l₀ (LatticeSchwingerDyson.expSU X hX 0))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := SUNHaar.finiteLatticeHaarMeasure N E)
    (F := fun s U => Φ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX s)))
    (F' := fun s U => DΦ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX s)))
    (x₀ := 0) (bound := fun _ => C) (s := Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun s => (hGcont s).aestronglyMeasurable)
    hG0_int
    hG'0_cont.aestronglyMeasurable
    (ae_of_all _ fun U s hs => hC (s, U) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ _⟩)
    (integrable_const C)
    (ae_of_all _ fun U s _ => hasDerivAt_perturbFiniteLink_all l₀ X hX Φ DΦ hderiv U s)
  have hconst :
      (fun s : ℝ => ∫ U : SUNHaar.FiniteGaugeConfig N E,
        Φ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX s))
        ∂(SUNHaar.finiteLatticeHaarMeasure N E)) =
      fun _ => ∫ U : SUNHaar.FiniteGaugeConfig N E, Φ U
        ∂(SUNHaar.finiteLatticeHaarMeasure N E) :=
    funext fun s => integral_perturbFiniteLink_eq_self l₀ (LatticeSchwingerDyson.expSU X hX s) Φ
  have h0 := key.2
  rw [hconst] at h0
  have h1 := h0.unique (hasDerivAt_const 0 _)
  have hG0 : (fun U : SUNHaar.FiniteGaugeConfig N E =>
      DΦ (perturbFiniteLink U l₀ (LatticeSchwingerDyson.expSU X hX 0))) = DΦ :=
    funext fun U => by simp [expSU_zero, perturbFiniteLink_one]
  rw [hG0] at h1
  exact h1

/-- **Intrinsic 4D Finite-Box Lattice Haar Integration by Parts**:
    for any continuous `Φ, DΦ : FiniteBoxConfig N Λ → ℂ` such that `DΦ U` is the directional
    derivative of `t ↦ Φ (perturbLink U l₀ (expSU X hX t))` at `t = 0` for every `U`,
    the product Haar integral of `DΦ` vanishes identically. -/
theorem box_haar_integration_by_parts {N : ℕ} {Λ : SymmetricBox}
    (l₀ : Λ.boxLinks) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
    (Φ DΦ : FiniteBoxConfig N Λ → ℂ) (hΦ : Continuous Φ) (hDΦ : Continuous DΦ)
    (hderiv : ∀ U : FiniteBoxConfig N Λ,
      HasDerivAt (fun t : ℝ => Φ (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t))) (DΦ U) 0) :
    ∫ U : FiniteBoxConfig N Λ, DΦ U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0 :=
  finiteLinks_haar_integration_by_parts (E := Λ.boxLinks) l₀ X hX Φ DΦ hΦ hDΦ hderiv

/-! ### 4D Hypercubic Plaquette-Link Geometry and Exact Staple Decomposition -/

/-- Predicate that elementary plaquette `p` contains oriented link `l` in its boundary. -/
def plaquetteTouchesLink (p : Plaquette) (l : Link) : Prop :=
  l = ⟨p.site, p.dir1⟩ ∨
  l = ⟨shiftSite p.site p.dir1, p.dir2⟩ ∨
  l = ⟨shiftSite p.site p.dir2, p.dir1⟩ ∨
  l = ⟨p.site, p.dir2⟩

instance (p : Plaquette) (l : Link) : Decidable (plaquetteTouchesLink p l) := by
  unfold plaquetteTouchesLink
  infer_instance

/-- All plaquettes in `Λ.boxPlaquettes` touching link `l`. -/
def touchingPlaquettes (Λ : SymmetricBox) (l : Link) : Finset Plaquette :=
  Λ.boxPlaquettes.filter (fun p => plaquetteTouchesLink p l)

/-- Shift a lattice site backward by `-e_μ`. -/
def unshiftSite (x : Site) (μ : Fin 4) : Site :=
  fun ν => x ν - unitStep μ ν

lemma unshiftSite_shiftSite (x : Site) (μ : Fin 4) :
    unshiftSite (shiftSite x μ) μ = x := by
  funext ν
  simp [unshiftSite, shiftSite]

lemma shiftSite_ne_self (x : Site) (μ : Fin 4) : shiftSite x μ ≠ x := by
  intro h
  have hμ := congrFun h μ
  simp [shiftSite, unitStep] at hμ

/-- Every plaquette `p ∈ Λ.boxPlaquettes` has strictly ordered directions `p.dir1 < p.dir2`. -/
lemma dir1_lt_dir2_of_mem_boxPlaquettes {Λ : SymmetricBox} {p : Plaquette}
    (hp : p ∈ Λ.boxPlaquettes) : p.dir1 < p.dir2 := by
  unfold SymmetricBox.boxPlaquettes at hp
  rw [Finset.mem_filter] at hp
  rcases Finset.mem_image.mp hp.1 with ⟨⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩, _, rfl⟩
  exact hlt

/-- **4D Hypercubic Coordination Bound**: at most `6 = 2(4 - 1)` plaquettes in `Λ.boxPlaquettes`
    touch any fixed oriented link `l`. -/
theorem card_touchingPlaquettes_le_six (Λ : SymmetricBox) (l : Link) :
    (touchingPlaquettes Λ l).card ≤ 6 := by
  let S : Finset (Fin 4 × Bool) := (Finset.univ.erase l.dir) ×ˢ (Finset.univ : Finset Bool)
  have hScard : S.card = 6 := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ l.dir)]
    decide
  let φ : Plaquette → Fin 4 × Bool :=
    fun p => (if p.dir1 = l.dir then p.dir2 else p.dir1, decide (p.site = l.site))
  have hmaps : ∀ p ∈ touchingPlaquettes Λ l, φ p ∈ S := by
    intro p hp
    rw [touchingPlaquettes, Finset.mem_filter] at hp
    have hlt := dir1_lt_dir2_of_mem_boxPlaquettes hp.1
    rw [Finset.mem_product]
    refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Finset.mem_univ _⟩
    dsimp only [φ]
    split_ifs with h1
    · rw [← h1]; exact ne_of_gt hlt
    · exact h1
  have hinj : Set.InjOn φ (touchingPlaquettes Λ l) := by
    intro p hp q hq hφ
    rw [Finset.mem_coe, touchingPlaquettes, Finset.mem_filter] at hp hq
    have hltp := dir1_lt_dir2_of_mem_boxPlaquettes hp.1
    have hltq := dir1_lt_dir2_of_mem_boxPlaquettes hq.1
    have hdir : ∀ r : Plaquette, r.dir1 < r.dir2 → plaquetteTouchesLink r l →
        (r.dir1 = l.dir ∧ (φ r).1 = r.dir2 ∧
          (r.site = l.site ∧ (φ r).2 = true ∨
            r.site = unshiftSite l.site r.dir2 ∧ (φ r).2 = false)) ∨
        (r.dir2 = l.dir ∧ (φ r).1 = r.dir1 ∧
          (r.site = l.site ∧ (φ r).2 = true ∨
            r.site = unshiftSite l.site r.dir1 ∧ (φ r).2 = false)) := by
      intro r hltr htr
      rcases htr with h1 | h2 | h3 | h4
      · cases h1
        left
        refine ⟨rfl, ?_, Or.inl ⟨rfl, ?_⟩⟩ <;> simp [φ]
      · cases h2
        right
        have hne1 : r.dir1 ≠ r.dir2 := ne_of_lt hltr
        refine ⟨rfl, ?_, Or.inr ⟨(unshiftSite_shiftSite r.site r.dir1).symm, ?_⟩⟩
        · simp [φ, hne1]
        · simp [φ, (shiftSite_ne_self r.site r.dir1).symm]
      · cases h3
        left
        refine ⟨rfl, ?_, Or.inr ⟨(unshiftSite_shiftSite r.site r.dir2).symm, ?_⟩⟩
        · simp [φ]
        · simp [φ, (shiftSite_ne_self r.site r.dir2).symm]
      · cases h4
        right
        have hne1 : r.dir1 ≠ r.dir2 := ne_of_lt hltr
        refine ⟨rfl, ?_, Or.inl ⟨rfl, ?_⟩⟩
        · simp [φ, hne1]
        · simp [φ]
    have hp' := hdir p hltp hp.2
    have hq' := hdir q hltq hq.2
    have hφ1 : (φ p).1 = (φ q).1 := congrArg Prod.fst hφ
    have hφ2 : (φ p).2 = (φ q).2 := congrArg Prod.snd hφ
    rcases hp' with ⟨hp1, hpν, hps⟩ | ⟨hp2, hpν, hps⟩ <;>
    rcases hq' with ⟨hq1, hqν, hqs⟩ | ⟨hq2, hqν, hqs⟩
    · have h2eq : p.dir2 = q.dir2 := by rw [← hpν, ← hqν, hφ1]
      have h1eq : p.dir1 = q.dir1 := by rw [hp1, hq1]
      have hseq : p.site = q.site := by
        rcases hps with ⟨hs1, hb1⟩ | ⟨hs1, hb1⟩ <;> rcases hqs with ⟨hs2, hb2⟩ | ⟨hs2, hb2⟩
        · rw [hs1, hs2]
        · rw [hb1, hb2] at hφ2; exact absurd hφ2 (by decide)
        · rw [hb1, hb2] at hφ2; exact absurd hφ2 (by decide)
        · rw [hs1, hs2, h2eq]
      cases p; cases q; simp only at h1eq h2eq hseq; subst h1eq; subst h2eq; subst hseq; rfl
    · exfalso
      have hνeq : p.dir2 = q.dir1 := by rw [← hpν, ← hqν, hφ1]
      have : l.dir < l.dir := calc
        l.dir = p.dir1 := hp1.symm
        _ < p.dir2 := hltp
        _ = q.dir1 := hνeq
        _ < q.dir2 := hltq
        _ = l.dir := hq2
      exact lt_irrefl _ this
    · exfalso
      have hνeq : p.dir1 = q.dir2 := by rw [← hpν, ← hqν, hφ1]
      have : l.dir < l.dir := calc
        l.dir = q.dir1 := hq1.symm
        _ < q.dir2 := hltq
        _ = p.dir1 := hνeq.symm
        _ < p.dir2 := hltp
        _ = l.dir := hp2
      exact lt_irrefl _ this
    · have h1eq : p.dir1 = q.dir1 := by rw [← hpν, ← hqν, hφ1]
      have h2eq : p.dir2 = q.dir2 := by rw [hp2, hq2]
      have hseq : p.site = q.site := by
        rcases hps with ⟨hs1, hb1⟩ | ⟨hs1, hb1⟩ <;> rcases hqs with ⟨hs2, hb2⟩ | ⟨hs2, hb2⟩
        · rw [hs1, hs2]
        · rw [hb1, hb2] at hφ2; exact absurd hφ2 (by decide)
        · rw [hb1, hb2] at hφ2; exact absurd hφ2 (by decide)
        · rw [hs1, hs2, h1eq]
      cases p; cases q; simp only at h1eq h2eq hseq; subst h1eq; subst h2eq; subst hseq; rfl
  calc (touchingPlaquettes Λ l).card
      ≤ S.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ = 6 := hScard

/-- Oriented staple matrix of plaquette `p` relative to link `l`, oriented so that
    `Re Tr(U_p) = Re Tr(plaquetteStaple V l p * V l)` whenever `p` touches `l`
    (and `0` when `p` does not touch `l`). -/
def plaquetteStaple {N : ℕ} (V : GaugeConfig N) (l : Link) (p : Plaquette) :
    Matrix (Fin N) (Fin N) ℂ :=
  if l = ⟨p.site, p.dir1⟩ then
    (V ⟨shiftSite p.site p.dir1, p.dir2⟩ *
      (V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ *
      (V ⟨p.site, p.dir2⟩)⁻¹).1
  else if l = ⟨shiftSite p.site p.dir1, p.dir2⟩ then
    ((V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ *
      (V ⟨p.site, p.dir2⟩)⁻¹ *
      V ⟨p.site, p.dir1⟩).1
  else if l = ⟨shiftSite p.site p.dir2, p.dir1⟩ then
    ((V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹ *
      (V ⟨p.site, p.dir1⟩)⁻¹ *
      V ⟨p.site, p.dir2⟩).1
  else if l = ⟨p.site, p.dir2⟩ then
    (V ⟨shiftSite p.site p.dir2, p.dir1⟩ *
      (V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹ *
      (V ⟨p.site, p.dir1⟩)⁻¹).1
  else
    0

/-- Total 4D staple matrix sum surrounding link `l₀` inside symmetric box `Λ`. -/
def boxStapleSum {N : ℕ} (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ p ∈ Λ.boxPlaquettes, plaquetteStaple (extendBoxConfig U) l₀.1 p

/-- Non-touching plaquettes contribute `0` to `plaquetteStaple`. -/
lemma plaquetteStaple_eq_zero_of_not_touches {N : ℕ} (V : GaugeConfig N) (l : Link)
    (p : Plaquette) (h : ¬ plaquetteTouchesLink p l) :
    plaquetteStaple V l p = 0 := by
  unfold plaquetteTouchesLink at h
  push Not at h
  rcases h with ⟨h1, h2, h3, h4⟩
  simp [plaquetteStaple, h1, h2, h3, h4]

/-- `boxStapleSum` restricts identically to the `≤ 6` plaquettes touching `l₀`. -/
theorem boxStapleSum_eq_sum_touching {N : ℕ} (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) :
    boxStapleSum Λ U l₀ =
      ∑ p ∈ touchingPlaquettes Λ l₀.1, plaquetteStaple (extendBoxConfig U) l₀.1 p := by
  unfold boxStapleSum touchingPlaquettes
  symm
  refine Finset.sum_filter_of_ne fun p _ hne => ?_
  by_contra hnt
  exact hne (plaquetteStaple_eq_zero_of_not_touches (extendBoxConfig U) l₀.1 p hnt)

/-- The four boundary links of any elementary plaquette `p` are pairwise distinct. -/
lemma plaquette_links_distinct (p : Plaquette) :
    (⟨p.site, p.dir1⟩ : Link) ≠ ⟨shiftSite p.site p.dir1, p.dir2⟩ ∧
    (⟨p.site, p.dir1⟩ : Link) ≠ ⟨shiftSite p.site p.dir2, p.dir1⟩ ∧
    (⟨p.site, p.dir1⟩ : Link) ≠ ⟨p.site, p.dir2⟩ ∧
    (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ≠ ⟨shiftSite p.site p.dir2, p.dir1⟩ ∧
    (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ≠ ⟨p.site, p.dir2⟩ ∧
    (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ≠ ⟨p.site, p.dir2⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact p.h_ne (congrArg Link.dir h)
  · intro h; exact (shiftSite_ne_self p.site p.dir2).symm (congrArg Link.site h)
  · intro h; exact p.h_ne (congrArg Link.dir h)
  · intro h; exact p.h_ne (congrArg Link.dir h).symm
  · intro h; exact shiftSite_ne_self p.site p.dir1 (congrArg Link.site h)
  · intro h; exact p.h_ne (congrArg Link.dir h)

/-- Helper: `extendBoxConfig (perturbLink U l₀ g)` equals `g * U l₀` at `l₀.1` and `extendBoxConfig U l` elsewhere. -/
lemma extendBoxConfig_perturbLink_self {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) (g : SUN N) :
    extendBoxConfig (perturbLink U l₀ g) l₀.1 = g * U l₀ := by
  simp [extendBoxConfig, l₀.2, perturbLink]

lemma extendBoxConfig_perturbLink_ne {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) (g : SUN N) (l : Link) (hl : l ≠ l₀.1) :
    extendBoxConfig (perturbLink U l₀ g) l = extendBoxConfig U l := by
  unfold extendBoxConfig
  by_cases hm : l ∈ Λ.boxLinks
  · simp only [hm, ↓reduceDIte]
    have hne : (⟨l, hm⟩ : Λ.boxLinks) ≠ l₀ := fun h => hl (congrArg Subtype.val h)
    exact perturbLink_ne U l₀ ⟨l, hm⟩ hne g
  · simp only [hm, ↓reduceDIte]

/-- For any `V ∈ SU(N)`, `Re Tr(V) = Re Tr(V⁻¹)`. -/
lemma re_trace_sun_inv {N : ℕ} (V : SUN N) :
    (Matrix.trace (V⁻¹).1).re = (Matrix.trace V.1).re := by
  have hinv : (V⁻¹).1 = star V.1 := rfl
  rw [hinv, ← star_trace_eq]
  exact Complex.conj_re (Matrix.trace V.1)

/-- Exact `g`-dependence of `Re Tr(U_p)` for a plaquette touching `l₀`:
    for every `g ∈ SU(N)`, `Re Tr(U_p(perturbLink U l₀ g)) = Re Tr(plaquetteStaple (extendBoxConfig U) l₀.1 p * (g * U l₀))`. -/
theorem re_trace_plaquetteHolonomy_perturbLink_of_touches {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) (g : SUN N) (p : Plaquette)
    (ht : plaquetteTouchesLink p l₀.1) :
    (Matrix.trace (plaquetteHolonomy (extendBoxConfig (perturbLink U l₀ g)) p).1).re =
      (Matrix.trace (plaquetteStaple (extendBoxConfig U) l₀.1 p * (g * U l₀).1)).re := by
  have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct p
  let V := extendBoxConfig U
  let Vg := extendBoxConfig (perturbLink U l₀ g)
  have hself : Vg l₀.1 = g * U l₀ := extendBoxConfig_perturbLink_self U l₀ g
  have hne : ∀ l : Link, l ≠ l₀.1 → Vg l = V l := extendBoxConfig_perturbLink_ne U l₀ g
  rcases ht with hl1 | hl2 | hl3 | hl4
  · -- Case 1: l₀ = l₁
    have hn2 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ≠ l₀.1 := by rw [hl1]; exact h12.symm
    have hn3 : (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ≠ l₀.1 := by rw [hl1]; exact h13.symm
    have hn4 : (⟨p.site, p.dir2⟩ : Link) ≠ l₀.1 := by rw [hl1]; exact h14.symm
    have hS : plaquetteStaple V l₀.1 p =
        (V ⟨shiftSite p.site p.dir1, p.dir2⟩ *
          (V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ *
          (V ⟨p.site, p.dir2⟩)⁻¹).1 := by
      simp [plaquetteStaple, hl1]
    rw [hS]
    change (Matrix.trace (plaquetteHolonomy Vg p).1).re = _
    unfold plaquetteHolonomy
    rw [← hl1, hself, hne _ hn2, hne _ hn3, hne _ hn4]
    change (Matrix.trace ((g * U l₀).1 * (V ⟨shiftSite p.site p.dir1, p.dir2⟩).1 *
        ((V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹).1 * ((V ⟨p.site, p.dir2⟩)⁻¹).1)).re = _
    refine congrArg Complex.re ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (g * U l₀).1]
    simp only [Matrix.mul_assoc, Submonoid.coe_mul]
  · -- Case 2: l₀ = l₂
    have hn1 : (⟨p.site, p.dir1⟩ : Link) ≠ l₀.1 := by rw [hl2]; exact h12
    have hn3 : (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ≠ l₀.1 := by rw [hl2]; exact h23.symm
    have hn4 : (⟨p.site, p.dir2⟩ : Link) ≠ l₀.1 := by rw [hl2]; exact h24.symm
    have hS : plaquetteStaple V l₀.1 p =
        ((V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ *
          (V ⟨p.site, p.dir2⟩)⁻¹ *
          V ⟨p.site, p.dir1⟩).1 := by
      simp [plaquetteStaple, hl2, h12.symm]
    rw [hS]
    change (Matrix.trace (plaquetteHolonomy Vg p).1).re = _
    unfold plaquetteHolonomy
    rw [← hl2, hself, hne _ hn1, hne _ hn3, hne _ hn4]
    change (Matrix.trace ((V ⟨p.site, p.dir1⟩).1 * (g * U l₀).1 *
        ((V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹).1 * ((V ⟨p.site, p.dir2⟩)⁻¹).1)).re = _
    refine congrArg Complex.re ?_
    rw [Matrix.mul_assoc (V ⟨p.site, p.dir1⟩).1, Matrix.mul_assoc (V ⟨p.site, p.dir1⟩).1,
      Matrix.trace_mul_comm (V ⟨p.site, p.dir1⟩).1]
    rw [Matrix.mul_assoc (g * U l₀).1, Matrix.mul_assoc (g * U l₀).1,
      Matrix.trace_mul_comm (g * U l₀).1]
    simp only [Matrix.mul_assoc, Submonoid.coe_mul]
  · -- Case 3: l₀ = l₃
    have hn1 : (⟨p.site, p.dir1⟩ : Link) ≠ l₀.1 := by rw [hl3]; exact h13
    have hn2 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ≠ l₀.1 := by rw [hl3]; exact h23
    have hn4 : (⟨p.site, p.dir2⟩ : Link) ≠ l₀.1 := by rw [hl3]; exact h34.symm
    have hS : plaquetteStaple V l₀.1 p =
        ((V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹ *
          (V ⟨p.site, p.dir1⟩)⁻¹ *
          V ⟨p.site, p.dir2⟩).1 := by
      simp [plaquetteStaple, hl3, h13.symm, h23.symm]
    rw [hS]
    change (Matrix.trace (plaquetteHolonomy Vg p).1).re = _
    rw [← re_trace_sun_inv (plaquetteHolonomy Vg p)]
    unfold plaquetteHolonomy
    rw [← hl3, hself, hne _ hn1, hne _ hn2, hne _ hn4]
    have hinv_eq :
        (V ⟨p.site, p.dir1⟩ * V ⟨shiftSite p.site p.dir1, p.dir2⟩ *
          (g * U l₀)⁻¹ * (V ⟨p.site, p.dir2⟩)⁻¹)⁻¹ =
        V ⟨p.site, p.dir2⟩ * (g * U l₀) *
          (V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹ * (V ⟨p.site, p.dir1⟩)⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hinv_eq]
    refine congrArg Complex.re ?_
    change Matrix.trace ((V ⟨p.site, p.dir2⟩).1 * (g * U l₀).1 *
        ((V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹).1 * ((V ⟨p.site, p.dir1⟩)⁻¹).1) = _
    rw [Matrix.mul_assoc (V ⟨p.site, p.dir2⟩).1, Matrix.mul_assoc (V ⟨p.site, p.dir2⟩).1,
      Matrix.trace_mul_comm (V ⟨p.site, p.dir2⟩).1]
    rw [Matrix.mul_assoc (g * U l₀).1, Matrix.mul_assoc (g * U l₀).1,
      Matrix.trace_mul_comm (g * U l₀).1]
    simp only [Matrix.mul_assoc, Submonoid.coe_mul]
  · -- Case 4: l₀ = l₄
    have hn1 : (⟨p.site, p.dir1⟩ : Link) ≠ l₀.1 := by rw [hl4]; exact h14
    have hn2 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ≠ l₀.1 := by rw [hl4]; exact h24
    have hn3 : (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ≠ l₀.1 := by rw [hl4]; exact h34
    have hS : plaquetteStaple V l₀.1 p =
        (V ⟨shiftSite p.site p.dir2, p.dir1⟩ *
          (V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹ *
          (V ⟨p.site, p.dir1⟩)⁻¹).1 := by
      simp [plaquetteStaple, hl4, h14.symm, h24.symm, h34.symm]
    rw [hS]
    change (Matrix.trace (plaquetteHolonomy Vg p).1).re = _
    rw [← re_trace_sun_inv (plaquetteHolonomy Vg p)]
    unfold plaquetteHolonomy
    rw [← hl4, hself, hne _ hn1, hne _ hn2, hne _ hn3]
    have hinv_eq :
        (V ⟨p.site, p.dir1⟩ * V ⟨shiftSite p.site p.dir1, p.dir2⟩ *
          (V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ * (g * U l₀)⁻¹)⁻¹ =
        (g * U l₀) * V ⟨shiftSite p.site p.dir2, p.dir1⟩ *
          (V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹ * (V ⟨p.site, p.dir1⟩)⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hinv_eq]
    refine congrArg Complex.re ?_
    change Matrix.trace ((g * U l₀).1 * (V ⟨shiftSite p.site p.dir2, p.dir1⟩).1 *
        ((V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹).1 * ((V ⟨p.site, p.dir1⟩)⁻¹).1) = _
    rw [Matrix.mul_assoc (g * U l₀).1, Matrix.mul_assoc (g * U l₀).1,
      Matrix.trace_mul_comm (g * U l₀).1]
    simp only [Matrix.mul_assoc, Submonoid.coe_mul]

/-- If `p` does not touch `l₀`, its plaquette holonomy is invariant under `perturbLink U l₀ g`. -/
lemma plaquetteHolonomy_perturbLink_of_not_touches {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) (g : SUN N) (p : Plaquette)
    (hnt : ¬ plaquetteTouchesLink p l₀.1) :
    plaquetteHolonomy (extendBoxConfig (perturbLink U l₀ g)) p =
      plaquetteHolonomy (extendBoxConfig U) p := by
  unfold plaquetteTouchesLink at hnt
  push Not at hnt
  rcases hnt with ⟨h1, h2, h3, h4⟩
  unfold plaquetteHolonomy
  rw [extendBoxConfig_perturbLink_ne U l₀ g _ (Ne.symm h1),
      extendBoxConfig_perturbLink_ne U l₀ g _ (Ne.symm h2),
      extendBoxConfig_perturbLink_ne U l₀ g _ (Ne.symm h3),
      extendBoxConfig_perturbLink_ne U l₀ g _ (Ne.symm h4)]

/-- Single-plaquette derivative of `wilsonPlaquetteDensity` along `expSU X hX t` at `l₀`. -/
theorem hasDerivAt_wilsonPlaquetteDensity_perturbLink {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) (p : Plaquette) :
    HasDerivAt
      (fun t : ℝ =>
        wilsonPlaquetteDensity (extendBoxConfig (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t))) p)
      (-((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (plaquetteStaple (extendBoxConfig U) l₀.1 p * X * (U l₀).1)).re) 0 := by
  by_cases ht : plaquetteTouchesLink p l₀.1
  · have heq :
        (fun t : ℝ =>
          wilsonPlaquetteDensity (extendBoxConfig (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t))) p) =
        (fun t : ℝ =>
          1 - ((1 : ℝ) / (N : ℝ)) *
            (Complex.reCLM.comp
              (LatticeSchwingerDyson.traceMulCLM (plaquetteStaple (extendBoxConfig U) l₀.1 p)))
              (NormedSpace.exp (t • X) * (U l₀).1)) := by
      funext t
      unfold wilsonPlaquetteDensity
      rw [re_trace_plaquetteHolonomy_perturbLink_of_touches U l₀ _ p ht]
      rfl
    rw [heq]
    let L := Complex.reCLM.comp
      (LatticeSchwingerDyson.traceMulCLM (plaquetteStaple (extendBoxConfig U) l₀.1 p))
    have hd_mat := LatticeSchwingerDyson.hasDerivAt_expMat_mul X (U l₀).1 0
    have hd_L : HasDerivAt (fun t : ℝ => L (NormedSpace.exp (t • X) * (U l₀).1))
        (L (NormedSpace.exp ((0 : ℝ) • X) * X * (U l₀).1)) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hd_mat
    have hd_sub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hd_L.const_mul ((1 : ℝ) / (N : ℝ)))
    have hL0 : L (NormedSpace.exp ((0 : ℝ) • X) * X * (U l₀).1) =
        (Matrix.trace (plaquetteStaple (extendBoxConfig U) l₀.1 p * X * (U l₀).1)).re := by
      change (Matrix.trace (plaquetteStaple (extendBoxConfig U) l₀.1 p *
        (NormedSpace.exp ((0 : ℝ) • X) * X * (U l₀).1))).re = _
      simp only [zero_smul, NormedSpace.exp_zero, one_mul, Matrix.mul_assoc]
    have hval : 0 - ((1 : ℝ) / (N : ℝ)) * L (NormedSpace.exp ((0 : ℝ) • X) * X * (U l₀).1) =
        -((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaquetteStaple (extendBoxConfig U) l₀.1 p * X * (U l₀).1)).re := by
      rw [hL0]; ring
    rw [hval] at hd_sub
    exact hd_sub
  · have hzero : plaquetteStaple (extendBoxConfig U) l₀.1 p = 0 :=
      plaquetteStaple_eq_zero_of_not_touches (extendBoxConfig U) l₀.1 p ht
    have hconst :
        (fun t : ℝ =>
          wilsonPlaquetteDensity (extendBoxConfig (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t))) p) =
        (fun _ => wilsonPlaquetteDensity (extendBoxConfig U) p) := by
      funext t
      unfold wilsonPlaquetteDensity
      rw [plaquetteHolonomy_perturbLink_of_not_touches U l₀ _ p ht]
    rw [hconst, hzero]
    simp only [zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero]
    exact hasDerivAt_const 0 _

/-- **Exact 4D Finite-Box Wilson Action Variation**:
    the derivative of `wilsonAction β Λ.boxPlaquettes (extendBoxConfig (perturbLink U l₀ (expSU X hX t)))`
    at `t = 0` equals `-(β / N) Re Tr(boxStapleSum Λ U l₀ * X * U l₀)`. -/
theorem hasDerivAt_wilsonAction_perturbLink {N : ℕ} {Λ : SymmetricBox}
    (β : ℝ) (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    HasDerivAt
      (fun t : ℝ =>
        wilsonAction β Λ.boxPlaquettes
          (extendBoxConfig (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t))))
      (-(β / (N : ℝ)) * (Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re) 0 := by
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ p ∈ Λ.boxPlaquettes,
        wilsonPlaquetteDensity (extendBoxConfig (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t))) p)
      (∑ p ∈ Λ.boxPlaquettes,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaquetteStaple (extendBoxConfig U) l₀.1 p * X * (U l₀).1)).re)) 0 :=
    HasDerivAt.fun_sum fun p _ => hasDerivAt_wilsonPlaquetteDensity_perturbLink U l₀ X hX p
  have hmul := hsum.const_mul β
  have hval :
      β * ∑ p ∈ Λ.boxPlaquettes,
          (-((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (plaquetteStaple (extendBoxConfig U) l₀.1 p * X * (U l₀).1)).re) =
      -(β / (N : ℝ)) * (Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re := by
    rw [← Finset.mul_sum]
    have htr :
        ∑ p ∈ Λ.boxPlaquettes,
          (Matrix.trace (plaquetteStaple (extendBoxConfig U) l₀.1 p * X * (U l₀).1)).re =
        (Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re := by
      unfold boxStapleSum
      rw [Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    rw [htr]
    ring
  rw [hval] at hmul
  simpa only [wilsonAction] using hmul

/-- Continuity of `U ↦ extendBoxConfig U l` on `FiniteBoxConfig N Λ`. -/
lemma continuous_extendBoxConfig_apply {N : ℕ} {Λ : SymmetricBox} (l : Link) :
    Continuous (fun U : FiniteBoxConfig N Λ => extendBoxConfig U l) :=
  SUNHaar.continuous_extendFiniteGaugeConfig_apply (N := N) (Λ := Λ.boxLinks) l

/-- Continuity of `U ↦ plaquetteStaple (extendBoxConfig U) l₀ p`. -/
lemma continuous_plaquetteStaple {N : ℕ} {Λ : SymmetricBox} (l₀ : Link) (p : Plaquette) :
    Continuous (fun U : FiniteBoxConfig N Λ => plaquetteStaple (extendBoxConfig U) l₀ p) := by
  unfold plaquetteStaple
  split_ifs
  · exact continuous_subtype_val.comp
      (((continuous_extendBoxConfig_apply _).mul (continuous_extendBoxConfig_apply _).inv).mul
        (continuous_extendBoxConfig_apply _).inv)
  · exact continuous_subtype_val.comp
      ((((continuous_extendBoxConfig_apply _).inv).mul (continuous_extendBoxConfig_apply _).inv).mul
        (continuous_extendBoxConfig_apply _))
  · exact continuous_subtype_val.comp
      ((((continuous_extendBoxConfig_apply _).inv).mul (continuous_extendBoxConfig_apply _).inv).mul
        (continuous_extendBoxConfig_apply _))
  · exact continuous_subtype_val.comp
      (((continuous_extendBoxConfig_apply _).mul (continuous_extendBoxConfig_apply _).inv).mul
        (continuous_extendBoxConfig_apply _).inv)
  · exact continuous_const

/-- Continuity of `U ↦ boxStapleSum Λ U l₀`. -/
lemma continuous_boxStapleSum {N : ℕ} (Λ : SymmetricBox) (l₀ : Λ.boxLinks) :
    Continuous (fun U : FiniteBoxConfig N Λ => boxStapleSum Λ U l₀) :=
  continuous_finsetSum Λ.boxPlaquettes fun p _ => continuous_plaquetteStaple l₀.1 p

/-- Continuity of `boxWilsonWeight β Λ`. -/
lemma continuous_boxWilsonWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    Continuous (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U) :=
  Real.continuous_exp.comp (SUNHaar.continuous_wilsonAction_finite β Λ.boxPlaquettes).neg

/-- Derivative of the complexified `boxWilsonWeight β Λ` along `expSU X hX t` at `l₀`. -/
lemma hasDerivAt_boxWilsonWeight_complex {N : ℕ} {Λ : SymmetricBox}
    (β : ℝ) (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    HasDerivAt
      (fun t : ℝ =>
        (boxWilsonWeight β Λ (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t)) : ℂ))
      ((((β / (N : ℝ)) * (Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re : ℝ) : ℂ) *
        (boxWilsonWeight β Λ U : ℂ)) 0 := by
  have hS := hasDerivAt_wilsonAction_perturbLink β U l₀ X hX
  have hneg := hS.fun_neg
  have hexp := hneg.exp
  have hC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hexp
  have hval :
      Complex.ofRealCLM
        (Real.exp (-wilsonAction β Λ.boxPlaquettes
          (extendBoxConfig (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX 0)))) *
          -(-(β / (N : ℝ)) * (Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re)) =
      ((((β / (N : ℝ)) * (Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re : ℝ) : ℂ) *
        (boxWilsonWeight β Λ U : ℂ)) := by
    simp only [Complex.ofRealCLM_apply, expSU_zero, perturbLink_one, boxWilsonWeight]
    push_cast
    ring
  rw [hval] at hC
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, boxWilsonWeight] using hC

/-- **Full 4D Finite-Box `SU(N)` Lattice Wilson Schwinger–Dyson Equation**:
    for any `C¹` single-link observable `F` and continuous background observable `G`
    independent of `l₀`, weighted by the exact 4D Wilson Boltzmann factor
    `boxWilsonWeight β Λ U = exp(-S_W(β, Λ; U))`. -/
theorem lattice4D_wilson_schwinger_dyson {N : ℕ} (Λ : SymmetricBox) (l₀ : Λ.boxLinks)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) (β : ℝ)
    (F : (Fin N → Fin N → ℂ) → ℂ) (hF : ContDiff ℝ 1 F)
    (G : FiniteBoxConfig N Λ → ℂ) (hGcont : Continuous G)
    (hGindep : ∀ U g, G (perturbLink U l₀ g) = G U) :
    ∫ U : FiniteBoxConfig N Λ,
      (fderiv ℝ F (U l₀).1 (X * (U l₀).1) +
        ((β / (N : ℝ) : ℝ) : ℂ) * F (U l₀).1 *
          ((Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re : ℂ)) *
        G U * (boxWilsonWeight β Λ U : ℂ)
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0 := by
  let Φ : FiniteBoxConfig N Λ → ℂ :=
    fun U => F (U l₀).1 * G U * (boxWilsonWeight β Λ U : ℂ)
  let DΦ : FiniteBoxConfig N Λ → ℂ :=
    fun U =>
      (fderiv ℝ F (U l₀).1 (X * (U l₀).1) +
        ((β / (N : ℝ) : ℝ) : ℂ) * F (U l₀).1 *
          ((Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re : ℂ)) *
        G U * (boxWilsonWeight β Λ U : ℂ)
  have hUl₀ : Continuous (fun U : FiniteBoxConfig N Λ => (U l₀).1) :=
    continuous_subtype_val.comp (continuous_apply l₀)
  have hΦcont : Continuous Φ :=
    ((hF.continuous.comp hUl₀).mul hGcont).mul
      (Complex.continuous_ofReal.comp (continuous_boxWilsonWeight β Λ))
  have hDΦcont : Continuous DΦ := by
    have h1 : Continuous (fun U : FiniteBoxConfig N Λ => fderiv ℝ F (U l₀).1 (X * (U l₀).1)) :=
      ((hF.continuous_fderiv one_ne_zero).comp hUl₀).clm_apply (continuous_const.mul hUl₀)
    have h2 : Continuous (fun U : FiniteBoxConfig N Λ =>
        ((Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp
          (continuous_matrix_trace.comp
            (((continuous_boxStapleSum Λ l₀).mul continuous_const).mul hUl₀)))
    exact ((h1.add ((continuous_const.mul (hF.continuous.comp hUl₀)).mul h2)).mul hGcont).mul
      (Complex.continuous_ofReal.comp (continuous_boxWilsonWeight β Λ))
  refine box_haar_integration_by_parts l₀ X hX Φ DΦ hΦcont hDΦcont fun U => ?_
  have hdF : HasDerivAt
      (fun t : ℝ => F (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t) l₀).1)
      (fderiv ℝ F (U l₀).1 (X * (U l₀).1)) 0 := by
    have h := LatticeSchwingerDyson.hasDerivAt_comp_expSU X hX F hF (U l₀) 0
    simpa only [perturbLink_self, expSU_zero, one_mul, Submonoid.coe_one] using h
  have hdG : HasDerivAt
      (fun t : ℝ => G (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t))) 0 0 := by
    have hconst : (fun t : ℝ => G (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t))) =
        fun _ => G U := funext fun t => hGindep U _
    rw [hconst]
    exact hasDerivAt_const 0 (G U)
  have hdW := hasDerivAt_boxWilsonWeight_complex β U l₀ X hX
  have hprod := (hdF.fun_mul hdG).fun_mul hdW
  have hval :
      (fderiv ℝ F (U l₀).1 (X * (U l₀).1) *
          G (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX 0)) +
        F (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX 0) l₀).1 * 0) *
        (boxWilsonWeight β Λ (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX 0)) : ℂ) +
      F (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX 0) l₀).1 *
        G (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX 0)) *
        ((((β / (N : ℝ)) * (Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re : ℝ) : ℂ) *
          (boxWilsonWeight β Λ U : ℂ)) = DΦ U := by
    simp only [DΦ, expSU_zero, perturbLink_one]
    push_cast
    ring
  rw [hval] at hprod
  exact hprod

/-- For `SU(2)`, `boxStapleSum Λ U l₀` is a sum of `SU(2)` elements (plus zeros), so
    `Tr(boxStapleSum Λ U l₀ * U l₀) - Tr(star (boxStapleSum Λ U l₀) * star (U l₀)) = 0`. -/
lemma su2_boxStapleSum_trace_real (Λ : SymmetricBox) (U : FiniteBoxConfig 2 Λ) (l₀ : Λ.boxLinks) :
    Matrix.trace (boxStapleSum Λ U l₀ * (U l₀).1) -
      Matrix.trace (star (boxStapleSum Λ U l₀) * star (U l₀).1) = 0 := by
  have hterm : ∀ p : Plaquette,
      Matrix.trace (plaquetteStaple (extendBoxConfig U) l₀.1 p * (U l₀).1) =
        Matrix.trace (star (plaquetteStaple (extendBoxConfig U) l₀.1 p) * star (U l₀).1) := by
    intro p
    unfold plaquetteStaple
    have hsu : ∀ S : SUN 2, Matrix.trace (S.1 * (U l₀).1) = Matrix.trace (star S.1 * star (U l₀).1) := by
      intro S
      have h := su2_trace_star_eq (S * U l₀)
      change Matrix.trace (star (S.1 * (U l₀).1)) = Matrix.trace (S.1 * (U l₀).1) at h
      rw [star_mul, Matrix.trace_mul_comm] at h
      exact h.symm
    split_ifs
    · exact hsu _
    · exact hsu _
    · exact hsu _
    · exact hsu _
    · simp
  unfold boxStapleSum
  rw [Finset.sum_mul, Matrix.trace_sum, star_sum, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_congr rfl fun p _ => hterm p, sub_self]

/-- Helper: any continuous complex function on `FiniteGaugeConfig N E` is Haar-integrable
    (parameterized by opaque `E : Finset Link` so `whnf` never unfolds `SymmetricBox.boxLinks`). -/
lemma integrable_of_continuous_finiteLinks {N : ℕ} {E : Finset Link}
    {f : SUNHaar.FiniteGaugeConfig N E → ℂ} (hf : Continuous f) :
    Integrable f (SUNHaar.finiteLatticeHaarMeasure N E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Full 4D Finite-Box `SU(2)` Multi-Link Makeenko–Migdal Loop Equation**:
    for any continuous background matrix observable `B : FiniteBoxConfig 2 Λ → M₂(ℂ)`
    independent of `l₀`, weighted by the exact 4D Wilson Boltzmann weight
    `boxWilsonWeight β Λ U`. -/
theorem lattice4D_su2_makeenko_migdal (Λ : SymmetricBox) (l₀ : Λ.boxLinks) (β : ℝ)
    (B : FiniteBoxConfig 2 Λ → Matrix (Fin 2) (Fin 2) ℂ) (hBcont : Continuous B)
    (hBindep : ∀ U g, B (perturbLink U l₀ g) = B U) :
    ∫ U : FiniteBoxConfig 2 Λ,
      (-(3 / 4 : ℂ) * Matrix.trace (B U * (U l₀).1) +
        ((β / 8 : ℝ) : ℂ) *
          (Matrix.trace (B U * star (boxStapleSum Λ U l₀)) -
            Matrix.trace (B U * (U l₀).1 * boxStapleSum Λ U l₀ * (U l₀).1))) *
        (boxWilsonWeight β Λ U : ℂ)
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure 2)) = 0 := by
  let μ : Measure (FiniteBoxConfig 2 Λ) := SUNHaar.finiteLatticeHaarMeasure 2 Λ.boxLinks
  let w : FiniteBoxConfig 2 Λ → ℂ := fun U => (boxWilsonWeight β Λ U : ℂ)
  let D : Matrix (Fin 2) (Fin 2) ℂ → FiniteBoxConfig 2 Λ → ℂ := fun T U =>
    (Matrix.trace (B U * T * T * (U l₀).1) +
      ((β / 2 : ℝ) : ℂ) * Matrix.trace (B U * T * (U l₀).1) *
        ((Matrix.trace (boxStapleSum Λ U l₀ * T * (U l₀).1)).re : ℂ)) * w U
  have hUl₀ : Continuous (fun U : FiniteBoxConfig 2 Λ => (U l₀).1) :=
    continuous_subtype_val.comp (continuous_apply l₀)
  have hwcont : Continuous w := Complex.continuous_ofReal.comp (continuous_boxWilsonWeight β Λ)
  have hDcont : ∀ T, Continuous (D T) := by
    intro T
    have h1 : Continuous (fun U : FiniteBoxConfig 2 Λ => Matrix.trace (B U * T * T * (U l₀).1)) :=
      continuous_matrix_trace.comp (((hBcont.mul continuous_const).mul continuous_const).mul hUl₀)
    have h2 : Continuous (fun U : FiniteBoxConfig 2 Λ => Matrix.trace (B U * T * (U l₀).1)) :=
      continuous_matrix_trace.comp ((hBcont.mul continuous_const).mul hUl₀)
    have h3 : Continuous (fun U : FiniteBoxConfig 2 Λ =>
        ((Matrix.trace (boxStapleSum Λ U l₀ * T * (U l₀).1)).re : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp
          (continuous_matrix_trace.comp
            (((continuous_boxStapleSum Λ l₀).mul continuous_const).mul hUl₀)))
    exact (h1.add ((continuous_const.mul h2).mul h3)).mul hwcont
  have hDint : ∀ T, Integrable (D T) μ := fun T =>
    integrable_of_continuous_finiteLinks (E := Λ.boxLinks) (hDcont T)
  have hzero : ∀ T, LoopEquations.IsInsuN T → ∫ U : FiniteBoxConfig 2 Λ, D T U ∂μ = 0 := by
    intro T hT
    let Φ : FiniteBoxConfig 2 Λ → ℂ := fun U => Matrix.trace (B U * T * (U l₀).1) * w U
    have hΦcont : Continuous Φ :=
      (continuous_matrix_trace.comp ((hBcont.mul continuous_const).mul hUl₀)).mul hwcont
    refine box_haar_integration_by_parts l₀ T hT Φ (D T) hΦcont (hDcont T) fun U => ?_
    have htr_deriv : HasDerivAt
        (fun t : ℝ =>
          Matrix.trace (B (perturbLink U l₀ (LatticeSchwingerDyson.expSU T hT t)) * T *
            (perturbLink U l₀ (LatticeSchwingerDyson.expSU T hT t) l₀).1))
        (Matrix.trace (B U * T * T * (U l₀).1)) 0 := by
      have heq :
          (fun t : ℝ =>
            Matrix.trace (B (perturbLink U l₀ (LatticeSchwingerDyson.expSU T hT t)) * T *
              (perturbLink U l₀ (LatticeSchwingerDyson.expSU T hT t) l₀).1)) =
          (fun t : ℝ =>
            LatticeSchwingerDyson.traceMulCLM (B U * T)
              (NormedSpace.exp (t • T) * (U l₀).1)) := by
        funext t
        rw [hBindep U _, perturbLink_self]
        rfl
      rw [heq]
      have hd := (LatticeSchwingerDyson.traceMulCLM (B U * T)).hasFDerivAt.comp_hasDerivAt 0
        (LatticeSchwingerDyson.hasDerivAt_expMat_mul T (U l₀).1 0)
      have htr0 :
          LatticeSchwingerDyson.traceMulCLM (B U * T)
            (NormedSpace.exp ((0 : ℝ) • T) * T * (U l₀).1) =
          Matrix.trace (B U * T * T * (U l₀).1) := by
        change Matrix.trace ((B U * T) * (NormedSpace.exp ((0 : ℝ) • T) * T * (U l₀).1)) = _
        simp only [zero_smul, NormedSpace.exp_zero, one_mul, Matrix.mul_assoc]
      rw [htr0] at hd
      exact hd
    have hdW := hasDerivAt_boxWilsonWeight_complex β U l₀ T hT
    have hprod := htr_deriv.fun_mul hdW
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have hval :
        Matrix.trace (B U * T * T * (U l₀).1) *
            w (perturbLink U l₀ (LatticeSchwingerDyson.expSU T hT 0)) +
          Matrix.trace (B (perturbLink U l₀ (LatticeSchwingerDyson.expSU T hT 0)) * T *
            (perturbLink U l₀ (LatticeSchwingerDyson.expSU T hT 0) l₀).1) *
            ((((β / (2 : ℕ)) * (Matrix.trace (boxStapleSum Λ U l₀ * T * (U l₀).1)).re : ℝ) : ℂ) *
              w U) = D T U := by
      simp only [D, w, expSU_zero, perturbLink_one, h2]
      push_cast
      ring
    rw [hval] at hprod
    exact hprod
  have h1 := hzero LoopEquations.T₁ LoopEquations.T₁_mem_su2
  have h2 := hzero LoopEquations.T₂ LoopEquations.T₂_mem_su2
  have h3 := hzero LoopEquations.T₃ LoopEquations.T₃_mem_su2
  have hsum : ∫ U : FiniteBoxConfig 2 Λ,
      (D LoopEquations.T₁ U + D LoopEquations.T₂ U + D LoopEquations.T₃ U) ∂μ = 0 := by
    have h12 : Integrable (fun U => D LoopEquations.T₁ U + D LoopEquations.T₂ U) μ :=
      (hDint LoopEquations.T₁).add (hDint LoopEquations.T₂)
    rw [integral_add h12 (hDint LoopEquations.T₃),
        integral_add (hDint LoopEquations.T₁) (hDint LoopEquations.T₂), h1, h2, h3]
    ring
  have hpt : ∀ U : FiniteBoxConfig 2 Λ,
      D LoopEquations.T₁ U + D LoopEquations.T₂ U + D LoopEquations.T₃ U =
        (-(3 / 4 : ℂ) * Matrix.trace (B U * (U l₀).1) +
          ((β / 8 : ℝ) : ℂ) *
            (Matrix.trace (B U * star (boxStapleSum Λ U l₀)) -
              Matrix.trace (B U * (U l₀).1 * boxStapleSum Λ U l₀ * (U l₀).1))) * w U := by
    intro U
    have hcas := su2_casimir_trace_collapse (B U) (U l₀).1
    have hfierz := su2_fierz_action_sum (boxStapleSum Λ U l₀) (B U) (U l₀)
    have hreal := su2_boxStapleSum_trace_real Λ U l₀
    have hrew : D LoopEquations.T₁ U + D LoopEquations.T₂ U + D LoopEquations.T₃ U =
        ((Matrix.trace (B U * LoopEquations.T₁ * LoopEquations.T₁ * (U l₀).1) +
            Matrix.trace (B U * LoopEquations.T₂ * LoopEquations.T₂ * (U l₀).1) +
            Matrix.trace (B U * LoopEquations.T₃ * LoopEquations.T₃ * (U l₀).1)) +
          ((β / 2 : ℝ) : ℂ) *
            (Matrix.trace (B U * LoopEquations.T₁ * (U l₀).1) *
                ((Matrix.trace (boxStapleSum Λ U l₀ * LoopEquations.T₁ * (U l₀).1)).re : ℂ) +
              Matrix.trace (B U * LoopEquations.T₂ * (U l₀).1) *
                ((Matrix.trace (boxStapleSum Λ U l₀ * LoopEquations.T₂ * (U l₀).1)).re : ℂ) +
              Matrix.trace (B U * LoopEquations.T₃ * (U l₀).1) *
                ((Matrix.trace (boxStapleSum Λ U l₀ * LoopEquations.T₃ * (U l₀).1)).re : ℂ))) *
          w U := by
      simp only [D]; ring
    rw [hrew, hcas, hfierz, hreal]
    push_cast
    ring
  rw [funext hpt] at hsum
  exact hsum

/-- **Gap YM-ML02 Specification**: Full 4D finite-box lattice Schwinger–Dyson & `SU(2)`
    Makeenko–Migdal loop equations on `(FiniteBoxConfig N Λ, Measure.pi (sunHaarMeasure N))`
    with exact `boxWilsonWeight β Λ U = exp(-S_W(β, Λ; U))`:
    (a) Intrinsic single-link Haar integration by parts on `FiniteBoxConfig N Λ`;
    (b) 4D hypercubic coordination bound (`≤ 6` plaquettes touch any link), staple reduction,
        and exact derivative of `wilsonAction β Λ.boxPlaquettes` at `l₀`;
    (c) Full 4D finite-box `SU(N)` Wilson Schwinger–Dyson equation;
    (d) Full 4D finite-box `SU(2)` multi-link Makeenko–Migdal loop equation. -/
def Stmt_Lattice4DStapleSchwingerDyson : Prop :=
  (∀ (N : ℕ) (Λ : SymmetricBox) (l₀ : Λ.boxLinks)
      (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
      (Φ DΦ : FiniteBoxConfig N Λ → ℂ),
      Continuous Φ → Continuous DΦ →
      (∀ U : FiniteBoxConfig N Λ,
        HasDerivAt (fun t : ℝ => Φ (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t))) (DΦ U) 0) →
      ∫ U : FiniteBoxConfig N Λ, DΦ U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0) ∧
  (∀ (N : ℕ) (Λ : SymmetricBox) (l₀ : Λ.boxLinks)
      (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
      (β : ℝ) (U : FiniteBoxConfig N Λ),
      (touchingPlaquettes Λ l₀.1).card ≤ 6 ∧
      boxStapleSum Λ U l₀ =
        ∑ p ∈ touchingPlaquettes Λ l₀.1, plaquetteStaple (extendBoxConfig U) l₀.1 p ∧
      HasDerivAt
        (fun t : ℝ =>
          wilsonAction β Λ.boxPlaquettes
            (extendBoxConfig (perturbLink U l₀ (LatticeSchwingerDyson.expSU X hX t))))
        (-(β / (N : ℝ)) * (Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re) 0) ∧
  (∀ (N : ℕ) (Λ : SymmetricBox) (l₀ : Λ.boxLinks)
      (X : Matrix (Fin N) (Fin N) ℂ), LoopEquations.IsInsuN X → ∀ (β : ℝ)
      (F : (Fin N → Fin N → ℂ) → ℂ), ContDiff ℝ 1 F →
      ∀ (G : FiniteBoxConfig N Λ → ℂ), Continuous G →
      (∀ U g, G (perturbLink U l₀ g) = G U) →
      ∫ U : FiniteBoxConfig N Λ,
        (fderiv ℝ F (U l₀).1 (X * (U l₀).1) +
          ((β / (N : ℝ) : ℝ) : ℂ) * F (U l₀).1 *
            ((Matrix.trace (boxStapleSum Λ U l₀ * X * (U l₀).1)).re : ℂ)) *
          G U * (boxWilsonWeight β Λ U : ℂ)
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0) ∧
  (∀ (Λ : SymmetricBox) (l₀ : Λ.boxLinks) (β : ℝ)
      (B : FiniteBoxConfig 2 Λ → Matrix (Fin 2) (Fin 2) ℂ), Continuous B →
      (∀ U g, B (perturbLink U l₀ g) = B U) →
      ∫ U : FiniteBoxConfig 2 Λ,
        (-(3 / 4 : ℂ) * Matrix.trace (B U * (U l₀).1) +
          ((β / 8 : ℝ) : ℂ) *
            (Matrix.trace (B U * star (boxStapleSum Λ U l₀)) -
              Matrix.trace (B U * (U l₀).1 * boxStapleSum Λ U l₀ * (U l₀).1))) *
          (boxWilsonWeight β Λ U : ℂ)
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure 2)) = 0)

theorem lattice4D_staple_schwinger_dyson : Stmt_Lattice4DStapleSchwingerDyson := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N Λ l₀ X hX Φ DΦ hΦ hDΦ hderiv
    exact box_haar_integration_by_parts l₀ X hX Φ DΦ hΦ hDΦ hderiv
  · intro N Λ l₀ X hX β U
    exact ⟨card_touchingPlaquettes_le_six Λ l₀.1,
      boxStapleSum_eq_sum_touching Λ U l₀,
      hasDerivAt_wilsonAction_perturbLink β U l₀ X hX⟩
  · intro N Λ l₀ X hX β F hF G hGcont hGindep
    exact lattice4D_wilson_schwinger_dyson Λ l₀ X hX β F hF G hGcont hGindep
  · intro Λ l₀ β B hBcont hBindep
    exact lattice4D_su2_makeenko_migdal Λ l₀ β B hBcont hBindep

end YangMillsMassGap.Research.MultiLinkLoopEq
