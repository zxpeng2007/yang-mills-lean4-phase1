import YangMillsMassGap.Research.ChatterjeeRecursion

/-!
# General `SU(N)` box-staple Makeenko–Migdal equation (`YM-SD05`) and
# double-traversal loop splitting (`YM-SD06`)

* `YM-SD05`: the `SU(2)` 4D finite-box multi-link Makeenko–Migdal equation `YM-ML02(d)` is
  generalized to every `N ≥ 2` by applying the single-link box integration by parts of
  `YM-ML02(a)` with `X = T_a` (explicit generalized Gell-Mann basis) and observable
  `Tr(B T_a U₀)`, then summing over `a` (Casimir + Fierz). For `N ≥ 3` the `1/N` split term
  `Tr(B U₀)(Tr(A U₀) - Tr(A† U₀†))` does not vanish and is kept; for `N = 2` it vanishes and the
  equation reduces to `YM-ML02(d)`.
* `YM-SD06`: a single link traversed twice, `F_a(U) = Tr(B₁ T_a U B₂ U)`. The second
  derivative term, by the matrix Fierz identity `∑_a T_a M T_a = -½ (Tr M • 1 - (1/N) • M)`,
  produces the genuinely nonlinear loop-splitting product `Tr(B₁ U) Tr(B₂ U)`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Topology Filter

namespace YangMillsMassGap.Research.SUNMultiLinkMM

open ChatterjeeRecursion MultiLinkLoopEq

/-! ## 1. Matrix Fierz identity -/

/-- Matrix form of the `su(N)` Fierz identity: `∑_a T_a M T_a = -½ (Tr M • 1 - (1/N) • M)`. -/
theorem gellMann_sandwich {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a, gellMann N a * M * gellMann N a =
      (-(1 / 2 : ℂ)) • (Matrix.trace M • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (1 / (N : ℂ)) • M) := by
  ext i l
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul]
  have hre : ∀ a : GellMannIndex N,
      ∑ k, (∑ j, gellMann N a i j * M j k) * gellMann N a k l =
        ∑ j, ∑ k, M j k * (gellMann N a i j * gellMann N a k l) := by
    intro a
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hre]
  have hswap : ∑ a : GellMannIndex N, ∑ j, ∑ k, M j k * (gellMann N a i j * gellMann N a k l) =
      ∑ j, ∑ k, M j k * ∑ a, gellMann N a i j * gellMann N a k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  simp_rw [gellMann_fierz]
  have key : ∀ j k : Fin N, M j k * ((-1 / 2 : ℂ) *
      ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) =
      (-1 / 2 : ℂ) * (if i = l then 1 else 0) * ((if j = k then 1 else 0) * M j k) -
        (-1 / 2 : ℂ) * (1 / (N : ℂ)) * ((if i = j then 1 else 0) *
          ((if k = l then 1 else 0) * M j k)) := by
    intro j k; ring
  simp_rw [key, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Matrix.trace, Matrix.diag]
  split_ifs <;> ring

/-! ## 2. General `SU(N)` 4D finite-box staple Makeenko–Migdal equation (`YM-SD05`) -/

/-- Per-generator box Schwinger–Dyson identity for the observable `Tr(B T U₀)`, `T ∈ su(N)`. -/
lemma box_generator_identity {N : ℕ} (Λ : SymmetricBox) (l₀ : Λ.boxLinks) (β : ℝ)
    (B : FiniteBoxConfig N Λ → Matrix (Fin N) (Fin N) ℂ) (hBcont : Continuous B)
    (hBindep : ∀ U g, B (perturbLink U l₀ g) = B U)
    (T : Matrix (Fin N) (Fin N) ℂ) (hT : LoopEquations.IsInsuN T) :
    ∫ U : FiniteBoxConfig N Λ,
      (Matrix.trace (B U * T * T * (U l₀).1) +
        ((β / N : ℝ) : ℂ) * Matrix.trace (B U * T * (U l₀).1) *
          ((Matrix.trace (boxStapleSum Λ U l₀ * T * (U l₀).1)).re : ℂ)) *
        (boxWilsonWeight β Λ U : ℂ)
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0 := by
  let w : FiniteBoxConfig N Λ → ℂ := fun U => (boxWilsonWeight β Λ U : ℂ)
  have hUl₀ : Continuous (fun U : FiniteBoxConfig N Λ => (U l₀).1) :=
    continuous_subtype_val.comp (continuous_apply l₀)
  have hwcont : Continuous w := Complex.continuous_ofReal.comp (continuous_boxWilsonWeight β Λ)
  let Φ : FiniteBoxConfig N Λ → ℂ := fun U => Matrix.trace (B U * T * (U l₀).1) * w U
  have hΦcont : Continuous Φ :=
    (continuous_matrix_trace.comp ((hBcont.mul continuous_const).mul hUl₀)).mul hwcont
  have hDcont : Continuous (fun U : FiniteBoxConfig N Λ =>
      (Matrix.trace (B U * T * T * (U l₀).1) +
        ((β / N : ℝ) : ℂ) * Matrix.trace (B U * T * (U l₀).1) *
          ((Matrix.trace (boxStapleSum Λ U l₀ * T * (U l₀).1)).re : ℂ)) * w U) := by
    have h1 : Continuous (fun U : FiniteBoxConfig N Λ => Matrix.trace (B U * T * T * (U l₀).1)) :=
      continuous_matrix_trace.comp (((hBcont.mul continuous_const).mul continuous_const).mul hUl₀)
    have h2 : Continuous (fun U : FiniteBoxConfig N Λ => Matrix.trace (B U * T * (U l₀).1)) :=
      continuous_matrix_trace.comp ((hBcont.mul continuous_const).mul hUl₀)
    have h3 : Continuous (fun U : FiniteBoxConfig N Λ =>
        ((Matrix.trace (boxStapleSum Λ U l₀ * T * (U l₀).1)).re : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp
          (continuous_matrix_trace.comp
            (((continuous_boxStapleSum Λ l₀).mul continuous_const).mul hUl₀)))
    exact (h1.add ((continuous_const.mul h2).mul h3)).mul hwcont
  refine box_haar_integration_by_parts l₀ T hT Φ _ hΦcont hDcont fun U => ?_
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
  have hval :
      Matrix.trace (B U * T * T * (U l₀).1) *
          w (perturbLink U l₀ (LatticeSchwingerDyson.expSU T hT 0)) +
        Matrix.trace (B (perturbLink U l₀ (LatticeSchwingerDyson.expSU T hT 0)) * T *
          (perturbLink U l₀ (LatticeSchwingerDyson.expSU T hT 0) l₀).1) *
          ((((β / (N : ℝ)) * (Matrix.trace (boxStapleSum Λ U l₀ * T * (U l₀).1)).re : ℝ) : ℂ) *
            w U) =
      (Matrix.trace (B U * T * T * (U l₀).1) +
        ((β / N : ℝ) : ℂ) * Matrix.trace (B U * T * (U l₀).1) *
          ((Matrix.trace (boxStapleSum Λ U l₀ * T * (U l₀).1)).re : ℂ)) * w U := by
    simp only [w, expSU_zero, perturbLink_one]
    push_cast
    ring
  rw [hval] at hprod
  exact hprod

/-- **General `SU(N)` 4D finite-box staple Makeenko–Migdal loop equation.** -/
theorem lattice4D_sun_makeenko_migdal {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox)
    (l₀ : Λ.boxLinks) (β : ℝ)
    (B : FiniteBoxConfig N Λ → Matrix (Fin N) (Fin N) ℂ) (hBcont : Continuous B)
    (hBindep : ∀ U g, B (perturbLink U l₀ g) = B U) :
    ∫ U : FiniteBoxConfig N Λ,
      (-((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B U * (U l₀).1) +
        ((β / (4 * N) : ℝ) : ℂ) *
          (Matrix.trace (B U * star (boxStapleSum Λ U l₀)) -
            Matrix.trace (B U * (U l₀).1 * boxStapleSum Λ U l₀ * (U l₀).1) +
            (1 / (N : ℂ)) * Matrix.trace (B U * (U l₀).1) *
              (Matrix.trace (boxStapleSum Λ U l₀ * (U l₀).1) -
                Matrix.trace (star (boxStapleSum Λ U l₀) * star (U l₀).1)))) *
        (boxWilsonWeight β Λ U : ℂ)
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0 := by
  let μ : Measure (FiniteBoxConfig N Λ) := SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks
  let w : FiniteBoxConfig N Λ → ℂ := fun U => (boxWilsonWeight β Λ U : ℂ)
  let D : Matrix (Fin N) (Fin N) ℂ → FiniteBoxConfig N Λ → ℂ := fun T U =>
    (Matrix.trace (B U * T * T * (U l₀).1) +
      ((β / N : ℝ) : ℂ) * Matrix.trace (B U * T * (U l₀).1) *
        ((Matrix.trace (boxStapleSum Λ U l₀ * T * (U l₀).1)).re : ℂ)) * w U
  have hUl₀ : Continuous (fun U : FiniteBoxConfig N Λ => (U l₀).1) :=
    continuous_subtype_val.comp (continuous_apply l₀)
  have hwcont : Continuous w := Complex.continuous_ofReal.comp (continuous_boxWilsonWeight β Λ)
  have hDcont : ∀ T, Continuous (D T) := by
    intro T
    have h1 : Continuous (fun U : FiniteBoxConfig N Λ => Matrix.trace (B U * T * T * (U l₀).1)) :=
      continuous_matrix_trace.comp (((hBcont.mul continuous_const).mul continuous_const).mul hUl₀)
    have h2 : Continuous (fun U : FiniteBoxConfig N Λ => Matrix.trace (B U * T * (U l₀).1)) :=
      continuous_matrix_trace.comp ((hBcont.mul continuous_const).mul hUl₀)
    have h3 : Continuous (fun U : FiniteBoxConfig N Λ =>
        ((Matrix.trace (boxStapleSum Λ U l₀ * T * (U l₀).1)).re : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp
          (continuous_matrix_trace.comp
            (((continuous_boxStapleSum Λ l₀).mul continuous_const).mul hUl₀)))
    exact (h1.add ((continuous_const.mul h2).mul h3)).mul hwcont
  have hDint : ∀ T, Integrable (D T) μ := fun T =>
    integrable_of_continuous_finiteLinks (E := Λ.boxLinks) (hDcont T)
  have hzero : ∀ a : GellMannIndex N, ∫ U, D (gellMann N a) U ∂μ = 0 := fun a =>
    box_generator_identity Λ l₀ β B hBcont hBindep (gellMann N a) (gellMann_isInsuN N a)
  have hsum : ∫ U, ∑ a, D (gellMann N a) U ∂μ = 0 := by
    rw [integral_finsetSum _ (fun a _ => hDint (gellMann N a))]
    exact Finset.sum_eq_zero fun a _ => hzero a
  have hpt : ∀ U : FiniteBoxConfig N Λ, ∑ a, D (gellMann N a) U =
      (-((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B U * (U l₀).1) +
        ((β / (4 * N) : ℝ) : ℂ) *
          (Matrix.trace (B U * star (boxStapleSum Λ U l₀)) -
            Matrix.trace (B U * (U l₀).1 * boxStapleSum Λ U l₀ * (U l₀).1) +
            (1 / (N : ℂ)) * Matrix.trace (B U * (U l₀).1) *
              (Matrix.trace (boxStapleSum Λ U l₀ * (U l₀).1) -
                Matrix.trace (star (boxStapleSum Λ U l₀) * star (U l₀).1)))) * w U := by
    intro U
    have hrew : ∑ a, D (gellMann N a) U =
        (∑ a, Matrix.trace (B U * gellMann N a * gellMann N a * (U l₀).1) +
          ((β / N : ℝ) : ℂ) * ∑ a, Matrix.trace (B U * gellMann N a * (U l₀).1) *
            ((Matrix.trace (boxStapleSum Λ U l₀ * gellMann N a * (U l₀).1)).re : ℂ)) * w U := by
      simp only [D, ← Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hrew, gellMann_casimir_trace_collapse hN,
      gellMann_fierz_action_sum (boxStapleSum Λ U l₀) (B U) (U l₀)]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  rw [funext hpt] at hsum
  exact hsum

/-- At `N = 2` the general box integrand coincides pointwise with the `YM-ML02(d)` integrand
    (the `1/N` split term vanishes because `SU(2)` staple sums have real traces against `U₀`). -/
lemma box_integrand_two (Λ : SymmetricBox) (l₀ : Λ.boxLinks) (β : ℝ)
    (B : FiniteBoxConfig 2 Λ → Matrix (Fin 2) (Fin 2) ℂ) (U : FiniteBoxConfig 2 Λ) :
    (-((LoopEquations.quadraticCasimir 2 : ℝ) : ℂ) * Matrix.trace (B U * (U l₀).1) +
        ((β / (4 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (Matrix.trace (B U * star (boxStapleSum Λ U l₀)) -
            Matrix.trace (B U * (U l₀).1 * boxStapleSum Λ U l₀ * (U l₀).1) +
            (1 / ((2 : ℕ) : ℂ)) * Matrix.trace (B U * (U l₀).1) *
              (Matrix.trace (boxStapleSum Λ U l₀ * (U l₀).1) -
                Matrix.trace (star (boxStapleSum Λ U l₀) * star (U l₀).1)))) *
        (boxWilsonWeight β Λ U : ℂ) =
      (-(3 / 4 : ℂ) * Matrix.trace (B U * (U l₀).1) +
        ((β / 8 : ℝ) : ℂ) *
          (Matrix.trace (B U * star (boxStapleSum Λ U l₀)) -
            Matrix.trace (B U * (U l₀).1 * boxStapleSum Λ U l₀ * (U l₀).1))) *
        (boxWilsonWeight β Λ U : ℂ) := by
  have hC : LoopEquations.quadraticCasimir 2 = 3 / 4 := by
    unfold LoopEquations.quadraticCasimir; norm_num
  have h8 : β / (4 * ((2 : ℕ) : ℝ)) = β / 8 := by norm_num
  rw [su2_boxStapleSum_trace_real Λ U l₀, hC, h8]
  push_cast
  ring

/-! ## 3. Single-link Haar integration by parts and derivatives (`YM-SD06` machinery) -/

/-- Derivative of `s ↦ Tr(M (e^{sX} U) K (e^{sX} U))`. -/
lemma hasDerivAt_trace_double {N : ℕ} (M K X U : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Matrix.trace (M * (NormedSpace.exp (s • X) * U) * K *
        (NormedSpace.exp (s • X) * U)))
      (Matrix.trace (M * (NormedSpace.exp (t • X) * X * U) * K * (NormedSpace.exp (t • X) * U)) +
        Matrix.trace (M * (NormedSpace.exp (t • X) * U) * K * (NormedSpace.exp (t • X) * X * U))) t := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).mul_const U
  have h2 := ((h1.const_mul M).mul_const K).mul h1
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℝ ℂ)
  have h3 := L.hasFDerivAt.comp_hasDerivAt t h2
  convert h3 using 1
  · funext s; rfl
  · exact (Matrix.trace_add _ _).symm

/-- Single-link Haar integration by parts on `SU(N)` in `HasDerivAt` form. -/
theorem sun_haar_ibp {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
    (Φ DΦ : SUN N → ℂ) (hΦ : Continuous Φ) (hDΦ : Continuous DΦ)
    (hderiv : ∀ U : SUN N,
      HasDerivAt (fun t : ℝ => Φ (LatticeSchwingerDyson.expSU X hX t * U)) (DΦ U) 0) :
    ∫ U : SUN N, DΦ U ∂(SUNHaar.sunHaarMeasure N) = 0 := by
  set μ := SUNHaar.sunHaarMeasure N
  have hall : ∀ (U : SUN N) (s : ℝ),
      HasDerivAt (fun t : ℝ => Φ (LatticeSchwingerDyson.expSU X hX t * U))
        (DΦ (LatticeSchwingerDyson.expSU X hX s * U)) s := by
    intro U s
    have hV := hderiv (LatticeSchwingerDyson.expSU X hX s * U)
    have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
    have hV' : HasDerivAt
        (fun t : ℝ => Φ (LatticeSchwingerDyson.expSU X hX t * (LatticeSchwingerDyson.expSU X hX s * U)))
        (DΦ (LatticeSchwingerDyson.expSU X hX s * U)) ((fun t : ℝ => t - s) s) := by
      simpa only [sub_self] using hV
    have hcomp := HasDerivAt.scomp (h := fun t : ℝ => t - s) s hV' hsub
    have heq : (fun t : ℝ => Φ (LatticeSchwingerDyson.expSU X hX (t - s) *
        (LatticeSchwingerDyson.expSU X hX s * U))) =
        fun t : ℝ => Φ (LatticeSchwingerDyson.expSU X hX t * U) := by
      funext t
      rw [← mul_assoc, ← expSU_add, sub_add_cancel]
    rw [Function.comp_def, heq, one_smul] at hcomp
    exact hcomp
  have hE := LatticeSchwingerDyson.continuous_expSU X hX
  have hpath : Continuous (fun p : ℝ × SUN N => LatticeSchwingerDyson.expSU X hX p.1 * p.2) :=
    (hE.comp continuous_fst).mul continuous_snd
  have hG'cont : Continuous (fun p : ℝ × SUN N => DΦ (LatticeSchwingerDyson.expSU X hX p.1 * p.2)) :=
    hDΦ.comp hpath
  have hGcont : ∀ s : ℝ, Continuous (fun U : SUN N => Φ (LatticeSchwingerDyson.expSU X hX s * U)) :=
    fun s => hΦ.comp (continuous_const_mul _)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set (SUN N)))).exists_bound_of_continuousOn
    hG'cont.continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s U => Φ (LatticeSchwingerDyson.expSU X hX s * U))
    (F' := fun s U => DΦ (LatticeSchwingerDyson.expSU X hX s * U))
    (x₀ := 0) (bound := fun _ => C) (s := Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall fun s => (hGcont s).aestronglyMeasurable)
    ((hGcont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hDΦ.comp (continuous_const_mul _)).aestronglyMeasurable)
    (ae_of_all _ fun U s hs => hC (s, U) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ _⟩)
    (integrable_const C)
    (ae_of_all _ fun U s _ => hall U s)
  have hconst : (fun s : ℝ => ∫ U, Φ (LatticeSchwingerDyson.expSU X hX s * U) ∂μ) =
      fun _ => ∫ U, Φ U ∂μ :=
    funext fun s => integral_mul_left_eq_self Φ (LatticeSchwingerDyson.expSU X hX s)
  have h0 := key.2
  rw [hconst] at h0
  have h1 := h0.unique (hasDerivAt_const 0 _)
  simpa [expSU_zero] using h1

/-- Derivative of the complexified single-link Wilson weight along `exp(tX) U`. -/
lemma hasDerivAt_sunWeight {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
    (β : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) (U : SUN N) :
    HasDerivAt (fun t : ℝ => (Real.exp ((β / N) *
        (Matrix.trace (A * (LatticeSchwingerDyson.expSU X hX t * U).1)).re) : ℂ))
      ((((β / N : ℝ) : ℂ) * ((Matrix.trace (A * X * U.1)).re : ℂ)) *
        (Real.exp ((β / N) * (Matrix.trace (A * U.1)).re) : ℂ)) 0 := by
  have hd := (LatticeSchwingerDyson.traceMulCLM A).hasFDerivAt.comp_hasDerivAt 0
    (LatticeSchwingerDyson.hasDerivAt_expMat_mul X U.1 0)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hexp := (hre.const_mul (β / N)).exp
  have hC := hexp.ofReal_comp
  convert hC using 1
  · funext t; rfl
  · simp only [Function.comp_apply, Complex.reCLM_apply, zero_smul, NormedSpace.exp_zero, one_mul]
    push_cast
    have h1 : LatticeSchwingerDyson.traceMulCLM A (X * U.1) = Matrix.trace (A * X * U.1) := by
      change Matrix.trace (A * (X * U.1)) = _
      rw [Matrix.mul_assoc]
    have h2 : (LatticeSchwingerDyson.traceMulCLM A ∘ fun s : ℝ => NormedSpace.exp (s • X) * U.1) 0 =
        Matrix.trace (A * U.1) := by
      change Matrix.trace (A * (NormedSpace.exp ((0 : ℝ) • X) * U.1)) = _
      simp
    rw [h1, h2]
    ring

/-! ## 4. Double-traversal loop splitting (`YM-SD06`) -/

/-- Per-generator double-traversal Schwinger–Dyson identity for `F(U) = Tr(B₁ T U B₂ U)`. -/
lemma double_generator_identity {N : ℕ} (β : ℝ) (A B₁ B₂ T : Matrix (Fin N) (Fin N) ℂ)
    (hT : LoopEquations.IsInsuN T) :
    ∫ U : SUN N,
      (Matrix.trace (B₁ * T * T * U.1 * B₂ * U.1) + Matrix.trace (B₁ * T * U.1 * B₂ * T * U.1) +
        ((β / N : ℝ) : ℂ) * Matrix.trace (B₁ * T * U.1 * B₂ * U.1) *
          ((Matrix.trace (A * T * U.1)).re : ℂ)) *
        (Real.exp ((β / N) * (Matrix.trace (A * U.1)).re) : ℂ)
      ∂(SUNHaar.sunHaarMeasure N) = 0 := by
  let w : SUN N → ℂ := fun U => (Real.exp ((β / N) * (Matrix.trace (A * U.1)).re) : ℂ)
  have hU : Continuous (fun U : SUN N => U.1) := continuous_subtype_val
  have hw : Continuous w :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_re.comp (continuous_matrix_trace.comp (continuous_const.mul hU)))))
  have htr : ∀ P Q R : Matrix (Fin N) (Fin N) ℂ,
      Continuous (fun U : SUN N => Matrix.trace (P * U.1 * Q * R * U.1)) := fun P Q R =>
    continuous_matrix_trace.comp ((((continuous_const.mul hU).mul continuous_const).mul
      continuous_const).mul hU)
  have hΦ : Continuous (fun U : SUN N => Matrix.trace (B₁ * T * U.1 * B₂ * U.1) * w U) := by
    have := htr (B₁ * T) B₂ 1
    simp only [Matrix.mul_one] at this
    exact this.mul hw
  have hD : Continuous (fun U : SUN N =>
      (Matrix.trace (B₁ * T * T * U.1 * B₂ * U.1) + Matrix.trace (B₁ * T * U.1 * B₂ * T * U.1) +
        ((β / N : ℝ) : ℂ) * Matrix.trace (B₁ * T * U.1 * B₂ * U.1) *
          ((Matrix.trace (A * T * U.1)).re : ℂ)) * w U) := by
    have h1 := htr (B₁ * T * T) B₂ 1
    have h2 := htr (B₁ * T) B₂ T
    have h3 := htr (B₁ * T) B₂ 1
    simp only [Matrix.mul_one] at h1 h3
    have h4 : Continuous (fun U : SUN N => ((Matrix.trace (A * T * U.1)).re : ℂ)) :=
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp
        (continuous_matrix_trace.comp (continuous_const.mul hU)))
    exact ((h1.add h2).add ((continuous_const.mul h3).mul h4)).mul hw
  refine sun_haar_ibp T hT _ _ hΦ hD fun U => ?_
  have hq := hasDerivAt_trace_double (B₁ * T) B₂ T U.1 0
  have hW := hasDerivAt_sunWeight T hT β A U
  have hprod := hq.mul hW
  convert hprod using 1
  · funext t
    rfl
  · simp only [zero_smul, NormedSpace.exp_zero, one_mul, expSU_zero, Matrix.mul_assoc]
    ring

/-- Casimir + Fierz collapse of the summed double-traversal integrand. -/
lemma double_traversal_pointwise {N : ℕ} (hN : 1 ≤ N) (β : ℝ)
    (A B₁ B₂ : Matrix (Fin N) (Fin N) ℂ) (U : SUN N) :
    ∑ a, (Matrix.trace (B₁ * gellMann N a * gellMann N a * U.1 * B₂ * U.1) +
        Matrix.trace (B₁ * gellMann N a * U.1 * B₂ * gellMann N a * U.1) +
        ((β / N : ℝ) : ℂ) * Matrix.trace (B₁ * gellMann N a * U.1 * B₂ * U.1) *
          ((Matrix.trace (A * gellMann N a * U.1)).re : ℂ)) =
      -((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1) -
        (1 / 2 : ℂ) * (Matrix.trace (B₁ * U.1) * Matrix.trace (B₂ * U.1) -
          (1 / (N : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1)) +
        ((β / (4 * N) : ℝ) : ℂ) *
          (Matrix.trace (B₂ * U.1 * B₁ * star A) - Matrix.trace (B₁ * U.1 * A * U.1 * B₂ * U.1) +
            (1 / (N : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1))) := by
  have h1 : ∑ a, Matrix.trace (B₁ * gellMann N a * gellMann N a * U.1 * B₂ * U.1) =
      -((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1) := by
    have h := gellMann_casimir_trace_collapse hN B₁ (U.1 * B₂ * U.1)
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  have h2 : ∑ a, Matrix.trace (B₁ * gellMann N a * U.1 * B₂ * gellMann N a * U.1) =
      -(1 / 2 : ℂ) * (Matrix.trace (B₁ * U.1) * Matrix.trace (B₂ * U.1) -
          (1 / (N : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1)) := by
    have hlin : ∑ a, Matrix.trace (B₁ * gellMann N a * U.1 * B₂ * gellMann N a * U.1) =
        Matrix.trace (B₁ * (∑ a, gellMann N a * (U.1 * B₂) * gellMann N a) * U.1) := by
      rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
      simp only [Matrix.mul_assoc]
    rw [hlin, gellMann_sandwich]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
    rw [Matrix.trace_mul_comm U.1 B₂]
    simp only [Matrix.mul_assoc]
    ring
  have hcyc : ∀ a, Matrix.trace (B₁ * gellMann N a * U.1 * B₂ * U.1) =
      Matrix.trace ((B₂ * U.1 * B₁) * gellMann N a * U.1) := by
    intro a
    calc Matrix.trace (B₁ * gellMann N a * U.1 * B₂ * U.1)
        = Matrix.trace (B₁ * (gellMann N a * U.1 * B₂ * U.1)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((gellMann N a * U.1 * B₂ * U.1) * B₁) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((gellMann N a * U.1) * (B₂ * U.1 * B₁)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((B₂ * U.1 * B₁) * (gellMann N a * U.1)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((B₂ * U.1 * B₁) * gellMann N a * U.1) := by simp only [Matrix.mul_assoc]
  have h3 : ∑ a, Matrix.trace (B₁ * gellMann N a * U.1 * B₂ * U.1) *
        ((Matrix.trace (A * gellMann N a * U.1)).re : ℂ) =
      (1 / 4 : ℂ) * (Matrix.trace (B₂ * U.1 * B₁ * star A) -
        Matrix.trace (B₁ * U.1 * A * U.1 * B₂ * U.1) +
        (1 / (N : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1) *
          (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1))) := by
    simp_rw [hcyc]
    rw [gellMann_fierz_action_sum A (B₂ * U.1 * B₁) U]
    have e1 : Matrix.trace (B₂ * U.1 * B₁ * U.1 * A * U.1) =
        Matrix.trace (B₁ * U.1 * A * U.1 * B₂ * U.1) := by
      calc Matrix.trace (B₂ * U.1 * B₁ * U.1 * A * U.1)
          = Matrix.trace ((B₂ * U.1) * (B₁ * U.1 * A * U.1)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((B₁ * U.1 * A * U.1) * (B₂ * U.1)) := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    have e2 : Matrix.trace (B₂ * U.1 * B₁ * U.1) = Matrix.trace (B₁ * U.1 * B₂ * U.1) := by
      calc Matrix.trace (B₂ * U.1 * B₁ * U.1)
          = Matrix.trace ((B₂ * U.1) * (B₁ * U.1)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((B₁ * U.1) * (B₂ * U.1)) := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e1, e2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
  have h3' : ∑ a, ((β / N : ℝ) : ℂ) * Matrix.trace (B₁ * gellMann N a * U.1 * B₂ * U.1) *
        ((Matrix.trace (A * gellMann N a * U.1)).re : ℂ) =
      ((β / N : ℝ) : ℂ) * ∑ a, Matrix.trace (B₁ * gellMann N a * U.1 * B₂ * U.1) *
        ((Matrix.trace (A * gellMann N a * U.1)).re : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [h3', h3]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  push_cast
  field_simp
  ring

/-- **General `SU(N)` double-traversal Makeenko–Migdal loop-splitting equation.** -/
theorem sun_double_traversal_loop_splitting {N : ℕ} (hN : 1 ≤ N) (β : ℝ)
    (A B₁ B₂ : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U : SUN N,
      (-((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1) -
        (1 / 2 : ℂ) * (Matrix.trace (B₁ * U.1) * Matrix.trace (B₂ * U.1) -
          (1 / (N : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1)) +
        ((β / (4 * N) : ℝ) : ℂ) *
          (Matrix.trace (B₂ * U.1 * B₁ * star A) - Matrix.trace (B₁ * U.1 * A * U.1 * B₂ * U.1) +
            (1 / (N : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / N) * (Matrix.trace (A * U.1)).re) : ℂ)
      ∂(SUNHaar.sunHaarMeasure N) = 0 := by
  let w : SUN N → ℂ := fun U => (Real.exp ((β / N) * (Matrix.trace (A * U.1)).re) : ℂ)
  let D : Matrix (Fin N) (Fin N) ℂ → SUN N → ℂ := fun T U =>
    (Matrix.trace (B₁ * T * T * U.1 * B₂ * U.1) + Matrix.trace (B₁ * T * U.1 * B₂ * T * U.1) +
        ((β / N : ℝ) : ℂ) * Matrix.trace (B₁ * T * U.1 * B₂ * U.1) *
          ((Matrix.trace (A * T * U.1)).re : ℂ)) * w U
  have hU : Continuous (fun U : SUN N => U.1) := continuous_subtype_val
  have hw : Continuous w :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_re.comp (continuous_matrix_trace.comp (continuous_const.mul hU)))))
  have htr : ∀ P Q R : Matrix (Fin N) (Fin N) ℂ,
      Continuous (fun U : SUN N => Matrix.trace (P * U.1 * Q * R * U.1)) := fun P Q R =>
    continuous_matrix_trace.comp ((((continuous_const.mul hU).mul continuous_const).mul
      continuous_const).mul hU)
  have hDint : ∀ T, Integrable (D T) (SUNHaar.sunHaarMeasure N) := by
    intro T
    have h1 := htr (B₁ * T * T) B₂ 1
    have h2 := htr (B₁ * T) B₂ T
    have h3 := htr (B₁ * T) B₂ 1
    simp only [Matrix.mul_one] at h1 h3
    have h4 : Continuous (fun U : SUN N => ((Matrix.trace (A * T * U.1)).re : ℂ)) :=
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp
        (continuous_matrix_trace.comp (continuous_const.mul hU)))
    have hc : Continuous (D T) := ((h1.add h2).add ((continuous_const.mul h3).mul h4)).mul hw
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : ∫ U, ∑ a, D (gellMann N a) U ∂(SUNHaar.sunHaarMeasure N) = 0 := by
    rw [integral_finsetSum _ (fun a _ => hDint (gellMann N a))]
    exact Finset.sum_eq_zero fun a _ =>
      double_generator_identity β A B₁ B₂ (gellMann N a) (gellMann_isInsuN N a)
  have hpt : ∀ U : SUN N, ∑ a, D (gellMann N a) U =
      (-((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1) -
        (1 / 2 : ℂ) * (Matrix.trace (B₁ * U.1) * Matrix.trace (B₂ * U.1) -
          (1 / (N : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1)) +
        ((β / (4 * N) : ℝ) : ℂ) *
          (Matrix.trace (B₂ * U.1 * B₁ * star A) - Matrix.trace (B₁ * U.1 * A * U.1 * B₂ * U.1) +
            (1 / (N : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) * w U := by
    intro U
    simp only [D, ← Finset.sum_mul]
    rw [double_traversal_pointwise hN β A B₁ B₂ U]
  rw [funext hpt] at hsum
  exact hsum

/-- At `N = 2` the general double-traversal integrand has the explicit constants
    `C_F = 3/4`, `1/N = 1/2`, `β/(4N) = β/8`, `β/N = β/2`. -/
lemma double_integrand_two (β : ℝ) (A B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) (U : SUN 2) :
    (-((LoopEquations.quadraticCasimir 2 : ℝ) : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1) -
        (1 / 2 : ℂ) * (Matrix.trace (B₁ * U.1) * Matrix.trace (B₂ * U.1) -
          (1 / ((2 : ℕ) : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1)) +
        ((β / (4 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (Matrix.trace (B₂ * U.1 * B₁ * star A) - Matrix.trace (B₁ * U.1 * A * U.1 * B₂ * U.1) +
            (1 / ((2 : ℕ) : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / ((2 : ℕ) : ℝ)) * (Matrix.trace (A * U.1)).re) : ℂ) =
      (-(3 / 4 : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1) -
        (1 / 2 : ℂ) * (Matrix.trace (B₁ * U.1) * Matrix.trace (B₂ * U.1) -
          (1 / 2 : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1)) +
        ((β / 8 : ℝ) : ℂ) *
          (Matrix.trace (B₂ * U.1 * B₁ * star A) - Matrix.trace (B₁ * U.1 * A * U.1 * B₂ * U.1) +
            (1 / 2 : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / 2) * (Matrix.trace (A * U.1)).re) : ℂ) := by
  have hC : LoopEquations.quadraticCasimir 2 = 3 / 4 := by
    unfold LoopEquations.quadraticCasimir; norm_num
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h2c : ((2 : ℕ) : ℂ) = 2 := by norm_num
  have h8 : β / (4 * (2 : ℝ)) = β / 8 := by ring
  rw [hC, h2, h2c, h8]
  push_cast
  ring

/-! ## 5. Canonical gap specifications -/

/-- **Gap YM-SD05**: general `SU(N)` (`N ≥ 2`) 4D finite-box multi-link staple
    Makeenko–Migdal loop equation on `Measure.pi (sunHaarMeasure N)` with the exact Wilson
    weight `boxWilsonWeight β Λ U = exp(-S_W)`.
    (0) the explicit Gell-Mann basis is pinned by `Stmt_SUNGellMannFierz`, and
        `C_F(N) = (N² - 1)/(2N)`;
    (1) the staple geometry is pinned: `perturbLink`, `plaquetteStaple`, `boxStapleSum` by their
        defining formulas, and `boxStapleSum` is the exact derivative of the Wilson action under
        `U₀ ↦ e^{tX} U₀`;
    (2) the loop equation, with `A = boxStapleSum Λ U l₀`, `U₀ = U l₀`, and any continuous
        background `B` independent of `l₀`:
        `∫ (-C_F Tr(B U₀) + (β/(4N))(Tr(B A†) - Tr(B U₀ A U₀)
            + (1/N) Tr(B U₀)(Tr(A U₀) - Tr(A† U₀†)))) · w = 0`;
    (3) `N = 2` consistency: `C_F(2) = 3/4`, the split term vanishes for `SU(2)` staple sums,
        the `N = 2` integrand of (2) equals the `YM-ML02(d)` integrand pointwise, and
        `YM-ML02(d)` holds. -/
def Stmt_SUNBoxStapleMakeenkoMigdal : Prop :=
  ChatterjeeRecursion.Stmt_SUNGellMannFierz ∧
  (∀ N : ℕ, LoopEquations.quadraticCasimir N = ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) ∧
  -- (1) pinned staple geometry
  ((∀ (N : ℕ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks) (g : SUN N),
      MultiLinkLoopEq.perturbLink U l₀ g = Function.update U l₀ (g * U l₀)) ∧
    (∀ (N : ℕ) (V : GaugeConfig N) (l : Link) (p : Plaquette),
      MultiLinkLoopEq.plaquetteStaple V l p =
        if l = ⟨p.site, p.dir1⟩ then
          (V ⟨shiftSite p.site p.dir1, p.dir2⟩ *
            (V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ * (V ⟨p.site, p.dir2⟩)⁻¹).1
        else if l = ⟨shiftSite p.site p.dir1, p.dir2⟩ then
          ((V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ * (V ⟨p.site, p.dir2⟩)⁻¹ *
            V ⟨p.site, p.dir1⟩).1
        else if l = ⟨shiftSite p.site p.dir2, p.dir1⟩ then
          ((V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹ * (V ⟨p.site, p.dir1⟩)⁻¹ *
            V ⟨p.site, p.dir2⟩).1
        else if l = ⟨p.site, p.dir2⟩ then
          (V ⟨shiftSite p.site p.dir2, p.dir1⟩ *
            (V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹ * (V ⟨p.site, p.dir1⟩)⁻¹).1
        else 0) ∧
    (∀ (N : ℕ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) (l₀ : Λ.boxLinks),
      MultiLinkLoopEq.boxStapleSum Λ U l₀ =
        ∑ p ∈ Λ.boxPlaquettes, MultiLinkLoopEq.plaquetteStaple (extendBoxConfig U) l₀.1 p) ∧
    (∀ (N : ℕ) (Λ : SymmetricBox) (l₀ : Λ.boxLinks)
        (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
        (β : ℝ) (U : FiniteBoxConfig N Λ),
      HasDerivAt
        (fun t : ℝ =>
          wilsonAction β Λ.boxPlaquettes
            (extendBoxConfig (MultiLinkLoopEq.perturbLink U l₀
              (LatticeSchwingerDyson.expSU X hX t))))
        (-(β / (N : ℝ)) *
          (Matrix.trace (MultiLinkLoopEq.boxStapleSum Λ U l₀ * X * (U l₀).1)).re) 0)) ∧
  -- (2) general `SU(N)` box-staple Makeenko–Migdal equation
  (∀ N : ℕ, 2 ≤ N → ∀ (Λ : SymmetricBox) (l₀ : Λ.boxLinks) (β : ℝ)
      (B : FiniteBoxConfig N Λ → Matrix (Fin N) (Fin N) ℂ), Continuous B →
      (∀ U g, B (MultiLinkLoopEq.perturbLink U l₀ g) = B U) →
      ∫ U : FiniteBoxConfig N Λ,
        (-((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B U * (U l₀).1) +
          ((β / (4 * N) : ℝ) : ℂ) *
            (Matrix.trace (B U * star (MultiLinkLoopEq.boxStapleSum Λ U l₀)) -
              Matrix.trace (B U * (U l₀).1 * MultiLinkLoopEq.boxStapleSum Λ U l₀ * (U l₀).1) +
              (1 / (N : ℂ)) * Matrix.trace (B U * (U l₀).1) *
                (Matrix.trace (MultiLinkLoopEq.boxStapleSum Λ U l₀ * (U l₀).1) -
                  Matrix.trace (star (MultiLinkLoopEq.boxStapleSum Λ U l₀) * star (U l₀).1)))) *
          (boxWilsonWeight β Λ U : ℂ)
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0) ∧
  -- (3) `N = 2` consistency with `YM-ML02(d)`
  (LoopEquations.quadraticCasimir 2 = 3 / 4 ∧
    (∀ (Λ : SymmetricBox) (U : FiniteBoxConfig 2 Λ) (l₀ : Λ.boxLinks),
      Matrix.trace (MultiLinkLoopEq.boxStapleSum Λ U l₀ * (U l₀).1) -
        Matrix.trace (star (MultiLinkLoopEq.boxStapleSum Λ U l₀) * star (U l₀).1) = 0) ∧
    (∀ (Λ : SymmetricBox) (l₀ : Λ.boxLinks) (β : ℝ)
        (B : FiniteBoxConfig 2 Λ → Matrix (Fin 2) (Fin 2) ℂ) (U : FiniteBoxConfig 2 Λ),
      (-((LoopEquations.quadraticCasimir 2 : ℝ) : ℂ) * Matrix.trace (B U * (U l₀).1) +
          ((β / (4 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) *
            (Matrix.trace (B U * star (MultiLinkLoopEq.boxStapleSum Λ U l₀)) -
              Matrix.trace (B U * (U l₀).1 * MultiLinkLoopEq.boxStapleSum Λ U l₀ * (U l₀).1) +
              (1 / ((2 : ℕ) : ℂ)) * Matrix.trace (B U * (U l₀).1) *
                (Matrix.trace (MultiLinkLoopEq.boxStapleSum Λ U l₀ * (U l₀).1) -
                  Matrix.trace (star (MultiLinkLoopEq.boxStapleSum Λ U l₀) * star (U l₀).1)))) *
          (boxWilsonWeight β Λ U : ℂ) =
        (-(3 / 4 : ℂ) * Matrix.trace (B U * (U l₀).1) +
          ((β / 8 : ℝ) : ℂ) *
            (Matrix.trace (B U * star (MultiLinkLoopEq.boxStapleSum Λ U l₀)) -
              Matrix.trace (B U * (U l₀).1 * MultiLinkLoopEq.boxStapleSum Λ U l₀ * (U l₀).1))) *
          (boxWilsonWeight β Λ U : ℂ)) ∧
    (∀ (Λ : SymmetricBox) (l₀ : Λ.boxLinks) (β : ℝ)
        (B : FiniteBoxConfig 2 Λ → Matrix (Fin 2) (Fin 2) ℂ), Continuous B →
        (∀ U g, B (MultiLinkLoopEq.perturbLink U l₀ g) = B U) →
        ∫ U : FiniteBoxConfig 2 Λ,
          (-(3 / 4 : ℂ) * Matrix.trace (B U * (U l₀).1) +
            ((β / 8 : ℝ) : ℂ) *
              (Matrix.trace (B U * star (MultiLinkLoopEq.boxStapleSum Λ U l₀)) -
                Matrix.trace (B U * (U l₀).1 * MultiLinkLoopEq.boxStapleSum Λ U l₀ * (U l₀).1))) *
            (boxWilsonWeight β Λ U : ℂ)
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure 2)) = 0))

theorem sun_box_staple_makeenko_migdal : Stmt_SUNBoxStapleMakeenkoMigdal := by
  refine ⟨sun_gellMann_fierz, fun N => rfl,
    ⟨fun N Λ U l₀ g => rfl, fun N V l p => rfl, fun N Λ U l₀ => rfl,
      fun N Λ l₀ X hX β U => hasDerivAt_wilsonAction_perturbLink β U l₀ X hX⟩,
    fun N hN Λ l₀ β B hB hBi => lattice4D_sun_makeenko_migdal (by omega) Λ l₀ β B hB hBi,
    ?_, su2_boxStapleSum_trace_real, box_integrand_two, ?_⟩
  · unfold LoopEquations.quadraticCasimir; norm_num
  · intro Λ l₀ β B hB hBi
    have h := lattice4D_sun_makeenko_migdal (N := 2) (by norm_num) Λ l₀ β B hB hBi
    simpa only [funext (box_integrand_two Λ l₀ β B)] using h

/-- **Gap YM-SD06**: general `SU(N)` (`N ≥ 2`) double-traversal single-link Makeenko–Migdal
    loop-splitting equation on `sunHaarMeasure N`, with staple action
    `S(U) = -(β/N) Re Tr(A U)` and observable `Tr(B₁ U B₂ U)` (link traversed twice).
    (0) the explicit Gell-Mann basis is pinned by `Stmt_SUNGellMannFierz`, and
        `C_F(N) = (N² - 1)/(2N)`;
    (a) matrix Fierz identity `∑_a T_a M T_a = -½ (Tr M • 1 - (1/N) • M)`;
    (b) the loop-splitting equation
        `∫ (-C_F Tr(B₁UB₂U) - ½ (Tr(B₁U) Tr(B₂U) - (1/N) Tr(B₁UB₂U))
            + (β/(4N)) (Tr(B₂UB₁A†) - Tr(B₁UAUB₂U) + (1/N) Tr(B₁UB₂U)(Tr(AU) - Tr(A†U†))))
            e^{(β/N) Re Tr(AU)} dU = 0`;
    (c) the `N = 2` instance with explicit constants `3/4`, `1/2`, `β/8`, `β/2`. -/
def Stmt_SUNDoubleTraversalLoopSplitting : Prop :=
  ChatterjeeRecursion.Stmt_SUNGellMannFierz ∧
  (∀ N : ℕ, LoopEquations.quadraticCasimir N = ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) ∧
  -- (a) matrix Fierz identity
  (∀ N : ℕ, 2 ≤ N → ∀ M : Matrix (Fin N) (Fin N) ℂ,
    ∑ a : GellMannIndex N, gellMann N a * M * gellMann N a =
      (-(1 / 2 : ℂ)) • (Matrix.trace M • (1 : Matrix (Fin N) (Fin N) ℂ) -
        (1 / (N : ℂ)) • M)) ∧
  -- (b) double-traversal loop-splitting equation
  (∀ N : ℕ, 2 ≤ N → ∀ (β : ℝ) (A B₁ B₂ : Matrix (Fin N) (Fin N) ℂ),
    ∫ U : SUN N,
      (-((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1) -
        (1 / 2 : ℂ) * (Matrix.trace (B₁ * U.1) * Matrix.trace (B₂ * U.1) -
          (1 / (N : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1)) +
        ((β / (4 * N) : ℝ) : ℂ) *
          (Matrix.trace (B₂ * U.1 * B₁ * star A) - Matrix.trace (B₁ * U.1 * A * U.1 * B₂ * U.1) +
            (1 / (N : ℂ)) * Matrix.trace (B₁ * U.1 * B₂ * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / N) * (Matrix.trace (A * U.1)).re) : ℂ)
      ∂(SUNHaar.sunHaarMeasure N) = 0) ∧
  -- (c) `N = 2` instance
  (∀ (β : ℝ) (A B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ),
    ∫ U : SUN 2,
      (-(3 / 4 : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1) -
        (1 / 2 : ℂ) * (Matrix.trace (B₁ * U.1) * Matrix.trace (B₂ * U.1) -
          (1 / 2 : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1)) +
        ((β / 8 : ℝ) : ℂ) *
          (Matrix.trace (B₂ * U.1 * B₁ * star A) - Matrix.trace (B₁ * U.1 * A * U.1 * B₂ * U.1) +
            (1 / 2 : ℂ) * Matrix.trace (B₁ * U.1 * B₂ * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / 2) * (Matrix.trace (A * U.1)).re) : ℂ)
      ∂(SUNHaar.sunHaarMeasure 2) = 0)

theorem sun_double_traversal_loop_splitting_stmt : Stmt_SUNDoubleTraversalLoopSplitting := by
  refine ⟨sun_gellMann_fierz, fun N => rfl, fun N _ M => gellMann_sandwich M,
    fun N hN β A B₁ B₂ => sun_double_traversal_loop_splitting (by omega) β A B₁ B₂, ?_⟩
  intro β A B₁ B₂
  have h := sun_double_traversal_loop_splitting (N := 2) (by norm_num) β A B₁ B₂
  simpa only [funext (double_integrand_two β A B₁ B₂)] using h

end YangMillsMassGap.Research.SUNMultiLinkMM
