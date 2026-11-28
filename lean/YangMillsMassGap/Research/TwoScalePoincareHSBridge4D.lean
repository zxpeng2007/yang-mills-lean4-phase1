import YangMillsMassGap.Defs
import YangMillsMassGap.Research.UnconditionalHelfferSjostrand4D
import YangMillsMassGap.Research.ChromaticDecimationTwoScaleLSI4D
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# `[Two-Scale Step]` Two-Scale Conditional Variance / Poincaré Decomposition, Witten–Helffer–Sjöstrand Block Schur Complement & Concrete 4D `boxWilsonMeasure` Bridge to `YM-W806`

This module formalizes the two-scale variance / Poincaré and Witten–Helffer–Sjöstrand block
Schur-complement bridge for finite-volume 4D `SU(N)` Wilson lattice gauge theory (`open SymmetricBox Λ`,
free boundary conditions) and the 1D `[0, π]` Weyl radial fiber:

1. **Abstract Two-Scale Conditional Variance / Poincaré Decomposition**:
   - `var_law_of_total_variance`: exact Law of Total Variance for any probability measure `μ` on
     `X × Y` disintegrating into marginal `μ_X` and conditional probability family `κ : X → Measure Y`.
   - `cross_grad_coupling_of_sqrt_bound` & `cross_grad_coupling_of_cov_bound`: explicit Young /
     Cauchy–Schwarz derivation of the two-scale cross-gradient bound
     `Γ_X (E_κ f) x ≤ C_X * E_κ(Γ_X f) x + C_Y * E_κ(Γ_Y f) x` from square-root gradient/covariance
     coupling.
   - `two_scale_conditional_poincare_decomposition`: global Poincaré inequality with exact
     closed-form effective spectral gap
     `twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y = min (lam_fluct / (1 + (lam_fluct / lam_coarse) * C_Y)) (lam_coarse / C_X) > 0`.

2. **Witten–Helffer–Sjöstrand `2 × 2` Block Schur Complement Coercivity**:
   - `block_hs_schur_complement_poincare`: for any real inner-product block quadratic form
     `Q(u_c, u_f) = ⟨u_c, H_cc u_c⟩ + 2 ⟨u_c, H_cf u_f⟩ + ⟨u_f, H_ff u_f⟩` with
     `H_cc ≥ lam_c`, `H_ff ≥ lam_f`, `|⟨u_c, H_cf u_f⟩| ≤ M ‖u_c‖ ‖u_f‖`, and `M² < lam_c * lam_f`,
     proves exact coarse Schur-complement coercivity `(lam_c - M² / lam_f) ‖u_c‖² ≤ Q(u_c, u_f)`,
     exact joint coercivity `schurMinEig lam_c lam_f M * (‖u_c‖² + ‖u_f‖²) ≤ Q(u_c, u_f)`, and the
     elementary rational lower bound `((lam_c * lam_f - M²) / (lam_c + lam_f)) * (‖u_c‖² + ‖u_f‖²) ≤ Q`.
   - `schur_feedback_antitone_and_large_beta_decoupling`: proves monotonicity in `lam_f` and that
     when `lam_f = c_f * β → ∞`, the Schur-complement feedback penalty `M² / lam_f = O(M² / β) → 0`
     while `schurMinEig lam_c (c_f * β) M → lam_c`.
   - `var_le_schur_inv_grad` (and finite-dimensional Euclidean specialization
     `var_le_schur_inv_grad_euclidean`): connects block-Hessian coercivity directly to the
     Helffer–Sjöstrand variance bound `Var(f) ≤ (schurMinEig lam_c lam_f M)⁻¹ * E[Γ(f)]`.

3. **Concrete 4D `boxWilsonMeasure N β Λ` Chromatic Total-Variance, Zero-Loss Tensorization & `YM-W806` Bridge**:
   - `boxWilsonVar_chromatic_law_of_total_variance`: exact Law of Total Variance for
     `ZegarlinskiDobrushinLSI.boxWilsonVar N β Λ F` (all `β ≥ 0`, all `N`, all `open SymmetricBox Λ`).
   - `prod_fiber_poincare_tensorize` & `chromaticFluctKernel_prod_poincare`: exact zero-loss
     (`(|Λ|, N)`-uniform) tensorization of heterogeneous single-link fiber Poincaré inequalities
     across `Measure.pi (fun e => singleLinkFiberMeasure N β (coarseStapleSum N Λ c U_c e))`.
   - `boxWilson_two_scale_chromatic_poincare`: concrete 4D `boxWilsonMeasure N β Λ` global Poincaré
     inequality with explicit gap `twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y > 0`
     (`(|Λ|, N)`-uniform iff `lam_coarse`, `lam_fluct`, `(C_X, C_Y)` are `(|Λ|, N)`-uniform).
   - `su2_poincare_vs_lsi_antipodal_bypass_bridge`: combines `su2_radial_global_poincare_linear_beta`
     (gap `≥ κ / 256` across all `[0, π]` for all `κ ≥ 1`) with `su2_radial_global_lsi_antipodal_ceiling`
     (global LSI capped `≤ 10^9 = O(1)` for all `κ ≥ 12`) and `YM-W806`'s
     `unconditional_helffer_sjostrand_decay_4d` (all-`β ≥ 0` Langevin core density + `0 ≤ β < N² / 48`
     volume-uniform 4D HS Poincaré & exponential covariance decay).

4. **Concrete Non-Vacuity Witnesses (`N = 2`, `L = 2`, `β = 10`, `κ = 30`)** + Master Statement
   `Stmt_TwoScalePoincareHSBridge4D : Prop` (strictly universe-0).

## Boundary Conditions, Regimes & Uniformity Scope
- Lattice geometry: `open SymmetricBox Λ` (free boundary conditions); 1D `[0, π]` Weyl radial fiber.
- Coupling regimes:
  - All `β ≥ 0`: chromatic product factorization, Law of Total Variance, zero-loss product fiber
    Poincaré tensorization, and `Range(-wilsonLangevinOp)` core density.
  - Large `β` (`κ ≥ 1` for global `Θ(β)` `SU(2)` radial Poincaré `≥ κ / 256`; `κ ≥ 12` for `O(1)`
    global radial LSI ceiling `≤ 10^9`).
  - Strong coupling `0 ≤ β < N² / 48`: unconditional `|Λ|`-uniform 4D Wilson Poincaré gap
    `(N / 4 - 12 * β / N)` and weighted Helffer–Sjöstrand exponential covariance decay (`YM-W806`).
- Volume / rank uniformity: product fiber Poincaré tensorization has zero loss in `|fluctLinks Λ c|`
  and `N`; global two-scale Poincaré gap is `(|Λ|, N)`-uniform whenever the coarse gap `lam_coarse`,
  fiber gap `lam_fluct`, and cross-coupling constants `(C_X, C_Y)` are `(|Λ|, N)`-uniform.
-/

open MeasureTheory Filter Topology BigOperators
open YangMillsMassGap
open YangMillsMassGap.Research
open YangMillsMassGap.Research.ChromaticDecimationTwoScaleLSI4D
open YangMillsMassGap.Research.UnconditionalHelfferSjostrand4D
open YangMillsMassGap.Research.ChatterjeeRecursion

noncomputable section

namespace YangMillsMassGap.Research.TwoScalePoincareHSBridge4D

/-! ## Part 1: Abstract Two-Scale Conditional Variance / Poincaré Decomposition -/

/-- Variance of a real observable `f : Ω → ℝ` under a probability measure `μ`. -/
def probVar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ

lemma probVar_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    0 ≤ probVar μ f :=
  integral_nonneg fun _ => sq_nonneg _

lemma probVar_eq_sub_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    probVar μ f = (∫ ω, (f ω) ^ 2 ∂μ) - (∫ ω, f ω ∂μ) ^ 2 :=
  SUNHaarPoincareTensor.variance_eq_sub_sq hf1 hf2

lemma probVar_boxWilsonMeasure_eq (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F : FiniteBoxConfig N Λ → ℝ) :
    probVar (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) F =
      ZegarlinskiDobrushinLSI.boxWilsonVar N β Λ F :=
  rfl

lemma probVar_sunFiber_eq (N : ℕ) (μ : Measure (SUN N)) (f : SUN N → ℝ) :
    probVar μ f = sunFiberVariance N μ f :=
  rfl

/-- **Exact Law of Total Variance (`var_law_of_total_variance`)**:
    For any probability measure `μ` on `X × Y` disintegrating into marginal `μ_X` and conditional
    probability family `κ : X → Measure Y`,
    `Var_μ(f) = ∫ x, Var_{κ x}(f x ·) ∂μ_X + Var_{μ_X}(x ↦ ∫ y, f (x, y) ∂(κ x))`. -/
theorem var_law_of_total_variance {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (μ_X : Measure X) [IsProbabilityMeasure μ_X]
    (κ : X → Measure Y) [∀ x, IsProbabilityMeasure (κ x)]
    (f : X × Y → ℝ)
    (hdisint_f : ∫ p, f p ∂μ = ∫ x, (∫ y, f (x, y) ∂(κ x)) ∂μ_X)
    (hdisint_f2 : ∫ p, (f p) ^ 2 ∂μ = ∫ x, (∫ y, (f (x, y)) ^ 2 ∂(κ x)) ∂μ_X)
    (hf_int : Integrable f μ)
    (hf2_int : Integrable (fun p => (f p) ^ 2) μ)
    (hf_fib : ∀ x, Integrable (fun y => f (x, y)) (κ x))
    (hf2_fib : ∀ x, Integrable (fun y => (f (x, y)) ^ 2) (κ x))
    (hEf_int : Integrable (fun x => ∫ y, f (x, y) ∂(κ x)) μ_X)
    (hEf2_int : Integrable (fun x => (∫ y, f (x, y) ∂(κ x)) ^ 2) μ_X)
    (hE_f2_int : Integrable (fun x => ∫ y, (f (x, y)) ^ 2 ∂(κ x)) μ_X) :
    probVar μ f =
      (∫ x, probVar (κ x) (fun y => f (x, y)) ∂μ_X) +
      probVar μ_X (fun x => ∫ y, f (x, y) ∂(κ x)) := by
  rw [probVar_eq_sub_sq μ hf_int hf2_int,
    probVar_eq_sub_sq μ_X hEf_int hEf2_int]
  have hfib_eq : (fun x : X => probVar (κ x) (fun y => f (x, y))) =
      fun x => (∫ y, (f (x, y)) ^ 2 ∂(κ x)) - (∫ y, f (x, y) ∂(κ x)) ^ 2 :=
    funext fun x => probVar_eq_sub_sq (κ x) (hf_fib x) (hf2_fib x)
  rw [hfib_eq, integral_sub hE_f2_int hEf2_int, hdisint_f, hdisint_f2]
  ring

/-- Closed-form effective two-scale Poincaré spectral gap constant:
    `λ_eff = min (lam_fluct / (1 + (lam_fluct / lam_coarse) * C_Y)) (lam_coarse / C_X)`. -/
def twoScaleEffPoincareConst (lam_coarse lam_fluct C_X C_Y : ℝ) : ℝ :=
  min (lam_fluct / (1 + (lam_fluct / lam_coarse) * C_Y)) (lam_coarse / C_X)

lemma twoScaleEffPoincareConst_pos {lam_coarse lam_fluct C_X C_Y : ℝ}
    (hlamc : 0 < lam_coarse) (hlamf : 0 < lam_fluct) (hCX : 0 < C_X) (hCY : 0 ≤ C_Y) :
    0 < twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y := by
  unfold twoScaleEffPoincareConst
  refine lt_min ?_ (div_pos hlamc hCX)
  refine div_pos hlamf ?_
  have hterm : 0 ≤ (lam_fluct / lam_coarse) * C_Y := mul_nonneg (div_pos hlamf hlamc).le hCY
  linarith

lemma twoScaleEffPoincareConst_le_coarse {lam_coarse lam_fluct C_X C_Y : ℝ} :
    twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y ≤ lam_coarse / C_X :=
  min_le_right _ _

lemma twoScaleEffPoincareConst_le_fluct {lam_coarse lam_fluct C_X C_Y : ℝ}
    (hlamc : 0 < lam_coarse) (hlamf : 0 < lam_fluct) (hCY : 0 ≤ C_Y) :
    twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y ≤ lam_fluct := by
  refine (min_le_left _ _).trans ?_
  have hden : 1 ≤ 1 + (lam_fluct / lam_coarse) * C_Y := by
    have hterm : 0 ≤ (lam_fluct / lam_coarse) * C_Y := mul_nonneg (div_pos hlamf hlamc).le hCY
    linarith
  exact div_le_self hlamf.le hden

lemma twoScaleEffPoincareConst_id {lam_gap : ℝ} :
    twoScaleEffPoincareConst lam_gap lam_gap 1 0 = lam_gap := by
  unfold twoScaleEffPoincareConst
  simp [min_self]

lemma inv_twoScaleEffPoincareConst_ge_coarse {lam_coarse lam_fluct C_X C_Y : ℝ}
    (hlamc : 0 < lam_coarse) (hlamf : 0 < lam_fluct) (hCX : 0 < C_X) (hCY : 0 ≤ C_Y) :
    C_X / lam_coarse ≤ (twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y)⁻¹ := by
  have hpos := twoScaleEffPoincareConst_pos hlamc hlamf hCX hCY
  have hle : twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y ≤ lam_coarse / C_X :=
    min_le_right _ _
  have hinv := (inv_le_inv₀ (div_pos hlamc hCX) hpos).mpr hle
  rwa [inv_div] at hinv

lemma inv_twoScaleEffPoincareConst_ge_fluct {lam_coarse lam_fluct C_X C_Y : ℝ}
    (hlamc : 0 < lam_coarse) (hlamf : 0 < lam_fluct) (hCX : 0 < C_X) (hCY : 0 ≤ C_Y) :
    lam_fluct⁻¹ + C_Y / lam_coarse ≤ (twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y)⁻¹ := by
  have hpos := twoScaleEffPoincareConst_pos hlamc hlamf hCX hCY
  have hden_pos : 0 < 1 + (lam_fluct / lam_coarse) * C_Y := by
    have : 0 ≤ (lam_fluct / lam_coarse) * C_Y := mul_nonneg (div_pos hlamf hlamc).le hCY
    linarith
  have hle : twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y ≤
      lam_fluct / (1 + (lam_fluct / lam_coarse) * C_Y) :=
    min_le_left _ _
  have hinv := (inv_le_inv₀ (div_pos hlamf hden_pos) hpos).mpr hle
  have hrew : (lam_fluct / (1 + (lam_fluct / lam_coarse) * C_Y))⁻¹ = lam_fluct⁻¹ + C_Y / lam_coarse := by
    field_simp [hlamf.ne', hlamc.ne']
  rwa [hrew] at hinv

/-- Elementary Young inequality `(u + v)² ≤ (1 + ε) u² + (1 + ε⁻¹) v²` for all `ε > 0`. -/
lemma sq_add_le_young {u v ε : ℝ} (hε : 0 < ε) :
    (u + v) ^ 2 ≤ (1 + ε) * u ^ 2 + (1 + ε⁻¹) * v ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt ε * u - (Real.sqrt ε)⁻¹ * v) ^ 2 := sq_nonneg _
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hmul : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
  have hsq1 : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
  have hsq2 : ((Real.sqrt ε)⁻¹) ^ 2 = ε⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hε.le]
  have hexp : (Real.sqrt ε * u - (Real.sqrt ε)⁻¹ * v) ^ 2 =
      ε * u ^ 2 - 2 * u * v + ε⁻¹ * v ^ 2 := by
    calc (Real.sqrt ε * u - (Real.sqrt ε)⁻¹ * v) ^ 2
        = (Real.sqrt ε) ^ 2 * u ^ 2 - 2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * (u * v) +
            ((Real.sqrt ε)⁻¹) ^ 2 * v ^ 2 := by ring
      _ = ε * u ^ 2 - 2 * u * v + ε⁻¹ * v ^ 2 := by rw [hsq1, hmul, hsq2]; ring
  nlinarith

/-- Derivation of the linear two-scale cross-gradient bound from a square-root gradient bound
    via Young's inequality. -/
lemma cross_grad_coupling_of_sqrt_bound {g e_X e_Y a b ε : ℝ}
    (heX : 0 ≤ e_X) (heY : 0 ≤ e_Y) (hε : 0 < ε)
    (hsqrt : g ≤ (a * Real.sqrt e_X + b * Real.sqrt e_Y) ^ 2) :
    g ≤ ((1 + ε) * a ^ 2) * e_X + ((1 + ε⁻¹) * b ^ 2) * e_Y := by
  have hy := sq_add_le_young (u := a * Real.sqrt e_X) (v := b * Real.sqrt e_Y) hε
  have h1 : (a * Real.sqrt e_X) ^ 2 = a ^ 2 * e_X := by
    rw [mul_pow, Real.sq_sqrt heX]
  have h2 : (b * Real.sqrt e_Y) ^ 2 = b ^ 2 * e_Y := by
    rw [mul_pow, Real.sq_sqrt heY]
  rw [h1, h2] at hy
  linarith

/-- Derivation of the linear two-scale cross-gradient bound from a conditional-expectation
    gradient/covariance bound `Γ_X (E_κ f) x ≤ (√(E_κ(Γ_X f) x) + M_cf √(Var_{κ x}(f)))²`
    combined with the fiber Poincaré inequality `Var_{κ x}(f) ≤ lam_fluct⁻¹ E_κ(Γ_Y f) x`. -/
lemma cross_grad_coupling_of_cov_bound {g e_X e_Y var_fib M_cf lam_fluct ε : ℝ}
    (heX : 0 ≤ e_X) (hvar : 0 ≤ var_fib) (hε : 0 < ε)
    (hfib_poinc : var_fib ≤ lam_fluct⁻¹ * e_Y)
    (hcov : g ≤ (Real.sqrt e_X + M_cf * Real.sqrt var_fib) ^ 2) :
    g ≤ (1 + ε) * e_X + ((1 + ε⁻¹) * M_cf ^ 2 / lam_fluct) * e_Y := by
  have hy := sq_add_le_young (u := Real.sqrt e_X) (v := M_cf * Real.sqrt var_fib) hε
  have h1 : (Real.sqrt e_X) ^ 2 = e_X := Real.sq_sqrt heX
  have h2 : (M_cf * Real.sqrt var_fib) ^ 2 = M_cf ^ 2 * var_fib := by
    rw [mul_pow, Real.sq_sqrt hvar]
  rw [h1, h2] at hy
  have h3 : (1 + ε⁻¹) * (M_cf ^ 2 * var_fib) ≤ ((1 + ε⁻¹) * M_cf ^ 2 / lam_fluct) * e_Y := by
    have hcoeff : 0 ≤ (1 + ε⁻¹) * M_cf ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hfib_poinc hcoeff
    have hrew1 : (1 + ε⁻¹) * (M_cf ^ 2 * var_fib) = (1 + ε⁻¹) * M_cf ^ 2 * var_fib := by ring
    have hrew2 : (1 + ε⁻¹) * M_cf ^ 2 * (lam_fluct⁻¹ * e_Y) =
        ((1 + ε⁻¹) * M_cf ^ 2 / lam_fluct) * e_Y := by
      rw [div_eq_mul_inv]; ring
    linarith
  linarith

/-- **Abstract Two-Scale Conditional Poincaré Decomposition
    (`two_scale_conditional_poincare_decomposition`)**:
    If `μ` on `X × Y` disintegrates into marginal `μ_X` and conditional probability family `κ x`,
    every fiber `κ x` satisfies `Poincare(lam_fluct)` (`lam_fluct > 0`), the coarse marginal `μ_X`
    satisfies `Poincare(lam_coarse)` (`lam_coarse > 0`), and the cross-gradient bound
    `Γ_X_coarse (E_κ f) x ≤ C_X * E_κ(Γ_X f) x + C_Y * E_κ(Γ_Y f) x` holds, then `μ` satisfies
    global `Poincare(λ_eff)` with explicit closed-form spectral gap
    `λ_eff = twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y > 0`. -/
theorem two_scale_conditional_poincare_decomposition
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (μ_X : Measure X) [IsProbabilityMeasure μ_X]
    (κ : X → Measure Y) [∀ x, IsProbabilityMeasure (κ x)]
    (Γ_X Γ_Y : (X × Y → ℝ) → X × Y → ℝ)
    (Γ_X_coarse : (X → ℝ) → X → ℝ)
    {lam_coarse lam_fluct C_X C_Y : ℝ}
    (hlamc : 0 < lam_coarse) (hlamf : 0 < lam_fluct) (hCX : 0 < C_X) (hCY : 0 ≤ C_Y)
    (f : X × Y → ℝ)
    (hdisint_f : ∫ p, f p ∂μ = ∫ x, (∫ y, f (x, y) ∂(κ x)) ∂μ_X)
    (hdisint_f2 : ∫ p, (f p) ^ 2 ∂μ = ∫ x, (∫ y, (f (x, y)) ^ 2 ∂(κ x)) ∂μ_X)
    (hdisint_GX : ∫ p, Γ_X f p ∂μ = ∫ x, (∫ y, Γ_X f (x, y) ∂(κ x)) ∂μ_X)
    (hdisint_GY : ∫ p, Γ_Y f p ∂μ = ∫ x, (∫ y, Γ_Y f (x, y) ∂(κ x)) ∂μ_X)
    (hGX_nn : ∀ p, 0 ≤ Γ_X f p)
    (hGY_nn : ∀ p, 0 ≤ Γ_Y f p)
    (hf_int : Integrable f μ)
    (hf2_int : Integrable (fun p => (f p) ^ 2) μ)
    (hGX_int : Integrable (Γ_X f) μ)
    (hGY_int : Integrable (Γ_Y f) μ)
    (hf_fib : ∀ x, Integrable (fun y => f (x, y)) (κ x))
    (hf2_fib : ∀ x, Integrable (fun y => (f (x, y)) ^ 2) (κ x))
    (hEf_int : Integrable (fun x => ∫ y, f (x, y) ∂(κ x)) μ_X)
    (hEf2_int : Integrable (fun x => (∫ y, f (x, y) ∂(κ x)) ^ 2) μ_X)
    (hE_f2_int : Integrable (fun x => ∫ y, (f (x, y)) ^ 2 ∂(κ x)) μ_X)
    (hEGX_int : Integrable (fun x => ∫ y, Γ_X f (x, y) ∂(κ x)) μ_X)
    (hEGY_int : Integrable (fun x => ∫ y, Γ_Y f (x, y) ∂(κ x)) μ_X)
    (hGX_coarse_int : Integrable (fun x => Γ_X_coarse (fun x' => ∫ y, f (x', y) ∂(κ x')) x) μ_X)
    (hfib_poinc : ∀ x, probVar (κ x) (fun y => f (x, y)) ≤
      lam_fluct⁻¹ * ∫ y, Γ_Y f (x, y) ∂(κ x))
    (hcoarse_poinc : probVar μ_X (fun x => ∫ y, f (x, y) ∂(κ x)) ≤
      lam_coarse⁻¹ * ∫ x, Γ_X_coarse (fun x' => ∫ y, f (x', y) ∂(κ x')) x ∂μ_X)
    (hgrad_coupling : ∀ x,
      Γ_X_coarse (fun x' => ∫ y, f (x', y) ∂(κ x')) x ≤
        C_X * (∫ y, Γ_X f (x, y) ∂(κ x)) + C_Y * (∫ y, Γ_Y f (x, y) ∂(κ x))) :
    probVar μ f ≤
      (twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y)⁻¹ *
        ∫ p, (Γ_X f p + Γ_Y f p) ∂μ := by
  have htot := var_law_of_total_variance μ μ_X κ f hdisint_f hdisint_f2
    hf_int hf2_int hf_fib hf2_fib hEf_int hEf2_int hE_f2_int
  have hvar_fib_int : Integrable (fun x => probVar (κ x) (fun y => f (x, y))) μ_X := by
    have hfun : (fun x : X => probVar (κ x) (fun y => f (x, y))) =
        fun x => (∫ y, (f (x, y)) ^ 2 ∂(κ x)) - (∫ y, f (x, y) ∂(κ x)) ^ 2 :=
      funext fun x => probVar_eq_sub_sq (κ x) (hf_fib x) (hf2_fib x)
    rw [hfun]
    exact hE_f2_int.sub hEf2_int
  have hfib_int_le :
      ∫ x, probVar (κ x) (fun y => f (x, y)) ∂μ_X ≤
        lam_fluct⁻¹ * ∫ p, Γ_Y f p ∂μ := by
    calc ∫ x, probVar (κ x) (fun y => f (x, y)) ∂μ_X
        ≤ ∫ x, lam_fluct⁻¹ * (∫ y, Γ_Y f (x, y) ∂(κ x)) ∂μ_X :=
          integral_mono hvar_fib_int (hEGY_int.const_mul _) hfib_poinc
      _ = lam_fluct⁻¹ * ∫ x, (∫ y, Γ_Y f (x, y) ∂(κ x)) ∂μ_X := integral_const_mul _ _
      _ = lam_fluct⁻¹ * ∫ p, Γ_Y f p ∂μ := by rw [← hdisint_GY]
  have hcoarse_int_le :
      probVar μ_X (fun x => ∫ y, f (x, y) ∂(κ x)) ≤
        (C_X / lam_coarse) * (∫ p, Γ_X f p ∂μ) + (C_Y / lam_coarse) * (∫ p, Γ_Y f p ∂μ) := by
    have hstep : ∫ x, Γ_X_coarse (fun x' => ∫ y, f (x', y) ∂(κ x')) x ∂μ_X ≤
        C_X * (∫ p, Γ_X f p ∂μ) + C_Y * (∫ p, Γ_Y f p ∂μ) := by
      calc ∫ x, Γ_X_coarse (fun x' => ∫ y, f (x', y) ∂(κ x')) x ∂μ_X
          ≤ ∫ x, (C_X * (∫ y, Γ_X f (x, y) ∂(κ x)) + C_Y * (∫ y, Γ_Y f (x, y) ∂(κ x))) ∂μ_X :=
            integral_mono hGX_coarse_int ((hEGX_int.const_mul _).add (hEGY_int.const_mul _))
              hgrad_coupling
        _ = C_X * (∫ x, (∫ y, Γ_X f (x, y) ∂(κ x)) ∂μ_X) +
            C_Y * (∫ x, (∫ y, Γ_Y f (x, y) ∂(κ x)) ∂μ_X) := by
          rw [integral_add (hEGX_int.const_mul _) (hEGY_int.const_mul _),
            integral_const_mul, integral_const_mul]
        _ = C_X * (∫ p, Γ_X f p ∂μ) + C_Y * (∫ p, Γ_Y f p ∂μ) := by
          rw [← hdisint_GX, ← hdisint_GY]
    have hmul := mul_le_mul_of_nonneg_left hstep (inv_pos.mpr hlamc).le
    have hrew : lam_coarse⁻¹ * (C_X * (∫ p, Γ_X f p ∂μ) + C_Y * (∫ p, Γ_Y f p ∂μ)) =
        (C_X / lam_coarse) * (∫ p, Γ_X f p ∂μ) + (C_Y / lam_coarse) * (∫ p, Γ_Y f p ∂μ) := by
      simp only [div_eq_mul_inv]; ring
    linarith
  have hIX_nn : 0 ≤ ∫ p, Γ_X f p ∂μ := integral_nonneg hGX_nn
  have hIY_nn : 0 ≤ ∫ p, Γ_Y f p ∂μ := integral_nonneg hGY_nn
  have hinv_X := inv_twoScaleEffPoincareConst_ge_coarse hlamc hlamf hCX hCY
  have hinv_Y := inv_twoScaleEffPoincareConst_ge_fluct hlamc hlamf hCX hCY
  have hsum_int : ∫ p, (Γ_X f p + Γ_Y f p) ∂μ = (∫ p, Γ_X f p ∂μ) + (∫ p, Γ_Y f p ∂μ) :=
    integral_add hGX_int hGY_int
  rw [htot, hsum_int]
  have h1 : (C_X / lam_coarse) * (∫ p, Γ_X f p ∂μ) ≤
      (twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y)⁻¹ * (∫ p, Γ_X f p ∂μ) :=
    mul_le_mul_of_nonneg_right hinv_X hIX_nn
  have h2 : (lam_fluct⁻¹ + C_Y / lam_coarse) * (∫ p, Γ_Y f p ∂μ) ≤
      (twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y)⁻¹ * (∫ p, Γ_Y f p ∂μ) :=
    mul_le_mul_of_nonneg_right hinv_Y hIY_nn
  linarith

/-! ## Part 2: Witten–Helffer–Sjöstrand `2 × 2` Block Schur Complement Coercivity -/

/-- Exact smallest eigenvalue of the `2 × 2` symmetric block lower-bound matrix
    `[[lam_c, -M], [-M, lam_f]]`:
    `schurMinEig lam_c lam_f M = ((lam_c + lam_f) - √((lam_c - lam_f)² + 4 M²)) / 2`. -/
noncomputable def schurMinEig (lam_c lam_f M : ℝ) : ℝ :=
  ((lam_c + lam_f) - Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2)) / 2

lemma schurMinEig_pos {lam_c lam_f M : ℝ}
    (hlamc : 0 < lam_c) (hlamf : 0 < lam_f) (hdet : M ^ 2 < lam_c * lam_f) :
    0 < schurMinEig lam_c lam_f M := by
  unfold schurMinEig
  have hsq : (lam_c - lam_f) ^ 2 + 4 * M ^ 2 < (lam_c + lam_f) ^ 2 := by nlinarith
  have hrt : Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2) < lam_c + lam_f := by
    calc Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2)
        < Real.sqrt ((lam_c + lam_f) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = lam_c + lam_f := Real.sqrt_sq (by linarith)
  linarith

lemma schurMinEig_le_left {lam_c lam_f M : ℝ} :
    schurMinEig lam_c lam_f M ≤ lam_c := by
  unfold schurMinEig
  have hsq : (lam_f - lam_c) ^ 2 ≤ (lam_c - lam_f) ^ 2 + 4 * M ^ 2 := by nlinarith [sq_nonneg M]
  have hrt : lam_f - lam_c ≤ Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2) := by
    calc lam_f - lam_c ≤ |lam_f - lam_c| := le_abs_self _
      _ = Real.sqrt ((lam_f - lam_c) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2) := Real.sqrt_le_sqrt hsq
  linarith

lemma schurMinEig_le_right {lam_c lam_f M : ℝ} :
    schurMinEig lam_c lam_f M ≤ lam_f := by
  unfold schurMinEig
  have hsq : (lam_c - lam_f) ^ 2 ≤ (lam_c - lam_f) ^ 2 + 4 * M ^ 2 := by nlinarith [sq_nonneg M]
  have hrt : lam_c - lam_f ≤ Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2) := by
    calc lam_c - lam_f ≤ |lam_c - lam_f| := le_abs_self _
      _ = Real.sqrt ((lam_c - lam_f) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2) := Real.sqrt_le_sqrt hsq
  linarith

lemma schurMinEig_char_eq (lam_c lam_f M : ℝ) :
    (lam_c - schurMinEig lam_c lam_f M) * (lam_f - schurMinEig lam_c lam_f M) = M ^ 2 := by
  unfold schurMinEig
  set s := Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2)
  have hs2 : s ^ 2 = (lam_c - lam_f) ^ 2 + 4 * M ^ 2 := Real.sq_sqrt (by positivity)
  have hpoly : (lam_c - ((lam_c + lam_f) - s) / 2) * (lam_f - ((lam_c + lam_f) - s) / 2) =
      (s ^ 2 - (lam_c - lam_f) ^ 2) / 4 := by ring
  rw [hpoly, hs2]
  ring

lemma schurMinEig_ge_rational {lam_c lam_f M : ℝ}
    (hlamc : 0 < lam_c) (hlamf : 0 < lam_f) (hdet : M ^ 2 ≤ lam_c * lam_f) :
    (lam_c * lam_f - M ^ 2) / (lam_c + lam_f) ≤ schurMinEig lam_c lam_f M := by
  unfold schurMinEig
  set s := Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le : s ≤ lam_c + lam_f := by
    calc s = Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2) := rfl
      _ ≤ Real.sqrt ((lam_c + lam_f) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = lam_c + lam_f := Real.sqrt_sq (by linarith)
  have hs2 : s ^ 2 = (lam_c - lam_f) ^ 2 + 4 * M ^ 2 := Real.sq_sqrt (by positivity)
  have hsum_pos : 0 < lam_c + lam_f := by linarith
  have hden_pos : 0 < (lam_c + lam_f) + s := by linarith
  have hrat : ((lam_c + lam_f) - s) / 2 = 2 * (lam_c * lam_f - M ^ 2) / ((lam_c + lam_f) + s) := by
    rw [div_eq_div_iff (by norm_num) hden_pos.ne']
    nlinarith
  rw [hrat]
  have hnum_nn : 0 ≤ lam_c * lam_f - M ^ 2 := by linarith
  rw [div_le_div_iff₀ hsum_pos hden_pos]
  nlinarith

/-- Scalar `2 × 2` block quadratic coercivity:
    exact coarse Schur-complement bound and exact minimum-eigenvalue bound. -/
lemma scalar_block_schur_coercive {lam_c lam_f M a b : ℝ}
    (hlamf : 0 < lam_f) (hM : 0 ≤ M) :
    (lam_c - M ^ 2 / lam_f) * a ^ 2 ≤ lam_c * a ^ 2 - 2 * M * a * b + lam_f * b ^ 2 ∧
    schurMinEig lam_c lam_f M * (a ^ 2 + b ^ 2) ≤ lam_c * a ^ 2 - 2 * M * a * b + lam_f * b ^ 2 := by
  constructor
  · have hcomp : lam_c * a ^ 2 - 2 * M * a * b + lam_f * b ^ 2 - (lam_c - M ^ 2 / lam_f) * a ^ 2 =
        lam_f * (b - (M / lam_f) * a) ^ 2 := by
      field_simp [hlamf.ne']
      ring
    have hnn : 0 ≤ lam_f * (b - (M / lam_f) * a) ^ 2 := mul_nonneg hlamf.le (sq_nonneg _)
    linarith
  · set α := lam_c - schurMinEig lam_c lam_f M
    set β' := lam_f - schurMinEig lam_c lam_f M
    have hα : 0 ≤ α := sub_nonneg.mpr schurMinEig_le_left
    have hβ' : 0 ≤ β' := sub_nonneg.mpr schurMinEig_le_right
    have hprod : α * β' = M ^ 2 := schurMinEig_char_eq lam_c lam_f M
    have hsq : 0 ≤ (Real.sqrt α * a - Real.sqrt β' * b) ^ 2 := sq_nonneg _
    have hcross : Real.sqrt α * Real.sqrt β' = M := by
      rw [← Real.sqrt_mul hα, hprod, Real.sqrt_sq hM]
    have hexp : (Real.sqrt α * a - Real.sqrt β' * b) ^ 2 =
        α * a ^ 2 - 2 * M * a * b + β' * b ^ 2 := by
      calc (Real.sqrt α * a - Real.sqrt β' * b) ^ 2
          = (Real.sqrt α) ^ 2 * a ^ 2 - 2 * (Real.sqrt α * Real.sqrt β') * (a * b) +
              (Real.sqrt β') ^ 2 * b ^ 2 := by ring
        _ = α * a ^ 2 - 2 * M * a * b + β' * b ^ 2 := by
          rw [Real.sq_sqrt hα, Real.sq_sqrt hβ', hcross]; ring
    have hdiff : lam_c * a ^ 2 - 2 * M * a * b + lam_f * b ^ 2 -
        schurMinEig lam_c lam_f M * (a ^ 2 + b ^ 2) =
        α * a ^ 2 - 2 * M * a * b + β' * b ^ 2 := by
      dsimp only [α, β']; ring
    linarith

/-- Real inner-product `2 × 2` block quadratic form
    `Q(u_c, u_f) = ⟨u_c, H_cc u_c⟩ + 2 ⟨u_c, H_cf u_f⟩ + ⟨u_f, H_ff u_f⟩`. -/
def blockQuadForm {E_c E_f : Type*} [SeminormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]
    [SeminormedAddCommGroup E_f] [InnerProductSpace ℝ E_f]
    (H_cc : E_c →ₗ[ℝ] E_c) (H_cf : E_f →ₗ[ℝ] E_c) (H_ff : E_f →ₗ[ℝ] E_f)
    (u_c : E_c) (u_f : E_f) : ℝ :=
  inner ℝ u_c (H_cc u_c) + 2 * inner ℝ u_c (H_cf u_f) + inner ℝ u_f (H_ff u_f)

/-- **Witten–Helffer–Sjöstrand `2 × 2` Block Schur Complement Coercivity
    (`block_hs_schur_complement_poincare`)**:
    If `H_cc ≥ lam_c`, `H_ff ≥ lam_f`, `|⟨u_c, H_cf u_f⟩| ≤ M ‖u_c‖ ‖u_f‖` with `lam_c, lam_f > 0`,
    `M ≥ 0`, and `M² < lam_c * lam_f`, then `Q(u_c, u_f)` satisfies:
    1. Exact coarse Schur-complement coercivity `(lam_c - M² / lam_f) ‖u_c‖² ≤ Q(u_c, u_f)`,
    2. Exact joint coercivity `schurMinEig lam_c lam_f M * (‖u_c‖² + ‖u_f‖²) ≤ Q(u_c, u_f)` with
       `schurMinEig lam_c lam_f M > 0`,
    3. Elementary rational bound `((lam_c * lam_f - M²) / (lam_c + lam_f)) * (‖u_c‖² + ‖u_f‖²) ≤ Q(u_c, u_f)`. -/
theorem block_hs_schur_complement_poincare
    {E_c E_f : Type*} [SeminormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]
    [SeminormedAddCommGroup E_f] [InnerProductSpace ℝ E_f]
    (H_cc : E_c →ₗ[ℝ] E_c) (H_cf : E_f →ₗ[ℝ] E_c) (H_ff : E_f →ₗ[ℝ] E_f)
    {lam_c lam_f M : ℝ} (hlamc : 0 < lam_c) (hlamf : 0 < lam_f) (hM : 0 ≤ M) (hdet : M ^ 2 < lam_c * lam_f)
    (hcc : ∀ u_c : E_c, lam_c * ‖u_c‖ ^ 2 ≤ inner ℝ u_c (H_cc u_c))
    (hff : ∀ u_f : E_f, lam_f * ‖u_f‖ ^ 2 ≤ inner ℝ u_f (H_ff u_f))
    (hcf : ∀ (u_c : E_c) (u_f : E_f), |inner ℝ u_c (H_cf u_f)| ≤ M * ‖u_c‖ * ‖u_f‖) :
    0 < schurMinEig lam_c lam_f M ∧
    ∀ (u_c : E_c) (u_f : E_f),
      (lam_c - M ^ 2 / lam_f) * ‖u_c‖ ^ 2 ≤ blockQuadForm H_cc H_cf H_ff u_c u_f ∧
      schurMinEig lam_c lam_f M * (‖u_c‖ ^ 2 + ‖u_f‖ ^ 2) ≤ blockQuadForm H_cc H_cf H_ff u_c u_f ∧
      ((lam_c * lam_f - M ^ 2) / (lam_c + lam_f)) * (‖u_c‖ ^ 2 + ‖u_f‖ ^ 2) ≤
        blockQuadForm H_cc H_cf H_ff u_c u_f := by
  refine ⟨schurMinEig_pos hlamc hlamf hdet, fun u_c u_f => ?_⟩
  have h1 := hcc u_c
  have h2 := hff u_f
  have h3 : -(M * ‖u_c‖ * ‖u_f‖) ≤ inner ℝ u_c (H_cf u_f) :=
    (abs_le.mp (hcf u_c u_f)).1
  have hquad_lb : lam_c * ‖u_c‖ ^ 2 - 2 * M * ‖u_c‖ * ‖u_f‖ + lam_f * ‖u_f‖ ^ 2 ≤
      blockQuadForm H_cc H_cf H_ff u_c u_f := by
    unfold blockQuadForm
    linarith
  have hsc := scalar_block_schur_coercive (lam_c := lam_c) (lam_f := lam_f) (M := M)
    (a := ‖u_c‖) (b := ‖u_f‖) hlamf hM
  have hrat := schurMinEig_ge_rational hlamc hlamf hdet.le
  refine ⟨hsc.1.trans hquad_lb, hsc.2.trans hquad_lb, ?_⟩
  have hnn : 0 ≤ ‖u_c‖ ^ 2 + ‖u_f‖ ^ 2 := by positivity
  exact (mul_le_mul_of_nonneg_right hrat hnn).trans (hsc.2.trans hquad_lb)

/-- **Monotonicity & Large-`β` Decoupling of the Block Schur Complement**:
    1. The Schur-complement feedback penalty `M² / lam_f` is antitone in `lam_f > 0`, and
       `schurMinEig lam_c lam_f M` is monotone nondecreasing in `lam_f`.
    2. For `lam_f > lam_c`, the gap deficit from the coarse Hessian gap is bounded explicitly by
       `lam_c - M² / (lam_f - lam_c) ≤ schurMinEig lam_c lam_f M ≤ lam_c`.
    3. When the fluctuation gap scales linearly `lam_f = c_f * β` (`c_f > 0`, `β → ∞`), the
       Schur-complement feedback penalty `M² / (c_f * β) → 0` and `schurMinEig lam_c (c_f * β) M → lam_c`. -/
theorem schur_feedback_antitone_and_large_beta_decoupling
    {lam_c M c_f : ℝ} (hcf : 0 < c_f) :
    (∀ lam1 lam2 : ℝ, 0 < lam1 → lam1 ≤ lam2 → M ^ 2 / lam2 ≤ M ^ 2 / lam1) ∧
    (∀ lam1 lam2 : ℝ, lam1 ≤ lam2 → schurMinEig lam_c lam1 M ≤ schurMinEig lam_c lam2 M) ∧
    (∀ lam_f : ℝ, lam_c < lam_f →
      lam_c - M ^ 2 / (lam_f - lam_c) ≤ schurMinEig lam_c lam_f M ∧
      schurMinEig lam_c lam_f M ≤ lam_c) ∧
    Tendsto (fun β : ℝ => M ^ 2 / (c_f * β)) atTop (𝓝 0) ∧
    Tendsto (fun β : ℝ => schurMinEig lam_c (c_f * β) M) atTop (𝓝 lam_c) := by
  have hdef : ∀ lam_f : ℝ, lam_c < lam_f →
      lam_c - M ^ 2 / (lam_f - lam_c) ≤ schurMinEig lam_c lam_f M := by
    intro lam_f hlt
    unfold schurMinEig
    set d := lam_f - lam_c
    have hd_pos : 0 < d := sub_pos.mpr hlt
    set s := Real.sqrt ((lam_c - lam_f) ^ 2 + 4 * M ^ 2)
    have hs_ge : d ≤ s := by
      calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd_pos.le).symm
        _ ≤ s := Real.sqrt_le_sqrt (by dsimp only [d]; nlinarith [sq_nonneg M])
    have hs2 : s ^ 2 = d ^ 2 + 4 * M ^ 2 := by
      dsimp only [s, d]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hden_pos : 0 < s + d := by linarith
    have hgap : lam_c - ((lam_c + lam_f) - s) / 2 = 2 * M ^ 2 / (s + d) := by
      rw [eq_div_iff hden_pos.ne']
      dsimp only [d] at hs2 ⊢
      nlinarith
    have hle : 2 * M ^ 2 / (s + d) ≤ M ^ 2 / d := by
      rw [div_le_div_iff₀ hden_pos hd_pos]
      nlinarith [sq_nonneg M]
    linarith
  refine ⟨?_, ?_, fun lam_f hlt => ⟨hdef lam_f hlt, schurMinEig_le_left⟩, ?_, ?_⟩
  · intro lam1 lam2 h1 h12
    exact div_le_div_of_nonneg_left (sq_nonneg M) h1 h12
  · intro lam1 lam2 h12
    unfold schurMinEig
    set s₁ := Real.sqrt ((lam_c - lam1) ^ 2 + 4 * M ^ 2)
    set s₂ := Real.sqrt ((lam_c - lam2) ^ 2 + 4 * M ^ 2)
    have hs1_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
    have hs2_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
    have hstep : s₂ - s₁ ≤ lam2 - lam1 := by
      by_cases hsign : s₂ ≤ s₁
      · linarith
      · push Not at hsign
        have hpos : 0 < s₂ + s₁ := by linarith
        have hs1_sq : s₁ ^ 2 = (lam_c - lam1) ^ 2 + 4 * M ^ 2 := Real.sq_sqrt (by positivity)
        have hs2_sq : s₂ ^ 2 = (lam_c - lam2) ^ 2 + 4 * M ^ 2 := Real.sq_sqrt (by positivity)
        have hdiff_sq : (s₂ - s₁) * (s₂ + s₁) = (lam2 - lam1) * (lam1 + lam2 - 2 * lam_c) := by
          nlinarith
        have hupper : lam1 + lam2 - 2 * lam_c ≤ s₂ + s₁ := by
          have ha : lam1 - lam_c ≤ s₁ := by
            calc lam1 - lam_c ≤ |lam1 - lam_c| := le_abs_self _
              _ = Real.sqrt ((lam1 - lam_c) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ s₁ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg M])
          have hb : lam2 - lam_c ≤ s₂ := by
            calc lam2 - lam_c ≤ |lam2 - lam_c| := le_abs_self _
              _ = Real.sqrt ((lam2 - lam_c) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ s₂ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg M])
          linarith
        have hmul : (s₂ - s₁) * (s₂ + s₁) ≤ (lam2 - lam1) * (s₂ + s₁) := by
          rw [hdiff_sq]
          exact mul_le_mul_of_nonneg_left hupper (sub_nonneg.mpr h12)
        exact le_of_mul_le_mul_right hmul hpos
    linarith
  · have hlin : Tendsto (fun β : ℝ => c_f * β) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hcf tendsto_id
    have hinv : Tendsto (fun β : ℝ => (c_f * β)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlin
    simpa [div_eq_mul_inv] using hinv.const_mul (M ^ 2)
  · have hlin : Tendsto (fun β : ℝ => c_f * β - lam_c) atTop atTop :=
      (Filter.Tendsto.const_mul_atTop hcf tendsto_id).atTop_add tendsto_const_nhds
    have hpen : Tendsto (fun β : ℝ => M ^ 2 / (c_f * β - lam_c)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlin).const_mul (M ^ 2)
    have hlb : Tendsto (fun β : ℝ => lam_c - M ^ 2 / (c_f * β - lam_c)) atTop (𝓝 lam_c) := by
      simpa using tendsto_const_nhds.sub hpen
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb tendsto_const_nhds ?_
      (Eventually.of_forall fun _ => schurMinEig_le_left)
    filter_upwards [Filter.eventually_gt_atTop (lam_c / c_f)] with β hβ
    have hlt : lam_c < c_f * β := by
      have := (div_lt_iff₀ hcf).mp hβ
      linarith
    exact hdef (c_f * β) hlt

/-- **Helffer–Sjöstrand Block-Hessian Variance Bound (`var_le_schur_inv_grad`)**:
    Connects block-Hessian coercivity directly to the variance bound
    `probVar μ f ≤ (schurMinEig lam_c lam_f M)⁻¹ * ∫ ω, Γ f ω ∂μ` whenever the Helffer–Sjöstrand
    gradient representation `probVar μ f = ⟨g_c, v_c⟩ + ⟨g_f, v_f⟩`, the Witten-Laplacian block
    inequality `blockQuadForm H_cc H_cf H_ff v_c v_f ≤ probVar μ f`, and the Dirichlet-energy
    identity `‖g_c‖² + ‖g_f‖² = ∫ ω, Γ f ω ∂μ` hold. -/
theorem var_le_schur_inv_grad
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E_c E_f : Type*} [SeminormedAddCommGroup E_c] [InnerProductSpace ℝ E_c]
    [SeminormedAddCommGroup E_f] [InnerProductSpace ℝ E_f]
    (H_cc : E_c →ₗ[ℝ] E_c) (H_cf : E_f →ₗ[ℝ] E_c) (H_ff : E_f →ₗ[ℝ] E_f)
    {lam_c lam_f M : ℝ} (hlamc : 0 < lam_c) (hlamf : 0 < lam_f) (hM : 0 ≤ M) (hdet : M ^ 2 < lam_c * lam_f)
    (hcc : ∀ u_c : E_c, lam_c * ‖u_c‖ ^ 2 ≤ inner ℝ u_c (H_cc u_c))
    (hff : ∀ u_f : E_f, lam_f * ‖u_f‖ ^ 2 ≤ inner ℝ u_f (H_ff u_f))
    (hcf : ∀ (u_c : E_c) (u_f : E_f), |inner ℝ u_c (H_cf u_f)| ≤ M * ‖u_c‖ * ‖u_f‖)
    (f : Ω → ℝ) (Γ : (Ω → ℝ) → Ω → ℝ)
    (g_c v_c : E_c) (g_f v_f : E_f)
    (hHS_rep : probVar μ f = inner ℝ g_c v_c + inner ℝ g_f v_f)
    (hWitten : blockQuadForm H_cc H_cf H_ff v_c v_f ≤ probVar μ f)
    (hDir : ‖g_c‖ ^ 2 + ‖g_f‖ ^ 2 = ∫ ω, Γ f ω ∂μ) :
    probVar μ f ≤ (schurMinEig lam_c lam_f M)⁻¹ * ∫ ω, Γ f ω ∂μ := by
  have hblock := block_hs_schur_complement_poincare H_cc H_cf H_ff hlamc hlamf hM hdet hcc hff hcf
  have hlam_pos : 0 < schurMinEig lam_c lam_f M := hblock.1
  have hcoerc : schurMinEig lam_c lam_f M * (‖v_c‖ ^ 2 + ‖v_f‖ ^ 2) ≤ probVar μ f :=
    (hblock.2 v_c v_f).2.1.trans hWitten
  have hV_nn : 0 ≤ probVar μ f := probVar_nonneg μ f
  by_cases hV0 : probVar μ f = 0
  · rw [hV0, ← hDir]
    exact mul_nonneg (inv_pos.mpr hlam_pos).le (by positivity)
  · have hV_pos : 0 < probVar μ f := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    have hcs_c : inner ℝ g_c v_c ≤ ‖g_c‖ * ‖v_c‖ := real_inner_le_norm g_c v_c
    have hcs_f : inner ℝ g_f v_f ≤ ‖g_f‖ * ‖v_f‖ := real_inner_le_norm g_f v_f
    have hsum_le : probVar μ f ≤ ‖g_c‖ * ‖v_c‖ + ‖g_f‖ * ‖v_f‖ := by linarith
    have hsq_le : (probVar μ f) ^ 2 ≤ (‖g_c‖ * ‖v_c‖ + ‖g_f‖ * ‖v_f‖) ^ 2 :=
      pow_le_pow_left₀ hV_nn hsum_le 2
    have hcs2 : (‖g_c‖ * ‖v_c‖ + ‖g_f‖ * ‖v_f‖) ^ 2 ≤
        (‖g_c‖ ^ 2 + ‖g_f‖ ^ 2) * (‖v_c‖ ^ 2 + ‖v_f‖ ^ 2) := by
      have hlag : (‖g_c‖ ^ 2 + ‖g_f‖ ^ 2) * (‖v_c‖ ^ 2 + ‖v_f‖ ^ 2) -
          (‖g_c‖ * ‖v_c‖ + ‖g_f‖ * ‖v_f‖) ^ 2 =
          (‖g_c‖ * ‖v_f‖ - ‖g_f‖ * ‖v_c‖) ^ 2 := by ring
      linarith [sq_nonneg (‖g_c‖ * ‖v_f‖ - ‖g_f‖ * ‖v_c‖)]
    have hvn : ‖v_c‖ ^ 2 + ‖v_f‖ ^ 2 ≤ (schurMinEig lam_c lam_f M)⁻¹ * probVar μ f := by
      rw [← div_eq_inv_mul, le_div_iff₀' hlam_pos]
      exact hcoerc
    have hchain : (probVar μ f) ^ 2 ≤
        ((schurMinEig lam_c lam_f M)⁻¹ * (‖g_c‖ ^ 2 + ‖g_f‖ ^ 2)) * probVar μ f := by
      have hmul := mul_le_mul_of_nonneg_left hvn (by positivity : 0 ≤ ‖g_c‖ ^ 2 + ‖g_f‖ ^ 2)
      have hrew : (‖g_c‖ ^ 2 + ‖g_f‖ ^ 2) * ((schurMinEig lam_c lam_f M)⁻¹ * probVar μ f) =
          ((schurMinEig lam_c lam_f M)⁻¹ * (‖g_c‖ ^ 2 + ‖g_f‖ ^ 2)) * probVar μ f := by ring
      linarith
    have hfin : probVar μ f ≤ (schurMinEig lam_c lam_f M)⁻¹ * (‖g_c‖ ^ 2 + ‖g_f‖ ^ 2) := by
      have hsq' : probVar μ f * probVar μ f ≤
          ((schurMinEig lam_c lam_f M)⁻¹ * (‖g_c‖ ^ 2 + ‖g_f‖ ^ 2)) * probVar μ f := by
        rwa [← sq]
      exact le_of_mul_le_mul_right hsq' hV_pos
    rwa [hDir] at hfin

/-- Finite-dimensional Euclidean specialization of `var_le_schur_inv_grad` for concrete real
    block matrices `(H_cc, H_cf, H_ff)` acting on `EuclideanSpace ℝ (Fin d_c)` and
    `EuclideanSpace ℝ (Fin d_f)`. -/
theorem var_le_schur_inv_grad_euclidean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d_c d_f : ℕ}
    (H_cc : EuclideanSpace ℝ (Fin d_c) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_c))
    (H_cf : EuclideanSpace ℝ (Fin d_f) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_c))
    (H_ff : EuclideanSpace ℝ (Fin d_f) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_f))
    {lam_c lam_f M : ℝ} (hlamc : 0 < lam_c) (hlamf : 0 < lam_f) (hM : 0 ≤ M) (hdet : M ^ 2 < lam_c * lam_f)
    (hcc : ∀ u_c, lam_c * ‖u_c‖ ^ 2 ≤ inner ℝ u_c (H_cc u_c))
    (hff : ∀ u_f, lam_f * ‖u_f‖ ^ 2 ≤ inner ℝ u_f (H_ff u_f))
    (hcf : ∀ u_c u_f, |inner ℝ u_c (H_cf u_f)| ≤ M * ‖u_c‖ * ‖u_f‖)
    (f : Ω → ℝ) (Γ : (Ω → ℝ) → Ω → ℝ)
    (g_c v_c : EuclideanSpace ℝ (Fin d_c)) (g_f v_f : EuclideanSpace ℝ (Fin d_f))
    (hHS_rep : probVar μ f = inner ℝ g_c v_c + inner ℝ g_f v_f)
    (hWitten : blockQuadForm H_cc H_cf H_ff v_c v_f ≤ probVar μ f)
    (hDir : ‖g_c‖ ^ 2 + ‖g_f‖ ^ 2 = ∫ ω, Γ f ω ∂μ) :
    probVar μ f ≤ (schurMinEig lam_c lam_f M)⁻¹ * ∫ ω, Γ f ω ∂μ :=
  var_le_schur_inv_grad μ H_cc H_cf H_ff hlamc hlamf hM hdet hcc hff hcf f Γ g_c v_c g_f v_f
    hHS_rep hWitten hDir

/-! ## Part 3: Concrete 4D `boxWilsonMeasure N β Λ` Chromatic Total-Variance, Zero-Loss Tensorization & `YM-W806` Bridge -/

/-- Continuity of the conditional expectation `U_c ↦ ∫ U_f, g (mergeChromaticConfig U_c U_f) ∂κ(U_c)`
    for any continuous box observable `g : FiniteBoxConfig N Λ → ℝ`. -/
lemma continuous_chromaticCondExp (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (c : Fin 4 × Bool)
    (g : FiniteBoxConfig N Λ → ℝ) (hg : Continuous g) :
    Continuous (fun U_c : CoarseConfig N Λ c =>
      ∫ U_f, g (mergeChromaticConfig U_c U_f) ∂(chromaticFluctKernel N β Λ c U_c)) := by
  have hrew : (fun U_c : CoarseConfig N Λ c =>
      ∫ U_f, g (mergeChromaticConfig U_c U_f) ∂(chromaticFluctKernel N β Λ c U_c)) =
      fun U_c => ∫ U_f, (∏ e : FluctLink Λ c,
        singleLinkFiberDensity N β (coarseStapleSum N Λ c U_c e) (U_f e)) *
        g (mergeChromaticConfig U_c U_f) ∂(fluctHaarMeasure N Λ c) :=
    funext fun U_c => integral_chromaticFluctKernel_eq_prod_density N β Λ c U_c _
  rw [hrew]
  let G : CoarseConfig N Λ c × FluctConfig N Λ c → ℝ := fun p =>
    (∏ e : FluctLink Λ c, singleLinkFiberDensity N β (coarseStapleSum N Λ c p.1 e) (p.2 e)) *
      g (mergeChromaticConfig p.1 p.2)
  have hjoint : Continuous G := by
    refine Continuous.mul (continuous_finsetProd Finset.univ fun e _ => ?_)
      (hg.comp (continuous_chromaticSplitEquiv_symm N Λ c))
    unfold singleLinkFiberDensity
    have hZ : Continuous (fun p : CoarseConfig N Λ c × FluctConfig N Λ c =>
        (singleLinkFiberZ N β (coarseStapleSum N Λ c p.1 e))⁻¹) :=
      ((continuous_singleLinkFiberZ_coarse N β Λ c e).comp continuous_fst).inv₀
        fun p => (singleLinkFiberZ_pos N β (coarseStapleSum N Λ c p.1 e)).ne'
    have hw : Continuous (fun p : CoarseConfig N Λ c × FluctConfig N Λ c =>
        singleLinkFiberWeight N β (coarseStapleSum N Λ c p.1 e) (p.2 e)) := by
      unfold singleLinkFiberWeight
      refine Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp ?_))
      exact (((continuous_coarseStapleSum N Λ c e).comp continuous_fst).mul
        (continuous_star.comp (continuous_subtype_val.comp
          ((continuous_apply e).comp continuous_snd)))).matrix_trace
    exact hZ.mul hw
  exact continuous_integral_of_jointly_continuous
    (X := CoarseConfig N Λ c) (Y := FluctConfig N Λ c) (F := G)
    (fluctHaarMeasure N Λ c) hjoint
    (fun U_c => SUNHaarPoincareTensor.integrable_of_continuous_prod
      (hjoint.comp (continuous_const.prodMk continuous_id)))

/-- **Exact 4D `boxWilsonMeasure` Chromatic Law of Total Variance
    (`boxWilsonVar_chromatic_law_of_total_variance`)**:
    For ALL `N`, ALL `β : ℝ`, ALL `open SymmetricBox Λ`, ALL 8 chromatic colors `c : Fin 4 × Bool`,
    and every continuous observable `F : FiniteBoxConfig N Λ → ℝ`, the concrete 4D Wilson variance
    `boxWilsonVar N β Λ F` splits identically into expected conditional fluctuation variance plus
    coarse-marginal variance. -/
theorem boxWilsonVar_chromatic_law_of_total_variance (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (c : Fin 4 × Bool) (F : FiniteBoxConfig N Λ → ℝ) (hF : Continuous F) :
    ZegarlinskiDobrushinLSI.boxWilsonVar N β Λ F =
      (∫ U_c : CoarseConfig N Λ c,
        probVar (chromaticFluctKernel N β Λ c U_c)
          (fun U_f => F (mergeChromaticConfig U_c U_f))
        ∂(chromaticCoarseMarginal N β Λ c)) +
      probVar (chromaticCoarseMarginal N β Λ c)
        (fun U_c => ∫ U_f : FluctConfig N Λ c,
          F (mergeChromaticConfig U_c U_f) ∂(chromaticFluctKernel N β Λ c U_c)) := by
  let μ_split := (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ).map (chromaticSplitEquiv N Λ c)
  have hprob_split : IsProbabilityMeasure μ_split :=
    ⟨by
      dsimp only [μ_split]
      rw [Measure.map_apply (chromaticSplitEquiv N Λ c).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  have hmp : MeasurePreserving (chromaticSplitEquiv N Λ c)
      (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) μ_split :=
    ⟨(chromaticSplitEquiv N Λ c).measurable, rfl⟩
  let fP : CoarseConfig N Λ c × FluctConfig N Λ c → ℝ := fun p => F (mergeChromaticConfig p.1 p.2)
  have hmerge_cont : Continuous (fun p : CoarseConfig N Λ c × FluctConfig N Λ c =>
      mergeChromaticConfig p.1 p.2) :=
    continuous_chromaticSplitEquiv_symm N Λ c
  have hfP_cont : Continuous fP := hF.comp hmerge_cont
  have hpull : ∀ g : FiniteBoxConfig N Λ → ℝ,
      ∫ p, g (mergeChromaticConfig p.1 p.2) ∂μ_split =
        ∫ U, g U ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) := fun g => by
    rw [← hmp.integral_comp' (fun p => g (mergeChromaticConfig p.1 p.2))]
    exact integral_congr_ae (Eventually.of_forall fun U => by simp [mergeChromaticConfig])
  have hdisint : ∀ g : FiniteBoxConfig N Λ → ℝ, Continuous g →
      ∫ p, g (mergeChromaticConfig p.1 p.2) ∂μ_split =
        ∫ U_c, (∫ U_f, g (mergeChromaticConfig U_c U_f) ∂(chromaticFluctKernel N β Λ c U_c))
          ∂(chromaticCoarseMarginal N β Λ c) := fun g hg => by
    rw [← hmp.integral_comp' (fun p => g (mergeChromaticConfig p.1 p.2))]
    exact (boxWilsonMeasure_chromatic_product_factorization N β Λ c).2
      (fun p => g (mergeChromaticConfig p.1 p.2)) (hg.comp hmerge_cont)
  have hvar_eq : ZegarlinskiDobrushinLSI.boxWilsonVar N β Λ F = probVar μ_split fP := by
    rw [← probVar_boxWilsonMeasure_eq,
      probVar_eq_sub_sq _
        (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hF.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      probVar_eq_sub_sq _
        (hfP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hfP_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hpull F, hpull (fun U => (F U) ^ 2)]
  rw [hvar_eq]
  exact var_law_of_total_variance μ_split (chromaticCoarseMarginal N β Λ c)
    (chromaticFluctKernel N β Λ c) fP
    (hdisint F hF)
    (hdisint (fun U => (F U) ^ 2) (hF.pow 2))
    (hfP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hfP_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun U_c => (hfP_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun U_c => ((hfP_cont.comp (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_chromaticCondExp N β Λ c F hF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((continuous_chromaticCondExp N β Λ c F hF).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_chromaticCondExp N β Λ c (fun U => (F U) ^ 2) (hF.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- Single-link Poincaré inequality predicate on `SUN N` for an arbitrary probability measure `μ`. -/
def SatisfiesSingleLinkFiberPoincare (N : ℕ) (μ : Measure (SUN N)) (lam_gap : ℝ) : Prop :=
  ∀ f : SUN N → ℝ, ZegarlinskiDobrushinLSI.IsSUNC1 N f →
    sunFiberVariance N μ f ≤
      lam_gap⁻¹ * ∫ U : SUN N, ZegarlinskiDobrushinLSI.sunGammaIntrinsic N f U ∂μ

/-- Product-fiber Poincaré inequality predicate on `ι → SUN N` for a probability measure `μ`. -/
def SatisfiesProdFiberPoincare (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → SUN N)) (lam_gap : ℝ) : Prop :=
  ∀ f : (ι → SUN N) → ℝ, ZegarlinskiDobrushinLSI.IsProdC1 N ι f →
    probVar μ f ≤
      lam_gap⁻¹ * ∫ U : ι → SUN N, SUNHaarPoincareTensor.prodGamma f U ∂μ

set_option maxHeartbeats 600000 in
/-- Inductive zero-loss tensorization of heterogeneous single-link Poincaré inequalities
    across `Fin n → SUN N`. -/
private lemma prod_fiber_poincare_tensorize_fin {N : ℕ} {lam_gap : ℝ} (hlam : 0 < lam_gap) :
    ∀ (n : ℕ) (μ_fam : Fin n → Measure (SUN N)) [∀ i, IsProbabilityMeasure (μ_fam i)],
      (∀ i : Fin n, SatisfiesSingleLinkFiberPoincare N (μ_fam i) lam_gap) →
      SatisfiesProdFiberPoincare N (Measure.pi μ_fam) lam_gap
  | 0, μ_fam, _, _ => by
      intro g _
      let U₀ : Fin 0 → SUN N := Fin.elim0
      have hconst : g = fun _ => g U₀ := funext fun U => by rw [Subsingleton.elim U U₀]
      unfold probVar
      rw [hconst]
      simp only [integral_const, probReal_univ, one_smul, sub_self, sq, mul_zero]
      have hnn : 0 ≤ ∫ U : Fin 0 → SUN N, SUNHaarPoincareTensor.prodGamma (fun _ => g U₀) U
          ∂(Measure.pi μ_fam) :=
        integral_nonneg fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact mul_nonneg (inv_pos.mpr hlam).le hnn
  | n + 1, μ_fam, hprob, h1 => by
      have := hprob
      have hIH := prod_fiber_poincare_tensorize_fin hlam n (fun j : Fin n => μ_fam j.succ) (fun j => h1 j.succ)
      let μ₀ : Measure (SUN N) := μ_fam 0
      let μ_rest : Measure (Fin n → SUN N) := Measure.pi (fun j : Fin n => μ_fam j.succ)
      let μ : Measure (Fin (n + 1) → SUN N) := Measure.pi μ_fam
      let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SUN N) 0
      let e : (Fin (n + 1) → SUN N) ≃ᵐ (Fin n → SUN N) × SUN N := e0.trans MeasurableEquiv.prodComm
      have he_symm_0 : ∀ (rest : Fin n → SUN N) (u : SUN N), e.symm (rest, u) 0 = u := fun rest u => by
        simp [e, e0, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
      have he_symm_succ : ∀ (rest : Fin n → SUN N) (u : SUN N) (j : Fin n),
          e.symm (rest, u) j.succ = rest j := fun rest u j => by
        simp [e, e0, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
      have hmp : MeasurePreserving e μ (μ_rest.prod μ₀) := by
        have h1mp := MeasureTheory.measurePreserving_piFinSuccAbove μ_fam 0
        have h2mp : MeasurePreserving e0 μ (μ₀.prod μ_rest) := by
          simpa only [Fin.succAbove_zero] using h1mp
        exact MeasureTheory.Measure.measurePreserving_swap.comp h2mp
      have he_symm_cont : Continuous e.symm := by
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ ?_ i
        · have : (fun p : (Fin n → SUN N) × SUN N => e.symm p 0) = Prod.snd :=
            funext fun p => he_symm_0 p.1 p.2
          rw [this]; exact continuous_snd
        · intro j
          have : (fun p : (Fin n → SUN N) × SUN N => e.symm p j.succ) = fun p => p.1 j :=
            funext fun p => he_symm_succ p.1 p.2 j
          rw [this]; exact (continuous_apply j).comp continuous_fst
      intro g hg
      let gP : (Fin n → SUN N) × SUN N → ℝ := fun p => g (e.symm p)
      have hgP_cont : Continuous gP := hg.1.comp he_symm_cont
      let H : (Fin n → SUN N) → ℝ := fun rest => ∫ u : SUN N, gP (rest, u) ∂μ₀
      have hH_cont : Continuous H :=
        continuous_integral_of_jointly_continuous (X := Fin n → SUN N) (Y := SUN N) μ₀
          (F := gP) hgP_cont
          (fun rest => (hgP_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      -- Differentiate `H` along every coordinate `j : Fin n`, direction `a : GellMannIndex N`.
      have hH_deriv : ∀ (j : Fin n) (a : GellMannIndex N) (rest : Fin n → SUN N),
          HasDerivAt (fun t : ℝ => H (Function.update rest j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j)))
            (∫ u : SUN N, SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u)) ∂μ₀) 0 := by
        intro j a rest
        let F_t : ℝ → SUN N → ℝ := fun t u =>
          g (Function.update (e.symm (rest, u)) j.succ
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j))
        let F'_t : ℝ → SUN N → ℝ := fun t u =>
          SUNHaarPoincareTensor.prodDeriv j.succ a g
            (Function.update (e.symm (rest, u)) j.succ
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j))
        have hupd_eq : ∀ (t : ℝ) (u : SUN N),
            e.symm (Function.update rest j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j), u) =
            Function.update (e.symm (rest, u)) j.succ
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j) := by
          intro t u; funext i
          refine Fin.cases ?_ ?_ i
          · rw [he_symm_0, Function.update_of_ne (Fin.succ_ne_zero j).symm, he_symm_0]
          · intro k
            rw [he_symm_succ]
            by_cases hkj : k = j
            · subst hkj; simp
            · rw [Function.update_of_ne hkj, Function.update_of_ne (by simpa [Fin.succ_inj] using hkj),
                he_symm_succ]
        have hmap_cont : Continuous (fun p : ℝ × SUN N =>
            Function.update (e.symm (rest, p.2)) j.succ
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) p.1 * rest j)) := by
          refine continuous_pi fun i => ?_
          by_cases hi : i = j.succ
          · subst hi
            simp only [Function.update_self]
            exact ((LatticeSchwingerDyson.continuous_expSU (gellMann N a) (gellMann_isInsuN N a)).comp
              continuous_fst).mul continuous_const
          · simp only [Function.update_of_ne hi]
            exact (continuous_apply i).comp (he_symm_cont.comp (continuous_const.prodMk continuous_snd))
        have hF'_cont : Continuous (fun p : ℝ × SUN N => F'_t p.1 p.2) :=
          (hg.2 j.succ a).1.comp hmap_cont
        obtain ⟨M_d, hM_d⟩ :=
          ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_univ).exists_bound_of_continuousOn
            hF'_cont.continuousOn
        have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ₀)
          (F := F_t) (F' := F'_t) (x₀ := (0 : ℝ)) (s := Set.Ioo (-1 : ℝ) 1)
          (bound := fun _ => max M_d 0)
          (Ioo_mem_nhds (by norm_num) (by norm_num))
          (Eventually.of_forall fun t =>
            (hg.1.comp (hmap_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
          ((hg.1.comp (hmap_cont.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun u t ht => by
            have hmem : (t, u) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (SUN N)) :=
              ⟨⟨ht.1.le, ht.2.le⟩, Set.mem_univ u⟩
            exact (hM_d (t, u) hmem).trans (le_max_left _ _))
          (integrable_const _)
          (Eventually.of_forall fun u t _ => by
            let U_t : Fin (n + 1) → SUN N := Function.update (e.symm (rest, u)) j.succ
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j)
            have hd0 := (hg.2 j.succ a).2 U_t
            have hshift : (fun s : ℝ => g (Function.update (e.symm (rest, u)) j.succ
                (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * rest j))) =
                fun s => g (Function.update U_t j.succ
                  (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) (s - t) * U_t j.succ)) := by
              funext s; congr 1; funext i
              by_cases hi : i = j.succ
              · subst hi
                simp only [U_t, Function.update_self, ← mul_assoc]
                congr 1
                apply Subtype.ext
                change NormedSpace.exp (s • gellMann N a) =
                  NormedSpace.exp ((s - t) • gellMann N a) * NormedSpace.exp (t • gellMann N a)
                have hcomm : Commute ((s - t) • gellMann N a) (t • gellMann N a) := by
                  show ((s - t) • gellMann N a) * (t • gellMann N a) =
                    (t • gellMann N a) * ((s - t) • gellMann N a)
                  simp [smul_smul, mul_comm]
                rw [← Matrix.exp_add_of_commute _ _ hcomm]
                congr 1; rw [← add_smul]; congr 1; ring
              · simp [U_t, hi]
            have hlin : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
            have hd0' : HasDerivAt
                (fun r : ℝ => g (Function.update U_t j.succ
                  (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) r * U_t j.succ)))
                (SUNHaarPoincareTensor.prodDeriv j.succ a g U_t) ((fun s : ℝ => s - t) t) := by
              simpa [sub_self] using hd0
            have hcomp : HasDerivAt (fun s : ℝ => g (Function.update (e.symm (rest, u)) j.succ
                (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * rest j)))
                (SUNHaarPoincareTensor.prodDeriv j.succ a g U_t) t := by
              rw [hshift]
              exact (HasDerivAt.comp (h := fun s : ℝ => s - t) t hd0' hlin).congr_deriv (mul_one _)
            exact hcomp)
        have h0_eq : ∀ u : SUN N,
            Function.update (e.symm (rest, u)) j.succ
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * rest j) =
            e.symm (rest, u) := by
          intro u; funext i
          by_cases hi : i = j.succ
          · subst hi
            simp only [Function.update_self]
            have he0 : LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 = 1 := by
              apply Subtype.ext; change NormedSpace.exp ((0 : ℝ) • gellMann N a) = 1
              simp [NormedSpace.exp_zero]
            rw [he0, one_mul, he_symm_succ]
          · simp [hi]
        have hfun_eq : (fun t : ℝ => H (Function.update rest j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j))) =
            fun t => ∫ u : SUN N, F_t t u ∂μ₀ := by
          funext t; dsimp only [H, gP, F_t]
          exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [hupd_eq t u])
        have hval_eq : (∫ u : SUN N, F'_t 0 u ∂μ₀) =
            ∫ u : SUN N, SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u)) ∂μ₀ :=
          integral_congr_ae (Eventually.of_forall fun u => by dsimp only [F'_t]; rw [h0_eq u])
        rw [hfun_eq, ← hval_eq]
        exact hdiff.2
      have hH_prodDeriv : ∀ (j : Fin n) (a : GellMannIndex N) (rest : Fin n → SUN N),
          SUNHaarPoincareTensor.prodDeriv j a H rest =
            ∫ u : SUN N, SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u)) ∂μ₀ :=
        fun j a rest => (hH_deriv j a rest).deriv
      have hH_C1 : ZegarlinskiDobrushinLSI.IsProdC1 N (Fin n) H := by
        refine ⟨hH_cont, fun j a => ⟨?_, fun rest => ?_⟩⟩
        · have hrew : SUNHaarPoincareTensor.prodDeriv j a H = fun rest =>
              ∫ u : SUN N, SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u)) ∂μ₀ :=
            funext (hH_prodDeriv j a)
          rw [hrew]
          exact continuous_integral_of_jointly_continuous (X := Fin n → SUN N) (Y := SUN N) μ₀
            (F := fun p => SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm p))
            ((hg.2 j.succ a).1.comp he_symm_cont)
            (fun rest => ((hg.2 j.succ a).1.comp (he_symm_cont.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
        · rw [hH_prodDeriv j a rest]
          exact hH_deriv j a rest
      -- Jensen / Cauchy–Schwarz cross-gradient bound (`C_X = 1, C_Y = 0`) for `H`.
      have hH_gam_le : ∀ rest : Fin n → SUN N,
          SUNHaarPoincareTensor.prodGamma H rest ≤
            ∫ u : SUN N, (∑ j : Fin n, ∑ a : GellMannIndex N,
              (SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u))) ^ 2) ∂μ₀ := by
        intro rest
        unfold SUNHaarPoincareTensor.prodGamma
        have hterm : ∀ (j : Fin n) (a : GellMannIndex N),
            (SUNHaarPoincareTensor.prodDeriv j a H rest) ^ 2 ≤
              ∫ u : SUN N, (SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u))) ^ 2 ∂μ₀ := by
          intro j a
          rw [hH_prodDeriv j a rest]
          have hc : Continuous (fun u : SUN N =>
              SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u))) :=
            (hg.2 j.succ a).1.comp (he_symm_cont.comp (continuous_const.prodMk continuous_id))
          exact SUNHaarPoincareTensor.sq_integral_le_integral_sq
            (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        have hsum_le : ∑ j : Fin n, ∑ a : GellMannIndex N,
            (SUNHaarPoincareTensor.prodDeriv j a H rest) ^ 2 ≤
            ∑ j : Fin n, ∑ a : GellMannIndex N,
              ∫ u : SUN N, (SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u))) ^ 2 ∂μ₀ :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => hterm j a
        refine hsum_le.trans_eq ?_
        have hint_term : ∀ (j : Fin n) (a : GellMannIndex N),
            Integrable (fun u : SUN N =>
              (SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u))) ^ 2) μ₀ :=
          fun j a =>
            (((hg.2 j.succ a).1.comp (he_symm_cont.comp (continuous_const.prodMk continuous_id))).pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        have hsum_int : ∀ {α : Type} [DecidableEq α] (s : Finset α) (F : α → SUN N → ℝ),
            (∀ k ∈ s, Integrable (F k) μ₀) →
            Integrable (fun u : SUN N => ∑ k ∈ s, F k u) μ₀ ∧
            ∑ k ∈ s, ∫ u : SUN N, F k u ∂μ₀ = ∫ u : SUN N, ∑ k ∈ s, F k u ∂μ₀ := by
          intro α _ s F hF
          induction s using Finset.induction_on with
          | empty =>
            exact ⟨by simp, by simp⟩
          | @insert k s hks ih =>
            have hih := ih (fun m hm => hF m (Finset.mem_insert_of_mem hm))
            have hk := hF k (Finset.mem_insert_self k s)
            refine ⟨?_, ?_⟩
            · have heq : (fun u : SUN N => ∑ m ∈ insert k s, F m u) =
                  fun u => F k u + ∑ m ∈ s, F m u :=
                funext fun u => Finset.sum_insert hks
              rw [heq]
              exact hk.add hih.1
            · rw [Finset.sum_insert hks, hih.2, ← integral_add hk hih.1]
              exact integral_congr_ae (Eventually.of_forall fun u => (Finset.sum_insert hks).symm)
        have hinner : ∀ j : Fin n,
            Integrable (fun u : SUN N => ∑ a : GellMannIndex N,
              (SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u))) ^ 2) μ₀ ∧
            ∑ a : GellMannIndex N,
              ∫ u : SUN N, (SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u))) ^ 2 ∂μ₀ =
            ∫ u : SUN N, ∑ a : GellMannIndex N,
              (SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u))) ^ 2 ∂μ₀ :=
          fun j => hsum_int Finset.univ _ fun a _ => hint_term j a
        have hrew : ∑ j : Fin n, ∑ a : GellMannIndex N,
              ∫ u : SUN N, (SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u))) ^ 2 ∂μ₀ =
            ∑ j : Fin n, ∫ u : SUN N, ∑ a : GellMannIndex N,
              (SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm (rest, u))) ^ 2 ∂μ₀ :=
          Finset.sum_congr rfl fun j _ => (hinner j).2
        rw [hrew]
        exact (hsum_int Finset.univ _ fun j _ => (hinner j).1).2
      -- Apply `two_scale_conditional_poincare_decomposition` to `μ_rest.prod μ₀` with `C_X = 1, C_Y = 0`!
      let Γ_X : ((Fin n → SUN N) × SUN N → ℝ) → (Fin n → SUN N) × SUN N → ℝ :=
        fun _ p => ∑ j : Fin n, ∑ a : GellMannIndex N,
          (SUNHaarPoincareTensor.prodDeriv j.succ a g (e.symm p)) ^ 2
      let Γ_Y : ((Fin n → SUN N) × SUN N → ℝ) → (Fin n → SUN N) × SUN N → ℝ :=
        fun _ p => ∑ a : GellMannIndex N,
          (SUNHaarPoincareTensor.prodDeriv 0 a g (e.symm p)) ^ 2
      have hGX_cont : Continuous (Γ_X gP) :=
        continuous_finsetSum Finset.univ fun j _ =>
          continuous_finsetSum Finset.univ fun a _ => ((hg.2 j.succ a).1.comp he_symm_cont).pow 2
      have hGY_cont : Continuous (Γ_Y gP) :=
        continuous_finsetSum Finset.univ fun a _ => ((hg.2 0 a).1.comp he_symm_cont).pow 2
      have hfib_poinc : ∀ rest : Fin n → SUN N,
          probVar μ₀ (fun u => gP (rest, u)) ≤
            lam_gap⁻¹ * ∫ u, Γ_Y gP (rest, u) ∂μ₀ := by
        intro rest
        have hslice_upd : ∀ (u v : SUN N),
            e.symm (rest, v) = Function.update (e.symm (rest, u)) 0 v := by
          intro u v; funext i
          refine Fin.cases ?_ ?_ i
          · simp [he_symm_0]
          · intro j; rw [Function.update_of_ne (Fin.succ_ne_zero j), he_symm_succ, he_symm_succ]
        have hslice_der : ∀ (a : GellMannIndex N) (u : SUN N),
            ZegarlinskiDobrushinLSI.sunDeriv N a (fun v => gP (rest, v)) u =
              SUNHaarPoincareTensor.prodDeriv 0 a g (e.symm (rest, u)) := by
          intro a u
          unfold ZegarlinskiDobrushinLSI.sunDeriv SUNHaarPoincareTensor.prodDeriv
          congr 1; funext t; dsimp only [gP]
          rw [hslice_upd u, he_symm_0]
        have hslice_C1 : ZegarlinskiDobrushinLSI.IsSUNC1 N (fun v => gP (rest, v)) := by
          refine ⟨hgP_cont.comp (continuous_const.prodMk continuous_id), fun a => ⟨?_, fun u => ?_⟩⟩
          · exact ((hg.2 0 a).1.comp (he_symm_cont.comp (continuous_const.prodMk continuous_id))).congr
              fun u => (hslice_der a u).symm
          · rw [hslice_der a u]
            have hd := (hg.2 0 a).2 (e.symm (rest, u))
            have hfun : (fun t : ℝ => g (Function.update (e.symm (rest, u)) 0
                (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * e.symm (rest, u) 0))) =
                fun t => gP (rest, LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * u) := by
              funext t; dsimp only [gP]; rw [he_symm_0, ← hslice_upd u]
            rwa [hfun] at hd
        have hp0 := h1 0 (fun v => gP (rest, v)) hslice_C1
        rw [← probVar_sunFiber_eq] at hp0
        refine hp0.trans_eq ?_
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        unfold ZegarlinskiDobrushinLSI.sunGammaIntrinsic
        exact Finset.sum_congr rfl fun a _ => by rw [hslice_der a u]
      have h2scale := two_scale_conditional_poincare_decomposition
        (μ_rest.prod μ₀) μ_rest (fun _ => μ₀) Γ_X Γ_Y
        (fun h => SUNHaarPoincareTensor.prodGamma h)
        hlam hlam zero_lt_one le_rfl gP
        (MeasureTheory.integral_prod gP (hgP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
        (MeasureTheory.integral_prod (fun p => (gP p) ^ 2) ((hgP_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
        (MeasureTheory.integral_prod (Γ_X gP) (hGX_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
        (MeasureTheory.integral_prod (Γ_Y gP) (hGY_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
        (fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (hgP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hgP_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hGX_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hGY_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun rest => (hgP_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun rest => ((hgP_cont.comp (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hH_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_integral_of_jointly_continuous (X := Fin n → SUN N) (Y := SUN N) μ₀
          (F := fun p => (gP p) ^ 2) (hgP_cont.pow 2)
          (fun rest => ((hgP_cont.comp (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_integral_of_jointly_continuous (X := Fin n → SUN N) (Y := SUN N) μ₀
          (F := Γ_X gP) hGX_cont
          (fun rest => (hGX_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_integral_of_jointly_continuous (X := Fin n → SUN N) (Y := SUN N) μ₀
          (F := Γ_Y gP) hGY_cont
          (fun rest => (hGY_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_finsetSum Finset.univ fun j _ =>
          continuous_finsetSum Finset.univ fun a _ => (hH_C1.2 j a).1.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
        hfib_poinc (hIH H hH_C1)
        (fun rest => by simpa only [one_mul, zero_mul, add_zero] using hH_gam_le rest)
      rw [twoScaleEffPoincareConst_id] at h2scale
      have hvar_eq : probVar μ g = probVar (μ_rest.prod μ₀) gP := by
        rw [probVar_eq_sub_sq μ
              (hg.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((hg.1.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
            probVar_eq_sub_sq (μ_rest.prod μ₀)
              (hgP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((hgP_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
            ← hmp.integral_comp' gP, ← hmp.integral_comp' (fun p => (gP p) ^ 2)]
        have hcomp1 : (fun U => gP (e U)) = g := funext fun U => by simp [gP]
        have hcomp2 : (fun U => (gP (e U)) ^ 2) = fun U => (g U) ^ 2 := funext fun U => by simp [gP]
        rw [hcomp1, hcomp2]
      have hgam_eq : ∫ p, (Γ_X gP p + Γ_Y gP p) ∂(μ_rest.prod μ₀) =
          ∫ U, SUNHaarPoincareTensor.prodGamma g U ∂μ := by
        rw [← hmp.integral_comp' (fun p => Γ_X gP p + Γ_Y gP p)]
        refine integral_congr_ae (Eventually.of_forall fun U => ?_)
        dsimp only [Γ_X, Γ_Y]
        simp only [MeasurableEquiv.symm_apply_apply]
        unfold SUNHaarPoincareTensor.prodGamma
        rw [Fin.sum_univ_succ, add_comm]
      rw [hvar_eq, ← hgam_eq]
      exact h2scale

/-- **Exact Zero-Loss Heterogeneous Product Fiber Poincaré Tensorization
    (`prod_fiber_poincare_tensorize`)**:
    For ANY finite index set `ι` and ANY family `μ_fam : ι → Measure (SUN N)` of probability
    measures each satisfying `SatisfiesSingleLinkFiberPoincare N (μ_fam i) lam_gap` (`lam_gap > 0`),
    the product measure `Measure.pi μ_fam` satisfies `SatisfiesProdFiberPoincare N (Measure.pi μ_fam) lam_gap`
    with the **exact same constant `lam_gap`** (zero loss in `|ι|` and `N`)! -/
theorem prod_fiber_poincare_tensorize {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam_gap : ℝ} (hlam : 0 < lam_gap)
    (μ_fam : ι → Measure (SUN N)) [∀ i, IsProbabilityMeasure (μ_fam i)]
    (h1 : ∀ i : ι, SatisfiesSingleLinkFiberPoincare N (μ_fam i) lam_gap) :
    SatisfiesProdFiberPoincare N (Measure.pi μ_fam) lam_gap := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : (Fin (Fintype.card ι) → SUN N) ≃ᵐ (ι → SUN N) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => SUN N) σ
  have hmp : MeasurePreserving e (Measure.pi (fun k => μ_fam (σ k))) (Measure.pi μ_fam) :=
    MeasureTheory.measurePreserving_piCongrLeft μ_fam σ
  have hfin := prod_fiber_poincare_tensorize_fin hlam (Fintype.card ι) (fun k => μ_fam (σ k))
    (fun k => h1 (σ k))
  intro g hg
  have he_cont : Continuous e := by
    refine continuous_pi fun i => ?_
    have : (fun x : Fin (Fintype.card ι) → SUN N => e x i) = fun x => x (σ.symm i) := by
      funext x; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [this]; exact continuous_apply _
  let g' : (Fin (Fintype.card ι) → SUN N) → ℝ := fun x => g (e x)
  have hder_eq : ∀ (k : Fin (Fintype.card ι)) (a : GellMannIndex N) (x : Fin (Fintype.card ι) → SUN N),
      SUNHaarPoincareTensor.prodDeriv k a g' x = SUNHaarPoincareTensor.prodDeriv (σ k) a g (e x) := by
    intro k a x
    unfold SUNHaarPoincareTensor.prodDeriv
    congr 1; funext t; dsimp only [g']; congr 1; funext i
    by_cases hi : i = σ k
    · subst hi; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    · have hne : σ.symm i ≠ k := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, hi, hne]
  have hg'_C1 : ZegarlinskiDobrushinLSI.IsProdC1 N (Fin (Fintype.card ι)) g' := by
    refine ⟨hg.1.comp he_cont, fun k a => ⟨((hg.2 (σ k) a).1.comp he_cont).congr fun x => (hder_eq k a x).symm,
      fun x => ?_⟩⟩
    rw [hder_eq k a x]
    have hd := (hg.2 (σ k) a).2 (e x)
    have hfun : (fun t : ℝ => g (Function.update (e x) (σ k)
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * e x (σ k)))) =
        fun t => g' (Function.update x k
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * x k)) := by
      funext t; dsimp only [g']; congr 1; funext i
      by_cases hi : i = σ k
      · subst hi; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      · have hne : σ.symm i ≠ k := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
        simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, hi, hne]
    rwa [hfun] at hd
  have hpoinc := hfin g' hg'_C1
  have hvar_eq : probVar (Measure.pi μ_fam) g = probVar (Measure.pi fun k => μ_fam (σ k)) g' := by
    rw [probVar_eq_sub_sq _
          (hg.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hg.1.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        probVar_eq_sub_sq _
          (hg'_C1.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hg'_C1.1.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        ← hmp.integral_comp' g, ← hmp.integral_comp' (fun U => (g U) ^ 2)]
  have hgam_eq : ∫ U, SUNHaarPoincareTensor.prodGamma g U ∂(Measure.pi μ_fam) =
      ∫ x, SUNHaarPoincareTensor.prodGamma g' x ∂(Measure.pi fun k => μ_fam (σ k)) := by
    rw [← hmp.integral_comp' (SUNHaarPoincareTensor.prodGamma g)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold SUNHaarPoincareTensor.prodGamma
    refine (Fintype.sum_equiv σ _ _ fun k => ?_).symm
    exact Finset.sum_congr rfl fun a _ => by rw [hder_eq k a x]
  rw [hvar_eq, hgam_eq]
  exact hpoinc

/-- **Exact Zero-Loss Chromatic Fluctuation Kernel Poincaré Inequality
    (`chromaticFluctKernel_prod_poincare`)**:
    For any `N, β, Λ, c` and coarse configuration `U_c`, if every single-link fiber
    `singleLinkFiberMeasure N β (coarseStapleSum N Λ c U_c e)` satisfies Poincaré with gap
    `lam_fluct > 0`, then the independent product measure `chromaticFluctKernel N β Λ c U_c`
    satisfies `SatisfiesProdFiberPoincare` with the **exact same constant `lam_fluct`**
    (strictly independent of `|fluctLinks Λ c|` and `|Λ|`). -/
theorem chromaticFluctKernel_prod_poincare {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (c : Fin 4 × Bool)
    (U_c : CoarseConfig N Λ c) {lam_fluct : ℝ} (hlamf : 0 < lam_fluct)
    (hfib : ∀ e : FluctLink Λ c,
      SatisfiesSingleLinkFiberPoincare N
        (singleLinkFiberMeasure N β (coarseStapleSum N Λ c U_c e)) lam_fluct) :
    SatisfiesProdFiberPoincare N (chromaticFluctKernel N β Λ c U_c) lam_fluct :=
  prod_fiber_poincare_tensorize hlamf
    (fun e : FluctLink Λ c => singleLinkFiberMeasure N β (coarseStapleSum N Λ c U_c e)) hfib

set_option maxHeartbeats 600000 in
/-- **Concrete 4D `boxWilsonMeasure` Two-Scale Chromatic Poincaré Inequality
    (`boxWilson_two_scale_chromatic_poincare`)**:
    For any `N, β, Λ, c`, observable `f ∈ IsBoxC1 N Λ`, and constants `lam_coarse, lam_fluct, C_X > 0`,
    `C_Y ≥ 0`: if every chromatic fluctuation fiber satisfies single-link Poincaré with `lam_fluct`,
    the exact coarse marginal `chromaticCoarseMarginal N β Λ c` satisfies Poincaré with `lam_coarse`
    on `E_f(U_c) = ∫ U_f, f(U_c, U_f) ∂κ(U_c)`, and the cross-gradient bound holds with `(C_X, C_Y)`,
    then `boxWilsonMeasure N β Λ` satisfies global Poincaré on `f` with explicit spectral gap
    `twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y > 0` (`|Λ|`-uniform iff `lam_coarse`,
    `lam_fluct`, `(C_X, C_Y)` are `|Λ|`-uniform). -/
theorem boxWilson_two_scale_chromatic_poincare
    {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (c : Fin 4 × Bool)
    {lam_coarse lam_fluct C_X C_Y : ℝ}
    (hlamc : 0 < lam_coarse) (hlamf : 0 < lam_fluct) (hCX : 0 < C_X) (hCY : 0 ≤ C_Y)
    (Γ_X_coarse : (CoarseConfig N Λ c → ℝ) → CoarseConfig N Λ c → ℝ)
    (f : FiniteBoxConfig N Λ → ℝ) (hf : SUNHaarPoincareTensor.IsBoxC1 N Λ f)
    (hfib : ∀ (U_c : CoarseConfig N Λ c) (e : FluctLink Λ c),
      SatisfiesSingleLinkFiberPoincare N
        (singleLinkFiberMeasure N β (coarseStapleSum N Λ c U_c e)) lam_fluct)
    (hPoinc_coarse :
      probVar (chromaticCoarseMarginal N β Λ c)
        (fun U_c => ∫ U_f, f (mergeChromaticConfig U_c U_f)
          ∂(chromaticFluctKernel N β Λ c U_c)) ≤
      lam_coarse⁻¹ *
        ∫ U_c, Γ_X_coarse (fun Z => ∫ U_f, f (mergeChromaticConfig Z U_f)
          ∂(chromaticFluctKernel N β Λ c Z)) U_c ∂(chromaticCoarseMarginal N β Λ c))
    (hint_GX_coarse : Integrable
      (fun U_c => Γ_X_coarse (fun Z => ∫ U_f, f (mergeChromaticConfig Z U_f)
        ∂(chromaticFluctKernel N β Λ c Z)) U_c) (chromaticCoarseMarginal N β Λ c))
    (hgrad_coupling : ∀ U_c : CoarseConfig N Λ c,
      Γ_X_coarse (fun Z => ∫ U_f, f (mergeChromaticConfig Z U_f)
        ∂(chromaticFluctKernel N β Λ c Z)) U_c ≤
      C_X * (∫ U_f, chromaticCoarseGamma N Λ c f (mergeChromaticConfig U_c U_f)
        ∂(chromaticFluctKernel N β Λ c U_c)) +
      C_Y * (∫ U_f, chromaticFluctGamma N Λ c f (mergeChromaticConfig U_c U_f)
        ∂(chromaticFluctKernel N β Λ c U_c))) :
    ZegarlinskiDobrushinLSI.boxWilsonVar N β Λ f ≤
      (twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y)⁻¹ *
        ∫ U, SUNHaarPoincareTensor.boxGamma N Λ f U
          ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) := by
  let μ_split := (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ).map (chromaticSplitEquiv N Λ c)
  have hprob_split : IsProbabilityMeasure μ_split :=
    ⟨by
      dsimp only [μ_split]
      rw [Measure.map_apply (chromaticSplitEquiv N Λ c).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  have hmp : MeasurePreserving (chromaticSplitEquiv N Λ c)
      (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) μ_split :=
    ⟨(chromaticSplitEquiv N Λ c).measurable, rfl⟩
  let fP : CoarseConfig N Λ c × FluctConfig N Λ c → ℝ := fun p => f (mergeChromaticConfig p.1 p.2)
  have hmerge_cont : Continuous (fun p : CoarseConfig N Λ c × FluctConfig N Λ c =>
      mergeChromaticConfig p.1 p.2) :=
    continuous_chromaticSplitEquiv_symm N Λ c
  have hfP_cont : Continuous fP := hf.1.comp hmerge_cont
  have hdisint : ∀ g : FiniteBoxConfig N Λ → ℝ, Continuous g →
      ∫ p, g (mergeChromaticConfig p.1 p.2) ∂μ_split =
        ∫ U_c, (∫ U_f, g (mergeChromaticConfig U_c U_f) ∂(chromaticFluctKernel N β Λ c U_c))
          ∂(chromaticCoarseMarginal N β Λ c) := fun g hg => by
    rw [← hmp.integral_comp' (fun p => g (mergeChromaticConfig p.1 p.2))]
    exact (boxWilsonMeasure_chromatic_product_factorization N β Λ c).2
      (fun p => g (mergeChromaticConfig p.1 p.2)) (hg.comp hmerge_cont)
  have hGX_cont : Continuous (chromaticCoarseGamma N Λ c f) :=
    continuous_finsetSum Finset.univ fun e _ =>
      continuous_finsetSum Finset.univ fun a _ => (hf.2 e.1 a).1.pow 2
  have hGY_cont : Continuous (chromaticFluctGamma N Λ c f) :=
    continuous_finsetSum Finset.univ fun e _ =>
      continuous_finsetSum Finset.univ fun a _ => (hf.2 e.1 a).1.pow 2
  let Γ_X : (CoarseConfig N Λ c × FluctConfig N Λ c → ℝ) →
      CoarseConfig N Λ c × FluctConfig N Λ c → ℝ :=
    fun _ p => chromaticCoarseGamma N Λ c f (mergeChromaticConfig p.1 p.2)
  let Γ_Y : (CoarseConfig N Λ c × FluctConfig N Λ c → ℝ) →
      CoarseConfig N Λ c × FluctConfig N Λ c → ℝ :=
    fun _ p => chromaticFluctGamma N Λ c f (mergeChromaticConfig p.1 p.2)
  have hfib_poinc : ∀ U_c : CoarseConfig N Λ c,
      probVar (chromaticFluctKernel N β Λ c U_c) (fun U_f => fP (U_c, U_f)) ≤
        lam_fluct⁻¹ * ∫ U_f, Γ_Y fP (U_c, U_f) ∂(chromaticFluctKernel N β Λ c U_c) := by
    intro U_c
    have hslice_upd : ∀ (e : FluctLink Λ c) (U_f : FluctConfig N Λ c) (u : SUN N),
        mergeChromaticConfig U_c (Function.update U_f e u) =
          Function.update (mergeChromaticConfig U_c U_f) e.1 u := by
      intro e U_f u; funext l
      rw [mergeChromaticConfig_apply]
      by_cases hl : l = e.1
      · subst hl; simp [e.2]
      · rw [Function.update_of_ne hl, mergeChromaticConfig_apply]
        by_cases hcol : linkColor4D l.1 = c
        · have hne : (⟨l, hcol⟩ : FluctLink Λ c) ≠ e := fun h => hl (congrArg Subtype.val h)
          simp [hcol, hne]
        · simp [hcol]
    have hslice_der : ∀ (e : FluctLink Λ c) (a : GellMannIndex N) (U_f : FluctConfig N Λ c),
        SUNHaarPoincareTensor.prodDeriv e a (fun V => f (mergeChromaticConfig U_c V)) U_f =
          SUNHaarPoincareTensor.boxDeriv N Λ e.1 a f (mergeChromaticConfig U_c U_f) := by
      intro e a U_f
      unfold SUNHaarPoincareTensor.prodDeriv SUNHaarPoincareTensor.boxDeriv
      congr 1; funext t; dsimp only
      rw [hslice_upd, mergeChromaticConfig_apply]
      simp only [e.2, ↓reduceDIte]
    have hslice_C1 : ZegarlinskiDobrushinLSI.IsProdC1 N (FluctLink Λ c)
        (fun V => f (mergeChromaticConfig U_c V)) := by
      refine ⟨hf.1.comp (hmerge_cont.comp (continuous_const.prodMk continuous_id)),
        fun e a => ⟨((hf.2 e.1 a).1.comp (hmerge_cont.comp (continuous_const.prodMk continuous_id))).congr
          fun V => (hslice_der e a V).symm, fun V => ?_⟩⟩
      rw [hslice_der e a V]
      have hd := (hf.2 e.1 a).2 (mergeChromaticConfig U_c V)
      have hfun : (fun t : ℝ => f (Function.update (mergeChromaticConfig U_c V) e.1
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t *
            mergeChromaticConfig U_c V e.1))) =
          fun t => f (mergeChromaticConfig U_c (Function.update V e
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * V e))) := by
        funext t
        rw [hslice_upd, mergeChromaticConfig_apply]
        simp only [e.2, ↓reduceDIte]
      rwa [hfun] at hd
    have hfl := chromaticFluctKernel_prod_poincare β Λ c U_c hlamf (hfib U_c) _ hslice_C1
    refine hfl.trans_eq ?_
    refine congrArg (fun t => lam_fluct⁻¹ * t) ?_
    refine integral_congr_ae (Eventually.of_forall fun U_f => ?_)
    dsimp only [Γ_Y]
    unfold SUNHaarPoincareTensor.prodGamma chromaticFluctGamma
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by rw [hslice_der e a U_f]
  have h2scale := two_scale_conditional_poincare_decomposition
    μ_split (chromaticCoarseMarginal N β Λ c) (chromaticFluctKernel N β Λ c)
    Γ_X Γ_Y Γ_X_coarse hlamc hlamf hCX hCY fP
    (hdisint f hf.1)
    (hdisint (fun U => (f U) ^ 2) (hf.1.pow 2))
    (hdisint (chromaticCoarseGamma N Λ c f) hGX_cont)
    (hdisint (chromaticFluctGamma N Λ c f) hGY_cont)
    (fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun p => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (hfP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hfP_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hGX_cont.comp hmerge_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hGY_cont.comp hmerge_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun U_c => (hfP_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun U_c => ((hfP_cont.comp (continuous_const.prodMk continuous_id)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_chromaticCondExp N β Λ c f hf.1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((continuous_chromaticCondExp N β Λ c f hf.1).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_chromaticCondExp N β Λ c (fun U => (f U) ^ 2) (hf.1.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_chromaticCondExp N β Λ c (chromaticCoarseGamma N Λ c f) hGX_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_chromaticCondExp N β Λ c (chromaticFluctGamma N Λ c f) hGY_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hint_GX_coarse hfib_poinc hPoinc_coarse hgrad_coupling
  have hpull : ∀ g : FiniteBoxConfig N Λ → ℝ,
      ∫ p, g (mergeChromaticConfig p.1 p.2) ∂μ_split =
        ∫ U, g U ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) := fun g => by
    rw [← hmp.integral_comp' (fun p => g (mergeChromaticConfig p.1 p.2))]
    exact integral_congr_ae (Eventually.of_forall fun U => by simp [mergeChromaticConfig])
  have hvar_eq : ZegarlinskiDobrushinLSI.boxWilsonVar N β Λ f = probVar μ_split fP := by
    rw [← probVar_boxWilsonMeasure_eq,
      probVar_eq_sub_sq _
        (hf.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hf.1.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      probVar_eq_sub_sq _
        (hfP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hfP_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hpull f, hpull (fun U => (f U) ^ 2)]
  have hgam_eq : ∫ p, (Γ_X fP p + Γ_Y fP p) ∂μ_split =
      ∫ U, SUNHaarPoincareTensor.boxGamma N Λ f U
        ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) := by
    have hsum : (fun p : CoarseConfig N Λ c × FluctConfig N Λ c => Γ_X fP p + Γ_Y fP p) =
        fun p => SUNHaarPoincareTensor.boxGamma N Λ f (mergeChromaticConfig p.1 p.2) :=
      funext fun p => chromaticCoarseGamma_add_fluctGamma N Λ c f (mergeChromaticConfig p.1 p.2)
    rw [hsum, hpull (SUNHaarPoincareTensor.boxGamma N Λ f)]
  rw [hvar_eq, ← hgam_eq]
  exact h2scale

/-- **Antipodal-Cap Bypass Bridge: Global `SU(2)` Radial `Θ(β)` Poincaré vs. `O(1)` LSI Ceiling
    + `YM-W806` Unconditional 4D Helffer–Sjöstrand Baseline
    (`su2_poincare_vs_lsi_antipodal_bypass_bridge`)**:
    Combines:
    1. `YM-W1504` (`su2_radial_global_poincare_linear_beta`): aligned `SU(2)` Weyl radial fibers
       achieve global `Θ(β)` variance decay (`lam1 ≥ κ / 256` across ALL of `[0, π]`) for all `κ ≥ 1`,
       with zero antipodal entropy truncation;
    2. `YM-W1504` (`su2_radial_global_lsi_antipodal_ceiling`): global LSI on `[0, π]` is capped
       at `≤ 10^9 = O(1)` for all `κ ≥ 12` (so any global LSI constant `ρ` satisfies `ρ ≤ 10^9`,
       strictly separated from the linear `κ / 256` Poincaré gap for all `κ > 256 * 10^9`);
    3. `YM-W806` (`unconditional_helffer_sjostrand_decay_4d`): all-`β ≥ 0` polynomial core density
       of `Range(-wilsonLangevinOp)` on `boxWilsonMeasure N β Λ`, plus unconditional `|Λ|`-uniform
       4D Wilson Poincaré spectral gap `(N / 4 - 12 * β / N)` and weighted Helffer–Sjöstrand
       exponential covariance decay on `0 ≤ β < N² / 48`. -/
theorem su2_poincare_vs_lsi_antipodal_bypass_bridge :
    -- (1) Global [0, π] SU(2) Weyl radial Poincaré gap ≥ κ / 256 (all κ ≥ 1, no truncation)
    (∀ (κ : ℝ), 1 ≤ κ → ∀ (f f' : ℝ → ℝ),
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt f (f' θ) θ) →
      ContinuousOn f' (Set.Icc (0 : ℝ) Real.pi) →
      probVar (su2RadialMeasure κ) f ≤
        (κ / 256)⁻¹ * ∫ θ, (f' θ) ^ 2 ∂(su2RadialMeasure κ)) ∧
    -- (2) Global [0, π] SU(2) Weyl radial LSI ceiling ≤ 10^9 (all κ ≥ 12) + explicit strict separation
    (∀ (κ : ℝ), 12 ≤ κ →
      (∃ (f f' : ℝ → ℝ),
        (∀ θ : ℝ, HasDerivAt f (f' θ) θ) ∧ Continuous f' ∧
        0 < TwoScaleConditionalLSIStep.relEntropy (su2RadialMeasure κ) (fun θ => (f θ) ^ 2) ∧
        2 * ∫ θ, (f' θ) ^ 2 ∂(su2RadialMeasure κ) ≤
          (10 : ℝ) ^ 9 * TwoScaleConditionalLSIStep.relEntropy (su2RadialMeasure κ) (fun θ => (f θ) ^ 2)) ∧
      (∀ (ρ : ℝ), 0 < ρ →
        (∀ (f f' : ℝ → ℝ), (∀ θ : ℝ, HasDerivAt f (f' θ) θ) → Continuous f' →
          TwoScaleConditionalLSIStep.relEntropy (su2RadialMeasure κ) (fun θ => (f θ) ^ 2) ≤
            (2 / ρ) * ∫ θ, (f' θ) ^ 2 ∂(su2RadialMeasure κ)) →
        ρ ≤ (10 : ℝ) ^ 9) ∧
      ((256 : ℝ) * (10 : ℝ) ^ 9 < κ → (10 : ℝ) ^ 9 < κ / 256)) ∧
    -- (3) YM-W806: All-β ≥ 0 Langevin core density on concrete 4D boxWilsonMeasure
    (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β →
      ∀ (f : FiniteBoxConfig N Λ → ℝ), Continuous f →
        (∫ U, f U ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) = 0) →
        ∀ (ε : ℝ), 0 < ε →
          ∃ (d : ℕ) (v : SUNHaarPoincareTensor.BoxPolyDegLe N Λ d),
            ∫ U, (-WilsonHessianBakryEmery.wilsonLangevinOp β Λ (SUNHaarPoincareTensor.evalBoxPoly v) U - f U) ^ 2
              ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) < ε ^ 2) ∧
    -- (4) YM-W806: Unconditional |Λ|-uniform 4D Wilson Poincaré & HS covariance decay on 0 ≤ β < N² / 48
    ((∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β → β < (N : ℝ) ^ 2 / 48 →
        ∀ (F : FiniteBoxConfig N Λ → ℝ), SUNHaarPoincareTensor.IsBoxC1 N Λ F →
          ZegarlinskiDobrushinLSI.boxWilsonVar N β Λ F ≤
            ((N : ℝ) / 4 - 12 * β / (N : ℝ))⁻¹ *
              ∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U
                ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ)) ∧
      (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β α : ℝ),
        0 ≤ β → 0 ≤ α →
        0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) →
        ∀ (F G : FiniteBoxConfig N Λ → ℝ) (tF tG : ℤ),
          SUNHaarPoincareTensor.IsBoxC1 N Λ F →
          SUNHaarPoincareTensor.IsBoxC1 N Λ G →
          (∀ l : Λ.boxLinks, tF < l.1.site 0 → ∀ a U, WilsonHessianBakryEmery.boxDeriv Λ l a F U = 0) →
          (∀ l : Λ.boxLinks, l.1.site 0 < tG → ∀ a U, WilsonHessianBakryEmery.boxDeriv Λ l a G U = 0) →
          |(boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
              (fun V => (F (WilsonHessianBakryEmery.restrictBox V) : ℂ))
              (fun V => (G (WilsonHessianBakryEmery.restrictBox V) : ℂ))).re| ≤
            ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
              Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
              Real.sqrt (HelfferSjostrandDecay.boxDirichletEnergy N Λ β F) *
              Real.sqrt (HelfferSjostrandDecay.boxDirichletEnergy N Λ β G))) := by
  have hW806 := unconditional_helffer_sjostrand_decay_4d
  refine ⟨?_, ?_, hW806.1, hW806.2.1, hW806.2.2.1⟩
  · intro κ hκ f f' hf hf'
    have hpoinc := su2_radial_global_poincare_linear_beta hκ hf hf'
    have hinv : (κ / 256)⁻¹ = 256 / κ := by rw [inv_div]
    rw [hinv]
    exact hpoinc
  · intro κ hκ
    have hceil := su2_radial_global_lsi_antipodal_ceiling hκ
    refine ⟨hceil, ?_, ?_⟩
    · intro ρ hρ hlsi
      rcases hceil with ⟨f, f', hf, hf', hent_pos, hbd⟩
      have h1 := hlsi f f' hf hf'
      have h2 : ρ * TwoScaleConditionalLSIStep.relEntropy (su2RadialMeasure κ) (fun θ => (f θ) ^ 2) ≤
          2 * ∫ θ, (f' θ) ^ 2 ∂(su2RadialMeasure κ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 hρ.le
        have hrew : ρ * ((2 / ρ) * ∫ θ, (f' θ) ^ 2 ∂(su2RadialMeasure κ)) =
            2 * ∫ θ, (f' θ) ^ 2 ∂(su2RadialMeasure κ) := by
          field_simp [hρ.ne']
        linarith
      exact le_of_mul_le_mul_right (h2.trans hbd) hent_pos
    · intro hbig; linarith

/-! ## Part 4: Concrete Non-Vacuity Witnesses (`N = 2`, `L = 2`, `β = 10`, `κ = 30`) & Master Theorem -/

/-- Concrete non-vacuity witnesses instantiating all four pillars at `N = 2`, `L = 2` (`box22`),
    `β = 10`, `κ = 30` (and `β = 1 / 24 < 4 / 48` for `YM-W806` strong-coupling gap). -/
theorem concrete_nonvacuity_witnesses_poincare_hs :
    -- (1) Concrete 4D chromatic Law of Total Variance at N = 2, L = 2, β = 10
    (∀ (c : Fin 4 × Bool) (F : FiniteBoxConfig 2 box22 → ℝ), Continuous F →
      ZegarlinskiDobrushinLSI.boxWilsonVar 2 10 box22 F =
        (∫ U_c : CoarseConfig 2 box22 c,
          probVar (chromaticFluctKernel 2 10 box22 c U_c)
            (fun U_f => F (mergeChromaticConfig U_c U_f))
          ∂(chromaticCoarseMarginal 2 10 box22 c)) +
        probVar (chromaticCoarseMarginal 2 10 box22 c)
          (fun U_c => ∫ U_f : FluctConfig 2 box22 c,
            F (mergeChromaticConfig U_c U_f) ∂(chromaticFluctKernel 2 10 box22 c U_c))) ∧
    -- (2) Concrete κ = 30 SU(2) global radial Poincaré gap ≥ 15 / 128 vs O(1) global LSI ceiling ≤ 10^9
    ((∀ (f f' : ℝ → ℝ),
        (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt f (f' θ) θ) →
        ContinuousOn f' (Set.Icc (0 : ℝ) Real.pi) →
        probVar (su2RadialMeasure 30) f ≤
          (15 / 128 : ℝ)⁻¹ * ∫ θ, (f' θ) ^ 2 ∂(su2RadialMeasure 30)) ∧
      (∃ (f f' : ℝ → ℝ),
        (∀ θ : ℝ, HasDerivAt f (f' θ) θ) ∧ Continuous f' ∧
        0 < TwoScaleConditionalLSIStep.relEntropy (su2RadialMeasure 30) (fun θ => (f θ) ^ 2) ∧
        2 * ∫ θ, (f' θ) ^ 2 ∂(su2RadialMeasure 30) ≤
          (10 : ℝ) ^ 9 * TwoScaleConditionalLSIStep.relEntropy (su2RadialMeasure 30) (fun θ => (f θ) ^ 2))) ∧
    -- (3) Concrete effective two-scale Poincaré & 2×2 block Schur-complement numerical witnesses at κ = 30
    (twoScaleEffPoincareConst (1 / 10 : ℝ) (30 / 256 : ℝ) 2 (1 / 10 : ℝ) = 1 / 20 ∧
      0 < schurMinEig 1 (30 / 256 : ℝ) (1 / 4 : ℝ) ∧
      (29 / 31 : ℝ) ≤ schurMinEig 1 30 1) ∧
    -- (4) Concrete YM-W806 witnesses on box22 (N = 2): strong-coupling gap 1/4 at β = 1/24 & all-β core density at β = 10
    ((∀ (F : FiniteBoxConfig 2 box22 → ℝ), SUNHaarPoincareTensor.IsBoxC1 2 box22 F →
        ZegarlinskiDobrushinLSI.boxWilsonVar 2 (1 / 24) box22 F ≤
          (1 / 4 : ℝ)⁻¹ *
            ∫ U, SUNHaarPoincareTensor.boxGamma 2 box22 F U
              ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure 2 (1 / 24) box22)) ∧
      (∀ (f : FiniteBoxConfig 2 box22 → ℝ), Continuous f →
        (∫ U, f U ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure 2 10 box22) = 0) →
        ∀ (ε : ℝ), 0 < ε →
          ∃ (d : ℕ) (v : SUNHaarPoincareTensor.BoxPolyDegLe 2 box22 d),
            ∫ U, (-WilsonHessianBakryEmery.wilsonLangevinOp 10 box22
              (SUNHaarPoincareTensor.evalBoxPoly v) U - f U) ^ 2
              ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure 2 10 box22) < ε ^ 2)) := by
  have hbridge := su2_poincare_vs_lsi_antipodal_bypass_bridge
  refine ⟨fun c F hF => boxWilsonVar_chromatic_law_of_total_variance 2 10 box22 c F hF,
    ⟨?_, (hbridge.2.1 30 (by norm_num)).1⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro f f' hf hf'
    have h30 := hbridge.1 30 (by norm_num) f f' hf hf'
    have hnum : (30 / 256 : ℝ) = 15 / 128 := by norm_num
    rwa [hnum] at h30
  · unfold twoScaleEffPoincareConst
    norm_num
  · exact schurMinEig_pos (by norm_num) (by norm_num) (by norm_num)
  · have hrat := schurMinEig_ge_rational (lam_c := 1) (lam_f := 30) (M := 1)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at hrat
    exact hrat
  · intro F hF
    have hsc := hbridge.2.2.2.1 2 (by norm_num) box22 (1 / 24) (by norm_num) (by norm_num) F hF
    have hgap : (((2 : ℕ) : ℝ) / 4 - 12 * (1 / 24 : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 4 := by norm_num
    rwa [hgap] at hsc
  · exact hbridge.2.2.1 2 (by norm_num) box22 10 (by norm_num)

/-- **Master Statement (`[Two-Scale Step]`, `Stmt_TwoScalePoincareHSBridge4D`)**:
    Strictly universe-0 (`Prop`, using concrete `Type`, zero `Type*`) packaging:
    1. Abstract Law of Total Variance & Two-Scale Conditional Poincaré Decomposition with exact
       closed-form spectral gap `twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y > 0`;
    2. Witten–Helffer–Sjöstrand `2 × 2` Block Schur Complement Coercivity, large-`β` decoupling
       (`M² / (c_f * β) → 0`, `schurMinEig lam_c (c_f * β) M → lam_c`), and finite-dimensional
       Helffer–Sjöstrand variance bound `Var(f) ≤ (schurMinEig lam_c lam_f M)⁻¹ E[Γ(f)]`;
    3. Concrete 4D `boxWilsonMeasure N β Λ` chromatic Law of Total Variance, zero-loss
       `(|Λ|, N)`-uniform product fiber Poincaré tensorization, and two-scale global Poincaré;
    4. Antipodal-cap bypass (`SU(2)` global `[0, π]` linear-`β` Poincaré vs `O(1)` global LSI
       ceiling) bridged directly to `YM-W806` (all-`β` Langevin core density + strong-coupling
       `0 ≤ β < N² / 48` 4D Wilson Poincaré & weighted Helffer–Sjöstrand decay) + concrete
       `N = 2, L = 2, β = 10, κ = 30` witnesses. -/
def Stmt_TwoScalePoincareHSBridge4D : Prop :=
  -- (1) Abstract Law of Total Variance & Two-Scale Conditional Poincaré Decomposition (universe-0)
  ((∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
      (μ_X : Measure X) [IsProbabilityMeasure μ_X]
      (κ : X → Measure Y) [∀ x, IsProbabilityMeasure (κ x)]
      (f : X × Y → ℝ),
      (∫ p, f p ∂μ = ∫ x, (∫ y, f (x, y) ∂(κ x)) ∂μ_X) →
      (∫ p, (f p) ^ 2 ∂μ = ∫ x, (∫ y, (f (x, y)) ^ 2 ∂(κ x)) ∂μ_X) →
      Integrable f μ →
      Integrable (fun p => (f p) ^ 2) μ →
      (∀ x, Integrable (fun y => f (x, y)) (κ x)) →
      (∀ x, Integrable (fun y => (f (x, y)) ^ 2) (κ x)) →
      Integrable (fun x => ∫ y, f (x, y) ∂(κ x)) μ_X →
      Integrable (fun x => (∫ y, f (x, y) ∂(κ x)) ^ 2) μ_X →
      Integrable (fun x => ∫ y, (f (x, y)) ^ 2 ∂(κ x)) μ_X →
      probVar μ f =
        (∫ x, probVar (κ x) (fun y => f (x, y)) ∂μ_X) +
        probVar μ_X (fun x => ∫ y, f (x, y) ∂(κ x))) ∧
    (∀ (lam_coarse lam_fluct C_X C_Y : ℝ),
      0 < lam_coarse → 0 < lam_fluct → 0 < C_X → 0 ≤ C_Y →
      0 < twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y ∧
      twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y ≤ lam_coarse / C_X ∧
      twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y ≤ lam_fluct)) ∧
  -- (2) Witten–Helffer–Sjöstrand 2×2 Block Schur Complement Coercivity, Large-β Decoupling & HS Variance Bound
  ((∀ (d_c d_f : ℕ)
      (H_cc : EuclideanSpace ℝ (Fin d_c) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_c))
      (H_cf : EuclideanSpace ℝ (Fin d_f) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_c))
      (H_ff : EuclideanSpace ℝ (Fin d_f) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_f))
      (lam_c lam_f M : ℝ),
      0 < lam_c → 0 < lam_f → 0 ≤ M → M ^ 2 < lam_c * lam_f →
      (∀ u_c, lam_c * ‖u_c‖ ^ 2 ≤ inner ℝ u_c (H_cc u_c)) →
      (∀ u_f, lam_f * ‖u_f‖ ^ 2 ≤ inner ℝ u_f (H_ff u_f)) →
      (∀ u_c u_f, |inner ℝ u_c (H_cf u_f)| ≤ M * ‖u_c‖ * ‖u_f‖) →
      0 < schurMinEig lam_c lam_f M ∧
      (∀ u_c u_f,
        (lam_c - M ^ 2 / lam_f) * ‖u_c‖ ^ 2 ≤ blockQuadForm H_cc H_cf H_ff u_c u_f ∧
        schurMinEig lam_c lam_f M * (‖u_c‖ ^ 2 + ‖u_f‖ ^ 2) ≤ blockQuadForm H_cc H_cf H_ff u_c u_f)) ∧
    (∀ (lam_c M c_f : ℝ), 0 < lam_c → 0 ≤ M → 0 < c_f →
      Tendsto (fun β : ℝ => M ^ 2 / (c_f * β)) atTop (𝓝 0) ∧
      Tendsto (fun β : ℝ => schurMinEig lam_c (c_f * β) M) atTop (𝓝 lam_c)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (d_c d_f : ℕ)
      (H_cc : EuclideanSpace ℝ (Fin d_c) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_c))
      (H_cf : EuclideanSpace ℝ (Fin d_f) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_c))
      (H_ff : EuclideanSpace ℝ (Fin d_f) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_f))
      (lam_c lam_f M : ℝ),
      0 < lam_c → 0 < lam_f → 0 ≤ M → M ^ 2 < lam_c * lam_f →
      (∀ u_c, lam_c * ‖u_c‖ ^ 2 ≤ inner ℝ u_c (H_cc u_c)) →
      (∀ u_f, lam_f * ‖u_f‖ ^ 2 ≤ inner ℝ u_f (H_ff u_f)) →
      (∀ u_c u_f, |inner ℝ u_c (H_cf u_f)| ≤ M * ‖u_c‖ * ‖u_f‖) →
      ∀ (f : Ω → ℝ) (Γ : (Ω → ℝ) → Ω → ℝ)
        (g_c v_c : EuclideanSpace ℝ (Fin d_c)) (g_f v_f : EuclideanSpace ℝ (Fin d_f)),
        probVar μ f = inner ℝ g_c v_c + inner ℝ g_f v_f →
        blockQuadForm H_cc H_cf H_ff v_c v_f ≤ probVar μ f →
        ‖g_c‖ ^ 2 + ‖g_f‖ ^ 2 = ∫ ω, Γ f ω ∂μ →
        probVar μ f ≤ (schurMinEig lam_c lam_f M)⁻¹ * ∫ ω, Γ f ω ∂μ)) ∧
  -- (3) Concrete 4D boxWilsonMeasure Chromatic Total Variance, Zero-Loss Tensorization & Two-Scale Poincaré
  ((∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (c : Fin 4 × Bool)
      (F : FiniteBoxConfig N Λ → ℝ), Continuous F →
      ZegarlinskiDobrushinLSI.boxWilsonVar N β Λ F =
        (∫ U_c : CoarseConfig N Λ c,
          probVar (chromaticFluctKernel N β Λ c U_c)
            (fun U_f => F (mergeChromaticConfig U_c U_f))
          ∂(chromaticCoarseMarginal N β Λ c)) +
        probVar (chromaticCoarseMarginal N β Λ c)
          (fun U_c => ∫ U_f : FluctConfig N Λ c,
            F (mergeChromaticConfig U_c U_f) ∂(chromaticFluctKernel N β Λ c U_c))) ∧
    (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (c : Fin 4 × Bool)
      (U_c : CoarseConfig N Λ c) (lam_fluct : ℝ), 0 < lam_fluct →
      (∀ e : FluctLink Λ c,
        SatisfiesSingleLinkFiberPoincare N
          (singleLinkFiberMeasure N β (coarseStapleSum N Λ c U_c e)) lam_fluct) →
      SatisfiesProdFiberPoincare N (chromaticFluctKernel N β Λ c U_c) lam_fluct) ∧
    (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (c : Fin 4 × Bool)
      (lam_coarse lam_fluct C_X C_Y : ℝ),
      0 < lam_coarse → 0 < lam_fluct → 0 < C_X → 0 ≤ C_Y →
      ∀ (Γ_X_coarse : (CoarseConfig N Λ c → ℝ) → CoarseConfig N Λ c → ℝ)
        (f : FiniteBoxConfig N Λ → ℝ),
        SUNHaarPoincareTensor.IsBoxC1 N Λ f →
        (∀ (U_c : CoarseConfig N Λ c) (e : FluctLink Λ c),
          SatisfiesSingleLinkFiberPoincare N
            (singleLinkFiberMeasure N β (coarseStapleSum N Λ c U_c e)) lam_fluct) →
        (probVar (chromaticCoarseMarginal N β Λ c)
          (fun U_c => ∫ U_f, f (mergeChromaticConfig U_c U_f)
            ∂(chromaticFluctKernel N β Λ c U_c)) ≤
          lam_coarse⁻¹ *
            ∫ U_c, Γ_X_coarse (fun Z => ∫ U_f, f (mergeChromaticConfig Z U_f)
              ∂(chromaticFluctKernel N β Λ c Z)) U_c ∂(chromaticCoarseMarginal N β Λ c)) →
        Integrable
          (fun U_c => Γ_X_coarse (fun Z => ∫ U_f, f (mergeChromaticConfig Z U_f)
            ∂(chromaticFluctKernel N β Λ c Z)) U_c) (chromaticCoarseMarginal N β Λ c) →
        (∀ U_c : CoarseConfig N Λ c,
          Γ_X_coarse (fun Z => ∫ U_f, f (mergeChromaticConfig Z U_f)
            ∂(chromaticFluctKernel N β Λ c Z)) U_c ≤
          C_X * (∫ U_f, chromaticCoarseGamma N Λ c f (mergeChromaticConfig U_c U_f)
            ∂(chromaticFluctKernel N β Λ c U_c)) +
          C_Y * (∫ U_f, chromaticFluctGamma N Λ c f (mergeChromaticConfig U_c U_f)
            ∂(chromaticFluctKernel N β Λ c U_c))) →
        ZegarlinskiDobrushinLSI.boxWilsonVar N β Λ f ≤
          (twoScaleEffPoincareConst lam_coarse lam_fluct C_X C_Y)⁻¹ *
            ∫ U, SUNHaarPoincareTensor.boxGamma N Λ f U
              ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ))) ∧
  -- (4) SU(2) Antipodal-Cap Bypass Bridge + YM-W806 Core Density & Strong-Coupling HS Decay + Concrete Witnesses
  ((∀ (κ : ℝ), 1 ≤ κ → ∀ (f f' : ℝ → ℝ),
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt f (f' θ) θ) →
      ContinuousOn f' (Set.Icc (0 : ℝ) Real.pi) →
      probVar (su2RadialMeasure κ) f ≤
        (κ / 256)⁻¹ * ∫ θ, (f' θ) ^ 2 ∂(su2RadialMeasure κ)) ∧
    (∀ (κ : ℝ), 12 ≤ κ →
      ∃ (f f' : ℝ → ℝ),
        (∀ θ : ℝ, HasDerivAt f (f' θ) θ) ∧ Continuous f' ∧
        0 < TwoScaleConditionalLSIStep.relEntropy (su2RadialMeasure κ) (fun θ => (f θ) ^ 2) ∧
        2 * ∫ θ, (f' θ) ^ 2 ∂(su2RadialMeasure κ) ≤
          (10 : ℝ) ^ 9 * TwoScaleConditionalLSIStep.relEntropy (su2RadialMeasure κ) (fun θ => (f θ) ^ 2)) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β →
      ∀ (f : FiniteBoxConfig N Λ → ℝ), Continuous f →
        (∫ U, f U ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) = 0) →
        ∀ (ε : ℝ), 0 < ε →
          ∃ (d : ℕ) (v : SUNHaarPoincareTensor.BoxPolyDegLe N Λ d),
            ∫ U, (-WilsonHessianBakryEmery.wilsonLangevinOp β Λ (SUNHaarPoincareTensor.evalBoxPoly v) U - f U) ^ 2
              ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) < ε ^ 2) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β → β < (N : ℝ) ^ 2 / 48 →
      ∀ (F : FiniteBoxConfig N Λ → ℝ), SUNHaarPoincareTensor.IsBoxC1 N Λ F →
        ZegarlinskiDobrushinLSI.boxWilsonVar N β Λ F ≤
          ((N : ℝ) / 4 - 12 * β / (N : ℝ))⁻¹ *
            ∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U
              ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ)) ∧
    (twoScaleEffPoincareConst (1 / 10 : ℝ) (30 / 256 : ℝ) 2 (1 / 10 : ℝ) = 1 / 20 ∧
      0 < schurMinEig 1 (30 / 256 : ℝ) (1 / 4 : ℝ) ∧
      (29 / 31 : ℝ) ≤ schurMinEig 1 30 1))

/-- **Master Theorem (`[Two-Scale Step]`)**:
    Complete machine-checked proof of `Stmt_TwoScalePoincareHSBridge4D`. -/
theorem two_scale_poincare_hs_bridge_4d : Stmt_TwoScalePoincareHSBridge4D := by
  have hbridge := su2_poincare_vs_lsi_antipodal_bypass_bridge
  have hwit := concrete_nonvacuity_witnesses_poincare_hs
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨hbridge.1, fun κ hκ => (hbridge.2.1 κ hκ).1, hbridge.2.2.1, hbridge.2.2.2.1, hwit.2.2.1⟩⟩
  · intro X Y _ _ μ _ μ_X _ κ _ f h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact var_law_of_total_variance μ μ_X κ f h1 h2 h3 h4 h5 h6 h7 h8 h9
  · intro lam_coarse lam_fluct C_X C_Y hlamc hlamf hCX hCY
    exact ⟨twoScaleEffPoincareConst_pos hlamc hlamf hCX hCY,
      twoScaleEffPoincareConst_le_coarse,
      twoScaleEffPoincareConst_le_fluct hlamc hlamf hCY⟩
  · intro d_c d_f H_cc H_cf H_ff lam_c lam_f M hlamc hlamf hM hdet hcc hff hcf
    have hblk := block_hs_schur_complement_poincare H_cc H_cf H_ff hlamc hlamf hM hdet hcc hff hcf
    exact ⟨hblk.1, fun u_c u_f => ⟨(hblk.2 u_c u_f).1, (hblk.2 u_c u_f).2.1⟩⟩
  · intro lam_c M c_f _ _ hcf
    have hdec := schur_feedback_antitone_and_large_beta_decoupling (lam_c := lam_c) (M := M) hcf
    exact ⟨hdec.2.2.2.1, hdec.2.2.2.2⟩
  · intro Ω _ μ d_c d_f H_cc H_cf H_ff lam_c lam_f M hlamc hlamf hM hdet hcc hff hcf
      f Γ g_c v_c g_f v_f hrep hW hDir
    exact var_le_schur_inv_grad_euclidean μ H_cc H_cf H_ff hlamc hlamf hM hdet hcc hff hcf
      f Γ g_c v_c g_f v_f hrep hW hDir
  · intro N β Λ c F hF
    exact boxWilsonVar_chromatic_law_of_total_variance N β Λ c F hF
  · intro N β Λ c U_c lam_fluct hlamf hfib
    exact chromaticFluctKernel_prod_poincare β Λ c U_c hlamf hfib
  · intro N β Λ c lam_coarse lam_fluct C_X C_Y hlamc hlamf hCX hCY Γ_X_coarse f hf hfib hPc hint hgc
    exact boxWilson_two_scale_chromatic_poincare β Λ c hlamc hlamf hCX hCY Γ_X_coarse f hf
      hfib hPc hint hgc

end YangMillsMassGap.Research.TwoScalePoincareHSBridge4D

end
