import YangMillsMassGap.Defs
import YangMillsMassGap.Research.UniversalSingleScalePiFluxCeiling
import YangMillsMassGap.Research.SUNSharpUnconditionalLSI
import YangMillsMassGap.Research.OstrowskiReichOttoReznikoffLSI
import YangMillsMassGap.Research.CesiMultiscaleQuasiFactorization
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# `[Two-Scale Step]` Two-Scale Conditional LSI Decomposition, Decimated `SU(N)` Cell Curvature, and Explicit `π`-Flux Saddle Bypass

This module executes Track A of the Post-Single-Scale Pivot Directive by establishing four
rigorous, self-contained results together with explicit `(N = 2, β = 10)` non-vacuity witnesses
and an abelian `U(1)` super-filter honesty lemma:

1. **Abstract Two-Scale Conditional LSI Decomposition (Ledoux / Otto–Reznikoff)**:
   On arbitrary measurable spaces `(X, Y)` equipped with a probability measure `μ` disintegrating
   into a coarse marginal `μ_X` and conditional family `κ x`, proves the exact entropy chain rule
   `relEntropy μ g = ∫ x, relEntropy (κ x) (g(x, ·)) ∂μ_X + relEntropy μ_X (E_κ g)` and the
   exact two-scale conditional LSI composition theorem with closed-form effective constant
   `γ_eff = min (γ_fluct / (1 + (γ_fluct / γ_coarse) * C_Y)) (γ_coarse / C_X) > 0`,
   together with its Young-inequality square-root gradient-coupling corollary.
2. **Large-`β` Conditional Fluctuation Curvature Positivity on a Decimated `SU(N)` Cell**:
   For a single fluctuation link `V : SUN N` coupled to `k ≥ 1` coarse staples `S_j : SUN N`
   (including the 2-plaquette cell `V * S₁`, `V⁻¹ * S₂`), proves the exact Riemannian Hessian
   along left-invariant geodesics and establishes that in the small-field neighborhood
   `‖W_j - I‖_F ≤ δ < 1` (equivalently `Re Tr(W_j) ≥ N - δ² / 2`), the conditional Bakry–Émery
   curvature grows linearly in `β`:
   `Ric_{SU(N)} + Hess_V(S_cond) ≥ (N / 4 + k (1 - δ) / 2 · (β / N)) g₁`.
   Conversely, at a coarse `π`-flux background (`W_j = -I` for even `N ≥ 2`, or `W_j = Z_N` for
   all `N ≥ 2`), the 2-plaquette conditional Hessian equals `-(β / N) g₁`, turning `Ric + Hess < 0`
   for all `β > N² / 4` and demonstrating why large-field suppression is strictly necessary.
3. **Explicit `π`-Flux Saddle Bypass Model (Single-Scale BE Fails, Two-Scale LSI Succeeds)**:
   Proves the unconditional 1D Gross Gaussian LSI (`Ent_{γ₁}(f²) ≤ 2 ∫ (f')² dγ₁`) via the
   Ornstein–Uhlenbeck semigroup and rotation invariance of `γ₁ × γ₁`, then analyzes the concrete
   2-variable coupled cosine-saddle Gibbs measure `H_β(x, y) = (1/2) x² + (β/2) (y - cos x)²`
   on `ℝ × ℝ`. At the `π`-flux saddle `(π, 0)`, the exact 2×2 Hessian is `diag(1 - β, β)`, so
   single-scale Bakry–Émery strictly fails for all `β > 1` (`λ_min = -9` at `β = 10`). Yet the
   exact disintegration `μ_X = N(0, 1)`, `κ_x = N(cos x, β⁻¹)` satisfies Part 1's two-scale
   conditional LSI hypotheses with `γ_coarse = 1`, `γ_fluct = β`, `C_X = C_Y = 2`, proving global
   LSI with uniform constant `γ_eff(β) = β / (1 + 2 β) > 0` for all `β > 0`.
4. **Explicit `(N = 2, β = 10)` Non-Vacuity Witnesses & Dual Super-Filter Honesty Lemma**:
   Instantiates Parts 1–3 alongside the frozen `YM-W820` single-scale ceiling at `N = 2, β = 10`,
   and proves explicitly that the linear `O(β)` small-field conditional fluctuation curvature growth
   of Part 2 holds identically for abelian `U(1)` (`S¹`, where `Ric = 0`).

## Boundary Conditions, Coupling Regimes & `(Λ, N)`-Uniformity
- **Part 1 (Abstract Two-Scale LSI)**: arbitrary measurable spaces `(X, Y)`; no boundary topology
  assumption; dimension-free closed-form effective constant `γ_eff`.
- **Part 2 (Decimated `SU(N)` Cell)**: finite-dimensional single-link open cell with `k ≥ 1`
  fixed coarse boundary staples; large-`β` weak-coupling regime on the small-field neighborhood
  `‖W_j - I‖_F ≤ δ < 1`; fixed-cell curvature scales as `N / 4 + c (β / N)` (`O(β / N)` per
  staple at fixed `N ≥ 2`), while `π`-flux large-field backgrounds yield `-(β / N)` for `k = 2`.
- **Part 3 (Coupled Cosine-Saddle Model)**: 2-variable continuous model on `ℝ × ℝ` (`d = 2`);
  all `β > 0` for global two-scale LSI (`γ_eff(β) = β / (1 + 2 β)`), and all `β > 1` for
  single-scale Bakry–Émery failure at the `π`-flux saddle `(π, 0)`.
- **Scope Honesty (4D `U(1)` / 5D `SU(N)` Super-Filters)**: small-field conditional fluctuation
  curvature positivity (`γ_fluct ~ β`) holds identically in abelian `U(1)` and does not by itself
  establish coarse-marginal LSI (`γ_coarse`) or large-field suppression in 4D lattice Yang–Mills.
-/

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology YangMillsMassGap

namespace YangMillsMassGap.Research.TwoScaleConditionalLSIStep

open ChatterjeeRecursion BakryEmerySUN WilsonHessianBakryEmery
open UniversalSingleScalePiFluxCeiling SUNSharpUnconditionalLSI
open OstrowskiReichOttoReznikoffLSI CesiMultiscaleQuasiFactorization

/-! ## Section 1: Abstract Two-Scale Conditional LSI Decomposition (Ledoux / Otto–Reznikoff) -/

/-- Standard relative entropy functional on an arbitrary probability space `(Ω, ν)`:
    `Ent_ν(g) = ∫ g log g dν - (∫ g dν) log (∫ g dν)`. -/
def relEntropy {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (g : Ω → ℝ) : ℝ :=
  (∫ ω, g ω * Real.log (g ω) ∂ν) - (∫ ω, g ω ∂ν) * Real.log (∫ ω, g ω ∂ν)

/-- Exact definitional alignment between `relEntropy` and `SUNHaarPoincareTensor.boxEntropy`. -/
lemma relEntropy_eq_boxEntropy {N : ℕ} (Λ : SymmetricBox) (μ : Measure (FiniteBoxConfig N Λ))
    (g : FiniteBoxConfig N Λ → ℝ) :
    relEntropy μ g = SUNHaarPoincareTensor.boxEntropy N Λ μ g := rfl

/-- Exact definitional alignment between `relEntropy` and `OstrowskiReichOttoReznikoffLSI.sunMeasureEntropy`. -/
lemma relEntropy_eq_sunMeasureEntropy {N : ℕ} (μ : Measure (SUN N)) (g : SUN N → ℝ) :
    relEntropy μ g = OstrowskiReichOttoReznikoffLSI.sunMeasureEntropy N μ g := rfl

private lemma sq_le_sq_of_abs_le {x M : ℝ} (h : |x| ≤ M) : x ^ 2 ≤ M ^ 2 := by
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

/-- Nonnegativity of `relEntropy ν g` for any nonnegative `g` with `g, g log g ∈ L¹(ν)` on a
    probability space `(Ω, ν)`, via `CesiMultiscaleQuasiFactorization.mul_log_sub_add_one_nonneg`. -/
theorem relEntropy_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {g : Ω → ℝ}
    (hg_nn : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g ν)
    (hglog_int : Integrable (fun ω => g ω * Real.log (g ω)) ν) :
    0 ≤ relEntropy ν g := by
  set m : ℝ := ∫ ω, g ω ∂ν
  have hm_nn : 0 ≤ m := integral_nonneg hg_nn
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have hae : g =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hm0.symm
    have hae_log : (fun ω => g ω * Real.log (g ω)) =ᵐ[ν] fun _ => (0 : ℝ) := by
      filter_upwards [hae] with ω hω
      simp [hω]
    unfold relEntropy
    rw [integral_congr_ae hae_log, integral_zero]
    change 0 ≤ 0 - m * Real.log m
    rw [← hm0]
    simp
  · have hpt : ∀ ω, 0 ≤ g ω * Real.log (g ω / m) - g ω + m := by
      intro ω
      have h1 := mul_log_sub_add_one_nonneg (div_nonneg (hg_nn ω) hm_pos.le)
      have hmul := mul_nonneg hm_pos.le h1
      have hrew : m * (g ω / m * Real.log (g ω / m) - g ω / m + 1) =
          g ω * Real.log (g ω / m) - g ω + m := by
        field_simp [hm_pos.ne']
      linarith
    have heq_fun : (fun ω => g ω * Real.log (g ω / m) - g ω + m) =
        fun ω => (g ω * Real.log (g ω) - (Real.log m + 1) * g ω) + m := by
      funext ω
      rcases eq_or_lt_of_le (hg_nn ω) with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div hpos.ne' hm_pos.ne']
        ring
    have hint : Integrable (fun ω => g ω * Real.log (g ω) - (Real.log m + 1) * g ω) ν :=
      hglog_int.sub (hg_int.const_mul (Real.log m + 1))
    have hnn : 0 ≤ ∫ ω, (g ω * Real.log (g ω / m) - g ω + m) ∂ν := integral_nonneg hpt
    rw [heq_fun, integral_add hint (integrable_const m),
      integral_sub hglog_int (hg_int.const_mul (Real.log m + 1)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    unfold relEntropy
    change 0 ≤ (∫ ω, g ω * Real.log (g ω) ∂ν) - m * Real.log m
    have hm_def : ∫ ω, g ω ∂ν = m := rfl
    rw [hm_def] at hnn
    linarith

/-- **Exact Two-Scale Entropy Chain Rule (Disintegration Identity)**:
    Whenever `μ` disintegrates into marginal `μ_X` on `X` and conditional kernels `κ x` on `Y`
    on `g` and `g log g`,
    `relEntropy μ g = ∫ x, relEntropy (κ x) (fun y => g (x, y)) ∂μ_X + relEntropy μ_X (E_κ g)`. -/
theorem relEntropy_chain_rule {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) (μ_X : Measure X) (κ : X → Measure Y) (g : X × Y → ℝ)
    (hdisint_g : ∫ p, g p ∂μ = ∫ x, (∫ y, g (x, y) ∂(κ x)) ∂μ_X)
    (hdisint_glog : ∫ p, g p * Real.log (g p) ∂μ =
      ∫ x, (∫ y, g (x, y) * Real.log (g (x, y)) ∂(κ x)) ∂μ_X)
    (hint_cond_log : Integrable (fun x => ∫ y, g (x, y) * Real.log (g (x, y)) ∂(κ x)) μ_X)
    (hint_bar_log : Integrable
      (fun x => (∫ y, g (x, y) ∂(κ x)) * Real.log (∫ y, g (x, y) ∂(κ x))) μ_X) :
    relEntropy μ g =
      (∫ x, relEntropy (κ x) (fun y => g (x, y)) ∂μ_X) +
      relEntropy μ_X (fun x => ∫ y, g (x, y) ∂(κ x)) := by
  unfold relEntropy
  rw [integral_sub hint_cond_log hint_bar_log, hdisint_glog, hdisint_g]
  ring

/-- Closed-form effective LSI constant produced by the Ledoux / Otto–Reznikoff two-scale
    conditional LSI decomposition:
    `γ_eff = min (γ_fluct / (1 + (γ_fluct / γ_coarse) * C_Y)) (γ_coarse / C_X)`. -/
def twoScaleEffLSIConst (γ_coarse γ_fluct C_X C_Y : ℝ) : ℝ :=
  min (γ_fluct / (1 + (γ_fluct / γ_coarse) * C_Y)) (γ_coarse / C_X)

lemma twoScaleEffLSIConst_pos {γ_coarse γ_fluct C_X C_Y : ℝ}
    (hγc : 0 < γ_coarse) (hγf : 0 < γ_fluct) (hCX : 0 < C_X) (hCY : 0 ≤ C_Y) :
    0 < twoScaleEffLSIConst γ_coarse γ_fluct C_X C_Y := by
  unfold twoScaleEffLSIConst
  have hden : 0 < 1 + (γ_fluct / γ_coarse) * C_Y := by
    have : 0 ≤ (γ_fluct / γ_coarse) * C_Y := mul_nonneg (div_pos hγf hγc).le hCY
    linarith
  exact lt_min (div_pos hγf hden) (div_pos hγc hCX)

/-- Zero-loss product specialization: when `C_X = 1` and `C_Y = 0` (decoupled product),
    `twoScaleEffLSIConst γ_coarse γ_fluct 1 0 = min γ_fluct γ_coarse`. -/
lemma twoScaleEffLSIConst_product (γ_coarse γ_fluct : ℝ) :
    twoScaleEffLSIConst γ_coarse γ_fluct 1 0 = min γ_fluct γ_coarse := by
  unfold twoScaleEffLSIConst
  simp

/-- **Abstract Two-Scale Conditional LSI Decomposition Theorem (Ledoux / Otto–Reznikoff)**:
    Let `μ` on `X × Y` disintegrate into marginal `μ_X` and conditional measures `κ x`, with
    nonnegative squared gradients `Γ_X, Γ_Y` on `X × Y` (total `Γ = Γ_X + Γ_Y`) and coarse
    squared gradient `Γ_X_coarse` on `X`. For an observable `f : X × Y → ℝ` with conditional
    `L²`-projection `f_bar(x) := √(∫ f(x, y)² dκ_x)`:
    if every `κ x` satisfies `LSI(γ_fluct)`, the coarse marginal `μ_X` satisfies `LSI(γ_coarse)`
    on `f_bar`, and the conditional-expectation gradient coupling holds
    `Γ_X_coarse f_bar x ≤ C_X · E_{κ_x}[Γ_X f] + C_Y · E_{κ_x}[Γ_Y f]`,
    then `μ` satisfies global `LSI(γ_eff)` with
    `γ_eff = min (γ_fluct / (1 + (γ_fluct / γ_coarse) * C_Y)) (γ_coarse / C_X) > 0`. -/
theorem two_scale_conditional_lsi_decomposition
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) (μ_X : Measure X) (κ : X → Measure Y)
    (Γ_X Γ_Y : (X × Y → ℝ) → X × Y → ℝ) (Γ_X_coarse : (X → ℝ) → X → ℝ)
    {γ_coarse γ_fluct C_X C_Y : ℝ}
    (hγc : 0 < γ_coarse) (hγf : 0 < γ_fluct) (hCX : 0 < C_X) (hCY : 0 ≤ C_Y)
    (f : X × Y → ℝ)
    -- Disintegration identities for `f²`, `f² log(f²)`, `Γ_X f`, and `Γ_Y f`.
    (hdisint_f2 : ∫ p, (f p) ^ 2 ∂μ = ∫ x, (∫ y, (f (x, y)) ^ 2 ∂(κ x)) ∂μ_X)
    (hdisint_f2log : ∫ p, (f p) ^ 2 * Real.log ((f p) ^ 2) ∂μ =
      ∫ x, (∫ y, (f (x, y)) ^ 2 * Real.log ((f (x, y)) ^ 2) ∂(κ x)) ∂μ_X)
    (hdisint_GX : ∫ p, Γ_X f p ∂μ = ∫ x, (∫ y, Γ_X f (x, y) ∂(κ x)) ∂μ_X)
    (hdisint_GY : ∫ p, Γ_Y f p ∂μ = ∫ x, (∫ y, Γ_Y f (x, y) ∂(κ x)) ∂μ_X)
    -- Nonnegativity and integrability hypotheses.
    (hGX_nn : ∀ p, 0 ≤ Γ_X f p) (hGY_nn : ∀ p, 0 ≤ Γ_Y f p)
    (hGX_int : Integrable (Γ_X f) μ) (hGY_int : Integrable (Γ_Y f) μ)
    (hint_cond_log : Integrable
      (fun x => ∫ y, (f (x, y)) ^ 2 * Real.log ((f (x, y)) ^ 2) ∂(κ x)) μ_X)
    (hint_bar_log : Integrable
      (fun x => (∫ y, (f (x, y)) ^ 2 ∂(κ x)) * Real.log (∫ y, (f (x, y)) ^ 2 ∂(κ x))) μ_X)
    (hint_GX_bar : Integrable (fun x => ∫ y, Γ_X f (x, y) ∂(κ x)) μ_X)
    (hint_GY_bar : Integrable (fun x => ∫ y, Γ_Y f (x, y) ∂(κ x)) μ_X)
    (hint_GX_coarse : Integrable
      (fun x => Γ_X_coarse (fun z => Real.sqrt (∫ y, (f (z, y)) ^ 2 ∂(κ z))) x) μ_X)
    -- Conditional fluctuation LSI(`γ_fluct`) on every fiber `κ x`.
    (hLSI_fluct : ∀ x : X,
      relEntropy (κ x) (fun y => (f (x, y)) ^ 2) ≤
        (2 / γ_fluct) * ∫ y, Γ_Y f (x, y) ∂(κ x))
    -- Coarse marginal LSI(`γ_coarse`) on `f_bar(x) = √(E_{κ_x}[f²])`.
    (hLSI_coarse :
      relEntropy μ_X (fun x => (Real.sqrt (∫ y, (f (x, y)) ^ 2 ∂(κ x))) ^ 2) ≤
        (2 / γ_coarse) *
          ∫ x, Γ_X_coarse (fun z => Real.sqrt (∫ y, (f (z, y)) ^ 2 ∂(κ z))) x ∂μ_X)
    -- Otto–Reznikoff / Ledoux conditional-expectation gradient coupling.
    (hgrad_coupling : ∀ x : X,
      Γ_X_coarse (fun z => Real.sqrt (∫ y, (f (z, y)) ^ 2 ∂(κ z))) x ≤
        C_X * (∫ y, Γ_X f (x, y) ∂(κ x)) + C_Y * (∫ y, Γ_Y f (x, y) ∂(κ x))) :
    relEntropy μ (fun p => (f p) ^ 2) ≤
      (2 / twoScaleEffLSIConst γ_coarse γ_fluct C_X C_Y) *
        ∫ p, (Γ_X f p + Γ_Y f p) ∂μ := by
  let f_bar : X → ℝ := fun z => Real.sqrt (∫ y, (f (z, y)) ^ 2 ∂(κ z))
  have hf_bar_sq : (fun x => (f_bar x) ^ 2) = fun x => ∫ y, (f (x, y)) ^ 2 ∂(κ x) := by
    funext x
    exact Real.sq_sqrt (integral_nonneg fun y => sq_nonneg (f (x, y)))
  have hchain := relEntropy_chain_rule μ μ_X κ (fun p => (f p) ^ 2)
    hdisint_f2 hdisint_f2log hint_cond_log hint_bar_log
  have hent_int : Integrable (fun x => relEntropy (κ x) (fun y => (f (x, y)) ^ 2)) μ_X :=
    hint_cond_log.sub hint_bar_log
  -- Step 1: Integrate conditional fluctuation LSI over `μ_X`.
  have hterm_fluct :
      ∫ x, relEntropy (κ x) (fun y => (f (x, y)) ^ 2) ∂μ_X ≤
        (2 / γ_fluct) * ∫ p, Γ_Y f p ∂μ := by
    calc ∫ x, relEntropy (κ x) (fun y => (f (x, y)) ^ 2) ∂μ_X
        ≤ ∫ x, (2 / γ_fluct) * (∫ y, Γ_Y f (x, y) ∂(κ x)) ∂μ_X :=
          integral_mono hent_int (hint_GY_bar.const_mul (2 / γ_fluct)) hLSI_fluct
      _ = (2 / γ_fluct) * ∫ x, (∫ y, Γ_Y f (x, y) ∂(κ x)) ∂μ_X := integral_const_mul _ _
      _ = (2 / γ_fluct) * ∫ p, Γ_Y f p ∂μ := by rw [hdisint_GY]
  -- Step 2: Combine coarse marginal LSI with the gradient-coupling inequality.
  have hterm_coarse :
      relEntropy μ_X (fun x => ∫ y, (f (x, y)) ^ 2 ∂(κ x)) ≤
        (2 * C_X / γ_coarse) * (∫ p, Γ_X f p ∂μ) +
        (2 * C_Y / γ_coarse) * (∫ p, Γ_Y f p ∂μ) := by
    have hcoarse_mono :
        ∫ x, Γ_X_coarse f_bar x ∂μ_X ≤
          C_X * (∫ p, Γ_X f p ∂μ) + C_Y * (∫ p, Γ_Y f p ∂μ) := by
      have hrhs_int : Integrable
          (fun x => C_X * (∫ y, Γ_X f (x, y) ∂(κ x)) + C_Y * (∫ y, Γ_Y f (x, y) ∂(κ x))) μ_X :=
        (hint_GX_bar.const_mul C_X).add (hint_GY_bar.const_mul C_Y)
      calc ∫ x, Γ_X_coarse f_bar x ∂μ_X
          ≤ ∫ x, (C_X * (∫ y, Γ_X f (x, y) ∂(κ x)) + C_Y * (∫ y, Γ_Y f (x, y) ∂(κ x))) ∂μ_X :=
            integral_mono hint_GX_coarse hrhs_int hgrad_coupling
        _ = C_X * (∫ x, (∫ y, Γ_X f (x, y) ∂(κ x)) ∂μ_X) +
            C_Y * (∫ x, (∫ y, Γ_Y f (x, y) ∂(κ x)) ∂μ_X) := by
              rw [integral_add (hint_GX_bar.const_mul C_X) (hint_GY_bar.const_mul C_Y),
                integral_const_mul, integral_const_mul]
        _ = C_X * (∫ p, Γ_X f p ∂μ) + C_Y * (∫ p, Γ_Y f p ∂μ) := by
              rw [hdisint_GX, hdisint_GY]
    rw [← hf_bar_sq]
    have hmul := mul_le_mul_of_nonneg_left hcoarse_mono (div_pos two_pos hγc).le
    have hcomb := hLSI_coarse.trans hmul
    have hring : (2 / γ_coarse) * (C_X * (∫ p, Γ_X f p ∂μ) + C_Y * (∫ p, Γ_Y f p ∂μ)) =
        (2 * C_X / γ_coarse) * (∫ p, Γ_X f p ∂μ) + (2 * C_Y / γ_coarse) * (∫ p, Γ_Y f p ∂μ) := by
      ring
    linarith
  -- Step 3: Compare both directional coefficients against `2 / γ_eff`.
  set γ_eff := twoScaleEffLSIConst γ_coarse γ_fluct C_X C_Y
  have hγ_eff_pos : 0 < γ_eff := twoScaleEffLSIConst_pos hγc hγf hCX hCY
  have hden_pos : 0 < 1 + (γ_fluct / γ_coarse) * C_Y := by
    have : 0 ≤ (γ_fluct / γ_coarse) * C_Y := mul_nonneg (div_pos hγf hγc).le hCY
    linarith
  have hcoeff_X : 2 * C_X / γ_coarse ≤ 2 / γ_eff := by
    have hle : γ_eff ≤ γ_coarse / C_X := min_le_right _ _
    have hdiv : 2 / (γ_coarse / C_X) ≤ 2 / γ_eff :=
      div_le_div_of_nonneg_left (by norm_num) hγ_eff_pos hle
    have heq : 2 / (γ_coarse / C_X) = 2 * C_X / γ_coarse := by
      field_simp [hγc.ne', hCX.ne']
    linarith
  have hcoeff_Y : 2 / γ_fluct + 2 * C_Y / γ_coarse ≤ 2 / γ_eff := by
    have hle : γ_eff ≤ γ_fluct / (1 + (γ_fluct / γ_coarse) * C_Y) := min_le_left _ _
    have hdiv : 2 / (γ_fluct / (1 + (γ_fluct / γ_coarse) * C_Y)) ≤ 2 / γ_eff :=
      div_le_div_of_nonneg_left (by norm_num) hγ_eff_pos hle
    have heq : 2 / (γ_fluct / (1 + (γ_fluct / γ_coarse) * C_Y)) =
        2 / γ_fluct + 2 * C_Y / γ_coarse := by
      field_simp [hγf.ne', hγc.ne', hden_pos.ne']
    linarith
  have hEX_nn : 0 ≤ ∫ p, Γ_X f p ∂μ := integral_nonneg hGX_nn
  have hEY_nn : 0 ≤ ∫ p, Γ_Y f p ∂μ := integral_nonneg hGY_nn
  rw [integral_add hGX_int hGY_int]
  calc relEntropy μ (fun p => (f p) ^ 2)
      = (∫ x, relEntropy (κ x) (fun y => (f (x, y)) ^ 2) ∂μ_X) +
          relEntropy μ_X (fun x => ∫ y, (f (x, y)) ^ 2 ∂(κ x)) := hchain
    _ ≤ (2 * C_X / γ_coarse) * (∫ p, Γ_X f p ∂μ) +
          (2 / γ_fluct + 2 * C_Y / γ_coarse) * (∫ p, Γ_Y f p ∂μ) := by linarith
    _ ≤ (2 / γ_eff) * (∫ p, Γ_X f p ∂μ) + (2 / γ_eff) * (∫ p, Γ_Y f p ∂μ) :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff_X hEX_nn)
            (mul_le_mul_of_nonneg_right hcoeff_Y hEY_nn)
    _ = (2 / γ_eff) * ((∫ p, Γ_X f p ∂μ) + (∫ p, Γ_Y f p ∂μ)) := by ring

/-- **Young-Inequality Square-Root Gradient-Coupling Reduction**:
    Whenever the conditional-expectation gradient satisfies the standard Otto–Reznikoff
    square-root coupling `√(Γ_X_coarse f_bar x) ≤ √(E_{κ_x}[Γ_X f]) + η √(E_{κ_x}[Γ_Y f])`
    (with `η ≥ 0`, e.g. `η = κ_cross / γ_fluct` from covariance), every `ε > 0` yields the
    linear coupling `Γ_X_coarse f_bar x ≤ (1 + ε) E_{κ_x}[Γ_X f] + (1 + ε⁻¹) η² E_{κ_x}[Γ_Y f]`. -/
lemma sqrt_gradient_coupling_to_linear {a b g η ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hε : 0 < ε)
    (hsqrt : Real.sqrt g ≤ Real.sqrt a + η * Real.sqrt b) :
    g ≤ (1 + ε) * a + (1 + ε⁻¹) * η ^ 2 * b := by
  have hsq : g ≤ (Real.sqrt a + η * Real.sqrt b) ^ 2 := by
    have h1 := mul_self_le_mul_self (Real.sqrt_nonneg g) hsqrt
    rwa [Real.mul_self_sqrt hg, ← sq] at h1
  have hyoung : (Real.sqrt a + η * Real.sqrt b) ^ 2 ≤
      (1 + ε) * (Real.sqrt a) ^ 2 + (1 + ε⁻¹) * (η * Real.sqrt b) ^ 2 := by
    have hsq_nn : 0 ≤ (Real.sqrt ε * Real.sqrt a - (Real.sqrt ε)⁻¹ * (η * Real.sqrt b)) ^ 2 :=
      sq_nonneg _
    have hs : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have hsi : (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ = ε⁻¹ := by
      rw [← mul_inv, hs]
    have hcancel : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne'
    have hexp : (Real.sqrt ε * Real.sqrt a - (Real.sqrt ε)⁻¹ * (η * Real.sqrt b)) ^ 2 =
        ε * (Real.sqrt a) ^ 2 - 2 * Real.sqrt a * (η * Real.sqrt b) +
          ε⁻¹ * (η * Real.sqrt b) ^ 2 := by
      calc (Real.sqrt ε * Real.sqrt a - (Real.sqrt ε)⁻¹ * (η * Real.sqrt b)) ^ 2
          = (Real.sqrt ε * Real.sqrt ε) * (Real.sqrt a) ^ 2 -
              2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * Real.sqrt a * (η * Real.sqrt b) +
              ((Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹) * (η * Real.sqrt b) ^ 2 := by ring
        _ = ε * (Real.sqrt a) ^ 2 - 2 * Real.sqrt a * (η * Real.sqrt b) +
              ε⁻¹ * (η * Real.sqrt b) ^ 2 := by rw [hs, hcancel, hsi]; ring
    linarith
  rw [Real.sq_sqrt ha, mul_pow, Real.sq_sqrt hb] at hyoung
  linarith

/-! ## Section 2: Large-`β` Conditional Fluctuation Curvature Positivity on a Decimated `SU(N)` Cell -/

/-- Single-plaquette Wilson energy density `1 - (1/N) Re Tr(W)` on `SUN N`. -/
def singlePlaqDensity {N : ℕ} (W : SUN N) : ℝ :=
  1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace W.1).re

/-- Exact definitional alignment with `Defs.wilsonPlaquetteDensity`. -/
lemma singlePlaqDensity_eq_wilsonPlaquetteDensity {N : ℕ} (U : GaugeConfig N) (p : Plaquette) :
    singlePlaqDensity (plaquetteHolonomy U p) = wilsonPlaquetteDensity U p := rfl

/-- Submultiplicativity of the squared Frobenius norm on `M_N(ℂ)`:
    `‖A B‖_F² ≤ ‖A‖_F² ‖B‖_F²`. -/
lemma frobNormSq_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  unfold frobNormSq
  have hpt : ∀ i k : Fin N,
      ‖(A * B) i k‖ ^ 2 ≤ (∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ j : Fin N, ‖B j k‖ ^ 2) := by
    intro i k
    have htri : ‖(A * B) i k‖ ≤ ∑ j : Fin N, ‖A i j‖ * ‖B j k‖ := by
      rw [Matrix.mul_apply]
      calc ‖∑ j : Fin N, A i j * B j k‖
          ≤ ∑ j : Fin N, ‖A i j * B j k‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, ‖A i j‖ * ‖B j k‖ :=
            Finset.sum_congr rfl fun j _ => norm_mul _ _
    have hsq : ‖(A * B) i k‖ ^ 2 ≤ (∑ j : Fin N, ‖A i j‖ * ‖B j k‖) ^ 2 := by
      have h1 := mul_self_le_mul_self (norm_nonneg _) htri
      simpa only [sq] using h1
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => ‖A i j‖) (fun j => ‖B j k‖))
  calc ∑ i : Fin N, ∑ k : Fin N, ‖(A * B) i k‖ ^ 2
      ≤ ∑ i : Fin N, ∑ k : Fin N, (∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ j : Fin N, ‖B j k‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k
    _ = ∑ i : Fin N, (∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ k : Fin N, ∑ j : Fin N, ‖B j k‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ k : Fin N, ∑ j : Fin N, ‖B j k‖ ^ 2) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ j : Fin N, ∑ k : Fin N, ‖B j k‖ ^ 2) := by
        congr 1
        exact Finset.sum_comm

/-- Exact Frobenius-distance identity on `SU(N)`:
    `‖U - I‖_F² = 2 (N - Re Tr U) = 2 N · singlePlaqDensity U`. -/
theorem frobNormSq_sub_one_eq {N : ℕ} (U : SUN N) :
    frobNormSq (U.1 - 1) = 2 * ((N : ℝ) - (Matrix.trace U.1).re) := by
  rw [frobNormSq_eq_re_trace_star_mul]
  have hUu : star U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have hexp : star (U.1 - 1) * (U.1 - 1) = (1 : Matrix (Fin N) (Fin N) ℂ) + 1 - star U.1 - U.1 := by
    rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, hUu, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_fin, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.star_def,
    Complex.conj_re]
  ring

/-- Corollary: `‖U - I‖_F² = 2 N · singlePlaqDensity U` for every `N ≥ 1` and `U ∈ SU(N)`. -/
lemma frobNormSq_sub_one_eq_two_N_mul_density {N : ℕ} (hN : 1 ≤ N) (U : SUN N) :
    frobNormSq (U.1 - 1) = 2 * (N : ℝ) * singlePlaqDensity U := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [frobNormSq_sub_one_eq U]
  unfold singlePlaqDensity
  field_simp [hN_pos.ne']

/-- **Core Small-Field Single-Plaquette Curvature Lower Bound**:
    For every `N ≥ 1`, every tangent vector `X ∈ su(N)`, and every `U ∈ SU(N)`:
    `-(1 / N) Re Tr(X² U) ≥ ((1 - ‖U - I‖_F) / (2 N)) · g₁(X)`. -/
theorem singlePlaq_hessian_lower_bound {N : ℕ} (hN : 1 ≤ N)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : LoopEquations.IsInsuN X) (U : SUN N) :
    ((1 - Real.sqrt (frobNormSq (U.1 - 1))) / (2 * (N : ℝ))) * g1NormSq X ≤
      -((1 : ℝ) / (N : ℝ)) * (Matrix.trace (X * X * U.1)).re := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsplit : X * X * U.1 = X * X + X * X * (U.1 - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  have htr_id : -(Matrix.trace (X * X)).re = (1 / 2 : ℝ) * g1NormSq X := by
    unfold g1NormSq
    have h2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.re_ofReal_mul]
    ring
  have hcs := abs_re_trace_mul_le_sqrt_frobNormSq (X * X) (U.1 - 1)
  have hfX2 : Real.sqrt (frobNormSq (X * X)) ≤ (1 / 2 : ℝ) * g1NormSq X := by
    have hsub : frobNormSq (X * X) ≤ (frobNormSq X) ^ 2 := by
      simpa only [sq] using frobNormSq_mul_le X X
    have hsqrt : Real.sqrt (frobNormSq (X * X)) ≤ frobNormSq X :=
      (Real.sqrt_le_sqrt hsub).trans_eq (Real.sqrt_sq (frobNormSq_nonneg X))
    have hg := g1NormSq_eq_two_mul_frobNormSq hX
    linarith
  have herr : (Matrix.trace (X * X * (U.1 - 1))).re ≤
      (1 / 2 : ℝ) * g1NormSq X * Real.sqrt (frobNormSq (U.1 - 1)) := by
    have habs : (Matrix.trace (X * X * (U.1 - 1))).re ≤ |(Matrix.trace (X * X * (U.1 - 1))).re| :=
      le_abs_self _
    have hmul := mul_le_mul_of_nonneg_right hfX2 (Real.sqrt_nonneg (frobNormSq (U.1 - 1)))
    exact habs.trans (hcs.trans hmul)
  have hre_split : (Matrix.trace (X * X * U.1)).re =
      (Matrix.trace (X * X)).re + (Matrix.trace (X * X * (U.1 - 1))).re := by
    rw [hsplit, Matrix.trace_add, Complex.add_re]
  have hneg_ge : (1 / 2 : ℝ) * g1NormSq X * (1 - Real.sqrt (frobNormSq (U.1 - 1))) ≤
      -(Matrix.trace (X * X * U.1)).re := by
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hneg_ge (inv_pos.mpr hN_pos).le
  have hlhs : ((N : ℝ))⁻¹ * ((1 / 2 : ℝ) * g1NormSq X * (1 - Real.sqrt (frobNormSq (U.1 - 1)))) =
      ((1 - Real.sqrt (frobNormSq (U.1 - 1))) / (2 * (N : ℝ))) * g1NormSq X := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hrhs : ((N : ℝ))⁻¹ * -(Matrix.trace (X * X * U.1)).re =
      -((1 : ℝ) / (N : ℝ)) * (Matrix.trace (X * X * U.1)).re := by
    rw [one_div]; ring
  linarith

/-- Conditional Wilson action of a single fluctuation link `V : SUN N` coupled to `k` fixed
    coarse staples `S : Fin k → SUN N` with orientations `σ : Fin k → Bool` (`true` for
    `V * S j`, `false` for `V⁻¹ * S j`). -/
def cellCondAction {N k : ℕ} (β : ℝ) (S : Fin k → SUN N) (σ : Fin k → Bool) (V : SUN N) : ℝ :=
  β * ∑ j : Fin k, singlePlaqDensity (if σ j then V * S j else V⁻¹ * S j)

/-- Geodesic curve of `cellCondAction` along `t ↦ expSU X hX t * V`. -/
def cellCondActionAlongGeodesic {N k : ℕ} (β : ℝ) (S : Fin k → SUN N) (σ : Fin k → Bool)
    (V : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) (t : ℝ) : ℝ :=
  cellCondAction β S σ (LatticeSchwingerDyson.expSU X hX t * V)

/-- Riemannian Hessian quadratic form of the conditional fluctuation action along `X ∈ su(N)`. -/
def cellCondHessian {N k : ℕ} (β : ℝ) (S : Fin k → SUN N) (σ : Fin k → Bool)
    (V : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) : ℝ :=
  deriv (deriv (cellCondActionAlongGeodesic β S σ V X hX)) 0

/-- Effective oriented plaquette holonomy attached to staple `j` in the left-invariant frame at `V`:
    `V * S j` when `σ j = true`, and `S j * V⁻¹ = V * (V⁻¹ * S j) * V⁻¹` when `σ j = false`. -/
def orientedPlaqHolonomy {N : ℕ} (V S : SUN N) (b : Bool) : SUN N :=
  if b then V * S else S * V⁻¹

lemma orientedPlaqHolonomy_frobNormSq_sub_one {N : ℕ} (V S : SUN N) (b : Bool) :
    frobNormSq ((orientedPlaqHolonomy V S b).1 - 1) =
      frobNormSq ((if b then V * S else V⁻¹ * S).1 - 1) := by
  cases b
  · simp only [orientedPlaqHolonomy, Bool.false_eq_true, ↓reduceIte]
    have hconj : (S * V⁻¹).1 - 1 = V.1 * ((V⁻¹ * S).1 - 1) * (V⁻¹).1 := by
      have hVVinv : V.1 * (V⁻¹).1 = 1 := by
        change (V * V⁻¹).1 = 1
        rw [mul_inv_cancel]; rfl
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hVVinv]
      congr 1
      change (S * V⁻¹).1 = (V * (V⁻¹ * S) * V⁻¹).1
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [hconj, frobNormSq_conj_sun]
  · rfl

/-- Exact first and second derivative of a single oriented staple term along `t ↦ exp(t X) V`. -/
lemma hasSecondDeriv_singleOrientedTerm {N : ℕ} (V S : SUN N) (b : Bool)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    ∃ g' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s : ℝ => singlePlaqDensity (if b then (LatticeSchwingerDyson.expSU X hX s * V) * S
          else (LatticeSchwingerDyson.expSU X hX s * V)⁻¹ * S))
        (g' t) t) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (X * X * (orientedPlaqHolonomy V S b).1)).re) 0 := by
  cases b
  · -- `b = false`: `((exp(s X) V)⁻¹ S) = V⁻¹ exp(-s X) S`, same trace as `exp(-s X) (S V⁻¹)`.
    obtain ⟨g', hg1, hg2⟩ := hasSecondDeriv_plaquetteDensity (-X) 0 0 0 (S * V⁻¹).1
    have hfun : (fun s : ℝ => singlePlaqDensity ((LatticeSchwingerDyson.expSU X hX s * V)⁻¹ * S)) =
        fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • (0 : Matrix (Fin N) (Fin N) ℂ)) *
            NormedSpace.exp (s • (0 : Matrix (Fin N) (Fin N) ℂ)) *
            NormedSpace.exp (s • (0 : Matrix (Fin N) (Fin N) ℂ)) * (S * V⁻¹).1)).re := by
      funext s
      unfold singlePlaqDensity
      refine congrArg (fun z : ℂ => 1 - ((1 : ℝ) / (N : ℝ)) * z.re) ?_
      have hinv : ((LatticeSchwingerDyson.expSU X hX s * V)⁻¹ * S).1 =
          (V⁻¹).1 * NormedSpace.exp (s • (-X)) * S.1 := by
        have h1 : (LatticeSchwingerDyson.expSU X hX s * V)⁻¹ =
            V⁻¹ * (LatticeSchwingerDyson.expSU X hX s)⁻¹ := mul_inv_rev _ _
        rw [h1]
        have hst : ((LatticeSchwingerDyson.expSU X hX s)⁻¹).1 =
            star (NormedSpace.exp (s • X)) := rfl
        change (V⁻¹).1 * ((LatticeSchwingerDyson.expSU X hX s)⁻¹).1 * S.1 = _
        rw [hst, exp_neg_smul_eq_star_exp_smul hX s, neg_smul, ← smul_neg]
      rw [hinv, smul_zero, NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
      calc Matrix.trace ((V⁻¹).1 * NormedSpace.exp (s • (-X)) * S.1)
          = Matrix.trace ((NormedSpace.exp (s • (-X)) * S.1) * (V⁻¹).1) := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = Matrix.trace (NormedSpace.exp (s • (-X)) * (S * V⁻¹).1) := by
              rw [Matrix.mul_assoc]; rfl
    have hval :
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (((-X) * (-X) + 0 * 0 + 0 * 0 + 0 * 0 +
            (2 : ℂ) • ((-X) * 0 + (-X) * 0 + (-X) * 0 + 0 * 0 + 0 * 0 + 0 * 0)) * (S * V⁻¹).1)).re) =
        (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (X * X * (orientedPlaqHolonomy V S false).1)).re) := by
      simp only [orientedPlaqHolonomy, Bool.false_eq_true, ↓reduceIte, Matrix.mul_zero,
        add_zero, smul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    refine ⟨g', ?_, ?_⟩
    · intro t
      have hite : (fun s : ℝ => singlePlaqDensity (if false = true then (LatticeSchwingerDyson.expSU X hX s * V) * S
          else (LatticeSchwingerDyson.expSU X hX s * V)⁻¹ * S)) =
          fun s : ℝ => singlePlaqDensity ((LatticeSchwingerDyson.expSU X hX s * V)⁻¹ * S) := rfl
      rw [hite, hfun]
      exact hg1 t
    · rwa [hval] at hg2
  · -- `b = true`: `(exp(s X) V) S = exp(s X) (V S)`.
    obtain ⟨g', hg1, hg2⟩ := hasSecondDeriv_plaquetteDensity X 0 0 0 (V * S).1
    have hfun : (fun s : ℝ => singlePlaqDensity ((LatticeSchwingerDyson.expSU X hX s * V) * S)) =
        fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (NormedSpace.exp (s • X) * NormedSpace.exp (s • (0 : Matrix (Fin N) (Fin N) ℂ)) *
            NormedSpace.exp (s • (0 : Matrix (Fin N) (Fin N) ℂ)) *
            NormedSpace.exp (s • (0 : Matrix (Fin N) (Fin N) ℂ)) * (V * S).1)).re := by
      funext s
      unfold singlePlaqDensity
      refine congrArg (fun z : ℂ => 1 - ((1 : ℝ) / (N : ℝ)) * z.re) (congrArg Matrix.trace ?_)
      rw [smul_zero, NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
      change (NormedSpace.exp (s • X) * V.1) * S.1 = NormedSpace.exp (s • X) * (V.1 * S.1)
      rw [Matrix.mul_assoc]
    have hval :
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace ((X * X + 0 * 0 + 0 * 0 + 0 * 0 +
            (2 : ℂ) • (X * 0 + X * 0 + X * 0 + 0 * 0 + 0 * 0 + 0 * 0)) * (V * S).1)).re) =
        (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (X * X * (orientedPlaqHolonomy V S true).1)).re) := by
      simp only [orientedPlaqHolonomy, ↓reduceIte, Matrix.mul_zero, add_zero, smul_zero]
    refine ⟨g', ?_, ?_⟩
    · intro t
      have hite : (fun s : ℝ => singlePlaqDensity (if true = true then (LatticeSchwingerDyson.expSU X hX s * V) * S
          else (LatticeSchwingerDyson.expSU X hX s * V)⁻¹ * S)) =
          fun s : ℝ => singlePlaqDensity ((LatticeSchwingerDyson.expSU X hX s * V) * S) := rfl
      rw [hite, hfun]
      exact hg1 t
    · rwa [hval] at hg2

/-- **Exact Closed-Form Conditional Cell Hessian Formula**:
    `cellCondHessian β S σ V X hX = β * ∑ j, -(1/N) Re Tr(X² · orientedPlaqHolonomy V (S j) (σ j))`. -/
theorem cellCondHessian_eq_sum {N k : ℕ} (β : ℝ) (S : Fin k → SUN N) (σ : Fin k → Bool)
    (V : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    cellCondHessian β S σ V X hX =
      β * ∑ j : Fin k,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (X * X * (orientedPlaqHolonomy V (S j) (σ j)).1)).re) := by
  classical
  choose g' hg1 hg2 using fun j : Fin k => hasSecondDeriv_singleOrientedTerm V (S j) (σ j) X hX
  have hsum1 : ∀ t : ℝ, HasDerivAt (cellCondActionAlongGeodesic β S σ V X hX)
      (β * ∑ j : Fin k, g' j t) t := by
    intro t
    unfold cellCondActionAlongGeodesic cellCondAction
    have hinner : HasDerivAt
        (fun s : ℝ => ∑ j : Fin k,
          singlePlaqDensity (if σ j then LatticeSchwingerDyson.expSU X hX s * V * S j
            else (LatticeSchwingerDyson.expSU X hX s * V)⁻¹ * S j))
        (∑ j : Fin k, g' j t) t :=
      HasDerivAt.fun_sum fun j _ => hg1 j t
    exact hinner.const_mul β
  have hderiv_eq : deriv (cellCondActionAlongGeodesic β S σ V X hX) =
      fun t => β * ∑ j : Fin k, g' j t :=
    funext fun t => (hsum1 t).deriv
  have hsum2 : HasDerivAt (fun t : ℝ => β * ∑ j : Fin k, g' j t)
      (β * ∑ j : Fin k,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (X * X * (orientedPlaqHolonomy V (S j) (σ j)).1)).re)) 0 :=
    (HasDerivAt.fun_sum fun j _ => hg2 j).const_mul β
  unfold cellCondHessian
  rw [hderiv_eq]
  exact hsum2.deriv

/-- **Large-`β` Small-Field Conditional Fluctuation Curvature Positivity (`k` Coarse Staples)**:
    On any decimated `SU(N)` cell with `k ≥ 1` coarse staples `S : Fin k → SUN N` and `β ≥ 0`,
    whenever every cell plaquette lies in the small-field neighborhood `‖W_j - I‖_F ≤ δ < 1`
    (equivalently `Re Tr(W_j) ≥ N - δ² / 2`), the conditional Bakry–Émery curvature along `V`
    grows linearly in `β`:
    `(N / 4) g₁(X) + Hess_V(S_cond)[X, X] ≥ (N / 4 + k (1 - δ) / 2 · (β / N)) g₁(X)`. -/
theorem cell_small_field_curvature_positivity {N k : ℕ} (hN : 1 ≤ N)
    {β δ : ℝ} (hβ : 0 ≤ β)
    (S : Fin k → SUN N) (σ : Fin k → Bool) (V : SUN N)
    (hsmall : ∀ j : Fin k,
      Real.sqrt (frobNormSq ((if σ j then V * S j else V⁻¹ * S j).1 - 1)) ≤ δ)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    ((N : ℝ) / 4 + ((k : ℝ) * (1 - δ) / 2) * (β / (N : ℝ))) * g1NormSq X ≤
      ((N : ℝ) / 4) * g1NormSq X + cellCondHessian β S σ V X hX := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hg1_nn : 0 ≤ g1NormSq X := g1NormSq_nonneg_of_isInsuN hX
  rw [cellCondHessian_eq_sum]
  have hterm : ∀ j : Fin k,
      ((1 - δ) / (2 * (N : ℝ))) * g1NormSq X ≤
        -((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (X * X * (orientedPlaqHolonomy V (S j) (σ j)).1)).re := by
    intro j
    have h1 := singlePlaq_hessian_lower_bound hN hX (orientedPlaqHolonomy V (S j) (σ j))
    rw [orientedPlaqHolonomy_frobNormSq_sub_one] at h1
    have hle : (1 - δ) / (2 * (N : ℝ)) ≤
        (1 - Real.sqrt (frobNormSq ((if σ j then V * S j else V⁻¹ * S j).1 - 1))) /
          (2 * (N : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith [hsmall j]) (by positivity)
    exact (mul_le_mul_of_nonneg_right hle hg1_nn).trans h1
  have hsum : ∑ _j : Fin k, ((1 - δ) / (2 * (N : ℝ))) * g1NormSq X ≤
      ∑ j : Fin k, (-((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (X * X * (orientedPlaqHolonomy V (S j) (σ j)).1)).re) :=
    Finset.sum_le_sum fun j _ => hterm j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hβ
  have hrhs : β * ((k : ℝ) * (((1 - δ) / (2 * (N : ℝ))) * g1NormSq X)) =
      (((k : ℝ) * (1 - δ) / 2) * (β / (N : ℝ))) * g1NormSq X := by
    field_simp [hN_pos.ne']
  linarith

/-- Equivalence between the Frobenius small-field condition `‖W - I‖_F ≤ δ` and the trace
    small-field condition `Re Tr(W) ≥ N (1 - ε)` with `ε = δ² / (2 N)`. -/
lemma small_field_frob_iff_trace {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) (W : SUN N) :
    Real.sqrt (frobNormSq (W.1 - 1)) ≤ δ ↔
      (N : ℝ) * (1 - δ ^ 2 / (2 * (N : ℝ))) ≤ (Matrix.trace W.1).re := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [Real.sqrt_le_left hδ, frobNormSq_sub_one_eq W]
  have hrew : (N : ℝ) * (1 - δ ^ 2 / (2 * (N : ℝ))) = (N : ℝ) - δ ^ 2 / 2 := by
    field_simp [hN_pos.ne']
  rw [hrew]
  constructor <;> intro h <;> linarith

/-- Explicit 2-plaquette decimated cell (`V * S₁` and `V⁻¹ * S₂`): orientations `![true, false]`. -/
def twoPlaqOrient : Fin 2 → Bool := ![true, false]

/-- Explicit 2-plaquette staple pair `![S₁, S₂]`. -/
def twoPlaqStaples {N : ℕ} (S₁ S₂ : SUN N) : Fin 2 → SUN N := ![S₁, S₂]

/-- **2-Plaquette Decimated `SU(N)` Cell Small-Field Positivity (`δ = 1 / 2`)**:
    When `‖V * S₁ - I‖_F ≤ 1 / 2` and `‖V⁻¹ * S₂ - I‖_F ≤ 1 / 2`, the conditional curvature along
    `V` satisfies `Ric_{SU(N)} + Hess_V(S_cond) ≥ (N / 4 + (1 / 2) · (β / N)) g₁`. -/
theorem twoPlaqCell_small_field_positivity {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (V S₁ S₂ : SUN N)
    (h1 : Real.sqrt (frobNormSq ((V * S₁).1 - 1)) ≤ 1 / 2)
    (h2 : Real.sqrt (frobNormSq ((V⁻¹ * S₂).1 - 1)) ≤ 1 / 2)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    ((N : ℝ) / 4 + (1 / 2 : ℝ) * (β / (N : ℝ))) * g1NormSq X ≤
      ((N : ℝ) / 4) * g1NormSq X +
        cellCondHessian β (twoPlaqStaples S₁ S₂) twoPlaqOrient V X hX := by
  have hsmall : ∀ j : Fin 2,
      Real.sqrt (frobNormSq ((if twoPlaqOrient j then V * twoPlaqStaples S₁ S₂ j
        else V⁻¹ * twoPlaqStaples S₁ S₂ j).1 - 1)) ≤ 1 / 2 := by
    intro j
    fin_cases j
    · simpa [twoPlaqOrient, twoPlaqStaples] using h1
    · simpa [twoPlaqOrient, twoPlaqStaples] using h2
  have h := cell_small_field_curvature_positivity hN hβ
    (twoPlaqStaples S₁ S₂) twoPlaqOrient V hsmall X hX
  have hc : ((2 : ℕ) : ℝ) * (1 - (1 / 2 : ℝ)) / 2 = (1 / 2 : ℝ) := by norm_num
  simpa only [hc] using h

/-- The central element `-I ∈ SU(N)` for every even `N` (`Even N`). -/
def negOneSUN {N : ℕ} (hEven : Even N) : SUN N :=
  ⟨-(1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      simp
    · rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
      rcases hEven with ⟨m, rfl⟩
      rw [← two_mul, pow_mul]
      norm_num⟩

/-- **Coarse `π`-Flux Negative Conditional Hessian (Even `N ≥ 2`, `V S₁ = V⁻¹ S₂ = -I`)**:
    At a coarse `π`-flux background where `V * S₁ = -I` and `V⁻¹ * S₂ = -I`, the 2-plaquette
    conditional Hessian along EVERY `X ∈ su(N)` equals `-(β / N) g₁(X)`, turning
    `Ric_{SU(N)} + Hess_V(S_cond) = (N / 4 - β / N) g₁(X) < 0` for all `β > N² / 4`. -/
theorem twoPlaqCell_piFlux_negative_hessian_even {N : ℕ} (hN : 2 ≤ N) (hEven : Even N)
    (β : ℝ) (V S₁ S₂ : SUN N)
    (h1 : V * S₁ = negOneSUN hEven) (h2 : V⁻¹ * S₂ = negOneSUN hEven)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    cellCondHessian β (twoPlaqStaples S₁ S₂) twoPlaqOrient V X hX =
      -(β / (N : ℝ)) * g1NormSq X ∧
    ((N : ℝ) / 4) * g1NormSq X +
      cellCondHessian β (twoPlaqStaples S₁ S₂) twoPlaqOrient V X hX =
        ((N : ℝ) / 4 - β / (N : ℝ)) * g1NormSq X := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2' : S₂ * V⁻¹ = negOneSUN hEven := by
    have hmul : V * (V⁻¹ * S₂) * V⁻¹ = V * negOneSUN hEven * V⁻¹ := by rw [h2]
    have hlhs : V * (V⁻¹ * S₂) * V⁻¹ = S₂ * V⁻¹ := by
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    have hrhs : V * negOneSUN hEven * V⁻¹ = negOneSUN hEven := by
      apply Subtype.ext
      change V.1 * (-(1 : Matrix (Fin N) (Fin N) ℂ)) * (V⁻¹).1 = -(1 : Matrix (Fin N) (Fin N) ℂ)
      rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
      congr 1
      change (V * V⁻¹).1 = 1
      rw [mul_inv_cancel]; rfl
    rw [← hlhs, hmul, hrhs]
  have htr : (Matrix.trace (X * X * (negOneSUN hEven).1)).re = (1 / 2 : ℝ) * g1NormSq X := by
    change (Matrix.trace (X * X * -(1 : Matrix (Fin N) (Fin N) ℂ))).re = _
    rw [Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg, Complex.neg_re]
    unfold g1NormSq
    have htwo : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
    rw [htwo, Complex.re_ofReal_mul]
    ring
  have hhess : cellCondHessian β (twoPlaqStaples S₁ S₂) twoPlaqOrient V X hX =
      -(β / (N : ℝ)) * g1NormSq X := by
    rw [cellCondHessian_eq_sum, Fin.sum_univ_two]
    simp only [twoPlaqOrient, twoPlaqStaples, orientedPlaqHolonomy,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Bool.false_eq_true, h1, h2', htr]
    field_simp [hN_pos.ne']
    ring
  exact ⟨hhess, by rw [hhess]; ring⟩

/-- **Universal `π`-Flux Negative Conditional Hessian for ALL `N ≥ 2` (`V S₁ = V⁻¹ S₂ = Z_N`)**:
    Using `Z_N = WilsonHessianBakryEmery.piFluxSUN hN ∈ SU(N)` and the `(0, 1)` Gell-Mann
    generator `T_{(0,1)}`, the 2-plaquette conditional Hessian equals `-(β / N)` (`g₁(T) = 1`),
    turning `Ric + Hess = N / 4 - β / N < 0` for all `β > N² / 4` and ALL `N ≥ 2` (even or odd). -/
theorem twoPlaqCell_piFlux_negative_hessian_allN {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    let Z : SUN N := piFluxSUN hN
    let a01 : GellMannIndex N := Sum.inl ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
    let X : Matrix (Fin N) (Fin N) ℂ := gellMann N a01
    let hX : LoopEquations.IsInsuN X := gellMann_isInsuN N a01
    g1NormSq X = 1 ∧
    cellCondHessian β (twoPlaqStaples Z Z) twoPlaqOrient 1 X hX = -(β / (N : ℝ)) ∧
    ((N : ℝ) / 4) * g1NormSq X +
      cellCondHessian β (twoPlaqStaples Z Z) twoPlaqOrient 1 X hX = (N : ℝ) / 4 - β / (N : ℝ) := by
  intro Z a01 X hX
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hg1 : g1NormSq X = 1 := g1NormSq_gellMann N a01
  have hXXZ : X * X * Z.1 = -(X * X) := by
    ext i j
    have hZmat : Z.1 = Matrix.diagonal (fun k : Fin N => if k.val < 2 then (-1 : ℂ) else 1) := rfl
    rw [hZmat, Matrix.mul_diagonal]
    simp only [Matrix.neg_apply]
    by_cases hj : j.val < 2
    · simp [hj]
    · simp only [hj, ↓reduceIte, mul_one]
      have hX_zero : ∀ k : Fin N, X k j = 0 := by
        intro k
        have hj0 : j ≠ ⟨0, by omega⟩ := fun h => hj (by rw [h]; norm_num)
        have hj1 : j ≠ ⟨1, by omega⟩ := fun h => hj (by rw [h]; norm_num)
        simp [X, a01, gellMann, offEntry, hj0, hj1]
      have hsum0 : (X * X) i j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [hX_zero k, mul_zero]
      rw [hsum0, neg_zero]
  have htr : (Matrix.trace (X * X * Z.1)).re = (1 / 2 : ℝ) := by
    rw [hXXZ, Matrix.trace_neg, Complex.neg_re]
    have h1 := hg1
    unfold g1NormSq at h1
    have htwo : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
    rw [htwo, Complex.re_ofReal_mul] at h1
    linarith
  have hhess : cellCondHessian β (twoPlaqStaples Z Z) twoPlaqOrient 1 X hX = -(β / (N : ℝ)) := by
    rw [cellCondHessian_eq_sum, Fin.sum_univ_two]
    simp only [twoPlaqOrient, twoPlaqStaples, orientedPlaqHolonomy,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Bool.false_eq_true, one_mul, inv_one, mul_one, htr]
    field_simp [hN_pos.ne']
    ring
  exact ⟨hg1, hhess, by rw [hg1, hhess]; ring⟩

/-! ## Section 3: Explicit `π`-Flux Saddle Bypass Model
    (Unconditional 1D Gross Gaussian LSI + Single-Scale BE Failure + Two-Scale LSI Bypass) -/

/-! ### 3A. Standard 1D Gaussian Measure & Unconditional Gross Gaussian LSI via OU Semigroup -/

/-- Standard 1D Gaussian density `(2 π)^(-1/2) exp(-x² / 2)`. -/
def stdGaussDensity (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

lemma stdGaussDensity_pos (x : ℝ) : 0 < stdGaussDensity x := by
  unfold stdGaussDensity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

lemma stdGaussDensity_nonneg (x : ℝ) : 0 ≤ stdGaussDensity x :=
  (stdGaussDensity_pos x).le

lemma continuous_stdGaussDensity : Continuous stdGaussDensity := by
  unfold stdGaussDensity
  exact continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))

lemma integral_exp_neg_half_sq :
    ∫ x : ℝ, Real.exp (-(x ^ 2) / 2) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have hfun : (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
      fun x : ℝ => Real.exp (-(x ^ 2) / 2) := by
    funext x; congr 1; ring
  rw [hfun] at h
  rw [h]
  congr 1
  field_simp

lemma integrable_stdGaussDensity : Integrable stdGaussDensity volume := by
  unfold stdGaussDensity
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hfun : (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
      fun x : ℝ => Real.exp (-(x ^ 2) / 2) := by
    funext x; congr 1; ring
  rw [hfun] at h
  exact h.const_mul _

lemma integral_stdGaussDensity : ∫ x : ℝ, stdGaussDensity x = 1 := by
  unfold stdGaussDensity
  rw [integral_const_mul, integral_exp_neg_half_sq]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Standard 1D Gaussian probability measure `N(0, 1)` on `ℝ`. -/
def stdGauss : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (stdGaussDensity x))

instance instIsProbabilityMeasure_stdGauss : IsProbabilityMeasure stdGauss where
  measure_univ := by
    unfold stdGauss
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_stdGaussDensity
        (Eventually.of_forall stdGaussDensity_nonneg),
      integral_stdGaussDensity, ENNReal.ofReal_one]

lemma integral_stdGauss_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂stdGauss = ∫ x, stdGaussDensity x * f x := by
  unfold stdGauss
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_stdGaussDensity.measurable.ennreal_ofReal)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (stdGaussDensity_nonneg x), smul_eq_mul]

lemma integrable_stdGauss_of_bounded {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bd : ∀ x, |f x| ≤ M) :
    Integrable f stdGauss := by
  unfold stdGauss
  rw [integrable_withDensity_iff_integrable_smul₀'
    (continuous_stdGaussDensity.measurable.ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hfun : (fun x => (ENNReal.ofReal (stdGaussDensity x)).toReal • f x) =
      fun x => stdGaussDensity x * f x := by
    funext x
    rw [ENNReal.toReal_ofReal (stdGaussDensity_nonneg x), smul_eq_mul]
  rw [hfun]
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bd 0)
  refine (integrable_stdGaussDensity.const_mul M).mono'
    ((continuous_stdGaussDensity.aestronglyMeasurable).mul hf_meas)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussDensity_pos x)]
  nlinarith [hf_bd x, stdGaussDensity_pos x]

lemma integrable_mul_stdGaussDensity_of_bounded {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hf_bd : ∀ x, |f x| ≤ M) :
    Integrable (fun x => stdGaussDensity x * f x) volume := by
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bd 0)
  refine (integrable_stdGaussDensity.const_mul M).mono'
    (continuous_stdGaussDensity.aestronglyMeasurable.mul hf_meas)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussDensity_pos x)]
  nlinarith [hf_bd x, stdGaussDensity_pos x]

lemma integrable_x_mul_stdGaussDensity :
    Integrable (fun x : ℝ => |x| * stdGaussDensity x) volume := by
  have hle : ∀ x : ℝ, |x| * stdGaussDensity x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    intro x
    unfold stdGaussDensity
    have hcoeff : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have h1 : |x| ≤ Real.exp (x ^ 2 / 4) := by
      have hexp := Real.add_one_le_exp (x ^ 2 / 4)
      have hsq : |x| ≤ x ^ 2 / 4 + 1 := by
        nlinarith [sq_nonneg (|x| - 2), sq_abs x]
      linarith
    have hmul : |x| * Real.exp (-(x ^ 2) / 2) ≤ Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2) / 2) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    have hexp_eq : x ^ 2 / 4 + -(x ^ 2) / 2 = -(1 / 4 : ℝ) * x ^ 2 := by ring
    rw [hexp_eq] at hmul
    nlinarith
  have hint : Integrable
      (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine hint.mono' (continuous_abs.mul continuous_stdGaussDensity).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg x) (stdGaussDensity_nonneg x))]
  exact hle x

lemma integrable_x_sq_mul_stdGaussDensity :
    Integrable (fun x : ℝ => x ^ 2 * stdGaussDensity x) volume := by
  have hle : ∀ x : ℝ, x ^ 2 * stdGaussDensity x ≤
      4 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    intro x
    unfold stdGaussDensity
    have hcoeff : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have h1 : x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (x ^ 2 / 4)]
    have h2 : x ^ 2 * Real.exp (-(x ^ 2) / 2) ≤ 4 * (Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2) / 2)) := by
      have := mul_le_mul_of_nonneg_right (show x ^ 2 ≤ 4 * Real.exp (x ^ 2 / 4) by linarith)
        (Real.exp_pos (-(x ^ 2) / 2)).le
      linarith
    rw [← Real.exp_add] at h2
    have hexp_eq : x ^ 2 / 4 + -(x ^ 2) / 2 = -(1 / 4 : ℝ) * x ^ 2 := by ring
    rw [hexp_eq] at h2
    nlinarith
  have hint : Integrable
      (fun x : ℝ => 4 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine hint.mono' ((continuous_pow 2).mul continuous_stdGaussDensity).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (stdGaussDensity_nonneg x))]
  exact hle x

/-- **1D Gaussian Integration by Parts (Stein's Identity)**:
    For every `C¹` function `φ : ℝ → ℝ` with bounded `φ` and `φ'`,
    `∫ x, x * φ x ∂stdGauss = ∫ x, φ' x ∂stdGauss`. -/
theorem stdGauss_ibp {φ φ' : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ'_cont : Continuous φ')
    {M₀ M₁ : ℝ} (hM₀ : ∀ x, |φ x| ≤ M₀) (hM₁ : ∀ x, |φ' x| ≤ M₁) :
    ∫ x, x * φ x ∂stdGauss = ∫ x, φ' x ∂stdGauss := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  rw [integral_stdGauss_eq, integral_stdGauss_eq]
  have hd_dens : ∀ x, HasDerivAt stdGaussDensity (-x * stdGaussDensity x) x := by
    intro x
    unfold stdGaussDensity
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      convert (hsq.neg.div_const 2) using 1
      ring
    convert (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1
    ring
  have hd_prod : ∀ x, HasDerivAt (fun t => stdGaussDensity t * φ t)
      (stdGaussDensity x * φ' x - stdGaussDensity x * (x * φ x)) x := by
    intro x
    convert (hd_dens x).mul (hderiv x) using 1
    ring
  have hint_rhs : Integrable (fun x => stdGaussDensity x * φ' x) volume :=
    integrable_mul_stdGaussDensity_of_bounded hφ'_cont.aestronglyMeasurable hM₁
  have hint_lhs : Integrable (fun x => stdGaussDensity x * (x * φ x)) volume := by
    have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (φ 0)).trans (hM₀ 0)
    refine (integrable_x_mul_stdGaussDensity.const_mul M₀).mono'
      (continuous_stdGaussDensity.mul (continuous_id.mul hφ_cont)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussDensity_pos x)]
    have h1 := mul_le_mul_of_nonneg_left (hM₀ x)
      (mul_nonneg (stdGaussDensity_pos x).le (abs_nonneg x))
    linarith
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (φ 0)).trans (hM₀ 0)
  have hlim_top : Tendsto (fun t => stdGaussDensity t * φ t) atTop (nhds 0) := by
    have hdens0 : Tendsto stdGaussDensity atTop (nhds 0) := by
      unfold stdGaussDensity
      have hsq_inf : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
        have h2 : (fun t : ℝ => -(t ^ 2) / 2) = fun t => -(t ^ 2 / 2) := by
          funext t; ring
        rw [h2]
        exact tendsto_neg_atTop_atBot.comp h1
      simpa using (Real.tendsto_exp_atBot.comp hsq_inf).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine squeeze_zero_norm (fun t => ?_) (by simpa using hdens0.const_mul M₀)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussDensity_pos t)]
    nlinarith [hM₀ t, stdGaussDensity_pos t]
  have hlim_bot : Tendsto (fun t => stdGaussDensity t * φ t) atBot (nhds 0) := by
    have hdens0 : Tendsto stdGaussDensity atBot (nhds 0) := by
      unfold stdGaussDensity
      have hsq_inf : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atBot atBot := by
        have hneg : Tendsto (fun t : ℝ => -t) atBot atTop := tendsto_neg_atBot_atTop
        have h1 : Tendsto (fun t : ℝ => (-t) ^ 2 / 2) atBot atTop :=
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hneg).atTop_div_const
            (by norm_num : (0 : ℝ) < 2)
        have h2 : (fun t : ℝ => -(t ^ 2) / 2) = fun t => -((-t) ^ 2 / 2) := by
          funext t; ring
        rw [h2]
        exact tendsto_neg_atTop_atBot.comp h1
      simpa using (Real.tendsto_exp_atBot.comp hsq_inf).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine squeeze_zero_norm (fun t => ?_) (by simpa using hdens0.const_mul M₀)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussDensity_pos t)]
    nlinarith [hM₀ t, stdGaussDensity_pos t]
  have hzero := integral_of_hasDerivAt_of_tendsto hd_prod (hint_rhs.sub hint_lhs) hlim_bot hlim_top
  rw [sub_self, integral_sub hint_rhs hint_lhs] at hzero
  linarith

/-- 1D affine change of variables for Lebesgue integrals on `ℝ`:
    `∫ x, g (a * x + b) = |a|⁻¹ * ∫ u, g u` for `a ≠ 0`. -/
lemma integral_comp_mul_add_real (g : ℝ → ℝ) {a : ℝ} (_ha : a ≠ 0) (b : ℝ) :
    ∫ x : ℝ, g (a * x + b) = |a|⁻¹ * ∫ u : ℝ, g u := by
  have h1 : ∫ x : ℝ, g (a * x + b) = ∫ x : ℝ, (fun y => g (y + b)) (a * x) := rfl
  rw [h1, Measure.integral_comp_mul_left (fun y => g (y + b)) a,
    integral_add_right_eq_self g b, abs_inv, smul_eq_mul]

/-- **Elementary 2D Gaussian Rotation Invariance** (completing the square + Fubini):
    For `a, b : ℝ` with `b > 0` and `a² + b² = 1`, and any bounded continuous `φ : ℝ → ℝ`:
    `∫ x, (∫ z, φ (a * x + b * z) ∂stdGauss) ∂stdGauss = ∫ u, φ u ∂stdGauss`. -/
theorem stdGauss_rotation_invariance {a b : ℝ} (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {M : ℝ} (hφ_bd : ∀ u, |φ u| ≤ M) :
    ∫ x, (∫ z, φ (a * x + b * z) ∂stdGauss) ∂stdGauss = ∫ u, φ u ∂stdGauss := by
  have hM_nn : 0 ≤ M := (abs_nonneg (φ 0)).trans (hφ_bd 0)
  have hinner_eq : ∀ x : ℝ,
      ∫ z, φ (a * x + b * z) ∂stdGauss =
        b⁻¹ * ∫ u, φ u * stdGaussDensity ((u - a * x) / b) := by
    intro x
    rw [integral_stdGauss_eq]
    have hcomp := integral_comp_mul_add_real
      (fun u => stdGaussDensity ((u - a * x) / b) * φ u) hb.ne' (a * x)
    have hrew : (fun z : ℝ => stdGaussDensity ((b * z + a * x - a * x) / b) * φ (b * z + a * x)) =
        fun z : ℝ => stdGaussDensity z * φ (a * x + b * z) := by
      funext z
      have h1 : (b * z + a * x - a * x) / b = z := by field_simp [hb.ne']; ring
      rw [h1, add_comm]
    rw [hrew, abs_of_pos hb] at hcomp
    rw [hcomp]
    refine congrArg (b⁻¹ * ·) ?_
    exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
  have hdens_prod : ∀ x u : ℝ,
      stdGaussDensity x * stdGaussDensity ((u - a * x) / b) =
        stdGaussDensity u * stdGaussDensity ((x - a * u) / b) := by
    intro x u
    unfold stdGaussDensity
    have hexp_eq : -(x ^ 2) / 2 + -(((u - a * x) / b) ^ 2) / 2 =
        -(u ^ 2) / 2 + -(((x - a * u) / b) ^ 2) / 2 := by
      field_simp [hb.ne']
      nlinarith
    calc ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((u - a * x) / b) ^ 2) / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(x ^ 2) / 2 + -(((u - a * x) / b) ^ 2) / 2) := by
              rw [Real.exp_add]; ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(u ^ 2) / 2 + -(((x - a * u) / b) ^ 2) / 2) := by rw [hexp_eq]
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((x - a * u) / b) ^ 2) / 2)) := by
              rw [Real.exp_add]; ring
  -- Establish joint integrability on `ℝ × ℝ` for Fubini swap.
  have hF_cont : Continuous (fun p : ℝ × ℝ =>
      stdGaussDensity p.1 * (φ p.2 * stdGaussDensity ((p.2 - a * p.1) / b))) := by
    refine (continuous_stdGaussDensity.comp continuous_fst).mul ?_
    exact (hφ_cont.comp continuous_snd).mul
      (continuous_stdGaussDensity.comp (((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const b)))
  have hF_int : Integrable (fun p : ℝ × ℝ =>
      stdGaussDensity p.1 * (φ p.2 * stdGaussDensity ((p.2 - a * p.1) / b)))
      (volume.prod volume) := by
    have hnorm_le : ∀ p : ℝ × ℝ,
        ‖stdGaussDensity p.1 * (φ p.2 * stdGaussDensity ((p.2 - a * p.1) / b))‖ ≤
          M * (stdGaussDensity p.2 * stdGaussDensity ((p.1 - a * p.2) / b)) := by
      intro p
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussDensity_pos p.1),
        abs_of_pos (stdGaussDensity_pos _)]
      have hrew := hdens_prod p.1 p.2
      have h1 := mul_le_mul_of_nonneg_left (hφ_bd p.2)
        (mul_nonneg (stdGaussDensity_pos p.1).le (stdGaussDensity_pos ((p.2 - a * p.1) / b)).le)
      calc stdGaussDensity p.1 * (|φ p.2| * stdGaussDensity ((p.2 - a * p.1) / b))
          = stdGaussDensity p.1 * stdGaussDensity ((p.2 - a * p.1) / b) * |φ p.2| := by ring
        _ ≤ stdGaussDensity p.1 * stdGaussDensity ((p.2 - a * p.1) / b) * M := h1
        _ = M * (stdGaussDensity p.2 * stdGaussDensity ((p.1 - a * p.2) / b)) := by
              rw [hrew]; ring
    have hdom_int : Integrable (fun p : ℝ × ℝ =>
        M * (stdGaussDensity p.2 * stdGaussDensity ((p.1 - a * p.2) / b)))
        (volume.prod volume) := by
      refine Integrable.const_mul ?_ M
      have hdom_meas : AEStronglyMeasurable
          (fun p : ℝ × ℝ => stdGaussDensity p.2 * stdGaussDensity ((p.1 - a * p.2) / b))
          (volume.prod volume) :=
        ((continuous_stdGaussDensity.comp continuous_snd).mul
          (continuous_stdGaussDensity.comp
            ((continuous_fst.sub (continuous_const.mul continuous_snd)).div_const b))).aestronglyMeasurable
      rw [integrable_prod_iff' hdom_meas]
      refine ⟨Eventually.of_forall fun u => ?_, ?_⟩
      · have hcomp : Integrable (fun x : ℝ => stdGaussDensity (b⁻¹ * x + -(a * u / b))) volume :=
          (integrable_stdGaussDensity.comp_add_right (-(a * u / b))).comp_mul_left' (inv_ne_zero hb.ne')
        have hrew : (fun x : ℝ => stdGaussDensity (b⁻¹ * x + -(a * u / b))) =
            fun x : ℝ => stdGaussDensity ((x - a * u) / b) := by
          funext x; congr 1; field_simp [hb.ne']; ring
        rw [hrew] at hcomp
        exact hcomp.const_mul (stdGaussDensity u)
      · have hslice : (fun u : ℝ => ∫ x : ℝ, ‖stdGaussDensity u * stdGaussDensity ((x - a * u) / b)‖) =
            fun u : ℝ => b * stdGaussDensity u := by
          funext u
          have hnn : ∀ x, ‖stdGaussDensity u * stdGaussDensity ((x - a * u) / b)‖ =
              stdGaussDensity u * stdGaussDensity ((x - a * u) / b) := fun x =>
            abs_of_pos (mul_pos (stdGaussDensity_pos u) (stdGaussDensity_pos _))
          simp_rw [hnn, integral_const_mul]
          have hsub := integral_comp_mul_add_real stdGaussDensity (inv_ne_zero hb.ne')
            (-(a * u / b))
          have hrew : (fun x : ℝ => stdGaussDensity (b⁻¹ * x + -(a * u / b))) =
              fun x : ℝ => stdGaussDensity ((x - a * u) / b) := by
            funext x; congr 1; field_simp [hb.ne']; ring
          rw [hrew, abs_inv, abs_of_pos hb, inv_inv, integral_stdGaussDensity, mul_one] at hsub
          rw [hsub, mul_comm]
        rw [hslice]
        exact integrable_stdGaussDensity.const_mul b
    exact hdom_int.mono' hF_cont.aestronglyMeasurable (Eventually.of_forall hnorm_le)
  -- Execute the Fubini swap and evaluate the inner `x`-integral.
  rw [integral_stdGauss_eq]
  simp_rw [hinner_eq]
  have hpull : (fun x : ℝ => stdGaussDensity x * (b⁻¹ * ∫ u, φ u * stdGaussDensity ((u - a * x) / b))) =
      fun x : ℝ => b⁻¹ * ∫ u, stdGaussDensity x * (φ u * stdGaussDensity ((u - a * x) / b)) := by
    funext x
    rw [integral_const_mul]
    ring
  rw [hpull, integral_const_mul, integral_integral_swap hF_int]
  have heval_u : ∀ u : ℝ,
      ∫ x : ℝ, stdGaussDensity x * (φ u * stdGaussDensity ((u - a * x) / b)) =
        b * (stdGaussDensity u * φ u) := by
    intro u
    have hrew : (fun x : ℝ => stdGaussDensity x * (φ u * stdGaussDensity ((u - a * x) / b))) =
        fun x : ℝ => (stdGaussDensity u * φ u) * stdGaussDensity ((x - a * u) / b) := by
      funext x
      calc stdGaussDensity x * (φ u * stdGaussDensity ((u - a * x) / b))
          = φ u * (stdGaussDensity x * stdGaussDensity ((u - a * x) / b)) := by ring
        _ = φ u * (stdGaussDensity u * stdGaussDensity ((x - a * u) / b)) := by rw [hdens_prod x u]
        _ = (stdGaussDensity u * φ u) * stdGaussDensity ((x - a * u) / b) := by ring
    rw [hrew, integral_const_mul]
    have hsub := integral_comp_mul_add_real stdGaussDensity (inv_ne_zero hb.ne')
      (-(a * u / b))
    have hrew2 : (fun x : ℝ => stdGaussDensity (b⁻¹ * x + -(a * u / b))) =
        fun x : ℝ => stdGaussDensity ((x - a * u) / b) := by
      funext x; congr 1; field_simp [hb.ne']; ring
    rw [hrew2, abs_inv, abs_of_pos hb, inv_inv, integral_stdGaussDensity, mul_one] at hsub
    rw [hsub, mul_comm]
  simp_rw [heval_u]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul, integral_stdGauss_eq]

/-- Ornstein–Uhlenbeck semigroup on `ℝ`:
    `ouSemigroup t h x = ∫ z, h (e^{-t} x + √(1 - e^{-2t}) z) ∂stdGauss`. -/
def ouSemigroup (t : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * z) ∂stdGauss

/-- Bounded `C²` regularity data on `ℝ`. -/
structure IsBoundedC2 (f : ℝ → ℝ) where
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  hf' : ∀ x, HasDerivAt f (f' x) x
  hf'' : ∀ x, HasDerivAt f' (f'' x) x
  hf''_cont : Continuous f''
  M0 : ℝ
  M1 : ℝ
  M2 : ℝ
  hM0 : ∀ x, |f x| ≤ M0
  hM1 : ∀ x, |f' x| ≤ M1
  hM2 : ∀ x, |f'' x| ≤ M2

lemma IsBoundedC2.continuous {f : ℝ → ℝ} (hf : IsBoundedC2 f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (hf.hf' x).continuousAt

lemma IsBoundedC2.continuous_f' {f : ℝ → ℝ} (hf : IsBoundedC2 f) : Continuous hf.f' :=
  continuous_iff_continuousAt.mpr fun x => (hf.hf'' x).continuousAt

lemma ouSemigroup_zero (h : ℝ → ℝ) (x : ℝ) :
    ouSemigroup 0 h x = h x := by
  unfold ouSemigroup
  simp [integral_const, probReal_univ]

lemma ouSemigroup_bounds {h : ℝ → ℝ} {c M : ℝ} (hc : ∀ u, c ≤ h u) (hM : ∀ u, h u ≤ M)
    (hcont : Continuous h) (t x : ℝ) :
    c ≤ ouSemigroup t h x ∧ ouSemigroup t h x ≤ M := by
  have hbd : ∀ u, |h u| ≤ max |c| |M| := fun u => by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le c, hc u, le_max_left |c| |M|]
    · linarith [le_abs_self M, hM u, le_max_right |c| |M|]
  have hint : Integrable (fun z => h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * z))
      stdGauss :=
    integrable_stdGauss_of_bounded
      (hcont.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
      fun z => hbd _
  constructor
  · have h1 := integral_mono (integrable_const c) hint fun z => hc _
    simpa [integral_const, probReal_univ, ouSemigroup] using h1
  · have h2 := integral_mono hint (integrable_const M) fun z => hM _
    simpa [integral_const, probReal_univ, ouSemigroup] using h2

lemma ouSemigroup_integral_eq {t : ℝ} (ht : 0 < t) {h : ℝ → ℝ}
    (hcont : Continuous h) {M : ℝ} (hbd : ∀ u, |h u| ≤ M) :
    ∫ x, ouSemigroup t h x ∂stdGauss = ∫ u, h u ∂stdGauss := by
  have hexp_lt : Real.exp (-2 * t) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hb_pos : 0 < Real.sqrt (1 - Real.exp (-2 * t)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hab : (Real.exp (-t)) ^ 2 + (Real.sqrt (1 - Real.exp (-2 * t))) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * (-t) = -2 * t := by push_cast; ring
    rw [h2]; ring
  exact stdGauss_rotation_invariance hb_pos hab hcont hbd

lemma ouSemigroup_hasDerivAt_x (t : ℝ) {h : ℝ → ℝ} (hh : IsBoundedC2 h) (x : ℝ) :
    HasDerivAt (ouSemigroup t h) (Real.exp (-t) * ouSemigroup t hh.f' x) x := by
  let a : ℝ := Real.exp (-t)
  let b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have hM1_nn : 0 ≤ hh.M1 := (abs_nonneg (hh.f' 0)).trans (hh.hM1 0)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGauss)
    (F := fun s z => h (a * s + b * z))
    (F' := fun s z => a * hh.f' (a * s + b * z))
    (x₀ := x)
    (s := Set.univ)
    (bound := fun _ => a * hh.M1)
    Filter.univ_mem
    (Eventually.of_forall fun s =>
      (hh.continuous.comp ((continuous_const).add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (integrable_stdGauss_of_bounded
      (hh.continuous.comp ((continuous_const).add (continuous_const.mul continuous_id))).aestronglyMeasurable
      fun z => hh.hM0 _)
    ((continuous_const.mul (hh.continuous_f'.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
    (Eventually.of_forall fun z s _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
      exact mul_le_mul_of_nonneg_left (hh.hM1 _) (Real.exp_pos (-t)).le)
    (integrable_const _)
    (Eventually.of_forall fun z s _ => by
      have hlin : HasDerivAt (fun u : ℝ => a * u + b * z) a s := by
        simpa using ((hasDerivAt_id s).const_mul a).add_const (b * z)
      exact ((hh.hf' (a * s + b * z)).comp s hlin).congr_deriv (by ring))
  have h2 := hdiff.2
  rw [integral_const_mul] at h2
  exact h2

lemma ouSemigroup_hasDerivAt_xx (t : ℝ) {h : ℝ → ℝ} (hh : IsBoundedC2 h) (x : ℝ) :
    HasDerivAt (fun s => Real.exp (-t) * ouSemigroup t hh.f' s)
      (Real.exp (-2 * t) * ouSemigroup t hh.f'' x) x := by
  let a : ℝ := Real.exp (-t)
  let b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have hM2_nn : 0 ≤ hh.M2 := (abs_nonneg (hh.f'' 0)).trans (hh.hM2 0)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGauss)
    (F := fun s z => hh.f' (a * s + b * z))
    (F' := fun s z => a * hh.f'' (a * s + b * z))
    (x₀ := x)
    (s := Set.univ)
    (bound := fun _ => a * hh.M2)
    Filter.univ_mem
    (Eventually.of_forall fun s =>
      (hh.continuous_f'.comp ((continuous_const).add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (integrable_stdGauss_of_bounded
      (hh.continuous_f'.comp ((continuous_const).add (continuous_const.mul continuous_id))).aestronglyMeasurable
      fun z => hh.hM1 _)
    ((continuous_const.mul (hh.hf''_cont.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
    (Eventually.of_forall fun z s _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
      exact mul_le_mul_of_nonneg_left (hh.hM2 _) (Real.exp_pos (-t)).le)
    (integrable_const _)
    (Eventually.of_forall fun z s _ => by
      have hlin : HasDerivAt (fun u : ℝ => a * u + b * z) a s := by
        simpa using ((hasDerivAt_id s).const_mul a).add_const (b * z)
      exact ((hh.hf'' (a * s + b * z)).comp s hlin).congr_deriv (by ring))
  have h2 := hdiff.2.const_mul a
  rw [integral_const_mul] at h2
  have hexp : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  exact h2.congr_deriv (by dsimp only [ouSemigroup, a, b]; rw [hexp]; ring)

/-- **Exact Ornstein–Uhlenbeck Heat Equation**:
    For `t > 0`, `∂_t (P_t h)(x) = (P_t h)''(x) - x (P_t h)'(x)`. -/
lemma ouSemigroup_hasDerivAt_t {t : ℝ} (ht : 0 < t) {h : ℝ → ℝ} (hh : IsBoundedC2 h) (x : ℝ) :
    HasDerivAt (fun s => ouSemigroup s h x)
      (Real.exp (-2 * t) * ouSemigroup t hh.f'' x - x * (Real.exp (-t) * ouSemigroup t hh.f' x)) t := by
  let a : ℝ → ℝ := fun s => Real.exp (-s)
  let b : ℝ → ℝ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
  have hrad_pos : ∀ s : ℝ, t / 2 < s → 0 < 1 - Real.exp (-2 * s) := by
    intro s hs
    have hlt : Real.exp (-2 * s) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have ha_deriv : ∀ s : ℝ, HasDerivAt a (-a s) s := fun s => by
    have h1 : HasDerivAt (fun u : ℝ => -u) (-1) s := (hasDerivAt_id s).neg
    convert h1.exp using 1; ring
  have hb_deriv : ∀ s : ℝ, t / 2 < s → HasDerivAt b (Real.exp (-2 * s) / b s) s := by
    intro s hs
    have hrad := hrad_pos s hs
    have hinner : HasDerivAt (fun u : ℝ => 1 - Real.exp (-2 * u)) (2 * Real.exp (-2 * s)) s := by
      have h1 : HasDerivAt (fun u : ℝ => -2 * u) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
      convert (h1.exp.const_sub 1) using 1; ring
    have hsq := hinner.sqrt hrad.ne'
    convert hsq using 1
    have hb_ne : b s ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    dsimp only [b]
    field_simp [hb_ne]
  have hM1_nn : 0 ≤ hh.M1 := (abs_nonneg (hh.f' 0)).trans (hh.hM1 0)
  let C_b : ℝ := (Real.sqrt (1 - Real.exp (-t)))⁻¹
  have hCb_pos : 0 < C_b := inv_pos.mpr (Real.sqrt_pos.mpr (by
    have : Real.exp (-t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith))
  have hbound_int : Integrable (fun z : ℝ => (|x| + C_b * |z|) * hh.M1) stdGauss := by
    have hz_int : Integrable (fun z : ℝ => |z|) stdGauss := by
      unfold stdGauss
      rw [integrable_withDensity_iff_integrable_smul₀'
        (continuous_stdGaussDensity.measurable.ennreal_ofReal.aemeasurable)
        (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
      have hrew : (fun z : ℝ => (ENNReal.ofReal (stdGaussDensity z)).toReal • |z|) =
          fun z : ℝ => |z| * stdGaussDensity z := by
        funext z
        rw [ENNReal.toReal_ofReal (stdGaussDensity_nonneg z), smul_eq_mul, mul_comm]
      rw [hrew]
      exact integrable_x_mul_stdGaussDensity
    exact ((integrable_const |x|).add (hz_int.const_mul C_b)).mul_const hh.M1
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGauss)
    (F := fun s z => h (a s * x + b s * z))
    (F' := fun s z => hh.f' (a s * x + b s * z) * (-a s * x + (Real.exp (-2 * s) / b s) * z))
    (x₀ := t)
    (s := Set.Ioi (t / 2))
    (bound := fun z => (|x| + C_b * |z|) * hh.M1)
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun s =>
      (hh.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (integrable_stdGauss_of_bounded
      (hh.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
      fun z => hh.hM0 _)
    (((hh.continuous_f'.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun z s hs => by
      have hs_pos : 0 < s := by
        have : t / 2 < s := hs
        linarith
      have ha_le : a s ≤ 1 := by
        dsimp only [a]; rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      have he2_le : Real.exp (-2 * s) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      have hrad_ge : 1 - Real.exp (-t) ≤ 1 - Real.exp (-2 * s) := by
        have : Real.exp (-2 * s) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by
          have : t / 2 < s := hs; linarith)
        linarith
      have hb_ge : Real.sqrt (1 - Real.exp (-t)) ≤ b s := Real.sqrt_le_sqrt hrad_ge
      have hb_pos : 0 < b s := Real.sqrt_pos.mpr (hrad_pos s hs)
      have hinv_le : (b s)⁻¹ ≤ C_b :=
        inv_anti₀ (Real.sqrt_pos.mpr (by
          have : Real.exp (-t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
          linarith)) hb_ge
      have hfrac_le : Real.exp (-2 * s) / b s ≤ C_b := by
        rw [div_eq_mul_inv]
        calc Real.exp (-2 * s) * (b s)⁻¹ ≤ 1 * (b s)⁻¹ :=
              mul_le_mul_of_nonneg_right he2_le (inv_nonneg.mpr hb_pos.le)
          _ = (b s)⁻¹ := one_mul _
          _ ≤ C_b := hinv_le
      rw [Real.norm_eq_abs, abs_mul]
      have hlin_bd : |-a s * x + Real.exp (-2 * s) / b s * z| ≤ |x| + C_b * |z| := by
        calc |-a s * x + Real.exp (-2 * s) / b s * z|
            ≤ |-a s * x| + |Real.exp (-2 * s) / b s * z| := abs_add_le _ _
          _ = a s * |x| + (Real.exp (-2 * s) / b s) * |z| := by
              rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_mul,
                abs_of_pos (div_pos (Real.exp_pos _) hb_pos)]
          _ ≤ 1 * |x| + C_b * |z| :=
              add_le_add (mul_le_mul_of_nonneg_right ha_le (abs_nonneg x))
                (mul_le_mul_of_nonneg_right hfrac_le (abs_nonneg z))
          _ = |x| + C_b * |z| := by rw [one_mul]
      calc |hh.f' (a s * x + b s * z)| * |-a s * x + Real.exp (-2 * s) / b s * z|
          ≤ hh.M1 * (|x| + C_b * |z|) :=
            mul_le_mul (hh.hM1 _) hlin_bd (abs_nonneg _) hM1_nn
        _ = (|x| + C_b * |z|) * hh.M1 := mul_comm _ _)
    hbound_int
    (Eventually.of_forall fun z s hs => by
      have hinner : HasDerivAt (fun u => a u * x + b u * z)
          (-a s * x + (Real.exp (-2 * s) / b s) * z) s :=
        ((ha_deriv s).mul_const x).add ((hb_deriv s hs).mul_const z)
      exact (hh.hf' (a s * x + b s * z)).comp s hinner)
  -- Apply Gaussian IBP in `z` to convert the `z`-term into `b(t) * P_t(h'')(x)`.
  have hibp := stdGauss_ibp
    (φ := fun z => hh.f' (a t * x + b t * z))
    (φ' := fun z => b t * hh.f'' (a t * x + b t * z))
    (fun z => by
      have hlin : HasDerivAt (fun u : ℝ => a t * x + b t * u) (b t) z := by
        simpa using ((hasDerivAt_id z).const_mul (b t)).const_add (a t * x)
      exact ((hh.hf'' (a t * x + b t * z)).comp z hlin).congr_deriv (by ring))
    (continuous_const.mul (hh.hf''_cont.comp (continuous_const.add (continuous_const.mul continuous_id))))
    (M₀ := hh.M1) (M₁ := |b t| * hh.M2)
    (fun z => hh.hM1 _)
    (fun z => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hh.hM2 _) (abs_nonneg _))
  have hb_pos : 0 < b t := Real.sqrt_pos.mpr (hrad_pos t (by linarith))
  have h1_int : Integrable (fun z => (-a t * x) * hh.f' (a t * x + b t * z)) stdGauss :=
    (integrable_stdGauss_of_bounded
      (hh.continuous_f'.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
      fun z => hh.hM1 _).const_mul _
  have h2_int : Integrable (fun z => (Real.exp (-2 * t) / b t) * (z * hh.f' (a t * x + b t * z))) stdGauss := by
    have hz_int : Integrable (fun z : ℝ => z * hh.f' (a t * x + b t * z)) stdGauss := by
      unfold stdGauss
      rw [integrable_withDensity_iff_integrable_smul₀'
        (continuous_stdGaussDensity.measurable.ennreal_ofReal.aemeasurable)
        (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
      have hrew : (fun z : ℝ => (ENNReal.ofReal (stdGaussDensity z)).toReal •
          (z * hh.f' (a t * x + b t * z))) =
          fun z : ℝ => stdGaussDensity z * (z * hh.f' (a t * x + b t * z)) := by
        funext z
        rw [ENNReal.toReal_ofReal (stdGaussDensity_nonneg z), smul_eq_mul]
      rw [hrew]
      refine (integrable_x_mul_stdGaussDensity.const_mul hh.M1).mono'
        (continuous_stdGaussDensity.mul (continuous_id.mul
          (hh.continuous_f'.comp (continuous_const.add (continuous_const.mul continuous_id))))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussDensity_pos z)]
      have h1 := mul_le_mul_of_nonneg_left (hh.hM1 (a t * x + b t * z))
        (mul_nonneg (stdGaussDensity_pos z).le (abs_nonneg z))
      linarith
    exact hz_int.const_mul _
  have heval :
      ∫ z, hh.f' (a t * x + b t * z) * (-a t * x + Real.exp (-2 * t) / b t * z) ∂stdGauss =
        Real.exp (-2 * t) * ouSemigroup t hh.f'' x - x * (Real.exp (-t) * ouSemigroup t hh.f' x) := by
    have hsplit : (fun z => hh.f' (a t * x + b t * z) * (-a t * x + Real.exp (-2 * t) / b t * z)) =
        fun z => (-a t * x) * hh.f' (a t * x + b t * z) +
          (Real.exp (-2 * t) / b t) * (z * hh.f' (a t * x + b t * z)) := by
      funext z; ring
    rw [hsplit, integral_add h1_int h2_int, integral_const_mul, integral_const_mul,
      hibp, integral_const_mul]
    have hcancel : (Real.exp (-2 * t) / b t) * b t = Real.exp (-2 * t) :=
      div_mul_cancel₀ _ hb_pos.ne'
    rw [← mul_assoc, hcancel]
    dsimp only [ouSemigroup, a, b]
    ring
  rw [heval] at hdiff
  exact hdiff.2

set_option maxHeartbeats 800000 in
/-- **Unconditional 1D Gross Gaussian Log-Sobolev Inequality (Strictly Positive Bounded `C²`)**:
    For every bounded `C²` function `h : ℝ → ℝ` with uniform lower bound `0 < c ≤ h`:
    `relEntropy stdGauss h ≤ (1 / 2) * ∫ x, (h'(x))² / h(x) ∂stdGauss`. -/
theorem stdGauss_lsi_pos {h : ℝ → ℝ} (hh : IsBoundedC2 h) {c : ℝ} (hc : 0 < c)
    (hh_ge : ∀ x, c ≤ h x) :
    relEntropy stdGauss h ≤ (1 / 2 : ℝ) * ∫ x, (hh.f' x) ^ 2 / h x ∂stdGauss := by
  have hM0_nn : 0 ≤ hh.M0 := (abs_nonneg (h 0)).trans (hh.hM0 0)
  have hM1_nn : 0 ≤ hh.M1 := (abs_nonneg (hh.f' 0)).trans (hh.hM1 0)
  have hM2_nn : 0 ≤ hh.M2 := (abs_nonneg (hh.f'' 0)).trans (hh.hM2 0)
  have hh_le : ∀ x, h x ≤ hh.M0 := fun x => (le_abs_self (h x)).trans (hh.hM0 x)
  have hc_le_M0 : c ≤ hh.M0 := (hh_ge 0).trans (hh_le 0)
  -- Define `Φ(t) = ∫ (P_t h) log (P_t h) dγ₁`.
  let Φ : ℝ → ℝ := fun t => ∫ x, ouSemigroup t h x * Real.log (ouSemigroup t h x) ∂stdGauss
  let I : ℝ → ℝ := fun t =>
    ∫ x, (Real.exp (-t) * ouSemigroup t hh.f' x) ^ 2 / ouSemigroup t h x ∂stdGauss
  -- Step 1: Derivative `Φ'(t) = -I(t)` for every `t > 0`.
  have hΦ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt Φ (-I t) t := by
    intro t ht
    have hP_pos : ∀ s x, c ≤ ouSemigroup s h x := fun s x =>
      (ouSemigroup_bounds hh_ge hh_le hh.continuous s x).1
    have hP_le : ∀ s x, ouSemigroup s h x ≤ hh.M0 := fun s x =>
      (ouSemigroup_bounds hh_ge hh_le hh.continuous s x).2
    have hlog_bd : ∃ L : ℝ, 0 ≤ L ∧ ∀ u : ℝ, c ≤ u → u ≤ hh.M0 → |Real.log u + 1| ≤ L := by
      refine ⟨max |Real.log c + 1| |Real.log hh.M0 + 1|, le_trans (abs_nonneg _) (le_max_left _ _),
        fun u hu1 hu2 => ?_⟩
      have h1 : Real.log c ≤ Real.log u := Real.log_le_log hc hu1
      have h2 : Real.log u ≤ Real.log hh.M0 := Real.log_le_log (lt_of_lt_of_le hc hu1) hu2
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log c + 1), le_max_left |Real.log c + 1| |Real.log hh.M0 + 1|]
      · linarith [le_abs_self (Real.log hh.M0 + 1), le_max_right |Real.log c + 1| |Real.log hh.M0 + 1|]
    obtain ⟨L, hL_nn, hL_bd⟩ := hlog_bd
    have hPt_cont : ∀ s : ℝ, Continuous (ouSemigroup s h) := fun s =>
      continuous_iff_continuousAt.mpr fun x => (ouSemigroup_hasDerivAt_x s hh x).continuousAt
    have hPt'_cont : ∀ s : ℝ, Continuous (fun x => Real.exp (-s) * ouSemigroup s hh.f' x) := fun s =>
      continuous_iff_continuousAt.mpr fun x => (ouSemigroup_hasDerivAt_xx s hh x).continuousAt
    have hPt''_cont : ∀ s : ℝ, Continuous (fun x => Real.exp (-2 * s) * ouSemigroup s hh.f'' x) := by
      intro s
      refine continuous_const.mul ?_
      refine continuous_of_dominated
        (bound := fun _ => hh.M2)
        (fun x => (hh.hf''_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
        (fun x => Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]; exact hh.hM2 _)
        (integrable_const hh.M2)
        (Eventually.of_forall fun z =>
          hh.hf''_cont.comp ((continuous_const.mul continuous_id).add continuous_const))
    have hP'_bd : ∀ s x, |ouSemigroup s hh.f' x| ≤ hh.M1 := fun s x => by
      have h := ouSemigroup_bounds (fun u => (abs_le.mp (hh.hM1 u)).1)
        (fun u => (abs_le.mp (hh.hM1 u)).2) hh.continuous_f' s x
      exact abs_le.mpr h
    have hP''_bd : ∀ s x, |ouSemigroup s hh.f'' x| ≤ hh.M2 := fun s x => by
      have h := ouSemigroup_bounds (fun u => (abs_le.mp (hh.hM2 u)).1)
        (fun u => (abs_le.mp (hh.hM2 u)).2) hh.hf''_cont s x
      exact abs_le.mpr h
    have hbound_int : Integrable (fun x : ℝ => L * (hh.M2 + |x| * hh.M1)) stdGauss := by
      have hx_int : Integrable (fun x : ℝ => |x|) stdGauss := by
        unfold stdGauss
        rw [integrable_withDensity_iff_integrable_smul₀'
          (continuous_stdGaussDensity.measurable.ennreal_ofReal.aemeasurable)
          (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
        have hrew : (fun x : ℝ => (ENNReal.ofReal (stdGaussDensity x)).toReal • |x|) =
            fun x : ℝ => |x| * stdGaussDensity x := by
          funext x; rw [ENNReal.toReal_ofReal (stdGaussDensity_nonneg x), smul_eq_mul, mul_comm]
        rw [hrew]; exact integrable_x_mul_stdGaussDensity
      exact ((integrable_const hh.M2).add (hx_int.mul_const hh.M1)).const_mul L
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := stdGauss)
      (F := fun s x => ouSemigroup s h x * Real.log (ouSemigroup s h x))
      (F' := fun s x =>
        (Real.exp (-2 * s) * ouSemigroup s hh.f'' x - x * (Real.exp (-s) * ouSemigroup s hh.f' x)) *
          (Real.log (ouSemigroup s h x) + 1))
      (x₀ := t)
      (s := Set.Ioi (t / 2))
      (bound := fun x => L * (hh.M2 + |x| * hh.M1))
      (Ioi_mem_nhds (by linarith))
      (Eventually.of_forall fun s =>
        (Real.continuous_mul_log.comp (hPt_cont s)).aestronglyMeasurable)
      (integrable_stdGauss_of_bounded
        (Real.continuous_mul_log.comp (hPt_cont t)).aestronglyMeasurable
        (M := hh.M0 * (L + 1))
        (fun x => by
          rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc (hP_pos t x))]
          have hlog : |Real.log (ouSemigroup t h x)| ≤ L + 1 := by
            have hL1 := hL_bd _ (hP_pos t x) (hP_le t x)
            have htri : |Real.log (ouSemigroup t h x)| ≤ |Real.log (ouSemigroup t h x) + 1| + 1 := by
              have hsub := abs_sub (Real.log (ouSemigroup t h x) + 1) (1 : ℝ)
              simp only [add_sub_cancel_right, abs_one] at hsub
              exact hsub
            linarith
          exact mul_le_mul (hP_le t x) hlog (abs_nonneg _) hM0_nn))
      ((((hPt''_cont t).sub (continuous_id.mul (hPt'_cont t))).mul
        (((hPt_cont t).log fun x => (lt_of_lt_of_le hc (hP_pos t x)).ne').add continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun x s hs => by
        have hs_pos : 0 < s := by
          have : t / 2 < s := hs; linarith
        have he1 : Real.exp (-s) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
        have he2 : Real.exp (-2 * s) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |Real.exp (-2 * s) * ouSemigroup s hh.f'' x -
            x * (Real.exp (-s) * ouSemigroup s hh.f' x)| ≤ hh.M2 + |x| * hh.M1 := by
          calc |Real.exp (-2 * s) * ouSemigroup s hh.f'' x -
                x * (Real.exp (-s) * ouSemigroup s hh.f' x)|
              ≤ |Real.exp (-2 * s) * ouSemigroup s hh.f'' x| +
                |x * (Real.exp (-s) * ouSemigroup s hh.f' x)| := abs_sub _ _
            _ = Real.exp (-2 * s) * |ouSemigroup s hh.f'' x| +
                |x| * (Real.exp (-s) * |ouSemigroup s hh.f' x|) := by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
                    abs_of_pos (Real.exp_pos _)]
            _ ≤ 1 * hh.M2 + |x| * (1 * hh.M1) :=
                add_le_add (mul_le_mul he2 (hP''_bd s x) (abs_nonneg _) zero_le_one)
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul he1 (hP'_bd s x) (abs_nonneg _) zero_le_one) (abs_nonneg x))
            _ = hh.M2 + |x| * hh.M1 := by ring
        calc |Real.exp (-2 * s) * ouSemigroup s hh.f'' x -
              x * (Real.exp (-s) * ouSemigroup s hh.f' x)| * |Real.log (ouSemigroup s h x) + 1|
            ≤ (hh.M2 + |x| * hh.M1) * L :=
              mul_le_mul h1 (hL_bd _ (hP_pos s x) (hP_le s x)) (abs_nonneg _) (by positivity)
          _ = L * (hh.M2 + |x| * hh.M1) := mul_comm _ _)
      hbound_int
      (Eventually.of_forall fun x s hs => by
        have hs_pos : 0 < s := by
          have : t / 2 < s := hs; linarith
        have hP := ouSemigroup_hasDerivAt_t hs_pos hh x
        have hpos : 0 < ouSemigroup s h x := lt_of_lt_of_le hc (hP_pos s x)
        have hlog := hP.log hpos.ne'
        exact (hP.mul hlog).congr_deriv (by field_simp [hpos.ne']))
    -- Apply Gaussian IBP to `φ(x) = (P_t h)'(x) * (log(P_t h)(x) + 1)`.
    let u : ℝ → ℝ := ouSemigroup t h
    let u' : ℝ → ℝ := fun x => Real.exp (-t) * ouSemigroup t hh.f' x
    let u'' : ℝ → ℝ := fun x => Real.exp (-2 * t) * ouSemigroup t hh.f'' x
    have hibp := stdGauss_ibp
      (φ := fun x => u' x * (Real.log (u x) + 1))
      (φ' := fun x => u'' x * (Real.log (u x) + 1) + (u' x) ^ 2 / u x)
      (fun x => by
        have hu := ouSemigroup_hasDerivAt_x t hh x
        have hu' := ouSemigroup_hasDerivAt_xx t hh x
        have hpos : 0 < u x := lt_of_lt_of_le hc (hP_pos t x)
        have hlog : HasDerivAt (fun s => Real.log (u s) + 1) (u' x / u x) x :=
          (hu.log hpos.ne').add_const 1
        exact (hu'.mul hlog).congr_deriv (by ring))
      (((hPt''_cont t).mul (((hPt_cont t).log fun x => (lt_of_lt_of_le hc (hP_pos t x)).ne').add continuous_const)).add
        (((hPt'_cont t).pow 2).div (hPt_cont t) fun x => (lt_of_lt_of_le hc (hP_pos t x)).ne'))
      (M₀ := (Real.exp (-t) * hh.M1) * L)
      (M₁ := (Real.exp (-2 * t) * hh.M2) * L + (Real.exp (-t) * hh.M1) ^ 2 / c)
      (fun x => by
        rw [abs_mul]
        have hu'_bd : |u' x| ≤ Real.exp (-t) * hh.M1 := by
          dsimp only [u']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hP'_bd t x) (Real.exp_pos _).le
        exact mul_le_mul hu'_bd (hL_bd _ (hP_pos t x) (hP_le t x)) (abs_nonneg _)
          (mul_nonneg (Real.exp_pos _).le hM1_nn))
      (fun x => by
        have hu'_bd : |u' x| ≤ Real.exp (-t) * hh.M1 := by
          dsimp only [u']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hP'_bd t x) (Real.exp_pos _).le
        have hu''_bd : |u'' x| ≤ Real.exp (-2 * t) * hh.M2 := by
          dsimp only [u'']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hP''_bd t x) (Real.exp_pos _).le
        have hpos : 0 < u x := lt_of_lt_of_le hc (hP_pos t x)
        calc |u'' x * (Real.log (u x) + 1) + (u' x) ^ 2 / u x|
            ≤ |u'' x * (Real.log (u x) + 1)| + |(u' x) ^ 2 / u x| := abs_add_le _ _
          _ = |u'' x| * |Real.log (u x) + 1| + (u' x) ^ 2 / u x := by
              rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
          _ ≤ (Real.exp (-2 * t) * hh.M2) * L + (Real.exp (-t) * hh.M1) ^ 2 / c := by
              refine add_le_add
                (mul_le_mul hu''_bd (hL_bd _ (hP_pos t x) (hP_le t x)) (abs_nonneg _)
                  (mul_nonneg (Real.exp_pos _).le hM2_nn)) ?_
              have hsq : (u' x) ^ 2 ≤ (Real.exp (-t) * hh.M1) ^ 2 := sq_le_sq_of_abs_le hu'_bd
              exact div_le_div₀ (sq_nonneg _) hsq hc (hP_pos t x))
    have hint1 : Integrable (fun x => u'' x * (Real.log (u x) + 1)) stdGauss :=
      integrable_stdGauss_of_bounded
        ((hPt''_cont t).mul (((hPt_cont t).log fun x => (lt_of_lt_of_le hc (hP_pos t x)).ne').add continuous_const)).aestronglyMeasurable
        (M := (Real.exp (-2 * t) * hh.M2) * L)
        (fun x => by
          rw [abs_mul]
          have hu''_bd : |u'' x| ≤ Real.exp (-2 * t) * hh.M2 := by
            dsimp only [u'']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (hP''_bd t x) (Real.exp_pos _).le
          exact mul_le_mul hu''_bd (hL_bd _ (hP_pos t x) (hP_le t x)) (abs_nonneg _)
            (mul_nonneg (Real.exp_pos _).le hM2_nn))
    have hint2 : Integrable (fun x => x * (u' x * (Real.log (u x) + 1))) stdGauss := by
      unfold stdGauss
      rw [integrable_withDensity_iff_integrable_smul₀'
        (continuous_stdGaussDensity.measurable.ennreal_ofReal.aemeasurable)
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      have hrew : (fun x : ℝ => (ENNReal.ofReal (stdGaussDensity x)).toReal •
          (x * (u' x * (Real.log (u x) + 1)))) =
          fun x : ℝ => stdGaussDensity x * (x * (u' x * (Real.log (u x) + 1))) := by
        funext x; rw [ENNReal.toReal_ofReal (stdGaussDensity_nonneg x), smul_eq_mul]
      rw [hrew]
      refine (integrable_x_mul_stdGaussDensity.const_mul ((Real.exp (-t) * hh.M1) * L)).mono'
        (continuous_stdGaussDensity.mul (continuous_id.mul ((hPt'_cont t).mul
          (((hPt_cont t).log fun x => (lt_of_lt_of_le hc (hP_pos t x)).ne').add continuous_const)))).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have hu'_bd : |u' x| ≤ Real.exp (-t) * hh.M1 := by
        dsimp only [u']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hP'_bd t x) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (stdGaussDensity_pos x)]
      have hmul := mul_le_mul hu'_bd (hL_bd _ (hP_pos t x) (hP_le t x)) (abs_nonneg _)
        (mul_nonneg (Real.exp_pos _).le hM1_nn)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (mul_nonneg (stdGaussDensity_pos x).le (abs_nonneg x))
      linarith
    have hint3 : Integrable (fun x => (u' x) ^ 2 / u x) stdGauss :=
      integrable_stdGauss_of_bounded
        (((hPt'_cont t).pow 2).div (hPt_cont t) fun x => (lt_of_lt_of_le hc (hP_pos t x)).ne').aestronglyMeasurable
        (M := (Real.exp (-t) * hh.M1) ^ 2 / c)
        (fun x => by
          have hu'_bd : |u' x| ≤ Real.exp (-t) * hh.M1 := by
            dsimp only [u']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (hP'_bd t x) (Real.exp_pos _).le
          have hpos : 0 < u x := lt_of_lt_of_le hc (hP_pos t x)
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
          have hsq : (u' x) ^ 2 ≤ (Real.exp (-t) * hh.M1) ^ 2 := sq_le_sq_of_abs_le hu'_bd
          exact div_le_div₀ (sq_nonneg _) hsq hc (hP_pos t x))
    have hrew : (fun x => (u'' x - x * u' x) * (Real.log (u x) + 1)) =
        fun x => u'' x * (Real.log (u x) + 1) - x * (u' x * (Real.log (u x) + 1)) := by
      funext x; ring
    have heq_int : ∫ x, (u'' x - x * u' x) * (Real.log (u x) + 1) ∂stdGauss = -I t := by
      rw [hrew, integral_sub hint1 hint2, hibp, integral_add hint1 hint3]
      dsimp only [I, u, u']
      ring
    convert hdiff.2 using 1
    exact heq_int.symm
  -- Step 2: Exponential Fisher-information contraction `I(t) ≤ e^{-2t} I(0)`.
  have hI_le : ∀ t : ℝ, 0 < t → I t ≤ Real.exp (-2 * t) * ∫ x, (hh.f' x) ^ 2 / h x ∂stdGauss := by
    intro t ht
    have hpt : ∀ x : ℝ,
        (Real.exp (-t) * ouSemigroup t hh.f' x) ^ 2 / ouSemigroup t h x ≤
          Real.exp (-2 * t) * ouSemigroup t (fun u => (hh.f' u) ^ 2 / h u) x := by
      intro x
      let a : ℝ := Real.exp (-t)
      let b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
      have hPx_pos : 0 < ouSemigroup t h x :=
        lt_of_lt_of_le hc (ouSemigroup_bounds hh_ge hh_le hh.continuous t x).1
      -- Cauchy–Schwarz on `P_t(h')`: `(P_t h')² ≤ (P_t h) * P_t((h')² / h)`.
      have hcs : (ouSemigroup t hh.f' x) ^ 2 ≤
          ouSemigroup t h x * ouSemigroup t (fun u => (hh.f' u) ^ 2 / h u) x := by
        let α : ℝ → ℝ := fun z => Real.sqrt (h (a * x + b * z))
        let β_f : ℝ → ℝ := fun z => hh.f' (a * x + b * z) / Real.sqrt (h (a * x + b * z))
        have hα2 : ∀ z, (α z) ^ 2 = h (a * x + b * z) := fun z =>
          Real.sq_sqrt (lt_of_lt_of_le hc (hh_ge _)).le
        have hβ2 : ∀ z, (β_f z) ^ 2 = (hh.f' (a * x + b * z)) ^ 2 / h (a * x + b * z) := fun z => by
          dsimp only [β_f]
          rw [div_pow, Real.sq_sqrt (lt_of_lt_of_le hc (hh_ge _)).le]
        have hαβ : ∀ z, α z * β_f z = hh.f' (a * x + b * z) := fun z => by
          dsimp only [α, β_f]
          have hpos : 0 < Real.sqrt (h (a * x + b * z)) :=
            Real.sqrt_pos.mpr (lt_of_lt_of_le hc (hh_ge _))
          field_simp [hpos.ne']
        have hint_α2 : Integrable (fun z => (α z) ^ 2) stdGauss := by
          simp_rw [hα2]
          exact integrable_stdGauss_of_bounded
            (hh.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
            fun z => hh.hM0 _
        have hint_β2 : Integrable (fun z => (β_f z) ^ 2) stdGauss := by
          simp_rw [hβ2]
          exact integrable_stdGauss_of_bounded
            (((hh.continuous_f'.pow 2).div hh.continuous
              fun u => (lt_of_lt_of_le hc (hh_ge u)).ne').comp
              (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
            (M := hh.M1 ^ 2 / c)
            (fun z => by
              rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le hc (hh_ge _)).le)]
              have hsq : (hh.f' (a * x + b * z)) ^ 2 ≤ hh.M1 ^ 2 :=
                sq_le_sq_of_abs_le (hh.hM1 (a * x + b * z))
              exact div_le_div₀ (sq_nonneg _) hsq hc (hh_ge _))
        have hint_αβ : Integrable (fun z => α z * β_f z) stdGauss := by
          simp_rw [hαβ]
          exact integrable_stdGauss_of_bounded
            (hh.continuous_f'.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
            fun z => hh.hM1 _
        -- Standard quadratic discriminant proof of Cauchy–Schwarz: `0 ≤ ∫ (s α - β)² dγ₁`.
        have hdisc : ∀ s : ℝ, 0 ≤ s ^ 2 * (∫ z, (α z) ^ 2 ∂stdGauss) -
            2 * s * (∫ z, α z * β_f z ∂stdGauss) + (∫ z, (β_f z) ^ 2 ∂stdGauss) := by
          intro s
          have hnn : 0 ≤ ∫ z, (s * α z - β_f z) ^ 2 ∂stdGauss :=
            integral_nonneg fun z => sq_nonneg _
          have hexp : (fun z => (s * α z - β_f z) ^ 2) =
              fun z => (s ^ 2 * (α z) ^ 2 - 2 * s * (α z * β_f z)) + (β_f z) ^ 2 := by
            funext z; ring
          have hsub_int : Integrable (fun z => s ^ 2 * (α z) ^ 2 - 2 * s * (α z * β_f z)) stdGauss :=
            (hint_α2.const_mul (s ^ 2)).sub (hint_αβ.const_mul (2 * s))
          rw [hexp, integral_add hsub_int hint_β2,
            integral_sub (hint_α2.const_mul (s ^ 2)) (hint_αβ.const_mul (2 * s)),
            integral_const_mul, integral_const_mul] at hnn
          exact hnn
        have hA_eq : ∫ z, (α z) ^ 2 ∂stdGauss = ouSemigroup t h x := by
          simp_rw [hα2]; rfl
        have hB_eq : ∫ z, α z * β_f z ∂stdGauss = ouSemigroup t hh.f' x := by
          simp_rw [hαβ]; rfl
        have hC_eq : ∫ z, (β_f z) ^ 2 ∂stdGauss =
            ouSemigroup t (fun u => (hh.f' u) ^ 2 / h u) x := by
          simp_rw [hβ2]; rfl
        have hspec := hdisc (ouSemigroup t hh.f' x / ouSemigroup t h x)
        rw [hA_eq, hB_eq, hC_eq] at hspec
        have hmul := mul_nonneg hPx_pos.le hspec
        have hsimp : ouSemigroup t h x *
            ((ouSemigroup t hh.f' x / ouSemigroup t h x) ^ 2 * ouSemigroup t h x -
              2 * (ouSemigroup t hh.f' x / ouSemigroup t h x) * ouSemigroup t hh.f' x +
              ouSemigroup t (fun u => (hh.f' u) ^ 2 / h u) x) =
            ouSemigroup t h x * ouSemigroup t (fun u => (hh.f' u) ^ 2 / h u) x -
              (ouSemigroup t hh.f' x) ^ 2 := by
          field_simp [hPx_pos.ne']
          ring
        linarith
      have hexp2 : (Real.exp (-t)) ^ 2 = Real.exp (-2 * t) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, hexp2, div_le_iff₀ hPx_pos]
      nlinarith [Real.exp_pos (-2 * t)]
    have hq_cont : Continuous (fun u => (hh.f' u) ^ 2 / h u) :=
      (hh.continuous_f'.pow 2).div hh.continuous fun u => (lt_of_lt_of_le hc (hh_ge u)).ne'
    have hq_bd : ∀ u, |(hh.f' u) ^ 2 / h u| ≤ hh.M1 ^ 2 / c := fun u => by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le hc (hh_ge u)).le)]
      have hsq : (hh.f' u) ^ 2 ≤ hh.M1 ^ 2 := sq_le_sq_of_abs_le (hh.hM1 u)
      exact div_le_div₀ (sq_nonneg _) hsq hc (hh_ge u)
    have hPq_cont : Continuous (ouSemigroup t (fun u => (hh.f' u) ^ 2 / h u)) := by
      refine continuous_of_dominated
        (bound := fun _ => hh.M1 ^ 2 / c)
        (fun x => (hq_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
        (fun x => Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hq_bd _)
        (integrable_const _)
        (Eventually.of_forall fun z =>
          hq_cont.comp ((continuous_const.mul continuous_id).add continuous_const))
    have hPt_cont : Continuous (ouSemigroup t h) :=
      continuous_iff_continuousAt.mpr fun x => (ouSemigroup_hasDerivAt_x t hh x).continuousAt
    have hPt'_cont : Continuous (fun x => Real.exp (-t) * ouSemigroup t hh.f' x) :=
      continuous_iff_continuousAt.mpr fun x => (ouSemigroup_hasDerivAt_xx t hh x).continuousAt
    have hI_int : Integrable (fun x => (Real.exp (-t) * ouSemigroup t hh.f' x) ^ 2 / ouSemigroup t h x) stdGauss :=
      integrable_stdGauss_of_bounded
        (((hPt'_cont.pow 2).div hPt_cont
          fun x => (lt_of_lt_of_le hc (ouSemigroup_bounds hh_ge hh_le hh.continuous t x).1).ne')).aestronglyMeasurable
        (M := (Real.exp (-t) * hh.M1) ^ 2 / c)
        (fun x => by
          have hPx_ge := (ouSemigroup_bounds hh_ge hh_le hh.continuous t x).1
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le hc hPx_ge).le)]
          have hP'_bd : |ouSemigroup t hh.f' x| ≤ hh.M1 :=
            abs_le.mpr (ouSemigroup_bounds (fun u => (abs_le.mp (hh.hM1 u)).1)
              (fun u => (abs_le.mp (hh.hM1 u)).2) hh.continuous_f' t x)
          have hsq : (Real.exp (-t) * ouSemigroup t hh.f' x) ^ 2 ≤ (Real.exp (-t) * hh.M1) ^ 2 :=
            sq_le_sq_of_abs_le (by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left hP'_bd (Real.exp_pos _).le)
          exact div_le_div₀ (sq_nonneg _) hsq hc hPx_ge)
    have hPq_int : Integrable (fun x => Real.exp (-2 * t) * ouSemigroup t (fun u => (hh.f' u) ^ 2 / h u) x) stdGauss :=
      (integrable_stdGauss_of_bounded hPq_cont.aestronglyMeasurable
        (M := hh.M1 ^ 2 / c)
        (fun x => abs_le.mpr (ouSemigroup_bounds (fun u => (abs_le.mp (hq_bd u)).1)
          (fun u => (abs_le.mp (hq_bd u)).2) hq_cont t x))).const_mul _
    calc I t ≤ ∫ x, Real.exp (-2 * t) * ouSemigroup t (fun u => (hh.f' u) ^ 2 / h u) x ∂stdGauss :=
          integral_mono hI_int hPq_int hpt
      _ = Real.exp (-2 * t) * ∫ x, ouSemigroup t (fun u => (hh.f' u) ^ 2 / h u) x ∂stdGauss :=
          integral_const_mul _ _
      _ = Real.exp (-2 * t) * ∫ u, (hh.f' u) ^ 2 / h u ∂stdGauss := by
          rw [ouSemigroup_integral_eq ht hq_cont hq_bd]
  -- Step 3: Monotonicity of `Ψ(t) = Φ(t) - (1 / 2) e^{-2t} I₀` on `[0, ∞)` via MVT.
  set I₀ : ℝ := ∫ x, (hh.f' x) ^ 2 / h x ∂stdGauss
  let Ψ : ℝ → ℝ := fun t => Φ t - (1 / 2 : ℝ) * Real.exp (-2 * t) * I₀
  have hΦ_cont : ContinuousOn Φ (Set.Ici (0 : ℝ)) := by
    have hlog_bd : ∃ M_log : ℝ, 0 ≤ M_log ∧ ∀ u : ℝ, c ≤ u → u ≤ hh.M0 → |u * Real.log u| ≤ M_log := by
      obtain ⟨M_log, hM_log⟩ := (isCompact_Icc (a := c) (b := hh.M0)).exists_bound_of_continuousOn
        Real.continuous_mul_log.continuousOn
      exact ⟨max M_log 0, le_max_right _ _, fun u hu1 hu2 =>
        (hM_log u ⟨hu1, hu2⟩).trans (le_max_left _ _)⟩
    obtain ⟨M_log, _, hM_log⟩ := hlog_bd
    refine continuousOn_of_dominated
      (bound := fun _ => M_log)
      (fun s _ => (Real.continuous_mul_log.comp
        (continuous_iff_continuousAt.mpr fun x => (ouSemigroup_hasDerivAt_x s hh x).continuousAt)).aestronglyMeasurable)
      (fun s _ => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hM_log _ (ouSemigroup_bounds hh_ge hh_le hh.continuous s x).1
          (ouSemigroup_bounds hh_ge hh_le hh.continuous s x).2)
      (integrable_const M_log)
      (Eventually.of_forall fun x => ?_)
    have hPx_cont : ContinuousOn (fun s => ouSemigroup s h x) (Set.Ici (0 : ℝ)) := by
      refine continuousOn_of_dominated
        (bound := fun _ => hh.M0)
        (fun s _ => (hh.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
        (fun s _ => Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hh.hM0 _)
        (integrable_const hh.M0)
        (Eventually.of_forall fun z => ?_)
      refine (hh.continuous.continuousOn.comp ?_ (fun _ _ => Set.mem_univ _))
      have h1 : ContinuousOn (fun s : ℝ => Real.exp (-s) * x) (Set.Ici 0) :=
        ((Real.continuous_exp.comp continuous_neg).mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun s : ℝ => Real.sqrt (1 - Real.exp (-2 * s)) * z) (Set.Ici 0) :=
        ((Real.continuous_sqrt.comp (continuous_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul continuous_const).continuousOn
      exact h1.add h2
    exact Real.continuous_mul_log.continuousOn.comp hPx_cont (fun _ _ => Set.mem_univ _)
  have hΨ_cont : ContinuousOn Ψ (Set.Ici (0 : ℝ)) :=
    hΦ_cont.sub (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul continuous_const).continuousOn)
  have hΨ_mono : MonotoneOn Ψ (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hΨ_cont ?_ ?_
    · intro t ht
      have ht_pos : 0 < t := by simpa [interior_Ici] using ht
      have hd1 := hΦ_deriv t ht_pos
      have hd2 : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.exp (-2 * s) * I₀)
          (-(Real.exp (-2 * t) * I₀)) t := by
        have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
        convert ((h1.exp.const_mul (1 / 2 : ℝ)).mul_const I₀) using 1; ring
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_pos : 0 < t := by simpa [interior_Ici] using ht
      have hd1 := hΦ_deriv t ht_pos
      have hd2 : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.exp (-2 * s) * I₀)
          (-(Real.exp (-2 * t) * I₀)) t := by
        have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
        convert ((h1.exp.const_mul (1 / 2 : ℝ)).mul_const I₀) using 1; ring
      have hderiv_sub : HasDerivAt Ψ (-I t - -(Real.exp (-2 * t) * I₀)) t := hd1.sub hd2
      rw [hderiv_sub.deriv]
      linarith [hI_le t ht_pos]
  -- Step 4: Take `n : ℕ → ∞` using DCT (`P_n h(x) → ∫ h dγ₁`).
  set m : ℝ := ∫ x, h x ∂stdGauss
  have hΦ_lim : Tendsto (fun n : ℕ => Φ (n : ℝ)) atTop (nhds (m * Real.log m)) := by
    have hlog_bd : ∃ M_log : ℝ, 0 ≤ M_log ∧ ∀ u : ℝ, c ≤ u → u ≤ hh.M0 → |u * Real.log u| ≤ M_log := by
      obtain ⟨M_log, hM_log⟩ := (isCompact_Icc (a := c) (b := hh.M0)).exists_bound_of_continuousOn
        Real.continuous_mul_log.continuousOn
      exact ⟨max M_log 0, le_max_right _ _, fun u hu1 hu2 =>
        (hM_log u ⟨hu1, hu2⟩).trans (le_max_left _ _)⟩
    obtain ⟨M_log, _, hM_log⟩ := hlog_bd
    have hpt_lim : ∀ x : ℝ, Tendsto (fun n : ℕ => ouSemigroup (n : ℝ) h x) atTop (nhds m) := by
      intro x
      refine tendsto_integral_of_dominated_convergence (fun _ => hh.M0)
        (fun n => (hh.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
        (integrable_const hh.M0)
        (fun n => Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hh.hM0 _)
        (Eventually.of_forall fun z => ?_)
      have harg : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) * x + Real.sqrt (1 - Real.exp (-2 * (n : ℝ))) * z)
          atTop (nhds z) := by
        have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) * x) atTop (nhds 0) := by
          simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hnat)).mul_const x
        have h2 : Tendsto (fun n : ℕ => Real.sqrt (1 - Real.exp (-2 * (n : ℝ))) * z) atTop (nhds z) := by
          have he : Tendsto (fun n : ℕ => Real.exp (-2 * (n : ℝ))) atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp
              ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).comp hnat)
          have h1sub : Tendsto (fun n : ℕ => 1 - Real.exp (-2 * (n : ℝ))) atTop (nhds 1) := by
            simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub he
          have hsq : Tendsto (fun n : ℕ => Real.sqrt (1 - Real.exp (-2 * (n : ℝ)))) atTop (nhds 1) := by
            have h0 := (Real.continuous_sqrt.tendsto 1).comp h1sub
            rw [Real.sqrt_one] at h0
            exact h0
          simpa using hsq.mul_const z
        simpa using h1.add h2
      exact (hh.continuous.tendsto z).comp harg
    have hlim_int : Tendsto (fun n : ℕ => Φ (n : ℝ)) atTop (nhds (∫ _x : ℝ, m * Real.log m ∂stdGauss)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M_log)
        (fun n => (Real.continuous_mul_log.comp
          (continuous_iff_continuousAt.mpr fun x => (ouSemigroup_hasDerivAt_x (n : ℝ) hh x).continuousAt)).aestronglyMeasurable)
        (integrable_const M_log)
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact hM_log _ (ouSemigroup_bounds hh_ge hh_le hh.continuous (n : ℝ) x).1
            (ouSemigroup_bounds hh_ge hh_le hh.continuous (n : ℝ) x).2)
        (Eventually.of_forall fun x =>
          (Real.continuous_mul_log.tendsto m).comp (hpt_lim x))
    simpa [integral_const, probReal_univ] using hlim_int
  have hΨ_lim : Tendsto (fun n : ℕ => Ψ (n : ℝ)) atTop (nhds (m * Real.log m)) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have he : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * Real.exp (-2 * (n : ℝ)) * I₀) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.exp (-2 * (n : ℝ))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).comp hnat)
      simpa using (h1.const_mul (1 / 2 : ℝ)).mul_const I₀
    have hsub := hΦ_lim.sub he
    simpa only [sub_zero] using hsub
  have hΨ_le_lim : Ψ 0 ≤ m * Real.log m :=
    ge_of_tendsto hΨ_lim (Eventually.of_forall fun n =>
      hΨ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Nat.cast_nonneg n)) (Nat.cast_nonneg n))
  have hΨ0 : Ψ 0 = (∫ x, h x * Real.log (h x) ∂stdGauss) - (1 / 2 : ℝ) * I₀ := by
    dsimp only [Ψ, Φ]
    simp_rw [ouSemigroup_zero]
    simp
  rw [hΨ0] at hΨ_le_lim
  unfold relEntropy
  change (∫ x, h x * Real.log (h x) ∂stdGauss) - m * Real.log m ≤ (1 / 2 : ℝ) * I₀
  linarith

/-- **Unconditional 1D Gross Gaussian Log-Sobolev Inequality (All Bounded `C²` Functions)**:
    For every bounded `C²` function `f : ℝ → ℝ` (including functions with zeros):
    `relEntropy stdGauss (fun x => (f x)²) ≤ 2 * ∫ x, (f'(x))² ∂stdGauss`. -/
theorem stdGauss_lsi {f : ℝ → ℝ} (hf : IsBoundedC2 f) :
    relEntropy stdGauss (fun x => (f x) ^ 2) ≤ 2 * ∫ x, (hf.f' x) ^ 2 ∂stdGauss := by
  have hM0_nn : 0 ≤ hf.M0 := (abs_nonneg (f 0)).trans (hf.hM0 0)
  have hM1_nn : 0 ≤ hf.M1 := (abs_nonneg (hf.f' 0)).trans (hf.hM1 0)
  have hM2_nn : 0 ≤ hf.M2 := (abs_nonneg (hf.f'' 0)).trans (hf.hM2 0)
  have hsq_bd : ∀ x, (f x) ^ 2 ≤ hf.M0 ^ 2 := fun x => sq_le_sq_of_abs_le (hf.hM0 x)
  have hstep : ∀ ε : ℝ, 0 < ε →
      relEntropy stdGauss (fun x => (f x) ^ 2 + ε ^ 2) ≤ 2 * ∫ x, (hf.f' x) ^ 2 ∂stdGauss := by
    intro ε hε
    let h : ℝ → ℝ := fun x => (f x) ^ 2 + ε ^ 2
    let hh : IsBoundedC2 h := {
      f' := fun x => 2 * f x * hf.f' x
      f'' := fun x => 2 * (hf.f' x) ^ 2 + 2 * f x * hf.f'' x
      hf' := fun x => by
        have h1 := (hf.hf' x).pow 2
        exact (h1.add_const (ε ^ 2)).congr_deriv (by ring)
      hf'' := fun x => by
        have h1 := ((hf.hf' x).const_mul 2).mul (hf.hf'' x)
        exact h1.congr_deriv (by ring)
      hf''_cont := (continuous_const.mul (hf.continuous_f'.pow 2)).add
        ((continuous_const.mul hf.continuous).mul hf.hf''_cont)
      M0 := hf.M0 ^ 2 + ε ^ 2
      M1 := 2 * hf.M0 * hf.M1
      M2 := 2 * hf.M1 ^ 2 + 2 * hf.M0 * hf.M2
      hM0 := fun x => by
        rw [abs_of_pos (by positivity : 0 < (f x) ^ 2 + ε ^ 2)]
        linarith [hsq_bd x]
      hM1 := fun x => by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        have := mul_le_mul (hf.hM0 x) (hf.hM1 x) (abs_nonneg _) hM0_nn
        linarith
      hM2 := fun x => by
        calc |2 * (hf.f' x) ^ 2 + 2 * f x * hf.f'' x|
            ≤ |2 * (hf.f' x) ^ 2| + |2 * f x * hf.f'' x| := abs_add_le _ _
          _ = 2 * (hf.f' x) ^ 2 + 2 * |f x| * |hf.f'' x| := by
              rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg _),
                abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * hf.M1 ^ 2 + 2 * hf.M0 * hf.M2 := by
              have h1 : (hf.f' x) ^ 2 ≤ hf.M1 ^ 2 := sq_le_sq_of_abs_le (hf.hM1 x)
              have h2 := mul_le_mul (hf.hM0 x) (hf.hM2 x) (abs_nonneg _) hM0_nn
              linarith
    }
    have hlsi := stdGauss_lsi_pos hh (sq_pos_of_pos hε) (fun x => by dsimp only [h]; linarith [sq_nonneg (f x)])
    have hpt : ∀ x, (hh.f' x) ^ 2 / h x ≤ 4 * (hf.f' x) ^ 2 := by
      intro x
      dsimp only [hh, h]
      have hden : 0 < (f x) ^ 2 + ε ^ 2 := by positivity
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg (hf.f' x), sq_nonneg ε]
    have hint1 : Integrable (fun x => (hh.f' x) ^ 2 / h x) stdGauss :=
      integrable_stdGauss_of_bounded
        (((hh.continuous_f'.pow 2).div hh.continuous
          fun x => (by positivity : (0 : ℝ) < (f x) ^ 2 + ε ^ 2).ne')).aestronglyMeasurable
        (M := 4 * hf.M1 ^ 2)
        (fun x => by
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity : (0 : ℝ) < (f x) ^ 2 + ε ^ 2).le)]
          have h1 : (hf.f' x) ^ 2 ≤ hf.M1 ^ 2 := sq_le_sq_of_abs_le (hf.hM1 x)
          linarith [hpt x])
    have hint2 : Integrable (fun x => 4 * (hf.f' x) ^ 2) stdGauss :=
      integrable_stdGauss_of_bounded (continuous_const.mul (hf.continuous_f'.pow 2)).aestronglyMeasurable
        (M := 4 * hf.M1 ^ 2)
        (fun x => by
          rw [abs_of_nonneg (by positivity)]
          have h1 : (hf.f' x) ^ 2 ≤ hf.M1 ^ 2 := sq_le_sq_of_abs_le (hf.hM1 x)
          linarith)
    have hmono := integral_mono hint1 hint2 hpt
    rw [integral_const_mul] at hmono
    linarith
  -- Pass to the limit `ε = 1 / (n + 1) → 0⁺` via DCT.
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.mpr (by positivity)
  have hε_lim : Tendsto ε atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlog_bd : ∃ M_log : ℝ, 0 ≤ M_log ∧ ∀ u : ℝ, 0 ≤ u → u ≤ hf.M0 ^ 2 + 1 →
      |u * Real.log u| ≤ M_log := by
    obtain ⟨M_log, hM_log⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := hf.M0 ^ 2 + 1)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    exact ⟨max M_log 0, le_max_right _ _, fun u hu1 hu2 =>
      (hM_log u ⟨hu1, hu2⟩).trans (le_max_left _ _)⟩
  obtain ⟨M_log, _, hM_log⟩ := hlog_bd
  have h1_lim : Tendsto (fun n => ∫ x, ((f x) ^ 2 + (ε n) ^ 2) * Real.log ((f x) ^ 2 + (ε n) ^ 2) ∂stdGauss)
      atTop (nhds (∫ x, (f x) ^ 2 * Real.log ((f x) ^ 2) ∂stdGauss)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M_log)
      (fun n => (Real.continuous_mul_log.comp ((hf.continuous.pow 2).add continuous_const)).aestronglyMeasurable)
      (integrable_const M_log)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        have hε_le : (ε n) ^ 2 ≤ 1 := by
          have h1 : ε n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          nlinarith [hε_pos n]
        exact hM_log _ (by positivity) (by linarith [hsq_bd x]))
      (Eventually.of_forall fun x => by
        have harg : Tendsto (fun n => (f x) ^ 2 + (ε n) ^ 2) atTop (nhds ((f x) ^ 2)) := by
          simpa using tendsto_const_nhds.add (hε_lim.pow 2)
        exact (Real.continuous_mul_log.tendsto ((f x) ^ 2)).comp harg)
  have h2_lim : Tendsto (fun n => ∫ x, ((f x) ^ 2 + (ε n) ^ 2) ∂stdGauss)
      atTop (nhds (∫ x, (f x) ^ 2 ∂stdGauss)) := by
    have hint_f2 : Integrable (fun x => (f x) ^ 2) stdGauss :=
      integrable_stdGauss_of_bounded (hf.continuous.pow 2).aestronglyMeasurable (M := hf.M0 ^ 2)
        fun x => by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq_bd x
    have hrew : ∀ n, ∫ x, ((f x) ^ 2 + (ε n) ^ 2) ∂stdGauss =
        (∫ x, (f x) ^ 2 ∂stdGauss) + (ε n) ^ 2 := by
      intro n
      rw [integral_add hint_f2 (integrable_const _), integral_const, probReal_univ, one_smul]
    simp_rw [hrew]
    simpa using tendsto_const_nhds.add (hε_lim.pow 2)
  have hent_lim : Tendsto (fun n => relEntropy stdGauss (fun x => (f x) ^ 2 + (ε n) ^ 2))
      atTop (nhds (relEntropy stdGauss (fun x => (f x) ^ 2))) :=
    h1_lim.sub ((Real.continuous_mul_log.tendsto _).comp h2_lim)
  exact le_of_tendsto hent_lim (Eventually.of_forall fun n => hstep (ε n) (hε_pos n))

/-! ### 3B. Coupled `π`-Flux Cosine-Saddle Model on `ℝ × ℝ` -/

/-- Coupled `π`-flux cosine-saddle Hamiltonian on `ℝ × ℝ`:
    `H_β(x, y) = (1 / 2) x² + (β / 2) (y - cos x)²`.
    Here `x` is the coarse variable and `y` is the fast fluctuation variable. -/
def saddleHamiltonian (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.1 ^ 2 + (β / 2) * (p.2 - Real.cos p.1) ^ 2

/-- Explicit 2×2 Hessian quadratic form of `saddleHamiltonian β` at `p = (x, y)` along `v = (vx, vy)`. -/
def saddleHessQuad (β : ℝ) (p v : ℝ × ℝ) : ℝ :=
  (1 + β * (Real.sin p.1) ^ 2 + β * (p.2 - Real.cos p.1) * Real.cos p.1) * v.1 ^ 2 +
    2 * (β * Real.sin p.1) * v.1 * v.2 + β * v.2 ^ 2

/-- Exact second directional derivative identity:
    `d²/dt²|_{t=0} H_β(p + t v) = saddleHessQuad β p v`. -/
theorem saddleHamiltonian_second_deriv (β : ℝ) (p v : ℝ × ℝ) :
    deriv (deriv (fun t : ℝ => saddleHamiltonian β (p.1 + t * v.1, p.2 + t * v.2))) 0 =
      saddleHessQuad β p v := by
  let g1 : ℝ → ℝ := fun t =>
    (p.1 + t * v.1) * v.1 +
      β * ((p.2 + t * v.2) - Real.cos (p.1 + t * v.1)) * (v.2 + Real.sin (p.1 + t * v.1) * v.1)
  have h1 : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => saddleHamiltonian β (p.1 + s * v.1, p.2 + s * v.2)) (g1 t) t := by
    intro t
    unfold saddleHamiltonian
    have hx : HasDerivAt (fun s : ℝ => p.1 + s * v.1) v.1 t := by
      simpa using ((hasDerivAt_id t).mul_const v.1).const_add p.1
    have hy : HasDerivAt (fun s : ℝ => p.2 + s * v.2) v.2 t := by
      simpa using ((hasDerivAt_id t).mul_const v.2).const_add p.2
    have hcos : HasDerivAt (fun s : ℝ => Real.cos (p.1 + s * v.1))
        (-Real.sin (p.1 + t * v.1) * v.1) t := hx.cos
    have hdiff : HasDerivAt (fun s : ℝ => (p.2 + s * v.2) - Real.cos (p.1 + s * v.1))
        (v.2 + Real.sin (p.1 + t * v.1) * v.1) t :=
      (hy.sub hcos).congr_deriv (by ring)
    have ht1 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * (p.1 + s * v.1) ^ 2)
        ((p.1 + t * v.1) * v.1) t :=
      ((hx.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have ht2 : HasDerivAt (fun s : ℝ => (β / 2) * ((p.2 + s * v.2) - Real.cos (p.1 + s * v.1)) ^ 2)
        (β * ((p.2 + t * v.2) - Real.cos (p.1 + t * v.1)) * (v.2 + Real.sin (p.1 + t * v.1) * v.1)) t :=
      ((hdiff.pow 2).const_mul (β / 2)).congr_deriv (by ring)
    exact ht1.add ht2
  have hderiv_eq : deriv (fun s : ℝ => saddleHamiltonian β (p.1 + s * v.1, p.2 + s * v.2)) = g1 :=
    funext fun t => (h1 t).deriv
  have h2 : HasDerivAt g1 (saddleHessQuad β p v) 0 := by
    have hx : HasDerivAt (fun s : ℝ => p.1 + s * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
    have hy : HasDerivAt (fun s : ℝ => p.2 + s * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
    have hcos : HasDerivAt (fun s : ℝ => Real.cos (p.1 + s * v.1))
        (-Real.sin p.1 * v.1) 0 := by
      simpa using hx.cos
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (p.1 + s * v.1))
        (Real.cos p.1 * v.1) 0 := by
      simpa using hx.sin
    have ha : HasDerivAt (fun s : ℝ => (p.1 + s * v.1) * v.1) (v.1 * v.1) 0 := hx.mul_const v.1
    have hb : HasDerivAt (fun s : ℝ => β * ((p.2 + s * v.2) - Real.cos (p.1 + s * v.1)))
        (β * (v.2 + Real.sin p.1 * v.1)) 0 :=
      ((hy.sub hcos).const_mul β).congr_deriv (by ring)
    have hc : HasDerivAt (fun s : ℝ => v.2 + Real.sin (p.1 + s * v.1) * v.1)
        (Real.cos p.1 * v.1 * v.1) 0 := by
      simpa using (hsin.mul_const v.1).const_add v.2
    refine (ha.add (hb.mul hc)).congr_deriv ?_
    simp only [zero_mul, add_zero]
    unfold saddleHessQuad
    ring
  rw [hderiv_eq]
  exact h2.deriv

/-- **Single-Scale Bakry–Émery Strictly Fails at the `π`-Flux Saddle `(π, 0)`**:
    For every `β > 1`, the exact 2×2 Hessian of `H_β` at `(π, 0)` along the coarse direction
    `v = (1, 0)` equals `1 - β < 0` (diverging linearly to `-∞` as `β → ∞`), while the
    fluctuation direction `v = (0, 1)` has positive curvature `+β`. -/
theorem saddle_single_scale_be_fails (β : ℝ) :
    saddleHessQuad β (Real.pi, 0) (1, 0) = 1 - β ∧
    saddleHessQuad β (Real.pi, 0) (0, 1) = β ∧
    (1 < β → saddleHessQuad β (Real.pi, 0) (1, 0) < 0) := by
  unfold saddleHessQuad
  simp only [Real.sin_pi, Real.cos_pi]
  refine ⟨by ring, by ring, fun hβ => by linarith⟩

/-- Exact pushforward map `Φ_β(x, z) = (x, cos x + β^(-1/2) z)` realizing the coupled Gibbs
    measure `μ_β` from the independent product Gaussian `stdGauss × stdGauss`. -/
def saddlePushMap (β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, Real.cos p.1 + (Real.sqrt β)⁻¹ * p.2)

/-- Exact conditional measure `κ_x = N(cos x, β⁻¹)` of `y` given `x` under `H_β`. -/
def saddleCondMeasure (β x : ℝ) : Measure ℝ :=
  stdGauss.map (fun z => Real.cos x + (Real.sqrt β)⁻¹ * z)

/-- Exact joint Gibbs probability measure `μ_β` on `ℝ × ℝ` for `H_β(x, y) = x²/2 + β(y - cos x)²/2`. -/
def saddleMeasure (β : ℝ) : Measure (ℝ × ℝ) :=
  (stdGauss.prod stdGauss).map (saddlePushMap β)

lemma continuous_saddlePushMap (β : ℝ) : Continuous (saddlePushMap β) :=
  continuous_fst.prodMk ((Real.continuous_cos.comp continuous_fst).add
    (continuous_const.mul continuous_snd))

instance instIsProbabilityMeasure_saddleCondMeasure (β x : ℝ) :
    IsProbabilityMeasure (saddleCondMeasure β x) where
  measure_univ := by
    unfold saddleCondMeasure
    have hmeas : AEMeasurable (fun z : ℝ => Real.cos x + (Real.sqrt β)⁻¹ * z) stdGauss :=
      (continuous_const.add (continuous_const.mul continuous_id)).measurable.aemeasurable
    rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]

instance instIsProbabilityMeasure_saddleMeasure (β : ℝ) :
    IsProbabilityMeasure (saddleMeasure β) where
  measure_univ := by
    unfold saddleMeasure
    rw [Measure.map_apply_of_aemeasurable
      (continuous_saddlePushMap β).measurable.aemeasurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Exact conditional integral formula under `saddleCondMeasure β x`. -/
lemma integral_saddleCondMeasure (β x : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ y, g y ∂(saddleCondMeasure β x) =
      ∫ z, g (Real.cos x + (Real.sqrt β)⁻¹ * z) ∂stdGauss := by
  unfold saddleCondMeasure
  exact integral_map
    ((continuous_const.add (continuous_const.mul continuous_id)).measurable.aemeasurable)
    hg.aestronglyMeasurable

/-- Exact joint-measure integral formula (disintegration into `stdGauss` and `saddleCondMeasure`). -/
lemma integral_saddleMeasure_disint (β : ℝ) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {M : ℝ} (hg_bd : ∀ p, |g p| ≤ M) :
    ∫ p, g p ∂(saddleMeasure β) =
      ∫ x, (∫ y, g (x, y) ∂(saddleCondMeasure β x)) ∂stdGauss := by
  unfold saddleMeasure
  rw [integral_map (continuous_saddlePushMap β).measurable.aemeasurable hg.aestronglyMeasurable]
  have hint_prod : Integrable (fun q : ℝ × ℝ => g (saddlePushMap β q)) (stdGauss.prod stdGauss) := by
    have hM_nn : 0 ≤ M := (abs_nonneg (g (0, 0))).trans (hg_bd (0, 0))
    refine (integrable_const M).mono' (hg.comp (continuous_saddlePushMap β)).aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hg_bd _)
  rw [MeasureTheory.integral_prod _ hint_prod]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hg_slice : Continuous (fun y : ℝ => g (x, y)) := hg.comp (continuous_const.prodMk continuous_id)
  rw [integral_saddleCondMeasure β x hg_slice]
  rfl

/-- Exact Gibbs-density verification: for every `β > 0` and bounded continuous `g : ℝ × ℝ → ℝ`,
    `∫ g d(saddleMeasure β)` equals the exact Lebesgue Gibbs expectation
    `Z_β⁻¹ ∫∫ g(x, y) exp(-H_β(x, y)) dy dx` with `Z_β = 2 π / √β`. -/
theorem integral_saddleMeasure_eq_gibbs_density {β : ℝ} (hβ : 0 < β)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hg_bd : ∀ p, |g p| ≤ M) :
    ∫ p, g p ∂(saddleMeasure β) =
      (Real.sqrt β / (2 * Real.pi)) *
        ∫ x : ℝ, (∫ y : ℝ, g (x, y) * Real.exp (-saddleHamiltonian β (x, y))) := by
  rw [integral_saddleMeasure_disint β hg hg_bd]
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hinner : ∀ x : ℝ,
      stdGaussDensity x * (∫ y, g (x, y) ∂(saddleCondMeasure β x)) =
        (Real.sqrt β / (2 * Real.pi)) *
          ∫ y : ℝ, g (x, y) * Real.exp (-saddleHamiltonian β (x, y)) := by
    intro x
    have hg_slice : Continuous (fun y : ℝ => g (x, y)) := hg.comp (continuous_const.prodMk continuous_id)
    rw [integral_saddleCondMeasure β x hg_slice, integral_stdGauss_eq]
    have hsub := integral_comp_mul_add_real
      (fun y => g (x, y) * stdGaussDensity (Real.sqrt β * (y - Real.cos x)))
      (inv_ne_zero hsqrt_pos.ne') (Real.cos x)
    have hrew : (fun z : ℝ =>
        g (x, (Real.sqrt β)⁻¹ * z + Real.cos x) *
          stdGaussDensity (Real.sqrt β * ((Real.sqrt β)⁻¹ * z + Real.cos x - Real.cos x))) =
        fun z : ℝ => stdGaussDensity z * g (x, Real.cos x + (Real.sqrt β)⁻¹ * z) := by
      funext z
      have h1 : Real.sqrt β * ((Real.sqrt β)⁻¹ * z + Real.cos x - Real.cos x) = z := by
        field_simp [hsqrt_pos.ne']; ring
      rw [h1, add_comm, mul_comm]
    rw [hrew, abs_inv, abs_of_pos hsqrt_pos, inv_inv] at hsub
    rw [hsub]
    have hdens : ∀ y : ℝ,
        stdGaussDensity x * (Real.sqrt β * (g (x, y) * stdGaussDensity (Real.sqrt β * (y - Real.cos x)))) =
          (Real.sqrt β / (2 * Real.pi)) * (g (x, y) * Real.exp (-saddleHamiltonian β (x, y))) := by
      intro y
      unfold stdGaussDensity saddleHamiltonian
      have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      have hsqb : (Real.sqrt β * (y - Real.cos x)) ^ 2 = β * (y - Real.cos x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hβ.le]
      rw [hsqb]
      have hexp : Real.exp (-(x ^ 2) / 2) * Real.exp (-(β * (y - Real.cos x) ^ 2) / 2) =
          Real.exp (-((1 / 2 : ℝ) * x ^ 2 + β / 2 * (y - Real.cos x) ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hinv2pi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, hsq2pi]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
            (Real.sqrt β * (g (x, y) * ((Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(β * (y - Real.cos x) ^ 2) / 2))))
          = Real.sqrt β * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (g (x, y) * (Real.exp (-(x ^ 2) / 2) * Real.exp (-(β * (y - Real.cos x) ^ 2) / 2))) := by
                ring
        _ = Real.sqrt β * (2 * Real.pi)⁻¹ *
              (g (x, y) * Real.exp (-((1 / 2 : ℝ) * x ^ 2 + β / 2 * (y - Real.cos x) ^ 2))) := by
                rw [hinv2pi, hexp]
        _ = Real.sqrt β / (2 * Real.pi) *
              (g (x, y) * Real.exp (-((1 / 2 : ℝ) * x ^ 2 + β / 2 * (y - Real.cos x) ^ 2))) := by
                rw [← div_eq_mul_inv]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hdens)
  rw [integral_stdGauss_eq]
  simp_rw [hinner]
  rw [integral_const_mul]

/-- Bounded `C²` observable data on `ℝ × ℝ` with explicit first and second coordinate derivatives
    `fx, fy, fxx, fxy, fyy`. -/
structure IsBoundedC2_2D (f : ℝ × ℝ → ℝ) where
  fx : ℝ × ℝ → ℝ
  fy : ℝ × ℝ → ℝ
  fxx : ℝ × ℝ → ℝ
  fxy : ℝ × ℝ → ℝ
  fyy : ℝ × ℝ → ℝ
  hcont : Continuous f
  hfx_cont : Continuous fx
  hfy_cont : Continuous fy
  hfxx_cont : Continuous fxx
  hfxy_cont : Continuous fxy
  hfyy_cont : Continuous fyy
  hfx : ∀ x y, HasDerivAt (fun s => f (s, y)) (fx (x, y)) x
  hfy : ∀ x y, HasDerivAt (fun t => f (x, t)) (fy (x, y)) y
  hchain : ∀ (φ : ℝ → ℝ) (φ' : ℝ → ℝ) (x : ℝ),
    HasDerivAt φ (φ' x) x →
    HasDerivAt (fun s => f (s, φ s)) (fx (x, φ x) + fy (x, φ x) * φ' x) x
  hchain_fx : ∀ (φ : ℝ → ℝ) (φ' : ℝ → ℝ) (x : ℝ),
    HasDerivAt φ (φ' x) x →
    HasDerivAt (fun s => fx (s, φ s)) (fxx (x, φ x) + fxy (x, φ x) * φ' x) x
  hchain_fy : ∀ (φ : ℝ → ℝ) (φ' : ℝ → ℝ) (x : ℝ),
    HasDerivAt φ (φ' x) x →
    HasDerivAt (fun s => fy (s, φ s)) (fxy (x, φ x) + fyy (x, φ x) * φ' x) x
  hfyy : ∀ x y, HasDerivAt (fun t => fy (x, t)) (fyy (x, y)) y
  M0 : ℝ
  M1 : ℝ
  M2 : ℝ
  hM0 : ∀ p, |f p| ≤ M0
  hM1x : ∀ p, |fx p| ≤ M1
  hM1y : ∀ p, |fy p| ≤ M1
  hM2xx : ∀ p, |fxx p| ≤ M2
  hM2xy : ∀ p, |fxy p| ≤ M2
  hM2yy : ∀ p, |fyy p| ≤ M2

private lemma hasDerivAt_comp_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun u => f (g u)) (g' * f') x :=
  (hf.comp x hg).congr_deriv (mul_comm _ _)

/-- **Conditional Fluctuation `LSI(β)` for Every Fiber `κ_x = N(cos x, β⁻¹)`**:
    By scaling `stdGauss_lsi` by `β^(-1/2)`, every conditional measure `saddleCondMeasure β x`
    satisfies `LSI(β)` with curvature growing linearly in `β`. -/
theorem saddleCondMeasure_lsi {β : ℝ} (hβ : 0 < β) (x : ℝ)
    {f : ℝ × ℝ → ℝ} (hf : IsBoundedC2_2D f) :
    relEntropy (saddleCondMeasure β x) (fun y => (f (x, y)) ^ 2) ≤
      (2 / β) * ∫ y, (hf.fy (x, y)) ^ 2 ∂(saddleCondMeasure β x) := by
  let σ : ℝ := (Real.sqrt β)⁻¹
  let g : ℝ → ℝ := fun z => f (x, Real.cos x + σ * z)
  let hg : IsBoundedC2 g := {
    f' := fun z => σ * hf.fy (x, Real.cos x + σ * z)
    f'' := fun z => σ ^ 2 * hf.fyy (x, Real.cos x + σ * z)
    hf' := fun z => by
      have hlin : HasDerivAt (fun u => Real.cos x + σ * u) σ z := by
        simpa using ((hasDerivAt_id z).const_mul σ).const_add (Real.cos x)
      exact hasDerivAt_comp_real (g := fun u => Real.cos x + σ * u)
        (hf.hfy x (Real.cos x + σ * z)) hlin
    hf'' := fun z => by
      have hlin : HasDerivAt (fun u => Real.cos x + σ * u) σ z := by
        simpa using ((hasDerivAt_id z).const_mul σ).const_add (Real.cos x)
      have hc := (hasDerivAt_comp_real (g := fun u => Real.cos x + σ * u)
        (hf.hfyy x (Real.cos x + σ * z)) hlin).const_mul σ
      exact hc.congr_deriv (by ring)
    hf''_cont := continuous_const.mul (hf.hfyy_cont.comp
      (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))))
    M0 := hf.M0
    M1 := |σ| * hf.M1
    M2 := σ ^ 2 * hf.M2
    hM0 := fun z => hf.hM0 _
    hM1 := fun z => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf.hM1y _) (abs_nonneg _)
    hM2 := fun z => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
      exact mul_le_mul_of_nonneg_left (hf.hM2yy _) (sq_nonneg σ)
  }
  have hlsi := stdGauss_lsi hg
  have hent_eq : relEntropy (saddleCondMeasure β x) (fun y => (f (x, y)) ^ 2) =
      relEntropy stdGauss (fun z => (g z) ^ 2) := by
    unfold relEntropy
    have hcont_f2 : Continuous (fun y : ℝ => (f (x, y)) ^ 2) :=
      (hf.hcont.comp (continuous_const.prodMk continuous_id)).pow 2
    have hcont_f2log : Continuous (fun y : ℝ => (f (x, y)) ^ 2 * Real.log ((f (x, y)) ^ 2)) :=
      Real.continuous_mul_log.comp hcont_f2
    rw [integral_saddleCondMeasure β x hcont_f2log,
      integral_saddleCondMeasure β x hcont_f2]
  have hgrad_eq : 2 * ∫ z, (hg.f' z) ^ 2 ∂stdGauss =
      (2 / β) * ∫ y, (hf.fy (x, y)) ^ 2 ∂(saddleCondMeasure β x) := by
    have hcont_fy2 : Continuous (fun y : ℝ => (hf.fy (x, y)) ^ 2) :=
      (hf.hfy_cont.comp (continuous_const.prodMk continuous_id)).pow 2
    rw [integral_saddleCondMeasure β x hcont_fy2]
    have hfun : (fun z => (hg.f' z) ^ 2) = fun z => β⁻¹ * (hf.fy (x, Real.cos x + σ * z)) ^ 2 := by
      funext z
      dsimp only [hg, σ]
      rw [mul_pow, inv_pow, Real.sq_sqrt hβ.le]
    rw [hfun, integral_const_mul]
    ring
  rw [hent_eq, ← hgrad_eq]
  exact hlsi

/-- Regularized strictly positive observable `f_ε(x, y) = √(f(x, y)² + ε²)` preserves `IsBoundedC2_2D`
    with non-increasing squared coordinate gradients `Γ_X(f_ε) ≤ Γ_X(f)` and `Γ_Y(f_ε) ≤ Γ_Y(f)`. -/
lemma saddle_two_scale_lsi_pos {β : ℝ} (hβ : 0 < β)
    {f : ℝ × ℝ → ℝ} (hf : IsBoundedC2_2D f) {ε : ℝ} (hε : 0 < ε)
    (hf_ge : ∀ p, ε ≤ f p) :
    relEntropy (saddleMeasure β) (fun p => (f p) ^ 2) ≤
      (2 / twoScaleEffLSIConst 1 β 2 2) *
        ∫ p, ((hf.fx p) ^ 2 + (hf.fy p) ^ 2) ∂(saddleMeasure β) := by
  have hM0_nn : 0 ≤ hf.M0 := (abs_nonneg (f (0, 0))).trans (hf.hM0 (0, 0))
  have hM1_nn : 0 ≤ hf.M1 := (abs_nonneg (hf.fx (0, 0))).trans (hf.hM1x (0, 0))
  have hM2_nn : 0 ≤ hf.M2 := (abs_nonneg (hf.fxx (0, 0))).trans (hf.hM2xx (0, 0))
  let σ : ℝ := (Real.sqrt β)⁻¹
  -- Conditional second moment `E(x) = ∫ f(x, cos x + σ z)² dγ₁` and `f_bar(x) = √(E(x))`.
  let E : ℝ → ℝ := fun x => ∫ y, (f (x, y)) ^ 2 ∂(saddleCondMeasure β x)
  let f_bar : ℝ → ℝ := fun x => Real.sqrt (E x)
  have hE_eq : ∀ x, E x = ∫ z, (f (x, Real.cos x + σ * z)) ^ 2 ∂stdGauss := fun x =>
    integral_saddleCondMeasure β x ((hf.hcont.comp (continuous_const.prodMk continuous_id)).pow 2)
  have hmap_z : ∀ s : ℝ, Continuous (fun z : ℝ => (s, Real.cos s + σ * z)) := fun s =>
    continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
  have hE_ge : ∀ x, ε ^ 2 ≤ E x := by
    intro x
    rw [hE_eq x]
    have hcont_fz2 : Continuous (fun z : ℝ => (f (x, Real.cos x + σ * z)) ^ 2) :=
      (hf.hcont.comp (hmap_z x)).pow 2
    have hle := integral_mono (integrable_const (ε ^ 2))
      (integrable_stdGauss_of_bounded hcont_fz2.aestronglyMeasurable
        (M := hf.M0 ^ 2)
        (fun z => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq_of_abs_le (hf.hM0 (x, Real.cos x + σ * z))))
      (fun z => by
        have h1 := hf_ge (x, Real.cos x + σ * z)
        nlinarith)
    simpa [integral_const, probReal_univ] using hle
  have hf_bar_ge : ∀ x, ε ≤ f_bar x := fun x => by
    dsimp only [f_bar]
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (hE_ge x)
  have hf_bar_le : ∀ x, f_bar x ≤ hf.M0 := fun x => by
    dsimp only [f_bar]
    rw [← Real.sqrt_sq hM0_nn]
    refine Real.sqrt_le_sqrt ?_
    rw [hE_eq x]
    have hcont_fz2 : Continuous (fun z : ℝ => (f (x, Real.cos x + σ * z)) ^ 2) :=
      (hf.hcont.comp (hmap_z x)).pow 2
    have hle := integral_mono
      (integrable_stdGauss_of_bounded hcont_fz2.aestronglyMeasurable
        (M := hf.M0 ^ 2)
        (fun z => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq_of_abs_le (hf.hM0 (x, Real.cos x + σ * z))))
      (integrable_const (hf.M0 ^ 2))
      (fun z => sq_le_sq_of_abs_le (hf.hM0 (x, Real.cos x + σ * z)))
    simpa [integral_const, probReal_univ] using hle
  -- Compute first and second derivatives of `E(x)` via parametric differentiation.
  let D1 : ℝ → ℝ → ℝ := fun x z =>
    hf.fx (x, Real.cos x + σ * z) - Real.sin x * hf.fy (x, Real.cos x + σ * z)
  let D2 : ℝ → ℝ → ℝ := fun x z =>
    hf.fxx (x, Real.cos x + σ * z) - 2 * Real.sin x * hf.fxy (x, Real.cos x + σ * z) +
      (Real.sin x) ^ 2 * hf.fyy (x, Real.cos x + σ * z) - Real.cos x * hf.fy (x, Real.cos x + σ * z)
  let E' : ℝ → ℝ := fun x => ∫ z, 2 * f (x, Real.cos x + σ * z) * D1 x z ∂stdGauss
  let E'' : ℝ → ℝ := fun x =>
    ∫ z, (2 * (D1 x z) ^ 2 + 2 * f (x, Real.cos x + σ * z) * D2 x z) ∂stdGauss
  have hD1_bd : ∀ x z, |D1 x z| ≤ 2 * hf.M1 := fun x z => by
    dsimp only [D1]
    calc |hf.fx (x, Real.cos x + σ * z) - Real.sin x * hf.fy (x, Real.cos x + σ * z)|
        ≤ |hf.fx (x, Real.cos x + σ * z)| + |Real.sin x * hf.fy (x, Real.cos x + σ * z)| :=
          abs_sub _ _
      _ = |hf.fx (x, Real.cos x + σ * z)| + |Real.sin x| * |hf.fy (x, Real.cos x + σ * z)| := by
          rw [abs_mul]
      _ ≤ hf.M1 + 1 * hf.M1 :=
          add_le_add (hf.hM1x _) (mul_le_mul (Real.abs_sin_le_one x) (hf.hM1y _) (abs_nonneg _) zero_le_one)
      _ = 2 * hf.M1 := by ring
  have hD2_bd : ∀ x z, |D2 x z| ≤ 4 * hf.M2 + hf.M1 := fun x z => by
    dsimp only [D2]
    have hsin1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    have hsin2 : (Real.sin x) ^ 2 ≤ 1 := Real.sin_sq_le_one x
    have hcos1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    have h1 := abs_sub
      (hf.fxx (x, Real.cos x + σ * z) - 2 * Real.sin x * hf.fxy (x, Real.cos x + σ * z) +
        (Real.sin x) ^ 2 * hf.fyy (x, Real.cos x + σ * z))
      (Real.cos x * hf.fy (x, Real.cos x + σ * z))
    have h2 := abs_add_le
      (hf.fxx (x, Real.cos x + σ * z) - 2 * Real.sin x * hf.fxy (x, Real.cos x + σ * z))
      ((Real.sin x) ^ 2 * hf.fyy (x, Real.cos x + σ * z))
    have h3 := abs_sub (hf.fxx (x, Real.cos x + σ * z))
      (2 * Real.sin x * hf.fxy (x, Real.cos x + σ * z))
    have h2xy : |2 * Real.sin x * hf.fxy (x, Real.cos x + σ * z)| ≤ 2 * hf.M2 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have := mul_le_mul hsin1 (hf.hM2xy (x, Real.cos x + σ * z)) (abs_nonneg _) zero_le_one
      linarith
    have hyy : |(Real.sin x) ^ 2 * hf.fyy (x, Real.cos x + σ * z)| ≤ hf.M2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := mul_le_mul hsin2 (hf.hM2yy (x, Real.cos x + σ * z)) (abs_nonneg _) zero_le_one
      linarith
    have hy : |Real.cos x * hf.fy (x, Real.cos x + σ * z)| ≤ hf.M1 := by
      rw [abs_mul]
      have := mul_le_mul hcos1 (hf.hM1y (x, Real.cos x + σ * z)) (abs_nonneg _) zero_le_one
      linarith
    linarith [hf.hM2xx (x, Real.cos x + σ * z)]
  have hD1_cont_z : ∀ s : ℝ, Continuous (fun z : ℝ => D1 s z) := fun s =>
    (hf.hfx_cont.comp (hmap_z s)).sub (continuous_const.mul (hf.hfy_cont.comp (hmap_z s)))
  have hD2_cont_z : ∀ s : ℝ, Continuous (fun z : ℝ => D2 s z) := fun s =>
    (((hf.hfxx_cont.comp (hmap_z s)).sub (continuous_const.mul (hf.hfxy_cont.comp (hmap_z s)))).add
      (continuous_const.mul (hf.hfyy_cont.comp (hmap_z s)))).sub
      (continuous_const.mul (hf.hfy_cont.comp (hmap_z s)))
  have hE''_integrand_cont : ∀ s : ℝ,
      Continuous (fun z : ℝ => 2 * (D1 s z) ^ 2 + 2 * f (s, Real.cos s + σ * z) * D2 s z) := fun s =>
    (continuous_const.mul ((hD1_cont_z s).pow 2)).add
      ((continuous_const.mul (hf.hcont.comp (hmap_z s))).mul (hD2_cont_z s))
  have hE_deriv : ∀ x, HasDerivAt E (E' x) x := by
    intro x
    have hfun : E = fun s => ∫ z, (f (s, Real.cos s + σ * z)) ^ 2 ∂stdGauss := funext hE_eq
    rw [hfun]
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := stdGauss)
      (F := fun s z => (f (s, Real.cos s + σ * z)) ^ 2)
      (F' := fun s z => 2 * f (s, Real.cos s + σ * z) * D1 s z)
      (x₀ := x) (s := Set.univ) (bound := fun _ => 4 * hf.M0 * hf.M1)
      Filter.univ_mem
      (Eventually.of_forall fun s => ((hf.hcont.comp (hmap_z s)).pow 2).aestronglyMeasurable)
      (integrable_stdGauss_of_bounded
        ((hf.hcont.comp (hmap_z x)).pow 2).aestronglyMeasurable
        (M := hf.M0 ^ 2)
        (fun z => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq_of_abs_le (hf.hM0 _)))
      ((continuous_const.mul (hf.hcont.comp (hmap_z x))).mul (hD1_cont_z x)).aestronglyMeasurable
      (Eventually.of_forall fun z s _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
        have := mul_le_mul (hf.hM0 (s, Real.cos s + σ * z)) (hD1_bd s z) (abs_nonneg _) hM0_nn
        linarith)
      (integrable_const _)
      (Eventually.of_forall fun z s _ => by
        have hφ : HasDerivAt (fun u => Real.cos u + σ * z) (-Real.sin s) s :=
          (Real.hasDerivAt_cos s).add_const (σ * z)
        have h1 := hf.hchain (fun u => Real.cos u + σ * z) (fun u => -Real.sin u) s hφ
        exact (h1.pow 2).congr_deriv (by dsimp only [D1]; ring))
    exact hdiff.2
  have hE'_deriv : ∀ x, HasDerivAt E' (E'' x) x := by
    intro x
    let B2 : ℝ := 8 * hf.M1 ^ 2 + 2 * hf.M0 * (4 * hf.M2 + hf.M1)
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := stdGauss)
      (F := fun s z => 2 * f (s, Real.cos s + σ * z) * D1 s z)
      (F' := fun s z => 2 * (D1 s z) ^ 2 + 2 * f (s, Real.cos s + σ * z) * D2 s z)
      (x₀ := x) (s := Set.univ) (bound := fun _ => B2)
      Filter.univ_mem
      (Eventually.of_forall fun s =>
        ((continuous_const.mul (hf.hcont.comp (hmap_z s))).mul (hD1_cont_z s)).aestronglyMeasurable)
      (integrable_stdGauss_of_bounded
        ((continuous_const.mul (hf.hcont.comp (hmap_z x))).mul (hD1_cont_z x)).aestronglyMeasurable
        (M := 4 * hf.M0 * hf.M1)
        (fun z => by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          have := mul_le_mul (hf.hM0 (x, Real.cos x + σ * z)) (hD1_bd x z) (abs_nonneg _) hM0_nn
          linarith))
      (hE''_integrand_cont x).aestronglyMeasurable
      (Eventually.of_forall fun z s _ => by
        rw [Real.norm_eq_abs]
        calc |2 * (D1 s z) ^ 2 + 2 * f (s, Real.cos s + σ * z) * D2 s z|
            ≤ |2 * (D1 s z) ^ 2| + |2 * f (s, Real.cos s + σ * z) * D2 s z| := abs_add_le _ _
          _ = 2 * (D1 s z) ^ 2 + 2 * |f (s, Real.cos s + σ * z)| * |D2 s z| := by
              rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg _),
                abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ B2 := by
              dsimp only [B2]
              have h1 : (D1 s z) ^ 2 ≤ (2 * hf.M1) ^ 2 := sq_le_sq_of_abs_le (hD1_bd s z)
              have h2 := mul_le_mul (hf.hM0 (s, Real.cos s + σ * z)) (hD2_bd s z) (abs_nonneg _) hM0_nn
              linarith)
      (integrable_const _)
      (Eventually.of_forall fun z s _ => by
        have hφ : HasDerivAt (fun u => Real.cos u + σ * z) (-Real.sin s) s :=
          (Real.hasDerivAt_cos s).add_const (σ * z)
        have hfa := hf.hchain (fun u => Real.cos u + σ * z) (fun u => -Real.sin u) s hφ
        have hfxa := hf.hchain_fx (fun u => Real.cos u + σ * z) (fun u => -Real.sin u) s hφ
        have hfya := hf.hchain_fy (fun u => Real.cos u + σ * z) (fun u => -Real.sin u) s hφ
        have hD1_deriv : HasDerivAt (fun u => D1 u z) (D2 s z) s :=
          (hfxa.sub ((Real.hasDerivAt_sin s).mul hfya)).congr_deriv (by dsimp only [D2]; ring)
        exact ((hfa.const_mul 2).mul hD1_deriv).congr_deriv (by dsimp only [D1]; ring))
    exact hdiff.2
  have hE''_cont : Continuous E'' := by
    let B2 : ℝ := 8 * hf.M1 ^ 2 + 2 * hf.M0 * (4 * hf.M2 + hf.M1)
    refine continuous_of_dominated (bound := fun _ => B2)
      (fun x => (hE''_integrand_cont x).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        calc |2 * (D1 x z) ^ 2 + 2 * f (x, Real.cos x + σ * z) * D2 x z|
            ≤ |2 * (D1 x z) ^ 2| + |2 * f (x, Real.cos x + σ * z) * D2 x z| := abs_add_le _ _
          _ = 2 * (D1 x z) ^ 2 + 2 * |f (x, Real.cos x + σ * z)| * |D2 x z| := by
              rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg _),
                abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ B2 := by
              dsimp only [B2]
              have h1 : (D1 x z) ^ 2 ≤ (2 * hf.M1) ^ 2 := sq_le_sq_of_abs_le (hD1_bd x z)
              have h2 := mul_le_mul (hf.hM0 (x, Real.cos x + σ * z)) (hD2_bd x z) (abs_nonneg _) hM0_nn
              linarith)
      (integrable_const B2)
      (Eventually.of_forall fun z => by
        have hmap : Continuous (fun x : ℝ => (x, Real.cos x + σ * z)) :=
          continuous_id.prodMk (Real.continuous_cos.add continuous_const)
        have hD1c : Continuous (fun x : ℝ => D1 x z) :=
          (hf.hfx_cont.comp hmap).sub (Real.continuous_sin.mul (hf.hfy_cont.comp hmap))
        have hD2c : Continuous (fun x : ℝ => D2 x z) :=
          (((hf.hfxx_cont.comp hmap).sub ((continuous_const.mul Real.continuous_sin).mul (hf.hfxy_cont.comp hmap))).add
            ((Real.continuous_sin.pow 2).mul (hf.hfyy_cont.comp hmap))).sub
            (Real.continuous_cos.mul (hf.hfy_cont.comp hmap))
        exact (continuous_const.mul (hD1c.pow 2)).add ((continuous_const.mul (hf.hcont.comp hmap)).mul hD2c))
  -- Establish `IsBoundedC2 f_bar` so `stdGauss_lsi` applies to `f_bar`.
  have hE'_bd : ∀ x, |E' x| ≤ 4 * hf.M0 * hf.M1 := fun x => by
    have hle := norm_integral_le_integral_norm (f := fun z => 2 * f (x, Real.cos x + σ * z) * D1 x z) (μ := stdGauss)
    have hE'n_cont : Continuous (fun z : ℝ => ‖2 * f (x, Real.cos x + σ * z) * D1 x z‖) :=
      ((continuous_const.mul (hf.hcont.comp (hmap_z x))).mul (hD1_cont_z x)).norm
    have hmono := integral_mono
      (integrable_stdGauss_of_bounded hE'n_cont.aestronglyMeasurable
        (M := 4 * hf.M0 * hf.M1)
        (fun z => by
          rw [abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
          have := mul_le_mul (hf.hM0 (x, Real.cos x + σ * z)) (hD1_bd x z) (abs_nonneg _) hM0_nn
          linarith))
      (integrable_const (4 * hf.M0 * hf.M1))
      (fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
        have := mul_le_mul (hf.hM0 (x, Real.cos x + σ * z)) (hD1_bd x z) (abs_nonneg _) hM0_nn
        linarith)
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact (Real.norm_eq_abs (E' x) ▸ hle).trans hmono
  have hE''_bd : ∀ x, |E'' x| ≤ 8 * hf.M1 ^ 2 + 2 * hf.M0 * (4 * hf.M2 + hf.M1) := fun x => by
    let B2 : ℝ := 8 * hf.M1 ^ 2 + 2 * hf.M0 * (4 * hf.M2 + hf.M1)
    have hle := norm_integral_le_integral_norm
      (f := fun z => 2 * (D1 x z) ^ 2 + 2 * f (x, Real.cos x + σ * z) * D2 x z) (μ := stdGauss)
    have hpt : ∀ z, ‖2 * (D1 x z) ^ 2 + 2 * f (x, Real.cos x + σ * z) * D2 x z‖ ≤ B2 := fun z => by
      rw [Real.norm_eq_abs]
      calc |2 * (D1 x z) ^ 2 + 2 * f (x, Real.cos x + σ * z) * D2 x z|
          ≤ |2 * (D1 x z) ^ 2| + |2 * f (x, Real.cos x + σ * z) * D2 x z| := abs_add_le _ _
        _ = 2 * (D1 x z) ^ 2 + 2 * |f (x, Real.cos x + σ * z)| * |D2 x z| := by
            rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg _),
              abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ B2 := by
            dsimp only [B2]
            have h1 : (D1 x z) ^ 2 ≤ (2 * hf.M1) ^ 2 := sq_le_sq_of_abs_le (hD1_bd x z)
            have h2 := mul_le_mul (hf.hM0 (x, Real.cos x + σ * z)) (hD2_bd x z) (abs_nonneg _) hM0_nn
            linarith
    have hmono := integral_mono
      (integrable_stdGauss_of_bounded
        ((hE''_integrand_cont x).norm).aestronglyMeasurable
        (M := B2)
        (fun z => by rw [abs_of_nonneg (norm_nonneg _)]; exact hpt z))
      (integrable_const B2) hpt
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact (Real.norm_eq_abs (E'' x) ▸ hle).trans hmono
  let B2 : ℝ := 8 * hf.M1 ^ 2 + 2 * hf.M0 * (4 * hf.M2 + hf.M1)
  let hf_bar_c2 : IsBoundedC2 f_bar := {
    f' := fun x => E' x / (2 * f_bar x)
    f'' := fun x => (2 * f_bar x * E'' x - E' x * (E' x / f_bar x)) / (4 * E x)
    hf' := fun x => (hE_deriv x).sqrt (lt_of_lt_of_le (sq_pos_of_pos hε) (hE_ge x)).ne'
    hf'' := fun x => by
      have hpos : 0 < f_bar x := lt_of_lt_of_le hε (hf_bar_ge x)
      have hden_d : HasDerivAt (fun s => 2 * f_bar s) (2 * (E' x / (2 * f_bar x))) x :=
        ((hE_deriv x).sqrt (lt_of_lt_of_le (sq_pos_of_pos hε) (hE_ge x)).ne').const_mul 2
      have hq := (hE'_deriv x).div hden_d (by positivity : 2 * f_bar x ≠ 0)
      refine hq.congr_deriv ?_
      have hsq : (f_bar x) ^ 2 = E x := Real.sq_sqrt (lt_of_lt_of_le (sq_pos_of_pos hε) (hE_ge x)).le
      have hE_ne : E x ≠ 0 := (lt_of_lt_of_le (sq_pos_of_pos hε) (hE_ge x)).ne'
      field_simp [hpos.ne', hE_ne]
      rw [hsq]
      ring
    hf''_cont := by
      have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x => (hE_deriv x).continuousAt
      have hE'_cont : Continuous E' := continuous_iff_continuousAt.mpr fun x => (hE'_deriv x).continuousAt
      have hfb_cont : Continuous f_bar := Real.continuous_sqrt.comp hE_cont
      exact (((continuous_const.mul hfb_cont).mul hE''_cont).sub
        (hE'_cont.mul (hE'_cont.div hfb_cont fun x => (lt_of_lt_of_le hε (hf_bar_ge x)).ne'))).div
        (continuous_const.mul hE_cont) fun x => (by
          have : 0 < E x := lt_of_lt_of_le (sq_pos_of_pos hε) (hE_ge x)
          positivity)
    M0 := hf.M0
    M1 := 4 * hf.M0 * hf.M1 / (2 * ε)
    M2 := (2 * hf.M0 * B2 + (4 * hf.M0 * hf.M1) ^ 2 / ε) / (4 * ε ^ 2)
    hM0 := fun x => by rw [abs_of_pos (lt_of_lt_of_le hε (hf_bar_ge x))]; exact hf_bar_le x
    hM1 := fun x => by
      rw [abs_div, abs_of_pos (by linarith [hf_bar_ge x] : 0 < 2 * f_bar x)]
      exact div_le_div₀ (by positivity) (hE'_bd x) (by positivity) (by linarith [hf_bar_ge x])
    hM2 := fun x => by
      have hfb_pos : 0 < f_bar x := lt_of_lt_of_le hε (hf_bar_ge x)
      have hE_pos : 0 < E x := lt_of_lt_of_le (sq_pos_of_pos hε) (hE_ge x)
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * E x)]
      refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith [hE_ge x])
      calc |2 * f_bar x * E'' x - E' x * (E' x / f_bar x)|
          ≤ |2 * f_bar x * E'' x| + |E' x * (E' x / f_bar x)| := abs_sub _ _
        _ = 2 * f_bar x * |E'' x| + (E' x) ^ 2 / f_bar x := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hfb_pos,
              abs_mul, abs_div, abs_of_pos hfb_pos, ← mul_div_assoc, ← sq, sq_abs]
        _ ≤ 2 * hf.M0 * B2 + (4 * hf.M0 * hf.M1) ^ 2 / ε := by
            have h1 : 2 * f_bar x * |E'' x| ≤ 2 * hf.M0 * B2 := by
              have := mul_le_mul (hf_bar_le x) (hE''_bd x) (abs_nonneg _) hM0_nn
              linarith
            have h2 : (E' x) ^ 2 / f_bar x ≤ (4 * hf.M0 * hf.M1) ^ 2 / ε :=
              div_le_div₀ (sq_nonneg _) (sq_le_sq_of_abs_le (hE'_bd x)) hε (hf_bar_ge x)
            linarith
  }
  -- Pointwise gradient coupling `(f_bar'(x))² ≤ 2 E_{κ_x}[fx²] + 2 E_{κ_x}[fy²]` via Cauchy–Schwarz!
  have hgrad_coupling : ∀ x : ℝ,
      (hf_bar_c2.f' x) ^ 2 ≤
        2 * (∫ y, (hf.fx (x, y)) ^ 2 ∂(saddleCondMeasure β x)) +
        2 * (∫ y, (hf.fy (x, y)) ^ 2 ∂(saddleCondMeasure β x)) := by
    intro x
    have hE_pos : 0 < E x := lt_of_lt_of_le (sq_pos_of_pos hε) (hE_ge x)
    have hfb_pos : 0 < f_bar x := lt_of_lt_of_le hε (hf_bar_ge x)
    have hint_f2 : Integrable (fun z => (f (x, Real.cos x + σ * z)) ^ 2) stdGauss :=
      integrable_stdGauss_of_bounded
        ((hf.hcont.comp (hmap_z x)).pow 2).aestronglyMeasurable
        (M := hf.M0 ^ 2)
        (fun z => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq_of_abs_le (hf.hM0 (x, Real.cos x + σ * z)))
    have hint_D1sq : Integrable (fun z => (D1 x z) ^ 2) stdGauss :=
      integrable_stdGauss_of_bounded
        ((hD1_cont_z x).pow 2).aestronglyMeasurable
        (M := (2 * hf.M1) ^ 2)
        (fun z => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq_of_abs_le (hD1_bd x z))
    have hint_fD1 : Integrable (fun z => f (x, Real.cos x + σ * z) * D1 x z) stdGauss :=
      integrable_stdGauss_of_bounded
        ((hf.hcont.comp (hmap_z x)).mul (hD1_cont_z x)).aestronglyMeasurable
        (M := 2 * hf.M0 * hf.M1)
        (fun z => by
          rw [abs_mul]
          have := mul_le_mul (hf.hM0 (x, Real.cos x + σ * z)) (hD1_bd x z) (abs_nonneg _) hM0_nn
          linarith)
    -- Cauchy–Schwarz: `(∫ f D1 dγ₁)² ≤ (∫ f² dγ₁) (∫ D1² dγ₁)`.
    have hcs : (∫ z, f (x, Real.cos x + σ * z) * D1 x z ∂stdGauss) ^ 2 ≤
        E x * ∫ z, (D1 x z) ^ 2 ∂stdGauss := by
      have hdisc : ∀ s : ℝ, 0 ≤ s ^ 2 * (∫ z, (f (x, Real.cos x + σ * z)) ^ 2 ∂stdGauss) -
          2 * s * (∫ z, f (x, Real.cos x + σ * z) * D1 x z ∂stdGauss) +
          (∫ z, (D1 x z) ^ 2 ∂stdGauss) := by
        intro s
        have hnn : 0 ≤ ∫ z, (s * f (x, Real.cos x + σ * z) - D1 x z) ^ 2 ∂stdGauss :=
          integral_nonneg fun z => sq_nonneg _
        have hexp : (fun z => (s * f (x, Real.cos x + σ * z) - D1 x z) ^ 2) =
            fun z => (s ^ 2 * (f (x, Real.cos x + σ * z)) ^ 2 -
              2 * s * (f (x, Real.cos x + σ * z) * D1 x z)) + (D1 x z) ^ 2 := by
          funext z; ring
        have hsub_int : Integrable (fun z => s ^ 2 * (f (x, Real.cos x + σ * z)) ^ 2 -
            2 * s * (f (x, Real.cos x + σ * z) * D1 x z)) stdGauss :=
          (hint_f2.const_mul (s ^ 2)).sub (hint_fD1.const_mul (2 * s))
        rw [hexp, integral_add hsub_int hint_D1sq,
          integral_sub (hint_f2.const_mul (s ^ 2)) (hint_fD1.const_mul (2 * s)),
          integral_const_mul, integral_const_mul] at hnn
        exact hnn
      set A := ∫ z, f (x, Real.cos x + σ * z) * D1 x z ∂stdGauss
      have hspec := hdisc (A / E x)
      rw [← hE_eq x] at hspec
      have hmul := mul_nonneg hE_pos.le hspec
      have hsimp : E x * ((A / E x) ^ 2 * E x - 2 * (A / E x) * A + ∫ z, (D1 x z) ^ 2 ∂stdGauss) =
          E x * (∫ z, (D1 x z) ^ 2 ∂stdGauss) - A ^ 2 := by
        field_simp [hE_pos.ne']; ring
      linarith
    have hE'_eq : E' x = 2 * ∫ z, f (x, Real.cos x + σ * z) * D1 x z ∂stdGauss := by
      dsimp only [E']
      have hrew : (fun z => 2 * f (x, Real.cos x + σ * z) * D1 x z) =
          fun z => 2 * (f (x, Real.cos x + σ * z) * D1 x z) := by funext z; ring
      rw [hrew, integral_const_mul]
    have hfb'_sq : (hf_bar_c2.f' x) ^ 2 ≤ ∫ z, (D1 x z) ^ 2 ∂stdGauss := by
      dsimp only [hf_bar_c2, f_bar]
      rw [hE'_eq, div_pow, mul_pow, mul_pow, Real.sq_sqrt hE_pos.le]
      rw [div_le_iff₀ (by positivity : 0 < 2 ^ 2 * E x)]
      nlinarith
    -- Pointwise `(D1 x z)² = (fx - sin x · fy)² ≤ 2 fx² + 2 fy²`.
    have hD1_pt : ∀ z, (D1 x z) ^ 2 ≤
        2 * (hf.fx (x, Real.cos x + σ * z)) ^ 2 + 2 * (hf.fy (x, Real.cos x + σ * z)) ^ 2 := by
      intro z
      dsimp only [D1]
      have hsin2 : (Real.sin x) ^ 2 ≤ 1 := Real.sin_sq_le_one x
      nlinarith [sq_nonneg (hf.fx (x, Real.cos x + σ * z) + Real.sin x * hf.fy (x, Real.cos x + σ * z)),
        sq_nonneg (hf.fy (x, Real.cos x + σ * z))]
    have hint_fx2 : Integrable (fun z => (hf.fx (x, Real.cos x + σ * z)) ^ 2) stdGauss :=
      integrable_stdGauss_of_bounded
        ((hf.hfx_cont.comp (hmap_z x)).pow 2).aestronglyMeasurable
        (M := hf.M1 ^ 2)
        (fun z => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq_of_abs_le (hf.hM1x (x, Real.cos x + σ * z)))
    have hint_fy2 : Integrable (fun z => (hf.fy (x, Real.cos x + σ * z)) ^ 2) stdGauss :=
      integrable_stdGauss_of_bounded
        ((hf.hfy_cont.comp (hmap_z x)).pow 2).aestronglyMeasurable
        (M := hf.M1 ^ 2)
        (fun z => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq_of_abs_le (hf.hM1y (x, Real.cos x + σ * z)))
    have hint_rhs : Integrable
        (fun z => 2 * (hf.fx (x, Real.cos x + σ * z)) ^ 2 + 2 * (hf.fy (x, Real.cos x + σ * z)) ^ 2)
        stdGauss :=
      (hint_fx2.const_mul 2).add (hint_fy2.const_mul 2)
    have hmono := integral_mono hint_D1sq hint_rhs hD1_pt
    have hcont_fx2 : Continuous (fun y : ℝ => (hf.fx (x, y)) ^ 2) :=
      (hf.hfx_cont.comp (continuous_const.prodMk continuous_id)).pow 2
    have hcont_fy2 : Continuous (fun y : ℝ => (hf.fy (x, y)) ^ 2) :=
      (hf.hfy_cont.comp (continuous_const.prodMk continuous_id)).pow 2
    rw [integral_add (hint_fx2.const_mul 2) (hint_fy2.const_mul 2),
      integral_const_mul, integral_const_mul,
      ← integral_saddleCondMeasure β x hcont_fx2,
      ← integral_saddleCondMeasure β x hcont_fy2] at hmono
    exact hfb'_sq.trans hmono
  -- Invoke Part 1's Abstract Two-Scale Conditional LSI Decomposition Theorem!
  have hlog_bd : ∃ M_log : ℝ, 0 ≤ M_log ∧ ∀ u : ℝ, 0 ≤ u → u ≤ hf.M0 ^ 2 → |u * Real.log u| ≤ M_log := by
    obtain ⟨M_log, hM_log⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := hf.M0 ^ 2)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    exact ⟨max M_log 0, le_max_right _ _, fun u hu1 hu2 =>
      (hM_log u ⟨hu1, hu2⟩).trans (le_max_left _ _)⟩
  obtain ⟨M_log, _, hM_log⟩ := hlog_bd
  have hsq_bd : ∀ p : ℝ × ℝ, (f p) ^ 2 ≤ hf.M0 ^ 2 := fun p => sq_le_sq_of_abs_le (hf.hM0 p)
  have hfx2_bd : ∀ p : ℝ × ℝ, (hf.fx p) ^ 2 ≤ hf.M1 ^ 2 := fun p => sq_le_sq_of_abs_le (hf.hM1x p)
  have hfy2_bd : ∀ p : ℝ × ℝ, (hf.fy p) ^ 2 ≤ hf.M1 ^ 2 := fun p => sq_le_sq_of_abs_le (hf.hM1y p)
  -- Continuous marginalizations for integrability under `stdGauss`.
  have hcont_marginal : ∀ (G : ℝ × ℝ → ℝ) (hGc : Continuous G) (MG : ℝ),
      (∀ p, |G p| ≤ MG) →
      Continuous (fun x => ∫ y, G (x, y) ∂(saddleCondMeasure β x)) := by
    intro G hGc MG hGbd
    have hrew : (fun x => ∫ y, G (x, y) ∂(saddleCondMeasure β x)) =
        fun x => ∫ z, G (x, Real.cos x + σ * z) ∂stdGauss :=
      funext fun x => integral_saddleCondMeasure β x (hGc.comp (continuous_const.prodMk continuous_id))
    rw [hrew]
    refine continuous_of_dominated (bound := fun _ => MG)
      (fun x => (hGc.comp (hmap_z x)).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hGbd _)
      (integrable_const MG)
      (Eventually.of_forall fun z =>
        hGc.comp (continuous_id.prodMk (Real.continuous_cos.add continuous_const)))
  have hbd_marginal : ∀ (G : ℝ × ℝ → ℝ) (hGc : Continuous G) (MG : ℝ),
      (∀ p, |G p| ≤ MG) → ∀ x, |∫ y, G (x, y) ∂(saddleCondMeasure β x)| ≤ MG := by
    intro G hGc MG hGbd x
    have hGs : Continuous (fun y : ℝ => G (x, y)) := hGc.comp (continuous_const.prodMk continuous_id)
    rw [integral_saddleCondMeasure β x hGs]
    have h1 := norm_integral_le_integral_norm (f := fun z => G (x, Real.cos x + σ * z)) (μ := stdGauss)
    have h2 := integral_mono
      (integrable_stdGauss_of_bounded
        ((hGc.comp (hmap_z x)).norm).aestronglyMeasurable
        (M := MG) (fun z => by rw [abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]; exact hGbd _))
      (integrable_const MG)
      (fun z => by rw [Real.norm_eq_abs]; exact hGbd _)
    rw [integral_const, probReal_univ, one_smul] at h2
    exact (Real.norm_eq_abs _ ▸ h1).trans h2
  have hGX_int_mu : Integrable (fun p => (hf.fx p) ^ 2) (saddleMeasure β) := by
    refine (integrable_const (hf.M1 ^ 2)).mono' (hf.hfx_cont.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hfx2_bd p)
  have hGY_int_mu : Integrable (fun p => (hf.fy p) ^ 2) (saddleMeasure β) := by
    refine (integrable_const (hf.M1 ^ 2)).mono' (hf.hfy_cont.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hfy2_bd p)
  exact two_scale_conditional_lsi_decomposition
    (saddleMeasure β) stdGauss (saddleCondMeasure β)
    (fun _ p => (hf.fx p) ^ 2) (fun _ p => (hf.fy p) ^ 2)
    (fun g x => (deriv g x) ^ 2)
    zero_lt_one hβ two_pos (by norm_num) f
    (integral_saddleMeasure_disint β (hf.hcont.pow 2) (M := hf.M0 ^ 2)
      fun p => by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq_bd p)
    (integral_saddleMeasure_disint β (Real.continuous_mul_log.comp (hf.hcont.pow 2)) (M := M_log)
      fun p => hM_log _ (sq_nonneg _) (hsq_bd p))
    (integral_saddleMeasure_disint β (hf.hfx_cont.pow 2) (M := hf.M1 ^ 2)
      fun p => by rw [abs_of_nonneg (sq_nonneg _)]; exact hfx2_bd p)
    (integral_saddleMeasure_disint β (hf.hfy_cont.pow 2) (M := hf.M1 ^ 2)
      fun p => by rw [abs_of_nonneg (sq_nonneg _)]; exact hfy2_bd p)
    (fun p => sq_nonneg _) (fun p => sq_nonneg _)
    hGX_int_mu hGY_int_mu
    (integrable_stdGauss_of_bounded
      (hcont_marginal _ (Real.continuous_mul_log.comp (hf.hcont.pow 2)) M_log
        fun p => hM_log _ (sq_nonneg _) (hsq_bd p)).aestronglyMeasurable
      (hbd_marginal _ (Real.continuous_mul_log.comp (hf.hcont.pow 2)) M_log
        fun p => hM_log _ (sq_nonneg _) (hsq_bd p)))
    (integrable_stdGauss_of_bounded
      (Real.continuous_mul_log.comp
        (hcont_marginal _ (hf.hcont.pow 2) (hf.M0 ^ 2)
          fun p => by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq_bd p)).aestronglyMeasurable
      (M := M_log)
      (fun x => hM_log _ (integral_nonneg fun y => sq_nonneg _)
        (by
          have := hbd_marginal _ (hf.hcont.pow 2) (hf.M0 ^ 2)
            (fun p => by rw [abs_of_nonneg (sq_nonneg _)]; exact hsq_bd p) x
          exact (le_abs_self _).trans this)))
    (integrable_stdGauss_of_bounded
      (hcont_marginal _ (hf.hfx_cont.pow 2) (hf.M1 ^ 2)
        fun p => by rw [abs_of_nonneg (sq_nonneg _)]; exact hfx2_bd p).aestronglyMeasurable
      (hbd_marginal _ (hf.hfx_cont.pow 2) (hf.M1 ^ 2)
        fun p => by rw [abs_of_nonneg (sq_nonneg _)]; exact hfx2_bd p))
    (integrable_stdGauss_of_bounded
      (hcont_marginal _ (hf.hfy_cont.pow 2) (hf.M1 ^ 2)
        fun p => by rw [abs_of_nonneg (sq_nonneg _)]; exact hfy2_bd p).aestronglyMeasurable
      (hbd_marginal _ (hf.hfy_cont.pow 2) (hf.M1 ^ 2)
        fun p => by rw [abs_of_nonneg (sq_nonneg _)]; exact hfy2_bd p))
    (by
      have hderiv_eq : (fun x => (deriv f_bar x) ^ 2) = fun x => (hf_bar_c2.f' x) ^ 2 :=
        funext fun x => congrArg (· ^ 2) (hf_bar_c2.hf' x).deriv
      change Integrable (fun x => (deriv f_bar x) ^ 2) stdGauss
      rw [hderiv_eq]
      exact integrable_stdGauss_of_bounded (hf_bar_c2.continuous_f'.pow 2).aestronglyMeasurable
        (M := hf_bar_c2.M1 ^ 2)
        (fun x => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq_of_abs_le (hf_bar_c2.hM1 x)))
    (fun x => saddleCondMeasure_lsi hβ x hf)
    (by
      have hderiv_eq : (fun x => (deriv f_bar x) ^ 2) = fun x => (hf_bar_c2.f' x) ^ 2 :=
        funext fun x => congrArg (· ^ 2) (hf_bar_c2.hf' x).deriv
      change relEntropy stdGauss (fun x => (f_bar x) ^ 2) ≤
        (2 / 1) * ∫ x, (deriv f_bar x) ^ 2 ∂stdGauss
      rw [div_one, hderiv_eq]
      exact stdGauss_lsi hf_bar_c2)
    (fun x => by
      change (deriv f_bar x) ^ 2 ≤ _
      rw [(hf_bar_c2.hf' x).deriv]
      exact hgrad_coupling x)

/-- Exact closed form of the effective two-scale LSI constant for the `π`-flux saddle bypass model:
    `twoScaleEffLSIConst 1 β 2 2 = β / (1 + 2 β) > 0` for all `β > 0`. -/
lemma saddle_eff_lsi_const_eq {β : ℝ} (hβ : 0 < β) :
    twoScaleEffLSIConst 1 β 2 2 = β / (1 + 2 * β) := by
  unfold twoScaleEffLSIConst
  rw [div_one]
  have hcomm : 1 + β * 2 = 1 + 2 * β := by ring
  rw [hcomm]
  refine min_eq_left ?_
  rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * β) (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- **Explicit `π`-Flux Saddle Two-Scale Global LSI Bypass Theorem**:
    For EVERY `β > 0` and EVERY bounded `C²` observable `f : ℝ × ℝ → ℝ` (including vanishing `f`),
    the non-log-concave `π`-flux saddle Gibbs measure `saddleMeasure β` satisfies global LSI with
    explicit positive constant `γ_eff(β) = β / (1 + 2 β) > 0` — even for all `β > 1` where
    single-scale Bakry–Émery strictly fails at `(π, 0)` with eigenvalue `1 - β < 0`. -/
theorem saddle_two_scale_global_lsi {β : ℝ} (hβ : 0 < β)
    {f : ℝ × ℝ → ℝ} (hf : IsBoundedC2_2D f) :
    relEntropy (saddleMeasure β) (fun p => (f p) ^ 2) ≤
      (2 / (β / (1 + 2 * β))) *
        ∫ p, ((hf.fx p) ^ 2 + (hf.fy p) ^ 2) ∂(saddleMeasure β) := by
  rw [← saddle_eff_lsi_const_eq hβ]
  have hM0_nn : 0 ≤ hf.M0 := (abs_nonneg (f (0, 0))).trans (hf.hM0 (0, 0))
  have hM1_nn : 0 ≤ hf.M1 := (abs_nonneg (hf.fx (0, 0))).trans (hf.hM1x (0, 0))
  have hM2_nn : 0 ≤ hf.M2 := (abs_nonneg (hf.fxx (0, 0))).trans (hf.hM2xx (0, 0))
  have hsq_bd : ∀ p : ℝ × ℝ, (f p) ^ 2 ≤ hf.M0 ^ 2 := fun p => sq_le_sq_of_abs_le (hf.hM0 p)
  have hfx2_bd : ∀ p : ℝ × ℝ, (hf.fx p) ^ 2 ≤ hf.M1 ^ 2 := fun p => sq_le_sq_of_abs_le (hf.hM1x p)
  have hfy2_bd : ∀ p : ℝ × ℝ, (hf.fy p) ^ 2 ≤ hf.M1 ^ 2 := fun p => sq_le_sq_of_abs_le (hf.hM1y p)
  -- Regularize `f_ε(p) = √(f(p)² + ε²) ≥ ε > 0`, apply `saddle_two_scale_lsi_pos`, then `ε → 0⁺`.
  have hstep : ∀ ε : ℝ, 0 < ε →
      relEntropy (saddleMeasure β) (fun p => (f p) ^ 2 + ε ^ 2) ≤
        (2 / twoScaleEffLSIConst 1 β 2 2) *
          ∫ p, ((hf.fx p) ^ 2 + (hf.fy p) ^ 2) ∂(saddleMeasure β) := by
    intro ε hε
    let r : ℝ × ℝ → ℝ := fun p => Real.sqrt ((f p) ^ 2 + ε ^ 2)
    have hr_ge : ∀ p, ε ≤ r p := fun p => by
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
        _ ≤ Real.sqrt ((f p) ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (f p)])
    have hr_pos : ∀ p, 0 < r p := fun p => lt_of_lt_of_le hε (hr_ge p)
    have hr_sq : ∀ p, (r p) ^ 2 = (f p) ^ 2 + ε ^ 2 := fun p =>
      Real.sq_sqrt (by positivity)
    have hr_le : ∀ p, r p ≤ hf.M0 + ε := fun p => by
      dsimp only [r]
      rw [← Real.sqrt_sq (by linarith : 0 ≤ hf.M0 + ε)]
      exact Real.sqrt_le_sqrt (by nlinarith [hsq_bd p, hM0_nn, hε])
    have hr_cont : Continuous r := Real.continuous_sqrt.comp ((hf.hcont.pow 2).add continuous_const)
    have hfrac_le : ∀ p, |f p / r p| ≤ 1 := fun p => by
      rw [abs_div, abs_of_pos (hr_pos p), div_le_one (hr_pos p)]
      have h1 : |f p| ^ 2 ≤ (r p) ^ 2 := by rw [sq_abs, hr_sq p]; linarith [sq_nonneg ε]
      nlinarith [abs_nonneg (f p), hr_pos p]
    let rx : ℝ × ℝ → ℝ := fun p => f p * hf.fx p / r p
    let ry : ℝ × ℝ → ℝ := fun p => f p * hf.fy p / r p
    let rxx : ℝ × ℝ → ℝ := fun p =>
      (ε ^ 2 * (hf.fx p) ^ 2 + ((f p) ^ 2 + ε ^ 2) * (f p * hf.fxx p)) / ((r p) ^ 3)
    let rxy : ℝ × ℝ → ℝ := fun p =>
      (ε ^ 2 * (hf.fx p * hf.fy p) + ((f p) ^ 2 + ε ^ 2) * (f p * hf.fxy p)) / ((r p) ^ 3)
    let ryy : ℝ × ℝ → ℝ := fun p =>
      (ε ^ 2 * (hf.fy p) ^ 2 + ((f p) ^ 2 + ε ^ 2) * (f p * hf.fyy p)) / ((r p) ^ 3)
    have hcomp_rx : ∀ (φ φ' : ℝ → ℝ) (x : ℝ), HasDerivAt φ (φ' x) x →
        HasDerivAt (fun s => r (s, φ s)) (rx (x, φ x) + ry (x, φ x) * φ' x) x := by
      intro φ φ' x hφ
      have hf_d := hf.hchain φ φ' x hφ
      have hsq_d : HasDerivAt (fun s => (f (s, φ s)) ^ 2 + ε ^ 2)
          (2 * f (x, φ x) * (hf.fx (x, φ x) + hf.fy (x, φ x) * φ' x)) x :=
        ((hf_d.pow 2).add_const (ε ^ 2)).congr_deriv (by ring)
      have hsqrt_d := hsq_d.sqrt (by positivity : (f (x, φ x)) ^ 2 + ε ^ 2 ≠ 0)
      refine hsqrt_d.congr_deriv ?_
      dsimp only [rx, ry, r]
      have hne : Real.sqrt ((f (x, φ x)) ^ 2 + ε ^ 2) ≠ 0 := (hr_pos (x, φ x)).ne'
      field_simp [hne]
    have hcomp_deriv_div : ∀ (g : ℝ × ℝ → ℝ) (gx gy : ℝ × ℝ → ℝ)
        (hg : ∀ (φ φ' : ℝ → ℝ) (x : ℝ), HasDerivAt φ (φ' x) x →
          HasDerivAt (fun s => g (s, φ s)) (gx (x, φ x) + gy (x, φ x) * φ' x) x)
        (φ φ' : ℝ → ℝ) (x : ℝ), HasDerivAt φ (φ' x) x →
        HasDerivAt (fun s => f (s, φ s) * g (s, φ s) / r (s, φ s))
          ((ε ^ 2 * (hf.fx (x, φ x) * g (x, φ x)) +
              ((f (x, φ x)) ^ 2 + ε ^ 2) * (f (x, φ x) * gx (x, φ x))) / (r (x, φ x)) ^ 3 +
           ((ε ^ 2 * (hf.fy (x, φ x) * g (x, φ x)) +
              ((f (x, φ x)) ^ 2 + ε ^ 2) * (f (x, φ x) * gy (x, φ x))) / (r (x, φ x)) ^ 3) * φ' x) x := by
      intro g gx gy hg φ φ' x hφ
      have h1 := hf.hchain φ φ' x hφ
      have h2 := hg φ φ' x hφ
      have h3 := hcomp_rx φ φ' x hφ
      have hq := (h1.mul h2).div h3 (hr_pos (x, φ x)).ne'
      refine hq.congr_deriv ?_
      have hrne : r (x, φ x) ≠ 0 := (hr_pos (x, φ x)).ne'
      have hrsq := hr_sq (x, φ x)
      dsimp only [rx, ry, Pi.mul_apply, Pi.div_apply]
      field_simp [hrne]
      rw [hrsq]
      ring
    let hr_c2 : IsBoundedC2_2D r := {
      fx := rx
      fy := ry
      fxx := rxx
      fxy := rxy
      fyy := ryy
      hcont := hr_cont
      hfx_cont := (hf.hcont.mul hf.hfx_cont).div hr_cont fun p => (hr_pos p).ne'
      hfy_cont := (hf.hcont.mul hf.hfy_cont).div hr_cont fun p => (hr_pos p).ne'
      hfxx_cont := ((continuous_const.mul (hf.hfx_cont.pow 2)).add
        (((hf.hcont.pow 2).add continuous_const).mul (hf.hcont.mul hf.hfxx_cont))).div
        (hr_cont.pow 3) fun p => pow_ne_zero 3 (hr_pos p).ne'
      hfxy_cont := ((continuous_const.mul (hf.hfx_cont.mul hf.hfy_cont)).add
        (((hf.hcont.pow 2).add continuous_const).mul (hf.hcont.mul hf.hfxy_cont))).div
        (hr_cont.pow 3) fun p => pow_ne_zero 3 (hr_pos p).ne'
      hfyy_cont := ((continuous_const.mul (hf.hfy_cont.pow 2)).add
        (((hf.hcont.pow 2).add continuous_const).mul (hf.hcont.mul hf.hfyy_cont))).div
        (hr_cont.pow 3) fun p => pow_ne_zero 3 (hr_pos p).ne'
      hfx := fun x y => by
        simpa using hcomp_rx (fun _ => y) (fun _ => 0) x (hasDerivAt_const x y)
      hfy := fun x y => by
        have hsq_d : HasDerivAt (fun t => (f (x, t)) ^ 2 + ε ^ 2) (2 * f (x, y) * hf.fy (x, y)) y :=
          (((hf.hfy x y).pow 2).add_const (ε ^ 2)).congr_deriv (by ring)
        have hsqrt_d := hsq_d.sqrt (by positivity : (f (x, y)) ^ 2 + ε ^ 2 ≠ 0)
        refine hsqrt_d.congr_deriv ?_
        dsimp only [ry, r]
        have hne : Real.sqrt ((f (x, y)) ^ 2 + ε ^ 2) ≠ 0 := (hr_pos (x, y)).ne'
        field_simp [hne]
      hchain := hcomp_rx
      hchain_fx := fun φ φ' x hφ =>
        (hcomp_deriv_div hf.fx hf.fxx hf.fxy hf.hchain_fx φ φ' x hφ).congr_deriv
          (by dsimp only [rxx, rxy]; ring)
      hchain_fy := fun φ φ' x hφ =>
        (hcomp_deriv_div hf.fy hf.fxy hf.fyy hf.hchain_fy φ φ' x hφ).congr_deriv
          (by dsimp only [rxy, ryy]; ring)
      hfyy := fun x y => by
        have h1 := hf.hfy x y
        have h2 := hf.hfyy x y
        have h3 : HasDerivAt (fun t => r (x, t)) (ry (x, y)) y := by
          have hsq_d : HasDerivAt (fun t => (f (x, t)) ^ 2 + ε ^ 2) (2 * f (x, y) * hf.fy (x, y)) y :=
            (((hf.hfy x y).pow 2).add_const (ε ^ 2)).congr_deriv (by ring)
          have hsqrt_d := hsq_d.sqrt (by positivity : (f (x, y)) ^ 2 + ε ^ 2 ≠ 0)
          refine hsqrt_d.congr_deriv ?_
          dsimp only [ry, r]
          have hne : Real.sqrt ((f (x, y)) ^ 2 + ε ^ 2) ≠ 0 := (hr_pos (x, y)).ne'
          field_simp [hne]
        have hq := (h1.mul h2).div h3 (hr_pos (x, y)).ne'
        refine hq.congr_deriv ?_
        have hrne : r (x, y) ≠ 0 := (hr_pos (x, y)).ne'
        have hrsq := hr_sq (x, y)
        dsimp only [ry, ryy, Pi.mul_apply, Pi.div_apply]
        field_simp [hrne]
        rw [hrsq]
        ring
      M0 := hf.M0 + ε
      M1 := hf.M1
      M2 := (ε ^ 2 * hf.M1 ^ 2 + (hf.M0 ^ 2 + ε ^ 2) * (hf.M0 * hf.M2)) / ε ^ 3
      hM0 := fun p => by rw [abs_of_pos (hr_pos p)]; exact hr_le p
      hM1x := fun p => by
        dsimp only [rx]
        rw [mul_div_right_comm, abs_mul]
        calc |f p / r p| * |hf.fx p| ≤ 1 * hf.M1 :=
              mul_le_mul (hfrac_le p) (hf.hM1x p) (abs_nonneg _) zero_le_one
          _ = hf.M1 := one_mul _
      hM1y := fun p => by
        dsimp only [ry]
        rw [mul_div_right_comm, abs_mul]
        calc |f p / r p| * |hf.fy p| ≤ 1 * hf.M1 :=
              mul_le_mul (hfrac_le p) (hf.hM1y p) (abs_nonneg _) zero_le_one
          _ = hf.M1 := one_mul _
      hM2xx := fun p => by
        dsimp only [rxx]
        rw [abs_div, abs_of_pos (pow_pos (hr_pos p) 3)]
        refine div_le_div₀ (by positivity) ?_ (pow_pos hε 3) (pow_le_pow_left₀ hε.le (hr_ge p) 3)
        calc |ε ^ 2 * (hf.fx p) ^ 2 + ((f p) ^ 2 + ε ^ 2) * (f p * hf.fxx p)|
            ≤ |ε ^ 2 * (hf.fx p) ^ 2| + |((f p) ^ 2 + ε ^ 2) * (f p * hf.fxx p)| := abs_add_le _ _
          _ = ε ^ 2 * (hf.fx p) ^ 2 + ((f p) ^ 2 + ε ^ 2) * (|f p| * |hf.fxx p|) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _),
                abs_mul, abs_of_pos (by positivity : 0 < (f p) ^ 2 + ε ^ 2), abs_mul]
          _ ≤ ε ^ 2 * hf.M1 ^ 2 + (hf.M0 ^ 2 + ε ^ 2) * (hf.M0 * hf.M2) :=
              add_le_add (mul_le_mul_of_nonneg_left (hfx2_bd p) (sq_nonneg ε))
                (mul_le_mul (by linarith [hsq_bd p])
                  (mul_le_mul (hf.hM0 p) (hf.hM2xx p) (abs_nonneg _) hM0_nn)
                  (by positivity) (by positivity))
      hM2xy := fun p => by
        dsimp only [rxy]
        rw [abs_div, abs_of_pos (pow_pos (hr_pos p) 3)]
        refine div_le_div₀ (by positivity) ?_ (pow_pos hε 3) (pow_le_pow_left₀ hε.le (hr_ge p) 3)
        calc |ε ^ 2 * (hf.fx p * hf.fy p) + ((f p) ^ 2 + ε ^ 2) * (f p * hf.fxy p)|
            ≤ |ε ^ 2 * (hf.fx p * hf.fy p)| + |((f p) ^ 2 + ε ^ 2) * (f p * hf.fxy p)| := abs_add_le _ _
          _ = ε ^ 2 * (|hf.fx p| * |hf.fy p|) + ((f p) ^ 2 + ε ^ 2) * (|f p| * |hf.fxy p|) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
                abs_mul, abs_of_pos (by positivity : 0 < (f p) ^ 2 + ε ^ 2), abs_mul]
          _ ≤ ε ^ 2 * hf.M1 ^ 2 + (hf.M0 ^ 2 + ε ^ 2) * (hf.M0 * hf.M2) := by
              have hxy : |hf.fx p| * |hf.fy p| ≤ hf.M1 ^ 2 := by
                rw [sq]; exact mul_le_mul (hf.hM1x p) (hf.hM1y p) (abs_nonneg _) hM1_nn
              exact add_le_add (mul_le_mul_of_nonneg_left hxy (sq_nonneg ε))
                (mul_le_mul (by linarith [hsq_bd p])
                  (mul_le_mul (hf.hM0 p) (hf.hM2xy p) (abs_nonneg _) hM0_nn)
                  (by positivity) (by positivity))
      hM2yy := fun p => by
        dsimp only [ryy]
        rw [abs_div, abs_of_pos (pow_pos (hr_pos p) 3)]
        refine div_le_div₀ (by positivity) ?_ (pow_pos hε 3) (pow_le_pow_left₀ hε.le (hr_ge p) 3)
        calc |ε ^ 2 * (hf.fy p) ^ 2 + ((f p) ^ 2 + ε ^ 2) * (f p * hf.fyy p)|
            ≤ |ε ^ 2 * (hf.fy p) ^ 2| + |((f p) ^ 2 + ε ^ 2) * (f p * hf.fyy p)| := abs_add_le _ _
          _ = ε ^ 2 * (hf.fy p) ^ 2 + ((f p) ^ 2 + ε ^ 2) * (|f p| * |hf.fyy p|) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _),
                abs_mul, abs_of_pos (by positivity : 0 < (f p) ^ 2 + ε ^ 2), abs_mul]
          _ ≤ ε ^ 2 * hf.M1 ^ 2 + (hf.M0 ^ 2 + ε ^ 2) * (hf.M0 * hf.M2) :=
              add_le_add (mul_le_mul_of_nonneg_left (hfy2_bd p) (sq_nonneg ε))
                (mul_le_mul (by linarith [hsq_bd p])
                  (mul_le_mul (hf.hM0 p) (hf.hM2yy p) (abs_nonneg _) hM0_nn)
                  (by positivity) (by positivity))
    }
    have hlsi := saddle_two_scale_lsi_pos hβ hr_c2 hε hr_ge
    have hfun_sq : (fun p => (r p) ^ 2) = fun p => (f p) ^ 2 + ε ^ 2 := funext hr_sq
    rw [hfun_sq] at hlsi
    have hpt_grad : ∀ p, (rx p) ^ 2 + (ry p) ^ 2 ≤ (hf.fx p) ^ 2 + (hf.fy p) ^ 2 := by
      intro p
      have hle1 : (f p / r p) ^ 2 ≤ 1 := by
        simpa only [one_pow] using sq_le_sq_of_abs_le (hfrac_le p)
      have h1 : (rx p) ^ 2 ≤ (hf.fx p) ^ 2 := by
        dsimp only [rx]
        rw [mul_div_right_comm, mul_pow]
        nlinarith [sq_nonneg (hf.fx p)]
      have h2 : (ry p) ^ 2 ≤ (hf.fy p) ^ 2 := by
        dsimp only [ry]
        rw [mul_div_right_comm, mul_pow]
        nlinarith [sq_nonneg (hf.fy p)]
      linarith
    have hint_r : Integrable (fun p => (rx p) ^ 2 + (ry p) ^ 2) (saddleMeasure β) :=
      (integrable_const (2 * hf.M1 ^ 2)).mono'
        ((hr_c2.hfx_cont.pow 2).add (hr_c2.hfy_cont.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          linarith [hpt_grad p, hfx2_bd p, hfy2_bd p])
    have hint_f : Integrable (fun p => (hf.fx p) ^ 2 + (hf.fy p) ^ 2) (saddleMeasure β) :=
      (integrable_const (2 * hf.M1 ^ 2)).mono'
        ((hf.hfx_cont.pow 2).add (hf.hfy_cont.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          linarith [hfx2_bd p, hfy2_bd p])
    have hmono := integral_mono hint_r hint_f hpt_grad
    have hcoeff_pos : 0 < 2 / twoScaleEffLSIConst 1 β 2 2 :=
      div_pos two_pos (twoScaleEffLSIConst_pos zero_lt_one hβ two_pos (by norm_num))
    exact hlsi.trans (mul_le_mul_of_nonneg_left hmono hcoeff_pos.le)
  -- Pass `ε = 1 / (n + 1) → 0⁺` via DCT.
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.mpr (by positivity)
  have hε_lim : Tendsto ε atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlog_bd : ∃ M_log : ℝ, 0 ≤ M_log ∧ ∀ u : ℝ, 0 ≤ u → u ≤ hf.M0 ^ 2 + 1 →
      |u * Real.log u| ≤ M_log := by
    obtain ⟨M_log, hM_log⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := hf.M0 ^ 2 + 1)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    exact ⟨max M_log 0, le_max_right _ _, fun u hu1 hu2 =>
      (hM_log u ⟨hu1, hu2⟩).trans (le_max_left _ _)⟩
  obtain ⟨M_log, _, hM_log⟩ := hlog_bd
  have h1_lim : Tendsto
      (fun n => ∫ p, ((f p) ^ 2 + (ε n) ^ 2) * Real.log ((f p) ^ 2 + (ε n) ^ 2) ∂(saddleMeasure β))
      atTop (nhds (∫ p, (f p) ^ 2 * Real.log ((f p) ^ 2) ∂(saddleMeasure β))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M_log)
      (fun n => (Real.continuous_mul_log.comp ((hf.hcont.pow 2).add continuous_const)).aestronglyMeasurable)
      (integrable_const M_log)
      (fun n => Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        have hε_le : (ε n) ^ 2 ≤ 1 := by
          have h1 : ε n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          nlinarith [hε_pos n]
        exact hM_log _ (by positivity) (by linarith [hsq_bd p]))
      (Eventually.of_forall fun p => by
        have harg : Tendsto (fun n => (f p) ^ 2 + (ε n) ^ 2) atTop (nhds ((f p) ^ 2)) := by
          simpa using tendsto_const_nhds.add (hε_lim.pow 2)
        exact (Real.continuous_mul_log.tendsto ((f p) ^ 2)).comp harg)
  have h2_lim : Tendsto (fun n => ∫ p, ((f p) ^ 2 + (ε n) ^ 2) ∂(saddleMeasure β))
      atTop (nhds (∫ p, (f p) ^ 2 ∂(saddleMeasure β))) := by
    have hrew : ∀ n, ∫ p, ((f p) ^ 2 + (ε n) ^ 2) ∂(saddleMeasure β) =
        (∫ p, (f p) ^ 2 ∂(saddleMeasure β)) + (ε n) ^ 2 := by
      intro n
      have hint_f2 : Integrable (fun p => (f p) ^ 2) (saddleMeasure β) :=
        (integrable_const (hf.M0 ^ 2)).mono' (hf.hcont.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_bd p)
      rw [integral_add hint_f2 (integrable_const _), integral_const, probReal_univ, one_smul]
    simp_rw [hrew]
    simpa using tendsto_const_nhds.add (hε_lim.pow 2)
  have hent_lim : Tendsto (fun n => relEntropy (saddleMeasure β) (fun p => (f p) ^ 2 + (ε n) ^ 2))
      atTop (nhds (relEntropy (saddleMeasure β) (fun p => (f p) ^ 2))) :=
    h1_lim.sub ((Real.continuous_mul_log.tendsto _).comp h2_lim)
  exact le_of_tendsto hent_lim (Eventually.of_forall fun n => hstep (ε n) (hε_pos n))

/-! ## Section 4: Explicit Non-Vacuity Witnesses (`N = 2, β = 10`) & Dual Super-Filter Honesty Lemma -/

/-- Abelian `U(1)` (`S¹`, `N = 1`) single-link conditional cell action coupled to `k` fixed coarse
    staple phases `α : Fin k → ℝ` with orientations `σ : Fin k → Bool`:
    `S_U1(θ) = β ∑_j (1 - cos((± θ) + α_j))`. -/
def u1CellCondAction {k : ℕ} (β : ℝ) (α : Fin k → ℝ) (σ : Fin k → Bool) (θ : ℝ) : ℝ :=
  β * ∑ j : Fin k, (1 - Real.cos ((if σ j then θ else -θ) + α j))

/-- Exact second derivative of the abelian `U(1)` conditional cell action in the fluctuation angle `θ`. -/
def u1CellCondHessian {k : ℕ} (β : ℝ) (α : Fin k → ℝ) (σ : Fin k → Bool) (θ : ℝ) : ℝ :=
  deriv (deriv (u1CellCondAction β α σ)) θ

lemma u1CellCondHessian_eq_sum {k : ℕ} (β : ℝ) (α : Fin k → ℝ) (σ : Fin k → Bool) (θ : ℝ) :
    u1CellCondHessian β α σ θ =
      β * ∑ j : Fin k, Real.cos ((if σ j then θ else -θ) + α j) := by
  let g1 : ℝ → ℝ := fun t =>
    β * ∑ j : Fin k, (if σ j then (1 : ℝ) else -1) * Real.sin ((if σ j then t else -t) + α j)
  have h1 : ∀ t : ℝ, HasDerivAt (u1CellCondAction β α σ) (g1 t) t := by
    intro t
    unfold u1CellCondAction
    refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul β
    cases hσ : σ j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have harg : HasDerivAt (fun s : ℝ => -s + α j) (-1) t := (hasDerivAt_id t).neg.add_const (α j)
      exact (harg.cos.const_sub 1).congr_deriv (by ring)
    · simp only [↓reduceIte]
      have harg : HasDerivAt (fun s : ℝ => s + α j) 1 t := (hasDerivAt_id t).add_const (α j)
      exact (harg.cos.const_sub 1).congr_deriv (by ring)
  have hderiv_eq : deriv (u1CellCondAction β α σ) = g1 := funext fun t => (h1 t).deriv
  have h2 : HasDerivAt g1 (β * ∑ j : Fin k, Real.cos ((if σ j then θ else -θ) + α j)) θ := by
    refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul β
    cases hσ : σ j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have harg : HasDerivAt (fun s : ℝ => -s + α j) (-1) θ := (hasDerivAt_id θ).neg.add_const (α j)
      exact (harg.sin.const_mul (-1 : ℝ)).congr_deriv (by ring)
    · simp only [↓reduceIte]
      have harg : HasDerivAt (fun s : ℝ => s + α j) 1 θ := (hasDerivAt_id θ).add_const (α j)
      exact (harg.sin.const_mul (1 : ℝ)).congr_deriv (by ring)
  unfold u1CellCondHessian
  rw [hderiv_eq]
  exact h2.deriv

/-- **Dual Super-Filter Honesty Lemma (Abelian `U(1)` / `S¹` Equivalence)**:
    In abelian `U(1)` (`S¹`, where the intrinsic Ricci curvature vanishes: `Ric_{U(1)} = 0` because
    the Lie algebra is commutative), the conditional fluctuation Hessian on a `k`-staple cell
    satisfies the **identical linear `O(β)` small-field positivity** as `SU(N)` in Part 2:
    1. On the small-field neighborhood `cos((± θ) + α_j) ≥ 1 / 2` (equivalently `|φ_j| ≤ π / 3`):
       `0 + u1CellCondHessian β α σ θ ≥ (k / 2) * β` (growing linearly to `+∞` as `β → ∞`).
    2. At a coarse `π`-flux background `(± θ) + α_j = π`:
       `u1CellCondHessian β α σ θ = -k * β < 0` for all `k ≥ 1, β > 0`.
    Consequently, small-field fluctuation curvature positivity `γ_fluct ~ β` alone does NOT
    distinguish 4D `SU(N)` from 4D `U(1)` (massless photon at large `β`) or 5D `SU(N)` (massless
    deconfined phase at large `β`); both super-filters require genuine control of the coarse
    marginal `γ_coarse` and large-field / topological sectors. -/
theorem u1_small_field_fluctuation_superfilter_honesty {k : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    (∀ (α : Fin k → ℝ) (σ : Fin k → Bool) (θ : ℝ),
      (∀ j : Fin k, (1 / 2 : ℝ) ≤ Real.cos ((if σ j then θ else -θ) + α j)) →
      ((k : ℝ) / 2) * β ≤ 0 + u1CellCondHessian β α σ θ) ∧
    (∀ (α : Fin k → ℝ) (σ : Fin k → Bool) (θ : ℝ),
      (∀ j : Fin k, (if σ j then θ else -θ) + α j = Real.pi) →
      u1CellCondHessian β α σ θ = -(k : ℝ) * β) := by
  constructor
  · intro α σ θ hsmall
    rw [zero_add, u1CellCondHessian_eq_sum]
    have hsum : ∑ _j : Fin k, (1 / 2 : ℝ) ≤
        ∑ j : Fin k, Real.cos ((if σ j then θ else -θ) + α j) :=
      Finset.sum_le_sum fun j _ => hsmall j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hβ
    linarith
  · intro α σ θ hpi
    rw [u1CellCondHessian_eq_sum]
    have hsum : ∑ j : Fin k, Real.cos ((if σ j then θ else -θ) + α j) = -(k : ℝ) := by
      have hterm : ∀ j : Fin k, Real.cos ((if σ j then θ else -θ) + α j) = -1 := fun j => by
        rw [hpi j, Real.cos_pi]
      simp_rw [hterm]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    ring

/-- Concrete `2 × 2` symmetric box matching `SingleScaleBaseline.box22`. -/
def box22 : SymmetricBox := ⟨2, 2, by omega, by omega⟩

/-- **Simultaneous Concrete Non-Vacuity Witness at `N = 2, β = 10`**:
    Instantiates Parts 1, 2, 3, the abelian `U(1)` honesty lemma, and the frozen `YM-W820`
    single-scale ceiling simultaneously at the concrete weak-coupling point `(N = 2, β = 10)`:
    1. **Part 1 constant**: `twoScaleEffLSIConst 1 10 2 2 = 10 / 21 > 0`.
    2. **Part 2 small-field `SU(2)` cell (`V = S₁ = S₂ = 1`)**:
       `Ric_{SU(2)} + Hess_V(S_cond) ≥ 3 g₁(X)` (6× the Haar Ricci curvature `1/2`), while at
       coarse `π`-flux (`S₁ = S₂ = -I ∈ SU(2)`), `Ric_{SU(2)} + Hess_V(S_cond) = -(9 / 2) g₁(X) < 0`
       for every `X ∈ su(2)` with `g₁(X) = 1`.
    3. **Part 3 `π`-flux saddle bypass at `β = 10`**:
       Single-scale Hessian at `(π, 0)` along `(1, 0)` equals `-9 < 0`, while global two-scale LSI
       holds for EVERY bounded `C²` observable `f : ℝ × ℝ → ℝ` with exact constant `10 / 21 > 0`.
    4. **Frozen `YM-W820` comparison at `N = 2, β = 10`**:
       On `box22`, periodic 4D single-scale Bakry–Émery strictly fails at `β = 10`.
    5. **Abelian `U(1)` super-filter witness at `k = 2, β = 10`**:
       Small-field `U(1)` cell curvature is `≥ 10` (and equals `20` at `θ = α = 0`), while `π`-flux
       yields `-20 < 0`. -/
theorem witness_N2_beta10_simultaneous :
    (twoScaleEffLSIConst 1 10 2 2 = 10 / 21 ∧ (0 : ℝ) < twoScaleEffLSIConst 1 10 2 2) ∧
    (∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : LoopEquations.IsInsuN X),
      3 * g1NormSq X ≤
        ((2 : ℝ) / 4) * g1NormSq X +
          cellCondHessian 10 (twoPlaqStaples (1 : SUN 2) (1 : SUN 2)) twoPlaqOrient 1 X hX) ∧
    (∃ (S_pi : SUN 2) (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : LoopEquations.IsInsuN X),
      g1NormSq X = 1 ∧
      ((2 : ℝ) / 4) * g1NormSq X +
        cellCondHessian 10 (twoPlaqStaples S_pi S_pi) twoPlaqOrient 1 X hX = -(9 / 2 : ℝ)) ∧
    (saddleHessQuad 10 (Real.pi, 0) (1, 0) = -9 ∧
      ∀ (f : ℝ × ℝ → ℝ) (hf : IsBoundedC2_2D f),
        relEntropy (saddleMeasure 10) (fun p => (f p) ^ 2) ≤
          (2 / (10 / 21 : ℝ)) *
            ∫ p, ((hf.fx p) ^ 2 + (hf.fy p) ^ 2) ∂(saddleMeasure 10)) ∧
    (∃ (U_per : V3.PerConfigV3 2 box22)
        (X_per : V3.PerLinkV3 box22 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, U_per (x, 0) = 1) ∧ (∀ x, X_per (x, 0) = 0) ∧
      (∀ x, UniversalSingleScalePiFluxCeiling.perCovDiv U_per X_per x = 0) ∧
      ((2 : ℝ) / 4) * (∑ l : V3.PerLinkV3 box22, g1NormSq (X_per l)) +
        UniversalSingleScalePiFluxCeiling.perWilsonActionHessian 10 box22 U_per X_per < 0) ∧
    (10 ≤ u1CellCondHessian (k := 2) 10 (fun _ => 0) twoPlaqOrient 0 ∧
      u1CellCondHessian (k := 2) 10 (fun _ => Real.pi) twoPlaqOrient 0 = -20) := by
  have h1_eq : twoScaleEffLSIConst 1 10 2 2 = 10 / 21 := by
    rw [saddle_eff_lsi_const_eq (by norm_num : (0 : ℝ) < 10)]
    norm_num
  have h2_sf : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : LoopEquations.IsInsuN X),
      3 * g1NormSq X ≤
        ((2 : ℝ) / 4) * g1NormSq X +
          cellCondHessian 10 (twoPlaqStaples (1 : SUN 2) (1 : SUN 2)) twoPlaqOrient 1 X hX := by
    intro X hX
    have h0 : Real.sqrt (frobNormSq ((1 : SUN 2).1 - 1)) ≤ 1 / 2 := by
      have hsub : (1 : SUN 2).1 - 1 = 0 := sub_self _
      rw [hsub, frobNormSq_zero, Real.sqrt_zero]
      norm_num
    have h := twoPlaqCell_small_field_positivity (N := 2) (by omega) (by norm_num : (0 : ℝ) ≤ 10)
      (1 : SUN 2) 1 1 (by simpa using h0) (by simpa using h0) X hX
    norm_num at h ⊢
    linarith
  have h2_pi : ∃ (S_pi : SUN 2) (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : LoopEquations.IsInsuN X),
      g1NormSq X = 1 ∧
      ((2 : ℝ) / 4) * g1NormSq X +
        cellCondHessian 10 (twoPlaqStaples S_pi S_pi) twoPlaqOrient 1 X hX = -(9 / 2 : ℝ) := by
    have hEven2 : Even (2 : ℕ) := ⟨1, rfl⟩
    let a01 : GellMannIndex 2 := Sum.inl ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    refine ⟨negOneSUN hEven2, gellMann 2 a01, gellMann_isInsuN 2 a01,
      g1NormSq_gellMann 2 a01, ?_⟩
    have h := (twoPlaqCell_piFlux_negative_hessian_even (N := 2) le_rfl hEven2 10
      1 (negOneSUN hEven2) (negOneSUN hEven2) (one_mul _) (by simp)
      (gellMann 2 a01) (gellMann_isInsuN 2 a01)).2
    rw [g1NormSq_gellMann 2 a01] at h ⊢
    norm_num at h ⊢
    exact h
  have h3_sad : saddleHessQuad 10 (Real.pi, 0) (1, 0) = -9 ∧
      ∀ (f : ℝ × ℝ → ℝ) (hf : IsBoundedC2_2D f),
        relEntropy (saddleMeasure 10) (fun p => (f p) ^ 2) ≤
          (2 / (10 / 21 : ℝ)) *
            ∫ p, ((hf.fx p) ^ 2 + (hf.fy p) ^ 2) ∂(saddleMeasure 10) := by
    refine ⟨?_, fun f hf => ?_⟩
    · rw [(saddle_single_scale_be_fails 10).1]; norm_num
    · have h := saddle_two_scale_global_lsi (by norm_num : (0 : ℝ) < 10) hf
      have hc : (10 : ℝ) / (1 + 2 * 10) = 10 / 21 := by norm_num
      rwa [hc] at h
  have h4_820_aux : ∀ Λ : SymmetricBox,
      ∃ (U_per : V3.PerConfigV3 2 Λ)
        (X_per : V3.PerLinkV3 Λ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, U_per (x, 0) = 1) ∧ (∀ x, X_per (x, 0) = 0) ∧
      (∀ x, UniversalSingleScalePiFluxCeiling.perCovDiv U_per X_per x = 0) ∧
      ((2 : ℝ) / 4) * (∑ l : V3.PerLinkV3 Λ, g1NormSq (X_per l)) +
        UniversalSingleScalePiFluxCeiling.perWilsonActionHessian 10 Λ U_per X_per < 0 := by
    intro Λ
    have h820 := UniversalSingleScalePiFluxCeiling.universal_single_scale_pi_flux_ceiling
    obtain ⟨U_per, X_per, hU0, _, hX0, hdiv, _, _, hbrk⟩ := h820.2.2.1 2 le_rfl Λ 10
    have hgt : ((2 : ℕ) : ℝ) ^ 2 / 32 < (10 : ℝ) := by norm_num
    have hneg := hbrk hgt
    have hc2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hc2] at hneg
    exact ⟨U_per, X_per, hU0, hX0, hdiv, hneg⟩
  have h4_820 := h4_820_aux box22
  have h5_u1 : 10 ≤ u1CellCondHessian (k := 2) 10 (fun _ => 0) twoPlaqOrient 0 ∧
      u1CellCondHessian (k := 2) 10 (fun _ => Real.pi) twoPlaqOrient 0 = -20 := by
    have ⟨hu1, hu2⟩ := u1_small_field_fluctuation_superfilter_honesty (k := 2) (β := 10) (by norm_num)
    refine ⟨?_, ?_⟩
    · have h := hu1 (fun _ => 0) twoPlaqOrient 0 (fun j => by
        fin_cases j <;> (simp [twoPlaqOrient]; norm_num))
      norm_num at h
      exact h
    · have h := hu2 (fun _ => Real.pi) twoPlaqOrient 0 (fun j => by
        fin_cases j <;> simp [twoPlaqOrient])
      norm_num at h
      exact h
  exact ⟨⟨h1_eq, by rw [h1_eq]; norm_num⟩, h2_sf, h2_pi, h3_sad, h4_820, h5_u1⟩

/-! ## Section 5: Master Statement & Theorem -/

/-- Master statement bundling Track A (`[Two-Scale Step]`):
    1. Abstract two-scale conditional LSI decomposition (entropy chain rule + effective constant).
    2. Large-`β` small-field conditional fluctuation curvature positivity on a decimated `SU(N)` cell
       and explicit `π`-flux negativity (`-(β / N)` for `k = 2`).
    3. Explicit `π`-flux saddle bypass model (`H_β(x, y) = x²/2 + β(y - cos x)²/2`): single-scale
       Bakry–Émery fails for all `β > 1` while two-scale conditional LSI succeeds for all `β > 0`.
    4. Dual super-filter honesty (identical `O(β)` small-field growth in abelian `U(1)`) and
       simultaneous concrete `(N = 2, β = 10)` non-vacuity witness. -/
def Stmt_TwoScaleConditionalLSIStep : Prop :=
  -- (1) Abstract two-scale LSI positivity & exact product specialization.
  (∀ γ_coarse γ_fluct C_X C_Y : ℝ,
    0 < γ_coarse → 0 < γ_fluct → 0 < C_X → 0 ≤ C_Y →
    0 < twoScaleEffLSIConst γ_coarse γ_fluct C_X C_Y ∧
    twoScaleEffLSIConst γ_coarse γ_fluct 1 0 = min γ_fluct γ_coarse) ∧
  -- (2) Large-`β` small-field conditional fluctuation curvature positivity on decimated `SU(N)` cell
  --     and exact `-(β / N)` negativity at `π`-flux for all `N ≥ 2`.
  (∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ), 0 ≤ β →
    (∀ (V S₁ S₂ : SUN N),
      Real.sqrt (frobNormSq ((V * S₁).1 - 1)) ≤ 1 / 2 →
      Real.sqrt (frobNormSq ((V⁻¹ * S₂).1 - 1)) ≤ 1 / 2 →
      ∀ (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X),
        ((N : ℝ) / 4 + (1 / 2 : ℝ) * (β / (N : ℝ))) * g1NormSq X ≤
          ((N : ℝ) / 4) * g1NormSq X +
            cellCondHessian β (twoPlaqStaples S₁ S₂) twoPlaqOrient V X hX) ∧
    (∃ (Z : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X),
      g1NormSq X = 1 ∧
      cellCondHessian β (twoPlaqStaples Z Z) twoPlaqOrient 1 X hX = -(β / (N : ℝ)) ∧
      ((N : ℝ) / 4) * g1NormSq X +
        cellCondHessian β (twoPlaqStaples Z Z) twoPlaqOrient 1 X hX = (N : ℝ) / 4 - β / (N : ℝ))) ∧
  -- (3) Explicit `π`-flux saddle bypass model: single-scale BE fails (`β > 1`), two-scale LSI succeeds (`β > 0`).
  (∀ β : ℝ, 0 < β →
    saddleHessQuad β (Real.pi, 0) (1, 0) = 1 - β ∧
    (1 < β → saddleHessQuad β (Real.pi, 0) (1, 0) < 0) ∧
    (∀ (f : ℝ × ℝ → ℝ) (hf : IsBoundedC2_2D f),
      relEntropy (saddleMeasure β) (fun p => (f p) ^ 2) ≤
        (2 / (β / (1 + 2 * β))) *
          ∫ p, ((hf.fx p) ^ 2 + (hf.fy p) ^ 2) ∂(saddleMeasure β))) ∧
  -- (4) Abelian `U(1)` super-filter honesty lemma & simultaneous `(N = 2, β = 10)` non-vacuity witness.
  (∀ (k : ℕ) (β : ℝ), 0 ≤ β →
    (∀ (α : Fin k → ℝ) (σ : Fin k → Bool) (θ : ℝ),
      (∀ j : Fin k, (1 / 2 : ℝ) ≤ Real.cos ((if σ j then θ else -θ) + α j)) →
      ((k : ℝ) / 2) * β ≤ 0 + u1CellCondHessian β α σ θ) ∧
    (∀ (α : Fin k → ℝ) (σ : Fin k → Bool) (θ : ℝ),
      (∀ j : Fin k, (if σ j then θ else -θ) + α j = Real.pi) →
      u1CellCondHessian β α σ θ = -(k : ℝ) * β)) ∧
  (twoScaleEffLSIConst 1 10 2 2 = 10 / 21 ∧
    saddleHessQuad 10 (Real.pi, 0) (1, 0) = -9 ∧
    10 ≤ u1CellCondHessian (k := 2) 10 (fun _ => 0) twoPlaqOrient 0)

theorem two_scale_conditional_lsi_step : Stmt_TwoScaleConditionalLSIStep := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro γc γf CX CY hγc hγf hCX hCY
    exact ⟨twoScaleEffLSIConst_pos hγc hγf hCX hCY, twoScaleEffLSIConst_product γc γf⟩
  · intro N hN β hβ
    refine ⟨fun V S₁ S₂ h1 h2 X hX =>
      twoPlaqCell_small_field_positivity (by omega) hβ V S₁ S₂ h1 h2 X hX, ?_⟩
    have hpi := twoPlaqCell_piFlux_negative_hessian_allN hN β
    exact ⟨piFluxSUN hN, gellMann N (Sum.inl ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩),
      gellMann_isInsuN N (Sum.inl ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩), hpi⟩
  · intro β hβ
    have hfail := saddle_single_scale_be_fails β
    exact ⟨hfail.1, hfail.2.2, fun f hf => saddle_two_scale_global_lsi hβ hf⟩
  · intro k β hβ
    exact u1_small_field_fluctuation_superfilter_honesty hβ
  · have hw := witness_N2_beta10_simultaneous
    exact ⟨hw.1.1, hw.2.2.2.1.1, hw.2.2.2.2.2.1⟩

end YangMillsMassGap.Research.TwoScaleConditionalLSIStep
