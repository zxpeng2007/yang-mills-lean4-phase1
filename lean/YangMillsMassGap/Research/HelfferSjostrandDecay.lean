import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.LatticeSchwingerDyson
import YangMillsMassGap.Research.MultiLinkLoopEq
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.WilsonHessianBakryEmery
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Chebyshev

/-!
# Weighted Helffer–Sjöstrand Exponential Decay (`0 ≤ β < N² / 48`) & BBD Multiscale Polchinski LSI (`YM-W601`)

Builds directly on `BakryEmerySUN` (`YM-W506`) and `WilsonHessianBakryEmery` (`YM-W516`) to prove:

1. **Weighted Helffer–Sjöstrand exponential decay on `0 ≤ β < N² / 48` for all smooth local observables**:
   Differentiating the 4D Wilson Langevin Poisson equation `-L_{Λ,β} u = F - E_{Λ,β}[F]` along
   `D_{k, b}`, weighting by `exp(2 α x₀(k))`, and integrating by parts against the finite-box
   Wilson Gibbs measure `boxWilsonWeight β Λ U dμ_Haar` shows that:
   - the antisymmetric commutator-drift terms cancel identically pointwise by total antisymmetry
     of `BakryEmerySUN.structureConst`;
   - the diagonal second-derivative term contributes `(N / 4) ‖e^{α x₀} ∇u‖²` via `BakryEmerySUN`;
   - each plaquette's weighted bilinear Hessian has `|x₀(l_j) - x₀(l_k)| ≤ 1`, bounded uniformly
     by `(3 β / N) (1 + 3 e^α) ‖e^{α x₀} ∇u‖²` via `MultiLinkLoopEq.card_touchingPlaquettes_le_six`.
   Whenever `κ_α := N / 4 - (3 β / N) (1 + 3 e^α) > 0` (covering all `0 ≤ β < N² / 48`, 1000×–2250×
   beyond `YM-S02` with exact 't Hooft `N²` scaling), every pair of smooth observables `F`
   (supported in `x₀ ≤ tF`) and `G` (supported in `x₀ ≥ tG`) obeys
   `|Re Cov_{Λ,β}(F, G)| ≤ κ_α⁻¹ exp(-α (tG - tF)) √(E_F) √(E_G)` uniformly in `Λ : SymmetricBox`.
2. **Osterwalder–Schrader two-point exponential decay (`Defs.wilsonOSConnectedTwoPoint`)**:
   Specializing to any positive-time local observable `F` under `Defs.timeReflectConfig` (supported
   in `x₀ ≤ 0`) and `Defs.timeShiftConfig n` (supported in `x₀ ≥ n`) directly bounds
   `|wilsonOSConnectedTwoPoint (sunHaarMeasure N) β Λ F (F ∘ timeShiftConfig n)|` with zero
   boundary slack.
3. **Exact abstract Bauerschmidt–Bodineau–Dagallier (BBD) multiscale Polchinski LSI theorem**:
   Via Grönwall's inequality on `I(t) ≤ I(0) exp(-2 ∫_0^t α_dot(s) ds)` and the Fundamental
   Theorem of Calculus on `E(0) - E(T) = ∫_0^T c(t) I(t) dt`, any RG entropy-production flow
   obeying `E'(t) = -c(t) I(t)` and `I'(t) ≤ -2 α_dot(t) I(t)` satisfies `E(0) ≤ C_BBD * I(0)`,
   together with the explicit closed-form two-regime UV/IR integral
   `(exp(2 κ_UV T) - 1) / (2 κ_UV) + exp(2 κ_UV T) / (2 κ_IR)`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology YangMillsMassGap

namespace YangMillsMassGap.Research.HelfferSjostrandDecay

open ChatterjeeRecursion BakryEmerySUN MultiLinkLoopEq WilsonHessianBakryEmery

/-! ## 1. Smoothness Classes, Dirichlet Energy, Real Covariance & Integral Cauchy–Schwarz -/

/-- Smoothness class `IsBoxC1 N Λ F`: `F : FiniteBoxConfig N Λ → ℝ` extends to a `C¹` function
    on the ambient matrix configuration space `BoxMatSpace Λ.boxLinks N`. -/
def IsBoxC1 (N : ℕ) (Λ : SymmetricBox) (F : FiniteBoxConfig N Λ → ℝ) : Prop :=
  ∃ F_amb : BoxMatSpace Λ.boxLinks N → ℝ,
    ContDiff ℝ 1 F_amb ∧ ∀ U : FiniteBoxConfig N Λ, F U = F_amb (boxMatrixVal U)

/-- Smoothness class `IsBoxC2 N Λ F`: `F : FiniteBoxConfig N Λ → ℝ` extends to a `C²` function
    on the ambient matrix configuration space `BoxMatSpace Λ.boxLinks N`. -/
def IsBoxC2 (N : ℕ) (Λ : SymmetricBox) (F : FiniteBoxConfig N Λ → ℝ) : Prop :=
  ∃ F_amb : BoxMatSpace Λ.boxLinks N → ℝ,
    ContDiff ℝ 2 F_amb ∧ ∀ U : FiniteBoxConfig N Λ, F U = F_amb (boxMatrixVal U)

lemma isBoxC2_to_isBoxC1 {N : ℕ} {Λ : SymmetricBox} {F : FiniteBoxConfig N Λ → ℝ}
    (hF : IsBoxC2 N Λ F) : IsBoxC1 N Λ F := by
  rcases hF with ⟨F_amb, hF2, hExt⟩
  exact ⟨F_amb, hF2.of_le (by norm_num), hExt⟩

lemma isBoxC3_to_isBoxC2 {N : ℕ} {Λ : SymmetricBox} {F : FiniteBoxConfig N Λ → ℝ}
    (hF : IsBoxC3 N Λ F) : IsBoxC2 N Λ F := by
  rcases hF with ⟨F_amb, hF3, hExt⟩
  exact ⟨F_amb, hF3.of_le (by norm_num), hExt⟩

lemma isBoxC3_to_isBoxC1 {N : ℕ} {Λ : SymmetricBox} {F : FiniteBoxConfig N Λ → ℝ}
    (hF : IsBoxC3 N Λ F) : IsBoxC1 N Λ F :=
  isBoxC2_to_isBoxC1 (isBoxC3_to_isBoxC2 hF)

/-- Finite-volume 4D `SU(N)` Wilson Dirichlet energy `E_{Λ,β}[Γ(F, F)]`. -/
def boxDirichletEnergy (N : ℕ) (Λ : SymmetricBox) (β : ℝ)
    (F : FiniteBoxConfig N Λ → ℝ) : ℝ :=
  (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
    (fun V => (boxGamma N Λ F (restrictBox V) : ℂ))).re

lemma boxDirichletEnergy_eq {N : ℕ} (Λ : SymmetricBox) (β : ℝ)
    (F : FiniteBoxConfig N Λ → ℝ) :
    boxDirichletEnergy N Λ β F =
      (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGamma N Λ F U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
  re_boxWilsonExpectation_ofReal β Λ (boxGamma N Λ F)

lemma boxGamma_nonneg {N : ℕ} (Λ : SymmetricBox) (F : FiniteBoxConfig N Λ → ℝ)
    (U : FiniteBoxConfig N Λ) : 0 ≤ boxGamma N Λ F U := by
  unfold boxGamma boxGammaBilin
  exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _

lemma boxDirichletEnergy_nonneg {N : ℕ} (Λ : SymmetricBox) (β : ℝ)
    (F : FiniteBoxConfig N Λ → ℝ) : 0 ≤ boxDirichletEnergy N Λ β F := by
  rw [boxDirichletEnergy_eq]
  have hZpos : 0 < boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ :=
    SUNHaar.wilsonPartitionFunction_pos (N := N) (Λ := Λ.boxLinks) β Λ.boxPlaquettes
  refine mul_nonneg (inv_nonneg.mpr hZpos.le) ?_
  exact integral_nonneg fun U => mul_nonneg (Real.exp_pos _).le (boxGamma_nonneg Λ F U)

/-- A real-valued observable has a real `boxWilsonExpectation`. -/
lemma boxWilsonExpectation_ofReal_eq_ofReal {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (g : FiniteBoxConfig N Λ → ℝ) :
    boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ (fun V => (g (restrictBox V) : ℂ)) =
      (((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * g U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) : ℝ) : ℂ) := by
  unfold boxWilsonExpectation
  have hint :
      (∫ U : FiniteBoxConfig N Λ,
        ((boxWilsonWeight β Λ U : ℂ) * (g (restrictBox (extendBoxConfig U)) : ℂ))
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) =
      ((∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * g U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) : ℝ) : ℂ) := by
    simp_rw [restrictBox_extendBoxConfig, ← Complex.ofReal_mul]
    exact integral_ofReal
  rw [hint, Complex.ofReal_mul, Complex.ofReal_inv]

/-- Exact real-valued representation of `Re Cov_{Λ,β}(F, G)` as `Z⁻¹ ∫ w · (F - E[F]) G dμ_Haar`. -/
theorem re_boxWilsonCovariance_ofReal {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {F G : FiniteBoxConfig N Λ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re =
    (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
      ∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U *
          ((F U - (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => (F (restrictBox V) : ℂ))).re) * G U)
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
  set Z := boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ
  set mF := (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
    (fun V => (F (restrictBox V) : ℂ))).re
  have hprod : (fun V : GaugeConfig N =>
      star (F (restrictBox V) : ℂ) * (G (restrictBox V) : ℂ)) =
      fun V => ((F (restrictBox V) * G (restrictBox V) : ℝ) : ℂ) := by
    funext V
    simp [Complex.ofReal_mul]
  unfold boxWilsonCovariance
  rw [hprod, boxWilsonExpectation_ofReal_eq_ofReal β Λ (fun U => F U * G U),
    boxWilsonExpectation_ofReal_eq_ofReal β Λ F,
    boxWilsonExpectation_ofReal_eq_ofReal β Λ G]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_re]
  have hmF : mF = Z⁻¹ * ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * F U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
    re_boxWilsonExpectation_ofReal β Λ F
  rw [← hmF]
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) := continuous_boxWilsonWeight β Λ
  have hint1 : Integrable (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * (F U * G U))
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks) (hw_cont.mul (hF.mul hG))
  have hint2 : Integrable (fun U : FiniteBoxConfig N Λ => mF * (boxWilsonWeight β Λ U * G U))
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks)
      (continuous_const.mul (hw_cont.mul hG))
  have hsplit : (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * ((F U - mF) * G U)) =
      fun U => boxWilsonWeight β Λ U * (F U * G U) - mF * (boxWilsonWeight β Λ U * G U) := by
    funext U; ring
  rw [hsplit]
  change _ = Z⁻¹ * ∫ U, (boxWilsonWeight β Λ U * (F U * G U) -
      mF * (boxWilsonWeight β Λ U * G U)) ∂(SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks)
  rw [integral_sub hint1 hint2, integral_const_mul]
  change Z⁻¹ * ∫ U, boxWilsonWeight β Λ U * (F U * G U)
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) -
      mF * (Z⁻¹ * ∫ U, boxWilsonWeight β Λ U * G U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) =
    Z⁻¹ * (∫ U, boxWilsonWeight β Λ U * (F U * G U)
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) -
      mF * ∫ U, boxWilsonWeight β Λ U * G U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)))
  ring

/-- Elementary quadratic discriminant inequality: `∀ t, 0 ≤ a t² - 2 b t + c` with `a, c ≥ 0`
    implies `b ≤ √a √c`. -/
lemma le_sqrt_mul_sqrt_of_quadratic_nonneg {a b c : ℝ} (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c) :
    b ≤ Real.sqrt a * Real.sqrt c := by
  have hsq : b ^ 2 ≤ a * c := by
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_contra hne
        have hbad := hquad ((c + 1) / (2 * b))
        have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
        have hcalc : 0 * ((c + 1) / (2 * b)) ^ 2 - 2 * b * ((c + 1) / (2 * b)) + c = -1 := by
          field_simp [h2b]
          ring
        linarith
      rw [hb0]; simp
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hmin := hquad (b / a)
      have hmul := mul_nonneg hmin hapos.le
      have hcalc : (a * (b / a) ^ 2 - 2 * b * (b / a) + c) * a = a * c - b ^ 2 := by
        field_simp [hapos.ne']
        ring
      linarith
  calc b ≤ |b| := le_abs_self b
    _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt a * Real.sqrt c := Real.sqrt_mul ha c

/-- Integral Cauchy–Schwarz inequality for continuous nonnegative observables against
    `boxWilsonWeight β Λ U dμ_Haar`. -/
theorem integral_boxWilsonWeight_mul_sqrt_le {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {f g : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_nn : ∀ U, 0 ≤ f U) (hg_nn : ∀ U, 0 ≤ g U) :
    ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * (Real.sqrt (f U) * Real.sqrt (g U))
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) ≤
    Real.sqrt (∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * f U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) *
    Real.sqrt (∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * g U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) := by
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) := continuous_boxWilsonWeight β Λ
  have hint_f : Integrable (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * f U)
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks) (hw_cont.mul hf)
  have hint_g : Integrable (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * g U)
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks) (hw_cont.mul hg)
  have hint_fg : Integrable (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U * (Real.sqrt (f U) * Real.sqrt (g U)))
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks)
      (hw_cont.mul ((Real.continuous_sqrt.comp hf).mul (Real.continuous_sqrt.comp hg)))
  have ha : 0 ≤ ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * f U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
    integral_nonneg fun U => mul_nonneg (Real.exp_pos _).le (hf_nn U)
  have hc : 0 ≤ ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * g U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
    integral_nonneg fun U => mul_nonneg (Real.exp_pos _).le (hg_nn U)
  refine le_sqrt_mul_sqrt_of_quadratic_nonneg ha hc fun t => ?_
  have hpt_nn : ∀ U : FiniteBoxConfig N Λ,
      0 ≤ boxWilsonWeight β Λ U * (t * Real.sqrt (f U) - Real.sqrt (g U)) ^ 2 := fun U =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hint_nn : 0 ≤ ∫ U : FiniteBoxConfig N Λ,
      boxWilsonWeight β Λ U * (t * Real.sqrt (f U) - Real.sqrt (g U)) ^ 2
      ∂(SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integral_nonneg hpt_nn
  have hexpand : (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U * (t * Real.sqrt (f U) - Real.sqrt (g U)) ^ 2) =
      fun U => (t ^ 2 * (boxWilsonWeight β Λ U * f U) -
        (2 * t) * (boxWilsonWeight β Λ U * (Real.sqrt (f U) * Real.sqrt (g U)))) +
        boxWilsonWeight β Λ U * g U := by
    funext U
    have hsf : (Real.sqrt (f U)) ^ 2 = f U := Real.sq_sqrt (hf_nn U)
    have hsg : (Real.sqrt (g U)) ^ 2 = g U := Real.sq_sqrt (hg_nn U)
    have hsq : (t * Real.sqrt (f U) - Real.sqrt (g U)) ^ 2 =
        t ^ 2 * f U - 2 * t * (Real.sqrt (f U) * Real.sqrt (g U)) + g U := by
      rw [sub_sq, mul_pow, hsf, hsg]; ring
    rw [hsq]; ring
  have hint_sub : Integrable (fun U : FiniteBoxConfig N Λ =>
      t ^ 2 * (boxWilsonWeight β Λ U * f U) -
        (2 * t) * (boxWilsonWeight β Λ U * (Real.sqrt (f U) * Real.sqrt (g U))))
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    (hint_f.const_mul (t ^ 2)).sub (hint_fg.const_mul (2 * t))
  rw [hexpand, integral_add hint_sub hint_g,
    integral_sub (hint_f.const_mul (t ^ 2)) (hint_fg.const_mul (2 * t)),
    integral_const_mul, integral_const_mul] at hint_nn
  change 0 ≤ t ^ 2 * ∫ U, boxWilsonWeight β Λ U * f U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) -
      2 * t * ∫ U, boxWilsonWeight β Λ U * (Real.sqrt (f U) * Real.sqrt (g U))
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) +
      ∫ U, boxWilsonWeight β Λ U * g U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) at hint_nn
  linarith

/-! ## 2. Bilinear 4D Wilson Hessian & Exponentially Weighted Plaquette Bound -/

/-- Every boundary link `l` of an elementary plaquette `p` has time coordinate in
    `{p.site 0, p.site 0 + 1}`. -/
lemma plaquette_link_time_bounds (p : Plaquette) :
    (p.site 0 ≤ (⟨p.site, p.dir1⟩ : Link).site 0 ∧
      (⟨p.site, p.dir1⟩ : Link).site 0 ≤ p.site 0 + 1) ∧
    (p.site 0 ≤ (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link).site 0 ∧
      (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link).site 0 ≤ p.site 0 + 1) ∧
    (p.site 0 ≤ (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link).site 0 ∧
      (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link).site 0 ≤ p.site 0 + 1) ∧
    (p.site 0 ≤ (⟨p.site, p.dir2⟩ : Link).site 0 ∧
      (⟨p.site, p.dir2⟩ : Link).site 0 ≤ p.site 0 + 1) := by
  refine ⟨⟨le_rfl, by dsimp only; omega⟩, ?_, ?_, ⟨le_rfl, by dsimp only; omega⟩⟩
  · dsimp only [shiftSite, unitStep]
    split_ifs <;> omega
  · dsimp only [shiftSite, unitStep]
    split_ifs <;> omega

/-- Conjugation of a product of two matrix exponentials by `W ∈ SU(N)`. -/
lemma exp_mul_exp_conj_sun {N : ℕ} (W : SUN N) (A B : Matrix (Fin N) (Fin N) ℂ) :
    W.1 * (NormedSpace.exp A * NormedSpace.exp B) * (W⁻¹).1 =
      NormedSpace.exp (W.1 * A * (W⁻¹).1) * NormedSpace.exp (W.1 * B * (W⁻¹).1) := by
  have hinv : (W⁻¹).1 * W.1 = 1 := by
    change (W⁻¹ * W).1 = 1
    rw [inv_mul_cancel]; rfl
  calc W.1 * (NormedSpace.exp A * NormedSpace.exp B) * (W⁻¹).1
      = (W.1 * NormedSpace.exp A) * ((W⁻¹).1 * W.1) * (NormedSpace.exp B * (W⁻¹).1) := by
          rw [hinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (W.1 * NormedSpace.exp A * (W⁻¹).1) * (W.1 * NormedSpace.exp B * (W⁻¹).1) := by
          simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (W.1 * A * (W⁻¹).1) * NormedSpace.exp (W.1 * B * (W⁻¹).1) := by
          rw [exp_conj_sun W A, exp_conj_sun W B]

/-- Bilinear parallel-transported plaquette Hessian kernel for two tangent fields `Z, W`:
    equals `∂_s|_{s=0} ∂_t|_{t=0} U_p(exp(t W) exp(s Z) U) · U_p⁻¹`. -/
def plaqBilinHessKernel {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ)
    (Z W : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) :
    Matrix (Fin N) (Fin N) ℂ :=
  let Z1 := plaqPT1 U Z p
  let Z2 := plaqPT2 U Z p
  let Z3 := plaqPT3 U Z p
  let Z4 := plaqPT4 U Z p
  let W1 := plaqPT1 U W p
  let W2 := plaqPT2 U W p
  let W3 := plaqPT3 U W p
  let W4 := plaqPT4 U W p
  W1 * Z1 + W2 * Z2 + Z3 * W3 + Z4 * W4 +
    (W1 * Z2 + Z1 * W2) + (W1 * Z3 + Z1 * W3) + (W1 * Z4 + Z1 * W4) +
    (W2 * Z3 + Z2 * W3) + (W2 * Z4 + Z2 * W4) + (W3 * Z4 + Z3 * W4)

/-- Two-parameter plaquette holonomy along `γ(s, t)_l = exp(t W_l) exp(s Z_l) U_l`. -/
def plaquetteBilinCurveMat {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (Z W : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette) (s t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  let V := extendBoxConfig U
  let Z' := extendBoxVec Z
  let W' := extendBoxVec W
  let l1 : Link := ⟨p.site, p.dir1⟩
  let l2 : Link := ⟨shiftSite p.site p.dir1, p.dir2⟩
  let l3 : Link := ⟨shiftSite p.site p.dir2, p.dir1⟩
  let l4 : Link := ⟨p.site, p.dir2⟩
  (NormedSpace.exp (t • W' l1) * NormedSpace.exp (s • Z' l1) * (V l1).1) *
  (NormedSpace.exp (t • W' l2) * NormedSpace.exp (s • Z' l2) * (V l2).1) *
  (((V l3)⁻¹).1 * NormedSpace.exp ((-s) • Z' l3) * NormedSpace.exp ((-t) • W' l3)) *
  (((V l4)⁻¹).1 * NormedSpace.exp ((-s) • Z' l4) * NormedSpace.exp ((-t) • W' l4))

/-- Exact parallel-transport factorization of the two-parameter plaquette holonomy curve. -/
theorem plaquetteBilinCurveMat_eq_exp_pt {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (Z W : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette) (s t : ℝ) :
    plaquetteBilinCurveMat U Z W p s t =
      (NormedSpace.exp (t • plaqPT1 U W p) * NormedSpace.exp (s • plaqPT1 U Z p)) *
      (NormedSpace.exp (t • plaqPT2 U W p) * NormedSpace.exp (s • plaqPT2 U Z p)) *
      (NormedSpace.exp (s • plaqPT3 U Z p) * NormedSpace.exp (t • plaqPT3 U W p)) *
      (NormedSpace.exp (s • plaqPT4 U Z p) * NormedSpace.exp (t • plaqPT4 U W p)) *
      (plaquetteHolonomy (extendBoxConfig U) p).1 := by
  let V := extendBoxConfig U
  let Z' := extendBoxVec Z
  let W' := extendBoxVec W
  let g1 : SUN N := V ⟨p.site, p.dir1⟩
  let g2 : SUN N := V ⟨shiftSite p.site p.dir1, p.dir2⟩
  let g3 : SUN N := V ⟨shiftSite p.site p.dir2, p.dir1⟩
  let g4 : SUN N := V ⟨p.site, p.dir2⟩
  let W3 : SUN N := g1 * g2 * g3⁻¹
  let W4 : SUN N := plaquetteHolonomy V p
  have h2 : NormedSpace.exp (t • plaqPT2 U W p) * NormedSpace.exp (s • plaqPT2 U Z p) =
      g1.1 * (NormedSpace.exp (t • W' ⟨shiftSite p.site p.dir1, p.dir2⟩) *
        NormedSpace.exp (s • Z' ⟨shiftSite p.site p.dir1, p.dir2⟩)) * (g1⁻¹).1 := by
    rw [exp_mul_exp_conj_sun g1]
    congr 2
    · change t • (g1.1 * W' _ * (g1⁻¹).1) = _; simp only [Matrix.smul_mul, Matrix.mul_smul]
    · change s • (g1.1 * Z' _ * (g1⁻¹).1) = _; simp only [Matrix.smul_mul, Matrix.mul_smul]
  have h3 : NormedSpace.exp (s • plaqPT3 U Z p) * NormedSpace.exp (t • plaqPT3 U W p) =
      W3.1 * (NormedSpace.exp ((-s) • Z' ⟨shiftSite p.site p.dir2, p.dir1⟩) *
        NormedSpace.exp ((-t) • W' ⟨shiftSite p.site p.dir2, p.dir1⟩)) * (W3⁻¹).1 := by
    rw [exp_mul_exp_conj_sun W3]
    congr 2
    · change s • -(W3.1 * Z' _ * (W3⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
    · change t • -(W3.1 * W' _ * (W3⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have h4 : NormedSpace.exp (s • plaqPT4 U Z p) * NormedSpace.exp (t • plaqPT4 U W p) =
      W4.1 * (NormedSpace.exp ((-s) • Z' ⟨p.site, p.dir2⟩) *
        NormedSpace.exp ((-t) • W' ⟨p.site, p.dir2⟩)) * (W4⁻¹).1 := by
    rw [exp_mul_exp_conj_sun W4]
    congr 2
    · change s • -(W4.1 * Z' _ * (W4⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
    · change t • -(W4.1 * W' _ * (W4⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have hW4invW4 : (W4⁻¹).1 * W4.1 = 1 := by
    change (W4⁻¹ * W4).1 = 1; rw [inv_mul_cancel]; rfl
  have hW3invW4 : (W3⁻¹).1 * W4.1 = (g4⁻¹).1 := by
    change (W3⁻¹ * (W3 * g4⁻¹)).1 = (g4⁻¹).1
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hg1invW3 : (g1⁻¹).1 * W3.1 = (g2 * g3⁻¹).1 := by
    change (g1⁻¹ * (g1 * g2 * g3⁻¹)).1 = (g2 * g3⁻¹).1
    rw [mul_assoc g1 g2 g3⁻¹, ← mul_assoc g1⁻¹ g1, inv_mul_cancel, one_mul]
  rw [h2, h3, h4]
  change _ = (NormedSpace.exp (t • W' ⟨p.site, p.dir1⟩) * NormedSpace.exp (s • Z' ⟨p.site, p.dir1⟩)) *
    (g1.1 * (NormedSpace.exp (t • W' ⟨shiftSite p.site p.dir1, p.dir2⟩) *
      NormedSpace.exp (s • Z' ⟨shiftSite p.site p.dir1, p.dir2⟩)) * (g1⁻¹).1) *
    (W3.1 * (NormedSpace.exp ((-s) • Z' ⟨shiftSite p.site p.dir2, p.dir1⟩) *
      NormedSpace.exp ((-t) • W' ⟨shiftSite p.site p.dir2, p.dir1⟩)) * (W3⁻¹).1) *
    (W4.1 * (NormedSpace.exp ((-s) • Z' ⟨p.site, p.dir2⟩) *
      NormedSpace.exp ((-t) • W' ⟨p.site, p.dir2⟩)) * (W4⁻¹).1) * W4.1
  calc plaquetteBilinCurveMat U Z W p s t
      = (NormedSpace.exp (t • W' ⟨p.site, p.dir1⟩) * NormedSpace.exp (s • Z' ⟨p.site, p.dir1⟩) * g1.1) *
        (NormedSpace.exp (t • W' ⟨shiftSite p.site p.dir1, p.dir2⟩) *
          NormedSpace.exp (s • Z' ⟨shiftSite p.site p.dir1, p.dir2⟩) * (g2 * g3⁻¹).1) *
        (NormedSpace.exp ((-s) • Z' ⟨shiftSite p.site p.dir2, p.dir1⟩) *
          NormedSpace.exp ((-t) • W' ⟨shiftSite p.site p.dir2, p.dir1⟩) * (g4⁻¹).1) *
        (NormedSpace.exp ((-s) • Z' ⟨p.site, p.dir2⟩) * NormedSpace.exp ((-t) • W' ⟨p.site, p.dir2⟩)) := by
          unfold plaquetteBilinCurveMat
          dsimp only [g1, g2, g3, g4, V, Z', W']
          simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = (NormedSpace.exp (t • W' ⟨p.site, p.dir1⟩) * NormedSpace.exp (s • Z' ⟨p.site, p.dir1⟩)) *
        (g1.1 * (NormedSpace.exp (t • W' ⟨shiftSite p.site p.dir1, p.dir2⟩) *
          NormedSpace.exp (s • Z' ⟨shiftSite p.site p.dir1, p.dir2⟩)) * ((g1⁻¹).1 * W3.1)) *
        (NormedSpace.exp ((-s) • Z' ⟨shiftSite p.site p.dir2, p.dir1⟩) *
          NormedSpace.exp ((-t) • W' ⟨shiftSite p.site p.dir2, p.dir1⟩) * ((W3⁻¹).1 * W4.1)) *
        (NormedSpace.exp ((-s) • Z' ⟨p.site, p.dir2⟩) *
          NormedSpace.exp ((-t) • W' ⟨p.site, p.dir2⟩) * ((W4⁻¹).1 * W4.1)) := by
          rw [hg1invW3, hW3invW4, hW4invW4, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `wilsonActionAmb` evaluated along `γ(s, t)_l = exp(t W_l) exp(s Z_l) U_l`. -/
lemma wilsonActionAmb_along_bilin_geodesic {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (Z W : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hZ : ∀ l, LoopEquations.IsInsuN (Z l)) (hW : ∀ l, LoopEquations.IsInsuN (W l)) (s t : ℝ) :
    wilsonActionAmb β Λ (fun l => NormedSpace.exp (t • W l) * (NormedSpace.exp (s • Z l) * (U l).1)) =
      β * ∑ p ∈ Λ.boxPlaquettes,
        (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteBilinCurveMat U Z W p s t)).re) := by
  unfold wilsonActionAmb
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hp
  refine congrArg (fun z : ℂ => 1 - ((1 : ℝ) / (N : ℝ)) * z.re) ?_
  have hstar : ∀ l : Λ.boxLinks,
      matStarAmb (NormedSpace.exp (t • W l) * (NormedSpace.exp (s • Z l) * (U l).1)) =
        ((U l)⁻¹).1 * NormedSpace.exp ((-s) • Z l) * NormedSpace.exp ((-t) • W l) := by
    intro l
    have hs : matStarAmb (NormedSpace.exp (t • W l) * (NormedSpace.exp (s • Z l) * (U l).1)) =
        star (NormedSpace.exp (t • W l) * (NormedSpace.exp (s • Z l) * (U l).1)) := rfl
    rw [hs, star_mul, star_mul, exp_neg_smul_eq_star_exp_smul (hZ l) s,
      exp_neg_smul_eq_star_exp_smul (hW l) t]
    rfl
  have hassoc : ∀ l : Λ.boxLinks,
      NormedSpace.exp (t • W l) * (NormedSpace.exp (s • Z l) * (U l).1) =
        NormedSpace.exp (t • W l) * NormedSpace.exp (s • Z l) * (U l).1 := fun l =>
    (Matrix.mul_assoc _ _ _).symm
  unfold plaquetteBilinCurveMat extendBoxMat extendBoxConfig extendBoxVec
  simp only [hl1, hl2, hl3, hl4, ↓reduceDIte, hstar]
  simp only [hassoc]
  rfl

/-- Four-factor product rule at `0` in any normed `ℝ`-algebra, keeping explicit `fun t => ...`. -/
private lemma hasDerivAt_mul4 {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f1 f2 f3 f4 : ℝ → A} {d1 d2 d3 d4 : A}
    (h1 : HasDerivAt f1 d1 0) (h2 : HasDerivAt f2 d2 0)
    (h3 : HasDerivAt f3 d3 0) (h4 : HasDerivAt f4 d4 0) :
    HasDerivAt (fun t => f1 t * f2 t * f3 t * f4 t)
      (((d1 * f2 0 + f1 0 * d2) * (f3 0 * f4 0)) +
        ((f1 0 * f2 0) * (d3 * f4 0 + f3 0 * d4))) 0 := by
  have h := (h1.fun_mul h2).fun_mul (h3.fun_mul h4)
  have hfun : (fun t => (f1 t * f2 t) * (f3 t * f4 t)) = fun t => f1 t * f2 t * f3 t * f4 t :=
    funext fun t => by simp only [mul_assoc]
  rw [hfun] at h
  exact h

/-- Mixed derivative `(∂_s|_{s=0})(∂_t|_{t=0})` of the parallel-transported single-plaquette
    Wilson density along two tangent directions `(Z1..Z4, W1..W4)`. -/
lemma hasMixedDeriv_plaquetteDensity {N : ℕ}
    (Z1 Z2 Z3 Z4 W1 W2 W3 W4 Up : Matrix (Fin N) (Fin N) ℂ) :
    ∃ g' : ℝ → ℝ,
      (∀ s : ℝ, HasDerivAt
        (fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (
            (NormedSpace.exp (t • W1) * NormedSpace.exp (s • Z1)) *
            (NormedSpace.exp (t • W2) * NormedSpace.exp (s • Z2)) *
            (NormedSpace.exp (s • Z3) * NormedSpace.exp (t • W3)) *
            (NormedSpace.exp (s • Z4) * NormedSpace.exp (t • W4)) * Up)).re)
        (g' s) 0) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace ((W1 * Z1 + W2 * Z2 + Z3 * W3 + Z4 * W4 +
            (W1 * Z2 + Z1 * W2) + (W1 * Z3 + Z1 * W3) + (W1 * Z4 + Z1 * W4) +
            (W2 * Z3 + Z2 * W3) + (W2 * Z4 + Z2 * W4) + (W3 * Z4 + Z3 * W4)) * Up)).re) 0 := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  let E1 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Z1)
  let E2 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Z2)
  let E3 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Z3)
  let E4 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Z4)
  let M : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s =>
    (((W1 * E1 s) * E2 s + E1 s * (W2 * E2 s)) * (E3 s * E4 s) +
      (E1 s * E2 s) * ((E3 s * W3) * E4 s + E3 s * (E4 s * W4))) * Up
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => -((1 : ℝ) / (N : ℝ)) * (Matrix.trace A).re
        map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]; ring
        map_smul' := fun r A => by
          simp only [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, RingHom.id_apply,
            smul_eq_mul]
          ring }
  refine ⟨fun s => L (M s), fun s => ?_, ?_⟩
  · -- First derivative in `t` at `t = 0` for fixed `s`
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) W1 0).mul_const (E1 s)
    have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) W2 0).mul_const (E2 s)
    have h3 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) W3 0).const_mul (E3 s)
    have h4 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) W4 0).const_mul (E4 s)
    have h1234 := (hasDerivAt_mul4 h1 h2 h3 h4).mul_const Up
    have hstep := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      (L.hasFDerivAt.comp_hasDerivAt 0 h1234)
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, zero_add] at hstep
    refine hstep.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change 1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace
      ((NormedSpace.exp (t • W1) * E1 s) * (NormedSpace.exp (t • W2) * E2 s) *
        (E3 s * NormedSpace.exp (t • W3)) * (E4 s * NormedSpace.exp (t • W4)) * Up)).re =
      1 + (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace
      ((NormedSpace.exp (t • W1) * E1 s) * (NormedSpace.exp (t • W2) * E2 s) *
        (E3 s * NormedSpace.exp (t • W3)) * (E4 s * NormedSpace.exp (t • W4)) * Up)).re)
    ring
  · -- Second derivative in `s` at `s = 0`
    have hE1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z1 0
    have hE2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z2 0
    have hE3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z3 0
    have hE4 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z4 0
    have hA := ((hE1.const_mul W1).fun_mul hE2).fun_add (hE1.fun_mul (hE2.const_mul W2))
    have hB := hE3.fun_mul hE4
    have hC := hE1.fun_mul hE2
    have hD := ((hE3.mul_const W3).fun_mul hE4).fun_add (hE3.fun_mul (hE4.mul_const W4))
    have hM := (((hA.fun_mul hB).fun_add (hC.fun_mul hD)).mul_const Up)
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one] at hM
    have hker :
        ((W1 * Z1 + W1 * Z2 + (Z1 * W2 + W2 * Z2) + (W1 + W2) * (Z3 + Z4) +
          ((Z1 + Z2) * (W3 + W4) + (Z3 * W3 + W3 * Z4 + (Z3 * W4 + Z4 * W4)))) * Up) =
        (W1 * Z1 + W2 * Z2 + Z3 * W3 + Z4 * W4 +
          (W1 * Z2 + Z1 * W2) + (W1 * Z3 + Z1 * W3) + (W1 * Z4 + Z1 * W4) +
          (W2 * Z3 + Z2 * W3) + (W2 * Z4 + Z2 * W4) + (W3 * Z4 + Z3 * W4)) * Up := by
      congr 1
      simp only [Matrix.mul_add, Matrix.add_mul]
      abel
    rw [hker] at hM
    exact L.hasFDerivAt.comp_hasDerivAt 0 hM

/-- **Exact Bilinear Identification of the Ambient 4D Wilson Hessian**:
    for `Z l = ∑ b, z l b • T_b` and `W l = ∑ a, w l a • T_a`,
    `∑_{k,b,l,a} z k b * w l a * D_{k,b} D_{l,a} S_W(U)` equals the parallel-transported
    plaquette sum `β ∑_p (-(1/N) Re Tr(plaqBilinHessKernel U Z W p * U_p))`. -/
theorem sum_boxLeftDerivAmb_wilsonActionAmb_eq_sum_plaq {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (z w : Λ.boxLinks → GellMannIndex N → ℝ) :
    ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
      z k b * w l a *
        boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U) =
    β * ∑ p ∈ Λ.boxPlaquettes,
      (-((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (plaqBilinHessKernel U
          (fun k => ∑ b : GellMannIndex N, z k b • gellMann N b)
          (fun l => ∑ a : GellMannIndex N, w l a • gellMann N a) p *
          (plaquetteHolonomy (extendBoxConfig U) p).1)).re) := by
  let Z : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun k =>
    ∑ b : GellMannIndex N, z k b • gellMann N b
  let W : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun l =>
    ∑ a : GellMannIndex N, w l a • gellMann N a
  have hZ : ∀ k, LoopEquations.IsInsuN (Z k) := fun k =>
    isInsuN_sum_real_smul Finset.univ (z k) (gellMann N) (fun b _ => gellMann_isInsuN N b)
  have hW : ∀ l, LoopEquations.IsInsuN (W l) := fun l =>
    isInsuN_sum_real_smul Finset.univ (w l) (gellMann N) (fun a _ => gellMann_isInsuN N a)
  have hS3 : ContDiff ℝ 3 (wilsonActionAmb (N := N) β Λ) := contDiff_wilsonActionAmb β Λ 3
  have hS1 : ContDiff ℝ 1 (wilsonActionAmb (N := N) β Λ) := hS3.of_le (by norm_num)
  have hplaq : ∀ p : Plaquette, ∃ g' : ℝ → ℝ,
      (∀ s : ℝ, HasDerivAt
        (fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaquetteBilinCurveMat U Z W p s t)).re)
        (g' s) 0) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaqBilinHessKernel U Z W p *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re) 0 := by
    intro p
    obtain ⟨g', hg1, hg2⟩ := hasMixedDeriv_plaquetteDensity (N := N)
      (plaqPT1 U Z p) (plaqPT2 U Z p) (plaqPT3 U Z p) (plaqPT4 U Z p)
      (plaqPT1 U W p) (plaqPT2 U W p) (plaqPT3 U W p) (plaqPT4 U W p)
      (plaquetteHolonomy (extendBoxConfig U) p).1
    refine ⟨g', fun s => ?_, hg2⟩
    have heq : (fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaquetteBilinCurveMat U Z W p s t)).re) =
        fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (
            (NormedSpace.exp (t • plaqPT1 U W p) * NormedSpace.exp (s • plaqPT1 U Z p)) *
            (NormedSpace.exp (t • plaqPT2 U W p) * NormedSpace.exp (s • plaqPT2 U Z p)) *
            (NormedSpace.exp (s • plaqPT3 U Z p) * NormedSpace.exp (t • plaqPT3 U W p)) *
            (NormedSpace.exp (s • plaqPT4 U Z p) * NormedSpace.exp (t • plaqPT4 U W p)) *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re :=
      funext fun t => by rw [plaquetteBilinCurveMat_eq_exp_pt U Z W p s t]
    rw [heq]
    exact hg1 s
  choose g' hg1 hg2 using hplaq
  -- Match the `t`-derivative at `t = 0` for every `s : ℝ`
  have hmatch_s : ∀ s : ℝ,
      (∑ l : Λ.boxLinks, boxLeftDerivMatAmb l (W l) (wilsonActionAmb β Λ)
        (fun m => NormedSpace.exp (s • Z m) * (U m).1)) =
      β * ∑ p ∈ Λ.boxPlaquettes, g' p s := by
    intro s
    let Vs : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun m => NormedSpace.exp (s • Z m) * (U m).1
    have hd_lhs : HasDerivAt
        (fun t : ℝ => wilsonActionAmb β Λ (fun m => NormedSpace.exp (t • W m) * Vs m))
        (∑ l : Λ.boxLinks, boxLeftDerivMatAmb l (W l) (wilsonActionAmb β Λ) Vs) 0 := by
      have h := hasDerivAt_comp_boxGeodesic Vs W hS1 0
      have h0 : (fun m : Λ.boxLinks => NormedSpace.exp ((0 : ℝ) • W m) * Vs m) = Vs := by
        funext m; simp [NormedSpace.exp_zero]
      rw [h0] at h
      exact h
    have hd_rhs : HasDerivAt
        (fun t : ℝ => wilsonActionAmb β Λ (fun m => NormedSpace.exp (t • W m) * Vs m))
        (β * ∑ p ∈ Λ.boxPlaquettes, g' p s) 0 := by
      have hfun : (fun t : ℝ => wilsonActionAmb β Λ (fun m => NormedSpace.exp (t • W m) * Vs m)) =
          fun t : ℝ => β * ∑ p ∈ Λ.boxPlaquettes,
            (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteBilinCurveMat U Z W p s t)).re) :=
        funext fun t => wilsonActionAmb_along_bilin_geodesic β Λ U Z W hZ hW s t
      rw [hfun]
      exact (HasDerivAt.fun_sum fun p _ => hg1 p s).const_mul β
    exact hd_lhs.unique hd_rhs
  -- Differentiate both sides with respect to `s` at `s = 0`
  have hG1 : ContDiff ℝ 1 (fun V : BoxMatSpace Λ.boxLinks N =>
      ∑ l : Λ.boxLinks, boxLeftDerivMatAmb l (W l) (wilsonActionAmb β Λ) V) :=
    ContDiff.sum fun l _ => contDiff_boxLeftDerivMatAmb l (W l) hS3 (by norm_num)
  have hd_s_lhs : HasDerivAt
      (fun s : ℝ => ∑ l : Λ.boxLinks, boxLeftDerivMatAmb l (W l) (wilsonActionAmb β Λ)
        (fun m => NormedSpace.exp (s • Z m) * (U m).1))
      (∑ k : Λ.boxLinks, boxLeftDerivMatAmb k (Z k)
        (fun V => ∑ l : Λ.boxLinks, boxLeftDerivMatAmb l (W l) (wilsonActionAmb β Λ) V)
        (boxMatrixVal U)) 0 := by
    have h := hasDerivAt_comp_boxGeodesic (fun l => (U l).1) Z hG1 0
    have h0 : (fun m : Λ.boxLinks => NormedSpace.exp ((0 : ℝ) • Z m) * (U m).1) =
        boxMatrixVal U := by
      funext m; simp [boxMatrixVal, NormedSpace.exp_zero]
    rw [h0] at h
    exact h
  have hd_s_rhs : HasDerivAt
      (fun s : ℝ => β * ∑ p ∈ Λ.boxPlaquettes, g' p s)
      (β * ∑ p ∈ Λ.boxPlaquettes,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaqBilinHessKernel U Z W p *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re)) 0 :=
    (HasDerivAt.fun_sum fun p _ => hg2 p).const_mul β
  rw [funext hmatch_s] at hd_s_lhs
  have heq_main := hd_s_lhs.unique hd_s_rhs
  -- Expand the LHS into the Gell-Mann quadruple sum
  have hWl1 : ∀ l : Λ.boxLinks,
      ContDiff ℝ 1 (boxLeftDerivMatAmb l (W l) (wilsonActionAmb β Λ)) := fun l =>
    contDiff_boxLeftDerivMatAmb l (W l) hS3 (by norm_num)
  have hDla1 : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
      ContDiff ℝ 1 (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) := fun l a =>
    contDiff_boxLeftDerivAmb l a hS3 (by norm_num)
  have hexpand :
      ∑ k : Λ.boxLinks, boxLeftDerivMatAmb k (Z k)
        (fun V => ∑ l : Λ.boxLinks, boxLeftDerivMatAmb l (W l) (wilsonActionAmb β Λ) V)
        (boxMatrixVal U) =
      ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        z k b * w l a *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [boxLeftDerivMatAmb_sum_mat k Finset.univ (fun b => z k b • gellMann N b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [boxLeftDerivMatAmb_smul_mat, boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
      (fun l => boxLeftDerivMatAmb l (W l) (wilsonActionAmb β Λ)) (fun l _ => hWl1 l),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hinner : boxLeftDerivMatAmb l (W l) (wilsonActionAmb β Λ) =
        fun V => ∑ a : GellMannIndex N, w l a * boxLeftDerivAmb l a (wilsonActionAmb β Λ) V := by
      funext V
      rw [boxLeftDerivMatAmb_sum_mat l Finset.univ (fun a => w l a • gellMann N a)]
      exact Finset.sum_congr rfl fun a _ => boxLeftDerivMatAmb_smul_mat l (w l a) (gellMann N a) _ V
    rw [hinner, boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
      (fun a V => w l a * boxLeftDerivAmb l a (wilsonActionAmb β Λ) V)
      (fun a _ => contDiff_const.mul (hDla1 l a)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [boxLeftDerivMatAmb_const_mul k (gellMann N b) (w l a) (hDla1 l a)]
    change z k b * (w l a * boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ))
      (boxMatrixVal U)) = _
    ring
  rw [← hexpand]
  exact heq_main

/-- Scaling of `extendBoxVec` by a link-dependent real scalar weight `φ : Link → ℝ`. -/
lemma extendBoxVec_scale {N : ℕ} {Λ : SymmetricBox} (φ : Link → ℝ)
    (V : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (l : Link) :
    extendBoxVec (fun k => φ k.1 • V k) l = φ l • extendBoxVec V l := by
  unfold extendBoxVec
  by_cases hl : l ∈ Λ.boxLinks <;> simp [hl]

lemma plaqPT1_scale {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ) (φ : Link → ℝ)
    (V : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) :
    plaqPT1 U (fun k => φ k.1 • V k) p = φ ⟨p.site, p.dir1⟩ • plaqPT1 U V p :=
  extendBoxVec_scale φ V _

lemma plaqPT2_scale {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ) (φ : Link → ℝ)
    (V : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) :
    plaqPT2 U (fun k => φ k.1 • V k) p = φ ⟨shiftSite p.site p.dir1, p.dir2⟩ • plaqPT2 U V p := by
  unfold plaqPT2
  rw [extendBoxVec_scale]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

lemma plaqPT3_scale {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ) (φ : Link → ℝ)
    (V : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) :
    plaqPT3 U (fun k => φ k.1 • V k) p = φ ⟨shiftSite p.site p.dir2, p.dir1⟩ • plaqPT3 U V p := by
  unfold plaqPT3
  dsimp only
  rw [extendBoxVec_scale]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_neg]

lemma plaqPT4_scale {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ) (φ : Link → ℝ)
    (V : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) :
    plaqPT4 U (fun k => φ k.1 • V k) p = φ ⟨p.site, p.dir2⟩ • plaqPT4 U V p := by
  unfold plaqPT4
  dsimp only
  rw [extendBoxVec_scale]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_neg]

/-- Helper: trace bound for a symmetric weighted cross pair
    `((r_j⁻¹ r_k + r_j r_k⁻¹) • (Y_j * Y_k)) * U_p`. -/
lemma abs_re_trace_weighted_pair_le {N : ℕ} {α : ℝ} (hα : 0 ≤ α) {x y : ℤ}
    (hxy : x - y ≤ 1) (hyx : y - x ≤ 1)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : LoopEquations.IsInsuN A) (hB : LoopEquations.IsInsuN B)
    (Up : SUN N) :
    |(Matrix.trace (
        (Real.exp (-α * (x : ℝ)) • A * (Real.exp (α * (y : ℝ)) • B) +
         Real.exp (α * (x : ℝ)) • A * (Real.exp (-α * (y : ℝ)) • B)) * Up.1)).re| ≤
      Real.exp α * Real.sqrt (g1NormSq A) * Real.sqrt (g1NormSq B) := by
  have hcomb :
      (Real.exp (-α * (x : ℝ)) • A * (Real.exp (α * (y : ℝ)) • B) +
       Real.exp (α * (x : ℝ)) • A * (Real.exp (-α * (y : ℝ)) • B)) * Up.1 =
      (Real.exp (α * ((y : ℝ) - (x : ℝ))) + Real.exp (α * ((x : ℝ) - (y : ℝ)))) • (A * B * Up.1) := by
    have h1 : Real.exp (-α * (x : ℝ)) * Real.exp (α * (y : ℝ)) =
        Real.exp (α * ((y : ℝ) - (x : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (α * (x : ℝ)) * Real.exp (-α * (y : ℝ)) =
        Real.exp (α * ((x : ℝ) - (y : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, ← add_smul, Matrix.smul_mul]
  rw [hcomb, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, abs_mul]
  have hcoeff_nn : 0 ≤ Real.exp (α * ((y : ℝ) - (x : ℝ))) + Real.exp (α * ((x : ℝ) - (y : ℝ))) :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [abs_of_nonneg hcoeff_nn]
  have h1 : Real.exp (α * ((y : ℝ) - (x : ℝ))) ≤ Real.exp α := by
    apply Real.exp_le_exp.mpr
    have hyx' : (y : ℝ) - (x : ℝ) ≤ 1 := by exact_mod_cast hyx
    nlinarith
  have h2 : Real.exp (α * ((x : ℝ) - (y : ℝ))) ≤ Real.exp α := by
    apply Real.exp_le_exp.mpr
    have hxy' : (x : ℝ) - (y : ℝ) ≤ 1 := by exact_mod_cast hxy
    nlinarith
  have htr := abs_re_trace_mul_mul_sun_le hA hB Up
  have htr_nn : 0 ≤ |(Matrix.trace (A * B * Up.1)).re| := abs_nonneg _
  have hle1 := mul_le_mul (add_le_add h1 h2) htr htr_nn (by linarith [Real.exp_pos α])
  linarith

/-- Helper: trace bound for a diagonal weighted term `(e^{-α x} A)(e^{α x} A) U_p = A² U_p`. -/
lemma abs_re_trace_weighted_diag_le {N : ℕ} (α : ℝ) (x : ℤ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : LoopEquations.IsInsuN A) (Up : SUN N) :
    |(Matrix.trace ((Real.exp (-α * (x : ℝ)) • A * (Real.exp (α * (x : ℝ)) • A)) * Up.1)).re| ≤
      (1 / 2 : ℝ) * g1NormSq A := by
  have h1 : Real.exp (-α * (x : ℝ)) * Real.exp (α * (x : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, one_smul]
  calc |(Matrix.trace (A * A * Up.1)).re|
      ≤ (1 / 2 : ℝ) * Real.sqrt (g1NormSq A) * Real.sqrt (g1NormSq A) :=
        abs_re_trace_mul_mul_sun_le hA hA Up
    _ = (1 / 2 : ℝ) * (Real.sqrt (g1NormSq A) * Real.sqrt (g1NormSq A)) := by ring
    _ = (1 / 2 : ℝ) * g1NormSq A := by rw [Real.mul_self_sqrt (g1NormSq_nonneg_of_isInsuN hA)]

/-- Helper: trace bound for a diagonal weighted term `(e^{α x} A)(e^{-α x} A) U_p = A² U_p`. -/
lemma abs_re_trace_weighted_diag_rev_le {N : ℕ} (α : ℝ) (x : ℤ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : LoopEquations.IsInsuN A) (Up : SUN N) :
    |(Matrix.trace ((Real.exp (α * (x : ℝ)) • A * (Real.exp (-α * (x : ℝ)) • A)) * Up.1)).re| ≤
      (1 / 2 : ℝ) * g1NormSq A := by
  have h1 : Real.exp (α * (x : ℝ)) * Real.exp (-α * (x : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, one_smul]
  calc |(Matrix.trace (A * A * Up.1)).re|
      ≤ (1 / 2 : ℝ) * Real.sqrt (g1NormSq A) * Real.sqrt (g1NormSq A) :=
        abs_re_trace_mul_mul_sun_le hA hA Up
    _ = (1 / 2 : ℝ) * (Real.sqrt (g1NormSq A) * Real.sqrt (g1NormSq A)) := by ring
    _ = (1 / 2 : ℝ) * g1NormSq A := by rw [Real.mul_self_sqrt (g1NormSq_nonneg_of_isInsuN hA)]

/-- Trace linearity helper splitting the 10-term bilinear plaquette kernel into real traces. -/
private lemma re_trace_plaqBilinHessKernel_eq {N : ℕ}
    (Z1 Z2 Z3 Z4 W1 W2 W3 W4 Up : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace ((W1 * Z1 + W2 * Z2 + Z3 * W3 + Z4 * W4 +
      (W1 * Z2 + Z1 * W2) + (W1 * Z3 + Z1 * W3) + (W1 * Z4 + Z1 * W4) +
      (W2 * Z3 + Z2 * W3) + (W2 * Z4 + Z2 * W4) + (W3 * Z4 + Z3 * W4)) * Up)).re =
    (Matrix.trace ((W1 * Z1) * Up)).re + (Matrix.trace ((W2 * Z2) * Up)).re +
    (Matrix.trace ((Z3 * W3) * Up)).re + (Matrix.trace ((Z4 * W4) * Up)).re +
    (Matrix.trace ((W1 * Z2 + Z1 * W2) * Up)).re +
    (Matrix.trace ((W1 * Z3 + Z1 * W3) * Up)).re +
    (Matrix.trace ((W1 * Z4 + Z1 * W4) * Up)).re +
    (Matrix.trace ((W2 * Z3 + Z2 * W3) * Up)).re +
    (Matrix.trace ((W2 * Z4 + Z2 * W4) * Up)).re +
    (Matrix.trace ((W3 * Z4 + Z3 * W4) * Up)).re := by
  simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re]

/-- Pure real-number AM-GM + triangle inequality combining the 4 diagonal and 6 cross terms
    of the weighted single-plaquette Hessian. -/
private lemma weighted_plaq_real_ineq {α d1 d2 d3 d4 c12 c13 c14 c23 c24 c34 g1 g2 g3 g4 : ℝ}
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hg3 : 0 ≤ g3) (hg4 : 0 ≤ g4)
    (hd1 : |d1| ≤ (1 / 2 : ℝ) * g1) (hd2 : |d2| ≤ (1 / 2 : ℝ) * g2)
    (hd3 : |d3| ≤ (1 / 2 : ℝ) * g3) (hd4 : |d4| ≤ (1 / 2 : ℝ) * g4)
    (hc12 : |c12| ≤ Real.exp α * Real.sqrt g1 * Real.sqrt g2)
    (hc13 : |c13| ≤ Real.exp α * Real.sqrt g1 * Real.sqrt g3)
    (hc14 : |c14| ≤ Real.exp α * Real.sqrt g1 * Real.sqrt g4)
    (hc23 : |c23| ≤ Real.exp α * Real.sqrt g2 * Real.sqrt g3)
    (hc24 : |c24| ≤ Real.exp α * Real.sqrt g2 * Real.sqrt g4)
    (hc34 : |c34| ≤ Real.exp α * Real.sqrt g3 * Real.sqrt g4) :
    |d1 + d2 + d3 + d4 + c12 + c13 + c14 + c23 + c24 + c34| ≤
      ((1 + 3 * Real.exp α) / 2) * (g1 + g2 + g3 + g4) := by
  set n1 := Real.sqrt g1
  set n2 := Real.sqrt g2
  set n3 := Real.sqrt g3
  set n4 := Real.sqrt g4
  have hsq1 : n1 ^ 2 = g1 := Real.sq_sqrt hg1
  have hsq2 : n2 ^ 2 = g2 := Real.sq_sqrt hg2
  have hsq3 : n3 ^ 2 = g3 := Real.sq_sqrt hg3
  have hsq4 : n4 ^ 2 = g4 := Real.sq_sqrt hg4
  have hamgm : n1 * n2 + n1 * n3 + n1 * n4 + n2 * n3 + n2 * n4 + n3 * n4 ≤
      (3 / 2 : ℝ) * (n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2) := by
    nlinarith [sq_nonneg (n1 - n2), sq_nonneg (n1 - n3), sq_nonneg (n1 - n4),
      sq_nonneg (n2 - n3), sq_nonneg (n2 - n4), sq_nonneg (n3 - n4)]
  have hmul_amgm : Real.exp α * (n1 * n2 + n1 * n3 + n1 * n4 + n2 * n3 + n2 * n4 + n3 * n4) ≤
      Real.exp α * ((3 / 2 : ℝ) * (g1 + g2 + g3 + g4)) := by
    rw [← hsq1, ← hsq2, ← hsq3, ← hsq4]
    exact mul_le_mul_of_nonneg_left hamgm (Real.exp_pos α).le
  have htri : |d1 + d2 + d3 + d4 + c12 + c13 + c14 + c23 + c24 + c34| ≤
      |d1| + |d2| + |d3| + |d4| + |c12| + |c13| + |c14| + |c23| + |c24| + |c34| := by
    linarith [abs_add_le (d1 + d2 + d3 + d4 + c12 + c13 + c14 + c23 + c24) c34,
      abs_add_le (d1 + d2 + d3 + d4 + c12 + c13 + c14 + c23) c24,
      abs_add_le (d1 + d2 + d3 + d4 + c12 + c13 + c14) c23,
      abs_add_le (d1 + d2 + d3 + d4 + c12 + c13) c14,
      abs_add_le (d1 + d2 + d3 + d4 + c12) c13,
      abs_add_le (d1 + d2 + d3 + d4) c12,
      abs_add_le (d1 + d2 + d3) d4,
      abs_add_le (d1 + d2) d3,
      abs_add_le d1 d2]
  have hc_sum : |c12| + |c13| + |c14| + |c23| + |c24| + |c34| ≤
      Real.exp α * (n1 * n2 + n1 * n3 + n1 * n4 + n2 * n3 + n2 * n4 + n3 * n4) := by
    have h12 : Real.exp α * n1 * n2 = Real.exp α * (n1 * n2) := by ring
    have h13 : Real.exp α * n1 * n3 = Real.exp α * (n1 * n3) := by ring
    have h14 : Real.exp α * n1 * n4 = Real.exp α * (n1 * n4) := by ring
    have h23 : Real.exp α * n2 * n3 = Real.exp α * (n2 * n3) := by ring
    have h24 : Real.exp α * n2 * n4 = Real.exp α * (n2 * n4) := by ring
    have h34 : Real.exp α * n3 * n4 = Real.exp α * (n3 * n4) := by ring
    linarith [hc12, hc13, hc14, hc23, hc24, hc34]
  have hcomb : (1 / 2 : ℝ) * (g1 + g2 + g3 + g4) +
      Real.exp α * ((3 / 2 : ℝ) * (g1 + g2 + g3 + g4)) =
      ((1 + 3 * Real.exp α) / 2) * (g1 + g2 + g3 + g4) := by ring
  linarith [htri, hd1, hd2, hd3, hd4, hc_sum, hmul_amgm, hcomb]

/-- **Weighted Single-Plaquette Bilinear Hessian Bound**:
    for `Z l = e^{α x₀(l)} V l` and `W l = e^{-α x₀(l)} V l`,
    `|(1/N) Re Tr(plaqBilinHessKernel U Z W p * U_p)| ≤ ((1 + 3 e^α) / (2 N)) ∑_{k=1}^4 g₁(V_{l_k})`. -/
theorem abs_weighted_single_plaquette_hessian_le {N : ℕ} (Λ : SymmetricBox) {α : ℝ} (hα : 0 ≤ α)
    (U : FiniteBoxConfig N Λ) (V : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hV : ∀ l, LoopEquations.IsInsuN (V l)) (p : Plaquette) :
    |-((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (plaqBilinHessKernel U
          (fun l => Real.exp (α * (l.1.site 0 : ℝ)) • V l)
          (fun l => Real.exp (-α * (l.1.site 0 : ℝ)) • V l) p *
          (plaquetteHolonomy (extendBoxConfig U) p).1)).re| ≤
      ((1 + 3 * Real.exp α) / (2 * (N : ℝ))) *
        (g1NormSq (extendBoxVec V ⟨p.site, p.dir1⟩) +
         g1NormSq (extendBoxVec V ⟨shiftSite p.site p.dir1, p.dir2⟩) +
         g1NormSq (extendBoxVec V ⟨shiftSite p.site p.dir2, p.dir1⟩) +
         g1NormSq (extendBoxVec V ⟨p.site, p.dir2⟩)) := by
  let l1 : Link := ⟨p.site, p.dir1⟩
  let l2 : Link := ⟨shiftSite p.site p.dir1, p.dir2⟩
  let l3 : Link := ⟨shiftSite p.site p.dir2, p.dir1⟩
  let l4 : Link := ⟨p.site, p.dir2⟩
  let Y1 := plaqPT1 U V p
  let Y2 := plaqPT2 U V p
  let Y3 := plaqPT3 U V p
  let Y4 := plaqPT4 U V p
  let Up := plaquetteHolonomy (extendBoxConfig U) p
  have hY1 := plaqPT1_isInsuN U hV p
  have hY2 := plaqPT2_isInsuN U hV p
  have hY3 := plaqPT3_isInsuN U hV p
  have hY4 := plaqPT4_isInsuN U hV p
  have ⟨hb1, hb2, hb3, hb4⟩ := plaquette_link_time_bounds p
  have hb1' : p.site 0 ≤ l1.site 0 ∧ l1.site 0 ≤ p.site 0 + 1 := hb1
  have hb2' : p.site 0 ≤ l2.site 0 ∧ l2.site 0 ≤ p.site 0 + 1 := hb2
  have hb3' : p.site 0 ≤ l3.site 0 ∧ l3.site 0 ≤ p.site 0 + 1 := hb3
  have hb4' : p.site 0 ≤ l4.site 0 ∧ l4.site 0 ≤ p.site 0 + 1 := hb4
  let φP : Link → ℝ := fun l => Real.exp (α * (l.site 0 : ℝ))
  let φM : Link → ℝ := fun l => Real.exp (-α * (l.site 0 : ℝ))
  have hZ1 : plaqPT1 U (fun l => φP l.1 • V l) p = φP l1 • Y1 := plaqPT1_scale U φP V p
  have hZ2 : plaqPT2 U (fun l => φP l.1 • V l) p = φP l2 • Y2 := plaqPT2_scale U φP V p
  have hZ3 : plaqPT3 U (fun l => φP l.1 • V l) p = φP l3 • Y3 := plaqPT3_scale U φP V p
  have hZ4 : plaqPT4 U (fun l => φP l.1 • V l) p = φP l4 • Y4 := plaqPT4_scale U φP V p
  have hW1 : plaqPT1 U (fun l => φM l.1 • V l) p = φM l1 • Y1 := plaqPT1_scale U φM V p
  have hW2 : plaqPT2 U (fun l => φM l.1 • V l) p = φM l2 • Y2 := plaqPT2_scale U φM V p
  have hW3 : plaqPT3 U (fun l => φM l.1 • V l) p = φM l3 • Y3 := plaqPT3_scale U φM V p
  have hW4 : plaqPT4 U (fun l => φM l.1 • V l) p = φM l4 • Y4 := plaqPT4_scale U φM V p
  have htr_eq :
      (Matrix.trace (plaqBilinHessKernel U
          (fun l => Real.exp (α * (l.1.site 0 : ℝ)) • V l)
          (fun l => Real.exp (-α * (l.1.site 0 : ℝ)) • V l) p * Up.1)).re =
      (Matrix.trace ((φM l1 • Y1 * (φP l1 • Y1)) * Up.1)).re +
      (Matrix.trace ((φM l2 • Y2 * (φP l2 • Y2)) * Up.1)).re +
      (Matrix.trace ((φP l3 • Y3 * (φM l3 • Y3)) * Up.1)).re +
      (Matrix.trace ((φP l4 • Y4 * (φM l4 • Y4)) * Up.1)).re +
      (Matrix.trace ((φM l1 • Y1 * (φP l2 • Y2) + φP l1 • Y1 * (φM l2 • Y2)) * Up.1)).re +
      (Matrix.trace ((φM l1 • Y1 * (φP l3 • Y3) + φP l1 • Y1 * (φM l3 • Y3)) * Up.1)).re +
      (Matrix.trace ((φM l1 • Y1 * (φP l4 • Y4) + φP l1 • Y1 * (φM l4 • Y4)) * Up.1)).re +
      (Matrix.trace ((φM l2 • Y2 * (φP l3 • Y3) + φP l2 • Y2 * (φM l3 • Y3)) * Up.1)).re +
      (Matrix.trace ((φM l2 • Y2 * (φP l4 • Y4) + φP l2 • Y2 * (φM l4 • Y4)) * Up.1)).re +
      (Matrix.trace ((φM l3 • Y3 * (φP l4 • Y4) + φP l3 • Y3 * (φM l4 • Y4)) * Up.1)).re := by
    unfold plaqBilinHessKernel
    dsimp only
    rw [show (fun l : Λ.boxLinks => Real.exp (α * (l.1.site 0 : ℝ)) • V l) =
          fun l => φP l.1 • V l from rfl,
      show (fun l : Λ.boxLinks => Real.exp (-α * (l.1.site 0 : ℝ)) • V l) =
          fun l => φM l.1 • V l from rfl,
      hZ1, hZ2, hZ3, hZ4, hW1, hW2, hW3, hW4]
    exact re_trace_plaqBilinHessKernel_eq _ _ _ _ _ _ _ _ Up.1
  have habs_tr :
      |(Matrix.trace (plaqBilinHessKernel U
          (fun l => Real.exp (α * (l.1.site 0 : ℝ)) • V l)
          (fun l => Real.exp (-α * (l.1.site 0 : ℝ)) • V l) p * Up.1)).re| ≤
      ((1 + 3 * Real.exp α) / 2) *
        (g1NormSq (extendBoxVec V l1) + g1NormSq (extendBoxVec V l2) +
         g1NormSq (extendBoxVec V l3) + g1NormSq (extendBoxVec V l4)) := by
    rw [htr_eq, ← g1NormSq_plaqPT1 U hV p, ← g1NormSq_plaqPT2 U hV p,
      ← g1NormSq_plaqPT3 U hV p, ← g1NormSq_plaqPT4 U hV p]
    exact weighted_plaq_real_ineq
      (g1NormSq_nonneg_of_isInsuN hY1) (g1NormSq_nonneg_of_isInsuN hY2)
      (g1NormSq_nonneg_of_isInsuN hY3) (g1NormSq_nonneg_of_isInsuN hY4)
      (abs_re_trace_weighted_diag_le α (l1.site 0) hY1 Up)
      (abs_re_trace_weighted_diag_le α (l2.site 0) hY2 Up)
      (abs_re_trace_weighted_diag_rev_le α (l3.site 0) hY3 Up)
      (abs_re_trace_weighted_diag_rev_le α (l4.site 0) hY4 Up)
      (abs_re_trace_weighted_pair_le hα (by omega) (by omega) hY1 hY2 Up)
      (abs_re_trace_weighted_pair_le hα (by omega) (by omega) hY1 hY3 Up)
      (abs_re_trace_weighted_pair_le hα (by omega) (by omega) hY1 hY4 Up)
      (abs_re_trace_weighted_pair_le hα (by omega) (by omega) hY2 hY3 Up)
      (abs_re_trace_weighted_pair_le hα (by omega) (by omega) hY2 hY4 Up)
      (abs_re_trace_weighted_pair_le hα (by omega) (by omega) hY3 hY4 Up)
  have hN_nn : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
  rw [abs_mul, abs_neg, abs_of_nonneg hN_nn]
  refine (mul_le_mul_of_nonneg_left habs_tr hN_nn).trans_eq ?_
  ring

/-- **Global Exponentially Weighted 4D Wilson Hessian Bound** (uniform in box volume `Λ`):
    for every `β ≥ 0`, `α ≥ 0`, and coefficient field `d : Λ.boxLinks → GellMannIndex N → ℝ`:
    `|∑_{k,b,l,a} e^{2α x₀(k)} d_{k,b} d_{l,a} D_{k,b} D_{l,a} S_W(U)|
      ≤ (3 β / N) (1 + 3 e^α) ∑_{l,a} e^{2α x₀(l)} d_{l,a}²`. -/
theorem abs_weighted_wilsonHessian_le {N : ℕ} (Λ : SymmetricBox) {β α : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α) (U : FiniteBoxConfig N Λ)
    (d : Λ.boxLinks → GellMannIndex N → ℝ) :
    |∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
      Real.exp (2 * α * (k.1.site 0 : ℝ)) * d k b * d l a *
        boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U)| ≤
    (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) *
      ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        Real.exp (2 * α * (l.1.site 0 : ℝ)) * (d l a) ^ 2 := by
  let c : Λ.boxLinks → GellMannIndex N → ℝ := fun l a =>
    Real.exp (α * (l.1.site 0 : ℝ)) * d l a
  let z : Λ.boxLinks → GellMannIndex N → ℝ := fun k b =>
    Real.exp (α * (k.1.site 0 : ℝ)) * c k b
  let w : Λ.boxLinks → GellMannIndex N → ℝ := fun l a =>
    Real.exp (-α * (l.1.site 0 : ℝ)) * c l a
  let V : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun l =>
    ∑ a : GellMannIndex N, c l a • gellMann N a
  have hV : ∀ l, LoopEquations.IsInsuN (V l) := fun l =>
    isInsuN_sum_real_smul Finset.univ (c l) (gellMann N) (fun a _ => gellMann_isInsuN N a)
  have hzw : ∀ (k : Λ.boxLinks) (b : GellMannIndex N) (l : Λ.boxLinks) (a : GellMannIndex N),
      Real.exp (2 * α * (k.1.site 0 : ℝ)) * d k b * d l a = z k b * w l a := by
    intro k b l a
    have hk : Real.exp (α * (k.1.site 0 : ℝ)) * Real.exp (α * (k.1.site 0 : ℝ)) =
        Real.exp (2 * α * (k.1.site 0 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hl : Real.exp (-α * (l.1.site 0 : ℝ)) * Real.exp (α * (l.1.site 0 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp only [z, w, c]
    calc Real.exp (2 * α * (k.1.site 0 : ℝ)) * d k b * d l a
        = (Real.exp (α * (k.1.site 0 : ℝ)) * Real.exp (α * (k.1.site 0 : ℝ))) * d k b *
            ((Real.exp (-α * (l.1.site 0 : ℝ)) * Real.exp (α * (l.1.site 0 : ℝ))) * d l a) := by
          rw [hk, hl, one_mul]
      _ = _ := by ring
  have hlhs_eq :
      (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        Real.exp (2 * α * (k.1.site 0 : ℝ)) * d k b * d l a *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U)) =
      ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        z k b * w l a *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [hzw]
  rw [hlhs_eq, sum_boxLeftDerivAmb_wilsonActionAmb_eq_sum_plaq β Λ U z w]
  have hZ_eq : (fun k : Λ.boxLinks => ∑ b : GellMannIndex N, z k b • gellMann N b) =
      fun k => Real.exp (α * (k.1.site 0 : ℝ)) • V k := by
    funext k
    dsimp only [z, V]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => (smul_smul _ _ _).symm
  have hW_eq : (fun l : Λ.boxLinks => ∑ a : GellMannIndex N, w l a • gellMann N a) =
      fun l => Real.exp (-α * (l.1.site 0 : ℝ)) • V l := by
    funext l
    dsimp only [w, V]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => (smul_smul _ _ _).symm
  rw [hZ_eq, hW_eq, abs_mul, abs_of_nonneg hβ]
  have hsum_abs :
      |∑ p ∈ Λ.boxPlaquettes,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaqBilinHessKernel U
            (fun k => Real.exp (α * (k.1.site 0 : ℝ)) • V k)
            (fun l => Real.exp (-α * (l.1.site 0 : ℝ)) • V l) p *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re)| ≤
      ∑ p ∈ Λ.boxPlaquettes,
        ((1 + 3 * Real.exp α) / (2 * (N : ℝ))) *
          (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (V l) else 0) := by
    calc |∑ p ∈ Λ.boxPlaquettes, _|
        ≤ ∑ p ∈ Λ.boxPlaquettes, |-((1 : ℝ) / (N : ℝ)) * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Λ.boxPlaquettes,
            ((1 + 3 * Real.exp α) / (2 * (N : ℝ))) *
              (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (V l) else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [← sum_touching_g1NormSq Λ V p hp]
          exact abs_weighted_single_plaquette_hessian_le Λ hα U V hV p
  have hswap :
      ∑ p ∈ Λ.boxPlaquettes,
        (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (V l) else 0) ≤
      6 * ∑ l : Λ.boxLinks, g1NormSq (V l) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hcount :
        (∑ p ∈ Λ.boxPlaquettes, if plaquetteTouchesLink p l.1 then g1NormSq (V l) else 0) =
        ((touchingPlaquettes Λ l.1).card : ℝ) * g1NormSq (V l) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hcount]
    have hcard : ((touchingPlaquettes Λ l.1).card : ℝ) ≤ 6 := by
      exact_mod_cast card_touchingPlaquettes_le_six Λ l.1
    exact mul_le_mul_of_nonneg_right hcard (g1NormSq_nonneg_of_isInsuN (hV l))
  have hnorm : ∑ l : Λ.boxLinks, g1NormSq (V l) =
      ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        Real.exp (2 * α * (l.1.site 0 : ℝ)) * (d l a) ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [g1NormSq_sum_gellMann (c l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [c]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hcoeff_nn : (0 : ℝ) ≤ (1 + 3 * Real.exp α) / (2 * (N : ℝ)) := by positivity
  calc β * |∑ p ∈ Λ.boxPlaquettes, _|
      ≤ β * (((1 + 3 * Real.exp α) / (2 * (N : ℝ))) * (6 * ∑ l : Λ.boxLinks, g1NormSq (V l))) := by
        refine mul_le_mul_of_nonneg_left ?_ hβ
        calc _ ≤ ∑ p ∈ Λ.boxPlaquettes,
                ((1 + 3 * Real.exp α) / (2 * (N : ℝ))) *
                  (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (V l) else 0) :=
              hsum_abs
          _ = ((1 + 3 * Real.exp α) / (2 * (N : ℝ))) * ∑ p ∈ Λ.boxPlaquettes,
                (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (V l) else 0) := by
              rw [Finset.mul_sum]
          _ ≤ ((1 + 3 * Real.exp α) / (2 * (N : ℝ))) * (6 * ∑ l : Λ.boxLinks, g1NormSq (V l)) :=
              mul_le_mul_of_nonneg_left hswap hcoeff_nn
    _ = (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) *
          ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            Real.exp (2 * α * (l.1.site 0 : ℝ)) * (d l a) ^ 2 := by
        rw [hnorm]; ring

/-! ## 3. Weighted Witten Laplacian Coercivity & Helffer–Sjöstrand Exponential Decay -/

/-- **Pointwise Weighted Witten Commutator Identity**:
    for any link-only weight `ω : ι → ℝ`, `C³` potential `S`, and `C³` function `u`,
    the antisymmetric Lie-algebra commutator-drift terms cancel identically by total antisymmetry
    of `BakryEmerySUN.structureConst`. -/
theorem weighted_witten_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ω : ι → ℝ) {S u : BoxMatSpace ι N → ℝ} (hS : ContDiff ℝ 3 S) (hu : ContDiff ℝ 3 u)
    (V : BoxMatSpace ι N) :
    (∑ k : ι, ∑ b : GellMannIndex N,
      ω k * boxLeftDerivAmb k b u V * (-boxLeftDerivAmb k b (langevinAmb S u) V)) =
    (∑ k : ι, ∑ b : GellMannIndex N,
      ω k * boxLeftDerivAmb k b u V * (-langevinAmb S (boxLeftDerivAmb k b u) V)) +
    (∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N,
      ω k * boxLeftDerivAmb k b u V * boxLeftDerivAmb l a u V *
        boxLeftDerivAmb k b (boxLeftDerivAmb l a S) V) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hS1 : ContDiff ℝ 1 S := hS.of_le (by norm_num)
  have hLap1 : ContDiff ℝ 1 (boxLaplacianAmb u) := contDiff_boxLaplacianAmb hu (by norm_num)
  have hGamSu1 : ContDiff ℝ 1 (boxGammaBilinAmb S u) :=
    contDiff_boxGammaBilinAmb hS hu (by norm_num)
  have hDaS1 : ∀ (l : ι) (a : GellMannIndex N), ContDiff ℝ 1 (boxLeftDerivAmb l a S) := fun l a =>
    contDiff_boxLeftDerivAmb l a hS (by norm_num)
  have hDau1 : ∀ (l : ι) (a : GellMannIndex N), ContDiff ℝ 1 (boxLeftDerivAmb l a u) := fun l a =>
    contDiff_boxLeftDerivAmb l a hu (by norm_num)
  -- Per-(k, b) commutator expansion
  have hdiff : ∀ (k : ι) (b : GellMannIndex N),
      -boxLeftDerivAmb k b (langevinAmb S u) V =
      -langevinAmb S (boxLeftDerivAmb k b u) V +
      (∑ l : ι, ∑ a : GellMannIndex N,
        boxLeftDerivAmb k b (boxLeftDerivAmb l a S) V * boxLeftDerivAmb l a u V) +
      (∑ l : ι, ∑ a : GellMannIndex N,
        boxLeftDerivAmb l a S V *
          (boxLeftDerivAmb k b (boxLeftDerivAmb l a u) V -
            boxLeftDerivAmb l a (boxLeftDerivAmb k b u) V)) := by
    intro k b
    have hDlang : boxLeftDerivAmb k b (langevinAmb S u) V =
        boxLeftDerivAmb k b (boxLaplacianAmb u) V -
          boxLeftDerivAmb k b (boxGammaBilinAmb S u) V :=
      boxLeftDerivMatAmb_sub k (gellMann N b) hLap1 hGamSu1 V
    have hDgam : boxLeftDerivAmb k b (boxGammaBilinAmb S u) V =
        ∑ l : ι, ∑ a : GellMannIndex N,
          (boxLeftDerivAmb k b (boxLeftDerivAmb l a S) V * boxLeftDerivAmb l a u V +
            boxLeftDerivAmb l a S V * boxLeftDerivAmb k b (boxLeftDerivAmb l a u) V) := by
      unfold boxGammaBilinAmb
      rw [boxLeftDerivAmb, boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
        (fun l W => ∑ a : GellMannIndex N, boxLeftDerivAmb l a S W * boxLeftDerivAmb l a u W)
        (fun l _ => ContDiff.sum fun a _ => (hDaS1 l a).mul (hDau1 l a)) V]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
        (fun a W => boxLeftDerivAmb l a S W * boxLeftDerivAmb l a u W)
        (fun a _ => (hDaS1 l a).mul (hDau1 l a)) V]
      exact Finset.sum_congr rfl fun a _ =>
        boxLeftDerivMatAmb_mul k (gellMann N b) (hDaS1 l a) (hDau1 l a) V
    rw [hDlang, hDgam, ← boxLaplacianAmb_comm_boxLeftDerivAmb k b hu V]
    unfold langevinAmb boxGammaBilinAmb
    simp_rw [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  -- Commutator-drift cancellation for every link `k`
  have hcomm_zero : ∀ k : ι,
      ∑ b : GellMannIndex N, ω k * boxLeftDerivAmb k b u V *
        (∑ l : ι, ∑ a : GellMannIndex N,
          boxLeftDerivAmb l a S V *
            (boxLeftDerivAmb k b (boxLeftDerivAmb l a u) V -
              boxLeftDerivAmb l a (boxLeftDerivAmb k b u) V)) = 0 := by
    intro k
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hkl : k = l
    · subst hkl
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hsub : ∀ b : GellMannIndex N,
          ω k * boxLeftDerivAmb k b u V *
            (boxLeftDerivAmb k a S V *
              (boxLeftDerivAmb k b (boxLeftDerivAmb k a u) V -
                boxLeftDerivAmb k a (boxLeftDerivAmb k b u) V)) =
          -(ω k * boxLeftDerivAmb k a S V) *
            ∑ c : GellMannIndex N,
              structureConst N b a c * (boxLeftDerivAmb k b u V * boxLeftDerivAmb k c u V) := by
        intro b
        rw [boxLeftDerivAmb_comm_same k b a hu2 V, mul_neg, mul_neg, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hsub, ← Finset.mul_sum]
      set C : ℝ := ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          structureConst N b a c * (boxLeftDerivAmb k b u V * boxLeftDerivAmb k c u V)
      have hC : C = -C := by
        calc C = ∑ c : GellMannIndex N, ∑ b : GellMannIndex N,
                structureConst N b a c * (boxLeftDerivAmb k b u V * boxLeftDerivAmb k c u V) :=
              Finset.sum_comm
          _ = ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
                structureConst N c a b * (boxLeftDerivAmb k c u V * boxLeftDerivAmb k b u V) := rfl
          _ = ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
                -(structureConst N b a c * (boxLeftDerivAmb k b u V * boxLeftDerivAmb k c u V)) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
              rw [structureConst_swap_outer]; ring
          _ = -C := by simp only [Finset.sum_neg_distrib, C]
      have hC0 : C = 0 := by linarith
      rw [hC0, mul_zero]
    · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
      rw [boxLeftDerivAmb_comm_ne hkl b a hu2 V, sub_self, mul_zero, mul_zero]
  have hstep :
      (∑ k : ι, ∑ b : GellMannIndex N,
        ω k * boxLeftDerivAmb k b u V * (-boxLeftDerivAmb k b (langevinAmb S u) V)) =
      (∑ k : ι, ∑ b : GellMannIndex N,
        ω k * boxLeftDerivAmb k b u V * (-langevinAmb S (boxLeftDerivAmb k b u) V)) +
      (∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N,
        ω k * boxLeftDerivAmb k b u V * boxLeftDerivAmb l a u V *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a S) V) +
      (∑ k : ι, ∑ b : GellMannIndex N, ω k * boxLeftDerivAmb k b u V *
        (∑ l : ι, ∑ a : GellMannIndex N,
          boxLeftDerivAmb l a S V *
            (boxLeftDerivAmb k b (boxLeftDerivAmb l a u) V -
              boxLeftDerivAmb l a (boxLeftDerivAmb k b u) V))) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hdiff k b]
    simp_rw [Finset.mul_sum]
    have hmul : ω k * boxLeftDerivAmb k b u V *
        (∑ l : ι, ∑ a : GellMannIndex N,
          boxLeftDerivAmb k b (boxLeftDerivAmb l a S) V * boxLeftDerivAmb l a u V) =
        ∑ l : ι, ∑ a : GellMannIndex N,
          ω k * boxLeftDerivAmb k b u V * boxLeftDerivAmb l a u V *
            boxLeftDerivAmb k b (boxLeftDerivAmb l a S) V := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
    rw [mul_add, mul_add, hmul]
    simp_rw [Finset.mul_sum]
  rw [hstep, Finset.sum_eq_zero fun k _ => hcomm_zero k, add_zero]

/-- Per-link Ricci lower bound from `BakryEmerySUN.gamma2Ambient_bochner`:
    `(N / 4) ∑_b (D_{k,b} u)² ≤ ∑_{b, l, a} (D_{l,a} D_{k,b} u)²`. -/
lemma single_link_second_deriv_ge_ricci {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 1 ≤ N) {u : BoxMatSpace ι N → ℝ} (hu : ContDiff ℝ 3 u) (V : BoxMatSpace ι N) (k : ι) :
    ((N : ℝ) / 4) * ∑ b : GellMannIndex N, (boxLeftDerivAmb k b u V) ^ 2 ≤
      ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N,
        (boxLeftDerivAmb l a (boxLeftDerivAmb k b u) V) ^ 2 := by
  have hslice3 : ContDiff ℝ 3 (fun Z => u (embedLink V k Z)) :=
    hu.comp (contDiff_embedLink V k 3)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hboch := gamma2Ambient_bochner hN hslice3 (V k)
  have hsq := gamma2Ambient_eq_sum_sq hslice3 (V k)
  have hhess_nn : 0 ≤ hessFrobSqAmbient N (fun Z => u (embedLink V k Z)) (V k) := by
    unfold hessFrobSqAmbient
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hgam_eq : gammaAmbient N (fun Z => u (embedLink V k Z))
      (fun Z => u (embedLink V k Z)) (V k) =
      ∑ b : GellMannIndex N, (boxLeftDerivAmb k b u V) ^ 2 := by
    unfold gammaAmbient
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : leftDerivSUN N b (fun Z => u (embedLink V k Z)) (V k) = boxLeftDerivAmb k b u V := by
      simpa [embedLink, leftDerivSUN, boxLeftDerivAmb] using
        leftDerivMat_comp_embedLink k (gellMann N b) hu1 V (V k)
    rw [hb, sq]
  have hsum_eq :
      ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        (leftDerivSUN N a (leftDerivSUN N b (fun Z => u (embedLink V k Z))) (V k)) ^ 2 =
      ∑ b : GellMannIndex N, ∑ a : GellMannIndex N,
        (boxLeftDerivAmb k a (boxLeftDerivAmb k b u) V) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [leftDerivSUN_comp_embedLink k b hu1 V]
    have hDb1 : ContDiff ℝ 1 (boxLeftDerivAmb k b u) := contDiff_boxLeftDerivAmb k b hu (by norm_num)
    have hab := leftDerivMat_comp_embedLink k (gellMann N a) hDb1 V (V k)
    simpa [embedLink, leftDerivSUN, boxLeftDerivAmb] using congrArg (· ^ 2) hab
  rw [hsq, hsum_eq, hgam_eq] at hboch
  have hdiag : ((N : ℝ) / 4) * ∑ b : GellMannIndex N, (boxLeftDerivAmb k b u V) ^ 2 ≤
      ∑ b : GellMannIndex N, ∑ a : GellMannIndex N,
        (boxLeftDerivAmb k a (boxLeftDerivAmb k b u) V) ^ 2 := by linarith
  have hdrop :
      ∑ b : GellMannIndex N, ∑ a : GellMannIndex N,
        (boxLeftDerivAmb k a (boxLeftDerivAmb k b u) V) ^ 2 ≤
      ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N,
        (boxLeftDerivAmb l a (boxLeftDerivAmb k b u) V) ^ 2 := by
    refine Finset.sum_le_sum fun b _ => ?_
    exact Finset.single_le_sum
      (f := fun l => ∑ a : GellMannIndex N, (boxLeftDerivAmb l a (boxLeftDerivAmb k b u) V) ^ 2)
      (fun l _ => Finset.sum_nonneg fun a _ => sq_nonneg _) (Finset.mem_univ k)
  exact hdiag.trans hdrop

/-- Exponentially weighted gradient norm squared `∑_{l,a} e^{2α x₀(l)} (D_{l,a} u)²`. -/
def weightedGradSq {N : ℕ} (Λ : SymmetricBox) (α : ℝ)
    (u : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
    Real.exp (2 * α * (l.1.site 0 : ℝ)) * (boxDeriv Λ l a u U) ^ 2

/-- Exponentially weighted gradient inner product `∑_{l,a} e^{2α x₀(l)} (D_{l,a} u) (D_{l,a} F)`. -/
def weightedGradBilin {N : ℕ} (Λ : SymmetricBox) (α : ℝ)
    (u F : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
    Real.exp (2 * α * (l.1.site 0 : ℝ)) * boxDeriv Λ l a u U * boxDeriv Λ l a F U

lemma weightedGradSq_nonneg {N : ℕ} (Λ : SymmetricBox) (α : ℝ)
    (u : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) :
    0 ≤ weightedGradSq Λ α u U := by
  unfold weightedGradSq
  exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- **Weighted Witten Laplacian Coercivity Estimate** on `FiniteBoxConfig N Λ`:
    if `-L_{Λ,β} u = F - E_{Λ,β}[F]` with `u ∈ IsBoxC3` and `F ∈ IsBoxC1`, then
    `κ_α * ∫ w · ‖e^{α x₀} ∇u‖² ≤ ∫ w · ⟨e^{α x₀} ∇u, e^{α x₀} ∇F⟩`
    where `κ_α = N / 4 - (3 β / N) (1 + 3 e^α)`. -/
theorem weighted_witten_coercivity {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β α : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α)
    {F u : FiniteBoxConfig N Λ → ℝ} (hF : IsBoxC1 N Λ F) (hu : IsBoxC3 N Λ u)
    (hPoisson : ∀ U : FiniteBoxConfig N Λ,
      -wilsonLangevinOp β Λ u U =
        F U - (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
          (fun V => (F (restrictBox V) : ℂ))).re) :
    ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)) *
      ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * weightedGradSq Λ α u U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) ≤
    ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * weightedGradBilin Λ α u F U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
  rcases hF with ⟨F_amb, hF1, hExtF⟩
  rcases hu with ⟨u_amb, hu3, hExtu⟩
  have hS3 : ContDiff ℝ 3 (wilsonActionAmb (N := N) β Λ) := contDiff_wilsonActionAmb β Λ 3
  have hu1 : ContDiff ℝ 1 u_amb := hu3.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u_amb := hu3.of_le (by norm_num)
  have hLang1 : ContDiff ℝ 1 (langevinAmb (wilsonActionAmb β Λ) u_amb) :=
    contDiff_langevinAmb hS3 hu3 (by norm_num)
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) := continuous_boxWilsonWeight β Λ
  let ω : Λ.boxLinks → ℝ := fun k => Real.exp (2 * α * (k.1.site 0 : ℝ))
  -- Differentiate the Poisson equation intrinsically along every `(k, b)`
  have hDF_eq : ∀ (k : Λ.boxLinks) (b : GellMannIndex N) (U : FiniteBoxConfig N Λ),
      boxDeriv Λ k b F U =
        -boxLeftDerivAmb k b (langevinAmb (wilsonActionAmb β Λ) u_amb) (boxMatrixVal U) := by
    intro k b U
    set mF := (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => (F (restrictBox V) : ℂ))).re
    have hfun : (fun V : FiniteBoxConfig N Λ => F V - mF) =
        fun V => -wilsonLangevinOp β Λ u V := funext fun V => (hPoisson V).symm
    have hd_lhs : boxDeriv Λ k b (fun V => F V - mF) U = boxDeriv Λ k b F U := by
      rw [boxDeriv_eq_amb k b (hF1.sub contDiff_const) (fun V => by rw [hExtF V]) U,
        boxDeriv_eq_amb k b hF1 hExtF U]
      unfold boxLeftDerivAmb
      rw [boxLeftDerivMatAmb_sub k (gellMann N b) hF1 contDiff_const (boxMatrixVal U)]
      have h0 : boxLeftDerivMatAmb k (gellMann N b) (fun _ => mF) (boxMatrixVal U) = 0 := by
        unfold boxLeftDerivMatAmb; simp
      rw [h0, sub_zero]
    have hd_rhs : boxDeriv Λ k b (fun V => -wilsonLangevinOp β Λ u V) U =
        -boxLeftDerivAmb k b (langevinAmb (wilsonActionAmb β Λ) u_amb) (boxMatrixVal U) := by
      have hExtNeg : ∀ V : FiniteBoxConfig N Λ,
          -wilsonLangevinOp β Λ u V = -(langevinAmb (wilsonActionAmb β Λ) u_amb (boxMatrixVal V)) :=
        fun V => by rw [wilsonLangevinOp_eq_amb β hu2 hExtu V]
      rw [boxDeriv_eq_amb k b hLang1.neg hExtNeg U]
      unfold boxLeftDerivAmb boxLeftDerivMatAmb
      have hd := (hLang1.differentiable one_ne_zero (boxMatrixVal U)).hasFDerivAt.neg.fderiv
      change fderiv ℝ (-(langevinAmb (wilsonActionAmb β Λ) u_amb)) (boxMatrixVal U)
          (singleLinkLeftMulCLM k (gellMann N b) (boxMatrixVal U)) = _
      rw [hd]; rfl
    rw [← hd_lhs, hfun, hd_rhs]
  -- Pointwise weighted Witten identity at `boxMatrixVal U`
  have hpt : ∀ U : FiniteBoxConfig N Λ,
      weightedGradBilin Λ α u F U =
      (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
        ω k * (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U))) +
      (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ω k * boxLeftDerivAmb k b u_amb (boxMatrixVal U) *
          boxLeftDerivAmb l a u_amb (boxMatrixVal U) *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U)) := by
    intro U
    have hwit := weighted_witten_pointwise ω hS3 hu3 (boxMatrixVal U)
    have hlhs : weightedGradBilin Λ α u F U =
        ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω k * boxLeftDerivAmb k b u_amb (boxMatrixVal U) *
            (-boxLeftDerivAmb k b (langevinAmb (wilsonActionAmb β Λ) u_amb) (boxMatrixVal U)) := by
      unfold weightedGradBilin
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
      rw [boxDeriv_eq_amb k b hu1 hExtu U, hDF_eq k b U]
    have ht1 : (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω k * boxLeftDerivAmb k b u_amb (boxMatrixVal U) *
            (-langevinAmb (wilsonActionAmb β Λ) (boxLeftDerivAmb k b u_amb) (boxMatrixVal U))) =
        ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω k * (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U)) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
      have hDkb2 : ContDiff ℝ 2 (boxLeftDerivAmb k b u_amb) :=
        contDiff_boxLeftDerivAmb k b hu3 (by norm_num)
      rw [boxDeriv_eq_amb k b hu1 hExtu U,
        wilsonLangevinOp_eq_amb β hDkb2 (fun V => boxDeriv_eq_amb k b hu1 hExtu V) U]
      ring
    rw [hlhs, hwit, ht1]
  -- Continuity and integrability of the two parts
  have hT1_cont : ∀ (k : Λ.boxLinks) (b : GellMannIndex N),
      Continuous (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U))) := by
    intro k b
    have hDkb2 : ContDiff ℝ 2 (boxLeftDerivAmb k b u_amb) :=
      contDiff_boxLeftDerivAmb k b hu3 (by norm_num)
    have h1 : Continuous (boxDeriv Λ k b u) :=
      continuous_of_amb hDkb2.continuous (fun U => boxDeriv_eq_amb k b hu1 hExtu U)
    have h2 : Continuous (wilsonLangevinOp β Λ (boxDeriv Λ k b u)) :=
      continuous_of_amb
        (contDiff_langevinAmb (hS3.of_le (by norm_num)) hDkb2
          (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
        (fun U => wilsonLangevinOp_eq_amb β hDkb2 (fun V => boxDeriv_eq_amb k b hu1 hExtu V) U)
    exact hw_cont.mul (h1.mul h2.neg)
  have hT2_cont : Continuous (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U *
        ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          ω k * boxLeftDerivAmb k b u_amb (boxMatrixVal U) *
            boxLeftDerivAmb l a u_amb (boxMatrixVal U) *
            boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U)) := by
    refine hw_cont.mul (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ?_)
    have h1 := (contDiff_boxLeftDerivAmb k b hu3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous.comp
      continuous_boxMatrixVal
    have h2 := (contDiff_boxLeftDerivAmb l a hu3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous.comp
      continuous_boxMatrixVal
    have h3 := (contDiff_boxLeftDerivAmb k b (contDiff_boxLeftDerivAmb l a hS3
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.comp
      continuous_boxMatrixVal
    exact ((continuous_const.mul h1).mul h2).mul h3
  have hGamD_cont : ∀ (k : Λ.boxLinks) (b : GellMannIndex N),
      Continuous (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U * boxGamma N Λ (boxDeriv Λ k b u) U) := by
    intro k b
    have hDkb2 : ContDiff ℝ 2 (boxLeftDerivAmb k b u_amb) :=
      contDiff_boxLeftDerivAmb k b hu3 (by norm_num)
    have hDkb1 : ContDiff ℝ 1 (boxLeftDerivAmb k b u_amb) := hDkb2.of_le (by norm_num)
    have hc : Continuous (boxGamma N Λ (boxDeriv Λ k b u)) :=
      continuous_of_amb (contDiff_boxGammaAmb hDkb1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
        (fun U => boxGamma_eq_amb hDkb1 (fun V => boxDeriv_eq_amb k b hu1 hExtu V) U)
    exact hw_cont.mul hc
  -- Integrate by parts on Term 1 for each `(k, b)`
  have hibp_kb : ∀ (k : Λ.boxLinks) (b : GellMannIndex N),
      ∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U *
          (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U))
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
      ∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U * boxGamma N Λ (boxDeriv Λ k b u) U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
    intro k b
    have hDkb2 : ContDiff ℝ 2 (boxLeftDerivAmb k b u_amb) :=
      contDiff_boxLeftDerivAmb k b hu3 (by norm_num)
    have hDkb1 : ContDiff ℝ 1 (boxLeftDerivAmb k b u_amb) := hDkb2.of_le (by norm_num)
    have hExt_kb : ∀ U : FiniteBoxConfig N Λ,
        boxDeriv Λ k b u U = boxLeftDerivAmb k b u_amb (boxMatrixVal U) :=
      fun U => boxDeriv_eq_amb k b hu1 hExtu U
    have h := integral_boxWilsonWeight_mul_boxGammaBilin β Λ hDkb1 hDkb2 hExt_kb hExt_kb
    have hneg : (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U))) =
        fun U => -(boxWilsonWeight β Λ U *
          (boxDeriv Λ k b u U * wilsonLangevinOp β Λ (boxDeriv Λ k b u) U)) := by
      funext U; ring
    rw [hneg, integral_neg]
    exact h.symm
  -- Rewrite the RHS integral as `∫ w * (weighted second derivs + weighted Wilson Hessian)`
  have hT1_int_eq :
      ∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U *
          (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
            ω k * (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U)))
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
      ∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U *
          (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
            ω k * boxGamma N Λ (boxDeriv Λ k b u) U)
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
    have hrew1 : (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
            ω k * (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U)))) =
        fun U => ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω k * (boxWilsonWeight β Λ U *
            (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U))) := by
      funext U; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun b _ => by ring
    have hrew2 : (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
            ω k * boxGamma N Λ (boxDeriv Λ k b u) U)) =
        fun U => ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω k * (boxWilsonWeight β Λ U * boxGamma N Λ (boxDeriv Λ k b u) U) := by
      funext U; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [hrew1, hrew2]
    change ∫ U, (∑ k, ∑ b, _) ∂(SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) =
      ∫ U, (∑ k, ∑ b, _) ∂(SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks)
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ =>
          (integrable_real_of_continuous_box (E := Λ.boxLinks) (hT1_cont k b)).const_mul (ω k),
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ =>
          (integrable_real_of_continuous_box (E := Λ.boxLinks) (hGamD_cont k b)).const_mul (ω k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun b _ =>
          (integrable_real_of_continuous_box (E := Λ.boxLinks) (hT1_cont k b)).const_mul (ω k),
      integral_finsetSum _ fun b _ =>
          (integrable_real_of_continuous_box (E := Λ.boxLinks) (hGamD_cont k b)).const_mul (ω k)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, integral_const_mul]
    exact congrArg (ω k * ·) (hibp_kb k b)
  -- Split the integral of `weightedGradBilin`
  have hsplit_int :
      ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * weightedGradBilin Λ α u F U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
      ∫ U : FiniteBoxConfig N Λ,
        (boxWilsonWeight β Λ U *
          (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ω k * boxGamma N Λ (boxDeriv Λ k b u) U) +
         boxWilsonWeight β Λ U *
          (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            ω k * boxLeftDerivAmb k b u_amb (boxMatrixVal U) *
              boxLeftDerivAmb l a u_amb (boxMatrixVal U) *
              boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U)))
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
    have hfun : (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * weightedGradBilin Λ α u F U) =
        fun U =>
          boxWilsonWeight β Λ U *
            (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
              ω k * (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U))) +
          boxWilsonWeight β Λ U *
            (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
              ω k * boxLeftDerivAmb k b u_amb (boxMatrixVal U) *
                boxLeftDerivAmb l a u_amb (boxMatrixVal U) *
                boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U)) :=
      funext fun U => by rw [hpt U, mul_add]
    have hintT1 : Integrable (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
            ω k * (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U))))
        (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) := by
      have hc : Continuous (fun U : FiniteBoxConfig N Λ =>
          ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
            ω k * (boxWilsonWeight β Λ U *
              (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U)))) :=
        continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul (hT1_cont k b)
      have heq : (fun U : FiniteBoxConfig N Λ =>
          boxWilsonWeight β Λ U *
            (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
              ω k * (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U)))) =
          fun U => ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
            ω k * (boxWilsonWeight β Λ U *
              (boxDeriv Λ k b u U * (-wilsonLangevinOp β Λ (boxDeriv Λ k b u) U))) := by
        funext U; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun b _ => by ring
      rw [heq]; exact integrable_real_of_continuous_box (E := Λ.boxLinks) hc
    have hintGam : Integrable (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ω k * boxGamma N Λ (boxDeriv Λ k b u) U))
        (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) := by
      have hc : Continuous (fun U : FiniteBoxConfig N Λ =>
          ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
            ω k * (boxWilsonWeight β Λ U * boxGamma N Λ (boxDeriv Λ k b u) U)) :=
        continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul (hGamD_cont k b)
      have heq : (fun U : FiniteBoxConfig N Λ =>
          boxWilsonWeight β Λ U *
            (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ω k * boxGamma N Λ (boxDeriv Λ k b u) U)) =
          fun U => ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
            ω k * (boxWilsonWeight β Λ U * boxGamma N Λ (boxDeriv Λ k b u) U) := by
        funext U; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun b _ => by ring
      rw [heq]; exact integrable_real_of_continuous_box (E := Λ.boxLinks) hc
    have hintT2 : Integrable (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            ω k * boxLeftDerivAmb k b u_amb (boxMatrixVal U) *
              boxLeftDerivAmb l a u_amb (boxMatrixVal U) *
              boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U)))
        (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
      integrable_real_of_continuous_box (E := Λ.boxLinks) hT2_cont
    rw [hfun]
    change ∫ U, (_ + _) ∂(SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) =
      ∫ U, (_ + _) ∂(SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks)
    rw [integral_add hintT1 hintT2, integral_add hintGam hintT2]
    exact congrArg (· + _) hT1_int_eq
  rw [hsplit_int, ← integral_const_mul]
  -- Pointwise lower bound inside the integral
  have hwg_cont : Continuous (weightedGradSq Λ α u) := by
    unfold weightedGradSq
    refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ?_
    have hc := continuous_of_amb
      (contDiff_boxLeftDerivAmb l a hu3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous
      (fun U => boxDeriv_eq_amb l a hu1 hExtu U)
    exact continuous_const.mul (hc.pow 2)
  have hint_lhs : Integrable (fun U : FiniteBoxConfig N Λ =>
      ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)) *
        (boxWilsonWeight β Λ U * weightedGradSq Λ α u U))
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks)
      (continuous_const.mul (hw_cont.mul hwg_cont))
  have hint_rhs : Integrable (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U *
        (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ω k * boxGamma N Λ (boxDeriv Λ k b u) U) +
      boxWilsonWeight β Λ U *
        (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          ω k * boxLeftDerivAmb k b u_amb (boxMatrixVal U) *
            boxLeftDerivAmb l a u_amb (boxMatrixVal U) *
            boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U)))
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) := by
    have hc1 : Continuous (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ω k * boxGamma N Λ (boxDeriv Λ k b u) U)) := by
      have heq : (fun U : FiniteBoxConfig N Λ =>
          boxWilsonWeight β Λ U *
            (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ω k * boxGamma N Λ (boxDeriv Λ k b u) U)) =
          fun U => ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
            ω k * (boxWilsonWeight β Λ U * boxGamma N Λ (boxDeriv Λ k b u) U) := by
        funext U; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun b _ => by ring
      rw [heq]
      exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
        continuous_const.mul (hGamD_cont k b)
    exact integrable_real_of_continuous_box (E := Λ.boxLinks) (hc1.add hT2_cont)
  refine integral_mono hint_lhs hint_rhs fun U => ?_
  have hw_nn : 0 ≤ boxWilsonWeight β Λ U := (Real.exp_pos _).le
  -- Bound 1: Ricci lower bound `(N / 4) * weightedGradSq ≤ ∑ k, ω k * ∑ b, boxGamma (D_{k,b} u)`
  have hricci : ((N : ℝ) / 4) * weightedGradSq Λ α u U ≤
      ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ω k * boxGamma N Λ (boxDeriv Λ k b u) U := by
    have hwg_eq : weightedGradSq Λ α u U =
        ∑ k : Λ.boxLinks, ω k * ∑ b : GellMannIndex N,
          (boxLeftDerivAmb k b u_amb (boxMatrixVal U)) ^ 2 := by
      unfold weightedGradSq
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [boxDeriv_eq_amb k b hu1 hExtu U]
    rw [hwg_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    have hgam_eq : ∑ b : GellMannIndex N, boxGamma N Λ (boxDeriv Λ k b u) U =
        ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          (boxLeftDerivAmb l a (boxLeftDerivAmb k b u_amb) (boxMatrixVal U)) ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hDkb1 : ContDiff ℝ 1 (boxLeftDerivAmb k b u_amb) :=
        contDiff_boxLeftDerivAmb k b hu3 (by norm_num)
      rw [boxGamma_eq_amb hDkb1 (fun V => boxDeriv_eq_amb k b hu1 hExtu V) U]
      unfold boxGammaAmb boxGammaBilinAmb
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => (sq _).symm
    rw [hgam_eq]
    have hω_nn : 0 ≤ ω k := (Real.exp_pos _).le
    have hlink := single_link_second_deriv_ge_ricci (by omega) hu3 (boxMatrixVal U) k
    have hmul := mul_le_mul_of_nonneg_left hlink hω_nn
    linarith
  -- Bound 2: Weighted Wilson Hessian lower bound
  have hhess : -(((3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)) * weightedGradSq Λ α u U) ≤
      ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ω k * boxLeftDerivAmb k b u_amb (boxMatrixVal U) *
          boxLeftDerivAmb l a u_amb (boxMatrixVal U) *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U) := by
    have h := (abs_le.mp (abs_weighted_wilsonHessian_le Λ hβ hα U
      (fun l a => boxLeftDerivAmb l a u_amb (boxMatrixVal U)))).1
    have hwg_eq : weightedGradSq Λ α u U =
        ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          Real.exp (2 * α * (l.1.site 0 : ℝ)) *
            (boxLeftDerivAmb l a u_amb (boxMatrixVal U)) ^ 2 := by
      unfold weightedGradSq
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
      rw [boxDeriv_eq_amb l a hu1 hExtu U]
    rw [← hwg_eq] at h
    exact h
  have hcomb : ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)) * weightedGradSq Λ α u U ≤
      (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ω k * boxGamma N Λ (boxDeriv Λ k b u) U) +
      (∑ k : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ω k * boxLeftDerivAmb k b u_amb (boxMatrixVal U) *
          boxLeftDerivAmb l a u_amb (boxMatrixVal U) *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a (wilsonActionAmb β Λ)) (boxMatrixVal U)) := by
    linarith
  calc ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)) *
        (boxWilsonWeight β Λ U * weightedGradSq Λ α u U)
      = boxWilsonWeight β Λ U *
          (((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)) * weightedGradSq Λ α u U) := by
        ring
    _ ≤ boxWilsonWeight β Λ U * _ := mul_le_mul_of_nonneg_left hcomb hw_nn
    _ = _ := by ring

/-- Pointwise Cauchy–Schwarz bound for `weightedGradBilin α u F` using support `x₀ ≤ tF`. -/
lemma weightedGradBilin_le_of_support_le {N : ℕ} (Λ : SymmetricBox) {α : ℝ} (hα : 0 ≤ α)
    (tF : ℤ) {u F : FiniteBoxConfig N Λ → ℝ}
    (hsuppF : ∀ l : Λ.boxLinks, tF < l.1.site 0 → ∀ a U, boxDeriv Λ l a F U = 0)
    (U : FiniteBoxConfig N Λ) :
    weightedGradBilin Λ α u F U ≤
      Real.exp (α * (tF : ℝ)) *
        Real.sqrt (weightedGradSq Λ α u U) * Real.sqrt (boxGamma N Λ F U) := by
  let S := Finset.univ (α := Λ.boxLinks × GellMannIndex N)
  let x : Λ.boxLinks × GellMannIndex N → ℝ := fun p =>
    Real.exp (α * (p.1.1.site 0 : ℝ)) * boxDeriv Λ p.1 p.2 u U
  let y : Λ.boxLinks × GellMannIndex N → ℝ := fun p =>
    Real.exp (α * (p.1.1.site 0 : ℝ)) * boxDeriv Λ p.1 p.2 F U
  have hsum_eq : weightedGradBilin Λ α u F U = ∑ p ∈ S, x p * y p := by
    unfold weightedGradBilin
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [x, y]
    have hexp : Real.exp (α * (p.1.1.site 0 : ℝ)) * Real.exp (α * (p.1.1.site 0 : ℝ)) =
        Real.exp (2 * α * (p.1.1.site 0 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (2 * α * (p.1.1.site 0 : ℝ)) * boxDeriv Λ p.1 p.2 u U * boxDeriv Λ p.1 p.2 F U
        = (Real.exp (α * (p.1.1.site 0 : ℝ)) * Real.exp (α * (p.1.1.site 0 : ℝ))) *
            boxDeriv Λ p.1 p.2 u U * boxDeriv Λ p.1 p.2 F U := by rw [hexp]
      _ = _ := by ring
  have hx_eq : ∑ p ∈ S, (x p) ^ 2 = weightedGradSq Λ α u U := by
    unfold weightedGradSq
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [x]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hy_le : ∑ p ∈ S, (y p) ^ 2 ≤ Real.exp (2 * α * (tF : ℝ)) * boxGamma N Λ F U := by
    unfold boxGamma boxGammaBilin
    rw [← Fintype.sum_prod_type', Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp only [y]
    by_cases hgt : tF < p.1.1.site 0
    · rw [hsuppF p.1 hgt p.2 U]; simp
    · push Not at hgt
      have hle : (p.1.1.site 0 : ℝ) ≤ (tF : ℝ) := by exact_mod_cast hgt
      have hexp : Real.exp (2 * α * (p.1.1.site 0 : ℝ)) ≤ Real.exp (2 * α * (tF : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [mul_pow, ← Real.exp_nat_mul, ← sq]
      have hrew : (2 : ℕ) * (α * (p.1.1.site 0 : ℝ)) = 2 * α * (p.1.1.site 0 : ℝ) := by
        push_cast; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S x y
  rw [hx_eq] at hcs
  have hprod_le : (∑ p ∈ S, x p * y p) ^ 2 ≤
      weightedGradSq Λ α u U * (Real.exp (2 * α * (tF : ℝ)) * boxGamma N Λ F U) :=
    hcs.trans (mul_le_mul_of_nonneg_left hy_le (weightedGradSq_nonneg Λ α u U))
  have hsqrt : ∑ p ∈ S, x p * y p ≤
      Real.sqrt (weightedGradSq Λ α u U * (Real.exp (2 * α * (tF : ℝ)) * boxGamma N Λ F U)) := by
    calc ∑ p ∈ S, x p * y p ≤ |∑ p ∈ S, x p * y p| := le_abs_self _
      _ = Real.sqrt ((∑ p ∈ S, x p * y p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hprod_le
  rw [Real.sqrt_mul (weightedGradSq_nonneg Λ α u U),
    Real.sqrt_mul (Real.exp_pos _).le] at hsqrt
  have hexp_sq : Real.sqrt (Real.exp (2 * α * (tF : ℝ))) = Real.exp (α * (tF : ℝ)) := by
    have h2 : Real.exp (2 * α * (tF : ℝ)) = (Real.exp (α * (tF : ℝ))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hexp_sq] at hsqrt
  rw [hsum_eq]
  linarith

/-- Pointwise Cauchy–Schwarz bound for `|boxGammaBilin G u|` using support `x₀ ≥ tG`. -/
lemma abs_boxGammaBilin_le_of_support_ge {N : ℕ} (Λ : SymmetricBox) {α : ℝ} (hα : 0 ≤ α)
    (tG : ℤ) {u G : FiniteBoxConfig N Λ → ℝ}
    (hsuppG : ∀ l : Λ.boxLinks, l.1.site 0 < tG → ∀ a U, boxDeriv Λ l a G U = 0)
    (U : FiniteBoxConfig N Λ) :
    |boxGammaBilin N Λ G u U| ≤
      Real.exp (-α * (tG : ℝ)) *
        Real.sqrt (weightedGradSq Λ α u U) * Real.sqrt (boxGamma N Λ G U) := by
  let S := Finset.univ (α := Λ.boxLinks × GellMannIndex N)
  let x : Λ.boxLinks × GellMannIndex N → ℝ := fun p =>
    Real.exp (α * (p.1.1.site 0 : ℝ)) * boxDeriv Λ p.1 p.2 u U
  let y : Λ.boxLinks × GellMannIndex N → ℝ := fun p =>
    Real.exp (-α * (p.1.1.site 0 : ℝ)) * boxDeriv Λ p.1 p.2 G U
  have hsum_eq : boxGammaBilin N Λ G u U = ∑ p ∈ S, x p * y p := by
    unfold boxGammaBilin
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [x, y]
    have hexp : Real.exp (α * (p.1.1.site 0 : ℝ)) * Real.exp (-α * (p.1.1.site 0 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc boxDeriv Λ p.1 p.2 G U * boxDeriv Λ p.1 p.2 u U
        = 1 * boxDeriv Λ p.1 p.2 u U * boxDeriv Λ p.1 p.2 G U := by ring
      _ = (Real.exp (α * (p.1.1.site 0 : ℝ)) * Real.exp (-α * (p.1.1.site 0 : ℝ))) *
            boxDeriv Λ p.1 p.2 u U * boxDeriv Λ p.1 p.2 G U := by rw [hexp]
      _ = _ := by ring
  have hx_eq : ∑ p ∈ S, (x p) ^ 2 = weightedGradSq Λ α u U := by
    unfold weightedGradSq
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [x]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hy_le : ∑ p ∈ S, (y p) ^ 2 ≤ Real.exp (-2 * α * (tG : ℝ)) * boxGamma N Λ G U := by
    unfold boxGamma boxGammaBilin
    rw [← Fintype.sum_prod_type', Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp only [y]
    by_cases hlt : p.1.1.site 0 < tG
    · rw [hsuppG p.1 hlt p.2 U]; simp
    · push Not at hlt
      have hge : (tG : ℝ) ≤ (p.1.1.site 0 : ℝ) := by exact_mod_cast hlt
      have hexp : Real.exp (-2 * α * (p.1.1.site 0 : ℝ)) ≤ Real.exp (-2 * α * (tG : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [mul_pow, ← Real.exp_nat_mul, ← sq]
      have hrew : (2 : ℕ) * (-α * (p.1.1.site 0 : ℝ)) = -2 * α * (p.1.1.site 0 : ℝ) := by
        push_cast; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S x y
  rw [hx_eq] at hcs
  have hprod_le : (∑ p ∈ S, x p * y p) ^ 2 ≤
      weightedGradSq Λ α u U * (Real.exp (-2 * α * (tG : ℝ)) * boxGamma N Λ G U) :=
    hcs.trans (mul_le_mul_of_nonneg_left hy_le (weightedGradSq_nonneg Λ α u U))
  have hsqrt : |∑ p ∈ S, x p * y p| ≤
      Real.sqrt (weightedGradSq Λ α u U * (Real.exp (-2 * α * (tG : ℝ)) * boxGamma N Λ G U)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hprod_le
  rw [Real.sqrt_mul (weightedGradSq_nonneg Λ α u U),
    Real.sqrt_mul (Real.exp_pos _).le] at hsqrt
  have hexp_sq : Real.sqrt (Real.exp (-2 * α * (tG : ℝ))) = Real.exp (-α * (tG : ℝ)) := by
    have h2 : Real.exp (-2 * α * (tG : ℝ)) = (Real.exp (-α * (tG : ℝ))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hexp_sq] at hsqrt
  rw [hsum_eq]
  linarith

/-- **Main Theorem 1 — Weighted Helffer–Sjöstrand Exponential Decay on `0 ≤ β < N² / 48`**:
    for every `N ≥ 2`, finite box `Λ : SymmetricBox`, `β ≥ 0`, `α ≥ 0` with
    `κ_α := N / 4 - (3 β / N) (1 + 3 e^α) > 0`, and smooth local observables `F` (supported
    in `x₀ ≤ tF`) and `G` (supported in `x₀ ≥ tG`) with Poisson solution `u`:
    `|Re Cov_{Λ,β}(F, G)| ≤ κ_α⁻¹ exp(-α (tG - tF)) √(E_F) √(E_G)`. -/
theorem weighted_helffer_sjostrand_decay {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β α : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hκ : 0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))
    {F G u : FiniteBoxConfig N Λ → ℝ} (tF tG : ℤ)
    (hF : IsBoxC1 N Λ F) (hG : IsBoxC1 N Λ G) (hu : IsBoxC3 N Λ u)
    (hPoisson : ∀ U : FiniteBoxConfig N Λ,
      -wilsonLangevinOp β Λ u U =
        F U - (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
          (fun V => (F (restrictBox V) : ℂ))).re)
    (hsuppF : ∀ l : Λ.boxLinks, tF < l.1.site 0 → ∀ a U, boxDeriv Λ l a F U = 0)
    (hsuppG : ∀ l : Λ.boxLinks, l.1.site 0 < tG → ∀ a U, boxDeriv Λ l a G U = 0) :
    |(boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re| ≤
      ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
        Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
        Real.sqrt (boxDirichletEnergy N Λ β F) *
        Real.sqrt (boxDirichletEnergy N Λ β G) := by
  set κ := (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)
  set Z := boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ
  have hZpos : 0 < Z :=
    SUNHaar.wilsonPartitionFunction_pos (N := N) (Λ := Λ.boxLinks) β Λ.boxPlaquettes
  rcases hF with ⟨F_amb, hF1, hExtF⟩
  rcases hG with ⟨G_amb, hG1, hExtG⟩
  rcases hu with ⟨u_amb, hu3, hExtu⟩
  have hu1 : ContDiff ℝ 1 u_amb := hu3.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u_amb := hu3.of_le (by norm_num)
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) := continuous_boxWilsonWeight β Λ
  have hF_cont : Continuous F := continuous_of_amb hF1.continuous hExtF
  have hG_cont : Continuous G := continuous_of_amb hG1.continuous hExtG
  have hGamF_cont : Continuous (boxGamma N Λ F) :=
    continuous_of_amb (contDiff_boxGammaAmb hF1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxGamma_eq_amb hF1 hExtF U)
  have hGamG_cont : Continuous (boxGamma N Λ G) :=
    continuous_of_amb (contDiff_boxGammaAmb hG1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxGamma_eq_amb hG1 hExtG U)
  have hwg_cont : Continuous (weightedGradSq Λ α u) := by
    unfold weightedGradSq
    refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ?_
    have hc := continuous_of_amb
      (contDiff_boxLeftDerivAmb l a hu3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous
      (fun U => boxDeriv_eq_amb l a hu1 hExtu U)
    exact continuous_const.mul (hc.pow 2)
  have hwgb_cont : Continuous (weightedGradBilin Λ α u F) := by
    unfold weightedGradBilin
    refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ?_
    have hc1 := continuous_of_amb
      (contDiff_boxLeftDerivAmb l a hu3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous
      (fun U => boxDeriv_eq_amb l a hu1 hExtu U)
    have hc2 := continuous_of_amb
      (contDiff_boxLeftDerivAmb l a hF1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxDeriv_eq_amb l a hF1 hExtF U)
    exact (continuous_const.mul hc1).mul hc2
  have hGamGu_cont : Continuous (boxGammaBilin N Λ G u) :=
    continuous_of_amb
      (contDiff_boxGammaBilinAmb hG1 hu1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxGammaBilin_eq_amb hG1 hu1 hExtG hExtu U)
  -- Step 1: Bound `√(∫ w * weightedGradSq u)` via weighted Witten coercivity + Cauchy–Schwarz
  set Au := ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * weightedGradSq Λ α u U
    ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))
  set EF := ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGamma N Λ F U
    ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))
  set EG := ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGamma N Λ G U
    ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))
  have hAu_nn : 0 ≤ Au := integral_nonneg fun U =>
    mul_nonneg (Real.exp_pos _).le (weightedGradSq_nonneg Λ α u U)
  have hEF_nn : 0 ≤ EF := integral_nonneg fun U =>
    mul_nonneg (Real.exp_pos _).le (boxGamma_nonneg Λ F U)
  have hEG_nn : 0 ≤ EG := integral_nonneg fun U =>
    mul_nonneg (Real.exp_pos _).le (boxGamma_nonneg Λ G U)
  have hcoerc := weighted_witten_coercivity hN Λ hβ hα ⟨F_amb, hF1, hExtF⟩ ⟨u_amb, hu3, hExtu⟩
    hPoisson
  have hrhs_le :
      ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * weightedGradBilin Λ α u F U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) ≤
      Real.exp (α * (tF : ℝ)) * (Real.sqrt Au * Real.sqrt EF) := by
    have hint1 : Integrable (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U * weightedGradBilin Λ α u F U)
        (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
      integrable_real_of_continuous_box (E := Λ.boxLinks) (hw_cont.mul hwgb_cont)
    have hint2 : Integrable (fun U : FiniteBoxConfig N Λ =>
        Real.exp (α * (tF : ℝ)) *
          (boxWilsonWeight β Λ U *
            (Real.sqrt (weightedGradSq Λ α u U) * Real.sqrt (boxGamma N Λ F U))))
        (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
      integrable_real_of_continuous_box (E := Λ.boxLinks)
        (continuous_const.mul (hw_cont.mul
          ((Real.continuous_sqrt.comp hwg_cont).mul (Real.continuous_sqrt.comp hGamF_cont))))
    have hmono : ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * weightedGradBilin Λ α u F U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) ≤
        ∫ U : FiniteBoxConfig N Λ,
          Real.exp (α * (tF : ℝ)) *
            (boxWilsonWeight β Λ U *
              (Real.sqrt (weightedGradSq Λ α u U) * Real.sqrt (boxGamma N Λ F U)))
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
      refine integral_mono hint1 hint2 fun U => ?_
      have hpt := weightedGradBilin_le_of_support_le Λ hα tF (u := u) hsuppF U
      have hw_nn : 0 ≤ boxWilsonWeight β Λ U := (Real.exp_pos _).le
      calc boxWilsonWeight β Λ U * weightedGradBilin Λ α u F U
          ≤ boxWilsonWeight β Λ U * (Real.exp (α * (tF : ℝ)) *
              Real.sqrt (weightedGradSq Λ α u U) * Real.sqrt (boxGamma N Λ F U)) :=
            mul_le_mul_of_nonneg_left hpt hw_nn
        _ = _ := by ring
    rw [integral_const_mul] at hmono
    have hcs := integral_boxWilsonWeight_mul_sqrt_le β Λ hwg_cont hGamF_cont
      (weightedGradSq_nonneg Λ α u) (boxGamma_nonneg Λ F)
    exact hmono.trans (mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le)
  have hAu_bound : Real.sqrt Au ≤ κ⁻¹ * Real.exp (α * (tF : ℝ)) * Real.sqrt EF := by
    have hmain : κ * (Real.sqrt Au * Real.sqrt Au) ≤
        Real.exp (α * (tF : ℝ)) * (Real.sqrt Au * Real.sqrt EF) := by
      rw [Real.mul_self_sqrt hAu_nn]
      exact hcoerc.trans hrhs_le
    by_cases h0 : Real.sqrt Au = 0
    · rw [h0]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hκ.le) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    · have hpos : 0 < Real.sqrt Au := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hdiv : κ * Real.sqrt Au ≤ Real.exp (α * (tF : ℝ)) * Real.sqrt EF := by
        nlinarith
      have hinv := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hκ.le)
      rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at hinv
      linarith
  -- Step 2: Express `Re Cov(F, G)` as `Z⁻¹ ∫ w * boxGammaBilin G u` via Gibbs IBP
  have hcov_eq :
      (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re =
      Z⁻¹ * ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGammaBilin N Λ G u U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
    rw [re_boxWilsonCovariance_ofReal β Λ hF_cont hG_cont]
    refine congrArg (Z⁻¹ * ·) ?_
    have hibp := integral_boxWilsonWeight_mul_boxGammaBilin β Λ hG1 hu2 hExtG hExtu
    have hsub : (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          ((F U - (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => (F (restrictBox V) : ℂ))).re) * G U)) =
        fun U => -(boxWilsonWeight β Λ U * (G U * wilsonLangevinOp β Λ u U)) := by
      funext U
      rw [← hPoisson U]
      ring
    rw [hsub, integral_neg, ← hibp]
  -- Step 3: Bound `|∫ w * boxGammaBilin G u|` via support of `G` + integral Cauchy–Schwarz
  have hcov_abs_int :
      |∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGammaBilin N Λ G u U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))| ≤
      Real.exp (-α * (tG : ℝ)) * (Real.sqrt Au * Real.sqrt EG) := by
    have hint1 : Integrable (fun U : FiniteBoxConfig N Λ =>
        |boxWilsonWeight β Λ U * boxGammaBilin N Λ G u U|)
        (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
      integrable_real_of_continuous_box (E := Λ.boxLinks) (hw_cont.mul hGamGu_cont).abs
    have hint2 : Integrable (fun U : FiniteBoxConfig N Λ =>
        Real.exp (-α * (tG : ℝ)) *
          (boxWilsonWeight β Λ U *
            (Real.sqrt (weightedGradSq Λ α u U) * Real.sqrt (boxGamma N Λ G U))))
        (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
      integrable_real_of_continuous_box (E := Λ.boxLinks)
        (continuous_const.mul (hw_cont.mul
          ((Real.continuous_sqrt.comp hwg_cont).mul (Real.continuous_sqrt.comp hGamG_cont))))
    have habs_le_int :
        |∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGammaBilin N Λ G u U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))| ≤
        ∫ U : FiniteBoxConfig N Λ, |boxWilsonWeight β Λ U * boxGammaBilin N Λ G u U|
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
      abs_integral_le_integral_abs
    have hmono :
        ∫ U : FiniteBoxConfig N Λ, |boxWilsonWeight β Λ U * boxGammaBilin N Λ G u U|
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) ≤
        ∫ U : FiniteBoxConfig N Λ,
          Real.exp (-α * (tG : ℝ)) *
            (boxWilsonWeight β Λ U *
              (Real.sqrt (weightedGradSq Λ α u U) * Real.sqrt (boxGamma N Λ G U)))
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
      refine integral_mono hint1 hint2 fun U => ?_
      have hw_nn : 0 ≤ boxWilsonWeight β Λ U := (Real.exp_pos _).le
      rw [abs_mul, abs_of_nonneg hw_nn]
      have hpt := abs_boxGammaBilin_le_of_support_ge Λ hα tG (u := u) hsuppG U
      calc boxWilsonWeight β Λ U * |boxGammaBilin N Λ G u U|
          ≤ boxWilsonWeight β Λ U * (Real.exp (-α * (tG : ℝ)) *
              Real.sqrt (weightedGradSq Λ α u U) * Real.sqrt (boxGamma N Λ G U)) :=
            mul_le_mul_of_nonneg_left hpt hw_nn
        _ = _ := by ring
    rw [integral_const_mul] at hmono
    have hcs := integral_boxWilsonWeight_mul_sqrt_le β Λ hwg_cont hGamG_cont
      (weightedGradSq_nonneg Λ α u) (boxGamma_nonneg Λ G)
    exact (habs_le_int.trans hmono).trans (mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le)
  -- Step 4: Combine Steps 1–3 and convert `Z⁻¹ √EF √EG = √(Z⁻¹ EF) √(Z⁻¹ EG)`
  rw [hcov_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hZpos.le)]
  have hexp_comb : Real.exp (-α * (tG : ℝ)) * Real.exp (α * (tF : ℝ)) =
      Real.exp (-α * ((tG - tF : ℤ) : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hsqrt_F : Real.sqrt (boxDirichletEnergy N Λ β F) = Real.sqrt Z⁻¹ * Real.sqrt EF := by
    rw [boxDirichletEnergy_eq, Real.sqrt_mul (inv_nonneg.mpr hZpos.le)]
  have hsqrt_G : Real.sqrt (boxDirichletEnergy N Λ β G) = Real.sqrt Z⁻¹ * Real.sqrt EG := by
    rw [boxDirichletEnergy_eq, Real.sqrt_mul (inv_nonneg.mpr hZpos.le)]
  have hZinv_sq : Real.sqrt Z⁻¹ * Real.sqrt Z⁻¹ = Z⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr hZpos.le)
  have hstep1 :
      Z⁻¹ * |∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGammaBilin N Λ G u U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))| ≤
      Z⁻¹ * (Real.exp (-α * (tG : ℝ)) *
        ((κ⁻¹ * Real.exp (α * (tF : ℝ)) * Real.sqrt EF) * Real.sqrt EG)) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZpos.le)
    refine hcov_abs_int.trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hAu_bound (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  calc Z⁻¹ * |∫ U, boxWilsonWeight β Λ U * boxGammaBilin N Λ G u U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))|
      ≤ Z⁻¹ * (Real.exp (-α * (tG : ℝ)) *
          ((κ⁻¹ * Real.exp (α * (tF : ℝ)) * Real.sqrt EF) * Real.sqrt EG)) := hstep1
    _ = κ⁻¹ * (Real.exp (-α * (tG : ℝ)) * Real.exp (α * (tF : ℝ))) *
          ((Real.sqrt Z⁻¹ * Real.sqrt Z⁻¹) * Real.sqrt EF * Real.sqrt EG) := by
        rw [hZinv_sq]; ring
    _ = κ⁻¹ * Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
          Real.sqrt (boxDirichletEnergy N Λ β F) * Real.sqrt (boxDirichletEnergy N Λ β G) := by
        rw [hexp_comb, hsqrt_F, hsqrt_G]; ring

/-! ## 4. Osterwalder–Schrader Two-Point Exponential Decay (`Defs.wilsonOSConnectedTwoPoint`) -/

/-- A positive-time observable `F` pulled back by `Defs.timeReflectConfig` has vanishing
    link derivatives at every link with strictly positive Euclidean time `0 < l.site 0`. -/
lemma boxDeriv_timeReflect_eq_zero_of_pos {N : ℕ} (Λ : SymmetricBox)
    {F : GaugeConfig N → ℝ}
    (hpos : ∀ U V : GaugeConfig N, (∀ m : Link, 0 ≤ m.site 0 → U m = V m) → F U = F V)
    (l : Λ.boxLinks) (hl : (0 : ℤ) < l.1.site 0) (a : GellMannIndex N) (U : FiniteBoxConfig N Λ) :
    boxDeriv Λ l a (fun W => F (timeReflectConfig (extendBoxConfig W))) U = 0 := by
  unfold boxDeriv
  have hconst :
      (fun t : ℝ => F (timeReflectConfig (extendBoxConfig (perturbLink U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))))) =
      fun _ => F (timeReflectConfig (extendBoxConfig U)) := by
    funext t
    refine hpos _ _ fun m hm => ?_
    unfold timeReflectConfig
    split_ifs with hdir
    · congr 1
      have hne : (⟨timeReflectSite (shiftSite m.site 0), 0⟩ : Link) ≠ l.1 := by
        intro heq
        have h0 := congrFun (congrArg Link.site heq) 0
        simp only [timeReflectSite, shiftSite, unitStep, ↓reduceIte] at h0
        omega
      unfold extendBoxConfig
      split_ifs with hmem
      · have hne' : (⟨⟨timeReflectSite (shiftSite m.site 0), 0⟩, hmem⟩ : Λ.boxLinks) ≠ l :=
          fun h => hne (congrArg Subtype.val h)
        exact perturbLink_ne U l _ hne' _
      · rfl
    · have hne : (⟨timeReflectSite m.site, m.dir⟩ : Link) ≠ l.1 := by
        intro heq
        have h0 := congrFun (congrArg Link.site heq) 0
        simp only [timeReflectSite, ↓reduceIte] at h0
        omega
      unfold extendBoxConfig
      split_ifs with hmem
      · have hne' : (⟨⟨timeReflectSite m.site, m.dir⟩, hmem⟩ : Λ.boxLinks) ≠ l :=
          fun h => hne (congrArg Subtype.val h)
        exact perturbLink_ne U l _ hne' _
      · rfl
  rw [hconst]
  exact deriv_const 0 _

/-- A positive-time observable `F` pulled back by `Defs.timeShiftConfig n` has vanishing
    link derivatives at every link with Euclidean time `l.site 0 < n`. -/
lemma boxDeriv_timeShift_eq_zero_of_lt {N : ℕ} (Λ : SymmetricBox) (n : ℕ)
    {F : GaugeConfig N → ℝ}
    (hpos : ∀ U V : GaugeConfig N, (∀ m : Link, 0 ≤ m.site 0 → U m = V m) → F U = F V)
    (l : Λ.boxLinks) (hl : l.1.site 0 < (n : ℤ)) (a : GellMannIndex N) (U : FiniteBoxConfig N Λ) :
    boxDeriv Λ l a (fun W => F (timeShiftConfig n (extendBoxConfig W))) U = 0 := by
  unfold boxDeriv
  have hconst :
      (fun t : ℝ => F (timeShiftConfig n (extendBoxConfig (perturbLink U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))))) =
      fun _ => F (timeShiftConfig n (extendBoxConfig U)) := by
    funext t
    refine hpos _ _ fun m hm => ?_
    unfold timeShiftConfig
    have hne : (⟨timeShiftSite n m.site, m.dir⟩ : Link) ≠ l.1 := by
      intro heq
      have h0 := congrFun (congrArg Link.site heq) 0
      simp only [timeShiftSite, ↓reduceIte] at h0
      omega
    unfold extendBoxConfig
    split_ifs with hmem
    · have hne' : (⟨⟨timeShiftSite n m.site, m.dir⟩, hmem⟩ : Λ.boxLinks) ≠ l :=
        fun h => hne (congrArg Subtype.val h)
      exact perturbLink_ne U l _ hne' _
    · rfl
  rw [hconst]
  exact deriv_const 0 _

/-- **Osterwalder–Schrader Two-Point Exponential Decay** on `0 ≤ β < N² / 48` (zero boundary
    slack): direct specialization of `weighted_helffer_sjostrand_decay` to
    `Defs.wilsonOSConnectedTwoPoint` for any smooth positive-time local observable `F`. -/
theorem strong_coupling_os_twoPoint_decay {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β α : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hκ : 0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))
    (n : ℕ) {F : GaugeConfig N → ℝ}
    (hpos : ∀ U V : GaugeConfig N, (∀ m : Link, 0 ≤ m.site 0 → U m = V m) → F U = F V)
    {u : FiniteBoxConfig N Λ → ℝ}
    (hRefl : IsBoxC2 N Λ (fun W => F (timeReflectConfig (extendBoxConfig W))))
    (hShift : IsBoxC1 N Λ (fun W => F (timeShiftConfig n (extendBoxConfig W))))
    (hu : IsBoxC3 N Λ u)
    (hPoisson : ∀ U : FiniteBoxConfig N Λ,
      -wilsonLangevinOp β Λ u U =
        F (timeReflectConfig (extendBoxConfig U)) -
          (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => (F (timeReflectConfig V) : ℂ))).re) :
    |wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ))| ≤
      ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
        Real.exp (-α * (n : ℝ)) *
        Real.sqrt (boxDirichletEnergy N Λ β (fun W => F (timeReflectConfig (extendBoxConfig W)))) *
        Real.sqrt (boxDirichletEnergy N Λ β (fun W => F (timeShiftConfig n (extendBoxConfig W)))) := by
  let F_refl : FiniteBoxConfig N Λ → ℝ := fun W => F (timeReflectConfig (extendBoxConfig W))
  let F_shift : FiniteBoxConfig N Λ → ℝ := fun W => F (timeShiftConfig n (extendBoxConfig W))
  have hcov_eq :
      wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ)) =
      (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F_refl (restrictBox V) : ℂ)) (fun V => (F_shift (restrictBox V) : ℂ))).re := by
    unfold wilsonOSConnectedTwoPoint boxWilsonCovariance boxWilsonExpectation
    simp only [F_refl, F_shift, restrictBox_extendBoxConfig]
  have hPoisson' : ∀ U : FiniteBoxConfig N Λ,
      -wilsonLangevinOp β Λ u U =
        F_refl U -
          (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => (F_refl (restrictBox V) : ℂ))).re := by
    intro U
    rw [hPoisson U]
    have hexp :
        boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
          (fun V => (F (timeReflectConfig V) : ℂ)) =
        boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
          (fun V => (F_refl (restrictBox V) : ℂ)) := by
      unfold boxWilsonExpectation
      simp only [F_refl, restrictBox_extendBoxConfig]
    rw [hexp]
  rw [hcov_eq]
  have h := weighted_helffer_sjostrand_decay hN Λ hβ hα hκ (0 : ℤ) (n : ℤ)
    (isBoxC2_to_isBoxC1 hRefl) hShift hu hPoisson'
    (fun l hl a U => boxDeriv_timeReflect_eq_zero_of_pos Λ hpos l hl a U)
    (fun l hl a U => boxDeriv_timeShift_eq_zero_of_lt Λ n hpos l hl a U)
  simpa only [sub_zero, Int.cast_natCast] using h

/-! ## 5. Abstract Bauerschmidt–Bodineau–Dagallier (BBD) Multiscale Polchinski LSI Theorem -/

/-- **Grönwall Differential Inequality** for the Polchinski Fisher-information evolution
    `I'(t) ≤ -2 α_dot(t) I(t)` on `[0, ∞)`: yields `I(t) ≤ I(0) exp(-2 ∫_0^t α_dot(s) ds)`. -/
theorem bbd_gronwall_bound (I α_dot : ℝ → ℝ)
    (hI : ∀ t ≥ 0, ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * α_dot t * I t)
    (hα : Continuous α_dot) :
    ∀ t ≥ 0, I t ≤ I 0 * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s) := by
  let A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, α_dot s
  let Φ : ℝ → ℝ := fun t => Real.exp (2 * A t) * I t
  have hA : ∀ t : ℝ, HasDerivAt A (α_dot t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable 0 t)
      hα.stronglyMeasurable.stronglyMeasurableAtFilter hα.continuousAt
  have hΦ_deriv : ∀ t ≥ 0, ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht
    obtain ⟨I', hId, hIle⟩ := hI t ht
    have hE : HasDerivAt (fun s => Real.exp (2 * A s))
        (Real.exp (2 * A t) * (2 * α_dot t)) t := by
      have h := ((hA t).const_mul 2).exp
      simpa [mul_assoc] using h
    refine ⟨Real.exp (2 * A t) * (2 * α_dot t) * I t + Real.exp (2 * A t) * I',
      hE.mul hId, ?_⟩
    have hfac : Real.exp (2 * A t) * (2 * α_dot t) * I t + Real.exp (2 * A t) * I' =
        Real.exp (2 * A t) * (2 * α_dot t * I t + I') := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hΦ_cont : ContinuousOn Φ (Set.Ici 0) := fun t ht => by
    obtain ⟨d, hd, _⟩ := hΦ_deriv t ht
    exact hd.continuousAt.continuousWithinAt
  have hΦ_diff : DifferentiableOn ℝ Φ (interior (Set.Ici (0 : ℝ))) := fun t ht => by
    have ht0 : 0 ≤ t := interior_subset ht
    obtain ⟨d, hd, _⟩ := hΦ_deriv t ht0
    exact hd.differentiableAt.differentiableWithinAt
  have hΦ_nonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv Φ t ≤ 0 := fun t ht => by
    have ht0 : 0 ≤ t := interior_subset ht
    obtain ⟨d, hd, hle⟩ := hΦ_deriv t ht0
    rw [hd.deriv]
    exact hle
  have hanti : AntitoneOn Φ (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hΦ_cont hΦ_diff hΦ_nonpos
  intro t ht
  have hle : Φ t ≤ Φ 0 := hanti (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
  have hΦ0 : Φ 0 = I 0 := by
    dsimp only [Φ, A]
    simp
  rw [hΦ0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * A t)).le
  have hcancel : Real.exp (-2 * A t) * Φ t = I t := by
    dsimp only [Φ]
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : -2 * A t + 2 * A t = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  linarith

/-- **Main Theorem 2 — Abstract Bauerschmidt–Bodineau–Dagallier Multiscale Polchinski LSI**:
    if `E'(t) = -c(t) I(t)`, `E(t) → 0`, `c(t), I(t) ≥ 0`, `I'(t) ≤ -2 α_dot(t) I(t)`,
    `α_dot` is continuous, and `∫_0^∞ c(t) exp(-2 ∫_0^t α_dot(s) ds) dt = C_BBD` converges,
    then `E(0) ≤ C_BBD * I(0)`. -/
theorem bbd_multiscale_polchinski_lsi (E I c α_dot : ℝ → ℝ) (C_BBD : ℝ)
    (hE : ∀ t ≥ 0, HasDerivAt E (-(c t * I t)) t)
    (hE_lim : Filter.Tendsto E Filter.atTop (nhds 0))
    (hnn : ∀ t ≥ 0, 0 ≤ c t ∧ 0 ≤ I t)
    (hI : ∀ t ≥ 0, ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * α_dot t * I t)
    (hα : Continuous α_dot)
    (hInt : MeasureTheory.Integrable
      (fun t => c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s))
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hVal : (∫ t, c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s)
      ∂(MeasureTheory.volume.restrict (Set.Ici 0))) = C_BBD) :
    E 0 ≤ C_BBD * I 0 := by
  let g : ℝ → ℝ := fun t => c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s)
  have hgron := bbd_gronwall_bound I α_dot hI hα
  have hg_nn : ∀ t ≥ 0, 0 ≤ g t := fun t ht =>
    mul_nonneg (hnn t ht).1 (Real.exp_pos _).le
  have hprod_le : ∀ t ≥ 0, c t * I t ≤ I 0 * g t := fun t ht => by
    have h := mul_le_mul_of_nonneg_left (hgron t ht) (hnn t ht).1
    dsimp only [g]
    linarith
  have hstep : ∀ T : ℝ, 0 ≤ T → E 0 - C_BBD * I 0 ≤ E T := by
    intro T hT
    have hsub_set : Set.Ioc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := fun x hx => le_of_lt hx.1
    have hInt_on : IntegrableOn g (Set.Ici 0) volume := hInt
    have hInt_Ioc : IntegrableOn g (Set.Ioc 0 T) volume :=
      hInt_on.mono_set hsub_set
    have hdom_Ioc : IntegrableOn (fun t => I 0 * g t) (Set.Ioc 0 T) volume :=
      hInt_Ioc.const_mul (I 0)
    have hmeas_neg : AEStronglyMeasurable (fun t => -(c t * I t))
        (volume.restrict (Set.Ioc 0 T)) := by
      refine (aestronglyMeasurable_deriv E (volume.restrict (Set.Ioc 0 T))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hE t (le_of_lt ht.1)).deriv
    have hint_neg_Ioc : IntegrableOn (fun t => -(c t * I t)) (Set.Ioc 0 T) volume := by
      refine hdom_Ioc.mono' hmeas_neg ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht.1
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (hnn t ht0).1 (hnn t ht0).2)]
      exact hprod_le t ht0
    have hint_pos_Ioc : IntegrableOn (fun t => c t * I t) (Set.Ioc 0 T) volume := by
      have heq : (fun t => c t * I t) = -(fun t => -(c t * I t)) := by
        funext t; simp
      rw [heq]
      exact hint_neg_Ioc.neg
    have hint_ivl : IntervalIntegrable (fun t => -(c t * I t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_neg_Ioc
    have hftc : ∫ t in (0 : ℝ)..T, -(c t * I t) = E T - E 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) hint_ivl
      rw [Set.uIcc_of_le hT] at hx
      exact hE x hx.1
    have hsub_eq : E 0 - E T = ∫ t in Set.Ioc 0 T, c t * I t := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hT] at hftc
      linarith
    have hmono1 : ∫ t in Set.Ioc 0 T, c t * I t ≤ ∫ t in Set.Ioc 0 T, I 0 * g t := by
      refine setIntegral_mono_ae_restrict hint_pos_Ioc hdom_Ioc ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hprod_le t (le_of_lt ht.1)
    have hmono2 : ∫ t in Set.Ioc 0 T, g t ≤ ∫ t in Set.Ici (0 : ℝ), g t := by
      refine setIntegral_mono_set hInt_on ?_ (Eventually.of_forall hsub_set)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact hg_nn t ht
    have hI0_nn : 0 ≤ I 0 := (hnn 0 le_rfl).2
    rw [integral_const_mul] at hmono1
    have hbound : E 0 - E T ≤ I 0 * C_BBD := by
      rw [hsub_eq]
      calc ∫ t in Set.Ioc 0 T, c t * I t
          ≤ I 0 * ∫ t in Set.Ioc 0 T, g t := hmono1
        _ ≤ I 0 * ∫ t in Set.Ici (0 : ℝ), g t := mul_le_mul_of_nonneg_left hmono2 hI0_nn
        _ = I 0 * C_BBD := by rw [hVal]
    linarith
  have hlim_le : E 0 - C_BBD * I 0 ≤ 0 :=
    ge_of_tendsto hE_lim (Filter.eventually_atTop.mpr ⟨0, hstep⟩)
  linarith

/-- Two-regime UV/IR integrated Polchinski curvature exponent for UV curvature `-κ_UV` on `[0, T]`
    and IR convexity `+κ_IR` on `(T, ∞)`. -/
def twoRegimeExponent (T κ_UV κ_IR t : ℝ) : ℝ :=
  if t ≤ T then 2 * κ_UV * t else 2 * κ_UV * T - 2 * κ_IR * (t - T)

/-- **Closed-Form Two-Regime UV/IR BBD Integral**:
    for `T ≥ 0`, `κ_UV > 0`, `κ_IR > 0`, the BBD integral equals
    `(exp(2 κ_UV T) - 1) / (2 κ_UV) + exp(2 κ_UV T) / (2 κ_IR)`. -/
theorem bbd_two_regime_closed_form {T κ_UV κ_IR : ℝ}
    (hT : 0 ≤ T) (hUV : 0 < κ_UV) (hIR : 0 < κ_IR) :
    MeasureTheory.Integrable (fun t => Real.exp (twoRegimeExponent T κ_UV κ_IR t))
      (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
    (∫ t, Real.exp (twoRegimeExponent T κ_UV κ_IR t)
      ∂(MeasureTheory.volume.restrict (Set.Ici 0))) =
      (Real.exp (2 * κ_UV * T) - 1) / (2 * κ_UV) +
        Real.exp (2 * κ_UV * T) / (2 * κ_IR) := by
  let f : ℝ → ℝ := fun t => Real.exp (twoRegimeExponent T κ_UV κ_IR t)
  -- Region 1: `Set.Ioc 0 T`, where `f t = exp(2 κ_UV t)`
  have hEq1 : Set.EqOn f (fun t => Real.exp (2 * κ_UV * t)) (Set.Ioc 0 T) := fun t ht => by
    simp [f, twoRegimeExponent, ht.2]
  have hint1_raw : IntegrableOn (fun t => Real.exp (2 * κ_UV * t)) (Set.Ioc 0 T) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint1 : IntegrableOn f (Set.Ioc 0 T) volume :=
    hint1_raw.congr_fun hEq1.symm measurableSet_Ioc
  have hval1 : ∫ t in Set.Ioc 0 T, f t = (Real.exp (2 * κ_UV * T) - 1) / (2 * κ_UV) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hEq1, ← intervalIntegral.integral_of_le hT]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t => Real.exp (2 * κ_UV * t) / (2 * κ_UV)) (Real.exp (2 * κ_UV * x)) x := by
      intro x _
      have hd : HasDerivAt (fun t => Real.exp (2 * κ_UV * t))
          (Real.exp (2 * κ_UV * x) * (2 * κ_UV)) x := by
        have h := ((hasDerivAt_id x).const_mul (2 * κ_UV)).exp
        simpa [mul_one] using h
      have hdiv := hd.div_const (2 * κ_UV)
      have hne : 2 * κ_UV ≠ 0 := by positivity
      simpa [mul_div_cancel_right₀ _ hne] using hdiv
    have hivl : IntervalIntegrable (fun t => Real.exp (2 * κ_UV * t)) volume 0 T :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hivl]
    have h0 : 2 * κ_UV * (0 : ℝ) = 0 := by ring
    rw [h0, Real.exp_zero, sub_div]
  -- Region 2: `Set.Ioi T`, where `f t = exp(2 κ_UV T + 2 κ_IR T) * exp((-2 κ_IR) * t)`
  let C := Real.exp (2 * κ_UV * T + 2 * κ_IR * T)
  have hEq2 : Set.EqOn f (fun t => C * Real.exp ((-2 * κ_IR) * t)) (Set.Ioi T) := fun t ht => by
    have hnot : ¬ (t ≤ T) := not_le.mpr ht
    simp only [f, twoRegimeExponent, hnot, ↓reduceIte, C]
    rw [← Real.exp_add]
    congr 1; ring
  have hint2_raw : IntegrableOn (fun t => C * Real.exp ((-2 * κ_IR) * t)) (Set.Ioi T) volume :=
    (integrableOn_exp_mul_Ioi (a := -2 * κ_IR) (by linarith) T).const_mul C
  have hint2 : IntegrableOn f (Set.Ioi T) volume :=
    hint2_raw.congr_fun hEq2.symm measurableSet_Ioi
  have hval2 : ∫ t in Set.Ioi T, f t = Real.exp (2 * κ_UV * T) / (2 * κ_IR) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hEq2, integral_const_mul,
      integral_exp_mul_Ioi (a := -2 * κ_IR) (by linarith) T]
    dsimp only [C]
    have hmul : Real.exp (2 * κ_UV * T + 2 * κ_IR * T) * Real.exp ((-2 * κ_IR) * T) =
        Real.exp (2 * κ_UV * T) := by
      rw [← Real.exp_add]; congr 1; ring
    have hne : 2 * κ_IR ≠ 0 := by positivity
    calc Real.exp (2 * κ_UV * T + 2 * κ_IR * T) * (-Real.exp ((-2 * κ_IR) * T) / (-2 * κ_IR))
        = (Real.exp (2 * κ_UV * T + 2 * κ_IR * T) * Real.exp ((-2 * κ_IR) * T)) / (2 * κ_IR) := by
          field_simp [hne]
      _ = Real.exp (2 * κ_UV * T) / (2 * κ_IR) := by rw [hmul]
  -- Combine `Ioc 0 T ∪ Ioi T = Ioi 0` and pass to `Ici 0`
  have hint_Ioi : IntegrableOn f (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT]
    exact hint1.union hint2
  have hint_Ici : IntegrableOn f (Set.Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi
  refine ⟨hint_Ici, ?_⟩
  rw [integral_Ici_eq_integral_Ioi, ← Set.Ioc_union_Ioi_eq_Ioi hT,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2,
    hval1, hval2]

/-! ## 6. Canonical Gap Statement and Proof (`YM-W601`) -/

/-- **Gap YM-W601**:
    1. Weighted Helffer–Sjöstrand exponential decay `|Re Cov_{Λ,β}(F, G)| ≤ κ_α⁻¹ e^{-α(tG - tF)} √E_F √E_G`
       uniformly in `Λ : SymmetricBox` on `0 ≤ β < N² / 48` (`κ_α = N/4 - (3β/N)(1 + 3 e^α) > 0`);
    2. Direct specialization to `Defs.wilsonOSConnectedTwoPoint` for arbitrary positive-time smooth
       local observables under `Defs.timeReflectConfig` and `Defs.timeShiftConfig n`;
    3. Exact abstract Bauerschmidt–Bodineau–Dagallier multiscale Polchinski LSI theorem
       `E(0) ≤ C_BBD * I(0)` via FTC + Grönwall;
    4. Exact closed-form two-regime UV/IR BBD integral `(e^{2 κ_UV T} - 1)/(2 κ_UV) + e^{2 κ_UV T}/(2 κ_IR)`. -/
def Stmt_StrongCouplingHelfferSjostrandAndBBD : Prop :=
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β α : ℝ),
    0 ≤ β → 0 ≤ α →
    0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) →
    ∀ (F G u : FiniteBoxConfig N Λ → ℝ) (tF tG : ℤ),
      tF ≤ tG →
      IsBoxC2 N Λ F → IsBoxC1 N Λ G → IsBoxC3 N Λ u →
      (∀ U, -wilsonLangevinOp β Λ u U =
        F U - (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
          (fun V => (F (restrictBox V) : ℂ))).re) →
      (∀ l : Λ.boxLinks, tF < l.1.site 0 → ∀ a U, boxDeriv Λ l a F U = 0) →
      (∀ l : Λ.boxLinks, l.1.site 0 < tG → ∀ a U, boxDeriv Λ l a G U = 0) →
      |(boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
          (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re| ≤
        ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
          Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
          Real.sqrt (boxDirichletEnergy N Λ β F) *
          Real.sqrt (boxDirichletEnergy N Λ β G)) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β α : ℝ),
    0 ≤ β → 0 ≤ α →
    0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) →
    ∀ (n : ℕ) (F : GaugeConfig N → ℝ) (u : FiniteBoxConfig N Λ → ℝ),
      (∀ U V : GaugeConfig N, (∀ m : Link, 0 ≤ m.site 0 → U m = V m) → F U = F V) →
      IsBoxC2 N Λ (fun W => F (timeReflectConfig (extendBoxConfig W))) →
      IsBoxC1 N Λ (fun W => F (timeShiftConfig n (extendBoxConfig W))) →
      IsBoxC3 N Λ u →
      (∀ U, -wilsonLangevinOp β Λ u U =
        F (timeReflectConfig (extendBoxConfig U)) -
          (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => (F (timeReflectConfig V) : ℂ))).re) →
      |wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure N) β Λ
          (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ))| ≤
        ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
          Real.exp (-α * (n : ℝ)) *
          Real.sqrt (boxDirichletEnergy N Λ β (fun W => F (timeReflectConfig (extendBoxConfig W)))) *
          Real.sqrt (boxDirichletEnergy N Λ β (fun W => F (timeShiftConfig n (extendBoxConfig W))))) ∧
  (∀ (E I c α_dot : ℝ → ℝ) (C_BBD : ℝ),
    (∀ t ≥ 0, HasDerivAt E (-(c t * I t)) t) →
    Filter.Tendsto E Filter.atTop (nhds 0) →
    (∀ t ≥ 0, 0 ≤ c t ∧ 0 ≤ I t) →
    (∀ t ≥ 0, ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * α_dot t * I t) →
    Continuous α_dot →
    MeasureTheory.Integrable (fun t => c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s))
      (MeasureTheory.volume.restrict (Set.Ici 0)) →
    (∫ t, c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s)
      ∂(MeasureTheory.volume.restrict (Set.Ici 0))) = C_BBD →
    E 0 ≤ C_BBD * I 0) ∧
  (∀ (T κ_UV κ_IR : ℝ), 0 ≤ T → 0 < κ_UV → 0 < κ_IR →
    MeasureTheory.Integrable (fun t => Real.exp (twoRegimeExponent T κ_UV κ_IR t))
      (MeasureTheory.volume.restrict (Set.Ici 0)) ∧
    (∫ t, Real.exp (twoRegimeExponent T κ_UV κ_IR t)
      ∂(MeasureTheory.volume.restrict (Set.Ici 0))) =
      (Real.exp (2 * κ_UV * T) - 1) / (2 * κ_UV) +
        Real.exp (2 * κ_UV * T) / (2 * κ_IR))

theorem strong_coupling_helffer_sjostrand_and_bbd :
    Stmt_StrongCouplingHelfferSjostrandAndBBD := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN Λ β α hβ hα hκ F G u tF tG _ hF hG hu hP hsuppF hsuppG
    exact weighted_helffer_sjostrand_decay hN Λ hβ hα hκ tF tG
      (isBoxC2_to_isBoxC1 hF) hG hu hP hsuppF hsuppG
  · intro N hN Λ β α hβ hα hκ n F u hpos hRefl hShift hu hP
    exact strong_coupling_os_twoPoint_decay hN Λ hβ hα hκ n hpos hRefl hShift hu hP
  · intro E I c α_dot C_BBD hE hElim hnn hI hα hInt hVal
    exact bbd_multiscale_polchinski_lsi E I c α_dot C_BBD hE hElim hnn hI hα hInt hVal
  · intro T κ_UV κ_IR hT hUV hIR
    exact bbd_two_regime_closed_form hT hUV hIR

end YangMillsMassGap.Research.HelfferSjostrandDecay
