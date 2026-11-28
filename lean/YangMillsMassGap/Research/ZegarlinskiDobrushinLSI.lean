import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.LatticeSchwingerDyson
import YangMillsMassGap.Research.MultiLinkLoopEq
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.WilsonHessianBakryEmery
import YangMillsMassGap.Research.SUNHaarPoincareTensor
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong-Coupling Volume-Uniform 4D Wilson Poincaré Spectral Gap, Bakry–Émery / Holley–Stroock LSI & Herbst Concentration (`YM-W630`)

Building directly on `BakryEmerySUN` (`YM-W506`), `WilsonHessianBakryEmery` (`YM-W516`), and
`SUNHaarPoincareTensor` (`YM-W517`), this module establishes the complete finite-volume and
volume-uniform spectral-gap, logarithmic Sobolev, and sub-Gaussian concentration framework for the
4D `SU(N)` Wilson lattice Gibbs measure `boxWilsonMeasure N β Λ` on every `Λ : SymmetricBox`:

1. **Genuine 4D Wilson Gibbs Probability Measure & Operator Bridge**:
   Constructs `boxWilsonMeasure N β Λ` via `Measure.withDensity` on the compact configuration space
   `FiniteBoxConfig N Λ`, proves `IsProbabilityMeasure`, exact agreement with `Defs.boxWilsonExpectation`
   and `Defs.boxWilsonCovariance`, sharp density bounds `exp(-2 β |Λ_P|) / Z ≤ w ≤ 1 / Z`, and
   exact pointwise equality of `WilsonHessianBakryEmery.boxGamma` and `SUNHaarPoincareTensor.boxGamma`.
2. **Volume-Uniform 4D Wilson Poincaré Spectral Gap (`0 ≤ β < N² / 48`) & Finite-Box Holley–Stroock Poincaré (`β ≥ 0`)**:
   - From `WilsonHessianBakryEmery.gibbs_lichnerowicz_ineq`, proves the exact volume-uniform
     Lichnerowicz/Poincaré gap `boxWilsonVar N β Λ F ≤ (N/4 - 12 β/N)⁻¹ ∫ boxGamma F dμ_{Λ,β}`
     uniformly in `Λ : SymmetricBox` for all `N ≥ 2` and `0 ≤ β < N² / 48` (both for every
     Langevin Poisson solution `-L_{Λ,β} u = F - E[F]` with `u ∈ IsBoxC3` and unconditionally for
     every `F = wilsonLangevinOp β Λ u` with `u ∈ IsBoxC3`).
   - From `SUNHaarPoincareTensor.boxHaar_poincare_poly`, proves the unconditional finite-box
     Holley–Stroock Poincaré gap for all `β ≥ 0` and all `BoxPolyDegLe N Λ k`.
3. **Volume-Uniform Bakry–Émery Fisher-Information Dissipation & Semigroup LSI (`0 ≤ β < N² / 48`)**:
   - Proves the unconditional static Fisher-information dissipation identity
     `∫ ((L h) Γ(log h) + 2 h Γ(log h, L h / h)) dμ_{Λ,β} = -2 ∫ h · Γ₂^{Λ,β}(log h) dμ_{Λ,β}
      ≤ -2 (N/4 - 12 β/N) ∫ h · Γ(log h) dμ_{Λ,β}` for every strictly positive `h ∈ IsBoxC3 N Λ`
     (using a smooth positivity-clamping ambient extension via `Real.smoothTransition`).
   - Integrates the dissipation inequality along any smooth positive Langevin heat-semigroup flow
     `IsWilsonHeatFlow N β Λ h` via Grönwall + FTC to prove the volume-uniform Bakry–Émery LSI
     `boxEntropy (boxWilsonMeasure N β Λ) (h 0) ≤ (2 / (N/4 - 12 β/N)) ∫ boxGamma (√(h 0)) dμ_{Λ,β}`.
4. **Zero-Loss Product LSI Tensorization, Holley–Stroock Finite-Box LSI (`β ≥ 0`) & LSI ⇒ Poincaré**:
   - Proves zero-loss product tensorization of LSI from single-link `SU(N)` Haar measure to
     `FiniteBoxConfig N Λ` via Fubini entropy decomposition, Leibniz differentiation under the
     integral sign, Cauchy–Schwarz, and `√(g² + ε²)` regularization.
   - Extends `SUNHaarPoincareTensor.holley_stroock_entropy_le` to all `IsBoxC1` observables
     (including vanishing ones) to prove exact Holley–Stroock bounded-perturbation LSI on finite
     boxes `ρ_HS = ρ₀ * exp(-2 β |Λ_P|)` for all `β ≥ 0`, plus unconditional positive-observable
     entropy comparison and Rothaus/Taylor linearization `SatisfiesBoxLSI → Poincaré`.
5. **Exact Herbst Sub-Gaussian MGF & Chernoff Tail Concentration under `boxWilsonMeasure N β Λ`**:
   - Proves exact MGF bounds (both under `boxWilsonMeasure` and canonical `Defs.boxWilsonExpectation`)
     and one-sided / two-sided sub-Gaussian Chernoff tail bounds `exp(-ρ r² / (2 L²))` and
     `2 exp(-ρ r² / (2 L²))` for all Lipschitz `IsBoxC1` observables, together with the end-to-end
     Holley–Stroock + tensorization + Herbst concentration theorem for all `β ≥ 0`.
-/

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology YangMillsMassGap

namespace YangMillsMassGap.Research.ZegarlinskiDobrushinLSI

open ChatterjeeRecursion BakryEmerySUN MultiLinkLoopEq

/-! ## 1. Finite-Volume 4D Wilson Gibbs Probability Measure, Variance & Operator Compatibility -/

/-- Normalized product Haar probability measure on `FiniteBoxConfig N Λ`. -/
def boxHaarMeasure (N : ℕ) (Λ : SymmetricBox) : Measure (FiniteBoxConfig N Λ) :=
  Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)

instance instIsProbabilityMeasure_boxHaarMeasure (N : ℕ) (Λ : SymmetricBox) :
    IsProbabilityMeasure (boxHaarMeasure N Λ) := by
  unfold boxHaarMeasure
  infer_instance

/-- Normalized Radon–Nikodym density `Z_{Λ,β}⁻¹ exp(-S_W(β, Λ; U))` of the 4D Wilson Gibbs measure
    with respect to product Haar measure `boxHaarMeasure N Λ`. -/
def boxWilsonDensity (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) : ℝ :=
  (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ * boxWilsonWeight β Λ U

/-- Genuine Borel probability measure for 4D `SU(N)` Wilson lattice gauge theory on `SymmetricBox Λ`. -/
def boxWilsonMeasure (N : ℕ) (β : ℝ) (Λ : SymmetricBox) : Measure (FiniteBoxConfig N Λ) :=
  (boxHaarMeasure N Λ).withDensity (fun U => ENNReal.ofReal (boxWilsonDensity N β Λ U))

lemma boxWilsonPartitionFn_pos (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    0 < boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ :=
  SUNHaar.wilsonPartitionFunction_pos (N := N) (Λ := Λ.boxLinks) β Λ.boxPlaquettes

lemma continuous_boxWilsonDensity (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    Continuous (boxWilsonDensity N β Λ) :=
  continuous_const.mul (continuous_boxWilsonWeight β Λ)

lemma boxWilsonDensity_pos (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) :
    0 < boxWilsonDensity N β Λ U :=
  mul_pos (inv_pos.mpr (boxWilsonPartitionFn_pos N β Λ)) (Real.exp_pos _)

lemma boxWilsonDensity_nonneg (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) :
    0 ≤ boxWilsonDensity N β Λ U :=
  (boxWilsonDensity_pos N β Λ U).le

lemma integral_boxWilsonDensity_eq_one (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    ∫ U : FiniteBoxConfig N Λ, boxWilsonDensity N β Λ U ∂(boxHaarMeasure N Λ) = 1 := by
  unfold boxWilsonDensity
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (boxWilsonPartitionFn_pos N β Λ).ne'

instance instIsProbabilityMeasure_boxWilsonMeasure (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    IsProbabilityMeasure (boxWilsonMeasure N β Λ) where
  measure_univ := by
    unfold boxWilsonMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (SUNHaarPoincareTensor.integrable_of_continuous_prod (continuous_boxWilsonDensity N β Λ))
        (Eventually.of_forall (boxWilsonDensity_nonneg N β Λ)),
      integral_boxWilsonDensity_eq_one, ENNReal.ofReal_one]

/-- Exact Radon–Nikodym integral identity for `boxWilsonMeasure N β Λ`. -/
theorem integral_boxWilsonMeasure_eq_density (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (f : FiniteBoxConfig N Λ → ℝ) :
    ∫ U : FiniteBoxConfig N Λ, f U ∂(boxWilsonMeasure N β Λ) =
      ∫ U : FiniteBoxConfig N Λ, boxWilsonDensity N β Λ U * f U ∂(boxHaarMeasure N Λ) := by
  unfold boxWilsonMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun U => ENNReal.ofReal (boxWilsonDensity N β Λ U))
    (ENNReal.continuous_ofReal.comp (continuous_boxWilsonDensity N β Λ)).measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (boxWilsonDensity_nonneg N β Λ U), smul_eq_mul]

/-- Exact normalized partition-function integral identity for `boxWilsonMeasure N β Λ`. -/
theorem integral_boxWilsonMeasure_eq (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (f : FiniteBoxConfig N Λ → ℝ) :
    ∫ U : FiniteBoxConfig N Λ, f U ∂(boxWilsonMeasure N β Λ) =
      (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * f U ∂(boxHaarMeasure N Λ) := by
  rw [integral_boxWilsonMeasure_eq_density]
  unfold boxWilsonDensity
  have hmul : (fun U : FiniteBoxConfig N Λ =>
      (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ * boxWilsonWeight β Λ U * f U) =
      fun U => (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        (boxWilsonWeight β Λ U * f U) := by
    funext U; ring
  rw [hmul, integral_const_mul]

/-- Exact identification of `boxWilsonMeasure` integrals with canonical `Defs.boxWilsonExpectation`. -/
theorem integral_boxWilsonMeasure_eq_re_expectation (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (f : FiniteBoxConfig N Λ → ℝ) :
    ∫ U : FiniteBoxConfig N Λ, f U ∂(boxWilsonMeasure N β Λ) =
      (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (f (WilsonHessianBakryEmery.restrictBox V) : ℂ))).re := by
  rw [integral_boxWilsonMeasure_eq, WilsonHessianBakryEmery.re_boxWilsonExpectation_ofReal]
  rfl

/-- Variance of a real box observable under the finite-volume 4D Wilson Gibbs measure. -/
def boxWilsonVar (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (F : FiniteBoxConfig N Λ → ℝ) : ℝ :=
  ∫ U : FiniteBoxConfig N Λ,
    (F U - ∫ V : FiniteBoxConfig N Λ, F V ∂(boxWilsonMeasure N β Λ)) ^ 2
    ∂(boxWilsonMeasure N β Λ)

/-- Exact identification of `boxWilsonVar` with canonical `Defs.boxWilsonCovariance`. -/
theorem boxWilsonVar_eq_re_covariance (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : Continuous F) :
    boxWilsonVar N β Λ F =
      (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F (WilsonHessianBakryEmery.restrictBox V) : ℂ))
        (fun V => (F (WilsonHessianBakryEmery.restrictBox V) : ℂ))).re := by
  have h1 : Integrable F (boxWilsonMeasure N β Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod hF
  have h2 : Integrable (fun U => (F U) ^ 2) (boxWilsonMeasure N β Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (hF.pow 2)
  unfold boxWilsonVar
  rw [SUNHaarPoincareTensor.variance_eq_sub_sq h1 h2]
  have hprod : (fun V : GaugeConfig N =>
      star (F (WilsonHessianBakryEmery.restrictBox V) : ℂ) *
        (F (WilsonHessianBakryEmery.restrictBox V) : ℂ)) =
      fun V => (((F (WilsonHessianBakryEmery.restrictBox V)) ^ 2 : ℝ) : ℂ) := by
    funext V
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
  unfold boxWilsonCovariance
  rw [hprod]
  have hE : boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => (F (WilsonHessianBakryEmery.restrictBox V) : ℂ)) =
      ((∫ U, F U ∂(boxWilsonMeasure N β Λ) : ℝ) : ℂ) := by
    unfold boxWilsonExpectation
    have hint :
        (∫ U : FiniteBoxConfig N Λ,
          ((boxWilsonWeight β Λ U : ℂ) *
            (F (WilsonHessianBakryEmery.restrictBox (extendBoxConfig U)) : ℂ))
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) =
        ((∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * F U
          ∂(boxHaarMeasure N Λ) : ℝ) : ℂ) := by
      simp_rw [WilsonHessianBakryEmery.restrictBox_extendBoxConfig, ← Complex.ofReal_mul]
      exact integral_ofReal
    rw [hint, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← integral_boxWilsonMeasure_eq]
  have hE2 : (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => (((F (WilsonHessianBakryEmery.restrictBox V)) ^ 2 : ℝ) : ℂ))).re =
      ∫ U, (F U) ^ 2 ∂(boxWilsonMeasure N β Λ) :=
    (integral_boxWilsonMeasure_eq_re_expectation N β Λ (fun U => (F U) ^ 2)).symm
  rw [Complex.sub_re, hE2, hE]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

/-- Elementary trace bound on `SU(N)`: `|Re Tr(A)| ≤ N` for every `A ∈ SU(N)`. -/
lemma abs_re_trace_le_dim {N : ℕ} (A : SUN N) : |(Matrix.trace A.1).re| ≤ (N : ℝ) := by
  calc |(Matrix.trace A.1).re|
      ≤ ‖Matrix.trace A.1‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i : Fin N, A.1 i i‖ := rfl
    _ ≤ ∑ i : Fin N, ‖A.1 i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => SUNHaar.entry_norm_le_one_of_mem_specialUnitaryGroup A.2 i i
    _ = (N : ℝ) := by simp

/-- Sharp bounds `0 ≤ s_p(U) ≤ 2` on the Wilson plaquette density for `1 ≤ N`. -/
lemma wilsonPlaquetteDensity_bounds {N : ℕ} (hN : 1 ≤ N) (U : GaugeConfig N) (p : Plaquette) :
    0 ≤ wilsonPlaquetteDensity U p ∧ wilsonPlaquetteDensity U p ≤ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have htr := abs_le.mp (abs_re_trace_le_dim (plaquetteHolonomy U p))
  have hlo : -(1 : ℝ) ≤ ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteHolonomy U p).1).re := by
    have h1 : -((N : ℝ)) / (N : ℝ) ≤ (Matrix.trace (plaquetteHolonomy U p).1).re / (N : ℝ) :=
      div_le_div_of_nonneg_right htr.1 hNpos.le
    rw [neg_div, div_self hNpos.ne'] at h1
    linarith [show ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteHolonomy U p).1).re =
      (Matrix.trace (plaquetteHolonomy U p).1).re / (N : ℝ) by ring]
  have hhi : ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteHolonomy U p).1).re ≤ 1 := by
    have h1 : (Matrix.trace (plaquetteHolonomy U p).1).re / (N : ℝ) ≤ (N : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right htr.2 hNpos.le
    rw [div_self hNpos.ne'] at h1
    linarith [show ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteHolonomy U p).1).re =
      (Matrix.trace (plaquetteHolonomy U p).1).re / (N : ℝ) by ring]
  unfold wilsonPlaquetteDensity
  exact ⟨by linarith, by linarith⟩

/-- Sharp pointwise bounds `exp(-2 β |Λ_P|) ≤ boxWilsonWeight β Λ U ≤ 1` for `1 ≤ N`, `0 ≤ β`. -/
lemma boxWilsonWeight_bounds {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) :
    Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) ≤ boxWilsonWeight β Λ U ∧
      boxWilsonWeight β Λ U ≤ 1 := by
  have hsum_nn : 0 ≤ ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p :=
    Finset.sum_nonneg fun p _ => (wilsonPlaquetteDensity_bounds hN _ p).1
  have hsum_le :
      (∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p) ≤
        2 * (Λ.boxPlaquettes.card : ℝ) := by
    calc ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p
        ≤ ∑ _p ∈ Λ.boxPlaquettes, (2 : ℝ) :=
          Finset.sum_le_sum fun p _ => (wilsonPlaquetteDensity_bounds hN _ p).2
      _ = 2 * (Λ.boxPlaquettes.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
  have hact_nn : 0 ≤ wilsonAction β Λ.boxPlaquettes (extendBoxConfig U) :=
    mul_nonneg hβ hsum_nn
  have hact_le : wilsonAction β Λ.boxPlaquettes (extendBoxConfig U) ≤
      2 * β * (Λ.boxPlaquettes.card : ℝ) := by
    unfold wilsonAction
    have hmul := mul_le_mul_of_nonneg_left hsum_le hβ
    linarith
  unfold boxWilsonWeight
  refine ⟨Real.exp_le_exp.mpr (by linarith), ?_⟩
  calc Real.exp (-wilsonAction β Λ.boxPlaquettes (extendBoxConfig U))
      ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-- Sharp two-sided bounds on the finite-volume partition function `exp(-2 β |Λ_P|) ≤ Z ≤ 1`. -/
lemma boxWilsonPartitionFn_bounds {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) :
    Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) ≤
        boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ ∧
      boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ ≤ 1 := by
  have hint : Integrable (boxWilsonWeight (N := N) β Λ) (boxHaarMeasure N Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (continuous_boxWilsonWeight β Λ)
  constructor
  · have hle := integral_mono (integrable_const (Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ))))
      hint fun U => (boxWilsonWeight_bounds hN hβ Λ U).1
    simpa [boxWilsonPartitionFn, boxHaarMeasure, integral_const] using hle
  · have hle := integral_mono hint (integrable_const (1 : ℝ))
      fun U => (boxWilsonWeight_bounds hN hβ Λ U).2
    simpa [boxWilsonPartitionFn, boxHaarMeasure, integral_const] using hle

/-- Sharp two-sided bounds on `boxWilsonDensity N β Λ U`:
    `exp(-2 β |Λ_P|) / Z ≤ boxWilsonDensity N β Λ U ≤ 1 / Z` and hence `≤ exp(2 β |Λ_P|)`. -/
lemma boxWilsonDensity_bounds {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) :
    (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) ≤ boxWilsonDensity N β Λ U ∧
      boxWilsonDensity N β Λ U ≤ (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ := by
  have hZinv_nn : 0 ≤ (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ :=
    inv_nonneg.mpr (boxWilsonPartitionFn_pos N β Λ).le
  have hb := boxWilsonWeight_bounds hN hβ Λ U
  unfold boxWilsonDensity
  refine ⟨mul_le_mul_of_nonneg_left hb.1 hZinv_nn, ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hb.2 hZinv_nn

/-- Pointwise identity between `WilsonHessianBakryEmery.boxDeriv` and `SUNHaarPoincareTensor.boxDeriv`. -/
lemma wilson_boxDeriv_eq_tensor_boxDeriv {N : ℕ} (Λ : SymmetricBox) (l : Λ.boxLinks)
    (a : GellMannIndex N) (F : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) :
    WilsonHessianBakryEmery.boxDeriv Λ l a F U = SUNHaarPoincareTensor.boxDeriv N Λ l a F U := rfl

/-- Pointwise identity between `WilsonHessianBakryEmery.boxGamma` and `SUNHaarPoincareTensor.boxGamma`. -/
lemma wilson_boxGamma_eq_tensor_boxGamma {N : ℕ} (Λ : SymmetricBox)
    (F : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) :
    WilsonHessianBakryEmery.boxGamma N Λ F U = SUNHaarPoincareTensor.boxGamma N Λ F U := by
  unfold WilsonHessianBakryEmery.boxGamma WilsonHessianBakryEmery.boxGammaBilin
    SUNHaarPoincareTensor.boxGamma SUNHaarPoincareTensor.prodGamma
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  rw [wilson_boxDeriv_eq_tensor_boxDeriv, sq]
  rfl

/-- Any observable admitting a `C¹` ambient matrix extension satisfies `SUNHaarPoincareTensor.IsBoxC1`. -/
lemma isBoxC1_of_amb {N : ℕ} {Λ : SymmetricBox} {F : FiniteBoxConfig N Λ → ℝ}
    {F_amb : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N → ℝ}
    (hF : ContDiff ℝ 1 F_amb) (hExt : ∀ U, F U = F_amb (WilsonHessianBakryEmery.boxMatrixVal U)) :
    SUNHaarPoincareTensor.IsBoxC1 N Λ F := by
  refine ⟨WilsonHessianBakryEmery.continuous_of_amb hF.continuous hExt, fun l a => ⟨?_, fun U => ?_⟩⟩
  · have hcont := WilsonHessianBakryEmery.continuous_of_amb
      (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hF
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => WilsonHessianBakryEmery.boxDeriv_eq_amb l a hF hExt U)
    exact hcont
  · have hd := WilsonHessianBakryEmery.hasDerivAt_perturbLink_of_amb l a hF hExt U
    rw [← WilsonHessianBakryEmery.boxDeriv_eq_amb l a hF hExt U] at hd
    exact hd

/-! ## 2. Volume-Uniform 4D Wilson Poincaré Gap (`0 ≤ β < N² / 48`) & Holley–Stroock Poincaré (`β ≥ 0`) -/

/-- Pointwise Cauchy–Schwarz inequality for `boxGammaBilin`:
    `|Γ(F, G)(U)| ≤ √(Γ(F)(U)) * √(Γ(G)(U))`. -/
lemma abs_boxGammaBilin_le_sqrt_mul_sqrt {N : ℕ} (Λ : SymmetricBox)
    (F G : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) :
    |WilsonHessianBakryEmery.boxGammaBilin N Λ F G U| ≤
      Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ F U) *
        Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ G U) := by
  have hsum : WilsonHessianBakryEmery.boxGammaBilin N Λ F G U =
      ∑ p : Λ.boxLinks × GellMannIndex N,
        SUNHaarPoincareTensor.boxDeriv N Λ p.1 p.2 F U *
          SUNHaarPoincareTensor.boxDeriv N Λ p.1 p.2 G U := by
    rw [Fintype.sum_prod_type]
    rfl
  have hF : SUNHaarPoincareTensor.boxGamma N Λ F U =
      ∑ p : Λ.boxLinks × GellMannIndex N,
        (SUNHaarPoincareTensor.boxDeriv N Λ p.1 p.2 F U) ^ 2 := by
    rw [Fintype.sum_prod_type]; rfl
  have hG : SUNHaarPoincareTensor.boxGamma N Λ G U =
      ∑ p : Λ.boxLinks × GellMannIndex N,
        (SUNHaarPoincareTensor.boxDeriv N Λ p.1 p.2 G U) ^ 2 := by
    rw [Fintype.sum_prod_type]; rfl
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Λ.boxLinks × GellMannIndex N))
    (fun p => SUNHaarPoincareTensor.boxDeriv N Λ p.1 p.2 F U)
    (fun p => SUNHaarPoincareTensor.boxDeriv N Λ p.1 p.2 G U)
  rw [← hsum, ← hF, ← hG] at hcs
  have hF_nn : 0 ≤ SUNHaarPoincareTensor.boxGamma N Λ F U :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul hF_nn]
  have habs_sq : |WilsonHessianBakryEmery.boxGammaBilin N Λ F G U| ^ 2 ≤
      SUNHaarPoincareTensor.boxGamma N Λ F U * SUNHaarPoincareTensor.boxGamma N Λ G U := by
    rw [sq_abs]; exact hcs
  exact Real.le_sqrt_of_sq_le habs_sq

/-- General integral Cauchy–Schwarz inequality on a probability space for nonnegative `L¹` functions
    (via quadratic discriminant): `(∫ f g dμ)² ≤ (∫ f² dμ) (∫ g² dμ)`. -/
lemma sq_integral_mul_le_mul_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, (g x) ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hpt : ∀ x, 0 ≤ (t * f x + g x) ^ 2 := fun x => sq_nonneg _
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) + (g x) ^ 2 := by
      funext x; ring
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg hpt
    have h1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) μ := h1.add h2
    rw [hexp, integral_add h12 hg2, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at hq
      have hcalc : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hBne]
      linarith
    rw [hA0, hB0]; simp
  · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- **Exact Volume-Uniform 4D `SU(N)` Wilson Poincaré Spectral Gap (`0 ≤ β < N² / 48`)**:
    For every `N ≥ 2`, every `Λ : SymmetricBox`, every `0 ≤ β < N² / 48`, and every observable `F`
    solving `-wilsonLangevinOp β Λ u = F - E_{Λ,β}[F]` with `u ∈ IsBoxC3 N Λ`:
    `boxWilsonVar N β Λ F ≤ (N / 4 - 12 β / N)⁻¹ * ∫ boxGamma N Λ F dμ_{Λ,β}`
    with constant completely independent of box volume `|Λ|`. -/
theorem wilson_poincare_of_poisson {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) (hβ_lt : β < (N : ℝ) ^ 2 / 48)
    {F u : FiniteBoxConfig N Λ → ℝ} (hu : WilsonHessianBakryEmery.IsBoxC3 N Λ u)
    (hPoisson : ∀ U : FiniteBoxConfig N Λ,
      -WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U =
        F U - ∫ V : FiniteBoxConfig N Λ, F V ∂(boxWilsonMeasure N β Λ)) :
    boxWilsonVar N β Λ F ≤
      ((N : ℝ) / 4 - 12 * β / (N : ℝ))⁻¹ *
        ∫ U : FiniteBoxConfig N Λ,
          SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ) := by
  set κ : ℝ := (N : ℝ) / 4 - 12 * β / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hκ_pos : 0 < κ := by
    have h1 : 12 * β / (N : ℝ) < (N : ℝ) / 4 := by
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    dsimp only [κ]
    linarith
  rcases hu with ⟨u_amb, hu3, hExtU⟩
  set m : ℝ := ∫ V : FiniteBoxConfig N Λ, F V ∂(boxWilsonMeasure N β Λ)
  have hS3 : ContDiff ℝ 3 (WilsonHessianBakryEmery.wilsonActionAmb (N := N) β Λ) :=
    WilsonHessianBakryEmery.contDiff_wilsonActionAmb β Λ 3
  -- `F U = m - wilsonLangevinOp β Λ u U` automatically carries a `C¹` ambient extension.
  let F_amb : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N → ℝ :=
    fun V => m - WilsonHessianBakryEmery.langevinAmb
      (WilsonHessianBakryEmery.wilsonActionAmb β Λ) u_amb V
  have hF1 : ContDiff ℝ 1 F_amb :=
    contDiff_const.sub (WilsonHessianBakryEmery.contDiff_langevinAmb hS3 hu3 (by norm_num))
  have hExtF : ∀ U : FiniteBoxConfig N Λ, F U = F_amb (WilsonHessianBakryEmery.boxMatrixVal U) := by
    intro U
    have hL := WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β (hu3.of_le (by norm_num)) hExtU U
    have hP := hPoisson U
    dsimp only [F_amb]
    rw [← hL]
    linarith
  let F0 : FiniteBoxConfig N Λ → ℝ := fun U => F U - m
  let F0_amb : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N → ℝ := fun V => F_amb V - m
  have hF0_1 : ContDiff ℝ 1 F0_amb := hF1.sub contDiff_const
  have hExtF0 : ∀ U, F0 U = F0_amb (WilsonHessianBakryEmery.boxMatrixVal U) :=
    fun U => by simp only [F0, F0_amb, hExtF U]
  have hF0_gam : ∀ U, WilsonHessianBakryEmery.boxGammaBilin N Λ F0 u U =
      WilsonHessianBakryEmery.boxGammaBilin N Λ F u U := by
    intro U
    unfold WilsonHessianBakryEmery.boxGammaBilin
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [WilsonHessianBakryEmery.boxDeriv_eq_amb l a hF0_1 hExtF0 U,
      WilsonHessianBakryEmery.boxDeriv_eq_amb l a hF1 hExtF U]
    change WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a) (fun W => F_amb W - m) _ = _
    rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_sub l (gellMann N a) hF1 contDiff_const]
    have h0 : WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a) (fun _ => m)
        (WilsonHessianBakryEmery.boxMatrixVal U) = 0 := by
      unfold WilsonHessianBakryEmery.boxLeftDerivMatAmb
      rw [fderiv_const_apply]; rfl
    rw [h0, sub_zero]; rfl
  -- Step 1: `Var(F) = ∫ Γ(F, u) dμ_{Λ,β}` via Gibbs IBP.
  have hvar_eq_gam : boxWilsonVar N β Λ F =
      ∫ U : FiniteBoxConfig N Λ,
        WilsonHessianBakryEmery.boxGammaBilin N Λ F u U ∂(boxWilsonMeasure N β Λ) := by
    unfold boxWilsonVar
    have hpt : (fun U => (F U - m) ^ 2) =
        fun U => -(F0 U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U) := by
      funext U
      have hP := hPoisson U
      dsimp only [F0]
      rw [← hP]
      ring
    change ∫ U, (F U - m) ^ 2 ∂(boxWilsonMeasure N β Λ) = _
    rw [hpt, integral_boxWilsonMeasure_eq, integral_boxWilsonMeasure_eq]
    have hneg : (∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U * -(F0 U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U)
        ∂(boxHaarMeasure N Λ)) =
        -∫ U : FiniteBoxConfig N Λ,
          boxWilsonWeight β Λ U * (F0 U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U)
          ∂(boxHaarMeasure N Λ) := by
      have hrew : (fun U => boxWilsonWeight β Λ U *
          -(F0 U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U)) =
          fun U => -(boxWilsonWeight β Λ U *
            (F0 U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U)) := funext fun _ => by ring
      rw [hrew, integral_neg]
    rw [hneg]
    have hibp := WilsonHessianBakryEmery.integral_boxWilsonWeight_mul_boxGammaBilin β Λ
      (H := F0) (G := u) hF0_1 (hu3.of_le (by norm_num)) hExtF0 hExtU
    unfold boxHaarMeasure
    rw [← hibp]
    exact congrArg ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ * ·)
      (integral_congr_ae (Eventually.of_forall fun U => by dsimp only; rw [hF0_gam U]))
  -- Step 2: Cauchy–Schwarz: `Var(F)² ≤ (∫ Γ(F) dμ) * (∫ Γ(u) dμ)`.
  have hGamF_cont : Continuous (SUNHaarPoincareTensor.boxGamma N Λ F) := by
    have h := WilsonHessianBakryEmery.continuous_of_amb
      (WilsonHessianBakryEmery.contDiff_boxGammaAmb hF1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => WilsonHessianBakryEmery.boxGamma_eq_amb hF1 hExtF U)
    exact h.congr fun U => wilson_boxGamma_eq_tensor_boxGamma Λ F U
  have hGamU_cont : Continuous (SUNHaarPoincareTensor.boxGamma N Λ u) := by
    have h := WilsonHessianBakryEmery.continuous_of_amb
      (WilsonHessianBakryEmery.contDiff_boxGammaAmb (hu3.of_le (by norm_num))
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => WilsonHessianBakryEmery.boxGamma_eq_amb (hu3.of_le (by norm_num)) hExtU U)
    exact h.congr fun U => wilson_boxGamma_eq_tensor_boxGamma Λ u U
  have hGamFU_cont : Continuous (WilsonHessianBakryEmery.boxGammaBilin N Λ F u) :=
    WilsonHessianBakryEmery.continuous_of_amb
      (WilsonHessianBakryEmery.contDiff_boxGammaBilinAmb hF1 (hu3.of_le (by norm_num))
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => WilsonHessianBakryEmery.boxGammaBilin_eq_amb hF1 (hu3.of_le (by norm_num)) hExtF hExtU U)
  have hGamF_nn : ∀ U, 0 ≤ SUNHaarPoincareTensor.boxGamma N Λ F U :=
    fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGamU_nn : ∀ U, 0 ≤ SUNHaarPoincareTensor.boxGamma N Λ u U :=
    fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvar_nn : 0 ≤ boxWilsonVar N β Λ F := integral_nonneg fun _ => sq_nonneg _
  have hcs_var : (boxWilsonVar N β Λ F) ^ 2 ≤
      (∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ)) *
        (∫ U, SUNHaarPoincareTensor.boxGamma N Λ u U ∂(boxWilsonMeasure N β Λ)) := by
    have hle_sqrt : boxWilsonVar N β Λ F ≤
        ∫ U, Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ F U) *
          Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ u U) ∂(boxWilsonMeasure N β Λ) := by
      rw [hvar_eq_gam]
      refine integral_mono (SUNHaarPoincareTensor.integrable_of_continuous_prod hGamFU_cont)
        (SUNHaarPoincareTensor.integrable_of_continuous_prod
          ((Real.continuous_sqrt.comp hGamF_cont).mul (Real.continuous_sqrt.comp hGamU_cont)))
        fun U => (le_abs_self _).trans (abs_boxGammaBilin_le_sqrt_mul_sqrt Λ F u U)
    have hcs_int := sq_integral_mul_le_mul_integral_sq
      (μ := boxWilsonMeasure N β Λ)
      (f := fun U => Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ F U))
      (g := fun U => Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ u U))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod ((Real.continuous_sqrt.comp hGamF_cont).pow 2))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod
        ((Real.continuous_sqrt.comp hGamF_cont).mul (Real.continuous_sqrt.comp hGamU_cont)))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod ((Real.continuous_sqrt.comp hGamU_cont).pow 2))
    simp_rw [Real.sq_sqrt (hGamF_nn _), Real.sq_sqrt (hGamU_nn _)] at hcs_int
    exact (pow_le_pow_left₀ hvar_nn hle_sqrt 2).trans hcs_int
  -- Step 3: Gibbs Lichnerowicz on `u`: `κ * ∫ Γ(u) dμ ≤ ∫ (L u)² dμ = Var(F)`.
  have hlich := WilsonHessianBakryEmery.gibbs_lichnerowicz_ineq hN Λ β hβ ⟨u_amb, hu3, hExtU⟩
  have hlich' : κ * (∫ U, SUNHaarPoincareTensor.boxGamma N Λ u U ∂(boxWilsonMeasure N β Λ)) ≤
      boxWilsonVar N β Λ F := by
    have h1 : (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (WilsonHessianBakryEmery.boxGamma N Λ u (WilsonHessianBakryEmery.restrictBox V) : ℂ))).re =
        ∫ U, SUNHaarPoincareTensor.boxGamma N Λ u U ∂(boxWilsonMeasure N β Λ) := by
      rw [← integral_boxWilsonMeasure_eq_re_expectation]
      exact integral_congr_ae (Eventually.of_forall fun U => wilson_boxGamma_eq_tensor_boxGamma Λ u U)
    have h2 : (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => ((WilsonHessianBakryEmery.wilsonLangevinOp β Λ u
          (WilsonHessianBakryEmery.restrictBox V)) ^ 2 : ℂ))).re = boxWilsonVar N β Λ F := by
      simp_rw [← Complex.ofReal_pow]
      rw [← integral_boxWilsonMeasure_eq_re_expectation N β Λ
        (fun U => (WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U) ^ 2)]
      unfold boxWilsonVar
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      have hP := hPoisson U
      change (WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U) ^ 2 = (F U - m) ^ 2
      rw [← hP]
      ring
    rw [h1, h2] at hlich
    exact hlich
  -- Step 4: Combine `Var(F)² ≤ E[Γ(F)] * (κ⁻¹ * Var(F))` and cancel `Var(F)`.
  have hEF_nn : 0 ≤ ∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ) :=
    integral_nonneg hGamF_nn
  by_cases hv0 : boxWilsonVar N β Λ F = 0
  · rw [hv0]
    exact mul_nonneg (inv_nonneg.mpr hκ_pos.le) hEF_nn
  · have hv_pos : 0 < boxWilsonVar N β Λ F := lt_of_le_of_ne hvar_nn (Ne.symm hv0)
    have hmul : κ * (boxWilsonVar N β Λ F) ^ 2 ≤
        (∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ)) *
          boxWilsonVar N β Λ F := by
      calc κ * (boxWilsonVar N β Λ F) ^ 2
          ≤ κ * ((∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ)) *
              (∫ U, SUNHaarPoincareTensor.boxGamma N Λ u U ∂(boxWilsonMeasure N β Λ))) :=
            mul_le_mul_of_nonneg_left hcs_var hκ_pos.le
        _ = (∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ)) *
              (κ * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ u U ∂(boxWilsonMeasure N β Λ)) := by ring
        _ ≤ (∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ)) *
              boxWilsonVar N β Λ F := mul_le_mul_of_nonneg_left hlich' hEF_nn
    have hstep : κ * boxWilsonVar N β Λ F ≤
        ∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ) := by
      nlinarith
    have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hκ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hκ_pos.ne', one_mul] at hdiv
    exact hdiv

/-- **Unconditional Volume-Uniform Poincaré Gap on the Langevin Range (`0 ≤ β < N² / 48`)**:
    For every `N ≥ 2`, `Λ : SymmetricBox`, `0 ≤ β < N² / 48`, and EVERY `u ∈ IsBoxC3 N Λ`
    (with zero Poisson existence hypothesis), `L_{Λ,β} u` has zero Wilson mean and obeys the
    exact volume-uniform Poincaré spectral gap `(N / 4 - 12 β / N)⁻¹`. -/
theorem wilson_poincare_langevin_image {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) (hβ_lt : β < (N : ℝ) ^ 2 / 48)
    {u : FiniteBoxConfig N Λ → ℝ} (hu : WilsonHessianBakryEmery.IsBoxC3 N Λ u) :
    (∫ U : FiniteBoxConfig N Λ,
        WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U ∂(boxWilsonMeasure N β Λ) = 0) ∧
    boxWilsonVar N β Λ (WilsonHessianBakryEmery.wilsonLangevinOp β Λ u) ≤
      ((N : ℝ) / 4 - 12 * β / (N : ℝ))⁻¹ *
        ∫ U : FiniteBoxConfig N Λ,
          SUNHaarPoincareTensor.boxGamma N Λ (WilsonHessianBakryEmery.wilsonLangevinOp β Λ u) U
          ∂(boxWilsonMeasure N β Λ) := by
  rcases hu with ⟨u_amb, hu3, hExtU⟩
  have hmean0 : ∫ U : FiniteBoxConfig N Λ,
      WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U ∂(boxWilsonMeasure N β Λ) = 0 := by
    rw [integral_boxWilsonMeasure_eq]
    have hibp := WilsonHessianBakryEmery.integral_boxWilsonWeight_mul_boxGammaBilin β Λ
      (H := fun _ => (1 : ℝ)) (G := u) (H_amb := fun _ => (1 : ℝ)) (G_amb := u_amb)
      contDiff_const (hu3.of_le (by norm_num)) (fun _ => rfl) hExtU
    have hzero : ∀ U, WilsonHessianBakryEmery.boxGammaBilin N Λ (fun _ => (1 : ℝ)) u U = 0 := by
      intro U
      unfold WilsonHessianBakryEmery.boxGammaBilin
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun a _ => ?_
      have hd0 : WilsonHessianBakryEmery.boxDeriv Λ l a (fun _ => (1 : ℝ)) U = 0 := by
        unfold WilsonHessianBakryEmery.boxDeriv; simp
      rw [hd0, zero_mul]
    simp_rw [hzero, mul_zero, integral_zero, one_mul] at hibp
    have hint0 : ∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U
        ∂(boxHaarMeasure N Λ) = 0 := by
      change ∫ U, boxWilsonWeight β Λ U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0
      linarith
    rw [hint0, mul_zero]
  refine ⟨hmean0, ?_⟩
  let v : FiniteBoxConfig N Λ → ℝ := fun U => -u U
  have hv : WilsonHessianBakryEmery.IsBoxC3 N Λ v :=
    ⟨fun V => -u_amb V, hu3.neg, fun U => by simp [v, hExtU U]⟩
  have hLv : ∀ U, WilsonHessianBakryEmery.wilsonLangevinOp β Λ v U =
      -WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U := by
    intro U
    have hneg2 : ContDiff ℝ 2 (fun V : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N => -u_amb V) :=
      (hu3.of_le (by norm_num)).neg
    have h1 := WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β
      (F_amb := fun V => -u_amb V) hneg2 (fun V => congrArg Neg.neg (hExtU V)) U
    have h2 := WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β (hu3.of_le (by norm_num)) hExtU U
    rw [h1, h2]
    unfold WilsonHessianBakryEmery.langevinAmb WilsonHessianBakryEmery.boxLaplacianAmb
      WilsonHessianBakryEmery.boxSingleLinkLapAmb WilsonHessianBakryEmery.boxGammaBilinAmb
    have hDneg : ∀ (l : Λ.boxLinks) (a : GellMannIndex N) (G : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N → ℝ),
        ContDiff ℝ 1 G → ∀ V,
          WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun W => -G W) V =
            -WilsonHessianBakryEmery.boxLeftDerivAmb l a G V := by
      intro l a G hG V
      have heq : (fun W => -G W) = fun W => (-1 : ℝ) * G W := funext fun W => by ring
      rw [heq]
      change WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a) (fun W => (-1 : ℝ) * G W) V = _
      rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_const_mul l (gellMann N a) (-1) hG V]
      change (-1 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb l a G V = _
      ring
    have hLap : ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        WilsonHessianBakryEmery.boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun W => -u_amb W))
          (WilsonHessianBakryEmery.boxMatrixVal U) =
        -∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          WilsonHessianBakryEmery.boxLeftDerivAmb l a
            (WilsonHessianBakryEmery.boxLeftDerivAmb l a u_amb)
            (WilsonHessianBakryEmery.boxMatrixVal U) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfun : WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun W => -u_amb W) =
          fun W => -WilsonHessianBakryEmery.boxLeftDerivAmb l a u_amb W :=
        funext fun W => hDneg l a u_amb (hu3.of_le (by norm_num)) W
      rw [hfun, hDneg l a _ (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hu3 (by norm_num))]
    have hGam : ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        WilsonHessianBakryEmery.boxLeftDerivAmb l a (WilsonHessianBakryEmery.wilsonActionAmb β Λ)
          (WilsonHessianBakryEmery.boxMatrixVal U) *
        WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun W => -u_amb W)
          (WilsonHessianBakryEmery.boxMatrixVal U) =
        -∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          WilsonHessianBakryEmery.boxLeftDerivAmb l a (WilsonHessianBakryEmery.wilsonActionAmb β Λ)
            (WilsonHessianBakryEmery.boxMatrixVal U) *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a u_amb
            (WilsonHessianBakryEmery.boxMatrixVal U) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hDneg l a u_amb (hu3.of_le (by norm_num))]
      ring
    rw [hLap, hGam]
    ring
  exact wilson_poincare_of_poisson hN Λ hβ hβ_lt hv (fun U => by
    rw [hLv U, neg_neg, hmean0, sub_zero])

/-- Variational characterization of variance: `Var_μ(F) ≤ ∫ (F - c)² dμ` for every `c : ℝ`. -/
lemma variance_le_integral_sq_sub_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → ℝ} (hF : Integrable F μ)
    (hF2 : Integrable (fun x => (F x) ^ 2) μ) (c : ℝ) :
    ∫ x, (F x - ∫ y, F y ∂μ) ^ 2 ∂μ ≤ ∫ x, (F x - c) ^ 2 ∂μ := by
  set m := ∫ y, F y ∂μ
  have h1 : ∫ x, (F x - c) ^ 2 ∂μ = (∫ x, (F x) ^ 2 ∂μ) - 2 * c * m + c ^ 2 := by
    have hexp : (fun x => (F x - c) ^ 2) = fun x => ((F x) ^ 2 - (2 * c) * F x) + c ^ 2 := by
      funext x; ring
    have hsub : Integrable (fun x => (F x) ^ 2 - (2 * c) * F x) μ := hF2.sub (hF.const_mul (2 * c))
    rw [hexp, integral_add hsub (integrable_const (c ^ 2)),
      integral_sub hF2 (hF.const_mul (2 * c)), integral_const_mul, integral_const, probReal_univ,
      one_smul]
  rw [SUNHaarPoincareTensor.variance_eq_sub_sq hF hF2, h1]
  nlinarith [sq_nonneg (m - c)]

/-- **Unconditional Finite-Box Holley–Stroock Poincaré Spectral Gap for ALL `β ≥ 0`**:
    Combines `SUNHaarPoincareTensor.boxHaar_poincare_poly` with sharp Wilson density bounds
    to prove an unconditional spectral gap on all degree-`≤ k` box polynomials for all `N ≥ 2`,
    all `Λ : SymmetricBox`, and all `β ≥ 0`. -/
theorem wilson_poincare_holley_stroock_poly {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) (k : ℕ) (F : SUNHaarPoincareTensor.BoxPolyDegLe N Λ k) :
    boxWilsonVar N β Λ (SUNHaarPoincareTensor.evalBoxPoly F) ≤
      Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
        (4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))) *
        ∫ U : FiniteBoxConfig N Λ,
          SUNHaarPoincareTensor.boxGamma N Λ (SUNHaarPoincareTensor.evalBoxPoly F) U
          ∂(boxWilsonMeasure N β Λ) := by
  let f : FiniteBoxConfig N Λ → ℝ := SUNHaarPoincareTensor.evalBoxPoly F
  have hf_cont : Continuous f := SUNHaarPoincareTensor.continuous_evalProdMvPoly F.1
  set mH : ℝ := ∫ V : FiniteBoxConfig N Λ, f V ∂(boxHaarMeasure N Λ)
  set Z : ℝ := boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ
  have hZpos : 0 < Z := boxWilsonPartitionFn_pos N β Λ
  -- Step 1: `Var_{Λ,β}(f) ≤ ∫ (f - m_Haar)² dμ_{Λ,β} ≤ Z⁻¹ * Var_Haar(f)`.
  have hstep1 : boxWilsonVar N β Λ f ≤ Z⁻¹ * SUNHaarPoincareTensor.boxHaarVar N Λ f := by
    have hvar_le := variance_le_integral_sq_sub_const
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := boxWilsonMeasure N β Λ) hf_cont)
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := boxWilsonMeasure N β Λ) (hf_cont.pow 2)) mH
    calc boxWilsonVar N β Λ f
        ≤ ∫ U, (f U - mH) ^ 2 ∂(boxWilsonMeasure N β Λ) := hvar_le
      _ = ∫ U, boxWilsonDensity N β Λ U * (f U - mH) ^ 2 ∂(boxHaarMeasure N Λ) :=
          integral_boxWilsonMeasure_eq_density N β Λ _
      _ ≤ ∫ U, Z⁻¹ * (f U - mH) ^ 2 ∂(boxHaarMeasure N Λ) := by
          refine integral_mono
            (SUNHaarPoincareTensor.integrable_of_continuous_prod
              ((continuous_boxWilsonDensity N β Λ).mul ((hf_cont.sub continuous_const).pow 2)))
            (SUNHaarPoincareTensor.integrable_of_continuous_prod
              (continuous_const.mul ((hf_cont.sub continuous_const).pow 2))) fun U => ?_
          exact mul_le_mul_of_nonneg_right (boxWilsonDensity_bounds (by omega) hβ Λ U).2
            (sq_nonneg _)
      _ = Z⁻¹ * SUNHaarPoincareTensor.boxHaarVar N Λ f := integral_const_mul _ _
  -- Step 2: Haar Poincaré tensorization (`YM-W517`).
  have hhaar := SUNHaarPoincareTensor.boxHaar_poincare_poly hN Λ k F
  -- Step 3: Lower-bound density to pass `∫ boxGamma dμ_Haar` back to `boxWilsonMeasure`.
  have hgam_cont : Continuous (SUNHaarPoincareTensor.boxGamma N Λ f) :=
    continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
      (SUNHaarPoincareTensor.continuous_prodDeriv_evalProdMvPoly l a F.1).pow 2
  have hgam_nn : ∀ U, 0 ≤ SUNHaarPoincareTensor.boxGamma N Λ f U :=
    fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep3 : ∫ U, SUNHaarPoincareTensor.boxGamma N Λ f U ∂(boxHaarMeasure N Λ) ≤
      Z * Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
        ∫ U, SUNHaarPoincareTensor.boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ) := by
    rw [integral_boxWilsonMeasure_eq_density, ← integral_const_mul]
    refine integral_mono (SUNHaarPoincareTensor.integrable_of_continuous_prod hgam_cont)
      (SUNHaarPoincareTensor.integrable_of_continuous_prod
        (continuous_const.mul ((continuous_boxWilsonDensity N β Λ).mul hgam_cont))) fun U => ?_
    have hlo := (boxWilsonDensity_bounds (by omega) hβ Λ U).1
    have hmul := mul_le_mul_of_nonneg_left hlo
      (mul_nonneg hZpos.le (Real.exp_pos (2 * β * (Λ.boxPlaquettes.card : ℝ))).le)
    have hcancel : Z * Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
        (Z⁻¹ * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ))) = 1 := by
      have hexp : Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
          Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      calc Z * Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
            (Z⁻¹ * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)))
          = (Z * Z⁻¹) * (Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
              Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ))) := by ring
        _ = 1 * 1 := by rw [mul_inv_cancel₀ hZpos.ne', hexp]
        _ = 1 := one_mul 1
    rw [hcancel] at hmul
    calc SUNHaarPoincareTensor.boxGamma N Λ f U
        = 1 * SUNHaarPoincareTensor.boxGamma N Λ f U := (one_mul _).symm
      _ ≤ (Z * Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) * boxWilsonDensity N β Λ U) *
            SUNHaarPoincareTensor.boxGamma N Λ f U :=
          mul_le_mul_of_nonneg_right hmul (hgam_nn U)
      _ = Z * Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
            (boxWilsonDensity N β Λ U * SUNHaarPoincareTensor.boxGamma N Λ f U) := by ring
  set C_lich : ℝ := 4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))
  have hC_nn : 0 ≤ C_lich := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
    have h2 : (0 : ℝ) < (N : ℝ) ^ 2 - 2 := by nlinarith
    exact (div_pos (by linarith) (mul_pos (by linarith) h1)).le
  calc boxWilsonVar N β Λ f
      ≤ Z⁻¹ * SUNHaarPoincareTensor.boxHaarVar N Λ f := hstep1
    _ ≤ Z⁻¹ * (C_lich * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ f U ∂(boxHaarMeasure N Λ)) :=
        mul_le_mul_of_nonneg_left hhaar (inv_nonneg.mpr hZpos.le)
    _ ≤ Z⁻¹ * (C_lich * (Z * Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
          ∫ U, SUNHaarPoincareTensor.boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 hC_nn) (inv_nonneg.mpr hZpos.le)
    _ = (Z⁻¹ * Z) * (Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) * C_lich *
          ∫ U, SUNHaarPoincareTensor.boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ)) := by ring
    _ = Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) * C_lich *
          ∫ U, SUNHaarPoincareTensor.boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ) := by
        rw [inv_mul_cancel₀ hZpos.ne', one_mul]

/-! ## 3. Bakry–Émery Fisher-Information Dissipation & Volume-Uniform Semigroup LSI (`0 ≤ β < N² / 48`) -/

/-- Infinitely smooth global positivity clamp equal to the identity on `[δ, ∞)` and strictly
    bounded below by `δ / 2 > 0` everywhere on `ℝ`. -/
def smoothPositiveClamp (δ x : ℝ) : ℝ :=
  δ / 2 + Real.smoothTransition ((2 / δ) * (x - δ / 2)) * (x - δ / 2)

lemma contDiff_smoothPositiveClamp (δ : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (smoothPositiveClamp δ) := by
  unfold smoothPositiveClamp
  have hlin : ContDiff ℝ n (fun x : ℝ => (2 / δ) * (x - δ / 2)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact contDiff_const.add
    ((Real.smoothTransition.contDiff.comp hlin).mul (contDiff_id.sub contDiff_const))

lemma smoothPositiveClamp_ge_half {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    δ / 2 ≤ smoothPositiveClamp δ x := by
  unfold smoothPositiveClamp
  by_cases hx : x ≤ δ / 2
  · have harg : (2 / δ) * (x - δ / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul, add_zero]
  · push Not at hx
    have hnn : 0 ≤ Real.smoothTransition ((2 / δ) * (x - δ / 2)) * (x - δ / 2) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
    linarith

lemma smoothPositiveClamp_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 < smoothPositiveClamp δ x :=
  lt_of_lt_of_le (half_pos hδ) (smoothPositiveClamp_ge_half hδ x)

lemma smoothPositiveClamp_eq_self {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : δ ≤ x) :
    smoothPositiveClamp δ x = x := by
  unfold smoothPositiveClamp
  have hge : (1 : ℝ) ≤ (2 / δ) * (x - δ / 2) := by
    have h1 : δ / 2 ≤ x - δ / 2 := by linarith
    have h2 : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
    calc (1 : ℝ) = (2 / δ) * (δ / 2) := h2.symm
      _ ≤ (2 / δ) * (x - δ / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [Real.smoothTransition.one_of_one_le hge, one_mul]
  ring

/-- Every strictly positive `IsBoxC3` observable admits a globally strictly positive `C³`
    ambient extension on `BoxMatSpace Λ.boxLinks N`. -/
lemma exists_pos_amb_of_isBoxC3 {N : ℕ} {Λ : SymmetricBox} {h : FiniteBoxConfig N Λ → ℝ}
    (hh : WilsonHessianBakryEmery.IsBoxC3 N Λ h) (hh_pos : ∀ U, 0 < h U) :
    ∃ h_amb : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N → ℝ,
      ContDiff ℝ 3 h_amb ∧ (∀ V, 0 < h_amb V) ∧
        (∀ U, h U = h_amb (WilsonHessianBakryEmery.boxMatrixVal U)) := by
  rcases hh with ⟨h0, hh0, hExt0⟩
  have hcont : Continuous h := WilsonHessianBakryEmery.continuous_of_amb hh0.continuous hExt0
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
    ⟨fun _ => 1, Set.mem_univ _⟩ hcont.continuousOn
  set δ : ℝ := h U₀
  have hδ : 0 < δ := hh_pos U₀
  refine ⟨fun V => smoothPositiveClamp δ (h0 V),
    (contDiff_smoothPositiveClamp δ 3).comp hh0,
    fun V => smoothPositiveClamp_pos hδ (h0 V),
    fun U => ?_⟩
  dsimp only
  rw [← hExt0 U, smoothPositiveClamp_eq_self hδ (hmin (Set.mem_univ U))]

/-- Ambient chain rule for `exp ∘ G` under `boxLeftDerivMatAmb`. -/
lemma boxLeftDerivMatAmb_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ)
    {G : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ} (hG : ContDiff ℝ 1 G)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    WilsonHessianBakryEmery.boxLeftDerivMatAmb l X (fun W => Real.exp (G W)) V =
      Real.exp (G V) * WilsonHessianBakryEmery.boxLeftDerivMatAmb l X G V := by
  unfold WilsonHessianBakryEmery.boxLeftDerivMatAmb
  have hd : HasFDerivAt (fun W => Real.exp (G W))
      (Real.exp (G V) • fderiv ℝ G V) V :=
    (Real.hasDerivAt_exp (G V)).comp_hasFDerivAt V (hG.differentiable one_ne_zero V).hasFDerivAt
  rw [hd.fderiv]
  rfl

/-- Ambient second-order chain rule for `exp ∘ G` under `D_{l,a}²`. -/
lemma boxLeftDerivAmb_exp_twice {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (a : GellMannIndex N)
    {G : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ} (hG : ContDiff ℝ 2 G)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun W => Real.exp (G W))) V =
      Real.exp (G V) *
        (WilsonHessianBakryEmery.boxLeftDerivAmb l a (WilsonHessianBakryEmery.boxLeftDerivAmb l a G) V +
          (WilsonHessianBakryEmery.boxLeftDerivAmb l a G V) ^ 2) := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hexp1 : ContDiff ℝ 1 (fun W => Real.exp (G W)) := Real.contDiff_exp.comp hG1
  have hDG1 : ContDiff ℝ 1 (WilsonHessianBakryEmery.boxLeftDerivAmb l a G) :=
    WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hG (by norm_num)
  have hfirst : WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun W => Real.exp (G W)) =
      fun W => Real.exp (G W) * WilsonHessianBakryEmery.boxLeftDerivAmb l a G W :=
    funext fun W => boxLeftDerivMatAmb_exp l (gellMann N a) hG1 W
  rw [hfirst]
  change WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a)
      (fun W => Real.exp (G W) * WilsonHessianBakryEmery.boxLeftDerivAmb l a G W) V = _
  rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_mul l (gellMann N a) hexp1 hDG1 V,
    boxLeftDerivMatAmb_exp l (gellMann N a) hG1 V]
  change Real.exp (G V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a G V *
      WilsonHessianBakryEmery.boxLeftDerivAmb l a G V +
    Real.exp (G V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a
      (WilsonHessianBakryEmery.boxLeftDerivAmb l a G) V = _
  ring

/-- Exact ambient Langevin identity `L_S (exp G) = exp G * (L_S G + Γ(G))`. -/
lemma langevinAmb_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {S G : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ} (hG : ContDiff ℝ 2 G)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    WilsonHessianBakryEmery.langevinAmb S (fun W => Real.exp (G W)) V =
      Real.exp (G V) * (WilsonHessianBakryEmery.langevinAmb S G V +
        WilsonHessianBakryEmery.boxGammaAmb G V) := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hlap : WilsonHessianBakryEmery.boxLaplacianAmb (fun W => Real.exp (G W)) V =
      Real.exp (G V) * (WilsonHessianBakryEmery.boxLaplacianAmb G V +
        WilsonHessianBakryEmery.boxGammaAmb G V) := by
    unfold WilsonHessianBakryEmery.boxLaplacianAmb WilsonHessianBakryEmery.boxSingleLinkLapAmb
      WilsonHessianBakryEmery.boxGammaAmb WilsonHessianBakryEmery.boxGammaBilinAmb
    simp_rw [boxLeftDerivAmb_exp_twice _ _ hG V, ← Finset.mul_sum, Finset.sum_add_distrib, sq]
  have hgam : WilsonHessianBakryEmery.boxGammaBilinAmb S (fun W => Real.exp (G W)) V =
      Real.exp (G V) * WilsonHessianBakryEmery.boxGammaBilinAmb S G V := by
    unfold WilsonHessianBakryEmery.boxGammaBilinAmb
    have hterm : ∀ (l : ι) (a : GellMannIndex N),
        WilsonHessianBakryEmery.boxLeftDerivAmb l a S V *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun W => Real.exp (G W)) V =
        Real.exp (G V) * (WilsonHessianBakryEmery.boxLeftDerivAmb l a S V *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a G V) := fun l a => by
      change WilsonHessianBakryEmery.boxLeftDerivAmb l a S V *
          WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a) (fun W => Real.exp (G W)) V = _
      rw [boxLeftDerivMatAmb_exp l (gellMann N a) hG1 V]
      change WilsonHessianBakryEmery.boxLeftDerivAmb l a S V *
          (Real.exp (G V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a G V) = _
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  unfold WilsonHessianBakryEmery.langevinAmb
  rw [hlap, hgam]
  ring

/-- Pointwise identity `boxGamma (√h) = (1/4) h * boxGamma (log h)` for strictly positive `C¹` `h`. -/
lemma four_mul_boxGamma_sqrt_eq {N : ℕ} {Λ : SymmetricBox} {h : FiniteBoxConfig N Λ → ℝ}
    (hh : SUNHaarPoincareTensor.IsBoxC1 N Λ h) (hh_pos : ∀ U, 0 < h U) (U : FiniteBoxConfig N Λ) :
    4 * SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.sqrt (h V)) U =
      h U * SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h V)) U := by
  have hchain : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
      4 * (SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => Real.sqrt (h V)) U) ^ 2 =
        h U * (SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => Real.log (h V)) U) ^ 2 := by
    intro l a
    have hd := (hh.2 l a).2 U
    have h0 : Function.update U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U l) = U := by
      funext k
      by_cases hk : k = l
      · subst hk; simp [MultiLinkLoopEq.expSU_zero]
      · simp [hk]
    have hpos0 : h (Function.update U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U l)) ≠ 0 := by
      rw [h0]; exact (hh_pos U).ne'
    have hdsqrt := hd.sqrt hpos0
    have hdlog := hd.log hpos0
    rw [h0] at hdsqrt hdlog
    have hsq : SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => Real.sqrt (h V)) U =
        SUNHaarPoincareTensor.boxDeriv N Λ l a h U / (2 * Real.sqrt (h U)) := hdsqrt.deriv
    have hlg : SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => Real.log (h V)) U =
        SUNHaarPoincareTensor.boxDeriv N Λ l a h U / h U := hdlog.deriv
    rw [hsq, hlg]
    have hpos := hh_pos U
    have hsq2 : (2 * Real.sqrt (h U)) ^ 2 = 4 * h U := by
      rw [mul_pow, Real.sq_sqrt hpos.le]; norm_num
    rw [div_pow, div_pow, hsq2, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  unfold SUNHaarPoincareTensor.boxGamma SUNHaarPoincareTensor.prodGamma
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => hchain l a

/-- Fisher information functional `I_{Λ,β}(h) = ∫ h · Γ(log h) dμ_{Λ,β}` for the 4D Wilson Gibbs
    measure (equals `4 ∫ Γ(√h) dμ_{Λ,β}` for strictly positive `C¹` `h`). -/
def boxWilsonFisherInfo (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (h : FiniteBoxConfig N Λ → ℝ) : ℝ :=
  ∫ U : FiniteBoxConfig N Λ,
    h U * SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h V)) U
    ∂(boxWilsonMeasure N β Λ)

/-- **Exact Static Bakry–Émery Fisher-Information Dissipation Identity** (unconditional for every
    strictly positive `h ∈ IsBoxC3 N Λ`, all `N ≥ 2`, `Λ : SymmetricBox`, `β : ℝ`):
    `∫ ((L h) Γ(log h) + 2 h Γ(log h, L h / h)) dμ_{Λ,β} = -2 ∫ h · Γ₂^{Λ,β}(log h) dμ_{Λ,β}`. -/
theorem wilson_fisher_dissipation_eq_neg_two_gamma2 {N : ℕ} (Λ : SymmetricBox) (β : ℝ)
    {h : FiniteBoxConfig N Λ → ℝ} (hh : WilsonHessianBakryEmery.IsBoxC3 N Λ h)
    (hh_pos : ∀ U, 0 < h U) :
    ∫ U : FiniteBoxConfig N Λ,
        (WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U *
            SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h V)) U +
          2 * h U *
            WilsonHessianBakryEmery.boxGammaBilin N Λ (fun V => Real.log (h V))
              (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ h V / h V) U)
        ∂(boxWilsonMeasure N β Λ) =
      -2 * ∫ U : FiniteBoxConfig N Λ,
        h U * WilsonHessianBakryEmery.wilsonGamma2 β Λ (fun V => Real.log (h V)) U
        ∂(boxWilsonMeasure N β Λ) := by
  obtain ⟨h_amb, hh3, hh_amb_pos, hExtH⟩ := exists_pos_amb_of_isBoxC3 hh hh_pos
  have hS3 : ContDiff ℝ 3 (WilsonHessianBakryEmery.wilsonActionAmb (N := N) β Λ) :=
    WilsonHessianBakryEmery.contDiff_wilsonActionAmb β Λ 3
  let g : FiniteBoxConfig N Λ → ℝ := fun U => Real.log (h U)
  let g_amb : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N → ℝ := fun V => Real.log (h_amb V)
  have hg3 : ContDiff ℝ 3 g_amb := hh3.log (fun V => (hh_amb_pos V).ne')
  have hExtG : ∀ U, g U = g_amb (WilsonHessianBakryEmery.boxMatrixVal U) :=
    fun U => by simp only [g, g_amb, hExtH U]
  have hh_eq_exp : h_amb = fun V => Real.exp (g_amb V) :=
    funext fun V => (Real.exp_log (hh_amb_pos V)).symm
  -- Ambient extensions of `Γ(g)`, `L g`, `L h / h`, and `Γ₂(g)`.
  have hGamG2 : ContDiff ℝ 2 (WilsonHessianBakryEmery.boxGammaAmb g_amb) :=
    WilsonHessianBakryEmery.contDiff_boxGammaAmb hg3 (by norm_num)
  have hLangG1 : ContDiff ℝ 1
      (WilsonHessianBakryEmery.langevinAmb (WilsonHessianBakryEmery.wilsonActionAmb β Λ) g_amb) :=
    WilsonHessianBakryEmery.contDiff_langevinAmb hS3 hg3 (by norm_num)
  let q_amb : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N → ℝ := fun V =>
    WilsonHessianBakryEmery.langevinAmb (WilsonHessianBakryEmery.wilsonActionAmb β Λ) g_amb V +
      WilsonHessianBakryEmery.boxGammaAmb g_amb V
  have hq1 : ContDiff ℝ 1 q_amb := hLangG1.add (hGamG2.of_le (by norm_num))
  have hExtQ : ∀ U, WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U / h U =
      q_amb (WilsonHessianBakryEmery.boxMatrixVal U) := by
    intro U
    rw [WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β (hh3.of_le (by norm_num)) hExtH U,
      hExtH U, hh_eq_exp]
    dsimp only [q_amb]
    rw [langevinAmb_exp (hg3.of_le (by norm_num)) (WilsonHessianBakryEmery.boxMatrixVal U)]
    have hexp_ne : Real.exp (g_amb (WilsonHessianBakryEmery.boxMatrixVal U)) ≠ 0 :=
      (Real.exp_pos _).ne'
    field_simp [hexp_ne]
  -- Pointwise split of `h * Γ(g, L h / h) = h * Γ(g, L g) + Γ(h, Γ(g))`.
  have hsplit_pt : ∀ U,
      h U * WilsonHessianBakryEmery.boxGammaBilin N Λ g
          (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ h V / h V) U =
        h U * WilsonHessianBakryEmery.boxGammaBilin N Λ g
            (WilsonHessianBakryEmery.wilsonLangevinOp β Λ g) U +
          WilsonHessianBakryEmery.boxGammaBilin N Λ h
            (WilsonHessianBakryEmery.boxGamma N Λ g) U := by
    intro U
    have hDg_mul : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
        h U * WilsonHessianBakryEmery.boxDeriv Λ l a g U =
          WilsonHessianBakryEmery.boxDeriv Λ l a h U := by
      intro l a
      rw [WilsonHessianBakryEmery.boxDeriv_eq_amb l a (hg3.of_le (by norm_num)) hExtG U,
        WilsonHessianBakryEmery.boxDeriv_eq_amb l a (hh3.of_le (by norm_num)) hExtH U,
        hExtH U, hh_eq_exp]
      exact (boxLeftDerivMatAmb_exp l (gellMann N a) (hg3.of_le (by norm_num))
        (WilsonHessianBakryEmery.boxMatrixVal U)).symm
    have hDq : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
        WilsonHessianBakryEmery.boxDeriv Λ l a
            (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ h V / h V) U =
          WilsonHessianBakryEmery.boxDeriv Λ l a
              (WilsonHessianBakryEmery.wilsonLangevinOp β Λ g) U +
            WilsonHessianBakryEmery.boxDeriv Λ l a
              (WilsonHessianBakryEmery.boxGamma N Λ g) U := by
      intro l a
      rw [WilsonHessianBakryEmery.boxDeriv_eq_amb l a hq1 hExtQ U,
        WilsonHessianBakryEmery.boxDeriv_eq_amb l a hLangG1
          (fun V => WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β (hg3.of_le (by norm_num)) hExtG V) U,
        WilsonHessianBakryEmery.boxDeriv_eq_amb l a (hGamG2.of_le (by norm_num))
          (fun V => WilsonHessianBakryEmery.boxGamma_eq_amb (hg3.of_le (by norm_num)) hExtG V) U]
      exact WilsonHessianBakryEmery.boxLeftDerivMatAmb_add l (gellMann N a) hLangG1
        (hGamG2.of_le (by norm_num)) (WilsonHessianBakryEmery.boxMatrixVal U)
    unfold WilsonHessianBakryEmery.boxGammaBilin
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hDq l a, ← hDg_mul l a]
    ring
  -- Two Gibbs IBP identities:
  -- (A) `∫ w * (L h * Γ(g)) = - ∫ w * Γ(h, Γ(g))`
  -- (B) `∫ w * Γ(h, Γ(g)) = - ∫ w * (h * L(Γ(g)))`
  have hIBP1 :
      ∫ U, boxWilsonWeight β Λ U *
        (WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U *
          WilsonHessianBakryEmery.boxGamma N Λ g U) ∂(boxHaarMeasure N Λ) =
      -∫ U, boxWilsonWeight β Λ U *
        WilsonHessianBakryEmery.boxGammaBilin N Λ h (WilsonHessianBakryEmery.boxGamma N Λ g) U
        ∂(boxHaarMeasure N Λ) := by
    have h1 := WilsonHessianBakryEmery.integral_boxWilsonWeight_mul_boxGammaBilin β Λ
      (H := WilsonHessianBakryEmery.boxGamma N Λ g) (G := h)
      (H_amb := WilsonHessianBakryEmery.boxGammaAmb g_amb) (G_amb := h_amb)
      (hGamG2.of_le (by norm_num)) (hh3.of_le (by norm_num))
      (fun U => WilsonHessianBakryEmery.boxGamma_eq_amb (hg3.of_le (by norm_num)) hExtG U) hExtH
    have hsym : ∀ U, WilsonHessianBakryEmery.boxGammaBilin N Λ (WilsonHessianBakryEmery.boxGamma N Λ g) h U =
        WilsonHessianBakryEmery.boxGammaBilin N Λ h (WilsonHessianBakryEmery.boxGamma N Λ g) U := by
      intro U; unfold WilsonHessianBakryEmery.boxGammaBilin
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hmul_comm : ∀ U, WilsonHessianBakryEmery.boxGamma N Λ g U *
        WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U =
        WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U *
          WilsonHessianBakryEmery.boxGamma N Λ g U := fun U => mul_comm _ _
    simp_rw [hsym, hmul_comm] at h1
    unfold boxHaarMeasure
    linarith [h1]
  have hIBP2 :
      ∫ U, boxWilsonWeight β Λ U *
        WilsonHessianBakryEmery.boxGammaBilin N Λ h (WilsonHessianBakryEmery.boxGamma N Λ g) U
        ∂(boxHaarMeasure N Λ) =
      -∫ U, boxWilsonWeight β Λ U *
        (h U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ
          (WilsonHessianBakryEmery.boxGamma N Λ g) U) ∂(boxHaarMeasure N Λ) :=
    WilsonHessianBakryEmery.integral_boxWilsonWeight_mul_boxGammaBilin β Λ
      (H := h) (G := WilsonHessianBakryEmery.boxGamma N Λ g)
      (H_amb := h_amb) (G_amb := WilsonHessianBakryEmery.boxGammaAmb g_amb)
      (hh3.of_le (by norm_num)) hGamG2 hExtH
      (fun U => WilsonHessianBakryEmery.boxGamma_eq_amb (hg3.of_le (by norm_num)) hExtG U)
  -- Assemble integrals against `boxWilsonMeasure`.
  have hw_cont := continuous_boxWilsonWeight (N := N) β Λ
  have hH_cont : Continuous h := WilsonHessianBakryEmery.continuous_of_amb hh3.continuous hExtH
  have hLh_cont : Continuous (WilsonHessianBakryEmery.wilsonLangevinOp β Λ h) :=
    WilsonHessianBakryEmery.continuous_of_amb
      (WilsonHessianBakryEmery.contDiff_langevinAmb hS3 hh3 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 3)).continuous
      (fun U => WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β (hh3.of_le (by norm_num)) hExtH U)
  have hGamG_cont : Continuous (WilsonHessianBakryEmery.boxGamma N Λ g) :=
    WilsonHessianBakryEmery.continuous_of_amb hGamG2.continuous
      (fun U => WilsonHessianBakryEmery.boxGamma_eq_amb (hg3.of_le (by norm_num)) hExtG U)
  have hGamH_GamG_cont : Continuous (WilsonHessianBakryEmery.boxGammaBilin N Λ h
      (WilsonHessianBakryEmery.boxGamma N Λ g)) :=
    WilsonHessianBakryEmery.continuous_of_amb
      (WilsonHessianBakryEmery.contDiff_boxGammaBilinAmb (hh3.of_le (by norm_num))
        (hGamG2.of_le (by norm_num)) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => WilsonHessianBakryEmery.boxGammaBilin_eq_amb (hh3.of_le (by norm_num))
        (hGamG2.of_le (by norm_num)) hExtH
        (fun V => WilsonHessianBakryEmery.boxGamma_eq_amb (hg3.of_le (by norm_num)) hExtG V) U)
  have hGamG_Lg_cont : Continuous (WilsonHessianBakryEmery.boxGammaBilin N Λ g
      (WilsonHessianBakryEmery.wilsonLangevinOp β Λ g)) :=
    WilsonHessianBakryEmery.continuous_of_amb
      (WilsonHessianBakryEmery.contDiff_boxGammaBilinAmb (hg3.of_le (by norm_num)) hLangG1
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => WilsonHessianBakryEmery.boxGammaBilin_eq_amb (hg3.of_le (by norm_num)) hLangG1 hExtG
        (fun V => WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β (hg3.of_le (by norm_num)) hExtG V) U)
  have hL_GamG_cont : Continuous (WilsonHessianBakryEmery.wilsonLangevinOp β Λ
      (WilsonHessianBakryEmery.boxGamma N Λ g)) :=
    WilsonHessianBakryEmery.continuous_of_amb
      (WilsonHessianBakryEmery.contDiff_langevinAmb (hS3.of_le (by norm_num)) hGamG2
        (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
      (fun U => WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β hGamG2
        (fun V => WilsonHessianBakryEmery.boxGamma_eq_amb (hg3.of_le (by norm_num)) hExtG V) U)
  rw [integral_boxWilsonMeasure_eq, integral_boxWilsonMeasure_eq]
  have hrew_lhs :
      (fun U => boxWilsonWeight β Λ U *
        (WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U *
            SUNHaarPoincareTensor.boxGamma N Λ g U +
          2 * h U * WilsonHessianBakryEmery.boxGammaBilin N Λ g
            (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ h V / h V) U)) =
      fun U =>
        (boxWilsonWeight β Λ U *
          (WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U *
            WilsonHessianBakryEmery.boxGamma N Λ g U) +
        2 * (boxWilsonWeight β Λ U *
          (h U * WilsonHessianBakryEmery.boxGammaBilin N Λ g
            (WilsonHessianBakryEmery.wilsonLangevinOp β Λ g) U))) +
        2 * (boxWilsonWeight β Λ U *
          WilsonHessianBakryEmery.boxGammaBilin N Λ h
            (WilsonHessianBakryEmery.boxGamma N Λ g) U) := by
    funext U
    rw [← wilson_boxGamma_eq_tensor_boxGamma Λ g U, mul_assoc 2, hsplit_pt U]
    ring
  have hrew_rhs :
      (fun U => boxWilsonWeight β Λ U * (h U * WilsonHessianBakryEmery.wilsonGamma2 β Λ g U)) =
      fun U =>
        (1 / 2 : ℝ) * (boxWilsonWeight β Λ U *
          (h U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ
            (WilsonHessianBakryEmery.boxGamma N Λ g) U)) -
        boxWilsonWeight β Λ U *
          (h U * WilsonHessianBakryEmery.boxGammaBilin N Λ g
            (WilsonHessianBakryEmery.wilsonLangevinOp β Λ g) U) := by
    funext U
    unfold WilsonHessianBakryEmery.wilsonGamma2
    ring
  change (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
      ∫ U, boxWilsonWeight β Λ U *
        (WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U *
            SUNHaarPoincareTensor.boxGamma N Λ g U +
          2 * h U * WilsonHessianBakryEmery.boxGammaBilin N Λ g
            (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ h V / h V) U)
        ∂(boxHaarMeasure N Λ) = _
  rw [hrew_lhs, hrew_rhs]
  have hintA : Integrable (fun U => boxWilsonWeight β Λ U *
      (WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U *
        WilsonHessianBakryEmery.boxGamma N Λ g U)) (boxHaarMeasure N Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (hw_cont.mul (hLh_cont.mul hGamG_cont))
  have hintB : Integrable (fun U => boxWilsonWeight β Λ U *
      (h U * WilsonHessianBakryEmery.boxGammaBilin N Λ g
        (WilsonHessianBakryEmery.wilsonLangevinOp β Λ g) U)) (boxHaarMeasure N Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (hw_cont.mul (hH_cont.mul hGamG_Lg_cont))
  have hintC : Integrable (fun U => boxWilsonWeight β Λ U *
      WilsonHessianBakryEmery.boxGammaBilin N Λ h
        (WilsonHessianBakryEmery.boxGamma N Λ g) U) (boxHaarMeasure N Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (hw_cont.mul hGamH_GamG_cont)
  have hintD : Integrable (fun U => boxWilsonWeight β Λ U *
      (h U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ
        (WilsonHessianBakryEmery.boxGamma N Λ g) U)) (boxHaarMeasure N Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (hw_cont.mul (hH_cont.mul hL_GamG_cont))
  have hintB2 : Integrable (fun U => 2 * (boxWilsonWeight β Λ U *
      (h U * WilsonHessianBakryEmery.boxGammaBilin N Λ g
        (WilsonHessianBakryEmery.wilsonLangevinOp β Λ g) U))) (boxHaarMeasure N Λ) :=
    hintB.const_mul 2
  have hintC2 : Integrable (fun U => 2 * (boxWilsonWeight β Λ U *
      WilsonHessianBakryEmery.boxGammaBilin N Λ h
        (WilsonHessianBakryEmery.boxGamma N Λ g) U)) (boxHaarMeasure N Λ) :=
    hintC.const_mul 2
  have hintAB : Integrable (fun U =>
      boxWilsonWeight β Λ U *
        (WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U *
          WilsonHessianBakryEmery.boxGamma N Λ g U) +
      2 * (boxWilsonWeight β Λ U *
        (h U * WilsonHessianBakryEmery.boxGammaBilin N Λ g
          (WilsonHessianBakryEmery.wilsonLangevinOp β Λ g) U))) (boxHaarMeasure N Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod
      ((hw_cont.mul (hLh_cont.mul hGamG_cont)).add
        (continuous_const.mul (hw_cont.mul (hH_cont.mul hGamG_Lg_cont))))
  have hintD2 : Integrable (fun U => (1 / 2 : ℝ) * (boxWilsonWeight β Λ U *
      (h U * WilsonHessianBakryEmery.wilsonLangevinOp β Λ
        (WilsonHessianBakryEmery.boxGamma N Λ g) U))) (boxHaarMeasure N Λ) :=
    hintD.const_mul (1 / 2)
  rw [integral_add hintAB hintC2,
    integral_add hintA hintB2,
    integral_const_mul, integral_const_mul,
    integral_sub hintD2 hintB, integral_const_mul,
    hIBP1, hIBP2]
  ring

/-- **Volume-Uniform Bakry–Émery Fisher-Information Dissipation Bound** (unconditional for every
    strictly positive `h ∈ IsBoxC3 N Λ`, all `N ≥ 2`, `Λ : SymmetricBox`, `β ≥ 0`):
    `-2 ∫ h · Γ₂^{Λ,β}(log h) dμ_{Λ,β} ≤ -2 (N / 4 - 12 β / N) * boxWilsonFisherInfo N β Λ h`. -/
theorem wilson_fisher_dissipation_le_bakry_emery {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) {h : FiniteBoxConfig N Λ → ℝ} (hh : WilsonHessianBakryEmery.IsBoxC3 N Λ h)
    (hh_pos : ∀ U, 0 < h U) :
    -2 * ∫ U : FiniteBoxConfig N Λ,
        h U * WilsonHessianBakryEmery.wilsonGamma2 β Λ (fun V => Real.log (h V)) U
        ∂(boxWilsonMeasure N β Λ) ≤
      -2 * ((N : ℝ) / 4 - 12 * β / (N : ℝ)) * boxWilsonFisherInfo N β Λ h := by
  obtain ⟨h_amb, hh3, hh_amb_pos, hExtH⟩ := exists_pos_amb_of_isBoxC3 hh hh_pos
  have hS3 : ContDiff ℝ 3 (WilsonHessianBakryEmery.wilsonActionAmb (N := N) β Λ) :=
    WilsonHessianBakryEmery.contDiff_wilsonActionAmb β Λ 3
  let g : FiniteBoxConfig N Λ → ℝ := fun U => Real.log (h U)
  let g_amb : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N → ℝ := fun V => Real.log (h_amb V)
  have hg3 : ContDiff ℝ 3 g_amb := hh3.log (fun V => (hh_amb_pos V).ne')
  have hExtG : ∀ U, g U = g_amb (WilsonHessianBakryEmery.boxMatrixVal U) :=
    fun U => by simp only [g, g_amb, hExtH U]
  have hH_cont : Continuous h := WilsonHessianBakryEmery.continuous_of_amb hh3.continuous hExtH
  have hGamG_cont : Continuous (SUNHaarPoincareTensor.boxGamma N Λ g) :=
    (WilsonHessianBakryEmery.continuous_of_amb
      (WilsonHessianBakryEmery.contDiff_boxGammaAmb hg3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous
      (fun U => WilsonHessianBakryEmery.boxGamma_eq_amb (hg3.of_le (by norm_num)) hExtG U)).congr
      (fun U => wilson_boxGamma_eq_tensor_boxGamma Λ g U)
  have hGam2_cont : Continuous (WilsonHessianBakryEmery.wilsonGamma2 β Λ g) := by
    have hGam2 := WilsonHessianBakryEmery.contDiff_boxGammaAmb hg3 (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have hLang1 := WilsonHessianBakryEmery.contDiff_langevinAmb hS3 hg3 (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3)
    have hc1 := (WilsonHessianBakryEmery.contDiff_langevinAmb (hS3.of_le (by norm_num)) hGam2
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
    have hc2 := (WilsonHessianBakryEmery.contDiff_boxGammaBilinAmb (hg3.of_le (by norm_num)) hLang1
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    exact WilsonHessianBakryEmery.continuous_of_amb ((continuous_const.mul hc1).sub hc2)
      (fun U => WilsonHessianBakryEmery.wilsonGamma2_eq_amb β hg3 hExtG U)
  have hmono :
      ((N : ℝ) / 4 - 12 * β / (N : ℝ)) * boxWilsonFisherInfo N β Λ h ≤
      ∫ U : FiniteBoxConfig N Λ,
        h U * WilsonHessianBakryEmery.wilsonGamma2 β Λ g U ∂(boxWilsonMeasure N β Λ) := by
    unfold boxWilsonFisherInfo
    rw [← integral_const_mul]
    refine integral_mono
      (SUNHaarPoincareTensor.integrable_of_continuous_prod
        (continuous_const.mul (hH_cont.mul hGamG_cont)))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (hH_cont.mul hGam2_cont)) fun U => ?_
    have hbe := WilsonHessianBakryEmery.wilsonGamma2_ge_bakry_emery hN Λ β hβ ⟨g_amb, hg3, hExtG⟩ U
    rw [wilson_boxGamma_eq_tensor_boxGamma Λ g U] at hbe
    calc ((N : ℝ) / 4 - 12 * β / (N : ℝ)) * (h U * SUNHaarPoincareTensor.boxGamma N Λ g U)
        = h U * (((N : ℝ) / 4 - 12 * β / (N : ℝ)) * SUNHaarPoincareTensor.boxGamma N Λ g U) := by ring
      _ ≤ h U * WilsonHessianBakryEmery.wilsonGamma2 β Λ g U :=
          mul_le_mul_of_nonneg_left hbe (hh_pos U).le
  linarith

/-- Regularity and PDE specification of a smooth strictly positive forward Langevin heat-semigroup
    trajectory `h : ℝ → FiniteBoxConfig N Λ → ℝ` solving `∂_t h = L_{Λ,β} h` for `t ≥ 0`
    and converging to equilibrium (`Ent(h t) → 0`). -/
structure IsWilsonHeatFlow (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (h : ℝ → FiniteBoxConfig N Λ → ℝ) : Prop where
  isBoxC3 : ∀ t ≥ 0, WilsonHessianBakryEmery.IsBoxC3 N Λ (h t)
  pos : ∀ t ≥ 0, ∀ U, 0 < h t U
  cont_h : ContinuousOn (fun p : ℝ × FiniteBoxConfig N Λ => h p.1 p.2)
    (Set.Ici (0 : ℝ) ×ˢ Set.univ)
  cont_Lh : ContinuousOn
    (fun p : ℝ × FiniteBoxConfig N Λ => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h p.1) p.2)
    (Set.Ici (0 : ℝ) ×ˢ Set.univ)
  cont_Dlog : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
    ContinuousOn
      (fun p : ℝ × FiniteBoxConfig N Λ =>
        SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => Real.log (h p.1 V)) p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ)
  cont_DLdiv : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
    ContinuousOn
      (fun p : ℝ × FiniteBoxConfig N Λ =>
        SUNHaarPoincareTensor.boxDeriv N Λ l a
          (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h p.1) V / h p.1 V) p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ)
  heat_eq : ∀ t > 0, ∀ U,
    HasDerivAt (fun s => h s U) (WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U) t
  grad_heat_eq : ∀ t > 0, ∀ (l : Λ.boxLinks) (a : GellMannIndex N) (U : FiniteBoxConfig N Λ),
    HasDerivAt
      (fun s => SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => Real.log (h s V)) U)
      (SUNHaarPoincareTensor.boxDeriv N Λ l a
        (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) V / h t V) U) t
  ergodic : Filter.Tendsto
    (fun t => SUNHaarPoincareTensor.boxEntropy N Λ (boxWilsonMeasure N β Λ) (h t))
    Filter.atTop (nhds 0)

/-- Helper: finite sums of `ContinuousOn` real-valued functions are `ContinuousOn`. -/
private lemma continuousOn_finsetSum {X α : Type*} [TopologicalSpace X] {s : Set X}
    (t : Finset α) {f : α → X → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    have h1 : ContinuousOn (f a) s := hf a (Finset.mem_insert_self a t)
    have h2 : ContinuousOn (fun x => ∑ i ∈ t, f i x) s :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

/-- Helper: a function continuous on `[0, ∞) × FiniteBoxConfig N Λ` produces a continuous
    parametric integral on `[0, ∞)`. -/
lemma continuousOn_integral_of_continuousOn_prod {N : ℕ} {Λ : SymmetricBox}
    (μ : Measure (FiniteBoxConfig N Λ)) [IsProbabilityMeasure μ]
    {F : ℝ → FiniteBoxConfig N Λ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × FiniteBoxConfig N Λ => F p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun t => ∫ U, F t U ∂μ) (Set.Ici (0 : ℝ)) := by
  intro t₀ ht₀
  have hsub : Set.Icc (0 : ℝ) (t₀ + 1) ×ˢ (Set.univ : Set (FiniteBoxConfig N Λ)) ⊆
      Set.Ici (0 : ℝ) ×ˢ Set.univ :=
    Set.prod_mono (fun t ht => ht.1) Set.Subset.rfl
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (t₀ + 1) ×ˢ (Set.univ : Set (FiniteBoxConfig N Λ))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hF.mono hsub)
  have hcont_Icc : ContinuousOn (fun t => ∫ U, F t U ∂μ) (Set.Icc (0 : ℝ) (t₀ + 1)) := by
    refine continuousOn_of_dominated (bound := fun _ => M)
      (fun t ht => ?_)
      (fun t ht => ae_of_all _ fun U => hM (t, U) ⟨ht, Set.mem_univ U⟩)
      (integrable_const M)
      (ae_of_all _ fun U => ?_)
    · have hc : Continuous (fun U : FiniteBoxConfig N Λ => F t U) :=
        continuousOn_univ.mp ((hF.mono hsub).comp (f := fun U : FiniteBoxConfig N Λ => (t, U))
          (continuous_const.prodMk continuous_id).continuousOn
          (fun U _ => ⟨ht, Set.mem_univ U⟩))
      exact hc.aestronglyMeasurable
    · exact (hF.mono hsub).comp (f := fun t : ℝ => (t, U))
        (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, Set.mem_univ U⟩)
  have hnhds : Set.Icc (0 : ℝ) (t₀ + 1) ∈ 𝓝[Set.Ici (0 : ℝ)] t₀ := by
    have hlt : t₀ < t₀ + 1 := by linarith
    have hmem : Set.Iio (t₀ + 1) ∈ 𝓝 t₀ := Iio_mem_nhds hlt
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) hmem) ?_
    intro t ⟨ht1, ht2⟩
    exact ⟨ht1, ht2.le⟩
  exact (hcont_Icc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- **Volume-Uniform Bakry–Émery Log-Sobolev Inequality along the 4D Wilson Heat Flow (`0 ≤ β < N² / 48`)**:
    For every `N ≥ 2`, `Λ : SymmetricBox`, `0 ≤ β < N² / 48`, and every smooth positive Langevin
    heat-semigroup trajectory `h` satisfying `IsWilsonHeatFlow N β Λ h`:
    - `E'(t) = -I(t)` (de Bruijn entropy dissipation),
    - `I'(t) = -2 ∫ h_t Γ₂^{Λ,β}(log h_t) ≤ -2 (N/4 - 12 β/N) I(t)` (Bakry–Émery curvature bound),
    - `boxEntropy (boxWilsonMeasure N β Λ) (h 0) ≤ (2 / (N/4 - 12 β/N)) ∫ boxGamma (√(h 0)) dμ_{Λ,β}`
    with constant `N/4 - 12 β/N` completely independent of box volume `|Λ|`! -/
theorem bakry_emery_heat_flow_wilson_lsi {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) (hβ_lt : β < (N : ℝ) ^ 2 / 48)
    {h : ℝ → FiniteBoxConfig N Λ → ℝ} (hflow : IsWilsonHeatFlow N β Λ h) :
    SUNHaarPoincareTensor.boxEntropy N Λ (boxWilsonMeasure N β Λ) (h 0) ≤
      (2 / ((N : ℝ) / 4 - 12 * β / (N : ℝ))) *
        ∫ U : FiniteBoxConfig N Λ,
          SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.sqrt (h 0 V)) U
          ∂(boxWilsonMeasure N β Λ) := by
  let μ := boxWilsonMeasure N β Λ
  set κ : ℝ := (N : ℝ) / 4 - 12 * β / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hκ_pos : 0 < κ := by
    have h1 : 12 * β / (N : ℝ) < (N : ℝ) / 4 := by
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    dsimp only [κ]
    linarith
  let E : ℝ → ℝ := fun t => SUNHaarPoincareTensor.boxEntropy N Λ μ (h t)
  let I : ℝ → ℝ := fun t => boxWilsonFisherInfo N β Λ (h t)
  -- Continuity of `E` and `I` on `[0, ∞)`.
  have hE_cont : ContinuousOn E (Set.Ici 0) := by
    have hc1 := continuousOn_integral_of_continuousOn_prod μ
      (F := fun t U => h t U * Real.log (h t U))
      (Real.continuous_mul_log.comp_continuousOn hflow.cont_h)
    have hc2 := continuousOn_integral_of_continuousOn_prod μ hflow.cont_h
    exact hc1.sub (Real.continuous_mul_log.comp_continuousOn hc2)
  have hGam_log_cont : ContinuousOn
      (fun p : ℝ × FiniteBoxConfig N Λ =>
        h p.1 p.2 * SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h p.1 V)) p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
    refine hflow.cont_h.mul ?_
    unfold SUNHaarPoincareTensor.boxGamma SUNHaarPoincareTensor.prodGamma
    exact continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun a _ =>
      (hflow.cont_Dlog l a).pow 2
  have hI_cont : ContinuousOn I (Set.Ici 0) :=
    continuousOn_integral_of_continuousOn_prod μ hGam_log_cont
  -- Step 1: De Bruijn identity `E'(t) = -I(t)` for every `t > 0`.
  have hE_deriv : ∀ t > 0, HasDerivAt E (-I t) t := by
    intro t ht
    set δ : ℝ := t / 2
    have hδ : 0 < δ := half_pos ht
    have hball_sub : Metric.ball t δ ⊆ Set.Icc (t / 2) (3 * t / 2) := fun s hs => by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      dsimp only [δ] at hs
      constructor <;> linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
    have hIcc_sub : Set.Icc (t / 2) (3 * t / 2) ×ˢ (Set.univ : Set (FiniteBoxConfig N Λ)) ⊆
        Set.Ici (0 : ℝ) ×ˢ Set.univ :=
      Set.prod_mono (fun s hs => Set.mem_Ici.mpr (by linarith [hs.1, ht])) Set.Subset.rfl
    have hcomp : IsCompact (Set.Icc (t / 2) (3 * t / 2) ×ˢ (Set.univ : Set (FiniteBoxConfig N Λ))) :=
      isCompact_Icc.prod isCompact_univ
    -- Mass conservation: `d/ds (∫ h s) = ∫ L (h t) = 0`.
    obtain ⟨M_L, hM_L⟩ := hcomp.exists_bound_of_continuousOn (hflow.cont_Lh.mono hIcc_sub)
    have hmass_deriv : HasDerivAt (fun s => ∫ U, h s U ∂μ)
        (∫ U, WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U ∂μ) t := by
      have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun s U => h s U)
        (F' := fun s U => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) U)
        (x₀ := t) (bound := fun _ => M_L) (s := Metric.ball t δ) (Metric.ball_mem_nhds t hδ)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs => by
          have hs0 : 0 ≤ s := by linarith [(hball_sub hs).1]
          rcases hflow.isBoxC3 s hs0 with ⟨ha, hha, hEx⟩
          exact (WilsonHessianBakryEmery.continuous_of_amb hha.continuous hEx).aestronglyMeasurable)
        (by
          rcases hflow.isBoxC3 t ht.le with ⟨ha, hha, hEx⟩
          exact SUNHaarPoincareTensor.integrable_of_continuous_prod
            (WilsonHessianBakryEmery.continuous_of_amb hha.continuous hEx))
        (by
          have hc : Continuous (WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t)) := by
            rcases hflow.isBoxC3 t ht.le with ⟨ha, hha, hEx⟩
            exact WilsonHessianBakryEmery.continuous_of_amb
              (WilsonHessianBakryEmery.contDiff_langevinAmb
                (WilsonHessianBakryEmery.contDiff_wilsonActionAmb β Λ 3) hha
                (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 3)).continuous
              (fun U => WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β
                (hha.of_le (by norm_num)) hEx U)
          exact hc.aestronglyMeasurable)
        (ae_of_all _ fun U s hs => hM_L (s, U) ⟨hball_sub hs, Set.mem_univ U⟩)
        (integrable_const M_L)
        (ae_of_all _ fun U s hs =>
          hflow.heat_eq s (by linarith [(hball_sub hs).1]) U)
      exact key.2
    -- Note `AEStronglyMeasurable` only needed eventually in `𝓝 t`, so let's make sure the
    -- `s < 0` branch above is never needed by using `eventually_of_mem (Metric.ball_mem_nhds t hδ)`!
    -- Wait: let's prove `∫ L (h t) dμ = 0` directly via IBP.
    have hLt_int0 : ∫ U, WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U ∂μ = 0 := by
      have h0 := (wilson_poincare_langevin_image hN Λ hβ hβ_lt (hflow.isBoxC3 t ht.le)).1
      exact h0
    rw [hLt_int0] at hmass_deriv
    -- Now differentiate `s ↦ ∫ h s * log (h s) dμ`.
    have hlog_cont : ContinuousOn (fun p : ℝ × FiniteBoxConfig N Λ => Real.log (h p.1 p.2) + 1)
        (Set.Icc (t / 2) (3 * t / 2) ×ˢ Set.univ) :=
      ((hflow.cont_h.mono hIcc_sub).log fun p hp =>
        (hflow.pos p.1 (by linarith [hp.1.1]) p.2).ne').add continuousOn_const
    obtain ⟨M_ent, hM_ent⟩ := hcomp.exists_bound_of_continuousOn
      ((hflow.cont_Lh.mono hIcc_sub).mul hlog_cont)
    have hent1_deriv : HasDerivAt (fun s => ∫ U, h s U * Real.log (h s U) ∂μ)
        (∫ U, WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U * (Real.log (h t U) + 1) ∂μ) t := by
      have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun s U => h s U * Real.log (h s U))
        (F' := fun s U => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) U *
          (Real.log (h s U) + 1))
        (x₀ := t) (bound := fun _ => M_ent) (s := Metric.ball t δ) (Metric.ball_mem_nhds t hδ)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs => by
          have hs0 : 0 ≤ s := by linarith [(hball_sub hs).1]
          rcases hflow.isBoxC3 s hs0 with ⟨ha, hha, hEx⟩
          exact (Real.continuous_mul_log.comp
            (WilsonHessianBakryEmery.continuous_of_amb hha.continuous hEx)).aestronglyMeasurable)
        (by
          rcases hflow.isBoxC3 t ht.le with ⟨ha, hha, hEx⟩
          exact SUNHaarPoincareTensor.integrable_of_continuous_prod
            (Real.continuous_mul_log.comp
              (WilsonHessianBakryEmery.continuous_of_amb hha.continuous hEx)))
        (by
          rcases hflow.isBoxC3 t ht.le with ⟨ha, hha, hEx⟩
          have hc1 : Continuous (WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t)) :=
            WilsonHessianBakryEmery.continuous_of_amb
              (WilsonHessianBakryEmery.contDiff_langevinAmb
                (WilsonHessianBakryEmery.contDiff_wilsonActionAmb β Λ 3) hha
                (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 3)).continuous
              (fun U => WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β
                (hha.of_le (by norm_num)) hEx U)
          have hc2 : Continuous (fun U => Real.log (h t U) + 1) :=
            ((WilsonHessianBakryEmery.continuous_of_amb hha.continuous hEx).log
              fun U => (hflow.pos t ht.le U).ne').add continuous_const
          exact (hc1.mul hc2).aestronglyMeasurable)
        (ae_of_all _ fun U s hs => hM_ent (s, U) ⟨hball_sub hs, Set.mem_univ U⟩)
        (integrable_const M_ent)
        (ae_of_all _ fun U s hs => by
          have hs_pos : 0 < s := by linarith [(hball_sub hs).1]
          have hd_h := hflow.heat_eq s hs_pos U
          have hpos_s : h s U ≠ 0 := (hflow.pos s hs_pos.le U).ne'
          have hd_log := hd_h.log hpos_s
          have hderiv_eq : WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) U * Real.log (h s U) +
              h s U * (WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) U / h s U) =
              WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) U * (Real.log (h s U) + 1) := by
            rw [mul_div_cancel₀ _ hpos_s]; ring
          rw [← hderiv_eq]
          exact hd_h.fun_mul hd_log)
      exact key.2
    -- Differentiate the second term `(∫ h s) * log (∫ h s)` using `hmass_deriv`.
    have hmass_pos : 0 < ∫ U, h t U ∂μ := by
      rcases hflow.isBoxC3 t ht.le with ⟨ha, hha, hEx⟩
      have hc := WilsonHessianBakryEmery.continuous_of_amb hha.continuous hEx
      obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
        ⟨fun _ => 1, Set.mem_univ _⟩ hc.continuousOn
      have hle := integral_mono (integrable_const (h t U₀))
        (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) hc)
        (fun U => hmin (Set.mem_univ U))
      rw [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (hflow.pos t ht.le U₀) hle
    have hent2_deriv : HasDerivAt (fun s => (∫ U, h s U ∂μ) * Real.log (∫ U, h s U ∂μ)) 0 t := by
      have hd := hmass_deriv.fun_mul (hmass_deriv.log hmass_pos.ne')
      simpa using hd
    have hE_d0 := hent1_deriv.sub hent2_deriv
    rw [sub_zero] at hE_d0
    -- Identify `∫ (L h_t) (log h_t + 1) dμ = -I(t)` by Gibbs IBP!
    have hibp_E : ∫ U, WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U *
        (Real.log (h t U) + 1) ∂μ = -I t := by
      obtain ⟨h_amb, hh3, hh_amb_pos, hExtH⟩ := exists_pos_amb_of_isBoxC3
        (hflow.isBoxC3 t ht.le) (hflow.pos t ht.le)
      let g_amb : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N → ℝ :=
        fun V => Real.log (h_amb V)
      have hg3 : ContDiff ℝ 3 g_amb := hh3.log (fun V => (hh_amb_pos V).ne')
      have hExtG : ∀ U, Real.log (h t U) = g_amb (WilsonHessianBakryEmery.boxMatrixVal U) :=
        fun U => by simp only [g_amb, hExtH U]
      have hh_eq_exp : h_amb = fun V => Real.exp (g_amb V) :=
        funext fun V => (Real.exp_log (hh_amb_pos V)).symm
      have hLh_cont : Continuous (WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t)) :=
        WilsonHessianBakryEmery.continuous_of_amb
          (WilsonHessianBakryEmery.contDiff_langevinAmb
            (WilsonHessianBakryEmery.contDiff_wilsonActionAmb β Λ 3) hh3
            (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 3)).continuous
          (fun U => WilsonHessianBakryEmery.wilsonLangevinOp_eq_amb β
            (hh3.of_le (by norm_num)) hExtH U)
      have hlog_c : Continuous (fun U => Real.log (h t U)) :=
        WilsonHessianBakryEmery.continuous_of_amb hg3.continuous hExtG
      have hsplit : (fun U => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U *
            (Real.log (h t U) + 1)) =
          fun U => Real.log (h t U) * WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U +
            WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U := by
        funext U; ring
      have hint1 : Integrable (fun U => Real.log (h t U) *
          WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U) μ :=
        SUNHaarPoincareTensor.integrable_of_continuous_prod (hlog_c.mul hLh_cont)
      have hint2 : Integrable (fun U =>
          WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U) μ :=
        SUNHaarPoincareTensor.integrable_of_continuous_prod hLh_cont
      rw [hsplit, integral_add hint1 hint2, hLt_int0, add_zero]
      change ∫ U, Real.log (h t U) * WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U
        ∂(boxWilsonMeasure N β Λ) = -I t
      rw [integral_boxWilsonMeasure_eq]
      have hibp := WilsonHessianBakryEmery.integral_boxWilsonWeight_mul_boxGammaBilin β Λ
        (H := fun V => Real.log (h t V)) (G := h t)
        (H_amb := g_amb) (G_amb := h_amb)
        (hg3.of_le (by norm_num)) (hh3.of_le (by norm_num)) hExtG hExtH
      have hgam_eq : ∀ U, WilsonHessianBakryEmery.boxGammaBilin N Λ (fun V => Real.log (h t V)) (h t) U =
          h t U * SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h t V)) U := by
        intro U
        rw [← wilson_boxGamma_eq_tensor_boxGamma]
        unfold WilsonHessianBakryEmery.boxGamma WilsonHessianBakryEmery.boxGammaBilin
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [WilsonHessianBakryEmery.boxDeriv_eq_amb l a (hh3.of_le (by norm_num)) hExtH U,
          WilsonHessianBakryEmery.boxDeriv_eq_amb l a (hg3.of_le (by norm_num)) hExtG U,
          hExtH U, hh_eq_exp]
        unfold WilsonHessianBakryEmery.boxLeftDerivAmb
        rw [boxLeftDerivMatAmb_exp l (gellMann N a) (hg3.of_le (by norm_num))]
        dsimp only
        ring
      simp_rw [hgam_eq] at hibp
      change (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
          ∫ U, boxWilsonWeight β Λ U *
            (Real.log (h t U) * WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U)
            ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = -I t
      have hneg : ∫ U, boxWilsonWeight β Λ U *
          (Real.log (h t U) * WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h t) U)
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
        -∫ U, boxWilsonWeight β Λ U *
          (h t U * SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h t V)) U)
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by linarith
      rw [hneg]
      unfold I boxWilsonFisherInfo
      rw [integral_boxWilsonMeasure_eq]
      unfold boxHaarMeasure
      exact mul_neg _ _
    rw [hibp_E] at hE_d0
    exact hE_d0
  -- Step 2: Fisher-information dissipation `I'(t) ≤ -2 κ I(t)` for every `t > 0`.
  have hI_deriv : ∀ t > 0, ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * κ * I t := by
    intro t ht
    set δ : ℝ := t / 2
    have hδ : 0 < δ := half_pos ht
    have hball_sub : Metric.ball t δ ⊆ Set.Icc (t / 2) (3 * t / 2) := fun s hs => by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      dsimp only [δ] at hs
      constructor <;> linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
    have hIcc_sub : Set.Icc (t / 2) (3 * t / 2) ×ˢ (Set.univ : Set (FiniteBoxConfig N Λ)) ⊆
        Set.Ici (0 : ℝ) ×ˢ Set.univ :=
      Set.prod_mono (fun s hs => Set.mem_Ici.mpr (by linarith [hs.1, ht])) Set.Subset.rfl
    have hcomp : IsCompact (Set.Icc (t / 2) (3 * t / 2) ×ˢ (Set.univ : Set (FiniteBoxConfig N Λ))) :=
      isCompact_Icc.prod isCompact_univ
    let dI_pt : ℝ → FiniteBoxConfig N Λ → ℝ := fun s U =>
      WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) U *
        SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h s V)) U +
      2 * h s U *
        WilsonHessianBakryEmery.boxGammaBilin N Λ (fun V => Real.log (h s V))
          (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) V / h s V) U
    have hdI_cont : ContinuousOn (fun p : ℝ × FiniteBoxConfig N Λ => dI_pt p.1 p.2)
        (Set.Icc (t / 2) (3 * t / 2) ×ˢ Set.univ) := by
      have hcGam : ContinuousOn (fun p : ℝ × FiniteBoxConfig N Λ =>
          SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h p.1 V)) p.2)
          (Set.Icc (t / 2) (3 * t / 2) ×ˢ Set.univ) := by
        unfold SUNHaarPoincareTensor.boxGamma SUNHaarPoincareTensor.prodGamma
        exact continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun a _ =>
          ((hflow.cont_Dlog l a).mono hIcc_sub).pow 2
      have hcBilin : ContinuousOn (fun p : ℝ × FiniteBoxConfig N Λ =>
          WilsonHessianBakryEmery.boxGammaBilin N Λ (fun V => Real.log (h p.1 V))
            (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h p.1) V / h p.1 V) p.2)
          (Set.Icc (t / 2) (3 * t / 2) ×ˢ Set.univ) := by
        unfold WilsonHessianBakryEmery.boxGammaBilin
        exact continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun a _ =>
          ((hflow.cont_Dlog l a).mono hIcc_sub).mul ((hflow.cont_DLdiv l a).mono hIcc_sub)
      exact ((hflow.cont_Lh.mono hIcc_sub).mul hcGam).add
        ((continuousOn_const.mul (hflow.cont_h.mono hIcc_sub)).mul hcBilin)
    obtain ⟨M_I, hM_I⟩ := hcomp.exists_bound_of_continuousOn hdI_cont
    have hId : HasDerivAt I (∫ U, dI_pt t U ∂μ) t := by
      have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun s U => h s U * SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h s V)) U)
        (F' := dI_pt)
        (x₀ := t) (bound := fun _ => M_I) (s := Metric.ball t δ) (Metric.ball_mem_nhds t hδ)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs => by
          have hs0 : 0 ≤ s := by linarith [(hball_sub hs).1]
          have hc : Continuous (fun U : FiniteBoxConfig N Λ =>
              h s U * SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h s V)) U) :=
            continuousOn_univ.mp (hGam_log_cont.comp (f := fun U : FiniteBoxConfig N Λ => (s, U))
              (continuous_const.prodMk continuous_id).continuousOn
              (fun U _ => ⟨hs0, Set.mem_univ U⟩))
          exact hc.aestronglyMeasurable)
        (by
          have hc : Continuous (fun U : FiniteBoxConfig N Λ =>
              h t U * SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h t V)) U) :=
            continuousOn_univ.mp (hGam_log_cont.comp (f := fun U : FiniteBoxConfig N Λ => (t, U))
              (continuous_const.prodMk continuous_id).continuousOn
              (fun U _ => ⟨ht.le, Set.mem_univ U⟩))
          exact SUNHaarPoincareTensor.integrable_of_continuous_prod hc)
        (by
          have hc : Continuous (fun U : FiniteBoxConfig N Λ => dI_pt t U) :=
            continuousOn_univ.mp (hdI_cont.comp (f := fun U : FiniteBoxConfig N Λ => (t, U))
              (continuous_const.prodMk continuous_id).continuousOn
              (fun U _ => ⟨⟨by linarith, by linarith⟩, Set.mem_univ U⟩))
          exact hc.aestronglyMeasurable)
        (ae_of_all _ fun U s hs => hM_I (s, U) ⟨hball_sub hs, Set.mem_univ U⟩)
        (integrable_const M_I)
        (ae_of_all _ fun U s hs => by
          have hs_pos : 0 < s := by linarith [(hball_sub hs).1]
          have hd_h := hflow.heat_eq s hs_pos U
          have hd_gam : HasDerivAt
              (fun r => SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h r V)) U)
              (2 * WilsonHessianBakryEmery.boxGammaBilin N Λ (fun V => Real.log (h s V))
                (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) V / h s V) U) s := by
            unfold SUNHaarPoincareTensor.boxGamma SUNHaarPoincareTensor.prodGamma
            have hsum_d := HasDerivAt.fun_sum (u := (Finset.univ : Finset Λ.boxLinks)) fun l _ =>
              HasDerivAt.fun_sum (u := (Finset.univ : Finset (GellMannIndex N))) fun a _ =>
                (hflow.grad_heat_eq s hs_pos l a U).fun_pow 2
            have hder_eq : (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
                ((2 : ℕ) : ℝ) * SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => Real.log (h s V)) U ^ (2 - 1) *
                  SUNHaarPoincareTensor.boxDeriv N Λ l a
                    (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) V / h s V) U) =
                2 * WilsonHessianBakryEmery.boxGammaBilin N Λ (fun V => Real.log (h s V))
                  (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) V / h s V) U := by
              unfold WilsonHessianBakryEmery.boxGammaBilin
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [wilson_boxDeriv_eq_tensor_boxDeriv, wilson_boxDeriv_eq_tensor_boxDeriv]
              norm_num
              ring
            rw [← hder_eq]
            exact hsum_d
          have hmul_eq : WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) U *
                SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h s V)) U +
              h s U * (2 * WilsonHessianBakryEmery.boxGammaBilin N Λ (fun V => Real.log (h s V))
                (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ (h s) V / h s V) U) =
              dI_pt s U := by
            dsimp only [dI_pt]; ring
          rw [← hmul_eq]
          exact hd_h.fun_mul hd_gam)
      exact key.2
    refine ⟨∫ U, dI_pt t U ∂μ, hId, ?_⟩
    rw [wilson_fisher_dissipation_eq_neg_two_gamma2 Λ β (hflow.isBoxC3 t ht.le) (hflow.pos t ht.le)]
    exact wilson_fisher_dissipation_le_bakry_emery hN Λ hβ (hflow.isBoxC3 t ht.le) (hflow.pos t ht.le)
  -- Step 3: Grönwall + FTC on `[ε, T]` for `0 < ε ≤ T`, then `T → ∞`, then `ε → 0⁺`.
  have hbound_eps : ∀ ε : ℝ, 0 < ε → E ε ≤ I ε / (2 * κ) := by
    intro ε hε
    let Φ : ℝ → ℝ := fun t => Real.exp (2 * κ * t) * I t
    have hΦ_anti : AntitoneOn Φ (Set.Ici ε) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici ε)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hI_cont.mono fun t ht => le_trans hε.le ht))
        (fun t ht => by
          have ht_pos : 0 < t := lt_of_lt_of_le hε (interior_subset ht)
          obtain ⟨I', hId, _⟩ := hI_deriv t ht_pos
          have he : HasDerivAt (fun s => Real.exp (2 * κ * s)) (Real.exp (2 * κ * t) * (2 * κ)) t := by
            simpa using ((hasDerivAt_id' t).const_mul (2 * κ)).exp
          exact (he.fun_mul hId).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht_pos : 0 < t := lt_of_lt_of_le hε (interior_subset ht)
          obtain ⟨I', hId, hIle⟩ := hI_deriv t ht_pos
          have he : HasDerivAt (fun s => Real.exp (2 * κ * s)) (Real.exp (2 * κ * t) * (2 * κ)) t := by
            simpa using ((hasDerivAt_id' t).const_mul (2 * κ)).exp
          dsimp only [Φ]
          rw [(he.fun_mul hId).deriv]
          have hfac : Real.exp (2 * κ * t) * (2 * κ) * I t + Real.exp (2 * κ * t) * I' =
              Real.exp (2 * κ * t) * (2 * κ * I t + I') := by ring
          rw [hfac]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
    have hgron : ∀ t ≥ ε, I t ≤ I ε * Real.exp (-2 * κ * (t - ε)) := by
      intro t ht
      have hle := hΦ_anti (Set.mem_Ici.mpr le_rfl) ht ht
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * κ * t)).le
      have hlhs : Real.exp (-2 * κ * t) * Φ t = I t := by
        dsimp only [Φ]; rw [← mul_assoc, ← Real.exp_add]; simp
      have hrhs : Real.exp (-2 * κ * t) * Φ ε = I ε * Real.exp (-2 * κ * (t - ε)) := by
        dsimp only [Φ]
        have he : Real.exp (-2 * κ * t) * Real.exp (2 * κ * ε) = Real.exp (-2 * κ * (t - ε)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-2 * κ * t) * (Real.exp (2 * κ * ε) * I ε)
            = I ε * (Real.exp (-2 * κ * t) * Real.exp (2 * κ * ε)) := by ring
          _ = I ε * Real.exp (-2 * κ * (t - ε)) := by rw [he]
      rw [hlhs, hrhs] at hmul
      exact hmul
    have hT_bound : ∀ T ≥ ε, E ε - I ε / (2 * κ) ≤ E T := by
      intro T hT
      have hI_ivl : IntervalIntegrable (fun t => -I t) volume ε T :=
        (hI_cont.neg.mono (by
          rw [Set.uIcc_of_le hT]; intro t ht; exact le_trans hε.le ht.1)).intervalIntegrable
      have hftc : ∫ t in ε..T, -I t = E T - E ε := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) hI_ivl
        rw [Set.uIcc_of_le hT] at hx
        exact hE_deriv x (lt_of_lt_of_le hε hx.1)
      have hsub_eq : E ε - E T = ∫ t in ε..T, I t := by
        rw [intervalIntegral.integral_neg] at hftc
        linarith
      have hI_ivl' : IntervalIntegrable I volume ε T :=
        (hI_cont.mono (by rw [Set.uIcc_of_le hT]; intro t ht; exact le_trans hε.le ht.1)).intervalIntegrable
      have hexp_ivl : IntervalIntegrable (fun t => I ε * Real.exp (-2 * κ * (t - ε))) volume ε T :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable ε T
      have hmono := intervalIntegral.integral_mono_on hT hI_ivl' hexp_ivl
        (fun t ht => hgron t ht.1)
      have hcalc : ∫ t in ε..T, I ε * Real.exp (-2 * κ * (t - ε)) =
          I ε * ((1 - Real.exp (-2 * κ * (T - ε))) / (2 * κ)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hderiv : ∀ x ∈ Set.uIcc ε T,
            HasDerivAt (fun t => -Real.exp (-2 * κ * (t - ε)) / (2 * κ))
              (Real.exp (-2 * κ * (x - ε))) x := by
          intro x _
          have h1 : HasDerivAt (fun t => -2 * κ * (t - ε)) (-2 * κ) x := by
            simpa using ((hasDerivAt_id x).sub_const ε).const_mul (-2 * κ)
          have h2 := (h1.exp.neg).div_const (2 * κ)
          have hne : 2 * κ ≠ 0 := by positivity
          convert h2 using 1
          field_simp [hne]
        have hivl : IntervalIntegrable (fun t => Real.exp (-2 * κ * (t - ε))) volume ε T :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable ε T
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hivl]
        simp only [sub_self, mul_zero, Real.exp_zero]
        ring
      have hIeps_nn : 0 ≤ I ε := integral_nonneg fun U =>
        mul_nonneg (hflow.pos ε hε.le U).le
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hfrac_le : (1 - Real.exp (-2 * κ * (T - ε))) / (2 * κ) ≤ 1 / (2 * κ) :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * κ * (T - ε))]) (by positivity)
      have hle : E ε - E T ≤ I ε / (2 * κ) := by
        rw [hsub_eq]
        calc ∫ t in ε..T, I t
            ≤ ∫ t in ε..T, I ε * Real.exp (-2 * κ * (t - ε)) := hmono
          _ = I ε * ((1 - Real.exp (-2 * κ * (T - ε))) / (2 * κ)) := hcalc
          _ ≤ I ε * (1 / (2 * κ)) := mul_le_mul_of_nonneg_left hfrac_le hIeps_nn
          _ = I ε / (2 * κ) := by ring
      linarith
    have hlim := ge_of_tendsto hflow.ergodic (Filter.eventually_atTop.mpr ⟨ε, hT_bound⟩)
    linarith
  -- Pass `ε → 0⁺` via continuity of `E` and `I` on `Set.Ici 0`.
  have hE0_le : E 0 ≤ I 0 / (2 * κ) := by
    have hEv : Filter.Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 (E 0)) :=
      (hE_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hIv : Filter.Tendsto (fun t => I t / (2 * κ)) (𝓝[>] (0 : ℝ)) (𝓝 (I 0 / (2 * κ))) :=
      ((hI_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).div_const (2 * κ)
    exact le_of_tendsto_of_tendsto hEv hIv
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => hbound_eps ε hε)
  -- Rewrite `I 0 / (2 * κ) = (2 / κ) * ∫ boxGamma (√(h 0)) dμ`.
  have hI0_eq : I 0 = 4 * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.sqrt (h 0 V)) U ∂μ := by
    rcases hflow.isBoxC3 0 le_rfl with ⟨h0_amb, hh0_3, hExt0⟩
    have hh0_C1 := isBoxC1_of_amb (hh0_3.of_le (by norm_num)) hExt0
    unfold I boxWilsonFisherInfo
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun U =>
      (four_mul_boxGamma_sqrt_eq hh0_C1 (hflow.pos 0 le_rfl) U).symm)
  rw [hI0_eq] at hE0_le
  have h42 : (4 * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.sqrt (h 0 V)) U ∂μ) / (2 * κ) =
      (2 / κ) * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.sqrt (h 0 V)) U ∂μ := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) hκ_pos.ne']
    ring
  exact hE0_le.trans_eq h42

/-! ## 4. Zero-Loss Product LSI Tensorization, Holley–Stroock Finite-Box LSI (`β ≥ 0`) & LSI ⇒ Poincaré -/

/-- Single-link `SU(N)` Haar relative entropy `Ent(h) = ∫ h log h - (∫ h) log (∫ h)`. -/
def sunEntropy (N : ℕ) (h : SUN N → ℝ) : ℝ :=
  (∫ U : SUN N, h U * Real.log (h U) ∂(SUNHaar.sunHaarMeasure N)) -
    (∫ U : SUN N, h U ∂(SUNHaar.sunHaarMeasure N)) *
      Real.log (∫ U : SUN N, h U ∂(SUNHaar.sunHaarMeasure N))

/-- Intrinsic left-invariant Gell-Mann derivative on `SUN N`. -/
def sunDeriv (N : ℕ) (a : GellMannIndex N) (f : SUN N → ℝ) (U : SUN N) : ℝ :=
  deriv (fun t : ℝ => f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U)) 0

/-- Intrinsic carré du champ `Γ_{SU(N)}(f)(U) = ∑_a (D_a f(U))²` on `SUN N`. -/
def sunGammaIntrinsic (N : ℕ) (f : SUN N → ℝ) (U : SUN N) : ℝ :=
  ∑ a : GellMannIndex N, (sunDeriv N a f U) ^ 2

/-- Intrinsic `C¹` regularity on `SUN N` along all Gell-Mann one-parameter subgroups. -/
def IsSUNC1 (N : ℕ) (f : SUN N → ℝ) : Prop :=
  Continuous f ∧
  ∀ a : GellMannIndex N,
    Continuous (sunDeriv N a f) ∧
    ∀ U : SUN N,
      HasDerivAt
        (fun t : ℝ => f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U))
        (sunDeriv N a f U) 0

/-- Single-link `SU(N)` Haar Logarithmic Sobolev Inequality with constant `ρ > 0`. -/
def SatisfiesSingleLinkLSI (N : ℕ) (ρ : ℝ) : Prop :=
  ∀ f : SUN N → ℝ, IsSUNC1 N f →
    sunEntropy N (fun U => (f U) ^ 2) ≤
      (2 / ρ) * ∫ U : SUN N, sunGammaIntrinsic N f U ∂(SUNHaar.sunHaarMeasure N)

/-- Product-space intrinsic `C¹` regularity on `ι → SUN N`. -/
def IsProdC1 (N : ℕ) (ι : Type*) [DecidableEq ι] (F : (ι → SUN N) → ℝ) : Prop :=
  Continuous F ∧
  ∀ (i : ι) (a : GellMannIndex N),
    Continuous (SUNHaarPoincareTensor.prodDeriv i a F) ∧
    ∀ (U : ι → SUN N),
      HasDerivAt (fun t : ℝ => F (Function.update U i
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U i)))
        (SUNHaarPoincareTensor.prodDeriv i a F U) 0

/-- Product-space relative entropy on `ι → SUN N`. -/
def prodEntropy (N : ℕ) (ι : Type*) [Fintype ι] (μ : Measure (ι → SUN N))
    (h : (ι → SUN N) → ℝ) : ℝ :=
  (∫ U, h U * Real.log (h U) ∂μ) - (∫ U, h U ∂μ) * Real.log (∫ U, h U ∂μ)

/-- Product-space Logarithmic Sobolev Inequality on `(ι → SUN N, μ)`. -/
def SatisfiesProdLSI (N : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → SUN N)) (ρ : ℝ) : Prop :=
  ∀ g : (ι → SUN N) → ℝ, IsProdC1 N ι g →
    prodEntropy N ι μ (fun U => (g U) ^ 2) ≤
      (2 / ρ) * ∫ U, SUNHaarPoincareTensor.prodGamma g U ∂μ

/-- One-parameter subgroup law `expSU X (s + t) = expSU X s * expSU X t`. -/
lemma expSU_add {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) (s t : ℝ) :
    LatticeSchwingerDyson.expSU X hX (s + t) =
      LatticeSchwingerDyson.expSU X hX s * LatticeSchwingerDyson.expSU X hX t := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  apply Subtype.ext
  change NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X)
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • X) (t • X) (((Commute.refl X).smul_left s).smul_right t)

/-- `IsProdC1` yields differentiability at EVERY `s : ℝ` along `t ↦ exp(t T_a) * U i`. -/
lemma hasDerivAt_prod_at_any_time {N : ℕ} {ι : Type*} [DecidableEq ι]
    {F : (ι → SUN N) → ℝ} (hF : IsProdC1 N ι F) (i : ι) (a : GellMannIndex N)
    (U : ι → SUN N) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ => F (Function.update U i
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) r * U i)))
      (SUNHaarPoincareTensor.prodDeriv i a F (Function.update U i
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U i))) s := by
  let V : ι → SUN N := Function.update U i
    (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U i)
  have hd0 := (hF.2 i a).2 V
  have hsub : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
  have hcomp := HasDerivAt.comp s (by simpa [sub_self] using hd0) hsub
  rw [mul_one] at hcomp
  have hfun : (fun r : ℝ => F (Function.update V i
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) (r - s) * V i))) =
      fun r : ℝ => F (Function.update U i
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) r * U i)) := by
    funext r
    congr 1
    dsimp only [V]
    rw [Function.update_self, Function.update_idem, ← mul_assoc, ← expSU_add, sub_add_cancel]
  change HasDerivAt (fun r : ℝ => F (Function.update V i
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) (r - s) * V i)))
      (SUNHaarPoincareTensor.prodDeriv i a F V) s at hcomp
  rw [hfun] at hcomp
  exact hcomp

/-- Smooth strictly positive regularization `g_ε = √(g² + ε²)` preserves `IsProdC1` and
    never increases `prodGamma`. -/
lemma isProdC1_sqrt_sq_add_sq {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → SUN N) → ℝ} (hg : IsProdC1 N ι g) {ε : ℝ} (hε : 0 < ε) :
    IsProdC1 N ι (fun U => Real.sqrt ((g U) ^ 2 + ε ^ 2)) ∧
    (∀ U, SUNHaarPoincareTensor.prodGamma (fun V => Real.sqrt ((g V) ^ 2 + ε ^ 2)) U ≤
      SUNHaarPoincareTensor.prodGamma g U) := by
  let φ : ℝ → ℝ := fun x => Real.sqrt (x ^ 2 + ε ^ 2)
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + ε ^ 2 := fun x => add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hε)
  have hchain : ∀ (i : ι) (a : GellMannIndex N) (U : ι → SUN N),
      HasDerivAt
        (fun t : ℝ => φ (g (Function.update U i
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U i))))
        ((g U / Real.sqrt ((g U) ^ 2 + ε ^ 2)) * SUNHaarPoincareTensor.prodDeriv i a g U) 0 := by
    intro i a U
    have h0 : Function.update U i
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U i) = U := by
      funext k; by_cases hk : k = i
      · subst hk; simp [MultiLinkLoopEq.expSU_zero]
      · simp [hk]
    have h1 := ((hg.2 i a).2 U).fun_pow 2
    have h2 := h1.add_const (ε ^ 2)
    have h3 := h2.sqrt (by rw [h0]; exact (hpos (g U)).ne')
    rw [h0] at h3
    have hder : ((2 : ℕ) : ℝ) * g U ^ (2 - 1) * SUNHaarPoincareTensor.prodDeriv i a g U /
        (2 * Real.sqrt (g U ^ 2 + ε ^ 2)) =
        (g U / Real.sqrt ((g U) ^ 2 + ε ^ 2)) * SUNHaarPoincareTensor.prodDeriv i a g U := by
      have hne : Real.sqrt ((g U) ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos (g U))).ne'
      norm_num
      field_simp [hne]
    rw [← hder]
    exact h3
  have hder_eq : ∀ i a U,
      SUNHaarPoincareTensor.prodDeriv i a (fun V => φ (g V)) U =
        (g U / Real.sqrt ((g U) ^ 2 + ε ^ 2)) * SUNHaarPoincareTensor.prodDeriv i a g U :=
    fun i a U => (hchain i a U).deriv
  have hφ_cont : Continuous φ := Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)
  have hC1 : IsProdC1 N ι (fun U => φ (g U)) := by
    refine ⟨hφ_cont.comp hg.1, fun i a => ⟨?_, fun U => ?_⟩⟩
    · have heq : SUNHaarPoincareTensor.prodDeriv i a (fun V => φ (g V)) =
          fun U => (g U / Real.sqrt ((g U) ^ 2 + ε ^ 2)) * SUNHaarPoincareTensor.prodDeriv i a g U :=
        funext (hder_eq i a)
      rw [heq]
      exact (hg.1.div (hφ_cont.comp hg.1) fun U => (Real.sqrt_pos.mpr (hpos (g U))).ne').mul (hg.2 i a).1
    · rw [hder_eq i a U]; exact hchain i a U
  refine ⟨hC1, fun U => ?_⟩
  unfold SUNHaarPoincareTensor.prodGamma
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
  rw [hder_eq i a U, mul_pow, div_pow, Real.sq_sqrt (hpos (g U)).le]
  have hfrac_le : (g U) ^ 2 / ((g U) ^ 2 + ε ^ 2) ≤ 1 :=
    (div_le_one (hpos (g U))).mpr (by linarith [sq_pos_of_pos hε])
  calc (g U) ^ 2 / ((g U) ^ 2 + ε ^ 2) * (SUNHaarPoincareTensor.prodDeriv i a g U) ^ 2
      ≤ 1 * (SUNHaarPoincareTensor.prodDeriv i a g U) ^ 2 :=
        mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg _)
    _ = (SUNHaarPoincareTensor.prodDeriv i a g U) ^ 2 := one_mul _

/-- Continuity of relative entropy under `g² + ε²` regularization as `ε → 0⁺`. -/
lemma prodEntropy_tendsto_add_sq {N : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (ι → SUN N)) [IsProbabilityMeasure μ]
    {g : (ι → SUN N) → ℝ} (hg : Continuous g) :
    Filter.Tendsto
      (fun ε : ℝ => prodEntropy N ι μ (fun U => (g U) ^ 2 + ε ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (prodEntropy N ι μ (fun U => (g U) ^ 2))) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (ι → SUN N))) :=
    isCompact_Icc.prod isCompact_univ
  have hcont_f : Continuous (fun p : ℝ × (ι → SUN N) => (g p.2) ^ 2 + p.1 ^ 2) :=
    ((hg.comp continuous_snd).pow 2).add (continuous_fst.pow 2)
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn
    (Real.continuous_mul_log.comp hcont_f).continuousOn
  obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn hcont_f.continuousOn
  have h1 : ContinuousOn
      (fun ε : ℝ => ∫ U, ((g U) ^ 2 + ε ^ 2) * Real.log ((g U) ^ 2 + ε ^ 2) ∂μ)
      (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_of_dominated (bound := fun _ => M1)
      (fun ε _ => (Real.continuous_mul_log.comp ((hg.pow 2).add continuous_const)).aestronglyMeasurable)
      (fun ε hε => ae_of_all _ fun U => hM1 (ε, U) ⟨hε, Set.mem_univ U⟩)
      (integrable_const M1)
      (ae_of_all _ fun U =>
        (Real.continuous_mul_log.comp (continuous_const.add (continuous_id.pow 2))).continuousOn)
  have h2 : ContinuousOn
      (fun ε : ℝ => ∫ U, ((g U) ^ 2 + ε ^ 2) ∂μ) (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_of_dominated (bound := fun _ => M2)
      (fun ε _ => ((hg.pow 2).add continuous_const).aestronglyMeasurable)
      (fun ε hε => ae_of_all _ fun U => hM2 (ε, U) ⟨hε, Set.mem_univ U⟩)
      (integrable_const M2)
      (ae_of_all _ fun U => (continuous_const.add (continuous_id.pow 2)).continuousOn)
  have hEnt_cont : ContinuousOn
      (fun ε : ℝ => prodEntropy N ι μ (fun U => (g U) ^ 2 + ε ^ 2)) (Set.Icc (0 : ℝ) 1) :=
    h1.sub (Real.continuous_mul_log.comp_continuousOn h2)
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds zero_lt_one
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) hmem) ?_
    intro ε ⟨hε1, hε2⟩
    exact ⟨hε1.le, hε2.le⟩
  have ht := (hEnt_cont 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hnhds
  change Filter.Tendsto (fun ε : ℝ => prodEntropy N ι μ (fun U => (g U) ^ 2 + ε ^ 2))
    (𝓝[>] (0 : ℝ)) (𝓝 (prodEntropy N ι μ (fun U => (g U) ^ 2 + (0 : ℝ) ^ 2))) at ht
  simpa only [zero_pow two_ne_zero, add_zero] using ht

/-- Helper for LSI tensorization: marginal `G(rest) = √(∫ g(u, rest)² dμ₁)` is `IsProdC1` on `ι'`
    with pointwise Cauchy–Schwarz gradient bound `prodGamma G rest ≤ ∫ ∑_{j,a} (D_{j,a} g)² dμ₁`. -/
private lemma prodHaar_lsi_sqrt_marginal {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₀ : ι) {g : (ι → SUN N) → ℝ} (hg : IsProdC1 N ι g) (hg_pos : ∀ U, 0 < g U) :
    let e := CharacterExpansion.splitCoordEquiv (α := SUN N) a₀
    let μ1 := SUNHaar.sunHaarMeasure N
    let H : ({ i : ι // i ≠ a₀ } → SUN N) → ℝ :=
      fun rest => ∫ u : SUN N, (g (e.symm (u, rest))) ^ 2 ∂μ1
    let G : ({ i : ι // i ≠ a₀ } → SUN N) → ℝ := fun rest => Real.sqrt (H rest)
    Continuous H ∧ (∀ rest, 0 < H rest) ∧ IsProdC1 N { i : ι // i ≠ a₀ } G ∧
      (∀ rest, SUNHaarPoincareTensor.prodGamma G rest ≤
        ∫ u : SUN N,
          (∑ j : { i : ι // i ≠ a₀ }, ∑ a : GellMannIndex N,
            (SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest))) ^ 2) ∂μ1) := by
  let ι' := { i : ι // i ≠ a₀ }
  let e := CharacterExpansion.splitCoordEquiv (α := SUN N) a₀
  let μ1 := SUNHaar.sunHaarMeasure N
  let H : (ι' → SUN N) → ℝ := fun rest => ∫ u : SUN N, (g (e.symm (u, rest))) ^ 2 ∂μ1
  let G : (ι' → SUN N) → ℝ := fun rest => Real.sqrt (H rest)
  have he_symm_cont : Continuous e.symm := by
    refine continuous_pi fun i => ?_
    change Continuous (fun p : SUN N × (ι' → SUN N) => if hi : i = a₀ then p.1 else p.2 ⟨i, hi⟩)
    by_cases hi : i = a₀
    · simp only [hi, ↓reduceDIte]; exact continuous_fst
    · simp only [hi, ↓reduceDIte]; exact (continuous_apply (⟨i, hi⟩ : ι')).comp continuous_snd
  have hg_prod_cont : Continuous (fun p : SUN N × (ι' → SUN N) => g (e.symm p)) :=
    hg.1.comp he_symm_cont
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hg_prod_cont.pow 2).continuousOn
  have hH_cont : Continuous H := by
    refine continuous_of_dominated (bound := fun _ => Mg)
      (fun rest => ((hg_prod_cont.comp (continuous_id.prodMk continuous_const)).pow 2).aestronglyMeasurable)
      (fun rest => ae_of_all _ fun u => hMg (u, rest) (Set.mem_univ _))
      (integrable_const Mg)
      (ae_of_all _ fun u => (hg_prod_cont.comp (continuous_const.prodMk continuous_id)).pow 2)
  have hH_pos : ∀ rest : ι' → SUN N, 0 < H rest := by
    intro rest
    have hfc : Continuous (fun u : SUN N => (g (e.symm (u, rest))) ^ 2) :=
      (hg_prod_cont.comp (continuous_id.prodMk continuous_const)).pow 2
    obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
      ⟨(1 : SUN N), Set.mem_univ _⟩ hfc.continuousOn
    have hle := integral_mono (integrable_const ((g (e.symm (u₀, rest))) ^ 2))
      (BakryEmerySUN.integrable_of_continuous_sun hfc)
      (fun u => hmin (Set.mem_univ u))
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (sq_pos_of_pos (hg_pos _)) hle
  have hG_cont : Continuous G := Real.continuous_sqrt.comp hH_cont
  have hG_deriv : ∀ (j : ι') (a : GellMannIndex N) (rest : ι' → SUN N),
      HasDerivAt
        (fun t : ℝ => G (Function.update rest j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j)))
        ((∫ u : SUN N, g (e.symm (u, rest)) *
            SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest)) ∂μ1) / G rest) 0 := by
    intro j a rest
    have hupd_eq : ∀ (u : SUN N) (s : ℝ),
        e.symm (u, Function.update rest j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * rest j)) =
        Function.update (e.symm (u, rest)) j.1
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s *
            e.symm (u, rest) j.1) := by
      intro u s; funext i
      by_cases hi : i = a₀
      · have hne : a₀ ≠ j.1 := j.2.symm
        simp [hi, hne, e, CharacterExpansion.splitCoordEquiv]
      · by_cases hij : i = j.1
        · subst hij
          have hsub : (⟨j.1, j.2⟩ : ι') = j := Subtype.ext rfl
          simp [j.2, hsub, e, CharacterExpansion.splitCoordEquiv]
        · have hsub : (⟨i, hi⟩ : ι') ≠ j := fun h => hij (congrArg Subtype.val h)
          simp [hi, hij, hsub, e, CharacterExpansion.splitCoordEquiv]
    have hpath_cont : Continuous (fun p : ℝ × SUN N =>
        e.symm (p.2, Function.update rest j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) p.1 * rest j))) := by
      refine he_symm_cont.comp (continuous_snd.prodMk (continuous_pi fun k => ?_))
      by_cases hk : k = j
      · subst hk
        simp only [Function.update_self]
        exact ((LatticeSchwingerDyson.continuous_expSU (gellMann N a) (gellMann_isInsuN N a)).comp
          continuous_fst).mul continuous_const
      · simp only [Function.update_of_ne hk]; exact continuous_const
    have hd_cont : Continuous (fun p : ℝ × SUN N =>
        2 * g (e.symm (p.2, Function.update rest j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) p.1 * rest j))) *
        SUNHaarPoincareTensor.prodDeriv j.1 a g
          (e.symm (p.2, Function.update rest j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) p.1 * rest j)))) :=
      (continuous_const.mul (hg.1.comp hpath_cont)).mul ((hg.2 j.1 a).1.comp hpath_cont)
    have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (SUN N))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨Md, hMd⟩ := hcomp.exists_bound_of_continuousOn hd_cont.continuousOn
    have h0 : Function.update rest j
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * rest j) = rest := by
      funext k; by_cases hk : k = j
      · subst hk; simp [MultiLinkLoopEq.expSU_zero]
      · simp [hk]
    have hH_d : HasDerivAt
        (fun t : ℝ => H (Function.update rest j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j)))
        (∫ u : SUN N, 2 * g (e.symm (u, rest)) *
          SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest)) ∂μ1) 0 := by
      have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ1)
        (F := fun s u => (g (e.symm (u, Function.update rest j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * rest j)))) ^ 2)
        (F' := fun s u => 2 * g (e.symm (u, Function.update rest j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * rest j))) *
          SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, Function.update rest j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * rest j))))
        (x₀ := 0) (bound := fun _ => Md) (s := Metric.ball (0 : ℝ) 1)
        (Metric.ball_mem_nhds 0 one_pos)
        (Eventually.of_forall fun s =>
          ((hg.1.comp (hpath_cont.comp (continuous_const.prodMk continuous_id))).pow 2).aestronglyMeasurable)
        (BakryEmerySUN.integrable_of_continuous_sun
          ((hg.1.comp (hpath_cont.comp (continuous_const.prodMk continuous_id))).pow 2))
        ((hd_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun u s hs => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
          exact hMd (s, u) ⟨⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩,
            Set.mem_univ u⟩)
        (integrable_const Md)
        (ae_of_all _ fun u s _ => by
          have hd1 := hasDerivAt_prod_at_any_time hg j.1 a (e.symm (u, rest)) s
          have hfun : (fun r : ℝ => (g (e.symm (u, Function.update rest j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) r * rest j)))) ^ 2) =
              fun r => (g (Function.update (e.symm (u, rest)) j.1
                (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) r *
                  e.symm (u, rest) j.1))) ^ 2 := funext fun r => by rw [hupd_eq u r]
          rw [hfun, hupd_eq u s]
          simpa [pow_one] using hd1.fun_pow 2)
      simpa only [h0] using key.2
    have hG_d := hH_d.sqrt (by rw [h0]; exact (hH_pos rest).ne')
    rw [h0] at hG_d
    have hpull : ∫ u : SUN N, 2 * g (e.symm (u, rest)) *
        SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest)) ∂μ1 =
        2 * ∫ u : SUN N, g (e.symm (u, rest)) *
          SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest)) ∂μ1 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun u => by ring)
    rw [hpull] at hG_d
    have hGne : G rest ≠ 0 := (Real.sqrt_pos.mpr (hH_pos rest)).ne'
    have hder_simp : (2 * ∫ u : SUN N, g (e.symm (u, rest)) *
          SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest)) ∂μ1) / (2 * G rest) =
        (∫ u : SUN N, g (e.symm (u, rest)) *
          SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest)) ∂μ1) / G rest := by
      field_simp [hGne]
    change HasDerivAt _ _ 0 at hG_d
    rw [← hder_simp]
    exact hG_d
  have hG_C1 : IsProdC1 N ι' G := by
    refine ⟨hG_cont, fun j a => ⟨?_, fun rest => ?_⟩⟩
    · have hder_eq : SUNHaarPoincareTensor.prodDeriv j a G = fun rest =>
          (∫ u : SUN N, g (e.symm (u, rest)) *
            SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest)) ∂μ1) / G rest :=
        funext fun rest => (hG_deriv j a rest).deriv
      rw [hder_eq]
      have hc_prod : Continuous (fun p : SUN N × (ι' → SUN N) =>
          g (e.symm p) * SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm p)) :=
        hg_prod_cont.mul ((hg.2 j.1 a).1.comp he_symm_cont)
      obtain ⟨Mja, hMja⟩ := isCompact_univ.exists_bound_of_continuousOn hc_prod.continuousOn
      have hnum_cont : Continuous (fun rest : ι' → SUN N =>
          ∫ u : SUN N, g (e.symm (u, rest)) *
            SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest)) ∂μ1) :=
        continuous_of_dominated (bound := fun _ => Mja)
          (fun rest => (hc_prod.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
          (fun rest => ae_of_all _ fun u => hMja (u, rest) (Set.mem_univ _))
          (integrable_const Mja)
          (ae_of_all _ fun u => hc_prod.comp (continuous_const.prodMk continuous_id))
      exact hnum_cont.div hG_cont fun rest => (Real.sqrt_pos.mpr (hH_pos rest)).ne'
    · unfold SUNHaarPoincareTensor.prodDeriv
      rw [(hG_deriv j a rest).deriv]
      exact hG_deriv j a rest
  have hG_gam_le : ∀ rest : ι' → SUN N,
      SUNHaarPoincareTensor.prodGamma G rest ≤
        ∫ u : SUN N,
          (∑ j : ι', ∑ a : GellMannIndex N,
            (SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest))) ^ 2) ∂μ1 := by
    intro rest
    have hint_ja : ∀ (j : ι') (a : GellMannIndex N),
        Integrable (fun u : SUN N =>
          (SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest))) ^ 2) μ1 :=
      fun j a => BakryEmerySUN.integrable_of_continuous_sun
        (((hg.2 j.1 a).1.comp (he_symm_cont.comp (continuous_id.prodMk continuous_const))).pow 2)
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hint_ja j a]
    unfold SUNHaarPoincareTensor.prodGamma
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_finsetSum _ fun a _ => hint_ja j a]
    refine Finset.sum_le_sum fun a _ => ?_
    have hGder : SUNHaarPoincareTensor.prodDeriv j a G rest =
        (∫ u : SUN N, g (e.symm (u, rest)) *
          SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest)) ∂μ1) / G rest :=
      (hG_deriv j a rest).deriv
    rw [hGder, div_pow, Real.sq_sqrt (hH_pos rest).le]
    have hcs := sq_integral_mul_le_mul_integral_sq (μ := μ1)
      (f := fun u => g (e.symm (u, rest)))
      (g := fun u => SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest)))
      (BakryEmerySUN.integrable_of_continuous_sun
        ((hg_prod_cont.comp (continuous_id.prodMk continuous_const)).pow 2))
      (BakryEmerySUN.integrable_of_continuous_sun
        ((hg_prod_cont.comp (continuous_id.prodMk continuous_const)).mul
          ((hg.2 j.1 a).1.comp (he_symm_cont.comp (continuous_id.prodMk continuous_const)))))
      (hint_ja j a)
    exact (div_le_iff₀ (hH_pos rest)).mpr (by rw [mul_comm]; exact hcs)
  exact ⟨hH_cont, hH_pos, hG_C1, hG_gam_le⟩

/-- Inductive step of zero-loss product LSI tensorization for strictly positive `IsProdC1` `g`. -/
private lemma prodHaar_lsi_tensorize_pos_step {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (h1 : SatisfiesSingleLinkLSI N ρ) (a₀ : ι)
    (hIH : SatisfiesProdLSI N { i : ι // i ≠ a₀ }
      (Measure.pi (fun _ : { i : ι // i ≠ a₀ } => SUNHaar.sunHaarMeasure N)) ρ)
    {g : (ι → SUN N) → ℝ} (hg : IsProdC1 N ι g) (hg_pos : ∀ U, 0 < g U) :
    prodEntropy N ι (Measure.pi (fun _ : ι => SUNHaar.sunHaarMeasure N)) (fun U => (g U) ^ 2) ≤
      (2 / ρ) * ∫ U, SUNHaarPoincareTensor.prodGamma g U
        ∂(Measure.pi (fun _ : ι => SUNHaar.sunHaarMeasure N)) := by
  let ι' := { i : ι // i ≠ a₀ }
  let μ1 := SUNHaar.sunHaarMeasure N
  let μ' := Measure.pi (fun _ : ι' => μ1)
  let μ := Measure.pi (fun _ : ι => μ1)
  let e := CharacterExpansion.splitCoordEquiv (α := SUN N) a₀
  have hmp := CharacterExpansion.measurePreserving_splitCoordEquiv_symm μ1 a₀
  have he_symm_cont : Continuous e.symm := by
    refine continuous_pi fun i => ?_
    change Continuous (fun p : SUN N × (ι' → SUN N) => if hi : i = a₀ then p.1 else p.2 ⟨i, hi⟩)
    by_cases hi : i = a₀
    · simp only [hi, ↓reduceDIte]; exact continuous_fst
    · simp only [hi, ↓reduceDIte]; exact (continuous_apply (⟨i, hi⟩ : ι')).comp continuous_snd
  have hg_prod_cont : Continuous (fun p : SUN N × (ι' → SUN N) => g (e.symm p)) :=
    hg.1.comp he_symm_cont
  let H : (ι' → SUN N) → ℝ := fun rest => ∫ u : SUN N, (g (e.symm (u, rest))) ^ 2 ∂μ1
  let G : (ι' → SUN N) → ℝ := fun rest => Real.sqrt (H rest)
  obtain ⟨hH_cont, hH_pos, hG_C1, hG_gam_le⟩ := prodHaar_lsi_sqrt_marginal a₀ hg hg_pos
  -- Step A: Exact Fubini entropy chain rule `Ent_μ(g²) = ∫ Ent_{μ1}(g(·, rest)²) + Ent_{μ'}(G²)`.
  have hflog_int : Integrable (fun p : SUN N × (ι' → SUN N) =>
      (g (e.symm p)) ^ 2 * Real.log ((g (e.symm p)) ^ 2)) (μ1.prod μ') :=
    (Real.continuous_mul_log.comp (hg_prod_cont.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hHlog_int : Integrable (fun rest => H rest * Real.log (H rest)) μ' :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ') (Real.continuous_mul_log.comp hH_cont)
  have hchain_ent : prodEntropy N ι μ (fun U => (g U) ^ 2) =
      (∫ rest : ι' → SUN N, sunEntropy N (fun u => (g (e.symm (u, rest))) ^ 2) ∂μ') +
      prodEntropy N ι' μ' (fun rest => (G rest) ^ 2) := by
    have hG2 : (fun rest => (G rest) ^ 2) = H := funext fun rest => Real.sq_sqrt (hH_pos rest).le
    rw [hG2]
    have hfp_int : Integrable (fun p : SUN N × (ι' → SUN N) => (g (e.symm p)) ^ 2) (μ1.prod μ') :=
      (hg_prod_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1_eq : ∫ U, (g U) ^ 2 * Real.log ((g U) ^ 2) ∂μ =
        ∫ rest, (∫ u, (g (e.symm (u, rest))) ^ 2 * Real.log ((g (e.symm (u, rest))) ^ 2) ∂μ1) ∂μ' := by
      rw [← hmp.integral_comp' (fun U => (g U) ^ 2 * Real.log ((g U) ^ 2)),
        MeasureTheory.integral_prod_symm _ hflog_int]
    have h2_eq : ∫ U, (g U) ^ 2 ∂μ = ∫ rest, H rest ∂μ' := by
      rw [← hmp.integral_comp' (fun U => (g U) ^ 2), MeasureTheory.integral_prod_symm _ hfp_int]
    unfold prodEntropy sunEntropy
    rw [integral_sub hflog_int.integral_prod_right hHlog_int, h1_eq, h2_eq]
    ring
  -- Step B: Single-link LSI on coordinate `a₀`.
  have hslice_der : ∀ (rest : ι' → SUN N) (a : GellMannIndex N) (u : SUN N),
      sunDeriv N a (fun v => g (e.symm (v, rest))) u =
        SUNHaarPoincareTensor.prodDeriv a₀ a g (e.symm (u, rest)) := by
    intro rest a u
    unfold sunDeriv SUNHaarPoincareTensor.prodDeriv
    congr 1; funext t; dsimp only; congr 1; funext i
    by_cases hi : i = a₀
    · subst hi; simp [e, CharacterExpansion.splitCoordEquiv]
    · simp [hi, e, CharacterExpansion.splitCoordEquiv]
  have hslice_C1 : ∀ rest : ι' → SUN N, IsSUNC1 N (fun u => g (e.symm (u, rest))) := by
    intro rest
    refine ⟨hg_prod_cont.comp (continuous_id.prodMk continuous_const), fun a => ?_⟩
    refine ⟨((hg.2 a₀ a).1.comp (he_symm_cont.comp (continuous_id.prodMk continuous_const))).congr
      (fun u => (hslice_der rest a u).symm), fun u => ?_⟩
    rw [hslice_der rest a u]
    have hd := (hg.2 a₀ a).2 (e.symm (u, rest))
    have hfun : (fun t : ℝ => g (Function.update (e.symm (u, rest)) a₀
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t *
          e.symm (u, rest) a₀))) =
        fun t : ℝ => g (e.symm (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * u, rest)) := by
      funext t; congr 1; funext i
      by_cases hi : i = a₀
      · subst hi; simp [e, CharacterExpansion.splitCoordEquiv]
      · simp [hi, e, CharacterExpansion.splitCoordEquiv]
    rw [hfun] at hd
    exact hd
  have hDa0_cont : Continuous (fun p : SUN N × (ι' → SUN N) =>
      ∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv a₀ a g (e.symm p)) ^ 2) :=
    continuous_finsetSum _ fun a _ => ((hg.2 a₀ a).1.comp he_symm_cont).pow 2
  have hDa0_int : Integrable (fun p : SUN N × (ι' → SUN N) =>
      ∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv a₀ a g (e.symm p)) ^ 2)
      (μ1.prod μ') :=
    hDa0_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm1 : ∫ rest : ι' → SUN N, sunEntropy N (fun u => (g (e.symm (u, rest))) ^ 2) ∂μ' ≤
      (2 / ρ) * ∫ U : ι → SUN N,
        (∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv a₀ a g U) ^ 2) ∂μ := by
    have hpt : ∀ rest : ι' → SUN N,
        sunEntropy N (fun u => (g (e.symm (u, rest))) ^ 2) ≤
          (2 / ρ) * ∫ u : SUN N,
            (∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv a₀ a g (e.symm (u, rest))) ^ 2) ∂μ1 := by
      intro rest
      have hlsi := h1 (fun u => g (e.symm (u, rest))) (hslice_C1 rest)
      refine hlsi.trans_eq ?_
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      unfold sunGammaIntrinsic
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hslice_der rest a u]
    have hsun_int : Integrable (fun rest : ι' → SUN N =>
        sunEntropy N (fun u => (g (e.symm (u, rest))) ^ 2)) μ' :=
      hflog_int.integral_prod_right.sub hHlog_int
    calc ∫ rest, sunEntropy N (fun u => (g (e.symm (u, rest))) ^ 2) ∂μ'
        ≤ ∫ rest, (2 / ρ) * ∫ u,
            (∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv a₀ a g (e.symm (u, rest))) ^ 2) ∂μ1 ∂μ' :=
          integral_mono hsun_int (hDa0_int.integral_prod_right.const_mul (2 / ρ)) hpt
      _ = (2 / ρ) * ∫ rest, ∫ u,
            (∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv a₀ a g (e.symm (u, rest))) ^ 2) ∂μ1 ∂μ' :=
          integral_const_mul _ _
      _ = (2 / ρ) * ∫ p : SUN N × (ι' → SUN N),
            (∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv a₀ a g (e.symm p)) ^ 2) ∂(μ1.prod μ') := by
          rw [MeasureTheory.integral_prod_symm _ hDa0_int]
      _ = (2 / ρ) * ∫ U,
            (∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv a₀ a g U) ^ 2) ∂μ := by
          rw [hmp.integral_comp' (fun U => ∑ a : GellMannIndex N,
            (SUNHaarPoincareTensor.prodDeriv a₀ a g U) ^ 2)]
  -- Step C: Induction hypothesis on `G` over `ι'`.
  have hDrest_cont : Continuous (fun p : SUN N × (ι' → SUN N) =>
      ∑ j : ι', ∑ a : GellMannIndex N,
        (SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm p)) ^ 2) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      ((hg.2 j.1 a).1.comp he_symm_cont).pow 2
  have hDrest_int : Integrable (fun p : SUN N × (ι' → SUN N) =>
      ∑ j : ι', ∑ a : GellMannIndex N,
        (SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm p)) ^ 2) (μ1.prod μ') :=
    hDrest_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGgam_cont : Continuous (SUNHaarPoincareTensor.prodGamma G) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ => (hG_C1.2 j a).1.pow 2
  have hterm2 : prodEntropy N ι' μ' (fun rest => (G rest) ^ 2) ≤
      (2 / ρ) * ∫ U : ι → SUN N,
        (∑ j : ι', ∑ a : GellMannIndex N,
          (SUNHaarPoincareTensor.prodDeriv j.1 a g U) ^ 2) ∂μ := by
    refine (hIH G hG_C1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∫ rest, SUNHaarPoincareTensor.prodGamma G rest ∂μ'
        ≤ ∫ rest, ∫ u, (∑ j : ι', ∑ a : GellMannIndex N,
            (SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm (u, rest))) ^ 2) ∂μ1 ∂μ' :=
          integral_mono (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ') hGgam_cont)
            hDrest_int.integral_prod_right hG_gam_le
      _ = ∫ p : SUN N × (ι' → SUN N), (∑ j : ι', ∑ a : GellMannIndex N,
            (SUNHaarPoincareTensor.prodDeriv j.1 a g (e.symm p)) ^ 2) ∂(μ1.prod μ') :=
          (MeasureTheory.integral_prod_symm _ hDrest_int).symm
      _ = ∫ U, (∑ j : ι', ∑ a : GellMannIndex N,
            (SUNHaarPoincareTensor.prodDeriv j.1 a g U) ^ 2) ∂μ :=
          hmp.integral_comp' (fun U => ∑ j : ι', ∑ a : GellMannIndex N,
            (SUNHaarPoincareTensor.prodDeriv j.1 a g U) ^ 2)
  -- Recombine `a₀` and `ι'` into `prodGamma g`.
  have hsplit_gam : ∀ U : ι → SUN N,
      SUNHaarPoincareTensor.prodGamma g U =
        (∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv a₀ a g U) ^ 2) +
        (∑ j : ι', ∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv j.1 a g U) ^ 2) := by
    intro U
    unfold SUNHaarPoincareTensor.prodGamma
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
    congr 1
    rw [Finset.sum_subtype (Finset.univ.erase a₀) (p := fun i => i ≠ a₀) (fun i => by simp)]
  have hgam_add : ∫ U, SUNHaarPoincareTensor.prodGamma g U ∂μ =
      (∫ U, (∑ a : GellMannIndex N, (SUNHaarPoincareTensor.prodDeriv a₀ a g U) ^ 2) ∂μ) +
      (∫ U, (∑ j : ι', ∑ a : GellMannIndex N,
        (SUNHaarPoincareTensor.prodDeriv j.1 a g U) ^ 2) ∂μ) := by
    simp_rw [hsplit_gam]
    exact integral_add
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
        (continuous_finsetSum _ fun a _ => (hg.2 a₀ a).1.pow 2))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
        (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
          (hg.2 j.1 a).1.pow 2))
  rw [hchain_ent, hgam_add, mul_add]
  exact add_le_add hterm1 hterm2

/-- **Zero-Loss Product Tensorization of the `SU(N)` Haar Log-Sobolev Inequality**:
    if single-link `SU(N)` Haar measure obeys LSI with constant `ρ > 0`, then the product Haar
    measure on `ι → SU(N)` obeys LSI with the EXACT SAME constant `ρ` for every finite `ι`! -/
theorem prodHaar_lsi_tensorize {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : SatisfiesSingleLinkLSI N ρ) :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (_hn : Fintype.card ι = n),
      SatisfiesProdLSI N ι (Measure.pi (fun _ : ι => SUNHaar.sunHaarMeasure N)) ρ
  | 0, ι, _, _, hn => by
      intro g _
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
      have : Subsingleton (ι → SUN N) := inferInstance
      let μ := Measure.pi (fun _ : ι => SUNHaar.sunHaarMeasure N)
      have hconst : ∀ U : ι → SUN N, g U = g (fun i => isEmptyElim i) :=
        fun U => congrArg g (Subsingleton.elim _ _)
      have hent0 : prodEntropy N ι μ (fun U => (g U) ^ 2) = 0 := by
        unfold prodEntropy
        have h1' : (fun U : ι → SUN N => (g U) ^ 2 * Real.log ((g U) ^ 2)) =
            fun _ => (g (fun i => isEmptyElim i)) ^ 2 * Real.log ((g (fun i => isEmptyElim i)) ^ 2) :=
          funext fun U => by rw [hconst U]
        have h2' : (fun U : ι → SUN N => (g U) ^ 2) =
            fun _ => (g (fun i => isEmptyElim i)) ^ 2 := funext fun U => by rw [hconst U]
        rw [h1', h2', integral_const, integral_const, probReal_univ, one_smul, one_smul, sub_self]
      have hgam0 : ∫ U : ι → SUN N, SUNHaarPoincareTensor.prodGamma g U ∂μ = 0 := by
        have h : ∀ U, SUNHaarPoincareTensor.prodGamma g U = 0 := fun U => by
          unfold SUNHaarPoincareTensor.prodGamma; simp
        simp_rw [h, integral_zero]
      rw [hent0, hgam0, mul_zero]
  | n + 1, ι, _, _, hn => by
      have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨a₀⟩ := hne
      let ι' := { i : ι // i ≠ a₀ }
      have hcard' : Fintype.card ι' = n := by
        change Fintype.card { i : ι // ¬ i = a₀ } = n
        have h := Fintype.card_subtype_compl (fun i : ι => i = a₀)
        simp only [Fintype.card_unique] at h
        rw [hn] at h
        omega
      have hIH := prodHaar_lsi_tensorize hρ h1 n hcard'
      let μ := Measure.pi (fun _ : ι => SUNHaar.sunHaarMeasure N)
      -- Extend from strictly positive `g` to arbitrary `IsProdC1` `g` via `g_ε = √(g² + ε²)`.
      intro g hg
      have hε_bound : ∀ ε : ℝ, 0 < ε →
          prodEntropy N ι μ (fun U => (g U) ^ 2 + ε ^ 2) ≤
            (2 / ρ) * ∫ U, SUNHaarPoincareTensor.prodGamma g U ∂μ := by
        intro ε hε
        obtain ⟨hgε_C1, hgε_gam⟩ := isProdC1_sqrt_sq_add_sq hg hε
        have hpos_ε : ∀ U, 0 < Real.sqrt ((g U) ^ 2 + ε ^ 2) :=
          fun U => Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
        have hlsi := prodHaar_lsi_tensorize_pos_step hρ h1 a₀ hIH hgε_C1 hpos_ε
        have hsq : (fun U => (Real.sqrt ((g U) ^ 2 + ε ^ 2)) ^ 2) = fun U => (g U) ^ 2 + ε ^ 2 :=
          funext fun U => Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        rw [hsq] at hlsi
        refine hlsi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact integral_mono
          (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
            (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => (hgε_C1.2 i a).1.pow 2))
          (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
            (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => (hg.2 i a).1.pow 2))
          hgε_gam
      exact le_of_tendsto (prodEntropy_tendsto_add_sq μ hg.1)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => hε_bound ε hε)

/-- **Zero-Loss Product LSI Tensorization on `FiniteBoxConfig N Λ`**:
    single-link `SU(N)` Haar LSI with constant `ρ > 0` implies `SatisfiesBoxLSI N Λ (boxHaarMeasure N Λ) ρ`
    with zero loss in the constant (completely independent of box volume `|Λ|`). -/
theorem boxHaar_lsi_tensorize {N : ℕ} (Λ : SymmetricBox) {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : SatisfiesSingleLinkLSI N ρ) :
    SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxHaarMeasure N Λ) ρ :=
  prodHaar_lsi_tensorize hρ h1 (Fintype.card Λ.boxLinks) rfl

/-- **Exact Holley–Stroock Bounded-Perturbation Theorem for `SatisfiesBoxLSI`** (covering all
    `IsBoxC1` observables, including vanishing ones, via `√(g² + ε²)` regularization). -/
theorem holley_stroock_boxLSI {N : ℕ} {Λ : SymmetricBox}
    (μ ν : Measure (FiniteBoxConfig N Λ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w : FiniteBoxConfig N Λ → ℝ) (hw_cont : Continuous w)
    {c_min c_max ρ₀ : ℝ} (hc_min : 0 < c_min) (hc_max : 0 < c_max) (hρ₀ : 0 < ρ₀)
    (hw_lo : ∀ U, c_min ≤ w U) (hw_hi : ∀ U, w U ≤ c_max)
    (hν_eq : ∀ f : FiniteBoxConfig N Λ → ℝ, Continuous f → ∫ U, f U ∂ν = ∫ U, w U * f U ∂μ)
    (hLSI : SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ μ ρ₀) :
    SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ ν ((c_min / c_max) * ρ₀) := by
  intro g hg
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      SUNHaarPoincareTensor.boxEntropy N Λ ν (fun U => (g U) ^ 2 + ε ^ 2) ≤
        (2 / ((c_min / c_max) * ρ₀)) * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ g U ∂ν := by
    intro ε hε
    obtain ⟨hgε_C1, hgε_gam⟩ := isProdC1_sqrt_sq_add_sq hg hε
    have hh_cont : Continuous (fun U => (g U) ^ 2 + ε ^ 2) := (hg.1.pow 2).add continuous_const
    have hh_pos : ∀ U, 0 < (g U) ^ 2 + ε ^ 2 :=
      fun U => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
    have hhs := SUNHaarPoincareTensor.holley_stroock_entropy_le μ ν w hw_cont hw_hi hν_eq
      hh_cont hh_pos
    have hlsi := hLSI (fun U => Real.sqrt ((g U) ^ 2 + ε ^ 2)) hgε_C1
    have hsq : (fun U => (Real.sqrt ((g U) ^ 2 + ε ^ 2)) ^ 2) = fun U => (g U) ^ 2 + ε ^ 2 :=
      funext fun U => Real.sq_sqrt (hh_pos U).le
    rw [hsq] at hlsi
    have hgam_cont : Continuous (SUNHaarPoincareTensor.boxGamma N Λ g) :=
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => (hg.2 l a).1.pow 2
    have hgamε_cont : Continuous (SUNHaarPoincareTensor.boxGamma N Λ
        (fun U => Real.sqrt ((g U) ^ 2 + ε ^ 2))) :=
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => (hgε_C1.2 l a).1.pow 2
    have hgam_nn : ∀ U, 0 ≤ SUNHaarPoincareTensor.boxGamma N Λ g U :=
      fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdir_le : ∫ U, SUNHaarPoincareTensor.boxGamma N Λ
        (fun V => Real.sqrt ((g V) ^ 2 + ε ^ 2)) U ∂μ ≤
        c_min⁻¹ * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ g U ∂ν := by
      rw [hν_eq _ hgam_cont, ← integral_const_mul]
      refine integral_mono (SUNHaarPoincareTensor.integrable_of_continuous_prod hgamε_cont)
        (SUNHaarPoincareTensor.integrable_of_continuous_prod
          (continuous_const.mul (hw_cont.mul hgam_cont))) fun U => ?_
      have h1 : (1 : ℝ) ≤ c_min⁻¹ * w U := by
        have hm := mul_le_mul_of_nonneg_left (hw_lo U) (inv_nonneg.mpr hc_min.le)
        rw [inv_mul_cancel₀ hc_min.ne'] at hm
        exact hm
      calc SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.sqrt ((g V) ^ 2 + ε ^ 2)) U
          ≤ SUNHaarPoincareTensor.boxGamma N Λ g U := hgε_gam U
        _ = 1 * SUNHaarPoincareTensor.boxGamma N Λ g U := (one_mul _).symm
        _ ≤ (c_min⁻¹ * w U) * SUNHaarPoincareTensor.boxGamma N Λ g U :=
            mul_le_mul_of_nonneg_right h1 (hgam_nn U)
        _ = c_min⁻¹ * (w U * SUNHaarPoincareTensor.boxGamma N Λ g U) := by ring
    calc SUNHaarPoincareTensor.boxEntropy N Λ ν (fun U => (g U) ^ 2 + ε ^ 2)
        ≤ c_max * SUNHaarPoincareTensor.boxEntropy N Λ μ (fun U => (g U) ^ 2 + ε ^ 2) := hhs
      _ ≤ c_max * ((2 / ρ₀) * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ
            (fun V => Real.sqrt ((g V) ^ 2 + ε ^ 2)) U ∂μ) :=
          mul_le_mul_of_nonneg_left hlsi hc_max.le
      _ ≤ c_max * ((2 / ρ₀) * (c_min⁻¹ * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ g U ∂ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir_le (by positivity)) hc_max.le
      _ = (2 / ((c_min / c_max) * ρ₀)) * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ g U ∂ν := by
          field_simp [hc_min.ne', hc_max.ne', hρ₀.ne']
  exact le_of_tendsto (prodEntropy_tendsto_add_sq ν hg.1)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => hε_bound ε hε)

/-- **Exact Holley–Stroock Bounded-Perturbation LSI for the 4D `SU(N)` Wilson Gibbs Measure
    on Finite Boxes for ALL `β ≥ 0`**:
    `SatisfiesBoxLSI N Λ (boxHaarMeasure N Λ) ρ₀` implies
    `SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) (ρ₀ * exp(-2 β |Λ_P|))`. -/
theorem wilson_holley_stroock_boxLSI {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox) {β ρ₀ : ℝ}
    (hβ : 0 ≤ β) (hρ₀ : 0 < ρ₀)
    (hHaarLSI : SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxHaarMeasure N Λ) ρ₀) :
    SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ)
      (ρ₀ * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ))) := by
  set Z := boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ
  have hZpos : 0 < Z := boxWilsonPartitionFn_pos N β Λ
  have hc_min : 0 < Z⁻¹ * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) :=
    mul_pos (inv_pos.mpr hZpos) (Real.exp_pos _)
  have hc_max : 0 < Z⁻¹ := inv_pos.mpr hZpos
  have hhs := holley_stroock_boxLSI (boxHaarMeasure N Λ) (boxWilsonMeasure N β Λ)
    (boxWilsonDensity N β Λ) (continuous_boxWilsonDensity N β Λ) hc_min hc_max hρ₀
    (fun U => (boxWilsonDensity_bounds hN hβ Λ U).1)
    (fun U => (boxWilsonDensity_bounds hN hβ Λ U).2)
    (fun f _ => integral_boxWilsonMeasure_eq_density N β Λ f)
    hHaarLSI
  have hratio : (Z⁻¹ * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) / Z⁻¹) * ρ₀ =
      ρ₀ * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) := by
    field_simp [hZpos.ne']
  rw [hratio] at hhs
  exact hhs

/-- **Unconditional Holley–Stroock Entropy Comparison** for the 4D Wilson Gibbs measure on any
    finite box `Λ : SymmetricBox` and any `β ≥ 0`:
    `Ent_{Λ,β}(h) ≤ exp(2 β |Λ_P|) * Ent_{Haar}(h)` for all strictly positive continuous `h`. -/
theorem wilson_holley_stroock_entropy_le {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) {h : FiniteBoxConfig N Λ → ℝ} (hh_cont : Continuous h) (hh_pos : ∀ U, 0 < h U) :
    SUNHaarPoincareTensor.boxEntropy N Λ (boxWilsonMeasure N β Λ) h ≤
      Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
        SUNHaarPoincareTensor.boxEntropy N Λ (boxHaarMeasure N Λ) h := by
  have hZlo := (boxWilsonPartitionFn_bounds hN hβ Λ).1
  have hw_hi : ∀ U, boxWilsonDensity N β Λ U ≤ Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) := by
    intro U
    have h1 := (boxWilsonDensity_bounds hN hβ Λ U).2
    have hZinv : (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ ≤
        (Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) hZlo
    rw [← Real.exp_neg, neg_mul, neg_mul, neg_neg] at hZinv
    exact h1.trans hZinv
  exact SUNHaarPoincareTensor.holley_stroock_entropy_le (boxHaarMeasure N Λ) (boxWilsonMeasure N β Λ)
    (boxWilsonDensity N β Λ) (continuous_boxWilsonDensity N β Λ) hw_hi
    (fun f _ => integral_boxWilsonMeasure_eq_density N β Λ f) hh_cont hh_pos

/-- Elementary cubic lower bound for Rothaus/Taylor linearization of LSI:
    for all `|x| ≤ 1 / 2`, `2 x + 3 x² - 4 |x|³ ≤ (1 + x)² log((1 + x)²)`. -/
lemma sq_mul_log_sq_lower_bound {x : ℝ} (hx : |x| ≤ 1 / 2) :
    2 * x + 3 * x ^ 2 - 4 * |x| ^ 3 ≤ (1 + x) ^ 2 * Real.log ((1 + x) ^ 2) := by
  have h1x_pos : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hlog_sq : Real.log ((1 + x) ^ 2) = 2 * Real.log (1 + x) := by
    rw [Real.log_pow]; ring
  rw [hlog_sq]
  by_cases hsign : 0 ≤ x
  · -- Case `x ≥ 0`: `2 (1 + x)² log(1 + x) - 2 x - 3 x² ≥ 0 ≥ -4 |x|³`.
    let ψ : ℝ → ℝ := fun t => 2 * (1 + t) ^ 2 * Real.log (1 + t) - 2 * t - 3 * t ^ 2
    let ξ : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t
    have h1c : ContinuousOn (fun t : ℝ => 1 + t) (Set.Ici (0 : ℝ)) :=
      (continuous_const.add continuous_id).continuousOn
    have hξ_mono : MonotoneOn ξ (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((h1c.mul (h1c.log fun t ht => by have : (0 : ℝ) ≤ t := ht; linarith)).sub continuousOn_id)
        (fun t ht => by
          have ht0 : 0 < t := by simpa [interior_Ici] using ht
          have h1 : HasDerivAt (fun s => 1 + s) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
          exact ((h1.fun_mul (h1.log (by linarith))).fun_sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht0 : 0 < t := by simpa [interior_Ici] using ht
          have h1 : HasDerivAt (fun s => 1 + s) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
          have hd := (h1.fun_mul (h1.log (by linarith))).fun_sub (hasDerivAt_id' t)
          dsimp only [ξ]
          rw [hd.deriv]
          have hsimp : 1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t)) - 1 = Real.log (1 + t) := by
            field_simp [show (1 + t : ℝ) ≠ 0 by linarith]; ring
          rw [hsimp]
          exact Real.log_nonneg (by linarith))
    have hξ_nn : ∀ t ≥ 0, 0 ≤ ξ t := fun t ht => by
      have h0 := hξ_mono (Set.mem_Ici.mpr le_rfl) ht ht
      simpa [ξ] using h0
    have hψ_mono : MonotoneOn ψ (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((((continuousOn_const.mul (h1c.pow 2)).mul
          (h1c.log fun t ht => by have : (0 : ℝ) ≤ t := ht; linarith)).sub
          (continuousOn_const.mul continuousOn_id)).sub
          (continuousOn_const.mul (continuousOn_id.pow 2)))
        (fun t ht => by
          have ht0 : 0 < t := by simpa [interior_Ici] using ht
          have h1 : HasDerivAt (fun s => 1 + s) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
          have hd := ((((h1.fun_pow 2).const_mul 2).fun_mul (h1.log (by linarith))).fun_sub
            ((hasDerivAt_id' t).const_mul 2)).fun_sub (((hasDerivAt_id' t).fun_pow 2).const_mul 3)
          exact hd.differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht0 : 0 < t := by simpa [interior_Ici] using ht
          have h1 : HasDerivAt (fun s => 1 + s) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
          have hd := ((((h1.fun_pow 2).const_mul 2).fun_mul (h1.log (by linarith))).fun_sub
            ((hasDerivAt_id' t).const_mul 2)).fun_sub (((hasDerivAt_id' t).fun_pow 2).const_mul 3)
          dsimp only [ψ]
          rw [hd.deriv]
          simp only [Nat.cast_ofNat]
          have hsimp : 2 * (2 * (1 + t) ^ (2 - 1) * 1) * Real.log (1 + t) +
              2 * (1 + t) ^ 2 * (1 / (1 + t)) - 2 * 1 - 3 * (2 * t ^ (2 - 1) * 1) =
              4 * ξ t := by
            dsimp only [ξ]
            field_simp [show (1 + t : ℝ) ≠ 0 by linarith]
            ring
          rw [hsimp]
          linarith [hξ_nn t ht0.le])
    have hψ_nn : 0 ≤ ψ x := by
      have h0 := hψ_mono (Set.mem_Ici.mpr le_rfl) hsign hsign
      simpa [ψ] using h0
    have hcub : 0 ≤ 4 * |x| ^ 3 := by positivity
    dsimp only [ψ] at hψ_nn
    linarith
  · -- Case `-1/2 ≤ x < 0`: set `u = -x ∈ (0, 1/2]` and apply `monotoneOn_of_deriv_nonneg` twice.
    push Not at hsign
    set u : ℝ := -x
    have hu_nn : 0 ≤ u := by linarith
    have hu_le : u ≤ 1 / 2 := by linarith [(abs_le.mp hx).1]
    have habs_u : |x| = u := by rw [abs_of_neg hsign]
    let η : ℝ → ℝ := fun s => 2 * (1 - s) ^ 2 * Real.log (1 - s) + 2 * s - 3 * s ^ 2 + 4 * s ^ 3
    let η' : ℝ → ℝ := fun s => -4 * (1 - s) * Real.log (1 - s) - 4 * s + 12 * s ^ 2
    have hsubc : ContinuousOn (fun s : ℝ => 1 - s) (Set.Icc (0 : ℝ) (1 / 2)) :=
      (continuous_const.sub continuous_id).continuousOn
    have hη'_mono : MonotoneOn η' (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        ((((continuousOn_const.mul hsubc).mul
          (hsubc.log fun s hs => by linarith [hs.2])).sub
          (continuousOn_const.mul continuousOn_id)).add
          (continuousOn_const.mul (continuousOn_id.pow 2)))
        (fun s hs => by
          rw [interior_Icc] at hs
          have h1 : HasDerivAt (fun r => 1 - r) (-1) s := by simpa using (hasDerivAt_id' s).const_sub 1
          have hd := (((h1.const_mul (-4)).fun_mul (h1.log (by linarith [hs.2]))).fun_sub
            ((hasDerivAt_id' s).const_mul 4)).fun_add (((hasDerivAt_id' s).fun_pow 2).const_mul 12)
          exact hd.differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          have h1 : HasDerivAt (fun r => 1 - r) (-1) s := by simpa using (hasDerivAt_id' s).const_sub 1
          have hd := (((h1.const_mul (-4)).fun_mul (h1.log (by linarith [hs.2]))).fun_sub
            ((hasDerivAt_id' s).const_mul 4)).fun_add (((hasDerivAt_id' s).fun_pow 2).const_mul 12)
          dsimp only [η']
          rw [hd.deriv]
          simp only [Nat.cast_ofNat]
          have h1s_pos : 0 < 1 - s := by linarith [hs.2]
          have hsimp : -4 * -1 * Real.log (1 - s) + -4 * (1 - s) * (-1 / (1 - s)) - 4 * 1 +
              12 * (2 * s ^ (2 - 1) * 1) = 4 * (Real.log (1 - s) + 6 * s) := by
            field_simp [h1s_pos.ne']; ring
          rw [hsimp]
          have hlog_ub := Real.log_le_sub_one_of_pos (inv_pos.mpr h1s_pos)
          rw [Real.log_inv] at hlog_ub
          have hinv_le : (1 - s)⁻¹ - 1 ≤ 2 * s := by
            have h2s : 1 / 2 ≤ 1 - s := by linarith [hs.2]
            have h1' : (1 - s)⁻¹ - 1 = s / (1 - s) := by field_simp [h1s_pos.ne']; ring
            rw [h1', div_le_iff₀ h1s_pos]
            nlinarith [hs.1]
          linarith [hs.1])
    have hη'_nn : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ η' s := fun s hs => by
      have h0 := hη'_mono ⟨le_rfl, by norm_num⟩ hs hs.1
      simpa [η'] using h0
    have hη_mono : MonotoneOn η (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (((((continuousOn_const.mul (hsubc.pow 2)).mul
          (hsubc.log fun s hs => by linarith [hs.2])).add
          (continuousOn_const.mul continuousOn_id)).sub
          (continuousOn_const.mul (continuousOn_id.pow 2))).add
          (continuousOn_const.mul (continuousOn_id.pow 3)))
        (fun s hs => by
          rw [interior_Icc] at hs
          have h1 : HasDerivAt (fun r => 1 - r) (-1) s := by simpa using (hasDerivAt_id' s).const_sub 1
          have hd := (((((h1.fun_pow 2).const_mul 2).fun_mul (h1.log (by linarith [hs.2]))).fun_add
            ((hasDerivAt_id' s).const_mul 2)).fun_sub (((hasDerivAt_id' s).fun_pow 2).const_mul 3)).fun_add
            (((hasDerivAt_id' s).fun_pow 3).const_mul 4)
          exact hd.differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          have h1 : HasDerivAt (fun r => 1 - r) (-1) s := by simpa using (hasDerivAt_id' s).const_sub 1
          have hd := (((((h1.fun_pow 2).const_mul 2).fun_mul (h1.log (by linarith [hs.2]))).fun_add
            ((hasDerivAt_id' s).const_mul 2)).fun_sub (((hasDerivAt_id' s).fun_pow 2).const_mul 3)).fun_add
            (((hasDerivAt_id' s).fun_pow 3).const_mul 4)
          dsimp only [η]
          rw [hd.deriv]
          simp only [Nat.cast_ofNat]
          have h1s_pos : 0 < 1 - s := by linarith [hs.2]
          have hsimp : 2 * (2 * (1 - s) ^ (2 - 1) * -1) * Real.log (1 - s) +
              2 * (1 - s) ^ 2 * (-1 / (1 - s)) + 2 * 1 - 3 * (2 * s ^ (2 - 1) * 1) +
              4 * (3 * s ^ (3 - 1) * 1) = η' s := by
            dsimp only [η']
            field_simp [h1s_pos.ne']; ring
          rw [hsimp]
          exact hη'_nn s ⟨hs.1.le, hs.2.le⟩)
    have hη_nn : 0 ≤ η u := by
      have h0 := hη_mono ⟨le_rfl, by norm_num⟩ ⟨hu_nn, hu_le⟩ hu_nn
      simpa [η] using h0
    have hux : 1 + x = 1 - u := by dsimp only [u]; ring
    rw [habs_u, hux]
    dsimp only [η] at hη_nn
    have hx_eq : x = -u := by dsimp only [u]; ring
    rw [hx_eq]
    linarith

/-- **Rothaus/Taylor Linearization (`SatisfiesBoxLSI → Poincaré`)**:
    any probability measure `μ` on `FiniteBoxConfig N Λ` obeying `SatisfiesBoxLSI N Λ μ ρ` (`ρ > 0`)
    automatically obeys the Poincaré inequality `Var_μ(F) ≤ ρ⁻¹ ∫ boxGamma F dμ` for every
    `IsBoxC1` observable `F`. -/
theorem poincare_of_satisfiesBoxLSI {N : ℕ} {Λ : SymmetricBox}
    (μ : Measure (FiniteBoxConfig N Λ)) [IsProbabilityMeasure μ] {ρ : ℝ} (hρ : 0 < ρ)
    (hLSI : SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ μ ρ)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : SUNHaarPoincareTensor.IsBoxC1 N Λ F) :
    ∫ U, (F U - ∫ V, F V ∂μ) ^ 2 ∂μ ≤
      ρ⁻¹ * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂μ := by
  have _ := hρ
  set m : ℝ := ∫ V, F V ∂μ
  let F₀ : FiniteBoxConfig N Λ → ℝ := fun U => F U - m
  set V : ℝ := ∫ U, (F₀ U) ^ 2 ∂μ
  set D : ℝ := ∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂μ
  have hF₀_cont : Continuous F₀ := hF.1.sub continuous_const
  have hF₀_mean : ∫ U, F₀ U ∂μ = 0 := by
    have h1 := SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) hF.1
    change ∫ U, (F U - m) ∂μ = 0
    rw [integral_sub h1 (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF₀_cont.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM (fun _ => 1) (Set.mem_univ _))
  have hF₀_abs : ∀ U, |F₀ U| ≤ M := fun U => by simpa [Real.norm_eq_abs] using hM U (Set.mem_univ U)
  have hV_nn : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  -- Show `V ≤ ρ⁻¹ * D + δ` for every `δ > 0`.
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set K : ℝ := 2 * M ^ 3 + V ^ 2 / 2 + 1
  have hK_pos : 0 < K := by positivity
  set ε : ℝ := min (1 / (2 * (M + 1))) (min 1 (δ / K))
  have hε_pos : 0 < ε := by
    refine lt_min (by positivity) (lt_min one_pos (div_pos hδ hK_pos))
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_leM : ε * M ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * (M + 1)) := min_le_left _ _
    calc ε * M ≤ (1 / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right h1 hM_nn
      _ ≤ (1 / (2 * (M + 1))) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
  have hε_K : ε * K ≤ δ := by
    have h1 : ε ≤ δ / K := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ hK_pos).mp h1
  let φ : ℝ → ℝ := fun x => 1 + ε * (x - m)
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hcomp := SUNHaarPoincareTensor.isBoxC1_comp_contDiff hF hφ_cd
  let g : FiniteBoxConfig N Λ → ℝ := fun U => φ (F U)
  have hlsi := hLSI g hcomp.1
  have hφ_der : ∀ x : ℝ, deriv φ x = ε := fun x => by
    have hd : HasDerivAt φ ε x := by
      have h0 := (hasDerivAt_const x (1 : ℝ)).fun_add (((hasDerivAt_id' x).sub_const m).const_mul ε)
      have h0' : (0 : ℝ) + ε * 1 = ε := by ring
      rw [h0'] at h0
      exact h0
    exact hd.deriv
  have hgam_g : ∫ U, SUNHaarPoincareTensor.boxGamma N Λ g U ∂μ = ε ^ 2 * D := by
    have hpt : ∀ U, SUNHaarPoincareTensor.boxGamma N Λ g U =
        ε ^ 2 * SUNHaarPoincareTensor.boxGamma N Λ F U := fun U => by
      have h := hcomp.2.2 U
      rw [hφ_der] at h
      exact h
    simp_rw [hpt, integral_const_mul]
    rfl
  have hg2_int : ∫ U, (g U) ^ 2 ∂μ = 1 + ε ^ 2 * V := by
    have hpt : (fun U => (g U) ^ 2) = fun U => (1 + (2 * ε) * F₀ U) + ε ^ 2 * (F₀ U) ^ 2 := by
      funext U; dsimp only [g, φ, F₀]; ring
    have h1 : Integrable (fun U => (2 * ε) * F₀ U) μ :=
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) hF₀_cont).const_mul (2 * ε)
    have h2 : Integrable (fun U => ε ^ 2 * (F₀ U) ^ 2) μ :=
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) (hF₀_cont.pow 2)).const_mul (ε ^ 2)
    have h12 : Integrable (fun U => 1 + (2 * ε) * F₀ U) μ :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
        (continuous_const.add (continuous_const.mul hF₀_cont))
    rw [hpt, integral_add h12 h2, integral_add (integrable_const (1 : ℝ)) h1,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hF₀_mean]
    ring
  -- Lower bound `∫ g² log(g²) ≥ 3 ε² V - 4 ε³ M³`.
  have hterm1_ge : 3 * ε ^ 2 * V - 4 * ε ^ 3 * M ^ 3 ≤
      ∫ U, (g U) ^ 2 * Real.log ((g U) ^ 2) ∂μ := by
    have hpt_lb : ∀ U, (2 * ε * F₀ U + 3 * ε ^ 2 * (F₀ U) ^ 2) - 4 * ε ^ 3 * M ^ 3 ≤
        (g U) ^ 2 * Real.log ((g U) ^ 2) := by
      intro U
      have habs : |ε * F₀ U| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hε_pos]
        exact (mul_le_mul_of_nonneg_left (hF₀_abs U) hε_pos.le).trans hε_leM
      have hlb := sq_mul_log_sq_lower_bound habs
      have hcub : |ε * F₀ U| ^ 3 ≤ ε ^ 3 * M ^ 3 := by
        rw [abs_mul, abs_of_pos hε_pos, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hF₀_abs U) 3) (by positivity)
      change (2 * ε * F₀ U + 3 * ε ^ 2 * (F₀ U) ^ 2) - 4 * ε ^ 3 * M ^ 3 ≤
        (1 + ε * F₀ U) ^ 2 * Real.log ((1 + ε * F₀ U) ^ 2)
      nlinarith
    have h1 : Integrable (fun U => 2 * ε * F₀ U) μ :=
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) hF₀_cont).const_mul (2 * ε)
    have h2 : Integrable (fun U => 3 * ε ^ 2 * (F₀ U) ^ 2) μ :=
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) (hF₀_cont.pow 2)).const_mul (3 * ε ^ 2)
    have h12 : Integrable (fun U => 2 * ε * F₀ U + 3 * ε ^ 2 * (F₀ U) ^ 2) μ :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
        ((continuous_const.mul hF₀_cont).add (continuous_const.mul (hF₀_cont.pow 2)))
    have h123 : Integrable (fun U => (2 * ε * F₀ U + 3 * ε ^ 2 * (F₀ U) ^ 2) - 4 * ε ^ 3 * M ^ 3) μ :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
        (((continuous_const.mul hF₀_cont).add (continuous_const.mul (hF₀_cont.pow 2))).sub continuous_const)
    have hg2_log : Integrable (fun U => (g U) ^ 2 * Real.log ((g U) ^ 2)) μ :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
        (Real.continuous_mul_log.comp (hcomp.1.1.pow 2))
    have hmono := integral_mono h123 hg2_log hpt_lb
    rw [integral_sub h12 (integrable_const (4 * ε ^ 3 * M ^ 3)),
      integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hF₀_mean] at hmono
    linarith
  -- Upper bound `(1 + ε² V) log(1 + ε² V) ≤ ε² V + ε⁴ V²`.
  have hterm2_le : (1 + ε ^ 2 * V) * Real.log (1 + ε ^ 2 * V) ≤ ε ^ 2 * V + ε ^ 4 * V ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + ε ^ 2 * V by positivity)
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 + ε ^ 2 * V by positivity)
    nlinarith
  unfold SUNHaarPoincareTensor.boxEntropy at hlsi
  rw [hg2_int, hgam_g] at hlsi
  have hcomb : 2 * ε ^ 2 * V - 4 * ε ^ 3 * M ^ 3 - ε ^ 4 * V ^ 2 ≤ (2 / ρ) * (ε ^ 2 * D) := by
    linarith
  have h2eps2_pos : 0 < 2 * ε ^ 2 := by positivity
  have hdiv : V - 2 * ε * M ^ 3 - ε ^ 2 * V ^ 2 / 2 ≤ ρ⁻¹ * D := by
    have hrew : 2 * ε ^ 2 * (V - 2 * ε * M ^ 3 - ε ^ 2 * V ^ 2 / 2) =
        2 * ε ^ 2 * V - 4 * ε ^ 3 * M ^ 3 - ε ^ 4 * V ^ 2 := by ring
    have hrew2 : 2 * ε ^ 2 * (ρ⁻¹ * D) = (2 / ρ) * (ε ^ 2 * D) := by ring
    nlinarith
  have herr_le : 2 * ε * M ^ 3 + ε ^ 2 * V ^ 2 / 2 ≤ δ := by
    have he2 : ε ^ 2 ≤ ε := by nlinarith
    have h1 : 2 * ε * M ^ 3 + ε ^ 2 * V ^ 2 / 2 ≤ ε * (2 * M ^ 3 + V ^ 2 / 2 + 1) := by
      nlinarith [sq_nonneg V]
    exact h1.trans hε_K
  linarith

/-! ## 5. Exact Herbst Sub-Gaussian MGF & Chernoff Tail Concentration under `boxWilsonMeasure` -/

/-- **Herbst Sub-Gaussian MGF Bound under the 4D Wilson Gibbs Measure** (both under
    `boxWilsonMeasure N β Λ` and canonical `Defs.boxWilsonExpectation`). -/
theorem wilson_herbst_mgf {N : ℕ} (Λ : SymmetricBox) (β : ℝ) {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hLSI : SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) ρ)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : SUNHaarPoincareTensor.IsBoxC1 N Λ F)
    (hLip : ∀ U, SUNHaarPoincareTensor.boxGamma N Λ F U ≤ L ^ 2) (lam : ℝ) :
    (∫ U : FiniteBoxConfig N Λ,
        Real.exp (lam * (F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)))
        ∂(boxWilsonMeasure N β Λ) ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ))) ∧
    ((boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (Real.exp (lam * (F (WilsonHessianBakryEmery.restrictBox V) -
          (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun W => (F (WilsonHessianBakryEmery.restrictBox W) : ℂ))).re)) : ℂ))).re ≤
      Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ))) := by
  have hmgf := SUNHaarPoincareTensor.herbst_subgaussian (boxWilsonMeasure N β Λ) hρ hL hLSI hF hLip lam
  refine ⟨hmgf, ?_⟩
  rw [← integral_boxWilsonMeasure_eq_re_expectation N β Λ F,
    ← integral_boxWilsonMeasure_eq_re_expectation N β Λ
      (fun U => Real.exp (lam * (F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ))))]
  exact hmgf

/-- **One-Sided Chernoff Sub-Gaussian Tail Inequality under the 4D Wilson Gibbs Measure**:
    `μ_{Λ,β}.real {U | r ≤ F U - E[F]} ≤ exp(-(ρ r²) / (2 L²))` for all `r ≥ 0`, `L > 0`. -/
theorem wilson_herbst_tail_upper {N : ℕ} (Λ : SymmetricBox) (β : ℝ) {ρ L r : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hr : 0 ≤ r)
    (hLSI : SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) ρ)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : SUNHaarPoincareTensor.IsBoxC1 N Λ F)
    (hLip : ∀ U, SUNHaarPoincareTensor.boxGamma N Λ F U ≤ L ^ 2) :
    (boxWilsonMeasure N β Λ).real
      {U : FiniteBoxConfig N Λ | r ≤ F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)} ≤
      Real.exp (-(ρ * r ^ 2) / (2 * L ^ 2)) := by
  let μ := boxWilsonMeasure N β Λ
  have _ := hρ
  set m : ℝ := ∫ V, F V ∂μ
  set lam : ℝ := ρ * r / L ^ 2
  have hlam_nn : 0 ≤ lam := div_nonneg (mul_nonneg hρ.le hr) (sq_nonneg L)
  have hmgf := (wilson_herbst_mgf Λ β hρ hL.le hLSI hF hLip lam).1
  let f : FiniteBoxConfig N Λ → ℝ := fun U => Real.exp (lam * (F U - m))
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (continuous_const.mul (hF.1.sub continuous_const))
  have hf_int : Integrable f μ := SUNHaarPoincareTensor.integrable_of_continuous_prod hf_cont
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := f)
    (ae_of_all _ fun U => (Real.exp_pos _).le) hf_int (Real.exp (lam * r))
  have hsub : {U : FiniteBoxConfig N Λ | r ≤ F U - m} ⊆
      {U : FiniteBoxConfig N Λ | Real.exp (lam * r) ≤ f U} := fun U hU =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hU hlam_nn)
  have hmeas_le : μ.real {U : FiniteBoxConfig N Λ | r ≤ F U - m} ≤
      μ.real {U : FiniteBoxConfig N Λ | Real.exp (lam * r) ≤ f U} :=
    measureReal_mono hsub
  have hexp_pos : 0 < Real.exp (lam * r) := Real.exp_pos _
  have hstep : Real.exp (lam * r) * μ.real {U : FiniteBoxConfig N Λ | r ≤ F U - m} ≤
      Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ)) :=
    (mul_le_mul_of_nonneg_left hmeas_le hexp_pos.le).trans (hmarkov.trans hmgf)
  have hdiv : μ.real {U : FiniteBoxConfig N Λ | r ≤ F U - m} ≤
      Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ)) / Real.exp (lam * r) :=
    (le_div_iff₀' hexp_pos).mpr hstep
  have hopt : Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ)) / Real.exp (lam * r) =
      Real.exp (-(ρ * r ^ 2) / (2 * L ^ 2)) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp only [lam]
    field_simp [hρ.ne', hL.ne']
    ring
  rw [hopt] at hdiv
  exact hdiv

/-- **Two-Sided Chernoff Sub-Gaussian Tail Inequality under the 4D Wilson Gibbs Measure**:
    `μ_{Λ,β}.real {U | r ≤ |F U - E[F]|} ≤ 2 exp(-(ρ r²) / (2 L²))` for all `r ≥ 0`, `L > 0`. -/
theorem wilson_herbst_tail_two_sided {N : ℕ} (Λ : SymmetricBox) (β : ℝ) {ρ L r : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hr : 0 ≤ r)
    (hLSI : SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) ρ)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : SUNHaarPoincareTensor.IsBoxC1 N Λ F)
    (hLip : ∀ U, SUNHaarPoincareTensor.boxGamma N Λ F U ≤ L ^ 2) :
    (boxWilsonMeasure N β Λ).real
      {U : FiniteBoxConfig N Λ | r ≤ |F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)|} ≤
      2 * Real.exp (-(ρ * r ^ 2) / (2 * L ^ 2)) := by
  let μ := boxWilsonMeasure N β Λ
  have _ := hρ
  set m : ℝ := ∫ V, F V ∂μ
  have hup := wilson_herbst_tail_upper Λ β hρ hL hr hLSI hF hLip
  -- Apply the upper tail bound to `-F`.
  have hneg_comp := SUNHaarPoincareTensor.isBoxC1_comp_contDiff hF contDiff_neg
  have hneg_Lip : ∀ U, SUNHaarPoincareTensor.boxGamma N Λ (fun V => -F V) U ≤ L ^ 2 := by
    intro U
    have hder : deriv (fun x : ℝ => -x) (F U) = -1 := by simp
    rw [hneg_comp.2.2 U, hder]
    simp [hLip U]
  have hlo := wilson_herbst_tail_upper Λ β hρ hL hr hLSI hneg_comp.1 hneg_Lip
  have hmean_neg : ∫ V, -F V ∂μ = -m := integral_neg F
  have hlo' : μ.real {U : FiniteBoxConfig N Λ | r ≤ -(F U - m)} ≤
      Real.exp (-(ρ * r ^ 2) / (2 * L ^ 2)) := by
    have hset : {U : FiniteBoxConfig N Λ | r ≤ -(F U - m)} =
        {U : FiniteBoxConfig N Λ | r ≤ -F U - ∫ V, -F V ∂μ} := by
      ext U; rw [hmean_neg]; simp [sub_eq_add_neg, add_comm]
    rw [hset]
    exact hlo
  have hsub : {U : FiniteBoxConfig N Λ | r ≤ |F U - m|} ⊆
      {U : FiniteBoxConfig N Λ | r ≤ F U - m} ∪ {U : FiniteBoxConfig N Λ | r ≤ -(F U - m)} := by
    intro U hU
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hU ⊢
    rcases le_total 0 (F U - m) with h | h
    · left; rwa [abs_of_nonneg h] at hU
    · right; rwa [abs_of_nonpos h] at hU
  calc μ.real {U : FiniteBoxConfig N Λ | r ≤ |F U - m|}
      ≤ μ.real ({U | r ≤ F U - m} ∪ {U | r ≤ -(F U - m)}) := measureReal_mono hsub
    _ ≤ μ.real {U | r ≤ F U - m} + μ.real {U | r ≤ -(F U - m)} := measureReal_union_le _ _
    _ ≤ Real.exp (-(ρ * r ^ 2) / (2 * L ^ 2)) + Real.exp (-(ρ * r ^ 2) / (2 * L ^ 2)) :=
        add_le_add hup hlo'
    _ = 2 * Real.exp (-(ρ * r ^ 2) / (2 * L ^ 2)) := by ring

/-- **End-to-End Holley–Stroock + Tensorization + Herbst Concentration for ALL `β ≥ 0`**:
    from single-link `SU(N)` Haar LSI `SatisfiesSingleLinkLSI N ρ₀`, proves MGF and two-sided
    Chernoff concentration for every `L`-Lipschitz `IsBoxC1` observable under `boxWilsonMeasure N β Λ`
    with effective LSI constant `ρ₀ * exp(-2 β |Λ_P|)`. -/
theorem wilson_holley_stroock_herbst_concentration {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox)
    {β ρ₀ L : ℝ} (hβ : 0 ≤ β) (hρ₀ : 0 < ρ₀) (hL : 0 < L)
    (h1 : SatisfiesSingleLinkLSI N ρ₀)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : SUNHaarPoincareTensor.IsBoxC1 N Λ F)
    (hLip : ∀ U, SUNHaarPoincareTensor.boxGamma N Λ F U ≤ L ^ 2) :
    let ρ_HS : ℝ := ρ₀ * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ))
    (∀ lam : ℝ,
      ∫ U : FiniteBoxConfig N Λ,
        Real.exp (lam * (F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)))
        ∂(boxWilsonMeasure N β Λ) ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ_HS))) ∧
    (∀ r : ℝ, 0 ≤ r →
      (boxWilsonMeasure N β Λ).real
        {U : FiniteBoxConfig N Λ | r ≤ |F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)|} ≤
        2 * Real.exp (-(ρ_HS * r ^ 2) / (2 * L ^ 2))) := by
  have hLSI := wilson_holley_stroock_boxLSI hN Λ hβ hρ₀ (boxHaar_lsi_tensorize Λ hρ₀ h1)
  have hρHS_pos : 0 < ρ₀ * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) :=
    mul_pos hρ₀ (Real.exp_pos _)
  exact ⟨fun lam => (wilson_herbst_mgf Λ β hρHS_pos hL.le hLSI hF hLip lam).1,
    fun r hr => wilson_herbst_tail_two_sided Λ β hρHS_pos hL hr hLSI hF hLip⟩

/-! ## 6. Canonical Gap Statement and Master Proof (`YM-W630`) -/

/-- **Gap YM-W630 (`Stmt_StrongCouplingUniformWilsonLSIAndPoincare`)**:
    1. **Volume-Uniform 4D Wilson Poincaré Spectral Gap (`0 ≤ β < N² / 48`) & Holley–Stroock Poincaré (`β ≥ 0`)**:
       exact agreement of `boxWilsonVar` with `Defs.boxWilsonCovariance`, volume-uniform
       Lichnerowicz/Poincaré spectral gap `(N / 4 - 12 β / N)⁻¹` on `0 ≤ β < N² / 48`
       (for all Langevin Poisson solutions and unconditionally on the entire `IsBoxC3` Langevin
       image), plus unconditional finite-box Holley–Stroock Poincaré on `BoxPolyDegLe N Λ k`
       for all `β ≥ 0`;
    2. **Volume-Uniform Strong-Coupling Bakry–Émery Fisher-Information Dissipation & Semigroup LSI (`0 ≤ β < N² / 48`)**:
       exact unconditional Fisher-information dissipation identity and Bakry–Émery curvature bound
       for all strictly positive `h ∈ IsBoxC3`, together with the volume-uniform Bakry–Émery LSI
       with constant `N / 4 - 12 β / N` along any smooth positive Langevin heat flow;
    3. **Zero-Loss Product LSI Tensorization, Exact Holley–Stroock Finite-Box LSI (`β ≥ 0`) & LSI ⇒ Poincaré**:
       zero-loss tensorization `SatisfiesSingleLinkLSI N ρ₀ → SatisfiesBoxLSI N Λ (boxHaarMeasure N Λ) ρ₀`,
       exact Holley–Stroock bounded-perturbation LSI on finite boxes
       `ρ_HS = ρ₀ * exp(-2 β |Λ_P|)` for all `β ≥ 0`, unconditional positive-observable
       Holley–Stroock entropy comparison, and Rothaus/Taylor linearization `SatisfiesBoxLSI → Poincaré`;
    4. **Exact Herbst Sub-Gaussian MGF & Chernoff Tail Concentration under the 4D Wilson Gibbs Measure**:
       MGF bounds (under `boxWilsonMeasure` and canonical `Defs.boxWilsonExpectation`) and
       one-sided/two-sided Chernoff tail bounds for all Lipschitz `IsBoxC1` observables, plus
       end-to-end Holley–Stroock + tensorization + Herbst concentration for all `β ≥ 0`. -/
def Stmt_StrongCouplingUniformWilsonLSIAndPoincare : Prop :=
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β →
    (∀ F : FiniteBoxConfig N Λ → ℝ, Continuous F →
      boxWilsonVar N β Λ F =
        (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
          (fun V => (F (WilsonHessianBakryEmery.restrictBox V) : ℂ))
          (fun V => (F (WilsonHessianBakryEmery.restrictBox V) : ℂ))).re) ∧
    (β < (N : ℝ) ^ 2 / 48 →
      (∀ (F u : FiniteBoxConfig N Λ → ℝ),
        WilsonHessianBakryEmery.IsBoxC3 N Λ u →
        (∀ U, -WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U =
          F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)) →
        boxWilsonVar N β Λ F ≤
          ((N : ℝ) / 4 - 12 * β / (N : ℝ))⁻¹ *
            ∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ)) ∧
      (∀ (u : FiniteBoxConfig N Λ → ℝ),
        WilsonHessianBakryEmery.IsBoxC3 N Λ u →
        (∫ U, WilsonHessianBakryEmery.wilsonLangevinOp β Λ u U ∂(boxWilsonMeasure N β Λ) = 0) ∧
        boxWilsonVar N β Λ (WilsonHessianBakryEmery.wilsonLangevinOp β Λ u) ≤
          ((N : ℝ) / 4 - 12 * β / (N : ℝ))⁻¹ *
            ∫ U, SUNHaarPoincareTensor.boxGamma N Λ
              (WilsonHessianBakryEmery.wilsonLangevinOp β Λ u) U
              ∂(boxWilsonMeasure N β Λ))) ∧
    (∀ (k : ℕ) (F : SUNHaarPoincareTensor.BoxPolyDegLe N Λ k),
      boxWilsonVar N β Λ (SUNHaarPoincareTensor.evalBoxPoly F) ≤
        Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
          (4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))) *
          ∫ U, SUNHaarPoincareTensor.boxGamma N Λ (SUNHaarPoincareTensor.evalBoxPoly F) U
            ∂(boxWilsonMeasure N β Λ))) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β →
    (∀ (h : FiniteBoxConfig N Λ → ℝ),
      WilsonHessianBakryEmery.IsBoxC3 N Λ h → (∀ U, 0 < h U) →
      (∫ U, (WilsonHessianBakryEmery.wilsonLangevinOp β Λ h U *
          SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.log (h V)) U +
        2 * h U * WilsonHessianBakryEmery.boxGammaBilin N Λ (fun V => Real.log (h V))
          (fun V => WilsonHessianBakryEmery.wilsonLangevinOp β Λ h V / h V) U)
        ∂(boxWilsonMeasure N β Λ) =
      -2 * ∫ U, h U * WilsonHessianBakryEmery.wilsonGamma2 β Λ (fun V => Real.log (h V)) U
        ∂(boxWilsonMeasure N β Λ)) ∧
      (-2 * ∫ U, h U * WilsonHessianBakryEmery.wilsonGamma2 β Λ (fun V => Real.log (h V)) U
        ∂(boxWilsonMeasure N β Λ) ≤
      -2 * ((N : ℝ) / 4 - 12 * β / (N : ℝ)) * boxWilsonFisherInfo N β Λ h)) ∧
    (β < (N : ℝ) ^ 2 / 48 →
      ∀ (h : ℝ → FiniteBoxConfig N Λ → ℝ), IsWilsonHeatFlow N β Λ h →
        SUNHaarPoincareTensor.boxEntropy N Λ (boxWilsonMeasure N β Λ) (h 0) ≤
          (2 / ((N : ℝ) / 4 - 12 * β / (N : ℝ))) *
            ∫ U, SUNHaarPoincareTensor.boxGamma N Λ (fun V => Real.sqrt (h 0 V)) U
              ∂(boxWilsonMeasure N β Λ))) ∧
  (∀ (N : ℕ), 1 ≤ N → ∀ (Λ : SymmetricBox) (β ρ₀ : ℝ), 0 ≤ β → 0 < ρ₀ →
    (SatisfiesSingleLinkLSI N ρ₀ →
      SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxHaarMeasure N Λ) ρ₀) ∧
    (SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxHaarMeasure N Λ) ρ₀ →
      SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ)
        (ρ₀ * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)))) ∧
    (∀ h : FiniteBoxConfig N Λ → ℝ, Continuous h → (∀ U, 0 < h U) →
      SUNHaarPoincareTensor.boxEntropy N Λ (boxWilsonMeasure N β Λ) h ≤
        Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
          SUNHaarPoincareTensor.boxEntropy N Λ (boxHaarMeasure N Λ) h) ∧
    (SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) ρ₀ →
      ∀ F : FiniteBoxConfig N Λ → ℝ, SUNHaarPoincareTensor.IsBoxC1 N Λ F →
        boxWilsonVar N β Λ F ≤
          ρ₀⁻¹ * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ))) ∧
  (∀ (N : ℕ), 1 ≤ N → ∀ (Λ : SymmetricBox) (β ρ L : ℝ), 0 ≤ β → 0 < ρ → 0 < L →
    (SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) ρ →
      ∀ F : FiniteBoxConfig N Λ → ℝ, SUNHaarPoincareTensor.IsBoxC1 N Λ F →
        (∀ U, SUNHaarPoincareTensor.boxGamma N Λ F U ≤ L ^ 2) →
        (∀ lam : ℝ,
          (∫ U, Real.exp (lam * (F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)))
            ∂(boxWilsonMeasure N β Λ) ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ))) ∧
          ((boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
              (fun V => (Real.exp (lam * (F (WilsonHessianBakryEmery.restrictBox V) -
                (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
                  (fun W => (F (WilsonHessianBakryEmery.restrictBox W) : ℂ))).re)) : ℂ))).re ≤
            Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ)))) ∧
        (∀ r : ℝ, 0 ≤ r →
          (boxWilsonMeasure N β Λ).real
            {U | r ≤ F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)} ≤
            Real.exp (-(ρ * r ^ 2) / (2 * L ^ 2)) ∧
          (boxWilsonMeasure N β Λ).real
            {U | r ≤ |F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)|} ≤
            2 * Real.exp (-(ρ * r ^ 2) / (2 * L ^ 2)))) ∧
    (SatisfiesSingleLinkLSI N ρ →
      ∀ F : FiniteBoxConfig N Λ → ℝ, SUNHaarPoincareTensor.IsBoxC1 N Λ F →
        (∀ U, SUNHaarPoincareTensor.boxGamma N Λ F U ≤ L ^ 2) →
        let ρ_HS : ℝ := ρ * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ))
        (∀ lam : ℝ,
          ∫ U, Real.exp (lam * (F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)))
            ∂(boxWilsonMeasure N β Λ) ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ_HS))) ∧
        (∀ r : ℝ, 0 ≤ r →
          (boxWilsonMeasure N β Λ).real
            {U | r ≤ |F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)|} ≤
            2 * Real.exp (-(ρ_HS * r ^ 2) / (2 * L ^ 2)))))

theorem strong_coupling_uniform_wilson_lsi_and_poincare :
    Stmt_StrongCouplingUniformWilsonLSIAndPoincare := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN Λ β hβ
    refine ⟨fun F hF => boxWilsonVar_eq_re_covariance N β Λ hF,
      fun hβ_lt => ⟨fun F u hu hP => wilson_poincare_of_poisson hN Λ hβ hβ_lt hu hP,
        fun u hu => wilson_poincare_langevin_image hN Λ hβ hβ_lt hu⟩,
      fun k F => wilson_poincare_holley_stroock_poly hN Λ hβ k F⟩
  · intro N hN Λ β hβ
    refine ⟨fun h hh hh_pos => ⟨wilson_fisher_dissipation_eq_neg_two_gamma2 Λ β hh hh_pos,
        wilson_fisher_dissipation_le_bakry_emery hN Λ hβ hh hh_pos⟩,
      fun hβ_lt h hflow => bakry_emery_heat_flow_wilson_lsi hN Λ hβ hβ_lt hflow⟩
  · intro N hN Λ β ρ₀ hβ hρ₀
    refine ⟨fun h1 => boxHaar_lsi_tensorize Λ hρ₀ h1,
      fun hHaar => wilson_holley_stroock_boxLSI hN Λ hβ hρ₀ hHaar,
      fun h hh hh_pos => wilson_holley_stroock_entropy_le hN Λ hβ hh hh_pos,
      fun hLSI F hF => poincare_of_satisfiesBoxLSI (boxWilsonMeasure N β Λ) hρ₀ hLSI hF⟩
  · intro N hN Λ β ρ L hβ hρ hL
    refine ⟨fun hLSI F hF hLip =>
        ⟨fun lam => wilson_herbst_mgf Λ β hρ hL.le hLSI hF hLip lam,
         fun r hr => ⟨wilson_herbst_tail_upper Λ β hρ hL hr hLSI hF hLip,
           wilson_herbst_tail_two_sided Λ β hρ hL hr hLSI hF hLip⟩⟩,
      fun h1 F hF hLip => wilson_holley_stroock_herbst_concentration hN Λ hβ hρ hL h1 hF hLip⟩

end YangMillsMassGap.Research.ZegarlinskiDobrushinLSI
