import YangMillsMassGap.Defs
import YangMillsMassGap.V3Defs
import YangMillsMassGap.Research.OrthantCornerHessianSharpening
import YangMillsMassGap.Research.TemporalAxialBakryEmeryBreak
import YangMillsMassGap.Research.UniversalSingleScalePiFluxCeiling
import YangMillsMassGap.Research.TemporalAxialDobrushin4D
import YangMillsMassGap.Research.ZegarlinskiDobrushinLSI
import YangMillsMassGap.Research.SUNSharpUnconditionalLSI

/-!
# Frozen Single-Scale Baseline & Gate Audit Consolidation (`YM-W818`, `YM-W819`, `YM-W820`, `YM-W1020`)

Consolidates the four verified single-scale baseline results into one frozen reference module and
establishes cross-module definitional alignment, open-box measure-preserving gauge-fixing
factorization, and concrete non-vacuity witnesses.

## Boundary Conditions, Coupling Regimes & `(Λ, N)`-Uniformity Summary
1. **`YM-W818` (`OrthantCornerHessianSharpening`)**:
   - Boundary topology: open finite box `SymmetricBox Λ` (free boundary conditions).
   - Coupling regime: `0 ≤ β < N² / (4 (3 + √57)) ≈ N² / 42.20` (unfixed).
   - Uniformity: uniform in box size `Λ` for fixed `N ≥ 2`; threshold scales as `O(N²)`,
     curvature modulus `κ = N / 4 - (3 + √57) β / N` is `Λ`-uniform.
2. **`YM-W819` (`TemporalAxialBakryEmeryBreak`)**:
   - Boundary topology: open finite box `SymmetricBox Λ` (free boundary conditions; temporal axial
     gauge `U_{x, 0} = 1` does NOT eliminate temporal Polyakov loops on periodic `V3.PerTorusV3`).
   - Coupling regime: `0 ≤ β < N² / (4 (4 + 2 √7)) ≈ N² / 37.17` (Bakry–Émery / Lichnerowicz /
     Langevin-image Poincaré) and `N / 4 - (β / N) (3 + 2 √7 + cosh α) > 0` (weighted HS decay,
     conditional on an explicit `IsAxialC3` Poisson solution `u`).
   - Uniformity: `Λ`-uniform for fixed `N ≥ 2`; threshold scales as `O(N²)`.
3. **`YM-W820` (`UniversalSingleScalePiFluxCeiling`)**:
   - Boundary topology: BOTH open finite box `SymmetricBox Λ` (parts 1, 3, 4) AND anisotropic even
     periodic torus `V3.PerTorusV3 Λ` (part 2, zero-boundary-loss `-8 β / N` witness).
   - Coupling regime: `β > N² / 32` (asymptotic on `SymmetricBox`, exact on every `PerTorusV3 Λ`);
     `β > N² / 18` on every `SymmetricBox` including `Box(1, 1)`; `β > 126 / 67` for the local
     gauge-invariant `SU(2)` O'Neill quotient no-go observable on every `SymmetricBox`.
4. **`YM-W1020` (`TemporalAxialDobrushin4D`)**:
   - Boundary topology: open finite box `SymmetricBox Λ` (free boundary conditions; infinite-volume
     Gibbs limit along exhausting open boxes; transfer operator on open 3D slice `SliceConfig N Ls`).
   - Coupling regime: `14 * axialTiltCoeff N β < 1`, covering all `β < arctanh(1 / 14) ≈ 0.07155`
     uniformly in `N ≥ 2`, plus Haar-`L²` `7 c_N β exp(3 β) < 1` (growing as `O(N)` for `N ≥ 3`
     and certified at `β = 0.10` for `N = 2`).
   - Uniformity: `Λ`-uniform clustering and `Ls`-uniform transfer spectral gap at rate `m_ax`.
-/

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory YangMillsMassGap

namespace YangMillsMassGap.Research.SingleScaleBaseline

open ChatterjeeRecursion BakryEmerySUN WilsonHessianBakryEmery MultiSlabTransfer
open OrthantCornerHessianSharpening TemporalAxialBakryEmeryBreak
open UniversalSingleScalePiFluxCeiling TemporalAxialDobrushin4D
open ZegarlinskiDobrushinLSI SUNSharpUnconditionalLSI

/-! ## 1. Consolidated Frozen Baseline Statement & Master Theorem -/

/-- Frozen conjunction of the four verified single-scale baseline theorems:
    `YM-W818`, `YM-W819`, `YM-W820`, and `YM-W1020`. -/
def Stmt_SingleScaleBaseline : Prop :=
  OrthantCornerHessianSharpening.Stmt_OrthantCornerBakryEmerySharpening ∧
  TemporalAxialBakryEmeryBreak.Stmt_TemporalAxialBakryEmeryN2Div37 ∧
  UniversalSingleScalePiFluxCeiling.Stmt_UniversalSingleScalePiFluxCeilingN2Div32 ∧
  TemporalAxialDobrushin4D.Stmt_TemporalAxialDobrushin4D

theorem single_scale_baseline : Stmt_SingleScaleBaseline :=
  ⟨OrthantCornerHessianSharpening.orthant_corner_bakry_emery_sharpening,
   TemporalAxialBakryEmeryBreak.temporalAxialBakryEmeryN2Div37,
   UniversalSingleScalePiFluxCeiling.universal_single_scale_pi_flux_ceiling,
   TemporalAxialDobrushin4D.temporal_axial_dobrushin_4D⟩

/-! ## 2. Cross-Module Definitional & Normalization Alignment Lemmas -/

/-- Canonical Wilson plaquette density in `Defs` matches `1 - (1 / N) Re Tr(U_p)` by `rfl`. -/
lemma wilsonPlaquetteDensity_def_align {N : ℕ} (U : GaugeConfig N) (p : Plaquette) :
    wilsonPlaquetteDensity U p =
      1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteHolonomy U p).1).re := rfl

/-- Periodic V3 Wilson plaquette density in `V3Defs` uses the identical normalization by `rfl`. -/
lemma perPlaquetteDensityV3_def_align {N : ℕ} {Λ : SymmetricBox}
    (U : V3.PerConfigV3 N Λ) (p : V3.PerPlaquetteV3 Λ) :
    V3.perPlaquetteDensityV3 U p =
      1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (V3.perPlaquetteHolonomyV3 U p).1).re := rfl

/-- Shared `g₁` metric definition across `YM-W818`, `YM-W819`, `YM-W820`, and `BakryEmerySUN`. -/
lemma g1NormSq_def_align {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    WilsonHessianBakryEmery.g1NormSq X = (-2 * Matrix.trace (X * X)).re := rfl

/-- Shared Frobenius norm squared definition across `YM-W818`, `YM-W819`, and `WilsonHessianBakryEmery`. -/
lemma frobNormSq_def_align {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    WilsonHessianBakryEmery.frobNormSq M = ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 := rfl

/-- Exact alignment between `OrthantCornerHessianSharpening.frobInnerRe` and `frobNormSq`. -/
lemma frobInnerRe_self_align {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    OrthantCornerHessianSharpening.frobInnerRe A A = WilsonHessianBakryEmery.frobNormSq A :=
  OrthantCornerHessianSharpening.frobInnerRe_self A

/-- Exact normalization ratio `g₁(X) = 2 ‖X‖_F²` for every `X ∈ su(N)`, with
    `g₁(T_a) = 1` and `‖T_a‖_F² = 1 / 2` on the generalized Gell-Mann basis. -/
lemma gellMann_g1_and_frob_align (N : ℕ) (a : GellMannIndex N) :
    WilsonHessianBakryEmery.g1NormSq (ChatterjeeRecursion.gellMann N a) = 1 ∧
    WilsonHessianBakryEmery.frobNormSq (ChatterjeeRecursion.gellMann N a) = 1 / 2 := by
  have hg1 : g1NormSq (gellMann N a) = 1 := g1NormSq_gellMann N a
  have h2 : g1NormSq (gellMann N a) = 2 * frobNormSq (gellMann N a) :=
    g1NormSq_eq_two_mul_frobNormSq (gellMann_isInsuN N a)
  exact ⟨hg1, by linarith⟩

/-- Exact equality between the two independently written corner kernels
    `OrthantCornerHessianSharpening.qCorner` (`YM-W818`) and
    `TemporalAxialBakryEmeryBreak.qCorner` (`YM-W819`). -/
lemma qCorner_W818_eq_W819 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (W : SUN N) :
    OrthantCornerHessianSharpening.qCorner A B W =
      TemporalAxialBakryEmeryBreak.qCorner A B W := by
  unfold OrthantCornerHessianSharpening.qCorner OrthantCornerHessianSharpening.qCornerRaw
    TemporalAxialBakryEmeryBreak.qCorner
  refine congrArg (((1 : ℝ) / (N : ℝ)) * ·) ?_
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hhalf, htwo, Complex.sub_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- Exact connection between the `g₁`-normalized Killing form (`∑ f_{abc} f_{abd} = N δ_{cd}`),
    the `SU(N)` Ricci curvature `N / 4` used in `YM-W818`–`YM-W820`, and the sharp dimensional
    Lichnerowicz / single-link Haar LSI constant `sharpSUNLSIConst N = N (N² - 1) / (4 (N² - 2))`. -/
lemma ricci_and_sharpSUNLSIConst_align {N : ℕ} (hN : 2 ≤ N) :
    (∀ c d : GellMannIndex N,
      ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        BakryEmerySUN.structureConst N a b c * BakryEmerySUN.structureConst N a b d =
          if c = d then (N : ℝ) else 0) ∧
    SUNSharpUnconditionalLSI.sharpSUNLSIConst N =
      ((N : ℝ) / 4) * (((N : ℝ) ^ 2 - 1) / ((N : ℝ) ^ 2 - 2)) ∧
    (N : ℝ) / 4 < SUNSharpUnconditionalLSI.sharpSUNLSIConst N := by
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 2 := by nlinarith
  refine ⟨fun c d => BakryEmerySUN.killingForm_gellMann (by omega) c d, ?_, ?_⟩
  · unfold SUNSharpUnconditionalLSI.sharpSUNLSIConst
    field_simp [hden_pos.ne']
  · unfold SUNSharpUnconditionalLSI.sharpSUNLSIConst
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by linarith : (0 : ℝ) < 4 * ((N : ℝ) ^ 2 - 2))]
    nlinarith

/-- Exact numerical values at `N = 2`: Ricci curvature `2 / 4 = 1 / 2` vs
    dimensional Lichnerowicz LSI constant `sharpSUNLSIConst 2 = 3 / 4`. -/
lemma ricci_vs_sharpSUNLSIConst_two :
    (2 : ℝ) / 4 = 1 / 2 ∧ SUNSharpUnconditionalLSI.sharpSUNLSIConst 2 = 3 / 4 :=
  ⟨by norm_num, SUNSharpUnconditionalLSI.sharpSUNLSIConst_two⟩

/-- Exact action geodesic tethers across `YM-W818` (open box), `YM-W819` (temporal-axial open box),
    and `YM-W820` (both open box and periodic `V3.PerTorusV3`). -/
lemma action_tethers_align {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    (∀ (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
      (hX : ∀ l, LoopEquations.IsInsuN (X l)) (t : ℝ),
      wilsonActionAlongGeodesic β Λ U X t =
        wilsonAction β Λ.boxPlaquettes
          (extendBoxConfig (fun l => LatticeSchwingerDyson.expSU (X l) (hX l) t * U l))) ∧
    (∀ (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
      (hX : ∀ l, LoopEquations.IsInsuN (X l)) (t : ℝ),
      perWilsonActionAlongGeodesic β Λ U X t =
        V3.perWilsonActionV3 β Λ
          (fun l => LatticeSchwingerDyson.expSU (X l) (hX l) t * U l)) ∧
    (∀ S : MultiSliceConfig N Λ,
      axialWilsonAction β Λ S =
        wilsonAction β Λ.boxPlaquettes (extendBoxConfig (temporalGaugeBoxConfig Λ S))) :=
  ⟨fun U X hX t => wilsonActionAlongGeodesic_eq_wilsonAction β Λ U X hX t,
   fun U X hX t => perWilsonActionAlongGeodesic_eq_perWilsonActionV3 β Λ U X hX t,
   fun S => axialWilsonAction_eq_wilsonAction β Λ S⟩

/-- Definitional Haar measure alignments (`rfl`) across `ZegarlinskiDobrushinLSI`, `YM-W818`,
    `YM-W819`, and `YM-W1020`. -/
lemma haar_measures_def_align (N : ℕ) (Λ : SymmetricBox) :
    ZegarlinskiDobrushinLSI.boxHaarMeasure N Λ =
      Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) ∧
    TemporalAxialDobrushin4D.axialHaarMeasure N Λ =
      Measure.pi (fun _ : TemporalAxialDobrushin4D.AxialBoxLink Λ => SUNHaar.sunHaarMeasure N) ∧
    MultiSlabTransfer.multiSliceHaarMeasure N Λ =
      Measure.pi (fun _ : Fin (2 * Λ.Lt + 1) =>
        Measure.pi (fun _ : sliceLinks Λ.Ls => SUNHaar.sunHaarMeasure N)) :=
  ⟨rfl, rfl, rfl⟩

/-- Exact equality of partition functions across canonical `Defs.boxWilsonPartitionFn`,
    `YM-W819`'s `axialWilsonPartitionFn`, and `YM-W1020`'s `axialBoxPartitionFn`. -/
theorem partitionFn_align (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    TemporalAxialBakryEmeryBreak.axialWilsonPartitionFn N β Λ =
      TemporalAxialDobrushin4D.axialBoxPartitionFn N β Λ ∧
    TemporalAxialDobrushin4D.axialBoxPartitionFn N β Λ =
      boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ := by
  have h1 := TemporalAxialBakryEmeryBreak.axialWilsonPartitionFn_eq_boxWilsonPartitionFn N β Λ
  have h2 := TemporalAxialDobrushin4D.boxWilsonPartitionFn_eq_axial N β Λ
  exact ⟨h1.trans h2, h2.symm⟩

/-- Exact equality between `YM-W819`'s `axialWilsonExpectation` (on `MultiSliceConfig N Λ`) and
    `YM-W1020`'s `axialBoxExpectation` (on `AxialBoxConfig N Λ`) for EVERY observable `F`, via the
    measure-preserving coordinate reindexing `MultiSlabTransfer.spatialToMultiSliceEquiv N Λ`. -/
theorem axialExpectation_W819_eq_W1020 (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ) :
    TemporalAxialBakryEmeryBreak.axialWilsonExpectation N β Λ
        (fun S => F (extendBoxConfig (temporalGaugeBoxConfig Λ S))) =
      TemporalAxialDobrushin4D.axialBoxExpectation N β Λ F := by
  unfold TemporalAxialBakryEmeryBreak.axialWilsonExpectation
    TemporalAxialDobrushin4D.axialBoxExpectation
  rw [(partitionFn_align N β Λ).1]
  congr 1
  have hmp := MultiSlabTransfer.measurePreserving_spatialToMultiSliceEquiv N Λ
  have hcomp := hmp.integral_comp
    (MultiSlabTransfer.spatialToMultiSliceEquiv N Λ).measurableEmbedding
    (fun S : MultiSliceConfig N Λ =>
      (axialWilsonWeight β Λ S : ℂ) * F (extendBoxConfig (temporalGaugeBoxConfig Λ S)))
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [axialWilsonWeight_eq_boxWilsonWeight,
    TemporalAxialDobrushin4D.temporalGaugeBoxConfig_spatialToMultiSlice Λ U]
  rfl

/-- Exact equality of real expectations under `ZegarlinskiDobrushinLSI.boxWilsonMeasure`,
    `YM-W819`'s `axialWilsonMeasure`, and `YM-W1020`'s `axialBoxExpectationReal` for every
    continuous gauge-invariant observable localized to `Λ.boxLinks`. -/
theorem integral_boxWilsonMeasure_eq_axial_align (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℝ)
    (hGauge : ∀ g : GaugeTransform N, ∀ U : GaugeConfig N, F (gaugeAct g U) = F U)
    (hLoc : ∀ U V : GaugeConfig N, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V)
    (hCont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    (∫ U : FiniteBoxConfig N Λ, F (extendBoxConfig U)
        ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) =
      ∫ S : MultiSliceConfig N Λ, F (extendBoxConfig (temporalGaugeBoxConfig Λ S))
        ∂(TemporalAxialBakryEmeryBreak.axialWilsonMeasure N β Λ)) ∧
    (∫ S : MultiSliceConfig N Λ, F (extendBoxConfig (temporalGaugeBoxConfig Λ S))
        ∂(TemporalAxialBakryEmeryBreak.axialWilsonMeasure N β Λ) =
      TemporalAxialDobrushin4D.axialBoxExpectationReal N β Λ F) := by
  have h1 : ∫ U : FiniteBoxConfig N Λ, F (extendBoxConfig U)
      ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) =
      (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ (fun V => (F V : ℂ))).re := by
    rw [ZegarlinskiDobrushinLSI.integral_boxWilsonMeasure_eq_re_expectation]
    refine congrArg Complex.re ?_
    unfold boxWilsonExpectation
    refine congrArg (((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ))⁻¹ * ·) ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    have hrest : WilsonHessianBakryEmery.restrictBox (extendBoxConfig U) = U := by
      funext l; simp [WilsonHessianBakryEmery.restrictBox, extendBoxConfig, l.2]
    rw [hrest]
  have h2 : ∫ S : MultiSliceConfig N Λ, F (extendBoxConfig (temporalGaugeBoxConfig Λ S))
      ∂(TemporalAxialBakryEmeryBreak.axialWilsonMeasure N β Λ) =
      (TemporalAxialBakryEmeryBreak.axialWilsonExpectation N β Λ
        (fun S => (F (extendBoxConfig (temporalGaugeBoxConfig Λ S)) : ℂ))).re := by
    rw [TemporalAxialBakryEmeryBreak.integral_axialWilsonMeasure_eq]
    unfold TemporalAxialBakryEmeryBreak.axialWilsonExpectation
    have hfun : (fun S : MultiSliceConfig N Λ =>
        (axialWilsonWeight β Λ S : ℂ) *
          (F (extendBoxConfig (temporalGaugeBoxConfig Λ S)) : ℂ)) =
        fun S => ((axialWilsonWeight β Λ S *
          F (extendBoxConfig (temporalGaugeBoxConfig Λ S)) : ℝ) : ℂ) := by
      funext S; push_cast; rfl
    have hint : (∫ S : MultiSliceConfig N Λ,
        ((axialWilsonWeight β Λ S *
          F (extendBoxConfig (temporalGaugeBoxConfig Λ S)) : ℝ) : ℂ)
        ∂(multiSliceHaarMeasure N Λ)) =
        ((∫ S : MultiSliceConfig N Λ,
          axialWilsonWeight β Λ S *
            F (extendBoxConfig (temporalGaugeBoxConfig Λ S))
          ∂(multiSliceHaarMeasure N Λ) : ℝ) : ℂ) := integral_ofReal
    rw [hfun, hint]
    change _ = (((axialWilsonPartitionFn N β Λ : ℝ) : ℂ)⁻¹ *
      ((∫ S, axialWilsonWeight β Λ S * F (extendBoxConfig (temporalGaugeBoxConfig Λ S))
        ∂(multiSliceHaarMeasure N Λ) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h3 := congrArg Complex.re
    (TemporalAxialBakryEmeryBreak.boxWilsonExpectation_eq_axial N β Λ (fun U => (F U : ℂ))
      (fun g U => by simp [hGauge g U])
      (fun U V h => by simp [hLoc U V h])
      (Complex.continuous_ofReal.comp hCont))
  have h4 := congrArg Complex.re (axialExpectation_W819_eq_W1020 N β Λ (fun U => (F U : ℂ)))
  rw [TemporalAxialDobrushin4D.axialBoxExpectation_ofReal, Complex.ofReal_re] at h4
  exact ⟨h1.trans (h3.trans h2.symm), h2.trans h4⟩

/-! ## 3. Explicit Open-Box `MeasurePreserving` Product Factorization of `boxWilsonMeasure` -/

/-- Product Haar probability measure on temporal links of the open box `SymmetricBox Λ`. -/
def temporalHaarMeasure (N : ℕ) (Λ : SymmetricBox) :
    Measure ({ l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N) :=
  Measure.pi fun _ => SUNHaar.sunHaarMeasure N

instance instIsProbabilityMeasure_temporalHaarMeasure (N : ℕ) (Λ : SymmetricBox) :
    IsProbabilityMeasure (temporalHaarMeasure N Λ) := by
  unfold temporalHaarMeasure; infer_instance

/-- Temporal-link-only axial gauge transform on `SymmetricBox Λ`. -/
def tempAxialGauge {N : ℕ} (Λ : SymmetricBox)
    (T : { l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N) :
    GaugeTransform N :=
  BalabanSmallField.axialGaugeTransform
    (extendBoxConfig (MultiSlabTransfer.combineTempMultiSlice Λ T (fun _ _ => 1)))

private lemma continuous_tempAxialGauge_apply {N : ℕ} (Λ : SymmetricBox) (x : Site) :
    Continuous (fun T : { l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N =>
      tempAxialGauge Λ T x) := by
  have hlink : ∀ l : Link, Continuous
      (fun T : { l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N =>
        extendBoxConfig (MultiSlabTransfer.combineTempMultiSlice Λ T (fun _ _ => 1)) l) := by
    intro l
    unfold extendBoxConfig
    by_cases hl : l ∈ Λ.boxLinks
    · simp only [hl, ↓reduceDIte, MultiSlabTransfer.combineTempMultiSlice]
      by_cases ht : MultiSlabTransfer.isTemporalBoxLink ⟨l, hl⟩
      · simp only [ht, ↓reduceDIte]
        exact continuous_apply (⟨⟨l, hl⟩, ht⟩ : { l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l })
      · simp only [ht, ↓reduceDIte]
        exact continuous_const
    · simp only [hl, ↓reduceDIte]
      exact continuous_const
  have hpos : ∀ (n : ℕ), Continuous
      (fun T : { l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N =>
        BalabanSmallField.axialGaugePos
          (extendBoxConfig (MultiSlabTransfer.combineTempMultiSlice Λ T (fun _ _ => 1))) x n) := by
    intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact ih.mul (hlink _)
  have hneg : ∀ (n : ℕ), Continuous
      (fun T : { l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N =>
        BalabanSmallField.axialGaugeNeg
          (extendBoxConfig (MultiSlabTransfer.combineTempMultiSlice Λ T (fun _ _ => 1))) x n) := by
    intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact ih.mul (hlink _).inv
  unfold tempAxialGauge BalabanSmallField.axialGaugeTransform
  cases x 0 with
  | ofNat n => exact hpos n
  | negSucc n => exact hneg (n + 1)

/-- Explicit open-box temporal-axial gauge-fixing measurable equivalence
    `FiniteBoxConfig N Λ ≃ᵐ TemporalLinks × MultiSliceConfig N Λ`,
    mapping `(T, S) ↦ (T, multiSliceGaugeAct (tempAxialGauge Λ T) S)`. -/
def axialGaugeFixEquiv (N : ℕ) (Λ : SymmetricBox) :
    FiniteBoxConfig N Λ ≃ᵐ
      ({ l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N) ×
        MultiSliceConfig N Λ :=
  (MultiSlabTransfer.boxToTempMultiSliceEquiv N Λ).trans
    { toFun := fun q => (q.1, MultiSlabTransfer.multiSliceGaugeAct (tempAxialGauge Λ q.1) q.2)
      invFun := fun q =>
        (q.1, MultiSlabTransfer.multiSliceGaugeAct (fun x => (tempAxialGauge Λ q.1 x)⁻¹) q.2)
      left_inv := fun q => by
        refine Prod.ext rfl ?_
        funext k sl
        simp [MultiSlabTransfer.multiSliceGaugeAct, MultiSlabTransfer.sliceGaugeAct, mul_assoc]
      right_inv := fun q => by
        refine Prod.ext rfl ?_
        funext k sl
        simp [MultiSlabTransfer.multiSliceGaugeAct, MultiSlabTransfer.sliceGaugeAct, mul_assoc]
      measurable_toFun := by
        refine Measurable.prodMk measurable_fst ?_
        rw [measurable_pi_iff]; intro k; rw [measurable_pi_iff]; intro sl
        let Q := ({ l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N) ×
          MultiSliceConfig N Λ
        have hfst : Continuous (Prod.fst : Q → _) := continuous_fst
        have hS : Continuous (fun q : Q => q.2 k sl) :=
          ((continuous_apply sl : Continuous fun A : SliceConfig N Λ.Ls => A sl).comp
            (continuous_apply k : Continuous fun S : MultiSliceConfig N Λ => S k)).comp continuous_snd
        have hg1 := (continuous_tempAxialGauge_apply (N := N) Λ
          (embedSite (sliceTime Λ k) sl.1.1)).comp hfst
        have hg2 := ((continuous_tempAxialGauge_apply (N := N) Λ
          (embedSite (sliceTime Λ k) (shiftSpatialSite sl.1.1 sl.1.2))).comp hfst).inv
        exact ((hg1.mul hS).mul hg2).measurable
      measurable_invFun := by
        refine Measurable.prodMk measurable_fst ?_
        rw [measurable_pi_iff]; intro k; rw [measurable_pi_iff]; intro sl
        let Q := ({ l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N) ×
          MultiSliceConfig N Λ
        have hfst : Continuous (Prod.fst : Q → _) := continuous_fst
        have hS : Continuous (fun q : Q => q.2 k sl) :=
          ((continuous_apply sl : Continuous fun A : SliceConfig N Λ.Ls => A sl).comp
            (continuous_apply k : Continuous fun S : MultiSliceConfig N Λ => S k)).comp continuous_snd
        have hg1 := ((continuous_tempAxialGauge_apply (N := N) Λ
          (embedSite (sliceTime Λ k) sl.1.1)).comp hfst).inv
        have hg2 := (((continuous_tempAxialGauge_apply (N := N) Λ
          (embedSite (sliceTime Λ k) (shiftSpatialSite sl.1.1 sl.1.2))).comp hfst).inv).inv
        exact ((hg1.mul hS).mul hg2).measurable }

private lemma axialGaugeFixEquiv_symm_weight {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (q : ({ l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N) ×
      MultiSliceConfig N Λ) :
    boxWilsonWeight β Λ ((axialGaugeFixEquiv N Λ).symm q) =
      TemporalAxialBakryEmeryBreak.axialWilsonWeight β Λ q.2 := by
  have hsymm : (axialGaugeFixEquiv N Λ).symm q =
      MultiSlabTransfer.combineTempMultiSlice Λ q.1
        (MultiSlabTransfer.multiSliceGaugeAct (fun x => (tempAxialGauge Λ q.1 x)⁻¹) q.2) := by
    change (MultiSlabTransfer.boxToTempMultiSliceEquiv N Λ).symm
      (q.1, MultiSlabTransfer.multiSliceGaugeAct (fun x => (tempAxialGauge Λ q.1 x)⁻¹) q.2) = _
    exact MultiSlabTransfer.boxToTempMultiSliceEquiv_symm_apply Λ _
  rw [hsymm]
  have hg := MultiSlabTransfer.boxWilsonWeight_finiteGaugeAct β Λ (tempAxialGauge Λ q.1)
    (MultiSlabTransfer.combineTempMultiSlice Λ q.1
      (MultiSlabTransfer.multiSliceGaugeAct (fun x => (tempAxialGauge Λ q.1 x)⁻¹) q.2))
  rw [← hg]
  have hax := MultiSlabTransfer.finiteGaugeAct_axial_combineTempMultiSlice Λ q.1
    (MultiSlabTransfer.multiSliceGaugeAct (fun x => (tempAxialGauge Λ q.1 x)⁻¹) q.2)
  change boxWilsonWeight β Λ (SUNHaar.finiteGaugeAct
    (BalabanSmallField.axialGaugeTransform
      (extendBoxConfig (MultiSlabTransfer.combineTempMultiSlice Λ q.1 (fun _ _ => 1))))
    (MultiSlabTransfer.combineTempMultiSlice Λ q.1
      (MultiSlabTransfer.multiSliceGaugeAct (fun x => (tempAxialGauge Λ q.1 x)⁻¹) q.2))) = _
  rw [hax]
  have hcancel : MultiSlabTransfer.multiSliceGaugeAct (tempAxialGauge Λ q.1)
      (MultiSlabTransfer.multiSliceGaugeAct (fun x => (tempAxialGauge Λ q.1 x)⁻¹) q.2) = q.2 := by
    funext k sl
    simp [MultiSlabTransfer.multiSliceGaugeAct, MultiSlabTransfer.sliceGaugeAct, mul_assoc]
  change boxWilsonWeight β Λ (temporalGaugeBoxConfig Λ
    (MultiSlabTransfer.multiSliceGaugeAct (tempAxialGauge Λ q.1)
      (MultiSlabTransfer.multiSliceGaugeAct (fun x => (tempAxialGauge Λ q.1 x)⁻¹) q.2))) = _
  rw [hcancel, ← TemporalAxialBakryEmeryBreak.axialWilsonWeight_eq_boxWilsonWeight]

private lemma measurePreserving_axialShear (N : ℕ) (Λ : SymmetricBox) :
    MeasurePreserving
      (fun q : ({ l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N) ×
          MultiSliceConfig N Λ =>
        (q.1, MultiSlabTransfer.multiSliceGaugeAct (tempAxialGauge Λ q.1) q.2))
      ((temporalHaarMeasure N Λ).prod (multiSliceHaarMeasure N Λ))
      ((temporalHaarMeasure N Λ).prod (multiSliceHaarMeasure N Λ)) := by
  let e : (({ l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N) ×
        MultiSliceConfig N Λ) ≃ᵐ
      (({ l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N) ×
        MultiSliceConfig N Λ) :=
    (MultiSlabTransfer.boxToTempMultiSliceEquiv N Λ).symm.trans (axialGaugeFixEquiv N Λ)
  have he_to : (e : _ → _) = fun q =>
      (q.1, MultiSlabTransfer.multiSliceGaugeAct (tempAxialGauge Λ q.1) q.2) := by
    funext q
    simp [e, axialGaugeFixEquiv]
  rw [← he_to]
  refine ⟨e.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs, Measure.prod_apply (e.measurable hs),
    Measure.prod_apply hs]
  refine lintegral_congr fun T => ?_
  have hpre : Prod.mk T ⁻¹' (e ⁻¹' s) =
      (MultiSlabTransfer.multiSliceGaugeAct (tempAxialGauge Λ T)) ⁻¹' (Prod.mk T ⁻¹' s) := by
    ext S
    simp [he_to]
  rw [hpre]
  have hmpS := MultiSlabTransfer.measurePreserving_multiSliceGaugeAct N Λ (tempAxialGauge Λ T)
  have hsT : MeasurableSet (Prod.mk T ⁻¹' s) := measurable_prodMk_left hs
  rw [← Measure.map_apply hmpS.measurable hsT, hmpS.map_eq]

/-- **Open-Box Haar `MeasurePreserving` Factorization**: `axialGaugeFixEquiv N Λ` preserves the
    product Haar measure from `FiniteBoxConfig N Λ` to `TemporalLinks × MultiSliceConfig N Λ`. -/
theorem measurePreserving_axialGaugeFixEquiv_haar (N : ℕ) (Λ : SymmetricBox) :
    MeasurePreserving (axialGaugeFixEquiv N Λ)
      (ZegarlinskiDobrushinLSI.boxHaarMeasure N Λ)
      ((temporalHaarMeasure N Λ).prod (multiSliceHaarMeasure N Λ)) :=
  (measurePreserving_axialShear N Λ).comp
    (MultiSlabTransfer.measurePreserving_boxToTempMultiSliceEquiv N Λ)

/-- **Explicit Open-Box `MeasurePreserving` Factorization of `boxWilsonMeasure`**:
    On any open finite box `SymmetricBox Λ`, the full gauge-invariant 4D Wilson Gibbs probability
    measure `ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ` is measure-preservingly equivalent
    under `axialGaugeFixEquiv N Λ` to the product of uniform Haar measure on temporal links and
    `TemporalAxialBakryEmeryBreak.axialWilsonMeasure N β Λ` on `MultiSliceConfig N Λ`.
    (Strictly tied to open `SymmetricBox Λ`; fails on periodic `V3.PerTorusV3 Λ` due to
    non-contractible temporal Polyakov loops.) -/
theorem measurePreserving_axialGaugeFixEquiv_wilson (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    MeasurePreserving (axialGaugeFixEquiv N Λ)
      (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ)
      ((temporalHaarMeasure N Λ).prod
        (TemporalAxialBakryEmeryBreak.axialWilsonMeasure N β Λ)) := by
  let e := axialGaugeFixEquiv N Λ
  have hhaar := measurePreserving_axialGaugeFixEquiv_haar N Λ
  refine ⟨e.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs]
  unfold ZegarlinskiDobrushinLSI.boxWilsonMeasure TemporalAxialBakryEmeryBreak.axialWilsonMeasure
  rw [withDensity_apply _ (e.measurable hs)]
  have hdens_eq : ∀ U : FiniteBoxConfig N Λ,
      ENNReal.ofReal (ZegarlinskiDobrushinLSI.boxWilsonDensity N β Λ U) =
        ENNReal.ofReal (TemporalAxialBakryEmeryBreak.axialWilsonDensity N β Λ (e U).2) := by
    intro U
    refine congrArg ENNReal.ofReal ?_
    unfold ZegarlinskiDobrushinLSI.boxWilsonDensity
      TemporalAxialBakryEmeryBreak.axialWilsonDensity
    rw [TemporalAxialBakryEmeryBreak.axialWilsonPartitionFn_eq_boxWilsonPartitionFn]
    refine congrArg ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ * ·) ?_
    have hinv := axialGaugeFixEquiv_symm_weight β Λ (e U)
    rw [e.symm_apply_apply] at hinv
    exact hinv
  have hlint : ∫⁻ U in e ⁻¹' s,
        ENNReal.ofReal (ZegarlinskiDobrushinLSI.boxWilsonDensity N β Λ U)
        ∂(ZegarlinskiDobrushinLSI.boxHaarMeasure N Λ) =
      ∫⁻ q in s,
        ENNReal.ofReal (TemporalAxialBakryEmeryBreak.axialWilsonDensity N β Λ q.2)
        ∂((temporalHaarMeasure N Λ).prod (multiSliceHaarMeasure N Λ)) := by
    have hfn : (fun U => ENNReal.ofReal (ZegarlinskiDobrushinLSI.boxWilsonDensity N β Λ U)) =
        fun U => ENNReal.ofReal (TemporalAxialBakryEmeryBreak.axialWilsonDensity N β Λ (e U).2) :=
      funext hdens_eq
    rw [hfn]
    exact (hhaar.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun q => ENNReal.ofReal (TemporalAxialBakryEmeryBreak.axialWilsonDensity N β Λ q.2)) s)
  rw [hlint]
  rw [Measure.prod_apply hs]
  have hdens_meas : Measurable (fun q :
      ({ l : Λ.boxLinks // MultiSlabTransfer.isTemporalBoxLink l } → SUN N) ×
        MultiSliceConfig N Λ =>
      ENNReal.ofReal (TemporalAxialBakryEmeryBreak.axialWilsonDensity N β Λ q.2)) :=
    (ENNReal.continuous_ofReal.comp
      ((TemporalAxialBakryEmeryBreak.continuous_axialWilsonDensity N β Λ).comp
        continuous_snd)).measurable
  rw [← lintegral_indicator hs, lintegral_prod _ (hdens_meas.indicator hs).aemeasurable]
  refine lintegral_congr fun T => ?_
  have hsT : MeasurableSet (Prod.mk T ⁻¹' s) := measurable_prodMk_left hs
  rw [withDensity_apply _ hsT, ← lintegral_indicator hsT]
  refine lintegral_congr fun S => ?_
  by_cases hmem : (T, S) ∈ s
  · simp [Set.indicator_of_mem, Set.mem_preimage, hmem]
  · simp [Set.indicator_of_notMem, Set.mem_preimage, hmem]

/-- Pushforward corollary: the axial-gauge quotient map `U ↦ (axialGaugeFixEquiv N Λ U).2`
    pushes `ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ` forward identically to
    `TemporalAxialBakryEmeryBreak.axialWilsonMeasure N β Λ`. -/
theorem map_axialGaugeQuotient_boxWilsonMeasure (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    Measure.map (fun U => (axialGaugeFixEquiv N Λ U).2)
        (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) =
      TemporalAxialBakryEmeryBreak.axialWilsonMeasure N β Λ := by
  have hmp := measurePreserving_axialGaugeFixEquiv_wilson N β Λ
  change Measure.map (Prod.snd ∘ axialGaugeFixEquiv N Λ)
    (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) = _
  rw [← Measure.map_map measurable_snd hmp.measurable, hmp.map_eq, Measure.map_snd_prod,
    measure_univ, one_smul]

/-! ## 4. Concrete `(N = 2, L = 2)` & General `(N ≥ 2, L ≥ 2)` Non-Vacuity Witnesses -/

/-- Canonical concrete `L = 2` open box `[-2, 2] × [-2, 2]³` (`5 × 5 × 5 × 5` sites). -/
def box22 : SymmetricBox := ⟨2, 2, by decide, by decide⟩

/-- Canonical spatial link `((0, 0, 0), 0)` inside `sliceLinks L` for any `1 ≤ L`. -/
private def originSpatialLink {L : ℕ} (hL : 1 ≤ L) : sliceLinks L :=
  ⟨((fun _ => 0), 0), by
    rw [MultiSlabTransfer.mem_sliceLinks_iff]
    constructor
    · rw [MultiSlabTransfer.mem_sliceSites_iff]; intro j; simp
    · rw [MultiSlabTransfer.mem_sliceSites_iff]; intro j
      simp only [MultiSlabTransfer.shiftSpatialSite]; split_ifs <;> omega⟩

/-- Concrete elementary spatial plaquette at fixed Euclidean time `t` in the `(1, 2)` plane
    at spatial origin `(0, 0, 0)`. -/
private def timeSlicePlaq (t : ℤ) : Plaquette :=
  ⟨fun μ => if μ = 0 then t else 0, 1, 2, by decide⟩

private lemma timeSlicePlaq_mem_boxPlaquettes {Λ : SymmetricBox} {t : ℤ}
    (htlo : -(Λ.Lt : ℤ) ≤ t) (hthi : t ≤ (Λ.Lt : ℤ)) :
    timeSlicePlaq t ∈ Λ.boxPlaquettes := by
  have hLs := Λ.hLs
  rw [LatticeOSTransfer.mem_boxPlaquettes_iff]
  refine ⟨show (1 : Fin 4) < 2 by decide, ?_, ?_, ?_, ?_⟩ <;>
  · unfold SymmetricBox.boxSites
    rw [Fintype.mem_piFinset]
    intro μ
    fin_cases μ <;> simp [timeSlicePlaq, shiftSite, unitStep, Finset.mem_Icc] <;> omega

private lemma timeSlicePlaq_links_sub_boxLinks {Λ : SymmetricBox} {t : ℤ}
    (htlo : -(Λ.Lt : ℤ) ≤ t) (hthi : t ≤ (Λ.Lt : ℤ)) :
    LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq t) ⊆ Λ.boxLinks := by
  have hp := timeSlicePlaq_mem_boxPlaquettes htlo hthi
  obtain ⟨h1, h2, h3, h4⟩ := MultiSlabTransfer.boxPlaquette_links_mem Λ hp
  intro l hl
  unfold LatticeAnimals.plaquetteBoundaryLinks at hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> assumption

private lemma timeSlicePlaq_link_time (t : ℤ) {l : Link}
    (hl : l ∈ LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq t)) :
    l.site 0 = t := by
  unfold LatticeAnimals.plaquetteBoundaryLinks at hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> simp [timeSlicePlaq, shiftSite, unitStep]

private lemma wilsonPlaquetteDensity_gaugeInv {N : ℕ} (p : Plaquette)
    (g : GaugeTransform N) (U : GaugeConfig N) :
    wilsonPlaquetteDensity (gaugeAct g U) p = wilsonPlaquetteDensity U p :=
  BalabanSmallField.wilsonPlaquetteDensity_gaugeAct g U p

private lemma wilsonPlaquetteDensity_local {N : ℕ} (p : Plaquette) (U V : GaugeConfig N)
    (h : ∀ l ∈ LatticeAnimals.plaquetteBoundaryLinks p, U l = V l) :
    wilsonPlaquetteDensity U p = wilsonPlaquetteDensity V p := by
  have h1 : U ⟨p.site, p.dir1⟩ = V ⟨p.site, p.dir1⟩ :=
    h _ (by simp [LatticeAnimals.plaquetteBoundaryLinks])
  have h2 : U ⟨shiftSite p.site p.dir1, p.dir2⟩ = V ⟨shiftSite p.site p.dir1, p.dir2⟩ :=
    h _ (by simp [LatticeAnimals.plaquetteBoundaryLinks])
  have h3 : U ⟨shiftSite p.site p.dir2, p.dir1⟩ = V ⟨shiftSite p.site p.dir2, p.dir1⟩ :=
    h _ (by simp [LatticeAnimals.plaquetteBoundaryLinks])
  have h4 : U ⟨p.site, p.dir2⟩ = V ⟨p.site, p.dir2⟩ :=
    h _ (by simp [LatticeAnimals.plaquetteBoundaryLinks])
  unfold wilsonPlaquetteDensity plaquetteHolonomy
  rw [h1, h2, h3, h4]

private lemma wilsonPlaquetteDensity_continuous {N : ℕ} (Λ : SymmetricBox) (p : Plaquette) :
    Continuous (fun U : FiniteBoxConfig N Λ => wilsonPlaquetteDensity (extendBoxConfig U) p) := by
  have hlink : ∀ l : Link, Continuous (fun U : FiniteBoxConfig N Λ => extendBoxConfig U l) := by
    intro l; unfold extendBoxConfig
    split_ifs with hl
    · exact continuous_apply (⟨l, hl⟩ : Λ.boxLinks)
    · exact continuous_const
  have hhol : Continuous (fun U : FiniteBoxConfig N Λ => plaquetteHolonomy (extendBoxConfig U) p) :=
    (((hlink _).mul (hlink _)).mul (hlink _).inv).mul (hlink _).inv
  unfold wilsonPlaquetteDensity
  refine continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp ?_))
  have htr : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => Matrix.trace M) := by
    have hsum : ∀ s : Finset (Fin N),
        Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => ∑ i ∈ s, M i i) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
          have hdiag : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) :=
            (continuous_apply a : Continuous fun v : Fin N → ℂ => v a).comp (continuous_apply a)
          have heq : (fun M : Matrix (Fin N) (Fin N) ℂ => ∑ i ∈ Finset.cons a s ha, M i i) =
              fun M => M a a + ∑ i ∈ s, M i i := funext fun M => Finset.sum_cons ha
          rw [heq]
          exact hdiag.add ih
    exact hsum Finset.univ
  exact htr.comp (continuous_subtype_val.comp hhol)

private lemma abs_wilsonPlaquetteDensity_le_two {N : ℕ} (hN : 2 ≤ N)
    (U : GaugeConfig N) (p : Plaquette) :
    |wilsonPlaquetteDensity U p| ≤ 2 := by
  obtain ⟨hlo, hhi⟩ := ZegarlinskiDobrushinLSI.wilsonPlaquetteDensity_bounds (by omega) U p
  rw [abs_of_nonneg hlo]; exact hhi

/-- Smooth coordinate observable on a single spatial link `(k, sl)` of `MultiSliceConfig N Λ`:
    `S ↦ Re((S k sl)₀₀)`. Non-constant for `N ≥ 2` and `ContDiff ℝ ⊤` on ambient matrices. -/
private def singleAxialCoordAmb {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (idx : AxialLinkIdx Λ) (V : BoxMatSpace (AxialLinkIdx Λ) N) : ℝ :=
  (V idx ⟨0, by omega⟩ ⟨0, by omega⟩).re

private def singleAxialCoordObs {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (idx : AxialLinkIdx Λ) (S : MultiSliceConfig N Λ) : ℝ :=
  ((S idx.1 idx.2).1 ⟨0, by omega⟩ ⟨0, by omega⟩).re

private lemma contDiff_singleAxialCoordAmb {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (idx : AxialLinkIdx Λ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (singleAxialCoordAmb hN Λ idx) := by
  unfold singleAxialCoordAmb
  exact Complex.reCLM.contDiff.comp
    ((contDiff_apply ℝ _ ⟨0, by omega⟩).comp
      ((contDiff_apply ℝ _ ⟨0, by omega⟩).comp
        ((contDiff_apply ℝ (fun _ : AxialLinkIdx Λ => Fin N → Fin N → ℂ) idx).of_le le_top)))

private lemma singleAxialCoordObs_isAxialC3 {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (idx : AxialLinkIdx Λ) : IsAxialC3 N Λ (singleAxialCoordObs hN Λ idx) :=
  ⟨singleAxialCoordAmb hN Λ idx, contDiff_singleAxialCoordAmb hN Λ idx 3, fun _ => rfl⟩

private lemma singleAxialCoordObs_nonconst {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (idx : AxialLinkIdx Λ) :
    ∃ S₁ S₂ : MultiSliceConfig N Λ,
      singleAxialCoordObs hN Λ idx S₁ ≠ singleAxialCoordObs hN Λ idx S₂ := by
  refine ⟨fun _ _ => 1, fun _ _ => WilsonHessianBakryEmery.piFluxSUN hN, ?_⟩
  unfold singleAxialCoordObs
  have h1 : ((1 : SUN N).1 ⟨0, by omega⟩ ⟨0, by omega⟩).re = 1 := by
    simp [OneMemClass.coe_one]
  have h2 : ((WilsonHessianBakryEmery.piFluxSUN hN).1 ⟨0, by omega⟩ ⟨0, by omega⟩).re = -1 := by
    change (WilsonHessianBakryEmery.piFluxMat N ⟨0, by omega⟩ ⟨0, by omega⟩).re = -1
    simp [WilsonHessianBakryEmery.piFluxMat]
  rw [h1, h2]
  norm_num

private lemma axialDeriv_singleAxialCoordObs_eq_zero {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {idx l : AxialLinkIdx Λ} (hne : l ≠ idx) (a : GellMannIndex N) (S : MultiSliceConfig N Λ) :
    axialDeriv Λ l a (singleAxialCoordObs hN Λ idx) S = 0 := by
  unfold axialDeriv
  have hconst : (fun t : ℝ => singleAxialCoordObs hN Λ idx
      (perturbAxialLink S l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))) =
      fun _ => singleAxialCoordObs hN Λ idx S := by
    funext t
    unfold singleAxialCoordObs
    rw [perturbAxialLink_ne S l idx.1 idx.2 hne.symm]
  rw [hconst, deriv_const]

/-- For `u` supported on slice `0` (`k = 0`), its negative Langevin image `F = -L u` depends only
    on slices `0` and `1`, so `axialDeriv l a F = 0` for all `l` with `2 ≤ l.1.1`. -/
private lemma axialDeriv_langevin_slice0_eq_zero {N : ℕ} (hN : 2 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (sl₀ : sliceLinks Λ.Ls) {l : AxialLinkIdx Λ} (hl : 2 ≤ (l.1 : ℕ))
    (a : GellMannIndex N) (S : MultiSliceConfig N Λ) :
    axialDeriv Λ l a
      (fun V => -axialWilsonLangevinOp β Λ
        (singleAxialCoordObs hN Λ (⟨0, Nat.succ_pos _⟩, sl₀)) V) S = 0 := by
  let idx0 : AxialLinkIdx Λ := (⟨0, Nat.succ_pos _⟩, sl₀)
  let u := singleAxialCoordObs hN Λ idx0
  let u_amb := singleAxialCoordAmb hN Λ idx0
  have hu3 : ContDiff ℝ 3 u_amb := contDiff_singleAxialCoordAmb hN Λ idx0 3
  have hS3 : ContDiff ℝ 3 (axialWilsonActionAmb (N := N) β Λ) :=
    contDiff_axialWilsonActionAmb β Λ 3
  -- On any `V` agreeing with `S` on slices `0` and `1`, `axialWilsonLangevinOp β Λ u V` is unchanged
  have hindep : ∀ t : ℝ,
      axialWilsonLangevinOp β Λ u
        (perturbAxialLink S l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)) =
      axialWilsonLangevinOp β Λ u S := by
    intro t
    set S' := perturbAxialLink S l
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)
    have hS'_slice : ∀ (k : Fin (2 * Λ.Lt + 1)), (k : ℕ) ≤ 1 → S' k = S k := by
      intro k hk
      funext sl
      have hne : (k, sl) ≠ l := by
        intro heq
        have hkval : (k : ℕ) = (l.1 : ℕ) := congrArg (fun p : AxialLinkIdx Λ => (p.1 : ℕ)) heq
        omega
      exact perturbAxialLink_ne S l k sl hne _
    unfold axialWilsonLangevinOp axialLaplacian axialGammaBilin
    -- Every term with `m ≠ idx0` vanishes because `u` only depends on `idx0`
    have hD_zero : ∀ (m : AxialLinkIdx Λ) (b : GellMannIndex N) (V : MultiSliceConfig N Λ),
        m ≠ idx0 → axialDeriv Λ m b u V = 0 := fun m b V hm =>
      axialDeriv_singleAxialCoordObs_eq_zero hN Λ hm b V
    have hLap_eq : (∑ m : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          axialDeriv Λ m b (axialDeriv Λ m b u) S') =
        ∑ m : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          axialDeriv Λ m b (axialDeriv Λ m b u) S := by
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hm : m = idx0
      · subst hm
        unfold axialDeriv
        have hfn : ∀ s : ℝ,
            deriv (fun r : ℝ => u (perturbAxialLink (perturbAxialLink S' idx0
              (LatticeSchwingerDyson.expSU (gellMann N b) (gellMann_isInsuN N b) s)) idx0
              (LatticeSchwingerDyson.expSU (gellMann N b) (gellMann_isInsuN N b) r))) 0 =
            deriv (fun r : ℝ => u (perturbAxialLink (perturbAxialLink S idx0
              (LatticeSchwingerDyson.expSU (gellMann N b) (gellMann_isInsuN N b) s)) idx0
              (LatticeSchwingerDyson.expSU (gellMann N b) (gellMann_isInsuN N b) r))) 0 := by
          intro s
          congr 1; funext r
          unfold u singleAxialCoordObs
          simp only [perturbAxialLink_self]
          have h0 : S' idx0.1 idx0.2 = S idx0.1 idx0.2 :=
            congrFun (hS'_slice idx0.1 (by simp [idx0])) idx0.2
          rw [h0]
        simp_rw [hfn]
      · have h0 : axialDeriv Λ m b u = fun _ => 0 := funext fun V => hD_zero m b V hm
        rw [h0]; simp [axialDeriv]
    have hGam_eq : (∑ m : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          axialDeriv Λ m b (axialWilsonAction β Λ) S' * axialDeriv Λ m b u S') =
        ∑ m : AxialLinkIdx Λ, ∑ b : GellMannIndex N,
          axialDeriv Λ m b (axialWilsonAction β Λ) S * axialDeriv Λ m b u S := by
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hm : m = idx0
      · subst hm
        have hDu : axialDeriv Λ idx0 b u S' = axialDeriv Λ idx0 b u S := by
          unfold axialDeriv
          congr 1; funext r
          unfold u singleAxialCoordObs
          simp only [perturbAxialLink_self]
          rw [congrFun (hS'_slice idx0.1 (by simp [idx0])) idx0.2]
        have hDS : axialDeriv Λ idx0 b (axialWilsonAction β Λ) S' =
            axialDeriv Λ idx0 b (axialWilsonAction β Λ) S := by
          -- `axialWilsonAction` shifted at `idx0` differs from unshifted only in slice `0` and
          -- inter-slice `(0, 1)`, which agree between `S'` and `S`!
          have hdiff : ∀ r : ℝ,
              axialWilsonAction β Λ (perturbAxialLink S' idx0
                (LatticeSchwingerDyson.expSU (gellMann N b) (gellMann_isInsuN N b) r)) -
              axialWilsonAction β Λ S' =
              axialWilsonAction β Λ (perturbAxialLink S idx0
                (LatticeSchwingerDyson.expSU (gellMann N b) (gellMann_isInsuN N b) r)) -
              axialWilsonAction β Λ S := by
            intro r
            set g := LatticeSchwingerDyson.expSU (gellMann N b) (gellMann_isInsuN N b) r
            have hsp : (∑ k : Fin (2 * Λ.Lt + 1),
                (sliceSpatialAction β Λ.Ls (perturbAxialLink S' idx0 g k) -
                  sliceSpatialAction β Λ.Ls (S' k))) =
                ∑ k : Fin (2 * Λ.Lt + 1),
                  (sliceSpatialAction β Λ.Ls (perturbAxialLink S idx0 g k) -
                    sliceSpatialAction β Λ.Ls (S k)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk0 : k = idx0.1
              · subst hk0
                have h0 : S' idx0.1 = S idx0.1 := hS'_slice idx0.1 (by simp [idx0])
                have hp0 : perturbAxialLink S' idx0 g idx0.1 = perturbAxialLink S idx0 g idx0.1 := by
                  funext sl; unfold perturbAxialLink; split_ifs <;> rw [h0]
                rw [h0, hp0]
              · have hp1 : perturbAxialLink S' idx0 g k = S' k := by
                  funext sl; exact perturbAxialLink_ne S' idx0 k sl (fun h => hk0 (congrArg Prod.fst h)) g
                have hp2 : perturbAxialLink S idx0 g k = S k := by
                  funext sl; exact perturbAxialLink_ne S idx0 k sl (fun h => hk0 (congrArg Prod.fst h)) g
                rw [hp1, hp2, sub_self, sub_self]
            have htm : (∑ k : Fin (2 * Λ.Lt),
                (interSliceTemporalAction β Λ.Ls
                    (perturbAxialLink S' idx0 g k.castSucc) (perturbAxialLink S' idx0 g k.succ) -
                  interSliceTemporalAction β Λ.Ls (S' k.castSucc) (S' k.succ))) =
                ∑ k : Fin (2 * Λ.Lt),
                  (interSliceTemporalAction β Λ.Ls
                      (perturbAxialLink S idx0 g k.castSucc) (perturbAxialLink S idx0 g k.succ) -
                    interSliceTemporalAction β Λ.Ls (S k.castSucc) (S k.succ)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk0 : k.castSucc = idx0.1
              · have hkc : (k.castSucc : ℕ) ≤ 1 := by rw [hk0]; simp [idx0]
                have hks : (k.succ : ℕ) ≤ 1 := by
                  have : (k.castSucc : ℕ) = 0 := by rw [hk0]
                  simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega
                have h0 := hS'_slice k.castSucc hkc
                have h1 := hS'_slice k.succ hks
                have hp0 : perturbAxialLink S' idx0 g k.castSucc =
                    perturbAxialLink S idx0 g k.castSucc := by
                  funext sl; unfold perturbAxialLink; rw [h0]
                have hp1 : perturbAxialLink S' idx0 g k.succ =
                    perturbAxialLink S idx0 g k.succ := by
                  funext sl; unfold perturbAxialLink; rw [h1]
                rw [h0, h1, hp0, hp1]
              · have hk1 : k.succ ≠ idx0.1 := by
                  intro h; have := congrArg Fin.val h; simp [idx0] at this
                have hp1a : perturbAxialLink S' idx0 g k.castSucc = S' k.castSucc := by
                  funext sl; exact perturbAxialLink_ne S' idx0 _ sl (fun h => hk0 (congrArg Prod.fst h)) g
                have hp1b : perturbAxialLink S' idx0 g k.succ = S' k.succ := by
                  funext sl; exact perturbAxialLink_ne S' idx0 _ sl (fun h => hk1 (congrArg Prod.fst h)) g
                have hp2a : perturbAxialLink S idx0 g k.castSucc = S k.castSucc := by
                  funext sl; exact perturbAxialLink_ne S idx0 _ sl (fun h => hk0 (congrArg Prod.fst h)) g
                have hp2b : perturbAxialLink S idx0 g k.succ = S k.succ := by
                  funext sl; exact perturbAxialLink_ne S idx0 _ sl (fun h => hk1 (congrArg Prod.fst h)) g
                rw [hp1a, hp1b, hp2a, hp2b, sub_self, sub_self]
            unfold axialWilsonAction
            simp only [Finset.sum_sub_distrib] at hsp htm
            linarith
          unfold axialDeriv
          have hfun : (fun r : ℝ => axialWilsonAction β Λ (perturbAxialLink S' idx0
                (LatticeSchwingerDyson.expSU (gellMann N b) (gellMann_isInsuN N b) r))) =
              fun r => axialWilsonAction β Λ (perturbAxialLink S idx0
                (LatticeSchwingerDyson.expSU (gellMann N b) (gellMann_isInsuN N b) r)) +
                (axialWilsonAction β Λ S' - axialWilsonAction β Λ S) := by
            funext r; linarith [hdiff r]
          rw [hfun, deriv_add_const]
        rw [hDu, hDS]
      · rw [hD_zero m b S' hm, hD_zero m b S hm, mul_zero, mul_zero]
    rw [hLap_eq, hGam_eq]
  unfold axialDeriv
  have hconst : (fun t : ℝ => -axialWilsonLangevinOp β Λ u
      (perturbAxialLink S l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))) =
      fun _ => -axialWilsonLangevinOp β Λ u S := funext fun t => by rw [hindep t]
  rw [hconst, deriv_const]

private theorem witness_N2_L2_W818_aux (Λ : SymmetricBox) :
    let β : ℝ := 1 / 20
    0 < (2 : ℝ) / 4 - (3 + Real.sqrt 57) * β / 2 ∧
    (∀ U : FiniteBoxConfig 2 Λ,
      ((2 : ℝ) / 4 - (3 + Real.sqrt 57) * β / 2) * boxGamma 2 Λ (localSixPlaqObs Λ) U ≤
        wilsonGamma2 β Λ (localSixPlaqObs Λ) U) ∧
    ((2 : ℝ) / 4 - (3 + Real.sqrt 57) * β / 2) *
      (boxWilsonExpectation (SUNHaar.sunHaarMeasure 2) β Λ
        (fun V => (boxGamma 2 Λ (localSixPlaqObs Λ) (restrictBox V) : ℂ))).re ≤
      (boxWilsonExpectation (SUNHaar.sunHaarMeasure 2) β Λ
        (fun V => ((wilsonLangevinOp β Λ (localSixPlaqObs Λ)
          (restrictBox V)) ^ 2 : ℂ))).re := by
  intro β
  have hβ_nn : (0 : ℝ) ≤ β := by norm_num [β]
  have hβ_818 : β < ((2 : ℕ) : ℝ) ^ 2 / (4 * (3 + Real.sqrt 57)) := by
    have hlt := OrthantCornerHessianSharpening.three_add_sqrt_57_lt_twelve
    have hpos := OrthantCornerHessianSharpening.three_add_sqrt_57_pos
    rw [lt_div_iff₀ (by linarith)]
    push_cast; norm_num [β]; linarith
  have h818_inst := (single_scale_baseline.1 2 le_rfl Λ β hβ_nn).2.2 hβ_818
  have hA := h818_inst.2 (localSixPlaqObs Λ) (localSixPlaqObs_isBoxC3 Λ)
  exact ⟨by simpa only [Nat.cast_ofNat] using h818_inst.1,
    by simpa only [Nat.cast_ofNat] using hA.1,
    by simpa only [Nat.cast_ofNat] using hA.2⟩

private lemma isAxialC1_neg_langevin_singleAxialCoordObs {N : ℕ} (hN : 2 ≤ N)
    (β : ℝ) (Λ : SymmetricBox) (idx : AxialLinkIdx Λ) :
    IsAxialC1 N Λ (fun S => -axialWilsonLangevinOp β Λ (singleAxialCoordObs hN Λ idx) S) := by
  refine ⟨fun V => -langevinAmb (axialWilsonActionAmb β Λ)
      (singleAxialCoordAmb hN Λ idx) V, ?_, ?_⟩
  · exact (contDiff_langevinAmb (contDiff_axialWilsonActionAmb β Λ 3)
      (contDiff_singleAxialCoordAmb hN Λ idx 3) (by norm_num)).neg
  · intro S
    refine congrArg Neg.neg ?_
    exact axialWilsonLangevinOp_eq_amb β (contDiff_singleAxialCoordAmb hN Λ idx 2)
      (fun _ => rfl) S

private theorem witness_N2_L2_W819_aux (Λ : SymmetricBox) (hLt : Λ.Lt = 2) :
    let β : ℝ := 1 / 20
    0 < (2 : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / 2 ∧
    0 < (2 : ℝ) / 4 - (β / 2) * (3 + 2 * Real.sqrt 7 + Real.cosh 1) ∧
    (∃ (F G u : MultiSliceConfig 2 Λ → ℝ),
      (∃ S₁ S₂, u S₁ ≠ u S₂) ∧ (∃ S₁ S₂, G S₁ ≠ G S₂) ∧
      IsAxialC1 2 Λ F ∧ IsAxialC1 2 Λ G ∧ IsAxialC3 2 Λ u ∧
      (∀ S, -axialWilsonLangevinOp β Λ u S =
        F S - ∫ V, F V ∂(axialWilsonMeasure 2 β Λ)) ∧
      |axialWilsonCov 2 β Λ F G| ≤
        ((2 : ℝ) / 4 - (β / 2) * (3 + 2 * Real.sqrt 7 + Real.cosh 1))⁻¹ *
          Real.exp (-1 * ((1 - (-1 : ℤ) : ℤ) : ℝ)) *
          Real.sqrt (∫ S, axialGamma 2 Λ F S ∂(axialWilsonMeasure 2 β Λ)) *
          Real.sqrt (∫ S, axialGamma 2 Λ G S ∂(axialWilsonMeasure 2 β Λ))) ∧
    wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure 2) β Λ
      (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq (-2)) : ℂ))
      (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq 2) : ℂ)) =
    axialOSConnectedTwoPoint 2 β Λ
      (fun S => (wilsonPlaquetteDensity
        (extendBoxConfig (temporalGaugeBoxConfig Λ S)) (timeSlicePlaq (-2)) : ℂ))
      (fun S => (wilsonPlaquetteDensity
        (extendBoxConfig (temporalGaugeBoxConfig Λ S)) (timeSlicePlaq 2) : ℂ)) := by
  intro β
  obtain ⟨hbounds, hthresh, hmain⟩ := single_scale_baseline.2.1
  have hβ_nn : (0 : ℝ) ≤ β := by norm_num [β]
  have hβ_pos : (0 : ℝ) < β := by norm_num [β]
  have hβ_819 : β < ((2 : ℕ) : ℝ) ^ 2 / (4 * (4 + 2 * Real.sqrt 7)) := by
    have ⟨hlo, hhi⟩ := hbounds
    rw [lt_div_iff₀ (by linarith)]
    push_cast; norm_num [β]; linarith
  have hκ_819 : 0 < (2 : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / 2 := by
    have ⟨_, hhi⟩ := hbounds
    norm_num [β]; linarith
  have hκ_alpha_nat : 0 < ((2 : ℕ) : ℝ) / 4 - (β / ((2 : ℕ) : ℝ)) * (3 + 2 * Real.sqrt 7 + Real.cosh 1) := by
    have h1 := (hthresh 2 le_rfl).2 β 1 hβ_pos zero_le_one
    have hs7 : Real.sqrt 7 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp : Real.exp 1 < ((2 : ℕ) : ℝ) ^ 2 / (2 * β) - (7 + 4 * Real.sqrt 7) := by
      push_cast; norm_num [β]; linarith
    exact h1 hexp
  have hκ_alpha : 0 < (2 : ℝ) / 4 - (β / 2) * (3 + 2 * Real.sqrt 7 + Real.cosh 1) := by
    simpa only [Nat.cast_ofNat] using hκ_alpha_nat
  obtain ⟨_, hBE, hHS_thm, hOS_thm⟩ := hmain 2 le_rfl Λ β hβ_nn
  let sl₀ : sliceLinks Λ.Ls := originSpatialLink Λ.hLs
  let idx0 : AxialLinkIdx Λ := (⟨0, Nat.succ_pos _⟩, sl₀)
  let idx4 : AxialLinkIdx Λ := (⟨4, by omega⟩, sl₀)
  let u : MultiSliceConfig 2 Λ → ℝ := singleAxialCoordObs le_rfl Λ idx0
  let F : MultiSliceConfig 2 Λ → ℝ := fun S => -axialWilsonLangevinOp β Λ u S
  let G : MultiSliceConfig 2 Λ → ℝ := singleAxialCoordObs le_rfl Λ idx4
  have hu3 : IsAxialC3 2 Λ u := singleAxialCoordObs_isAxialC3 le_rfl Λ idx0
  have hG1 : IsAxialC1 2 Λ G :=
    isAxialC3_to_isAxialC1 (singleAxialCoordObs_isAxialC3 le_rfl Λ idx4)
  have hF1 : IsAxialC1 2 Λ F := isAxialC1_neg_langevin_singleAxialCoordObs le_rfl β Λ idx0
  have hmeanL := ((hBE hβ_819 u hu3).2.2).1
  have hPoisson : ∀ S : MultiSliceConfig 2 Λ,
      -axialWilsonLangevinOp β Λ u S = F S - ∫ V, F V ∂(axialWilsonMeasure 2 β Λ) := by
    intro S
    have hmeanF : ∫ V, F V ∂(axialWilsonMeasure 2 β Λ) = 0 := by
      change ∫ V, -axialWilsonLangevinOp β Λ u V ∂(axialWilsonMeasure 2 β Λ) = 0
      rw [integral_neg, hmeanL, neg_zero]
    rw [hmeanF, sub_zero]
  have hsuppF : ∀ l : AxialLinkIdx Λ, (-1 : ℤ) < sliceTime Λ l.1 →
      ∀ a S, axialDeriv Λ l a F S = 0 := by
    intro l hl a S
    have hl2 : 2 ≤ (l.1 : ℕ) := by unfold sliceTime at hl; omega
    exact axialDeriv_langevin_slice0_eq_zero le_rfl β Λ sl₀ hl2 a S
  have hsuppG : ∀ l : AxialLinkIdx Λ, sliceTime Λ l.1 < (1 : ℤ) →
      ∀ a S, axialDeriv Λ l a G S = 0 := by
    intro l hl a S
    have hne : l ≠ idx4 := by
      intro heq; rw [heq] at hl; unfold sliceTime at hl; simp only [idx4] at hl; omega
    exact axialDeriv_singleAxialCoordObs_eq_zero le_rfl Λ hne a S
  have hHS := hHS_thm 1 zero_le_one hκ_alpha_nat F G u (-1) 1
    hF1 hG1 hu3 hPoisson hsuppF hsuppG
  rw [Nat.cast_ofNat] at hHS
  have hOS := hOS_thm
    (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq (-2)) : ℂ))
    (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq 2) : ℂ))
    (fun g U => by simp [wilsonPlaquetteDensity_gaugeInv])
    (fun g U => by simp [wilsonPlaquetteDensity_gaugeInv])
    (fun U V h => congrArg (Complex.ofReal) (wilsonPlaquetteDensity_local _ U V fun l hl =>
      h l (timeSlicePlaq_links_sub_boxLinks (Λ := Λ) (by omega) (by omega) hl)))
    (fun U V h => congrArg (Complex.ofReal) (wilsonPlaquetteDensity_local _ U V fun l hl =>
      h l (timeSlicePlaq_links_sub_boxLinks (Λ := Λ) (by omega) (by omega) hl)))
    (Complex.continuous_ofReal.comp (wilsonPlaquetteDensity_continuous Λ _))
    (Complex.continuous_ofReal.comp (wilsonPlaquetteDensity_continuous Λ _))
  exact ⟨hκ_819, hκ_alpha,
    ⟨F, G, u, singleAxialCoordObs_nonconst le_rfl Λ idx0,
      singleAxialCoordObs_nonconst le_rfl Λ idx4, hF1, hG1, hu3, hPoisson, hHS⟩,
    hOS⟩

private theorem witness_N2_L2_W1020_aux (Λ : SymmetricBox) (hLt : Λ.Lt = 2) :
    let β : ℝ := 1 / 20
    let c1 : ℝ := axialTiltCoeff 2 β
    let m_ax : ℝ := axialMassGap c1
    let m_iso : ℝ := Real.log (1 / (14 * c1))
    14 * c1 < 1 ∧ (3108 / 1000 : ℝ) < m_ax ∧ 0 < m_iso ∧
    ‖boxWilsonCovariance (SUNHaar.sunHaarMeasure 2) β Λ
        (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq (-2)) : ℂ))
        (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq 2) : ℂ))‖ ≤
      ((LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq (-2))).card : ℝ) * 2 * 2 *
        Real.exp (-m_ax * (4 : ℝ)) ∧
    (∃! E_inf : ℂ, ∀ (Λ' : SymmetricBox) (D : ℕ),
      (∀ l ∈ LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq 0),
        (D : ℤ) ≤ DobrushinUniqueness.linkDepthInt Λ' l) →
      ‖boxWilsonExpectation (SUNHaar.sunHaarMeasure 2) β Λ'
          (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq 0) : ℂ)) - E_inf‖ ≤
        2 * ((LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq 0)).card : ℝ) * 2 *
          Real.exp (-m_iso * (D : ℝ))) ∧
    (∃ (φ₀ : SliceConfig 2 2 → ℝ) (lam₀ : ℝ),
      Continuous φ₀ ∧ (∀ A, 0 < φ₀ A) ∧
      (∫ A, (φ₀ A) ^ 2 ∂(sliceHaarMeasure 2 2) = 1) ∧
      0 < lam₀ ∧ lam₀ ≤ 1 ∧
      transferOp 2 β 2 (fun B => (φ₀ B : ℂ)) = (fun A => (lam₀ : ℂ) * (φ₀ A : ℂ)) ∧
      (∀ f : C(SliceConfig 2 2, ℂ),
        (∀ h A, f (sliceGaugeAct h A) = f A) →
        (∫ A, (φ₀ A : ℂ) * f A ∂(sliceHaarMeasure 2 2) = 0) →
        ∫ A, ‖transferOp 2 β 2 f A‖ ^ 2 ∂(sliceHaarMeasure 2 2) ≤
          (lam₀ * Real.exp (-m_ax)) ^ 2 * ∫ A, ‖f A‖ ^ 2 ∂(sliceHaarMeasure 2 2))) := by
  intro β c1 m_ax m_iso
  have h1020 := single_scale_baseline.2.2.2
  have hβ_pos : (0 : ℝ) < β := by norm_num [β]
  have h14 : 14 * c1 < 1 := by
    have hmin : c1 ≤ Real.tanh β := min_le_left _ _
    have htanh_lt : Real.tanh β < Real.tanh (7 / 100 : ℝ) := by
      rw [TemporalAxialDobrushin4D.tanh_eq_exp_two, TemporalAxialDobrushin4D.tanh_eq_exp_two]
      have ha : 0 < Real.exp (2 * β) + 1 := by positivity
      have hb : 0 < Real.exp (2 * (7 / 100 : ℝ)) + 1 := by positivity
      rw [div_lt_div_iff₀ ha hb]
      have hexp : Real.exp (2 * β) < Real.exp (2 * (7 / 100 : ℝ)) :=
        Real.exp_lt_exp.mpr (by norm_num [β])
      linarith
    have h007 := h1020.2.2.2.2.1.2
    linarith
  have hm_gt : (3108 / 1000 : ℝ) < m_ax := h1020.2.2.2.2.2.2.2.2.1
  have h1020_inst := h1020.2.2.2.1 2 le_rfl β hβ_pos h14
  have hclust := h1020_inst.2.2.2.1 Λ
    (LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq (-2)))
    (LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq 2))
    (fun U => wilsonPlaquetteDensity U (timeSlicePlaq (-2)))
    (fun U => wilsonPlaquetteDensity U (timeSlicePlaq 2))
    4
    (timeSlicePlaq_links_sub_boxLinks (by omega) (by omega))
    (timeSlicePlaq_links_sub_boxLinks (by omega) (by omega))
    (fun g U => wilsonPlaquetteDensity_gaugeInv _ g U)
    (fun g U => wilsonPlaquetteDensity_gaugeInv _ g U)
    (fun U V h => wilsonPlaquetteDensity_local _ U V h)
    (fun U V h => wilsonPlaquetteDensity_local _ U V h)
    (wilsonPlaquetteDensity_continuous Λ _)
    (wilsonPlaquetteDensity_continuous Λ _)
    (fun l₁ hl₁ l₂ hl₂ => by
      rw [timeSlicePlaq_link_time (-2) hl₁, timeSlicePlaq_link_time 2 hl₂]; norm_num)
    2 2 (by norm_num) (by norm_num)
    (fun U => abs_wilsonPlaquetteDensity_le_two le_rfl U _)
    (fun U => abs_wilsonPlaquetteDensity_le_two le_rfl U _)
  have hgibbs := h1020_inst.2.2.2.2.1
    (LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq 0))
    (fun U => wilsonPlaquetteDensity U (timeSlicePlaq 0))
    2 (by norm_num)
    (fun U => abs_wilsonPlaquetteDensity_le_two le_rfl U _)
    (fun g U => wilsonPlaquetteDensity_gaugeInv _ g U)
    (fun U V h => wilsonPlaquetteDensity_local _ U V h)
    (fun Λ' => wilsonPlaquetteDensity_continuous Λ' _)
  obtain ⟨⟨φ₀, lam₀, hφc, hφp, hφn, hlamp, hlaml, heig, _, hspec⟩, _⟩ :=
    h1020_inst.2.2.2.2.2 2 (by decide)
  exact ⟨h14, hm_gt, h1020_inst.1, hclust, hgibbs,
    ⟨φ₀, lam₀, hφc, hφp, hφn, hlamp, hlaml, heig, hspec⟩⟩

/-- **Concrete `(N = 2, L = 2)` Simultaneous Strong-Coupling Inhabitability Witness (`β = 1/20`)**:
    Simultaneously instantiates the positive-curvature, weighted Helffer–Sjöstrand, clustering,
    infinite-volume Gibbs uniqueness, and transfer-operator spectral gap theorems of `YM-W818`,
    `YM-W819`, and `YM-W1020` on `box22` (`N = 2, Ls = 2, Lt = 2`) with explicit non-constant
    observables and strictly positive separation `tG - tF = 2` (HS) and `d = 4` (Dobrushin). -/
theorem witness_N2_L2_strong_coupling_simultaneous :
    let β : ℝ := 1 / 20
    let c1 : ℝ := axialTiltCoeff 2 β
    let m_ax : ℝ := axialMassGap c1
    let m_iso : ℝ := Real.log (1 / (14 * c1))
    (0 < (2 : ℝ) / 4 - (3 + Real.sqrt 57) * β / 2 ∧
      (∀ U : FiniteBoxConfig 2 box22,
        ((2 : ℝ) / 4 - (3 + Real.sqrt 57) * β / 2) * boxGamma 2 box22 (localSixPlaqObs box22) U ≤
          wilsonGamma2 β box22 (localSixPlaqObs box22) U) ∧
      ((2 : ℝ) / 4 - (3 + Real.sqrt 57) * β / 2) *
        (boxWilsonExpectation (SUNHaar.sunHaarMeasure 2) β box22
          (fun V => (boxGamma 2 box22 (localSixPlaqObs box22) (restrictBox V) : ℂ))).re ≤
        (boxWilsonExpectation (SUNHaar.sunHaarMeasure 2) β box22
          (fun V => ((wilsonLangevinOp β box22 (localSixPlaqObs box22)
            (restrictBox V)) ^ 2 : ℂ))).re) ∧
    (0 < (2 : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / 2 ∧
      0 < (2 : ℝ) / 4 - (β / 2) * (3 + 2 * Real.sqrt 7 + Real.cosh 1) ∧
      (∃ (F G u : MultiSliceConfig 2 box22 → ℝ),
        (∃ S₁ S₂, u S₁ ≠ u S₂) ∧ (∃ S₁ S₂, G S₁ ≠ G S₂) ∧
        IsAxialC1 2 box22 F ∧ IsAxialC1 2 box22 G ∧ IsAxialC3 2 box22 u ∧
        (∀ S, -axialWilsonLangevinOp β box22 u S =
          F S - ∫ V, F V ∂(axialWilsonMeasure 2 β box22)) ∧
        |axialWilsonCov 2 β box22 F G| ≤
          ((2 : ℝ) / 4 - (β / 2) * (3 + 2 * Real.sqrt 7 + Real.cosh 1))⁻¹ *
            Real.exp (-1 * ((1 - (-1 : ℤ) : ℤ) : ℝ)) *
            Real.sqrt (∫ S, axialGamma 2 box22 F S ∂(axialWilsonMeasure 2 β box22)) *
            Real.sqrt (∫ S, axialGamma 2 box22 G S ∂(axialWilsonMeasure 2 β box22))) ∧
      wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure 2) β box22
        (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq (-2)) : ℂ))
        (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq 2) : ℂ)) =
      axialOSConnectedTwoPoint 2 β box22
        (fun S => (wilsonPlaquetteDensity
          (extendBoxConfig (temporalGaugeBoxConfig box22 S)) (timeSlicePlaq (-2)) : ℂ))
        (fun S => (wilsonPlaquetteDensity
          (extendBoxConfig (temporalGaugeBoxConfig box22 S)) (timeSlicePlaq 2) : ℂ))) ∧
    (14 * c1 < 1 ∧ (3108 / 1000 : ℝ) < m_ax ∧ 0 < m_iso ∧
      ‖boxWilsonCovariance (SUNHaar.sunHaarMeasure 2) β box22
          (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq (-2)) : ℂ))
          (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq 2) : ℂ))‖ ≤
        ((LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq (-2))).card : ℝ) * 2 * 2 *
          Real.exp (-m_ax * (4 : ℝ)) ∧
      (∃! E_inf : ℂ, ∀ (Λ' : SymmetricBox) (D : ℕ),
        (∀ l ∈ LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq 0),
          (D : ℤ) ≤ DobrushinUniqueness.linkDepthInt Λ' l) →
        ‖boxWilsonExpectation (SUNHaar.sunHaarMeasure 2) β Λ'
            (fun U => (wilsonPlaquetteDensity U (timeSlicePlaq 0) : ℂ)) - E_inf‖ ≤
          2 * ((LatticeAnimals.plaquetteBoundaryLinks (timeSlicePlaq 0)).card : ℝ) * 2 *
            Real.exp (-m_iso * (D : ℝ))) ∧
      (∃ (φ₀ : SliceConfig 2 2 → ℝ) (lam₀ : ℝ),
        Continuous φ₀ ∧ (∀ A, 0 < φ₀ A) ∧
        (∫ A, (φ₀ A) ^ 2 ∂(sliceHaarMeasure 2 2) = 1) ∧
        0 < lam₀ ∧ lam₀ ≤ 1 ∧
        transferOp 2 β 2 (fun B => (φ₀ B : ℂ)) = (fun A => (lam₀ : ℂ) * (φ₀ A : ℂ)) ∧
        (∀ f : C(SliceConfig 2 2, ℂ),
          (∀ h A, f (sliceGaugeAct h A) = f A) →
          (∫ A, (φ₀ A : ℂ) * f A ∂(sliceHaarMeasure 2 2) = 0) →
          ∫ A, ‖transferOp 2 β 2 f A‖ ^ 2 ∂(sliceHaarMeasure 2 2) ≤
            (lam₀ * Real.exp (-m_ax)) ^ 2 * ∫ A, ‖f A‖ ^ 2 ∂(sliceHaarMeasure 2 2)))) :=
  ⟨witness_N2_L2_W818_aux box22, witness_N2_L2_W819_aux box22 rfl,
    witness_N2_L2_W1020_aux box22 rfl⟩

/-- **Concrete `(N = 2, L = 2)` Overlap Witness at `β = 1 / 10`**:
    Strictly outside the unfixed `YM-W818` Bakry–Émery threshold (`1 / (3 + √57) ≈ 0.09479`),
    yet strictly inside BOTH temporal-axial Bakry–Émery (`YM-W819`) AND temporal-axial Haar-`L²`
    Dobrushin (`YM-W1020`) simultaneously! -/
theorem witness_N2_L2_overlap_beta_010 :
    ((2 : ℝ) ^ 2 / (4 * (3 + Real.sqrt 57)) < (1 / 10 : ℝ)) ∧
    ((1 / 10 : ℝ) < (2 : ℝ) ^ 2 / (4 * (4 + 2 * Real.sqrt 7))) ∧
    (14 * axialTiltCoeff 2 (1 / 10 : ℝ) < 1) := by
  have ⟨hlo, hhi⟩ := TemporalAxialBakryEmeryBreak.four_mul_four_add_two_sqrt_seven_bounds
  have hs57 : (75 / 10 : ℝ) < Real.sqrt 57 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpos57 : 0 < 4 * (3 + Real.sqrt 57) := by linarith
  refine ⟨?_, ?_, TemporalAxialDobrushin4D.window_widening_su2_beta_010⟩
  · rw [div_lt_iff₀ hpos57]; linarith
  · rw [lt_div_iff₀ (by linarith)]; linarith

private theorem witness_N2_L2_ceiling_W820_aux (Λ : SymmetricBox)
    (hLs : Λ.Ls = 2) (hLt : Λ.Lt = 2) :
    (∃ X_cb : Λ.boxLinks → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ l, LoopEquations.IsInsuN (X_cb l)) ∧
      (∀ l : Λ.boxLinks, l.1 ∈ boxAxialSpanningTree Λ →
        piFluxConfig le_rfl Λ l = 1 ∧ X_cb l = 0) ∧
      (∑ l : Λ.boxLinks, g1NormSq (X_cb l)) = 400 ∧
      ((2 : ℝ) / 4) * (∑ l : Λ.boxLinks, g1NormSq (X_cb l)) +
        wilsonActionHessian 2 Λ (piFluxConfig le_rfl Λ) X_cb < 0) ∧
    (∃ (U_per : V3.PerConfigV3 2 Λ) (X_per : V3.PerLinkV3 Λ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, U_per (x, 0) = 1) ∧ (∀ x, X_per (x, 0) = 0) ∧
      (∀ x, perCovDiv U_per X_per x = 0) ∧
      0 < (∑ l : V3.PerLinkV3 Λ, g1NormSq (X_per l)) ∧
      perWilsonActionHessian (1 / 4 : ℝ) Λ U_per X_per =
        -(1 : ℝ) * (∑ l : V3.PerLinkV3 Λ, g1NormSq (X_per l)) ∧
      ((2 : ℝ) / 4) * (∑ l : V3.PerLinkV3 Λ, g1NormSq (X_per l)) +
        perWilsonActionHessian (1 / 4 : ℝ) Λ U_per X_per < 0) ∧
    (∃ (U_cv : FiniteBoxConfig 2 Λ) (X_cb : Λ.boxLinks → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ l : Λ.boxLinks, l.1 ∈ boxAxialSpanningTree Λ → U_cv l = 1 ∧ X_cb l = 0) ∧
      wilsonActionHessian 2 Λ U_cv X_cb =
        -(1 / 2 : ℝ) * (16 - 3 / (2 : ℝ) - 12 / (5 : ℝ)) *
          (∑ l : Λ.boxLinks, g1NormSq (X_cb l))) ∧
    (∃ (F : FiniteBoxConfig 2 Λ → ℝ) (U : FiniteBoxConfig 2 Λ),
      IsBoxC3 2 Λ F ∧
      (∀ g : GaugeTransform 2, ∀ V, F (SUNHaar.finiteGaugeAct g V) = F V) ∧
      wilsonGamma2 2 Λ F U < 0) := by
  obtain ⟨_, _, h820, _⟩ := single_scale_baseline
  obtain ⟨h820_1, _, h820_3, h820_4, h820_5⟩ := h820
  obtain ⟨htree, X_cb, hXsu, hXtree, _, hXnorm, _, hXbrk⟩ := h820_1 2 le_rfl Λ 2
  obtain ⟨U_per, X_per, hU0, _, hX0, hdiv, hpos, hhess, hper_brk⟩ := h820_3 2 le_rfl Λ (1 / 4)
  obtain ⟨U_cv, X_cv, hcv_tree, _, hcv_hess⟩ := h820_4 2 le_rfl Λ 2
  obtain ⟨F_loc, U_def, hFc3, hFg, hFneg⟩ := h820_5 Λ (by omega) (by omega) 2 (by norm_num)
  refine ⟨⟨X_cb, hXsu, fun l hl => ⟨htree l hl, hXtree l hl⟩, ?_, ?_⟩,
    ⟨U_per, X_per, hU0, hX0, hdiv, hpos, ?_, ?_⟩,
    ⟨U_cv, X_cv, hcv_tree, ?_⟩,
    ⟨F_loc, U_def, hFc3, hFg, hFneg⟩⟩
  · rw [hXnorm, hLt, hLs]; norm_num
  · exact hXbrk (by norm_num)
  · rw [hhess]
    have hc : -(8 * (1 / 4 : ℝ) / ((2 : ℕ) : ℝ)) = -(1 : ℝ) := by norm_num
    rw [hc]
  · exact hper_brk (by norm_num)
  · have hcos : Real.cos (2 * Real.pi * ((2 / 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = -1 := by
      have : 2 * Real.pi * ((2 / 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by norm_num
      rw [this, Real.cos_pi]
    rw [hcos, hLt, hLs] at hcv_hess
    have hnorm : ((-1 : ℝ) * (2 : ℝ) / (2 * ((2 : ℕ) : ℝ))) *
        (16 - 3 / ((2 : ℕ) : ℝ) - 12 / (2 * ((2 : ℕ) : ℝ) + 1)) =
        -(1 / 2 : ℝ) * (16 - 3 / (2 : ℝ) - 12 / (5 : ℝ)) := by norm_num
    rw [hnorm] at hcv_hess
    exact hcv_hess

/-- **Concrete `(N = 2, L = 2)` Single-Scale Ceiling Witness (`YM-W820`)**:
    Instantiates all four ceiling witnesses of `YM-W820` on `box22` (`N = 2, L = 2`) at `β = 2`
    (with periodic `N² / 32 = 1 / 8` breaking already at `β = 1 / 4`, and O'Neill quotient no-go
    breaking above `126 / 67 ≈ 1.8806`). -/
theorem witness_N2_L2_ceiling_W820 :
    (∃ X_cb : box22.boxLinks → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ l, LoopEquations.IsInsuN (X_cb l)) ∧
      (∀ l : box22.boxLinks, l.1 ∈ boxAxialSpanningTree box22 →
        piFluxConfig le_rfl box22 l = 1 ∧ X_cb l = 0) ∧
      (∑ l : box22.boxLinks, g1NormSq (X_cb l)) = 400 ∧
      ((2 : ℝ) / 4) * (∑ l : box22.boxLinks, g1NormSq (X_cb l)) +
        wilsonActionHessian 2 box22 (piFluxConfig le_rfl box22) X_cb < 0) ∧
    (∃ (U_per : V3.PerConfigV3 2 box22) (X_per : V3.PerLinkV3 box22 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, U_per (x, 0) = 1) ∧ (∀ x, X_per (x, 0) = 0) ∧
      (∀ x, perCovDiv U_per X_per x = 0) ∧
      0 < (∑ l : V3.PerLinkV3 box22, g1NormSq (X_per l)) ∧
      perWilsonActionHessian (1 / 4 : ℝ) box22 U_per X_per =
        -(1 : ℝ) * (∑ l : V3.PerLinkV3 box22, g1NormSq (X_per l)) ∧
      ((2 : ℝ) / 4) * (∑ l : V3.PerLinkV3 box22, g1NormSq (X_per l)) +
        perWilsonActionHessian (1 / 4 : ℝ) box22 U_per X_per < 0) ∧
    (∃ (U_cv : FiniteBoxConfig 2 box22) (X_cb : box22.boxLinks → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ l : box22.boxLinks, l.1 ∈ boxAxialSpanningTree box22 → U_cv l = 1 ∧ X_cb l = 0) ∧
      wilsonActionHessian 2 box22 U_cv X_cb =
        -(1 / 2 : ℝ) * (16 - 3 / (2 : ℝ) - 12 / (5 : ℝ)) *
          (∑ l : box22.boxLinks, g1NormSq (X_cb l))) ∧
    (∃ (F : FiniteBoxConfig 2 box22 → ℝ) (U : FiniteBoxConfig 2 box22),
      IsBoxC3 2 box22 F ∧
      (∀ g : GaugeTransform 2, ∀ V, F (SUNHaar.finiteGaugeAct g V) = F V) ∧
      wilsonGamma2 2 box22 F U < 0) :=
  witness_N2_L2_ceiling_W820_aux box22 rfl rfl

/-- **General `(N ≥ 2, L ≥ 2)` Simultaneous Satisfiability Witness**:
    For EVERY `N ≥ 2` and `L ≥ 2`, the strong-coupling point `β = 1 / 20` lies simultaneously
    inside the `YM-W818`, `YM-W819`, and `YM-W1020` positive regimes on `Λ = Box(L, L)`, while
    `β_hi = N²` triggers the periodic `YM-W820` ceiling on `V3.PerTorusV3 Λ`. -/
theorem witness_general_N_L_satisfiable (N : ℕ) (hN : 2 ≤ N) (Λ : SymmetricBox)
    (_hLs : 2 ≤ Λ.Ls) (_hLt : 2 ≤ Λ.Lt) :
    let β_lo : ℝ := 1 / 20
    let β_hi : ℝ := (N : ℝ) ^ 2
    (β_lo < (N : ℝ) ^ 2 / (4 * (3 + Real.sqrt 57)) ∧
      β_lo < (N : ℝ) ^ 2 / (4 * (4 + 2 * Real.sqrt 7)) ∧
      14 * axialTiltCoeff N β_lo < 1) ∧
    (∃ (U_per : V3.PerConfigV3 N Λ) (X_per : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ),
      (∀ x, U_per (x, 0) = 1) ∧ (∀ x, X_per (x, 0) = 0) ∧
      (∀ x, perCovDiv U_per X_per x = 0) ∧
      ((N : ℝ) / 4) * (∑ l : V3.PerLinkV3 Λ, g1NormSq (X_per l)) +
        perWilsonActionHessian β_hi Λ U_per X_per < 0) := by
  intro β_lo β_hi
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNsq_ge : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h818 : β_lo < (N : ℝ) ^ 2 / (4 * (3 + Real.sqrt 57)) := by
    have hlt := OrthantCornerHessianSharpening.three_add_sqrt_57_lt_twelve
    have hpos := OrthantCornerHessianSharpening.three_add_sqrt_57_pos
    rw [lt_div_iff₀ (by linarith)]
    norm_num [β_lo]; nlinarith
  have h819 : β_lo < (N : ℝ) ^ 2 / (4 * (4 + 2 * Real.sqrt 7)) := by
    have ⟨hlo, hhi⟩ := TemporalAxialBakryEmeryBreak.four_mul_four_add_two_sqrt_seven_bounds
    rw [lt_div_iff₀ (by linarith)]
    norm_num [β_lo]; nlinarith
  have h1020 : 14 * axialTiltCoeff N β_lo < 1 := by
    have hmin : axialTiltCoeff N β_lo ≤ Real.tanh β_lo := min_le_left _ _
    have htanh_lt : Real.tanh β_lo < Real.tanh (7 / 100 : ℝ) := by
      rw [TemporalAxialDobrushin4D.tanh_eq_exp_two, TemporalAxialDobrushin4D.tanh_eq_exp_two]
      have ha : 0 < Real.exp (2 * β_lo) + 1 := by positivity
      have hb : 0 < Real.exp (2 * (7 / 100 : ℝ)) + 1 := by positivity
      rw [div_lt_div_iff₀ ha hb]
      have hexp : Real.exp (2 * β_lo) < Real.exp (2 * (7 / 100 : ℝ)) :=
        Real.exp_lt_exp.mpr (by norm_num [β_lo])
      linarith
    have h007 := TemporalAxialDobrushin4D.window_widening_beta_007.2
    linarith
  obtain ⟨_, _, h820, _⟩ := single_scale_baseline
  obtain ⟨U_per, X_per, hU0, _, hX0, hdiv, _, _, hbrk⟩ := h820.2.2.1 N hN Λ β_hi
  exact ⟨⟨h818, h819, h1020⟩, ⟨U_per, X_per, hU0, hX0, hdiv, hbrk (by dsimp only [β_hi]; linarith)⟩⟩

end YangMillsMassGap.Research.SingleScaleBaseline
