import YangMillsMassGap.Research.SingleScaleBaseline
import YangMillsMassGap.Research.ChromaticDecimationTwoScaleLSI4D

/-!
# `[Infrastructure]` Paper Crown Jewels — Part 1: Single-Scale Obstructions & Compact Fiber Dichotomy

Reviewer-facing sub-manifest (Part 1 of 3) consolidating Sections I and II of
`YangMillsMassGap.PaperCrownJewels` with zero new mathematical claims and strictly standard Lean
kernel foundations (`propext`, `Classical.choice`, `Quot.sound`).

- **Section I (`SingleScaleObstructions`)**: Frozen single-scale strong-coupling baseline
  (`YM-W818`, `YM-W819`, `YM-W820`, `YM-W1020`, `YM-W1501`), establishing both the exact sharpened
  strong-coupling windows (`N² / 37.17`, temporal-axial `N² / 37.166` and `2×` Dobrushin widening)
  and the universal `π`-flux saddle ceiling (`β < N² / 32`) blocking all single-scale Bakry–Émery
  curvature arguments from reaching weak coupling `β → ∞`.
- **Section II (`CompactFiberDichotomy`)**: Sharp single-link compact-group fiber analysis
  (`YM-W1504`), separating well-conditioned `SU(2)` radial fibers (linear-in-`β` global Poincaré on
  `[0, π]`, `O(1)` antipodal-cap global LSI ceiling on `[0, π]`, and linear-in-`β` small-field LSI
  on `[0, π/2]`) from singular (`M = 0`) Haar collapse (`Θ(N)`) and frustrated `N ≥ 3` double-well
  exponential collapse (`≤ C_N exp(-(3/20) β / N)`).

All frozen WIP modules (`YM-W812`, `YM-W1403`) and unverified `YM-W902`–`YM-W920` stubs are
excluded from this module's transitive import closure.
-/

noncomputable section

open MeasureTheory YangMillsMassGap
open YangMillsMassGap.Research

namespace YangMillsMassGap.PaperCrownJewels

/-! ## Section I — `SingleScaleObstructions` -/

namespace SingleScaleObstructions

/--
1. **Source Ticket & Module**: `YM-W818` — `YangMillsMassGap.Research.OrthantCornerHessianSharpening`
   (`orthant_corner_bakry_emery_sharpening`).
2. **Concrete Mathlib Grounding**: Canonical `Defs.wilsonPlaquetteDensity`, `Defs.boxWilsonWeight`,
   and `SUNHaar.sunHaarMeasure N` on `Matrix.specialUnitaryGroup (Fin N) ℂ`, using the 4-corner
   orthant Frobenius decomposition of the 4-link plaquette Hessian in the `g₁` metric.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Open finite
   time-reflection-symmetric 4D boxes `Λ : SymmetricBox` (free boundary conditions); strong-coupling
   regime `0 ≤ β < N² / (4 (3 + √57)) ≈ N² / 42.199` (single-plaquette bound sharpened to
   `N² / 37.17` in the orthant Frobenius norm); curvature lower bound is uniform in `|Λ|` for fixed
   `N ≥ 2` and scales as `O(N)` in the strong-coupling window `β = O(N²)`.
-/
theorem single_scale_hessian_sharpening_37_17 :
    OrthantCornerHessianSharpening.Stmt_OrthantCornerBakryEmerySharpening :=
  OrthantCornerHessianSharpening.orthant_corner_bakry_emery_sharpening

/--
1. **Source Ticket & Module**: `YM-W820` — `YangMillsMassGap.Research.UniversalSingleScalePiFluxCeiling`
   (`universal_single_scale_pi_flux_ceiling`).
2. **Concrete Mathlib Grounding**: Explicit `π`-flux checkerboard configurations and horizontal
   Lie-algebra tangent vectors `X ∈ su(N)` on both open finite boxes `FiniteBoxConfig N Λ` and
   sacred periodic 4-tori `V3.PerConfigV3 N Λ` (`V3Defs`), plus explicit gauge-invariant `C³`
   plaquette test functionals for the O'Neill quotient Bakry–Émery `Γ₂` form.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Both open
   `SymmetricBox Λ` (free boundary, `O(N² / 32)` asymptotic ceiling as `L → ∞`) and periodic
   `V3.PerTorusV3 Λ` (exact `β < N² / 32` ceiling for every `Λ` and `N ≥ 2`); universal obstruction
   for all `β > N² / 32` (blocking `β → ∞` single-scale curvature positivity for every `N ≥ 2` and
   all finite volumes `Λ`).
-/
theorem universal_single_scale_piflux_ceiling_32 :
    UniversalSingleScalePiFluxCeiling.Stmt_UniversalSingleScalePiFluxCeilingN2Div32 :=
  UniversalSingleScalePiFluxCeiling.universal_single_scale_pi_flux_ceiling

/--
1. **Source Ticket & Module**: `YM-W1020` — `YangMillsMassGap.Research.TemporalAxialDobrushin4D`
   (`temporal_axial_dobrushin_4D`).
2. **Concrete Mathlib Grounding**: Concrete Mathlib product Haar measure on temporal-axial spatial
   link configurations `MultiSliceConfig N Λ` over `Matrix.specialUnitaryGroup (Fin N) ℂ`, exact
   gauge-fixing identity with `Defs.boxWilsonExpectation`, Dobrushin total-variation contraction on
   12 co-plaquettes per spatial link (2× widening from 24 ungauged co-plaquettes), infinite-volume
   uniqueness, and `L²(sliceHaarMeasure)` transfer-operator spectral gap.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Open finite boxes
   `Λ : SymmetricBox` (free boundary conditions; temporal links `U_0 = I` form a forest with no
   Polyakov-loop obstruction); strong-coupling Dobrushin window `14 * axialTiltCoeff N β < 1`
   (includes `β = 1/10` at `N = 2`); exponential clustering rate `m_ax > 0` and infinite-volume
   limit are uniform in `|Λ|` for fixed `(N, β)` in the window.
-/
theorem temporal_axial_dobrushin_2x_widening :
    TemporalAxialDobrushin4D.Stmt_TemporalAxialDobrushin4D :=
  TemporalAxialDobrushin4D.temporal_axial_dobrushin_4D

/--
1. **Source Ticket & Module**: `YM-W819` — `YangMillsMassGap.Research.TemporalAxialBakryEmeryBreak`
   (`temporalAxialBakryEmeryN2Div37`).
2. **Concrete Mathlib Grounding**: Concrete temporal-axial Wilson Gibbs measure
   `axialWilsonMeasure N β Λ` on `MultiSliceConfig N Λ`, intrinsic left-invariant `su(N)`
   derivatives and carré du champ `axialGamma`, exact `Defs.wilsonOSConnectedTwoPoint` gauge-fixing
   identity, and weighted Helffer–Sjöstrand covariance decay.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Open finite boxes
   `Λ : SymmetricBox` (free boundary conditions, temporal links gauged to `I`); strong-coupling
   window `0 ≤ β < N² / (4 (4 + 2√7)) ≈ N² / 37.166`, strictly surpassing the ungauged orthant
   threshold `YM-W818`; curvature and decay constants are uniform in `|Λ|` for fixed `N ≥ 2`.
-/
theorem temporal_axial_be_break :
    TemporalAxialBakryEmeryBreak.Stmt_TemporalAxialBakryEmeryN2Div37 :=
  TemporalAxialBakryEmeryBreak.temporalAxialBakryEmeryN2Div37

/--
1. **Source Ticket & Module**: `YM-W1501` — `YangMillsMassGap.Research.SingleScaleBaseline`
   (`single_scale_baseline`).
2. **Concrete Mathlib Grounding**: Frozen consolidation of `YM-W818`, `YM-W819`, `YM-W820`, and
   `YM-W1020` together with definitional normalization alignments (`Defs` vs `V3Defs`, `g₁` vs
   Frobenius norms) and measure-preserving temporal-axial gauge-fixing equivalences on
   `boxWilsonMeasure N β Λ`.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Open `SymmetricBox`
   (free BC) for `YM-W818`/`YM-W819`/`YM-W1020` and both open + periodic `V3.PerTorusV3` for
   `YM-W820`; covers strong coupling `β = O(N²)` and the universal ceiling `β > N² / 32`.
-/
theorem frozen_single_scale_baseline :
    SingleScaleBaseline.Stmt_SingleScaleBaseline :=
  SingleScaleBaseline.single_scale_baseline

/-- Concrete `(N = 2, L = 2)` single-scale baseline witnesses (`β = 1/20` strong coupling,
    `β = 1/10` axial widening overlap, and `β = 1/4` periodic / `β = 2` open `π`-flux ceiling breach). -/
def Stmt_SingleScaleConcreteWitness : Prop :=
  (let β : ℝ := 1 / 20
   let c1 : ℝ := TemporalAxialDobrushin4D.axialTiltCoeff 2 β
   let m_ax : ℝ := TemporalAxialDobrushin4D.axialMassGap c1
   let m_iso : ℝ := Real.log (1 / (14 * c1))
   (0 < (2 : ℝ) / 4 - (3 + Real.sqrt 57) * β / 2) ∧
   (0 < (2 : ℝ) / 4 - (4 + 2 * Real.sqrt 7) * β / 2) ∧
   (14 * c1 < 1 ∧ (3108 / 1000 : ℝ) < m_ax ∧ 0 < m_iso)) ∧
  (((2 : ℝ) ^ 2 / (4 * (3 + Real.sqrt 57)) < (1 / 10 : ℝ)) ∧
   ((1 / 10 : ℝ) < (2 : ℝ) ^ 2 / (4 * (4 + 2 * Real.sqrt 7))) ∧
   (14 * TemporalAxialDobrushin4D.axialTiltCoeff 2 (1 / 10 : ℝ) < 1)) ∧
  ((∀ Λ : SymmetricBox,
    ∃ (U_per : V3.PerConfigV3 2 Λ)
      (X_per : V3.PerLinkV3 Λ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, U_per (x, 0) = 1) ∧ (∀ x, X_per (x, 0) = 0) ∧
      (∀ x, UniversalSingleScalePiFluxCeiling.perCovDiv U_per X_per x = 0) ∧
      ((2 : ℝ) / 4) * (∑ l : V3.PerLinkV3 Λ,
          WilsonHessianBakryEmery.g1NormSq (X_per l)) +
        UniversalSingleScalePiFluxCeiling.perWilsonActionHessian (1 / 4 : ℝ)
          Λ U_per X_per < 0) ∧
   (∃ (F : FiniteBoxConfig 2 SingleScaleBaseline.box22 → ℝ)
      (U : FiniteBoxConfig 2 SingleScaleBaseline.box22),
      WilsonHessianBakryEmery.IsBoxC3 2 SingleScaleBaseline.box22 F ∧
      (∀ g : GaugeTransform 2, ∀ V, F (SUNHaar.finiteGaugeAct g V) = F V) ∧
      WilsonHessianBakryEmery.wilsonGamma2 2 SingleScaleBaseline.box22 F U < 0))

/-- Concrete `(N = 2, L = 2)` single-scale non-vacuity witness extracted from `YM-W1501` & `YM-W820`. -/
theorem single_scale_concrete_witness : Stmt_SingleScaleConcreteWitness := by
  obtain ⟨⟨h1a, _⟩, ⟨h1b, _⟩, ⟨h1c1, h1c2, h1c3, _⟩⟩ :=
    SingleScaleBaseline.witness_N2_L2_strong_coupling_simultaneous
  have h1ov := SingleScaleBaseline.witness_N2_L2_overlap_beta_010
  obtain ⟨_, _, _, h1ceil4⟩ := SingleScaleBaseline.witness_N2_L2_ceiling_W820
  have hper : ∀ Λ : SymmetricBox,
      ∃ (U_per : V3.PerConfigV3 2 Λ)
        (X_per : V3.PerLinkV3 Λ → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ x, U_per (x, 0) = 1) ∧ (∀ x, X_per (x, 0) = 0) ∧
        (∀ x, UniversalSingleScalePiFluxCeiling.perCovDiv U_per X_per x = 0) ∧
        ((2 : ℝ) / 4) * (∑ l : V3.PerLinkV3 Λ,
            WilsonHessianBakryEmery.g1NormSq (X_per l)) +
          UniversalSingleScalePiFluxCeiling.perWilsonActionHessian (1 / 4 : ℝ)
            Λ U_per X_per < 0 := by
    intro Λ
    have h820 := UniversalSingleScalePiFluxCeiling.universal_single_scale_pi_flux_ceiling
    obtain ⟨U_per, X_per, hU0, _, hX0, hdiv, _, _, hbrk⟩ := h820.2.2.1 2 le_rfl Λ (1 / 4)
    have hneg := hbrk (by norm_num)
    exact ⟨U_per, X_per, hU0, hX0, hdiv, by simpa using hneg⟩
  exact ⟨⟨h1a, h1b, h1c1, h1c2, h1c3⟩, h1ov, ⟨hper, h1ceil4⟩⟩

end SingleScaleObstructions

/-! ## Section II — `CompactFiberDichotomy` -/

namespace CompactFiberDichotomy

/-- Statement of `su2_well_conditioned_poincare_vs_lsi_dichotomy` (strictly universe-0 `Prop`). -/
def Stmt_SU2WellConditionedPoincareVsLSIDichotomy : Prop :=
  -- (a) Pointwise Bakry–Émery curvature turns strictly negative on the antipodal cap (`θ = 2π/3`, `κ > 16/3`)
  (∀ (κ : ℝ),
    let V : ℝ → ℝ := fun θ => -κ * Real.cos θ - 2 * Real.log (Real.sin θ)
    (∀ θ : ℝ, 0 < θ → θ < Real.pi →
      deriv (deriv V) θ = κ * Real.cos θ + 2 / (Real.sin θ) ^ 2) ∧
    deriv (deriv V) (2 * Real.pi / 3) = -κ / 2 + 8 / 3 ∧
    (16 / 3 < κ → deriv (deriv V) (2 * Real.pi / 3) < 0)) ∧
  -- (b) Global fiber Poincaré grows linearly `Θ(κ)` across all of `[0, π]` (`κ ≥ 1`)
  (∀ (κ : ℝ), 1 ≤ κ → ∀ (f f' : ℝ → ℝ),
    (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt f (f' θ) θ) →
    ContinuousOn f' (Set.Icc (0 : ℝ) Real.pi) →
    ∫ θ, (f θ - ∫ s, f s ∂(ChromaticDecimationTwoScaleLSI4D.su2RadialMeasure κ)) ^ 2
        ∂(ChromaticDecimationTwoScaleLSI4D.su2RadialMeasure κ) ≤
      (256 / κ) * ∫ θ, (f' θ) ^ 2 ∂(ChromaticDecimationTwoScaleLSI4D.su2RadialMeasure κ)) ∧
  -- (c) Global fiber LSI on `[0, π]` hits an `O(1)` antipodal-cap ceiling (`≤ 10^9` for all `κ ≥ 12`)
  (∀ (κ : ℝ), 12 ≤ κ → ∃ (f f' : ℝ → ℝ),
    (∀ θ : ℝ, HasDerivAt f (f' θ) θ) ∧ Continuous f' ∧
    0 < TwoScaleConditionalLSIStep.relEntropy
          (ChromaticDecimationTwoScaleLSI4D.su2RadialMeasure κ) (fun θ => (f θ) ^ 2) ∧
    2 * ∫ θ, (f' θ) ^ 2 ∂(ChromaticDecimationTwoScaleLSI4D.su2RadialMeasure κ) ≤
      (10 : ℝ) ^ 9 * TwoScaleConditionalLSIStep.relEntropy
        (ChromaticDecimationTwoScaleLSI4D.su2RadialMeasure κ) (fun θ => (f θ) ^ 2)) ∧
  -- (d) Conditioning on the small-field hemisphere `[0, π/2]` restores linear `γ_sf = κ / 3 = Θ(κ)` LSI
  (∀ (κ : ℝ), 1 ≤ κ → ∀ (f f' f'' : ℝ → ℝ),
    (∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), HasDerivAt f (f' θ) θ) →
    (∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), HasDerivAt f' (f'' θ) θ) →
    ContinuousOn f'' (Set.Icc (0 : ℝ) (Real.pi / 2)) →
    TwoScaleConditionalLSIStep.relEntropy
        (ChromaticDecimationTwoScaleLSI4D.su2RadialSFMeasure κ) (fun θ => (f θ) ^ 2) ≤
      (2 / ((1 / 3 : ℝ) * κ)) *
        ∫ θ, (f' θ) ^ 2 ∂(ChromaticDecimationTwoScaleLSI4D.su2RadialSFMeasure κ))

/--
1. **Source Ticket & Module**: `YM-W1504` —
   `YangMillsMassGap.Research.ChromaticDecimationTwoScaleLSI4D`
   (`su2_radial_antipodal_be_negative`, `su2_radial_global_poincare_linear_beta`,
   `su2_radial_global_lsi_antipodal_ceiling`, `su2_radial_small_field_lsi_linear_beta`).
2. **Concrete Mathlib Grounding**: Exact 1D Weyl radial class-function marginal of the `SU(2)`
   single-link von Mises–Fisher Haar fiber `su2RadialMeasure κ` with density
   `∝ sin² θ exp(κ cos θ) dθ` on `[0, π]` (and small-field restriction `su2RadialSFMeasure κ` on
   `[0, π/2]`), with relative entropy `TwoScaleConditionalLSIStep.relEntropy` and Lebesgue integrals.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Single-link
   conditioned fiber at `N = 2` (independent of lattice volume `|Λ|` once conditioned on the
   coarse staple `M_e`); large-coupling/weak-coupling regime `κ ≥ 1` (ceiling proved for all
   `κ ≥ 12`, antipodal BE negativity for all `κ > 16/3`), where `κ = 3 β` for 6 aligned staples.
-/
theorem su2_well_conditioned_poincare_vs_lsi_dichotomy :
    Stmt_SU2WellConditionedPoincareVsLSIDichotomy :=
  ⟨ChromaticDecimationTwoScaleLSI4D.su2_radial_antipodal_be_negative,
   fun _ hκ _ _ hf hf' => ChromaticDecimationTwoScaleLSI4D.su2_radial_global_poincare_linear_beta hκ hf hf',
   fun _ hκ => ChromaticDecimationTwoScaleLSI4D.su2_radial_global_lsi_antipodal_ceiling hκ,
   fun _ hκ _ _ _ hf hf' hf'' =>
     ChromaticDecimationTwoScaleLSI4D.su2_radial_small_field_lsi_linear_beta hκ hf hf' hf''⟩

/-- Statement of `sun_frustrated_double_well_exp_collapse` (strictly universe-0 `Prop`). -/
def Stmt_SUNFrustratedDoubleWellExpCollapse : Prop :=
  -- (a) Singular staple (`M = 0`): exact collapse to flat Haar (`Θ(N)` independent of `β`)
  (∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ),
    ChromaticDecimationTwoScaleLSI4D.singleLinkFiberMeasure N β 0 = SUNHaar.sunHaarMeasure N ∧
    ChromaticDecimationTwoScaleLSI4D.SatisfiesSingleLinkFiberLSI N
      (ChromaticDecimationTwoScaleLSI4D.singleLinkFiberMeasure N β 0)
      (SUNSharpUnconditionalLSI.sharpSUNLSIConst N) ∧
    (∃ f : SUN N → ℝ, ZegarlinskiDobrushinLSI.IsSUNC1 N f ∧
      0 < ChromaticDecimationTwoScaleLSI4D.sunFiberVariance N
            (ChromaticDecimationTwoScaleLSI4D.singleLinkFiberMeasure N β 0) f ∧
      ∫ U : SUN N, ZegarlinskiDobrushinLSI.sunGammaIntrinsic N f U
          ∂(ChromaticDecimationTwoScaleLSI4D.singleLinkFiberMeasure N β 0) ≤
        ((N : ℝ) * ((N : ℝ) ^ 2 - 1)) *
          ChromaticDecimationTwoScaleLSI4D.sunFiberVariance N
            (ChromaticDecimationTwoScaleLSI4D.singleLinkFiberMeasure N β 0) f)) ∧
  -- (b) Frustrated 6-staple double-well barrier `ΔE ≥ 3/10` separating `U_+ ≠ U_-` for ALL `N ≥ 3`
  (∀ (N : ℕ) (hN : 3 ≤ N),
    let E : SUN N → ℝ := fun U =>
      (Matrix.trace (ChromaticDecimationTwoScaleLSI4D.frustratedStapleMat N hN * star U.1)).re
    (∀ U : SUN N, ChromaticDecimationTwoScaleLSI4D.frustratedSepFn N hN U = 0 →
      E U + (3 / 10 : ℝ) ≤ E (ChromaticDecimationTwoScaleLSI4D.frustratedGenSUN N hN)) ∧
    (∃ U_plus U_minus : SUN N,
      U_plus ≠ U_minus ∧
      (∀ U : SUN N, E U ≤ E U_plus) ∧
      (∀ U : SUN N, E U ≤ E U_minus) ∧
      0 < ChromaticDecimationTwoScaleLSI4D.frustratedSepFn N hN U_plus ∧
      ChromaticDecimationTwoScaleLSI4D.frustratedSepFn N hN U_minus < 0 ∧
      (∀ U : SUN N, ChromaticDecimationTwoScaleLSI4D.frustratedSepFn N hN U = 0 →
        E U + (3 / 10 : ℝ) ≤ E U_plus))) ∧
  -- (c) Exponential collapse of BOTH fiber Poincaré and fiber LSI constants `≤ C_N exp(-(3/20) β / N)`
  (∀ (N : ℕ) (hN : 3 ≤ N),
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ (β : ℝ), 0 ≤ β →
      let μ := ChromaticDecimationTwoScaleLSI4D.singleLinkFiberMeasure N β
        (ChromaticDecimationTwoScaleLSI4D.frustratedStapleMat N hN)
      ∃ h : SUN N → ℝ, ZegarlinskiDobrushinLSI.IsSUNC1 N h ∧
        0 < ChromaticDecimationTwoScaleLSI4D.sunFiberVariance N μ h ∧
        0 < TwoScaleConditionalLSIStep.relEntropy μ (fun U => (h U) ^ 2) ∧
        ∫ U : SUN N, ZegarlinskiDobrushinLSI.sunGammaIntrinsic N h U ∂μ ≤
          (C_N * Real.exp (-(3 / 20 : ℝ) * β / (N : ℝ))) *
            ChromaticDecimationTwoScaleLSI4D.sunFiberVariance N μ h ∧
        2 * ∫ U : SUN N, ZegarlinskiDobrushinLSI.sunGammaIntrinsic N h U ∂μ ≤
          (C_N * Real.exp (-(3 / 20 : ℝ) * β / (N : ℝ))) *
            TwoScaleConditionalLSIStep.relEntropy μ (fun U => (h U) ^ 2))

/--
1. **Source Ticket & Module**: `YM-W1504` —
   `YangMillsMassGap.Research.ChromaticDecimationTwoScaleLSI4D`
   (`singular_staple_haar_collapse`, `frustrated_double_well_barrier_allN`,
   `frustrated_fiber_poincare_lsi_exp_collapse`).
2. **Concrete Mathlib Grounding**: Concrete single-link Gibbs probability measures
   `singleLinkFiberMeasure N β M` on `Matrix.specialUnitaryGroup (Fin N) ℂ` weighted against
   `SUNHaar.sunHaarMeasure N`, with intrinsic `su(N)` gradient squared `sunGammaIntrinsic N` and
   explicit odd/even `N ≥ 3` 6-staple witnesses `frustratedStapleMat N hN`.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Single-link
   conditioned fiber (independent of box volume `|Λ|`); holds for all `β ≥ 0` and all `N ≥ 2`
   (singular collapse) and all `N ≥ 3` (double-well barrier and exponential collapse as `β → ∞`,
   with `N`-dependent prefactor `C_N > 0` and decay exponent `-(3/20) β / N`).
-/
theorem sun_frustrated_double_well_exp_collapse :
    Stmt_SUNFrustratedDoubleWellExpCollapse :=
  ⟨fun _ hN β => ChromaticDecimationTwoScaleLSI4D.singular_staple_haar_collapse hN β,
   fun _ hN => ChromaticDecimationTwoScaleLSI4D.frustrated_double_well_barrier_allN hN,
   fun _ hN => ChromaticDecimationTwoScaleLSI4D.frustrated_fiber_poincare_lsi_exp_collapse hN⟩

end CompactFiberDichotomy

/-- Master bundle statement for Part 1 (Sections I & II). -/
def Stmt_CrownJewelsPart1 : Prop :=
  OrthantCornerHessianSharpening.Stmt_OrthantCornerBakryEmerySharpening ∧
  UniversalSingleScalePiFluxCeiling.Stmt_UniversalSingleScalePiFluxCeilingN2Div32 ∧
  TemporalAxialDobrushin4D.Stmt_TemporalAxialDobrushin4D ∧
  TemporalAxialBakryEmeryBreak.Stmt_TemporalAxialBakryEmeryN2Div37 ∧
  SingleScaleBaseline.Stmt_SingleScaleBaseline ∧
  CompactFiberDichotomy.Stmt_SU2WellConditionedPoincareVsLSIDichotomy ∧
  CompactFiberDichotomy.Stmt_SUNFrustratedDoubleWellExpCollapse

/-- Verified Part 1 proof bundle (Sections I & II). -/
theorem crown_jewels_part1 : Stmt_CrownJewelsPart1 :=
  ⟨SingleScaleObstructions.single_scale_hessian_sharpening_37_17,
   SingleScaleObstructions.universal_single_scale_piflux_ceiling_32,
   SingleScaleObstructions.temporal_axial_dobrushin_2x_widening,
   SingleScaleObstructions.temporal_axial_be_break,
   SingleScaleObstructions.frozen_single_scale_baseline,
   CompactFiberDichotomy.su2_well_conditioned_poincare_vs_lsi_dichotomy,
   CompactFiberDichotomy.sun_frustrated_double_well_exp_collapse⟩

end YangMillsMassGap.PaperCrownJewels
