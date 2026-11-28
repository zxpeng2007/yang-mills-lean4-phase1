import YangMillsMassGap.Research.TwoScaleConditionalLSIStep
import YangMillsMassGap.Research.ChromaticDecimationTwoScaleLSI4D
import YangMillsMassGap.Research.TwoScalePoincareHSBridge4D
import YangMillsMassGap.Research.UnconditionalHelfferSjostrand4D
import YangMillsMassGap.Research.UnconditionalPerTorusV3HSDecay

/-!
# `[Infrastructure]` Paper Crown Jewels — Part 2: Multiscale 4D Functional Inequalities

Reviewer-facing sub-manifest (Part 2 of 3) consolidating Section III
(`Multiscale4DFunctionalInequalities`) of `YangMillsMassGap.PaperCrownJewels` with zero new
mathematical claims and strictly standard Lean kernel foundations (`propext`, `Classical.choice`,
`Quot.sound`).

Re-exports:
- `fourD_chromatic_8color_exact_disintegration` (`YM-W1504`): site-checkerboard counterexample,
  8-color plaquette-disjoint link partition, exact conditional product factorization of
  `boxWilsonMeasure N β Λ`, and zero-loss `(|Λ|, N)`-uniform product fiber LSI tensorization.
- `two_scale_conditional_lsi_and_peierls_bridge` (`YM-W1503` + `YM-W1504`): abstract two-scale
  conditional LSI decomposition + `π`-flux saddle bypass, exact 4D chromatic two-scale global LSI
  on `boxWilsonMeasure N β Λ`, and Peierls small-field/large-field expectation splitting.
- `two_scale_poincare_helffer_sjostrand_4D_bridge` (`YM-W1505` + `YM-W806` + `YM-W807`): two-scale
  conditional Poincaré decomposition + 2×2 block Helffer–Sjöstrand Schur complement + unconditional
  4D `SymmetricBox` and sacred periodic `V3.PerTorusV3` Helffer–Sjöstrand decay and piecewise BBD
  Polchinski LSI.

All frozen WIP modules (`YM-W812`, `YM-W1403`) and unverified `YM-W902`–`YM-W920` stubs are
excluded from this module's transitive import closure.
-/

noncomputable section

open MeasureTheory YangMillsMassGap
open YangMillsMassGap.Research

namespace YangMillsMassGap.PaperCrownJewels

/-! ## Section III — `Multiscale4DFunctionalInequalities` -/

namespace Multiscale4DFunctionalInequalities

/-- Statement of `fourD_chromatic_8color_exact_disintegration` (strictly universe-0 `Prop`). -/
def Stmt_FourDChromatic8ColorExactDisintegration : Prop :=
  -- (a) Site-parity checkerboard fails plaquette-disjointness on every `SymmetricBox Λ`
  (∀ (Λ : SymmetricBox) (b : Bool), ∃ p, ∃ _ : p ∈ Λ.boxPlaquettes, ∃ l₁ l₂ : Λ.boxLinks,
    l₁ ≠ l₂ ∧
    l₁ ∈ ChromaticDecimationTwoScaleLSI4D.siteParityLinks Λ b ∧
    l₂ ∈ ChromaticDecimationTwoScaleLSI4D.siteParityLinks Λ b ∧
    MultiLinkLoopEq.plaquetteTouchesLink p l₁.1 ∧ MultiLinkLoopEq.plaquetteTouchesLink p l₂.1) ∧
  -- (b) Exact 8-color (`Fin 4 × Bool`) plaquette-disjoint partition of `Λ.boxLinks`
  (Fintype.card (Fin 4 × Bool) = 8 ∧
    ∀ (Λ : SymmetricBox) (c : Fin 4 × Bool) (p : Plaquette), p ∈ Λ.boxPlaquettes →
      ((ChromaticDecimationTwoScaleLSI4D.fluctLinks Λ c).filter
        (fun e => MultiLinkLoopEq.plaquetteTouchesLink p e.1)).card ≤ 1 ∧
      (Finset.univ : Finset (Fin 4 × Bool)).biUnion
        (ChromaticDecimationTwoScaleLSI4D.fluctLinks Λ) = Finset.univ) ∧
  -- (c) Exact conditional product factorization of `boxWilsonMeasure N β Λ`
  (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (c : Fin 4 × Bool) (g : FiniteBoxConfig N Λ → ℝ),
    Continuous g →
    ∫ U, g U ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) =
      ∫ U_c, (∫ U_f, g (ChromaticDecimationTwoScaleLSI4D.mergeChromaticConfig U_c U_f)
        ∂(ChromaticDecimationTwoScaleLSI4D.chromaticFluctKernel N β Λ c U_c))
        ∂(ChromaticDecimationTwoScaleLSI4D.chromaticCoarseMarginal N β Λ c)) ∧
  -- (d) Zero-loss `(|Λ|, N)`-uniform product fiber LSI tensorization on `chromaticFluctKernel`
  (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (c : Fin 4 × Bool)
    (U_c : ChromaticDecimationTwoScaleLSI4D.CoarseConfig N Λ c) (γ_fluct : ℝ),
    0 < γ_fluct →
    (∀ e : ChromaticDecimationTwoScaleLSI4D.FluctLink Λ c,
      ChromaticDecimationTwoScaleLSI4D.SatisfiesSingleLinkFiberLSI N
        (ChromaticDecimationTwoScaleLSI4D.singleLinkFiberMeasure N β
          (ChromaticDecimationTwoScaleLSI4D.coarseStapleSum N Λ c U_c e)) γ_fluct) →
    ChromaticDecimationTwoScaleLSI4D.SatisfiesProdFiberLSI N
      (ChromaticDecimationTwoScaleLSI4D.chromaticFluctKernel N β Λ c U_c) γ_fluct)

/--
1. **Source Ticket & Module**: `YM-W1504` —
   `YangMillsMassGap.Research.ChromaticDecimationTwoScaleLSI4D`
   (`siteCheckerboard_not_plaquette_disjoint`, `fluctLinks_plaquette_disjoint`,
   `boxWilsonMeasure_chromatic_product_factorization`, `chromaticFluctKernel_prod_lsi`).
2. **Concrete Mathlib Grounding**: Concrete Mathlib probability measure
   `ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ` on `FiniteBoxConfig N Λ` over
   `Matrix.specialUnitaryGroup (Fin N) ℂ`, measurable splitting equivalence
   `chromaticSplitEquiv N Λ c`, and product Haar kernel `chromaticFluctKernel N β Λ c U_c`.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Open finite 4D boxes
   `Λ : SymmetricBox` (free boundary conditions); valid for ALL real couplings `β : ℝ`, ALL `N : ℕ`,
   and ALL `Λ : SymmetricBox`, with zero volume degradation in the product fiber LSI tensorization.
-/
theorem fourD_chromatic_8color_exact_disintegration :
    Stmt_FourDChromatic8ColorExactDisintegration := by
  have h1504 := ChromaticDecimationTwoScaleLSI4D.chromatic_decimation_two_scale_lsi_4d
  exact ⟨h1504.1.1, ⟨h1504.1.2.1, h1504.1.2.2.1⟩, h1504.1.2.2.2,
    fun _ β Λ c U_c _ hγf hfib =>
      ChromaticDecimationTwoScaleLSI4D.chromaticFluctKernel_prod_lsi β Λ c U_c hγf hfib⟩

/-- Statement of `two_scale_conditional_lsi_and_peierls_bridge` (strictly universe-0 `Prop`). -/
def Stmt_TwoScaleConditionalLSIAndPeierlsBridge : Prop :=
  -- (a) Track A two-scale conditional LSI step & `π`-flux saddle bypass (`YM-W1503`)
  TwoScaleConditionalLSIStep.Stmt_TwoScaleConditionalLSIStep ∧
  -- (b) Global 4D `boxWilsonMeasure N β Λ` LSI from fiber LSI + coarse-marginal LSI hypothesis (`YM-W1504`)
  (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (c : Fin 4 × Bool)
    (γ_coarse γ_fluct C_X C_Y : ℝ),
    0 < γ_coarse → 0 < γ_fluct → 0 < C_X → 0 ≤ C_Y →
    ∀ (Γ_X_coarse : (ChromaticDecimationTwoScaleLSI4D.CoarseConfig N Λ c → ℝ) →
        ChromaticDecimationTwoScaleLSI4D.CoarseConfig N Λ c → ℝ)
      (f : FiniteBoxConfig N Λ → ℝ),
      SUNHaarPoincareTensor.IsBoxC1 N Λ f →
      (∀ (U_c : ChromaticDecimationTwoScaleLSI4D.CoarseConfig N Λ c)
        (e : ChromaticDecimationTwoScaleLSI4D.FluctLink Λ c),
        ChromaticDecimationTwoScaleLSI4D.SatisfiesSingleLinkFiberLSI N
          (ChromaticDecimationTwoScaleLSI4D.singleLinkFiberMeasure N β
            (ChromaticDecimationTwoScaleLSI4D.coarseStapleSum N Λ c U_c e)) γ_fluct) →
      (TwoScaleConditionalLSIStep.relEntropy
          (ChromaticDecimationTwoScaleLSI4D.chromaticCoarseMarginal N β Λ c)
          (fun U_c => (Real.sqrt (∫ U_f, (f (ChromaticDecimationTwoScaleLSI4D.mergeChromaticConfig U_c U_f)) ^ 2
            ∂(ChromaticDecimationTwoScaleLSI4D.chromaticFluctKernel N β Λ c U_c))) ^ 2) ≤
        (2 / γ_coarse) *
          ∫ U_c, Γ_X_coarse (fun Z => Real.sqrt (∫ U_f, (f (ChromaticDecimationTwoScaleLSI4D.mergeChromaticConfig Z U_f)) ^ 2
            ∂(ChromaticDecimationTwoScaleLSI4D.chromaticFluctKernel N β Λ c Z))) U_c
            ∂(ChromaticDecimationTwoScaleLSI4D.chromaticCoarseMarginal N β Λ c)) →
      Integrable
        (fun U_c => Γ_X_coarse (fun Z => Real.sqrt (∫ U_f, (f (ChromaticDecimationTwoScaleLSI4D.mergeChromaticConfig Z U_f)) ^ 2
          ∂(ChromaticDecimationTwoScaleLSI4D.chromaticFluctKernel N β Λ c Z))) U_c)
        (ChromaticDecimationTwoScaleLSI4D.chromaticCoarseMarginal N β Λ c) →
      (∀ U_c : ChromaticDecimationTwoScaleLSI4D.CoarseConfig N Λ c,
        Γ_X_coarse (fun Z => Real.sqrt (∫ U_f, (f (ChromaticDecimationTwoScaleLSI4D.mergeChromaticConfig Z U_f)) ^ 2
          ∂(ChromaticDecimationTwoScaleLSI4D.chromaticFluctKernel N β Λ c Z))) U_c ≤
        C_X * (∫ U_f, ChromaticDecimationTwoScaleLSI4D.chromaticCoarseGamma N Λ c f
          (ChromaticDecimationTwoScaleLSI4D.mergeChromaticConfig U_c U_f)
          ∂(ChromaticDecimationTwoScaleLSI4D.chromaticFluctKernel N β Λ c U_c)) +
        C_Y * (∫ U_f, ChromaticDecimationTwoScaleLSI4D.chromaticFluctGamma N Λ c f
          (ChromaticDecimationTwoScaleLSI4D.mergeChromaticConfig U_c U_f)
          ∂(ChromaticDecimationTwoScaleLSI4D.chromaticFluctKernel N β Λ c U_c))) →
      TwoScaleConditionalLSIStep.relEntropy (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ)
        (fun U => (f U) ^ 2) ≤
      (2 / TwoScaleConditionalLSIStep.twoScaleEffLSIConst γ_coarse γ_fluct C_X C_Y) *
        ∫ U, SUNHaarPoincareTensor.boxGamma N Λ f U
          ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ)) ∧
  -- (c) Peierls small-field / large-field expectation splitting on `boxWilsonMeasure N β Λ` (`YM-W1504`)
  (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (c : Fin 4 × Bool)
    (S_sf : Set (ChromaticDecimationTwoScaleLSI4D.CoarseConfig N Λ c)),
    MeasurableSet S_sf →
    ∀ (g : FiniteBoxConfig N Λ → ℝ), Continuous g → ∀ (M : ℝ), (∀ U, |g U| ≤ M) →
    let E_cond : ChromaticDecimationTwoScaleLSI4D.CoarseConfig N Λ c → ℝ := fun U_c =>
      ∫ U_f, g (ChromaticDecimationTwoScaleLSI4D.mergeChromaticConfig U_c U_f)
        ∂(ChromaticDecimationTwoScaleLSI4D.chromaticFluctKernel N β Λ c U_c)
    (∫ U, g U ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) =
      (∫ U_c in S_sf, E_cond U_c ∂(ChromaticDecimationTwoScaleLSI4D.chromaticCoarseMarginal N β Λ c)) +
      (∫ U_c in S_sfᶜ, E_cond U_c ∂(ChromaticDecimationTwoScaleLSI4D.chromaticCoarseMarginal N β Λ c))) ∧
    |∫ U_c in S_sfᶜ, E_cond U_c ∂(ChromaticDecimationTwoScaleLSI4D.chromaticCoarseMarginal N β Λ c)| ≤
      M * (ChromaticDecimationTwoScaleLSI4D.chromaticCoarseMarginal N β Λ c S_sfᶜ).toReal)

/--
1. **Source Ticket & Module**: `YM-W1503` — `YangMillsMassGap.Research.TwoScaleConditionalLSIStep`
   (`two_scale_conditional_lsi_step`) + `YM-W1504` —
   `YangMillsMassGap.Research.ChromaticDecimationTwoScaleLSI4D`
   (`chromatic_two_scale_global_lsi_of_coarse_hypothesis`, `peierls_small_field_splitting`).
2. **Concrete Mathlib Grounding**: Concrete `ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ`,
   `chromaticCoarseMarginal N β Λ c`, `chromaticFluctKernel N β Λ c`, `SUNHaarPoincareTensor.boxGamma`,
   and `TwoScaleConditionalLSIStep.relEntropy`, plus the explicit 2D Gaussian/cosine `π`-flux saddle
   measure `saddleMeasure β` on `ℝ × ℝ`.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Open finite 4D boxes
   `Λ : SymmetricBox` (free BC); exact conditional reduction holds for ALL `β : ℝ`, `N : ℕ`, `Λ`;
   the global LSI constant `twoScaleEffLSIConst γ_coarse γ_fluct C_X C_Y` is uniform in `|Λ|` if
   and only if `γ_coarse`, `γ_fluct`, and `(C_X, C_Y)` are uniform in `|Λ|` (closing the coarse
   marginal `γ_coarse` across `g_K² ~ O(1)` remains an open frontier).
-/
theorem two_scale_conditional_lsi_and_peierls_bridge :
    Stmt_TwoScaleConditionalLSIAndPeierlsBridge :=
  ⟨TwoScaleConditionalLSIStep.two_scale_conditional_lsi_step,
   fun _ β Λ c _ _ _ _ hγc hγf hCX hCY Γ_X_coarse f hf hfib hLSI_c hint hgrad =>
     ChromaticDecimationTwoScaleLSI4D.chromatic_two_scale_global_lsi_of_coarse_hypothesis
       β Λ c hγc hγf hCX hCY Γ_X_coarse f hf hfib hLSI_c hint hgrad,
   fun _ β Λ c S_sf hS g hg _ hM =>
     ChromaticDecimationTwoScaleLSI4D.peierls_small_field_splitting β Λ c S_sf hS g hg hM⟩

/-- Statement of `two_scale_poincare_helffer_sjostrand_4D_bridge` (strictly universe-0 `Prop`). -/
def Stmt_TwoScalePoincareHelfferSjostrand4DBridge : Prop :=
  TwoScalePoincareHSBridge4D.Stmt_TwoScalePoincareHSBridge4D ∧
  UnconditionalHelfferSjostrand4D.Stmt_UnconditionalHelfferSjostrandDecay4D ∧
  UnconditionalPerTorusV3HSDecay.Stmt_UnconditionalPerTorusV3HSAndPiecewiseBBD

/--
1. **Source Ticket & Module**: `YM-W1505` — `YangMillsMassGap.Research.TwoScalePoincareHSBridge4D`
   (`two_scale_poincare_hs_bridge_4d`) + `YM-W806` —
   `YangMillsMassGap.Research.UnconditionalHelfferSjostrand4D`
   (`unconditional_helffer_sjostrand_decay_4d`) + `YM-W807` —
   `YangMillsMassGap.Research.UnconditionalPerTorusV3HSDecay`
   (`unconditional_perTorusV3_hs_and_piecewise_bbd`).
2. **Concrete Mathlib Grounding**: Concrete 4D Wilson measures on both open `SymmetricBox Λ`
   (`boxWilsonMeasure N β Λ`, `Defs.wilsonOSConnectedTwoPoint`) and sacred periodic 4-tori
   `V3.PerTorusV3 Λ` (`perWilsonMeasureV3 N β Λ`, `V3.perOSConnectedPairingV3`), polynomial
   Langevin core density, Galerkin Witten-Laplacian 1-form coercivity, 2×2 block Schur complement
   on `EuclideanSpace ℝ`, and piecewise-continuous BBD Polchinski LSI (`S : Finset ℝ`).
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Covers BOTH open
   `SymmetricBox Λ` (free BC) and sacred periodic `V3.PerTorusV3 Λ` (including iterated
   thermodynamic limit `lim_{Ls → ∞} lim_{Lt → ∞}`). Chromatic Law of Total Variance, zero-loss
   product fiber Poincaré tensorization, and polynomial Langevin core density hold for ALL `β ≥ 0`
   and all `(Λ, N ≥ 2)`; unconditional weighted Helffer–Sjöstrand decay and OS two-point exponential
   decay hold uniformly in `|Λ|` on the strong-coupling regime `0 ≤ β < N² / 48` (with large-`β`
   two-scale Poincaré conditional on the coarse marginal `lam_coarse > 0`).
-/
theorem two_scale_poincare_helffer_sjostrand_4D_bridge :
    Stmt_TwoScalePoincareHelfferSjostrand4DBridge :=
  ⟨TwoScalePoincareHSBridge4D.two_scale_poincare_hs_bridge_4d,
   UnconditionalHelfferSjostrand4D.unconditional_helffer_sjostrand_decay_4d,
   UnconditionalPerTorusV3HSDecay.unconditional_perTorusV3_hs_and_piecewise_bbd⟩

end Multiscale4DFunctionalInequalities

/-- Master bundle statement for Part 2 (Section III). -/
def Stmt_CrownJewelsPart2 : Prop :=
  Multiscale4DFunctionalInequalities.Stmt_FourDChromatic8ColorExactDisintegration ∧
  Multiscale4DFunctionalInequalities.Stmt_TwoScaleConditionalLSIAndPeierlsBridge ∧
  Multiscale4DFunctionalInequalities.Stmt_TwoScalePoincareHelfferSjostrand4DBridge

/-- Verified Part 2 proof bundle (Section III). -/
theorem crown_jewels_part2 : Stmt_CrownJewelsPart2 :=
  ⟨Multiscale4DFunctionalInequalities.fourD_chromatic_8color_exact_disintegration,
   Multiscale4DFunctionalInequalities.two_scale_conditional_lsi_and_peierls_bridge,
   Multiscale4DFunctionalInequalities.two_scale_poincare_helffer_sjostrand_4D_bridge⟩

/-- Direct provenance-locked `CheckLemma.lean` replay entrypoint for Part 2 against `YM-W1505`. -/
theorem verify_part2_against_W1505 :
    TwoScalePoincareHSBridge4D.Stmt_TwoScalePoincareHSBridge4D :=
  TwoScalePoincareHSBridge4D.two_scale_poincare_hs_bridge_4d

end YangMillsMassGap.PaperCrownJewels
