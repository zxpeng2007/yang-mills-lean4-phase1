import YangMillsMassGap.Research.CrownJewelsPart1_SingleScaleAndFibers
import YangMillsMassGap.Research.CrownJewelsPart2_TwoScale4D
import YangMillsMassGap.Research.CrownJewelsPart3_RGTrichotomy

/-!
# `[Infrastructure]` Flagship Verification Manifest — `YangMillsMassGap.PaperCrownJewels`

Self-contained, reviewer-facing verification entrypoint consolidating and re-exporting the 12
kernel-checked crown-jewel theorems of the Phase 1 multiscale 4D `SU(N)` lattice Yang–Mills
formalization arc, with zero new mathematical claims and strictly standard Lean 4 kernel
foundations (`propext`, `Classical.choice`, `Quot.sound`).

To allow fast, modular `CheckLemma.lean` kernel replay under 120 seconds per sub-manifest while
also exposing a single unified entrypoint, the manifest is factored into three fast-replaying
sub-manifests re-exported verbatim here:
1. `YangMillsMassGap.Research.CrownJewelsPart1_SingleScaleAndFibers` (Sections I & II)
2. `YangMillsMassGap.Research.CrownJewelsPart2_TwoScale4D` (Section III)
3. `YangMillsMassGap.Research.CrownJewelsPart3_RGTrichotomy` (Section IV)

## Complete Index of Re-Exported Crown-Jewel Theorems

### Section I — `SingleScaleObstructions` (Frozen Single-Scale Baseline)
1. `SingleScaleObstructions.single_scale_hessian_sharpening_37_17` (`YM-W818`, `OrthantCornerHessianSharpening`)
2. `SingleScaleObstructions.universal_single_scale_piflux_ceiling_32` (`YM-W820`, `UniversalSingleScalePiFluxCeiling`)
3. `SingleScaleObstructions.temporal_axial_dobrushin_2x_widening` (`YM-W1020`, `TemporalAxialDobrushin4D`)
4. `SingleScaleObstructions.temporal_axial_be_break` (`YM-W819`, `TemporalAxialBakryEmeryBreak`)
5. `SingleScaleObstructions.frozen_single_scale_baseline` (`YM-W1501`, `SingleScaleBaseline`)

### Section II — `CompactFiberDichotomy` (Single-Link Compact-Group Fiber Analysis)
6. `CompactFiberDichotomy.su2_well_conditioned_poincare_vs_lsi_dichotomy` (`YM-W1504`, `ChromaticDecimationTwoScaleLSI4D`)
7. `CompactFiberDichotomy.sun_frustrated_double_well_exp_collapse` (`YM-W1504`, `ChromaticDecimationTwoScaleLSI4D`)

### Section III — `Multiscale4DFunctionalInequalities` (4D Two-Scale Architecture & HS Bridges)
8. `Multiscale4DFunctionalInequalities.fourD_chromatic_8color_exact_disintegration` (`YM-W1504`, `ChromaticDecimationTwoScaleLSI4D`)
9. `Multiscale4DFunctionalInequalities.two_scale_conditional_lsi_and_peierls_bridge` (`YM-W1503` + `YM-W1504`)
10. `Multiscale4DFunctionalInequalities.two_scale_poincare_helffer_sjostrand_4D_bridge` (`YM-W1505` + `YM-W806` + `YM-W807`)

### Section IV — `SuperFilterAndRGTrichotomy` (Super-Filters, `a → 2a` Trichotomy & Concrete Witnesses)
11. `SuperFilterAndRGTrichotomy.dual_superfilter_coarse_marginal_isolation` (`YM-W1504` + `YM-W1407`)
12. `SuperFilterAndRGTrichotomy.scale_doubling_coarse_stiffness_trichotomy` (`YM-W1506`, `CoarseStiffnessTrichotomyRG`)
13. `SuperFilterAndRGTrichotomy.crown_jewels_simultaneous_nonvacuity_witness` (Consolidated concrete witness at explicit `(N, L, β)` parameters across Sections I–IV)

## Epistemic Scope & Quarantine Guarantee
- **Quarantine**: Frozen WIP modules (`UnconditionalWilsonLSI4DFullBE`, `SUNFrustratedDoubleWellAndAxialLSI`)
  and unverified `YM-W902`–`YM-W920` stubs are strictly outside this module's transitive import closure.
- **Open Frontier (Wall 2)**: This manifest does NOT claim a continuum 4D Yang–Mills mass gap.
  Single-scale curvature hits the `β < N² / 32` ceiling (`YM-W820`), single-step two-scale Poincaré
  and LSI reduce the global gap to the coarse marginal `Π_* μ` (`YM-W1504`, `YM-W1505`), and the
  `a → 2a` stiffness trichotomy (`YM-W1506`) is a single-step perturbative one-loop calculation.
  Controlling the non-perturbative multi-step coarse marginal across the crossover `g_K² ~ O(1)`
  remains open.
-/

noncomputable section

open MeasureTheory YangMillsMassGap
open YangMillsMassGap.Research

namespace YangMillsMassGap.PaperCrownJewels

namespace SuperFilterAndRGTrichotomy

/-- Consolidated simultaneous concrete non-vacuity witness statement across Sections I–IV at
    explicit finite parameters `(N ∈ {2, 3, 4}, L = 2, β ∈ {1/24, 1/20, 1/10, 1/4, 2, 10}, κ = 30)`.
    Strictly universe-0 (`Prop`). -/
def Stmt_CrownJewelsSimultaneousNonvacuityWitness : Prop :=
  -- (I) Strong-coupling (`β = 1/20`), axial widening (`β = 1/10`), and `π`-flux ceiling (`β = 1/4, 2`) at `N = 2, L = 2`
  SingleScaleObstructions.Stmt_SingleScaleConcreteWitness ∧
  -- (II & III.1) Two-scale saddle bypass & `SU(2)` radial fiber dichotomy (`N = 2, 3, 4, L = 2, β = 10, κ = 30`)
  ((TwoScaleConditionalLSIStep.twoScaleEffLSIConst 1 10 2 2 = 10 / 21 ∧
    TwoScaleConditionalLSIStep.saddleHessQuad 10 (Real.pi, 0) (1, 0) = -9 ∧
    10 ≤ TwoScaleConditionalLSIStep.u1CellCondHessian (k := 2) 10 (fun _ => 0)
           TwoScaleConditionalLSIStep.twoPlaqOrient 0) ∧
   (30 * Real.cos (2 * Real.pi / 3) + 2 / (Real.sin (2 * Real.pi / 3)) ^ 2 < 0) ∧
   (SUNSharpUnconditionalLSI.sharpSUNLSIConst 2 = 3 / 4 ∧
    SUNSharpUnconditionalLSI.sharpSUNLSIConst 3 = 6 / 7 ∧
    SUNSharpUnconditionalLSI.sharpSUNLSIConst 4 = 15 / 14) ∧
   (∃ C3 : ℝ, 0 < C3 ∧
     let μ3 := ChromaticDecimationTwoScaleLSI4D.singleLinkFiberMeasure 3 10
       (ChromaticDecimationTwoScaleLSI4D.frustratedStapleMat 3 le_rfl)
     ∃ h : SUN 3 → ℝ, ZegarlinskiDobrushinLSI.IsSUNC1 3 h ∧
       0 < ChromaticDecimationTwoScaleLSI4D.sunFiberVariance 3 μ3 h ∧
       0 < TwoScaleConditionalLSIStep.relEntropy μ3 (fun U => (h U) ^ 2) ∧
       2 * ∫ U : SUN 3, ZegarlinskiDobrushinLSI.sunGammaIntrinsic 3 h U ∂μ3 ≤
         (C3 * Real.exp (-(3 / 20 : ℝ) * 10 / 3)) *
           TwoScaleConditionalLSIStep.relEntropy μ3 (fun U => (h U) ^ 2)) ∧
   (∃ C4 : ℝ, 0 < C4 ∧
     let μ4 := ChromaticDecimationTwoScaleLSI4D.singleLinkFiberMeasure 4 10
       (ChromaticDecimationTwoScaleLSI4D.frustratedStapleMat 4 (by omega))
     ∃ h : SUN 4 → ℝ, ZegarlinskiDobrushinLSI.IsSUNC1 4 h ∧
       0 < ChromaticDecimationTwoScaleLSI4D.sunFiberVariance 4 μ4 h ∧
       0 < TwoScaleConditionalLSIStep.relEntropy μ4 (fun U => (h U) ^ 2) ∧
       2 * ∫ U : SUN 4, ZegarlinskiDobrushinLSI.sunGammaIntrinsic 4 h U ∂μ4 ≤
         (C4 * Real.exp (-(3 / 20 : ℝ) * 10 / 4)) *
           TwoScaleConditionalLSIStep.relEntropy μ4 (fun U => (h U) ^ 2))) ∧
  -- (III.2) Two-scale Poincaré + 2×2 Schur complement + `YM-W806` gap witness (`N = 2, L = 2, β = 1/24, 10, κ = 30`)
  ((TwoScalePoincareHSBridge4D.twoScaleEffPoincareConst (1 / 10 : ℝ) (30 / 256 : ℝ) 2 (1 / 10 : ℝ) = 1 / 20 ∧
    0 < TwoScalePoincareHSBridge4D.schurMinEig 1 (30 / 256 : ℝ) (1 / 4 : ℝ) ∧
    (29 / 31 : ℝ) ≤ TwoScalePoincareHSBridge4D.schurMinEig 1 30 1) ∧
   (∀ (F : FiniteBoxConfig 2 ChromaticDecimationTwoScaleLSI4D.box22 → ℝ),
     SUNHaarPoincareTensor.IsBoxC1 2 ChromaticDecimationTwoScaleLSI4D.box22 F →
     ZegarlinskiDobrushinLSI.boxWilsonVar 2 (1 / 24) ChromaticDecimationTwoScaleLSI4D.box22 F ≤
       (1 / 4 : ℝ)⁻¹ *
         ∫ U, SUNHaarPoincareTensor.boxGamma 2 ChromaticDecimationTwoScaleLSI4D.box22 F U
           ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure 2 (1 / 24)
               ChromaticDecimationTwoScaleLSI4D.box22))) ∧
  -- (IV) Scale-doubling `a → 2a` stiffness trichotomy numerical brackets (`N = 2, 3, β = 10`, `YM-W1506`)
  (CoarseStiffnessTrichotomyRG.betaTreeDouble 5 10 = 20 ∧
   CoarseStiffnessTrichotomyRG.betaEffU1_aTo2a 10 = 10 ∧
   (9.7 : ℝ) < CoarseStiffnessTrichotomyRG.betaEffSUN_aTo2a 2 10 ∧
   CoarseStiffnessTrichotomyRG.betaEffSUN_aTo2a 2 10 < (9.8 : ℝ) ∧
   (9.4 : ℝ) < CoarseStiffnessTrichotomyRG.betaEffSUN_aTo2a 3 10 ∧
   CoarseStiffnessTrichotomyRG.betaEffSUN_aTo2a 3 10 < (9.55 : ℝ) ∧
   CoarseStiffnessTrichotomyRG.betaEffSUN_aTo2a 3 10 <
     CoarseStiffnessTrichotomyRG.betaEffSUN_aTo2a 2 10 ∧
   CoarseStiffnessTrichotomyRG.betaEffSUN_aTo2a 2 10 <
     CoarseStiffnessTrichotomyRG.betaEffU1_aTo2a 10 ∧
   CoarseStiffnessTrichotomyRG.betaEffU1_aTo2a 10 <
     CoarseStiffnessTrichotomyRG.betaTreeDouble 5 10)

/--
1. **Source Ticket & Module**: Consolidated witness across `YM-W1501` (`SingleScaleBaseline`),
   `YM-W1503` (`TwoScaleConditionalLSIStep`), `YM-W1504` (`ChromaticDecimationTwoScaleLSI4D`),
   `YM-W1505` (`TwoScalePoincareHSBridge4D`), and `YM-W1506` (`CoarseStiffnessTrichotomyRG`).
2. **Concrete Mathlib Grounding**: Simultaneously inhabits concrete `box22` (`L = 2`) open and
   periodic `V3.PerConfigV3` lattice measures, single-link `SU(N)` Haar fibers (`N = 2, 3, 4`),
   `su2RadialMeasure 30`, `saddleMeasure 10`, and explicit real RG coupling brackets at `β = 10`.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Explicit finite
   witnesses at `L = 2` (`box22`) spanning strong coupling (`β = 1/24, 1/20, 1/10`), ceiling breach
   (`β = 1/4, 2`), and weak coupling (`β = 10`, `κ = 30`) for `N ∈ {2, 3, 4}`, confirming non-vacuity
   of all hypotheses across Sections I–IV.
-/
theorem crown_jewels_simultaneous_nonvacuity_witness :
    Stmt_CrownJewelsSimultaneousNonvacuityWitness := by
  obtain ⟨⟨h1503_1, _⟩, _, _, ⟨h1503_4, _⟩, _, ⟨h1503_6, _⟩⟩ :=
    TwoScaleConditionalLSIStep.witness_N2_beta10_simultaneous
  obtain ⟨_, ⟨_, h1504_2b, _⟩, ⟨h1504_3a, _, _, _, h1504_3e, h1504_3f⟩⟩ :=
    ChromaticDecimationTwoScaleLSI4D.concrete_nonvacuity_witnesses
  obtain ⟨_, _, h1505_3, ⟨h1505_4a, _⟩⟩ :=
    TwoScalePoincareHSBridge4D.concrete_nonvacuity_witnesses_poincare_hs
  obtain ⟨h1506_1, h1506_2, _, h1506_4, h1506_5, _, h1506_7, h1506_8, h1506_9, h1506_10, h1506_11⟩ :=
    CoarseStiffnessTrichotomyRG.witness_N2_N3_beta10
  exact ⟨SingleScaleObstructions.single_scale_concrete_witness,
    ⟨⟨h1503_1, h1503_4, h1503_6⟩, h1504_2b, h1504_3a, h1504_3e, h1504_3f⟩,
    ⟨h1505_3, h1505_4a⟩,
    ⟨h1506_1, h1506_2, h1506_4, h1506_5, h1506_7, h1506_8, h1506_9, h1506_10, h1506_11⟩⟩

end SuperFilterAndRGTrichotomy

/-- Master conjunction of all four sections (Parts 1, 2, 3) plus the simultaneous concrete
    non-vacuity witness. Strictly universe-0 (`Prop`). -/
def Stmt_PaperCrownJewels : Prop :=
  Stmt_CrownJewelsPart1 ∧
  Stmt_CrownJewelsPart2 ∧
  Stmt_CrownJewelsPart3 ∧
  SuperFilterAndRGTrichotomy.Stmt_CrownJewelsSimultaneousNonvacuityWitness

/-- Flagship master theorem bundling all 12 crown-jewel theorems and their simultaneous concrete
    non-vacuity witness under a single verification target. -/
theorem paper_crown_jewels : Stmt_PaperCrownJewels :=
  ⟨crown_jewels_part1,
   crown_jewels_part2,
   crown_jewels_part3,
   SuperFilterAndRGTrichotomy.crown_jewels_simultaneous_nonvacuity_witness⟩

/-- Direct provenance-locked `CheckLemma.lean` replay entrypoints for full `PaperCrownJewels`. -/
theorem verify_part1 : Stmt_CrownJewelsPart1 := crown_jewels_part1
theorem verify_part2 : Stmt_CrownJewelsPart2 := crown_jewels_part2
theorem verify_part3 : Stmt_CrownJewelsPart3 := crown_jewels_part3

end YangMillsMassGap.PaperCrownJewels
