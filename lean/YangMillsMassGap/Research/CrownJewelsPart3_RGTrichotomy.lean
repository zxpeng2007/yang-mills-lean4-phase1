import YangMillsMassGap.Research.ChromaticDecimationTwoScaleLSI4D
import YangMillsMassGap.Research.FiveDimSUNCoulombSuperFilter
import YangMillsMassGap.Research.CoarseStiffnessTrichotomyRG

/-!
# `[Infrastructure]` Paper Crown Jewels — Part 3: Super-Filters & Scale-Doubling RG Trichotomy

Reviewer-facing sub-manifest (Part 3 of 3) consolidating Section IV (`SuperFilterAndRGTrichotomy`)
of `YangMillsMassGap.PaperCrownJewels` with zero new mathematical claims and strictly standard Lean
kernel foundations (`propext`, `Classical.choice`, `Quot.sound`).

Re-exports:
- `dual_superfilter_coarse_marginal_isolation` (`YM-W1504` + `YM-W1407`): proves that both 5D
  `SU(N)` (10-color plaquette-disjoint decimation + gapless Coulomb witness `YM-W1407`) and 4D
  abelian `U(1)` (8-color decimation + linear-in-`β` small-field curvature) pass the single-step
  fluctuation-fiber filter identically, isolating genuine 4D non-abelian confinement strictly to
  the coarse marginal `Π_* μ`.
- `scale_doubling_coarse_stiffness_trichotomy` (`YM-W1506`): proves the exact `a → 2a`
  scale-doubling coarse effective stiffness trichotomy separating 5D `SU(N)` (`2β`, UV-divergent /
  IR-free), 4D abelian `U(1)` (`β`, exact marginal fixed line with zero one-loop drift), and 4D
  non-abelian `SU(N)` (`N ≥ 2`, strictly negative one-loop stiffness shift
  `Δβ_1loop = -(11 N² / (12 π²)) log 2 < -N² / 20 < 0` from non-zero `su(N)` commutators and
  12:1 paramagnetic dominance).

All frozen WIP modules (`YM-W812`, `YM-W1403`) and unverified `YM-W902`–`YM-W920` stubs are
excluded from this module's transitive import closure.
-/

noncomputable section

open YangMillsMassGap
open YangMillsMassGap.Research

namespace YangMillsMassGap.PaperCrownJewels

/-! ## Section IV — `SuperFilterAndRGTrichotomy` -/

namespace SuperFilterAndRGTrichotomy

/-- Statement of `dual_superfilter_coarse_marginal_isolation` (strictly universe-0 `Prop`). -/
def Stmt_DualSuperfilterCoarseMarginalIsolation : Prop :=
  -- (a) 5D SU(N) 10-color plaquette-disjointness + gapless Coulomb witness
  ((Fintype.card (Fin 5 × Bool) = 10 ∧
      (∀ (p : FiveDimSUNCoulombSuperFilter.Plaquette5)
        (l₁ l₂ : FiveDimSUNCoulombSuperFilter.Link5),
        l₁ ∈ FiveDimSUNCoulombSuperFilter.plaquetteBoundaryLinks5 p →
        l₂ ∈ FiveDimSUNCoulombSuperFilter.plaquetteBoundaryLinks5 p →
        ChromaticDecimationTwoScaleLSI4D.linkColor5D l₁ =
          ChromaticDecimationTwoScaleLSI4D.linkColor5D l₂ → l₁ = l₂) ∧
      (∀ (N : ℕ), 2 ≤ N →
        ∃ (Q : QuantumTheory.{0}) (_φ_F _φ_F2 : Q.H),
          NonTrivialTheory Q ∧
          (∀ Δ : ℝ, ¬ HasMassGap Q Δ) ∧
          (∀ m : ℝ, ¬ HasExponentialClustering Q m))) ∧
    -- (b) 4D U(1) 8-color plaquette-disjointness + linear-β small-field fluctuation curvature (`k = 6`)
    (Fintype.card (Fin 4 × Bool) = 8 ∧
      (∀ (p : Plaquette) (l₁ l₂ : Link),
        MultiLinkLoopEq.plaquetteTouchesLink p l₁ → MultiLinkLoopEq.plaquetteTouchesLink p l₂ →
        ChromaticDecimationTwoScaleLSI4D.linkColor4D l₁ =
          ChromaticDecimationTwoScaleLSI4D.linkColor4D l₂ → l₁ = l₂) ∧
      (∀ (β : ℝ), 0 ≤ β → ∀ (α : Fin 6 → ℝ) (σ : Fin 6 → Bool) (θ : ℝ),
        (∀ j : Fin 6, (1 / 2 : ℝ) ≤ Real.cos ((if σ j then θ else -θ) + α j)) →
        3 * β ≤ 0 + TwoScaleConditionalLSIStep.u1CellCondHessian β α σ θ)) ∧
    -- (c) Strict bottleneck: `twoScaleEffLSIConst γ_coarse γ_fluct C_X C_Y ≤ γ_coarse / C_X`
    (∀ γ_coarse γ_fluct C_X C_Y : ℝ,
      0 < γ_coarse → 0 < γ_fluct → 0 < C_X → 0 ≤ C_Y →
      0 < TwoScaleConditionalLSIStep.twoScaleEffLSIConst γ_coarse γ_fluct C_X C_Y ∧
      TwoScaleConditionalLSIStep.twoScaleEffLSIConst γ_coarse γ_fluct C_X C_Y ≤ γ_coarse / C_X)) ∧
  -- (d) Full 5D SU(N) Coulomb super-filter suite (`YM-W1407`)
  FiveDimSUNCoulombSuperFilter.Stmt_FiveDimSUNCoulombSuperFilter

/--
1. **Source Ticket & Module**: `YM-W1504` —
   `YangMillsMassGap.Research.ChromaticDecimationTwoScaleLSI4D`
   (`dual_superfilter_coarse_marginal_isolation`) + `YM-W1407` —
   `YangMillsMassGap.Research.FiveDimSUNCoulombSuperFilter`
   (`five_dim_sun_coulomb_super_filter`).
2. **Concrete Mathlib Grounding**: 5D lattice `SymmetricBox5` Wilson gauge theory on
   `Matrix.specialUnitaryGroup (Fin N) ℂ` (5D reflection positivity, strong-coupling area law,
   `π`-flux ceiling, explicit `QuantumTheory.{0}` gapless Coulomb witness with algebraic `t⁻⁵`/`t⁻¹⁰`
   two-point decay), 4D `Fin 4 × Bool` and 5D `Fin 5 × Bool` link colorings, and `U(1)` cell Hessian.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Open finite boxes
   `SymmetricBox` (4D) and `SymmetricBox5` (5D) plus continuum `QuantumTheory.{0}` witness; holds
   for ALL `N ≥ 2` and ALL `β ≥ 0` (with 5D strong-coupling area law in `YM-W1407` in the Dobrushin
   window and 5D gapless Coulomb witness in the weak-coupling deconfined phase).
-/
theorem dual_superfilter_coarse_marginal_isolation :
    Stmt_DualSuperfilterCoarseMarginalIsolation :=
  ⟨ChromaticDecimationTwoScaleLSI4D.dual_superfilter_coarse_marginal_isolation,
   FiveDimSUNCoulombSuperFilter.five_dim_sun_coulomb_super_filter⟩

/--
1. **Source Ticket & Module**: `YM-W1506` —
   `YangMillsMassGap.Research.CoarseStiffnessTrichotomyRG`
   (`coarse_stiffness_trichotomy_rg`).
2. **Concrete Mathlib Grounding**: Concrete `2^d`-cell block-plaquette quadratic action and
   nonlinear `SU(N)` `2 × 2` Wilson holonomy matching (`expSU` on `Matrix.specialUnitaryGroup`),
   4D `U(1)` periodic torus fluctuation quadratic form & shift-invariant `S¹` Haar integral,
   explicit Pauli commutator `[T₁, T₂] = T₃ ≠ 0` in `su(N)`, `YM-W916` 12:1 paramagnetic/diamagnetic
   one-loop coefficient `b₀(N) = 11 N / (48 π²)`, and `YM-W1407` 5D gapless Coulomb witness.
3. **Boundary Conditions, Coupling Regime, and `(|\Lambda|, N)`-Uniformity**: Periodic 4D torus
   `T_M^4` (`M ≥ 3`) for the abelian Bochner–Weitzenböck decoupling and single `2^d` coarse-graining
   cell for the `a → 2a` scale-doubling map; tree-level dimensional filter holds for ALL `β > 0`
   and `d ∈ {2, 3, 4, 5}`; one-loop stiffness shift `Δβ_1loop^{SU(N)}(a → 2a) < -N² / 20 < 0` is a
   single-step perturbative weak-coupling (`β ≫ N²`) small-field calculation (uniform in `N ≥ 2` as
   `Θ(N²)`, while non-perturbative multi-step RG flow across `g_K² ~ O(1)` remains open).
-/
theorem scale_doubling_coarse_stiffness_trichotomy :
    CoarseStiffnessTrichotomyRG.Stmt_CoarseStiffnessTrichotomyRG :=
  CoarseStiffnessTrichotomyRG.coarse_stiffness_trichotomy_rg

end SuperFilterAndRGTrichotomy

/-- Master bundle statement for Part 3 (Section IV). -/
def Stmt_CrownJewelsPart3 : Prop :=
  SuperFilterAndRGTrichotomy.Stmt_DualSuperfilterCoarseMarginalIsolation ∧
  CoarseStiffnessTrichotomyRG.Stmt_CoarseStiffnessTrichotomyRG

/-- Verified Part 3 proof bundle (Section IV). -/
theorem crown_jewels_part3 : Stmt_CrownJewelsPart3 :=
  ⟨SuperFilterAndRGTrichotomy.dual_superfilter_coarse_marginal_isolation,
   SuperFilterAndRGTrichotomy.scale_doubling_coarse_stiffness_trichotomy⟩

end YangMillsMassGap.PaperCrownJewels
