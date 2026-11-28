import YangMillsMassGap.Defs
import Mathlib.Data.ZMod.Basic

/-!
# YangMillsMassGap.V3Defs — Unified Battle-Tested V3 Ground-Truth Specification

This sacred trust-anchor module defines the **Unified V3 Specification** for the
4D Quantum Yang–Mills Mass Gap Problem, closing every specification exploit
discovered during the 100-Agent Campaign (`YM-M03-V2`, `YM-W505`, `YM-W511`,
`YM-W531`, `YM-W607`, `M36`–`M40` adversarial audits):

1. **Strong Continuity of Spatial Translations (`QuantumTheoryV3`)**:
   Extends `QuantumTheoryV2` with `U_space_stronglyContinuous`, ruling out
   non-measurable Hamel-basis representations and guaranteeing a self-adjoint
   3-momentum generator via Stone's theorem.
2. **Anisotropic Even Periodic 4D Torus `PerTorusV3 Λ` & Canonical Periodization**:
   `PerTorusV3 Λ = ZMod (2 * Λ.Lt) × (Fin 3 → ZMod (2 * Λ.Ls))` with exact
   periodization `liftPerConfig : PerConfigV3 N Λ → GaugeConfig N` intertwining
   lattice time shifts, spatial shifts, time reflection across `{x₀ = 0, Λ.Lt}`,
   and local `SU(N)` gauge transformations with zero boundary clamping.
3. **Box-Independent Linear `*-Vector Space` of Local Observables (No `evalObs_mul`)**:
   `LocalObs` is a `ℂ`-vector space with involution `star` and constant unit `obsOne`,
   with box-independent `evalObs k O : GaugeConfig N → ℂ` and 4D bounded physical
   support `|(l.site μ : ℝ)| * spacing k ≤ R`. Omitting pointwise `evalObs_mul`
   avoids 4D UV short-distance vacuity for smeared composite fields while retaining
   full `ℂ`-linearity of `vacProj ∘ embed` and nonlinear-decoder exclusion.
4. **Iterated Periodic Thermodynamic Limit FIRST (`lim_{Ls → ∞} lim_{Lt → ∞}` Before `k → ∞`)**:
   Eventually in `k` (skipping any finite-`β` bulk transition for `N ≥ 5`), takes
   `Lt → ∞` at fixed `(k, Ls)` first (killing free-BC echoes, pancake clocks,
   periodic two-slice thermal loops, and backward wraparound modes) and then
   `Ls → ∞` before taking the continuum limit `k → ∞`.
5. **Full Complex Off-Diagonal Spacetime Convergence**:
   Matches `infVolPairing k O₁ O₂ (n k) (m k)` directly against the continuum
   OS inner product `⟨vacProj (embed O₁), T(t) U_space(a) (vacProj (embed O₂))⟩`,
   uniquely pinning `Q.U_space` and closing `RT2-3`.
-/

noncomputable section

open scoped BigOperators ComplexOrder

namespace YangMillsMassGap.V3

open YangMillsMassGap

/-! ## 1. Hardened Quantum Theory `QuantumTheoryV3` -/

/-- Unified V3 Osterwalder–Schrader reconstructed quantum theory:
    extends `QuantumTheoryV2` with strong continuity of the 3D spatial translation
    unitary group `U_space` at `0`. -/
structure QuantumTheoryV3 extends QuantumTheoryV2 where
  U_space_stronglyContinuous : ∀ (x : H),
    Filter.Tendsto (fun a : Fin 3 → ℝ => U_space a x) (nhds 0) (nhds x)

/-- Orthogonal projection onto the vacuum complement `Ω^⊥` in `QuantumTheoryV3`. -/
def vacProjV3 (Q : QuantumTheoryV3) (φ : Q.H) : Q.H :=
  φ - (inner ℂ Q.Ω φ) • Q.Ω

/-- Complex spacetime-shifted connected Osterwalder–Schrader inner product:
    `⟨φ⊥, T(t) U_space(a) ψ⊥⟩` (conjugate-linear in `φ`, linear in `ψ`). -/
def connectedPairingSpacetime (Q : QuantumTheoryV3) (φ ψ : Q.H)
    (t : ℝ) (a : Fin 3 → ℝ) : ℂ :=
  inner ℂ (vacProjV3 Q φ) (Q.T t (Q.U_space a (vacProjV3 Q ψ)))

/-- Pure-phase spatial cluster-decomposition predicate (distinguishes pure phases
    from reducible convex mixtures without assuming a unique vacuum or a mass gap). -/
def PurePhaseV3 (Q : QuantumTheoryV3) : Prop :=
  ∀ (φ : Q.H),
    Filter.Tendsto
      (fun a : Fin 3 → ℝ => (inner ℂ (vacProjV3 Q φ) (Q.U_space a (vacProjV3 Q φ))).re)
      (Filter.cocompact (Fin 3 → ℝ))
      (nhds 0)

/-! ## 2. Spatial Shifts on `ℤ⁴` and Anisotropic Even Periodic 4D Torus `PerTorusV3` -/

/-- Shift a `ℤ⁴` lattice site spatially by `m : Fin 3 → ℤ`, preserving Euclidean time `x 0`. -/
def spaceShiftSiteV3 (m : Fin 3 → ℤ) (x : Site) : Site :=
  Fin.cases (x 0) (fun i => x i.succ + m i)

/-- Pullback of a `ℤ⁴` gauge configuration by spatial translation `m : Fin 3 → ℤ`. -/
def spaceShiftConfigV3 {N : ℕ} (m : Fin 3 → ℤ) (U : GaugeConfig N) : GaugeConfig N :=
  fun l => U ⟨spaceShiftSiteV3 m l.site, l.dir⟩

instance instNeZeroTwoLtV3 (Λ : SymmetricBox) : NeZero (2 * Λ.Lt) :=
  ⟨by have := Λ.hLt; omega⟩

instance instNeZeroTwoLsV3 (Λ : SymmetricBox) : NeZero (2 * Λ.Ls) :=
  ⟨by have := Λ.hLs; omega⟩

/-- Sites of the anisotropic even periodic 4D torus `𝕋_{2 Lt} × (𝕋_{2 Ls})³`. -/
abbrev PerTorusV3 (Λ : SymmetricBox) := ZMod (2 * Λ.Lt) × (Fin 3 → ZMod (2 * Λ.Ls))

/-- Oriented nearest-neighbor links on `PerTorusV3 Λ`. -/
abbrev PerLinkV3 (Λ : SymmetricBox) := PerTorusV3 Λ × Fin 4

/-- Positively ordered elementary plaquettes `(x, (μ, ν))` (`μ < ν`) on `PerTorusV3 Λ`. -/
abbrev PerPlaquetteV3 (Λ : SymmetricBox) :=
  PerTorusV3 Λ × { q : Fin 4 × Fin 4 // q.1 < q.2 }

/-- `SU(N)` gauge field configurations on `PerTorusV3 Λ`. -/
abbrev PerConfigV3 (N : ℕ) (Λ : SymmetricBox) := PerLinkV3 Λ → SUN N

/-- Local `SU(N)` gauge transformations on `PerTorusV3 Λ`. -/
abbrev PerGaugeTransformV3 (N : ℕ) (Λ : SymmetricBox) := PerTorusV3 Λ → SUN N

/-- Forward unit step in direction `μ : Fin 4` on `PerTorusV3 Λ`. -/
def perShiftV3 {Λ : SymmetricBox} (x : PerTorusV3 Λ) (μ : Fin 4) : PerTorusV3 Λ :=
  Fin.cases (x.1 + 1, x.2) (fun i => (x.1, fun j => x.2 j + if j = i then 1 else 0)) μ

/-- Local gauge action on `PerTorusV3 Λ`. -/
def perGaugeActV3 {N : ℕ} {Λ : SymmetricBox} (g : PerGaugeTransformV3 N Λ)
    (U : PerConfigV3 N Λ) : PerConfigV3 N Λ :=
  fun l => g l.1 * U l * (g (perShiftV3 l.1 l.2))⁻¹

/-- Elementary plaquette holonomy on `PerTorusV3 Λ`. -/
def perPlaquetteHolonomyV3 {N : ℕ} {Λ : SymmetricBox}
    (U : PerConfigV3 N Λ) (p : PerPlaquetteV3 Λ) : SUN N :=
  U (p.1, p.2.1.1) *
  U (perShiftV3 p.1 p.2.1.1, p.2.1.2) *
  (U (perShiftV3 p.1 p.2.1.2, p.2.1.1))⁻¹ *
  (U (p.1, p.2.1.2))⁻¹

/-- Wilson plaquette action density `s_p(U) = 1 - (1/N) Re Tr(U_p)` on `PerTorusV3 Λ`. -/
def perPlaquetteDensityV3 {N : ℕ} {Λ : SymmetricBox}
    (U : PerConfigV3 N Λ) (p : PerPlaquetteV3 Λ) : ℝ :=
  1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (perPlaquetteHolonomyV3 U p).1).re

/-- Total Wilson action on `PerTorusV3 Λ`. -/
def perWilsonActionV3 {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : PerConfigV3 N Λ) : ℝ :=
  β * ∑ p : PerPlaquetteV3 Λ, perPlaquetteDensityV3 U p

/-- Wilson Boltzmann weight `exp(-S_W)` on `PerTorusV3 Λ`. -/
def perWilsonWeightV3 {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : PerConfigV3 N Λ) : ℝ :=
  Real.exp (-perWilsonActionV3 β Λ U)

/-- Canonical wrapping map from `ℤ⁴` sites onto `PerTorusV3 Λ`. -/
def canonicalWrapV3 (Λ : SymmetricBox) (x : Site) : PerTorusV3 Λ :=
  ((x 0 : ZMod (2 * Λ.Lt)), fun i : Fin 3 => (x i.succ : ZMod (2 * Λ.Ls)))

/-- Canonical periodic lift of a torus configuration `U : PerConfigV3 N Λ` to `ℤ⁴`. -/
def liftPerConfigV3 {N : ℕ} {Λ : SymmetricBox} (U : PerConfigV3 N Λ) : GaugeConfig N :=
  fun l => U (canonicalWrapV3 Λ l.site, l.dir)

/-- Partition function on `PerTorusV3 Λ`. -/
def perTorusPartitionFnV3 {N : ℕ} [MeasurableSpace (SUN N)]
    (μHaar : MeasureTheory.Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox) : ℝ :=
  ∫ U : PerConfigV3 N Λ, perWilsonWeightV3 β Λ U
    ∂(MeasureTheory.Measure.pi (fun _ : PerLinkV3 Λ => μHaar))

/-- Normalized periodic-torus Wilson expectation of a `ℤ⁴` observable via `liftPerConfigV3`. -/
def perTorusExpectationV3 {N : ℕ} [MeasurableSpace (SUN N)]
    (μHaar : MeasureTheory.Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ) : ℂ :=
  ((perTorusPartitionFnV3 μHaar β Λ : ℂ))⁻¹ *
    ∫ U : PerConfigV3 N Λ,
      ((perWilsonWeightV3 β Λ U : ℂ) * F (liftPerConfigV3 U))
      ∂(MeasureTheory.Measure.pi (fun _ : PerLinkV3 Λ => μHaar))

/-- Complex Osterwalder–Schrader connected pairing on `PerTorusV3 Λ`
    (conjugate-linear in `F`, linear in `G`). -/
def perOSConnectedPairingV3 {N : ℕ} [MeasurableSpace (SUN N)]
    (μHaar : MeasureTheory.Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ) : ℂ :=
  perTorusExpectationV3 μHaar β Λ (fun U => star (F (timeReflectConfig U)) * G U) -
    star (perTorusExpectationV3 μHaar β Λ (fun U => F (timeReflectConfig U))) *
      perTorusExpectationV3 μHaar β Λ G

/-! ## 3. Unified V3 Continuum 4D `SU(N)` Yang–Mills Scaling Limit & Clay Capstones -/

/-- **Unified V3 Continuum 4D `SU(N)` Yang–Mills Scaling Limit**:
    Combines:
    - `QuantumTheoryV3` (strongly continuous `T` and `U_space`),
    - canonical bi-invariant Borel Haar probability measure on `SU(N)`,
    - universal two-loop asymptotic freedom (`γ = 51/121`),
    - a `ℂ`-linear `*-vector space` of box-independent gauge-invariant positive-time
      local observables with constant unit `obsOne` and 4D bounded physical support
      (omitting UV-divergent pointwise products),
    - iterated periodic thermodynamic limit `lim_{Ls → ∞} lim_{Lt → ∞}` taken at each
      sufficiently fine fixed scale `k` BEFORE taking `k → ∞`,
    - full complex off-diagonal spacetime Schwinger convergence tying lattice time and
      spatial shifts directly to `Q.T` and `Q.U_space`. -/
structure ContinuumYangMillsLimitV3 (N : ℕ) where
  hN : 2 ≤ N
  Q : QuantumTheoryV3
  nonTrivial : NonTrivialTheory Q.toQuantumTheory
  mSUN : MeasurableSpace (SUN N)
  hBorel : @BorelSpace (SUN N) _ mSUN
  μHaar : @MeasureTheory.Measure (SUN N) mSUN
  hProb : @MeasureTheory.IsProbabilityMeasure (SUN N) mSUN μHaar
  hLeft : @MeasureTheory.Measure.IsMulLeftInvariant (SUN N) mSUN _ μHaar
  hRight : @MeasureTheory.Measure.IsMulRightInvariant (SUN N) mSUN _ μHaar
  spacing : ℕ → ℝ
  beta : ℕ → ℝ
  spacing_pos : ∀ k, 0 < spacing k
  spacing_tendsto_zero : Filter.Tendsto spacing Filter.atTop (nhds 0)
  beta_pos : ∀ k, 0 < beta k
  beta_tendsto_infty : Filter.Tendsto beta Filter.atTop Filter.atTop
  asymptotic_freedom_twoloop : ∃ C : ℝ, ∀ᶠ k in Filter.atTop,
    |beta k
      - (2 * (N : ℝ) * betaCoeff0 N) * Real.log (1 / spacing k)
      - (2 * (N : ℝ) * betaCoeff0 N) * twoLoopExponent * Real.log (beta k)| ≤ C
  /-- `ℂ`-linear `*-vector space` of box-independent local gauge-invariant observables. -/
  LocalObs : Type
  [localObsAddCommGroup : AddCommGroup LocalObs]
  [localObsModule : Module ℂ LocalObs]
  [localObsStarAddMonoid : StarAddMonoid LocalObs]
  [localObsStarModule : StarModule ℂ LocalObs]
  obsOne : LocalObs
  evalObs : ℕ → LocalObs → GaugeConfig N → ℂ
  support : ℕ → LocalObs → Finset Link
  evalObs_add : ∀ k O₁ O₂ U, evalObs k (O₁ + O₂) U = evalObs k O₁ U + evalObs k O₂ U
  evalObs_smul : ∀ k (c : ℂ) O U, evalObs k (c • O) U = c * evalObs k O U
  evalObs_star : ∀ k O U, evalObs k (star O) U = star (evalObs k O U)
  evalObs_one : ∀ k U, evalObs k obsOne U = 1
  evalObs_gaugeInv : ∀ k O g U, evalObs k O (gaugeAct g U) = evalObs k O U
  evalObs_local : ∀ k O U V, (∀ l ∈ support k O, U l = V l) → evalObs k O U = evalObs k O V
  evalObs_continuous : ∀ k O (Λ : SymmetricBox),
    Continuous (fun U : PerConfigV3 N Λ => evalObs k O (liftPerConfigV3 U))
  support_posTime : ∀ k O l, l ∈ support k O → 0 ≤ l.site 0
  support_phys_bdd : ∀ O, ∃ R : ℝ, ∀ k, ∀ l ∈ support k O, ∀ μ : Fin 4,
    |(l.site μ : ℝ)| * spacing k ≤ R
  embed : LocalObs → Q.H
  embed_dense : DenseRange embed
  /-- Infinite-time cylinder OS connected complex pairing at fixed `(k, Ls)`. -/
  cylPairing : ℕ → ℕ → LocalObs → LocalObs → ℕ → (Fin 3 → ℤ) → ℂ
  /-- Infinite-volume OS connected complex pairing at fixed scale `k` (`lim_{Ls} lim_{Lt}`). -/
  infVolPairing : ℕ → LocalObs → LocalObs → ℕ → (Fin 3 → ℤ) → ℂ
  /-- Eventually in `k`, for every spatial torus size `Ls ≥ 1`, the `Lt → ∞` limit exists first. -/
  cylPairing_tendsto :
    ∀ᶠ k in Filter.atTop, ∀ (Ls : ℕ) (hLs : 1 ≤ Ls)
      (O₁ O₂ : LocalObs) (n : ℕ) (m : Fin 3 → ℤ),
      Filter.Tendsto
        (fun Lt : ℕ =>
          @perOSConnectedPairingV3 N mSUN μHaar (beta k)
            ⟨Ls, max 1 Lt, hLs, le_max_left 1 Lt⟩
            (evalObs k O₁)
            (fun U => evalObs k O₂ (timeShiftConfig n (spaceShiftConfigV3 m U))))
        Filter.atTop
        (nhds (cylPairing k Ls O₁ O₂ n m))
  /-- Eventually in `k`, the spatial thermodynamic limit `Ls → ∞` exists BEFORE `k → ∞`. -/
  infVolPairing_tendsto :
    ∀ᶠ k in Filter.atTop, ∀ (O₁ O₂ : LocalObs) (n : ℕ) (m : Fin 3 → ℤ),
      Filter.Tendsto
        (fun Ls : ℕ => cylPairing k Ls O₁ O₂ n m)
        Filter.atTop
        (nhds (infVolPairing k O₁ O₂ n m))
  /-- Exact complex off-diagonal spacetime Schwinger convergence as `k → ∞`. -/
  schwinger_spacetime_convergence :
    ∀ (O₁ O₂ : LocalObs) (t : ℝ), 0 ≤ t → ∀ (a : Fin 3 → ℝ)
      (n : ℕ → ℕ) (m : ℕ → (Fin 3 → ℤ)),
      Filter.Tendsto (fun k => (n k : ℝ) * spacing k) Filter.atTop (nhds t) →
      (∀ i : Fin 3, Filter.Tendsto (fun k => (m k i : ℝ) * spacing k) Filter.atTop (nhds (a i))) →
      Filter.Tendsto
        (fun k => infVolPairing k O₁ O₂ (n k) (m k))
        Filter.atTop
        (nhds (connectedPairingSpacetime Q (embed O₁) (embed O₂) t a))

attribute [instance]
  ContinuumYangMillsLimitV3.localObsAddCommGroup
  ContinuumYangMillsLimitV3.localObsModule
  ContinuumYangMillsLimitV3.localObsStarAddMonoid
  ContinuumYangMillsLimitV3.localObsStarModule

/-- **V3 Capstone Target (`YM-M01-V3`) — Unified 4D `SU(2)` Yang–Mills Mass Gap**. -/
def YangMillsMassGapSU2_V3 : Prop :=
  ∀ (L : ContinuumYangMillsLimitV3 2), ∃ Δ : ℝ, HasMassGap L.Q.toQuantumTheory Δ

/-- **V3 Capstone Target (`YM-M02-V3`) — Unified General 4D `SU(N)` Yang–Mills Mass Gap**. -/
def YangMillsMassGapSUN_V3 : Prop :=
  ∀ (N : ℕ) (L : ContinuumYangMillsLimitV3 N), ∃ Δ : ℝ, HasMassGap L.Q.toQuantumTheory Δ

/-- **V3 Red-Team / Falsification Target (`YM-M03-V3`) — Unified Gapless Counterexample**. -/
def YangMillsGaplessCounterexample_V3 : Prop :=
  ∃ (N : ℕ) (L : ContinuumYangMillsLimitV3 N), ∀ Δ : ℝ, ¬ HasMassGap L.Q.toQuantumTheory Δ

end YangMillsMassGap.V3
