import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Matrix

/-!
# YangMillsMassGap.Defs — Sacred Ground-Truth Specification

This module defines the canonical, immutable Lean 4 formalization of the
**4D Quantum Yang–Mills Mass Gap Problem** (the remaining unsolved half of
the Jaffe–Witten Clay Mathematics Institute Millennium Prize Problem as of
November 2026).

## Mathematical Framing
Following Osterwalder–Schrader (OS) Euclidean quantum field theory and Wilson's
4D lattice gauge formulation:
1. Gauge group `G = SU(N)` (`N ≥ 2`), realized as `Matrix.specialUnitaryGroup (Fin N) ℂ`.
2. 4D Euclidean hypercubic lattice `ℤ⁴`, oriented links, plaquette holonomies `U_p`,
   and Wilson plaquette action density `s_p(U) = 1 - (1/N) Re Tr(U_p)`.
3. A continuum 4D quantum Yang–Mills theory is an Osterwalder–Schrader reconstructed
   Hilbert-space contraction semigroup `(H, Ω, T(t) = e^{-tH})` with unique or
   candidate vacuum `Ω` and non-trivial excitation sector (`dim H > 1`).
4. **Mass Gap (`HasMassGap`)**: `∃ Δ > 0` such that for all `t ≥ 0` and every vector
   `ψ ⊥ Ω`, `‖T(t) ψ‖ ≤ exp(-Δ t) ‖ψ‖` — equivalent by spectral theory to
   `Spec(H) ⊆ {0} ∪ [Δ, ∞)` with a unique vacuum.

## Immutability Rule (pequalnp-style Trust Anchor)
Contributor agents and external PRs MUST NEVER modify this file.
Every lemma proved by the swarm is verified by the Lean 4 kernel directly
against these definitions using only `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

open scoped BigOperators ComplexOrder

namespace YangMillsMassGap

/-! ## 1. Compact Simple Gauge Group `SU(N)` and 4D Lattice Geometry -/

/-- The special unitary group `SU(N)` for `N`-dimensional color space. -/
abbrev SUN (N : ℕ) := Matrix.specialUnitaryGroup (Fin N) ℂ

/-- A lattice site in 4D Euclidean spacetime `ℤ⁴` (axis `0` is Euclidean time). -/
abbrev Site := Fin 4 → ℤ

/-- Unit lattice step vector `e_μ` in direction `μ ∈ {0, 1, 2, 3}`. -/
def unitStep (μ : Fin 4) : Site :=
  fun ν => if ν = μ then 1 else 0

/-- Shift a lattice site `x` by `+e_μ`. -/
def shiftSite (x : Site) (μ : Fin 4) : Site :=
  fun ν => x ν + unitStep μ ν

/-- Euclidean time reflection `θ(x₀, x₁, x₂, x₃) = (-x₀, x₁, x₂, x₃)`. -/
def timeReflectSite (x : Site) : Site :=
  fun μ => if μ = 0 then -(x 0) else x μ

/-- An oriented nearest-neighbor lattice link `(x, μ)` from `x` to `x + e_μ`. -/
structure Link where
  site : Site
  dir : Fin 4
  deriving DecidableEq

/-- An oriented elementary plaquette `(x, μ, ν)` with `μ ≠ ν`. -/
structure Plaquette where
  site : Site
  dir1 : Fin 4
  dir2 : Fin 4
  h_ne : dir1 ≠ dir2
  deriving DecidableEq

/-- A 4D lattice gauge field configuration assigning an `SU(N)` element to every link. -/
abbrev GaugeConfig (N : ℕ) := Link → SUN N

/-- A local gauge transformation assigning `g(x) ∈ SU(N)` to every site `x ∈ ℤ⁴`. -/
abbrev GaugeTransform (N : ℕ) := Site → SUN N

/-- Local gauge action `(g · U)_{x, μ} = g(x) U_{x, μ} g(x + e_μ)⁻¹`. -/
def gaugeAct {N : ℕ} (g : GaugeTransform N) (U : GaugeConfig N) : GaugeConfig N :=
  fun l => g l.site * U l * (g (shiftSite l.site l.dir))⁻¹

/-- Elementary plaquette holonomy `U_p = U_{x,μ} U_{x+e_μ,ν} U_{x+e_ν,μ}⁻¹ U_{x,ν}⁻¹`. -/
def plaquetteHolonomy {N : ℕ} (U : GaugeConfig N) (p : Plaquette) : SUN N :=
  U ⟨p.site, p.dir1⟩ *
  U ⟨shiftSite p.site p.dir1, p.dir2⟩ *
  (U ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ *
  (U ⟨p.site, p.dir2⟩)⁻¹

/-- Wilson plaquette action density `s_p(U) = 1 - (1 / N) Re Tr(U_p)`. -/
def wilsonPlaquetteDensity {N : ℕ} (U : GaugeConfig N) (p : Plaquette) : ℝ :=
  1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteHolonomy U p).1).re

/-- Total Wilson action on a finite set `Λ` of plaquettes at inverse coupling `β = 2N / g₀²`. -/
def wilsonAction {N : ℕ} (β : ℝ) (Λ : Finset Plaquette) (U : GaugeConfig N) : ℝ :=
  β * ∑ p ∈ Λ, wilsonPlaquetteDensity U p

/-- Rectangular `R × T` Wilson loop holonomy in the `(dir_space, 0)` plane starting at `x`. -/
def walkPositive {N : ℕ} (U : GaugeConfig N) (x : Site) (μ : Fin 4) : ℕ → SUN N
  | 0 => 1
  | k + 1 => walkPositive U x μ k * U ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩

/-- Gauge-invariant `R × T` rectangular Wilson loop trace observable `W(R, T)(U)`. -/
def rectangularWilsonLoop {N : ℕ} (U : GaugeConfig N) (x : Site) (μ : Fin 4) (R T : ℕ) : ℂ :=
  let xR : Site := fun ν => x ν + (R : ℤ) * unitStep μ ν
  let xT : Site := fun ν => x ν + (T : ℤ) * unitStep 0 ν
  let hol :=
    walkPositive U x μ R *
    walkPositive U xR 0 T *
    (walkPositive U xT μ R)⁻¹ *
    (walkPositive U x 0 T)⁻¹
  Matrix.trace hol.1

/-! ## 2. Osterwalder–Schrader Reconstructed Quantum Theory & Mass Gap -/

/-- An Osterwalder–Schrader reconstructed Euclidean Quantum Field Theory
    with physical Hilbert space `H`, normalized vacuum `Ω`, and Euclidean
    time-translation contraction semigroup `T(t) = exp(-t H)` (`t ≥ 0`). -/
structure QuantumTheory where
  H : Type*
  [normedGroup : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  Ω : H
  norm_Ω : ‖Ω‖ = 1
  T : ℝ → (H →L[ℂ] H)
  T_zero : T 0 = ContinuousLinearMap.id ℂ H
  T_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)
  T_vacuum : ∀ {t : ℝ}, 0 ≤ t → T t Ω = Ω
  T_selfAdjoint : ∀ {t : ℝ}, 0 ≤ t → ∀ (x y : H), inner ℂ (T t x) y = inner ℂ x (T t y)
  T_pos : ∀ {t : ℝ}, 0 ≤ t → ∀ (x : H), 0 ≤ (inner ℂ x (T t x)).re
  T_contraction : ∀ {t : ℝ}, 0 ≤ t → ∀ (x : H), ‖T t x‖ ≤ ‖x‖

attribute [instance] QuantumTheory.normedGroup QuantumTheory.innerSpace QuantumTheory.complete

/-- Non-triviality condition (`dim H > 1`): rules out the trivial 1D vacuum-only Hilbert space. -/
def NonTrivialTheory (Q : QuantumTheory) : Prop :=
  ∃ ψ : Q.H, inner ℂ Q.Ω ψ = 0 ∧ ψ ≠ 0

/-- Connected Euclidean 2-point correlation function
    `S₂ᶜ(φ, t) = ⟨φ, T(t) φ⟩ - |⟨Ω, φ⟩|²`. -/
def connectedTwoPoint (Q : QuantumTheory) (φ : Q.H) (t : ℝ) : ℝ :=
  (inner ℂ φ (Q.T t φ)).re - ‖inner ℂ Q.Ω φ‖ ^ 2

/-- **The Spectral Mass Gap Property (`HasMassGap`)**:
    There exists `Δ > 0` such that on the orthogonal complement of the vacuum `Ω`,
    the Euclidean transfer semigroup contracts exponentially at rate `≥ Δ`:
    `∀ t ≥ 0, ∀ ψ ⊥ Ω, ‖T(t) ψ‖ ≤ exp(-Δ t) ‖ψ‖`.
    By the spectral theorem for positive self-adjoint semigroups `T(t) = e^{-tH}`,
    this is equivalent to `Spec(H) ⊆ {0} ∪ [Δ, ∞)` with a unique vacuum `Ω`. -/
def HasMassGap (Q : QuantumTheory) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ (t : ℝ), 0 ≤ t → ∀ (ψ : Q.H), inner ℂ Q.Ω ψ = 0 →
    ‖Q.T t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖

/-- **Exponential Clustering Property**:
    Connected Euclidean two-point correlations decay uniformly as `e^{-m t}`. -/
def HasExponentialClustering (Q : QuantumTheory) (m : ℝ) : Prop :=
  0 < m ∧ ∀ (φ : Q.H) (t : ℝ), 0 ≤ t →
    |connectedTwoPoint Q φ t| ≤ Real.exp (-m * t) * ‖φ‖ ^ 2

/-! ## 3. Continuum 4D `SU(N)` Yang–Mills Scaling Limit & Clay Mass Gap Targets -/

/-- One-loop universal asymptotic-freedom coefficient `b₀(N) = 11 N / (24 π²)`
    for pure 4D `SU(N)` Yang–Mills theory. -/
def betaCoeff0 (N : ℕ) : ℝ :=
  (11 * (N : ℝ)) / (24 * Real.pi ^ 2)

/-- Specification of a continuum 4D `SU(N)` Yang–Mills scaling limit:
    a family of lattice scales `(a_k, β_k)` with `a_k → 0⁺`, `β_k → ∞` along the
    asymptotic-freedom trajectory, equipped with finite-lattice mass gaps `m_lat(k)`
    and OS transfer semigroups converging to the continuum theory `Q`. -/
structure ContinuumYangMillsLimit (N : ℕ) where
  hN : 2 ≤ N
  Q : QuantumTheory
  nonTrivial : NonTrivialTheory Q
  spacing : ℕ → ℝ
  beta : ℕ → ℝ
  spacing_pos : ∀ k, 0 < spacing k
  spacing_tendsto_zero : Filter.Tendsto spacing Filter.atTop (nhds 0)
  beta_tendsto_infty : Filter.Tendsto beta Filter.atTop Filter.atTop
  /-- Asymptotic-freedom scaling consistency: `β_k - 2 N b₀(N) log(1 / a_k)` stays bounded. -/
  asymptotic_freedom : ∃ C : ℝ, ∀ k,
    |beta k - (2 * (N : ℝ) * betaCoeff0 N) * Real.log (1 / spacing k)| ≤ C
  /-- Lattice mass gap (in lattice units) at step `k` bounding the finite-spacing transfer matrix. -/
  latticeMassGap : ℕ → ℝ
  latticeMassGap_nonneg : ∀ k, 0 ≤ latticeMassGap k
  /-- Semigroup continuum bound: every continuum orthogonal excitation obeys the liminf
      of the physical lattice contraction rates `m_lat(k) / a_k`. -/
  continuum_contraction : ∀ (Δ : ℝ),
    (∀ᶠ k in Filter.atTop, Δ * spacing k ≤ latticeMassGap k) →
    ∀ (t : ℝ), 0 ≤ t → ∀ (ψ : Q.H), inner ℂ Q.Ω ψ = 0 →
      ‖Q.T t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖

/-!
## Official Unsolved Capstone Targets — Yang–Mills Mass Gap (Clay Millennium Problem)

As of November 2026, existence of 4D continuum Yang–Mills theory has been established,
but proving `Δ > 0` (the Mass Gap) remains completely UNSOLVED.
-/

/-- **Capstone Target (M01) — 4D `SU(2)` Yang–Mills Mass Gap**:
    Every continuum 4D `SU(2)` Yang–Mills scaling limit possesses a strictly positive mass gap `Δ > 0`. -/
def YangMillsMassGapSU2 : Prop :=
  ∀ (L : ContinuumYangMillsLimit 2), ∃ Δ : ℝ, HasMassGap L.Q Δ

/-- **Capstone Target (M02) — General 4D `SU(N)` Yang–Mills Mass Gap**:
    For every `N ≥ 2`, every continuum 4D `SU(N)` Yang–Mills scaling limit possesses
    a strictly positive mass gap `Δ > 0`. -/
def YangMillsMassGapSUN : Prop :=
  ∀ (N : ℕ) (L : ContinuumYangMillsLimit N), ∃ Δ : ℝ, HasMassGap L.Q Δ

/-- **Red-Team / Falsification Target (M03) — Gapless Continuum Counterexample**:
    Existence of a non-trivial 4D `SU(N)` continuum Yang–Mills limit with zero mass gap. -/
def YangMillsGaplessCounterexample : Prop :=
  ∃ (N : ℕ) (L : ContinuumYangMillsLimit N), ∀ Δ : ℝ, ¬ HasMassGap L.Q Δ

/-!
## 4. V2 Hardened Ground-Truth Specification (Non-Vacuous Haar & Two-Loop Scaling)

Closes all Red-Team V1 specification loopholes (`agents/reports/redteam_audit.md` F1–F4,
`agents/reports/grok_redteam_wave1.md` RT-1..RT-4) while preserving V1 declarations for
backward compatibility with previously kernel-verified lemmas:
1. Concrete 4D symmetric boxes `SymmetricBox` closed under `timeReflectSite`, with
   canonical finite-volume `SU(N)` Haar-measure Wilson expectations `boxWilsonExpectation`,
   exact connected covariance `boxWilsonCovariance`, and Osterwalder–Schrader connected
   two-point function `wilsonOSConnectedTwoPoint` using `timeReflectConfig`.
2. `QuantumTheoryV2` adding strong continuity at `t = 0⁺` (ruling out the discontinuous
   infinite-mass projection semigroup `T(t) = P_Ω`) and the spatial translation group.
3. `ContinuumYangMillsLimitV2` with universal two-loop asymptotic freedom (`γ = 51/121`),
   finite-support positive-time continuous gauge-invariant local observables, dense embedding
   `DenseRange embed`, and direct convergence of `wilsonOSConnectedTwoPoint` under genuine
   lattice time shift `timeShiftConfig` (removing the V1 `continuum_contraction` and
   free `latticeMassGap` loopholes).
-/

/-- Shift a lattice site `x` forward in Euclidean time by `n` steps:
    `x ↦ (x₀ + n, x₁, x₂, x₃)`. -/
def timeShiftSite (n : ℕ) (x : Site) : Site :=
  fun μ => if μ = 0 then x 0 + (n : ℤ) else x μ

/-- Shift an elementary plaquette forward in Euclidean time by `n` steps. -/
def timeShiftPlaquette (n : ℕ) (p : Plaquette) : Plaquette :=
  ⟨timeShiftSite n p.site, p.dir1, p.dir2, p.h_ne⟩

/-- Pullback of a 4D gauge configuration by forward Euclidean time translation `n`:
    `(τ_n U)_{x, μ} = U_{(x₀ + n, x₁, x₂, x₃), μ}`. -/
def timeShiftConfig {N : ℕ} (n : ℕ) (U : GaugeConfig N) : GaugeConfig N :=
  fun l => U ⟨timeShiftSite n l.site, l.dir⟩

/-- Osterwalder–Schrader Euclidean time reflection `θ` acting on gauge link variables:
    spatial links (`μ ≠ 0`) map to `(θ x, μ)` while temporal links (`μ = 0`) reverse
    orientation to `(θ(x + e₀), 0)⁻¹`. -/
def timeReflectConfig {N : ℕ} (U : GaugeConfig N) : GaugeConfig N :=
  fun l =>
    if l.dir = 0 then (U ⟨timeReflectSite (shiftSite l.site 0), 0⟩)⁻¹
    else U ⟨timeReflectSite l.site, l.dir⟩

/-- Finite time-reflection-symmetric 4D hypercubic lattice box `[-Lt, Lt] × [-Ls, Ls]³`. -/
structure SymmetricBox where
  Ls : ℕ
  Lt : ℕ
  hLs : 1 ≤ Ls
  hLt : 1 ≤ Lt

/-- All sites in `[-Lt, Lt] × [-Ls, Ls]³` (axis `0` is Euclidean time). -/
def SymmetricBox.boxSites (Λ : SymmetricBox) : Finset Site :=
  Fintype.piFinset fun μ : Fin 4 =>
    if μ = 0 then Finset.Icc (-(Λ.Lt : ℤ)) (Λ.Lt : ℤ)
    else Finset.Icc (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ)

/-- All oriented nearest-neighbor links with both endpoints inside `Λ.boxSites`. -/
def SymmetricBox.boxLinks (Λ : SymmetricBox) : Finset Link :=
  ((Λ.boxSites ×ˢ (Finset.univ : Finset (Fin 4))).image fun p => Link.mk p.1 p.2).filter
    fun l => shiftSite l.site l.dir ∈ Λ.boxSites

/-- All positively ordered elementary plaquettes `(x, μ, ν)` (`μ < ν`) whose four corners
    lie inside `Λ.boxSites` (free boundary conditions preserving `timeReflectConfig`). -/
def SymmetricBox.boxPlaquettes (Λ : SymmetricBox) : Finset Plaquette :=
  ((Λ.boxSites ×ˢ (Finset.univ : Finset { q : Fin 4 × Fin 4 // q.1 < q.2 })).image fun s =>
      Plaquette.mk s.1 s.2.1.1 s.2.1.2 (ne_of_lt s.2.2)).filter
    fun p =>
      shiftSite p.site p.dir1 ∈ Λ.boxSites ∧
      shiftSite p.site p.dir2 ∈ Λ.boxSites ∧
      shiftSite (shiftSite p.site p.dir1) p.dir2 ∈ Λ.boxSites

/-- Predicate that the rectangular `R × T` Wilson loop (and its minimal spanning surface)
    starting at `x` in spatial direction `μ ≠ 0` and time direction `0` lies inside `Λ`. -/
def SymmetricBox.rectInBox (Λ : SymmetricBox) (x : Site) (μ : Fin 4) (R T : ℕ) : Prop :=
  μ ≠ 0 ∧
  ∀ (r t : ℕ), r ≤ R → t ≤ T →
    (fun ν => x ν + (r : ℤ) * unitStep μ ν + (t : ℤ) * unitStep 0 ν) ∈ Λ.boxSites

/-- Finite-volume `SU(N)` gauge field configurations on the link set `Λ.boxLinks`. -/
abbrev FiniteBoxConfig (N : ℕ) (Λ : SymmetricBox) := (l : Λ.boxLinks) → SUN N

/-- Extend a finite-box configuration to `ℤ⁴` by setting links outside `Λ.boxLinks` to `1`. -/
def extendBoxConfig {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ) : GaugeConfig N :=
  fun l => if hl : l ∈ Λ.boxLinks then U ⟨l, hl⟩ else 1

/-- Finite-volume Wilson Boltzmann weight `exp(-S_W(β, Λ; U))`. -/
def boxWilsonWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) : ℝ :=
  Real.exp (-wilsonAction β Λ.boxPlaquettes (extendBoxConfig U))

/-- Finite-volume 4D `SU(N)` Wilson partition function `Z_{Λ, β} = ∫ exp(-S_W) dμ_Haar^{|E_Λ|}`. -/
def boxWilsonPartitionFn {N : ℕ} [MeasurableSpace (SUN N)]
    (μHaar : MeasureTheory.Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox) : ℝ :=
  ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U
    ∂(MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => μHaar))

/-- Normalized finite-volume 4D `SU(N)` Wilson Gibbs expectation `E_{Λ, β}[F]`. -/
def boxWilsonExpectation {N : ℕ} [MeasurableSpace (SUN N)]
    (μHaar : MeasureTheory.Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ) : ℂ :=
  ((boxWilsonPartitionFn μHaar β Λ : ℂ))⁻¹ *
    ∫ U : FiniteBoxConfig N Λ,
      ((boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U))
      ∂(MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => μHaar))

/-- Connected finite-volume Wilson Gibbs covariance
    `Cov_{Λ, β}(F, G) = E_{Λ, β}[conj(F) · G] - conj(E_{Λ, β}[F]) · E_{Λ, β}[G]`. -/
def boxWilsonCovariance {N : ℕ} [MeasurableSpace (SUN N)]
    (μHaar : MeasureTheory.Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ) : ℂ :=
  boxWilsonExpectation μHaar β Λ (fun U => star (F U) * G U) -
    star (boxWilsonExpectation μHaar β Λ F) * boxWilsonExpectation μHaar β Λ G

/-- Osterwalder–Schrader connected two-point expectation on box `Λ` at coupling `β`:
    `S₂ᶜ_{Λ, β}(F, G) = Re(E_{Λ, β}[conj(F(θ U)) · G(U)] - conj(E_{Λ, β}[F(θ U)]) · E_{Λ, β}[G(U)])`. -/
def wilsonOSConnectedTwoPoint {N : ℕ} [MeasurableSpace (SUN N)]
    (μHaar : MeasureTheory.Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ) : ℝ :=
  (boxWilsonExpectation μHaar β Λ
      (fun U => star (F (timeReflectConfig U)) * G U) -
    star (boxWilsonExpectation μHaar β Λ (fun U => F (timeReflectConfig U))) *
      boxWilsonExpectation μHaar β Λ G).re

/-- Hardened Osterwalder–Schrader reconstructed quantum theory (`QuantumTheoryV2`):
    extends `QuantumTheory.{0}` with strong continuity at `t = 0⁺` (ruling out the
    discontinuous infinite-mass semigroup `T(t) = P_Ω`) and the spatial translation
    unitary group `U_space(a)` commuting with `T(t)`. -/
structure QuantumTheoryV2 extends QuantumTheory.{0} where
  T_stronglyContinuous : ∀ (x : H),
    Filter.Tendsto (fun t => T t x) (nhdsWithin 0 (Set.Ici 0)) (nhds x)
  U_space : (Fin 3 → ℝ) → (H →L[ℂ] H)
  U_space_zero : U_space 0 = ContinuousLinearMap.id ℂ H
  U_space_add : ∀ a b, U_space (a + b) = (U_space a).comp (U_space b)
  U_space_isometry : ∀ a x, ‖U_space a x‖ = ‖x‖
  U_space_vacuum : ∀ a, U_space a Ω = Ω
  U_space_comm_T : ∀ a {t : ℝ}, 0 ≤ t → (U_space a).comp (T t) = (T t).comp (U_space a)

/-- Universal pure 4D `SU(N)` Yang–Mills two-loop asymptotic-freedom exponent
    `γ = β₁ / (2 β₀²) = (34/3) / (2 · (11/3)²) = 51 / 121` (independent of `N`). -/
def twoLoopExponent : ℝ := (51 : ℝ) / 121

/-- **V2 Non-Vacuous Continuum 4D `SU(N)` Yang–Mills Scaling Limit**:
    ties `(Q, spacing, beta, box)` directly to the canonical bi-invariant Borel Haar
    measure on `SU(N)`, finite-volume Wilson expectations `wilsonOSConnectedTwoPoint`,
    genuine lattice time translations `timeShiftConfig`, and universal two-loop
    asymptotic freedom (`a_k ≍ β_k^{51/121} exp(-β_k / (2 N b₀(N)))`). -/
structure ContinuumYangMillsLimitV2 (N : ℕ) where
  hN : 2 ≤ N
  Q : QuantumTheoryV2
  nonTrivial : NonTrivialTheory Q.toQuantumTheory
  mSUN : MeasurableSpace (SUN N)
  hBorel : @BorelSpace (SUN N) _ mSUN
  μHaar : @MeasureTheory.Measure (SUN N) mSUN
  hProb : @MeasureTheory.IsProbabilityMeasure (SUN N) mSUN μHaar
  hLeft : @MeasureTheory.Measure.IsMulLeftInvariant (SUN N) mSUN _ μHaar
  hRight : @MeasureTheory.Measure.IsMulRightInvariant (SUN N) mSUN _ μHaar
  spacing : ℕ → ℝ
  beta : ℕ → ℝ
  box : ℕ → SymmetricBox
  spacing_pos : ∀ k, 0 < spacing k
  spacing_tendsto_zero : Filter.Tendsto spacing Filter.atTop (nhds 0)
  beta_pos : ∀ k, 0 < beta k
  beta_tendsto_infty : Filter.Tendsto beta Filter.atTop Filter.atTop
  phys_vol_space_tendsto_infty :
    Filter.Tendsto (fun k => ((box k).Ls : ℝ) * spacing k) Filter.atTop Filter.atTop
  phys_vol_time_tendsto_infty :
    Filter.Tendsto (fun k => ((box k).Lt : ℝ) * spacing k) Filter.atTop Filter.atTop
  /-- Universal two-loop asymptotic-freedom scaling trajectory:
      `a_k ≍ β_k^{51/121} · exp(-β_k / (2 N b₀(N)))`. -/
  asymptotic_freedom_twoloop : ∃ C : ℝ, ∀ᶠ k in Filter.atTop,
    |beta k
      - (2 * (N : ℝ) * betaCoeff0 N) * Real.log (1 / spacing k)
      - (2 * (N : ℝ) * betaCoeff0 N) * twoLoopExponent * Real.log (beta k)| ≤ C
  /-- Algebra of smeared positive-time local gauge-invariant lattice observables. -/
  LocalObs : Type
  evalObs : ℕ → LocalObs → GaugeConfig N → ℂ
  support : ℕ → LocalObs → Finset Link
  evalObs_gaugeInv : ∀ k O g U, evalObs k O (gaugeAct g U) = evalObs k O U
  evalObs_local : ∀ k O U V, (∀ l ∈ support k O, U l = V l) → evalObs k O U = evalObs k O V
  evalObs_continuous : ∀ k O,
    Continuous (fun U : FiniteBoxConfig N (box k) => evalObs k O (extendBoxConfig U))
  support_posTime : ∀ k O l, l ∈ support k O → 0 ≤ l.site 0
  support_time_bdd : ∀ O, ∃ R : ℝ, ∀ k, ∀ l ∈ support k O, (l.site 0 : ℝ) * spacing k ≤ R
  embed : LocalObs → Q.H
  embed_dense : DenseRange embed
  /-- Exact convergence of finite-volume OS Wilson connected two-point expectations
      under genuine lattice time shift `timeShiftConfig (n k)` to `connectedTwoPoint`. -/
  schwinger_twoPoint_convergence :
    ∀ (O : LocalObs) (t : ℝ), 0 ≤ t → ∀ (n : ℕ → ℕ),
      Filter.Tendsto (fun k => (n k : ℝ) * spacing k) Filter.atTop (nhds t) →
      Filter.Tendsto
        (fun k =>
          @wilsonOSConnectedTwoPoint N mSUN μHaar (beta k) (box k)
            (evalObs k O) (fun U => evalObs k O (timeShiftConfig (n k) U)))
        Filter.atTop
        (nhds (connectedTwoPoint Q.toQuantumTheory (embed O) t))

/-- **V2 Capstone Target (M01-V2) — Non-Vacuous 4D `SU(2)` Yang–Mills Mass Gap**. -/
def YangMillsMassGapSU2_V2 : Prop :=
  ∀ (L : ContinuumYangMillsLimitV2 2), ∃ Δ : ℝ, HasMassGap L.Q.toQuantumTheory Δ

/-- **V2 Capstone Target (M02-V2) — Non-Vacuous General 4D `SU(N)` Yang–Mills Mass Gap**. -/
def YangMillsMassGapSUN_V2 : Prop :=
  ∀ (N : ℕ) (L : ContinuumYangMillsLimitV2 N), ∃ Δ : ℝ, HasMassGap L.Q.toQuantumTheory Δ

/-- **V2 Red-Team / Falsification Target (M03-V2) — Non-Vacuous Gapless Counterexample**. -/
def YangMillsGaplessCounterexample_V2 : Prop :=
  ∃ (N : ℕ) (L : ContinuumYangMillsLimitV2 N), ∀ Δ : ℝ, ¬ HasMassGap L.Q.toQuantumTheory Δ

end YangMillsMassGap
