import YangMillsMassGap.Defs

/-!
# Track 1: `SU(N)` Lattice Gauge Action & Holonomy Invariance

Foundational algebraic and analytic invariants of 4D `SU(N)` Wilson lattice gauge theory:
- Plaquette holonomy transforms covariantly by conjugation under local gauge transforms
- Exact local gauge invariance of the Wilson plaquette density and full Wilson action
- Pointwise bounds `0 ≤ s_p(U) ≤ 2` from unitarity of `SU(N)`
- Exact gauge invariance of rectangular `R × T` Wilson loop observables
-/

noncomputable section

open scoped BigOperators

namespace YangMillsMassGap.Programs.GaugeAction

/-- Gap YM-G01: Under a local gauge transform `g : Site → SU(N)`, the plaquette holonomy
    transforms covariantly by conjugation at the base site:
    `U_p(g · U) = g(x) U_p(U) g(x)⁻¹`. -/
def Stmt_PlaquetteCovariance : Prop :=
  ∀ {N : ℕ} (g : GaugeTransform N) (U : GaugeConfig N) (p : Plaquette),
    plaquetteHolonomy (gaugeAct g U) p =
      g p.site * plaquetteHolonomy U p * (g p.site)⁻¹

/-- Gap YM-G02: Local gauge invariance of the Wilson plaquette action density:
    `s_p(g · U) = s_p(U)` for every local gauge transformation `g`. -/
def Stmt_PlaquetteDensityInvariant : Prop :=
  ∀ {N : ℕ} (g : GaugeTransform N) (U : GaugeConfig N) (p : Plaquette),
    wilsonPlaquetteDensity (gaugeAct g U) p = wilsonPlaquetteDensity U p

/-- Gap YM-G03: Local gauge invariance of the total Wilson action on any finite lattice `Λ`. -/
def Stmt_WilsonActionInvariant : Prop :=
  ∀ {N : ℕ} (β : ℝ) (Λ : Finset Plaquette) (g : GaugeTransform N) (U : GaugeConfig N),
    wilsonAction β Λ (gaugeAct g U) = wilsonAction β Λ U

/-- Gap YM-G04: Trace bound on `SU(N)`: for every `A ∈ SU(N)` (`N ≥ 1`),
    `|Re Tr(A)| ≤ N`, implying `0 ≤ s_p(U) ≤ 2` (bounded, non-negative Wilson action). -/
def Stmt_WilsonDensityBounds : Prop :=
  ∀ {N : ℕ}, 1 ≤ N → ∀ (U : GaugeConfig N) (p : Plaquette),
    0 ≤ wilsonPlaquetteDensity U p ∧ wilsonPlaquetteDensity U p ≤ 2

/-- Gap YM-G05: Exact local gauge invariance of arbitrary `R × T` rectangular Wilson loops. -/
def Stmt_WilsonLoopInvariant : Prop :=
  ∀ {N : ℕ} (g : GaugeTransform N) (U : GaugeConfig N) (x : Site) (μ : Fin 4) (R T : ℕ),
    rectangularWilsonLoop (gaugeAct g U) x μ R T = rectangularWilsonLoop U x μ R T

end YangMillsMassGap.Programs.GaugeAction
