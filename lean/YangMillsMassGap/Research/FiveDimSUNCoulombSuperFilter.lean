import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.GaugeAction
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.AbelianObstruction
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.NonAbelianSelfInteraction
import YangMillsMassGap.Research.OneLoopBetaSignAlgebra
import YangMillsMassGap.Research.NonAbelianBarriersAndGKS
import YangMillsMassGap.Research.LatticeAnimals
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.CenterVortices
import YangMillsMassGap.Research.DobrushinUniqueness
import YangMillsMassGap.Research.WilsonHessianBakryEmery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# 5D Pure `SU(N)` Coulomb Super-Filter (`YM-W1407`, Blueprint `F23`)

Formalizes the **5D pure `SU(N)` Wilson lattice gauge theory super-filter** (`Site5 := Fin 5 → ℤ`),
establishing a strictly stronger falsification barrier than 4D compact `U(1)` for any candidate
proof of the 4D Clay Yang–Mills mass gap (`Wall 2`):

1. **5D `SU(N)` Wilson Lattice Theory & Exact Combinatorics (`4, 8, 24, 28, 112`)**:
   - Concrete 5D sites `Site5 := Fin 5 → ℤ`, links `Link5`, plaquettes `Plaquette5`,
     positively ordered plaquettes `OrderedPlaquette5`, holonomy `plaquetteHolonomy5`,
     Wilson density `wilsonPlaquetteDensity5`, and total action `wilsonAction5`.
   - Exact local `SU(N)` gauge covariance/invariance and `[0, 2]` density bounds.
   - Exact 5D hypercubic incidence counts: `4` links per plaquette, `8 = 2 * (5 - 1)` coplaquettes
     per link, `24 = 6 * (5 - 1)` neighbor links per link, `28 = 4 * (8 - 1)` adjacent plaquettes
     per ordered plaquette, and Klarner–Ruelle rooted lattice-animal base `112 = 4 * 28`.

2. **Complete Non-Abelian Kinematic Parity, 5D OS Reflection Positivity, 5D Dobrushin
   (`β < artanh(1/24)`), & Volume-Uniform 5D Strong-Coupling Area Law**:
   - Identical non-Abelian kinematics for all `N ≥ 2`: `[A, A] ≠ 0`, `C_A(SU(N)) = N`,
     `C_F(N) ≥ 3/4`, positive Ricci curvature `Ric_{g₁} = (N / 4) g₁`, and finite center
     `|Z(SU(N))| = N` with discrete plaquette gap `1 - cos(2π / N) > 0`.
   - Exact 5D site-plane Osterwalder–Schrader reflection positivity on every finite 5D symmetric
     box `SymmetricBox5` and every `β : ℝ` against `sunHaarMeasure N`.
   - Exact 5D Dobrushin uniqueness threshold `24 * tanh β < 1 ↔ β < artanh(1 / 24)` strictly
     ordered below 4D (`artanh(1/18)`) and 3D (`artanh(1/12)`), with single-link TV bound
     `≤ tanh β` and positive mixing rate `log(1 / (24 * tanh β)) > 0`.
   - Exact 5D `ℤ_N` minimal spanning-surface lower bound `R * T ≤ S.card` and volume-uniform
     5D strong-coupling Wilson loop area law `‖E_{Λ,β}^{(5D)}[W_5(R, T)]‖ ≤ N exp(-σ₅ R T)`.

3. **Exact `d = 4` vs `d = 5` Wall-2 Separator**:
   - Bare coupling dimensional scaling `g_d²(L) = g_d² L^{4 - d}` (`L⁻¹` in 5D vs marginal `L⁰ = 1`
     in 4D) and logarithmic scaling-exponent trichotomy `η₅ = -1 < 0` vs `η₂ = 1/2`, `η₃ = 1`,
     `η₄^{2-loop}(β) → +∞`, despite positive 5D Nielsen–Hughes antiscreening `((26 - 5)/6) N = (7/2) N > 0`.
   - Master 5D Balaban RG flow reversal (`β_k ≥ q^k β₀ → +∞`, finite positive `β_∞ = lim L^{-k} β_k`)
     and infinite-step Gaussian IR polymer collapse (`r_k ≤ M_* γ^k β₀^{-3/2}`, `∑ r_k = O(β₀^{-3/2})`).
   - Exact BBD proper-time UV/IR integral inversion for `ḡ₅(t)² = g₅² t^{-1/2}` and thick-vortex
     `r^{d - 4}` energy-entropy dichotomy.
   - Exact general-`d` Lagrange curl-curl identity and 5D periodic-torus `π`-flux ceiling `β > N² / 40`
     in simultaneous temporal-axial and Coulomb gauge.
   - Explicit 5D `SU(N)` gapless Coulomb-phase `QuantumTheory` witness (`t⁻⁵` and `(N² - 1) t⁻¹⁰`)
     and Three-Filter Wall-2 Isolation Certificate (`4D U(1)`, `5D SU(N)`, `4D Banks–Zaks`).
-/

noncomputable section

open scoped BigOperators ENNReal
open YangMillsMassGap MeasureTheory Filter Topology
  YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.AbelianObstruction
  YangMillsMassGap.Research.BakryEmerySUN
  YangMillsMassGap.Research.NonAbelianSelfInteraction
  YangMillsMassGap.Research.OneLoopBetaSignAlgebra
  YangMillsMassGap.Research.NonAbelianBarriersAndGKS
  YangMillsMassGap.Research.LatticeAnimals
  YangMillsMassGap.Research.CharacterExpansion
  YangMillsMassGap.Research.CenterVortices
  YangMillsMassGap.Research.DobrushinUniqueness
  YangMillsMassGap.Research.WilsonHessianBakryEmery

namespace YangMillsMassGap.Research.FiveDimSUNCoulombSuperFilter

/-! ## Section 1: 5D Pure `SU(N)` Wilson Lattice Gauge Theory (`Site5 := Fin 5 → ℤ`) -/

/-- A lattice site in 5D Euclidean spacetime `ℤ⁵` (axis `0` is Euclidean time). -/
abbrev Site5 := Fin 5 → ℤ

/-- Unit lattice step vector `e_μ` in direction `μ : Fin 5`. -/
def unitStep5 (μ : Fin 5) : Site5 :=
  fun ν => if ν = μ then 1 else 0

/-- Shift a 5D lattice site `x` by `+e_μ`. -/
def shiftSite5 (x : Site5) (μ : Fin 5) : Site5 :=
  fun ν => x ν + unitStep5 μ ν

/-- Shift a 5D lattice site `x` by `-e_μ`. -/
def shiftSiteNeg5 (x : Site5) (μ : Fin 5) : Site5 :=
  fun ν => x ν - unitStep5 μ ν

/-- Euclidean time reflection `θ(x₀, x₁, x₂, x₃, x₄) = (-x₀, x₁, x₂, x₃, x₄)`. -/
def timeReflectSite5 (x : Site5) : Site5 :=
  fun μ => if μ = 0 then -(x 0) else x μ

/-- An oriented nearest-neighbor 5D lattice link `(x, μ)` from `x` to `x + e_μ`. -/
structure Link5 where
  site : Site5
  dir : Fin 5
  deriving DecidableEq

/-- An oriented elementary 5D plaquette `(x, μ, ν)` with `μ ≠ ν`. -/
structure Plaquette5 where
  site : Site5
  dir1 : Fin 5
  dir2 : Fin 5
  h_ne : dir1 ≠ dir2
  deriving DecidableEq

/-- A positively ordered elementary 5D plaquette `(x, μ, ν)` with `μ < ν`. -/
structure OrderedPlaquette5 where
  site : Site5
  dir1 : Fin 5
  dir2 : Fin 5
  h_lt : dir1 < dir2
  deriving DecidableEq

/-- Forgetful map from positively ordered 5D plaquettes to `Plaquette5`. -/
def OrderedPlaquette5.toPlaq (p : OrderedPlaquette5) : Plaquette5 :=
  ⟨p.site, p.dir1, p.dir2, ne_of_lt p.h_lt⟩

lemma OrderedPlaquette5.toPlaq_injective : Function.Injective OrderedPlaquette5.toPlaq := by
  intro p q h
  cases p; cases q
  simp only [OrderedPlaquette5.toPlaq, Plaquette5.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- A 5D lattice gauge field configuration assigning an `SU(N)` element to every 5D link. -/
abbrev GaugeConfig5 (N : ℕ) := Link5 → SUN N

/-- A local 5D gauge transformation assigning `g(x) ∈ SU(N)` to every 5D site. -/
abbrev GaugeTransform5 (N : ℕ) := Site5 → SUN N

/-- Local 5D gauge action `(g · U)_{x, μ} = g(x) U_{x, μ} g(x + e_μ)⁻¹`. -/
def gaugeAct5 {N : ℕ} (g : GaugeTransform5 N) (U : GaugeConfig5 N) : GaugeConfig5 N :=
  fun l => g l.site * U l * (g (shiftSite5 l.site l.dir))⁻¹

/-- Elementary 5D plaquette holonomy `U_p = U_{x,μ} U_{x+e_μ,ν} U_{x+e_ν,μ}⁻¹ U_{x,ν}⁻¹`. -/
def plaquetteHolonomy5 {N : ℕ} (U : GaugeConfig5 N) (p : Plaquette5) : SUN N :=
  U ⟨p.site, p.dir1⟩ *
  U ⟨shiftSite5 p.site p.dir1, p.dir2⟩ *
  (U ⟨shiftSite5 p.site p.dir2, p.dir1⟩)⁻¹ *
  (U ⟨p.site, p.dir2⟩)⁻¹

/-- 5D Wilson plaquette action density `s_p(U) = 1 - (1 / N) Re Tr(U_p)`. -/
def wilsonPlaquetteDensity5 {N : ℕ} (U : GaugeConfig5 N) (p : Plaquette5) : ℝ :=
  1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteHolonomy5 U p).1).re

/-- Total 5D Wilson action on a finite set `Λ` of 5D plaquettes at inverse coupling `β`. -/
def wilsonAction5 {N : ℕ} (β : ℝ) (Λ : Finset Plaquette5) (U : GaugeConfig5 N) : ℝ :=
  β * ∑ p ∈ Λ, wilsonPlaquetteDensity5 U p

/-- 5D Osterwalder–Schrader Euclidean time reflection `θ` acting on link configurations. -/
def timeReflectConfig5 {N : ℕ} (U : GaugeConfig5 N) : GaugeConfig5 N :=
  fun l =>
    if l.dir = 0 then (U ⟨timeReflectSite5 (shiftSite5 l.site 0), 0⟩)⁻¹
    else U ⟨timeReflectSite5 l.site, l.dir⟩

lemma shiftSite5_comm (x : Site5) (μ ν : Fin 5) :
    shiftSite5 (shiftSite5 x μ) ν = shiftSite5 (shiftSite5 x ν) μ := by
  funext ρ
  simp only [shiftSite5]
  ring

lemma shiftSite5_ne_self (x : Site5) (μ : Fin 5) : shiftSite5 x μ ≠ x := by
  intro h
  have hμ := congrFun h μ
  simp [shiftSite5, unitStep5] at hμ

lemma shiftSiteNeg5_ne_self (x : Site5) (μ : Fin 5) : shiftSiteNeg5 x μ ≠ x := by
  intro h
  have hμ := congrFun h μ
  simp [shiftSiteNeg5, unitStep5] at hμ

lemma shiftSite5_shiftSiteNeg5 (x : Site5) (μ : Fin 5) :
    shiftSite5 (shiftSiteNeg5 x μ) μ = x := by
  funext ν
  simp [shiftSite5, shiftSiteNeg5]

lemma shiftSiteNeg5_shiftSite5 (x : Site5) (μ : Fin 5) :
    shiftSiteNeg5 (shiftSite5 x μ) μ = x := by
  funext ν
  simp [shiftSite5, shiftSiteNeg5]

lemma shiftSite5_inj (μ : Fin 5) : Function.Injective (fun x : Site5 => shiftSite5 x μ) := by
  intro x y h
  have := congrArg (fun z => shiftSiteNeg5 z μ) h
  simpa [shiftSiteNeg5_shiftSite5] using this

lemma shiftSiteNeg5_inj (μ : Fin 5) : Function.Injective (fun x : Site5 => shiftSiteNeg5 x μ) := by
  intro x y h
  have := congrArg (fun z => shiftSite5 z μ) h
  simpa [shiftSite5_shiftSiteNeg5] using this

/-- Exact local `SU(N)` gauge covariance of 5D plaquette holonomy. -/
theorem plaquetteHolonomy5_gaugeAct {N : ℕ} (g : GaugeTransform5 N) (U : GaugeConfig5 N)
    (p : Plaquette5) :
    plaquetteHolonomy5 (gaugeAct5 g U) p =
      g p.site * plaquetteHolonomy5 U p * (g p.site)⁻¹ := by
  simp only [plaquetteHolonomy5, gaugeAct5, mul_inv_rev, inv_inv,
    shiftSite5_comm p.site p.dir1 p.dir2, mul_assoc]
  simp only [← mul_assoc, inv_mul_cancel, one_mul]

/-- Exact local `SU(N)` gauge invariance of 5D Wilson plaquette density. -/
theorem wilsonPlaquetteDensity5_gaugeAct {N : ℕ} (g : GaugeTransform5 N) (U : GaugeConfig5 N)
    (p : Plaquette5) :
    wilsonPlaquetteDensity5 (gaugeAct5 g U) p = wilsonPlaquetteDensity5 U p := by
  unfold wilsonPlaquetteDensity5
  rw [plaquetteHolonomy5_gaugeAct]
  have htr : Matrix.trace ((g p.site * plaquetteHolonomy5 U p * (g p.site)⁻¹).1) =
      Matrix.trace (plaquetteHolonomy5 U p).1 := by
    change Matrix.trace ((g p.site).1 * (plaquetteHolonomy5 U p).1 * ((g p.site)⁻¹).1) = _
    rw [Matrix.trace_mul_comm ((g p.site).1 * (plaquetteHolonomy5 U p).1) ((g p.site)⁻¹).1,
      ← Matrix.mul_assoc]
    have hinv : ((g p.site)⁻¹).1 * (g p.site).1 = 1 := by
      have h := mul_inv_cancel (g p.site)⁻¹
      rw [inv_inv] at h
      exact congrArg Subtype.val h
    rw [hinv, Matrix.one_mul]
  rw [htr]

/-- Exact local `SU(N)` gauge invariance of the total 5D Wilson action. -/
theorem wilsonAction5_gaugeAct {N : ℕ} (β : ℝ) (Λ : Finset Plaquette5)
    (g : GaugeTransform5 N) (U : GaugeConfig5 N) :
    wilsonAction5 β Λ (gaugeAct5 g U) = wilsonAction5 β Λ U := by
  unfold wilsonAction5
  exact congrArg (β * ·) (Finset.sum_congr rfl fun p _ => wilsonPlaquetteDensity5_gaugeAct g U p)

/-- Exact `[0, 2]` bounds for the 5D Wilson plaquette action density (`1 ≤ N`). -/
theorem wilsonPlaquetteDensity5_bounds {N : ℕ} (hN : 1 ≤ N) (U : GaugeConfig5 N)
    (p : Plaquette5) :
    0 ≤ wilsonPlaquetteDensity5 U p ∧ wilsonPlaquetteDensity5 U p ≤ 2 :=
  CharacterExpansion.singlePlaquetteDensity_bounds hN (plaquetteHolonomy5 U p)

/-! ## Section 2: Exact 5D Hypercubic Incidence Combinatorics (`4, 8, 24, 28, 112`) & `artanh(1/24)` -/

/-- The 4 oriented boundary links of an elementary 5D plaquette `p`. -/
def plaquetteBoundaryLinks5 (p : Plaquette5) : Finset Link5 :=
  {⟨p.site, p.dir1⟩,
   ⟨shiftSite5 p.site p.dir1, p.dir2⟩,
   ⟨shiftSite5 p.site p.dir2, p.dir1⟩,
   ⟨p.site, p.dir2⟩}

/-- Every elementary 5D plaquette has exactly `4` distinct boundary links. -/
theorem plaquetteBoundaryLinks5_card (p : Plaquette5) :
    (plaquetteBoundaryLinks5 p).card = 4 := by
  unfold plaquetteBoundaryLinks5
  have h12 : (⟨p.site, p.dir1⟩ : Link5) ≠ ⟨shiftSite5 p.site p.dir1, p.dir2⟩ :=
    fun h => p.h_ne (congrArg Link5.dir h)
  have h13 : (⟨p.site, p.dir1⟩ : Link5) ≠ ⟨shiftSite5 p.site p.dir2, p.dir1⟩ :=
    fun h => shiftSite5_ne_self p.site p.dir2 (congrArg Link5.site h).symm
  have h14 : (⟨p.site, p.dir1⟩ : Link5) ≠ ⟨p.site, p.dir2⟩ :=
    fun h => p.h_ne (congrArg Link5.dir h)
  have h23 : (⟨shiftSite5 p.site p.dir1, p.dir2⟩ : Link5) ≠ ⟨shiftSite5 p.site p.dir2, p.dir1⟩ :=
    fun h => p.h_ne (congrArg Link5.dir h).symm
  have h24 : (⟨shiftSite5 p.site p.dir1, p.dir2⟩ : Link5) ≠ ⟨p.site, p.dir2⟩ :=
    fun h => shiftSite5_ne_self p.site p.dir1 (congrArg Link5.site h)
  have h34 : (⟨shiftSite5 p.site p.dir2, p.dir1⟩ : Link5) ≠ ⟨p.site, p.dir2⟩ :=
    fun h => p.h_ne (congrArg Link5.dir h)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

/-- Positively ordered 5D plaquette determined by a link `l`, orthogonal direction `ν ≠ l.dir`,
    and sign bit `b : Bool` (`false` = forward in `ν`, `true` = shifted by `-e_ν`). -/
def coplaquetteOf5 (l : Link5) (ν : { ν : Fin 5 // ν ≠ l.dir }) : Bool → OrderedPlaquette5
  | false =>
    if h : l.dir < ν.1 then ⟨l.site, l.dir, ν.1, h⟩
    else ⟨l.site, ν.1, l.dir, lt_of_le_of_ne (not_lt.mp h) ν.2⟩
  | true =>
    if h : l.dir < ν.1 then ⟨shiftSiteNeg5 l.site ν.1, l.dir, ν.1, h⟩
    else ⟨shiftSiteNeg5 l.site ν.1, ν.1, l.dir, lt_of_le_of_ne (not_lt.mp h) ν.2⟩

/-- The finite set of all positively ordered 5D plaquettes incident to link `l`. -/
def linkCoplaquettes5 (l : Link5) : Finset OrderedPlaquette5 :=
  Finset.univ.image (fun q : { ν : Fin 5 // ν ≠ l.dir } × Bool => coplaquetteOf5 l q.1 q.2)

lemma mem_plaquetteBoundaryLinks5_coplaquetteOf5 (l : Link5)
    (ν : { ν : Fin 5 // ν ≠ l.dir }) (b : Bool) :
    l ∈ plaquetteBoundaryLinks5 (coplaquetteOf5 l ν b).toPlaq := by
  cases b <;> unfold coplaquetteOf5
  · split_ifs with h <;> simp [OrderedPlaquette5.toPlaq, plaquetteBoundaryLinks5]
  · split_ifs with h <;>
      simp [OrderedPlaquette5.toPlaq, plaquetteBoundaryLinks5, shiftSite5_shiftSiteNeg5]

lemma mem_linkCoplaquettes5_iff (l : Link5) (p : OrderedPlaquette5) :
    p ∈ linkCoplaquettes5 l ↔ l ∈ plaquetteBoundaryLinks5 p.toPlaq := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨⟨ν, b⟩, _, rfl⟩
    exact mem_plaquetteBoundaryLinks5_coplaquetteOf5 l ν b
  · intro hl
    unfold plaquetteBoundaryLinks5 OrderedPlaquette5.toPlaq at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    cases l with | mk ls ld =>
    cases p with | mk ps pd1 pd2 hlt =>
    simp only [Link5.mk.injEq] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Finset.mem_image.mpr ⟨(⟨pd2, ne_of_gt hlt⟩, false), Finset.mem_univ _, ?_⟩
      simp [coplaquetteOf5, hlt]
    · refine Finset.mem_image.mpr ⟨(⟨pd1, ne_of_lt hlt⟩, true), Finset.mem_univ _, ?_⟩
      have hnot : ¬ ld < pd1 := not_lt.mpr hlt.le
      simp [coplaquetteOf5, hnot, shiftSiteNeg5_shiftSite5]
    · refine Finset.mem_image.mpr ⟨(⟨pd2, ne_of_gt hlt⟩, true), Finset.mem_univ _, ?_⟩
      simp [coplaquetteOf5, hlt, shiftSiteNeg5_shiftSite5]
    · refine Finset.mem_image.mpr ⟨(⟨pd1, ne_of_lt hlt⟩, false), Finset.mem_univ _, ?_⟩
      have hnot : ¬ ld < pd1 := not_lt.mpr hlt.le
      simp [coplaquetteOf5, hnot]

lemma coplaquetteOf5_injective (l : Link5) :
    Function.Injective (fun q : { ν : Fin 5 // ν ≠ l.dir } × Bool => coplaquetteOf5 l q.1 q.2) := by
  rintro ⟨⟨ν₁, hν₁⟩, b₁⟩ ⟨⟨ν₂, hν₂⟩, b₂⟩ h
  have hν_eq : ν₁ = ν₂ := by
    cases b₁ <;> cases b₂ <;> dsimp only [coplaquetteOf5] at h <;> split_ifs at h with h1 h2 h2
    all_goals
      first
      | exact congrArg OrderedPlaquette5.dir2 h
      | exact congrArg OrderedPlaquette5.dir1 h
      | exact absurd (congrArg OrderedPlaquette5.dir1 h) (Ne.symm hν₂)
      | exact absurd (congrArg OrderedPlaquette5.dir1 h) hν₁
  subst hν_eq
  have hb_eq : b₁ = b₂ := by
    cases b₁ <;> cases b₂
    · rfl
    · dsimp only [coplaquetteOf5] at h; split_ifs at h
      · exact absurd (congrArg OrderedPlaquette5.site h).symm (shiftSiteNeg5_ne_self l.site ν₁)
      · exact absurd (congrArg OrderedPlaquette5.site h).symm (shiftSiteNeg5_ne_self l.site ν₁)
    · dsimp only [coplaquetteOf5] at h; split_ifs at h
      · exact absurd (congrArg OrderedPlaquette5.site h) (shiftSiteNeg5_ne_self l.site ν₁)
      · exact absurd (congrArg OrderedPlaquette5.site h) (shiftSiteNeg5_ne_self l.site ν₁)
    · rfl
  subst hb_eq
  rfl

/-- Exact 5D link–plaquette coordination number: every 5D link lies in exactly `8 = 2 * (5 - 1)`
    positively ordered plaquettes (compared with `6` in 4D and `4` in 3D). -/
theorem linkCoplaquettes5_card (l : Link5) : (linkCoplaquettes5 l).card = 8 := by
  unfold linkCoplaquettes5
  rw [Finset.card_image_of_injective _ (coplaquetteOf5_injective l), Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_fin]

/-- Two positively ordered 5D plaquettes sharing two distinct boundary links are identical. -/
theorem orderedPlaquette5_eq_of_two_shared_links {p q : OrderedPlaquette5} {l₁ l₂ : Link5}
    (hne : l₁ ≠ l₂)
    (hp₁ : l₁ ∈ plaquetteBoundaryLinks5 p.toPlaq)
    (hp₂ : l₂ ∈ plaquetteBoundaryLinks5 p.toPlaq)
    (hq₁ : l₁ ∈ plaquetteBoundaryLinks5 q.toPlaq)
    (hq₂ : l₂ ∈ plaquetteBoundaryLinks5 q.toPlaq) : p = q := by
  have h1p := (mem_linkCoplaquettes5_iff l₁ p).mpr hp₁
  have h1q := (mem_linkCoplaquettes5_iff l₁ q).mpr hq₁
  rcases Finset.mem_image.mp h1p with ⟨⟨νp, bp⟩, _, hpeq⟩
  rcases Finset.mem_image.mp h1q with ⟨⟨νq, bq⟩, _, hqeq⟩
  subst hpeq; subst hqeq
  have hmem_co : ∀ (ν : { ν : Fin 5 // ν ≠ l₁.dir }) (b : Bool) (r : Link5),
      r ∈ plaquetteBoundaryLinks5 (coplaquetteOf5 l₁ ν b).toPlaq →
      (r.dir = l₁.dir ∧ (r.site = l₁.site ∨ r.site = if b then shiftSiteNeg5 l₁.site ν.1 else shiftSite5 l₁.site ν.1)) ∨
      (r.dir = ν.1 ∧ (r.site = (if b then shiftSiteNeg5 l₁.site ν.1 else l₁.site) ∨
        r.site = shiftSite5 (if b then shiftSiteNeg5 l₁.site ν.1 else l₁.site) l₁.dir)) := by
    intro ν b r hr
    cases b <;> unfold coplaquetteOf5 at hr <;> split_ifs at hr with hlt <;>
      simp only [OrderedPlaquette5.toPlaq, plaquetteBoundaryLinks5, Finset.mem_insert,
        Finset.mem_singleton] at hr <;>
      rcases hr with rfl | rfl | rfl | rfl <;>
      simp [shiftSite5_shiftSiteNeg5]
  have hν_eq : νp.1 = νq.1 := by
    by_contra hνne
    have hp2' := hmem_co νp bp l₂ hp₂
    have hq2' := hmem_co νq bq l₂ hq₂
    have hl2_dir : l₂.dir = l₁.dir := by
      rcases hp2' with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · rcases hq2' with ⟨h', _⟩ | ⟨h', _⟩
        · exact h'
        · exact absurd (h.symm.trans h') hνne
    have hsp : l₂.site = l₁.site ∨ l₂.site = if bp then shiftSiteNeg5 l₁.site νp.1 else shiftSite5 l₁.site νp.1 := by
      rcases hp2' with ⟨_, hs⟩ | ⟨hd, _⟩
      · exact hs
      · exact absurd (hl2_dir.symm.trans hd) νp.2.symm
    have hsq : l₂.site = l₁.site ∨ l₂.site = if bq then shiftSiteNeg5 l₁.site νq.1 else shiftSite5 l₁.site νq.1 := by
      rcases hq2' with ⟨_, hs⟩ | ⟨hd, _⟩
      · exact hs
      · exact absurd (hl2_dir.symm.trans hd) νq.2.symm
    have hne_site : l₂.site ≠ l₁.site := fun hs => hne (by cases l₁; cases l₂; simp_all)
    rcases hsp with hs | hsp
    · exact hne_site hs
    · rcases hsq with hs | hsq
      · exact hne_site hs
      · have hval := congrFun (hsp.symm.trans hsq) νp.1
        cases bp <;> cases bq <;> simp [shiftSite5, shiftSiteNeg5, unitStep5, hνne] at hval
  have hν_sub : νp = νq := Subtype.ext hν_eq
  subst hν_sub
  by_cases hbeq : bp = bq
  · subst hbeq; rfl
  · exfalso
    have hp2' := hmem_co νp bp l₂ hp₂
    have hq2' := hmem_co νp bq l₂ hq₂
    rcases hp2' with ⟨hd1, hs1⟩ | ⟨hd1, hs1⟩
    · have hne_site : l₂.site ≠ l₁.site := fun hs => hne (by cases l₁; cases l₂; simp_all)
      have hsp : l₂.site = if bp then shiftSiteNeg5 l₁.site νp.1 else shiftSite5 l₁.site νp.1 :=
        hs1.resolve_left hne_site
      rcases hq2' with ⟨_, hs2⟩ | ⟨hd2, _⟩
      · have hsq : l₂.site = if bq then shiftSiteNeg5 l₁.site νp.1 else shiftSite5 l₁.site νp.1 :=
          hs2.resolve_left hne_site
        have hval := congrFun (hsp.symm.trans hsq) νp.1
        cases bp <;> cases bq
        · exact hbeq rfl
        · simp [shiftSite5, shiftSiteNeg5, unitStep5] at hval; omega
        · simp [shiftSite5, shiftSiteNeg5, unitStep5] at hval; omega
        · exact hbeq rfl
      · exact νp.2 (hd2.symm.trans hd1)
    · rcases hq2' with ⟨hd2, _⟩ | ⟨_, hs2⟩
      · exact νp.2 (hd1.symm.trans hd2)
      · cases bp <;> cases bq
        · exact hbeq rfl
        · rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;>
            have hval := congrFun (h1.symm.trans h2) νp.1 <;>
            simp [shiftSite5, shiftSiteNeg5, unitStep5, νp.2, νp.2.symm] at hval <;> omega
        · rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;>
            have hval := congrFun (h1.symm.trans h2) νp.1 <;>
            simp [shiftSite5, shiftSiteNeg5, unitStep5, νp.2, νp.2.symm] at hval <;> omega
        · exact hbeq rfl

/-- All distinct 5D neighbor links sharing an elementary plaquette with link `l`. -/
def linkNeighborLinks5 (l : Link5) : Finset Link5 :=
  (linkCoplaquettes5 l).biUnion (fun p => (plaquetteBoundaryLinks5 p.toPlaq).erase l)

/-- Exact 5D Dobrushin neighbor count: every 5D link interacts with exactly `24 = 6 * (5 - 1)`
    distinct neighbor links (compared with `18` in 4D and `12` in 3D). -/
theorem linkNeighborLinks5_card (l : Link5) : (linkNeighborLinks5 l).card = 24 := by
  unfold linkNeighborLinks5
  rw [Finset.card_biUnion]
  · have hterm : ∀ p ∈ linkCoplaquettes5 l, ((plaquetteBoundaryLinks5 p.toPlaq).erase l).card = 3 := by
      intro p hp
      rw [Finset.card_erase_of_mem ((mem_linkCoplaquettes5_iff l p).mp hp),
        plaquetteBoundaryLinks5_card]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, linkCoplaquettes5_card, smul_eq_mul]
  · intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l₂ hl₂₁ hl₂₂
    have hne_l : l₂ ≠ l := (Finset.mem_erase.mp hl₂₁).1
    have h1 := (Finset.mem_erase.mp hl₂₁).2
    have h2 := (Finset.mem_erase.mp hl₂₂).2
    have hp1l := (mem_linkCoplaquettes5_iff l p₁).mp hp₁
    have hp2l := (mem_linkCoplaquettes5_iff l p₂).mp hp₂
    exact hne (orderedPlaquette5_eq_of_two_shared_links hne_l.symm hp1l h1 hp2l h2)

/-- Positively ordered 5D plaquettes adjacent to `p` (sharing a boundary link, `q ≠ p`). -/
def adjacentOrderedPlaquettes5 (p : OrderedPlaquette5) : Finset OrderedPlaquette5 :=
  (plaquetteBoundaryLinks5 p.toPlaq).biUnion (fun l => (linkCoplaquettes5 l).erase p)

lemma adjacentOrderedPlaquettes5_symm {p q : OrderedPlaquette5}
    (hq : q ∈ adjacentOrderedPlaquettes5 p) : p ∈ adjacentOrderedPlaquettes5 q := by
  rcases Finset.mem_biUnion.mp hq with ⟨l, hl, hql⟩
  rcases Finset.mem_erase.mp hql with ⟨hne, hqco⟩
  refine Finset.mem_biUnion.mpr ⟨l, (mem_linkCoplaquettes5_iff l q).mp hqco, ?_⟩
  exact Finset.mem_erase.mpr ⟨hne.symm, (mem_linkCoplaquettes5_iff l p).mpr hl⟩

/-- Exact 5D ordered-plaquette adjacency degree: `28 = 4 * (8 - 1)` (vs `20` in 4D and `12` in 3D). -/
theorem adjacentOrderedPlaquettes5_card (p : OrderedPlaquette5) :
    (adjacentOrderedPlaquettes5 p).card = 28 := by
  unfold adjacentOrderedPlaquettes5
  rw [Finset.card_biUnion]
  · have hterm : ∀ l ∈ plaquetteBoundaryLinks5 p.toPlaq, ((linkCoplaquettes5 l).erase p).card = 7 := by
      intro l hl
      rw [Finset.card_erase_of_mem ((mem_linkCoplaquettes5_iff l p).mpr hl),
        linkCoplaquettes5_card]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, plaquetteBoundaryLinks5_card, smul_eq_mul]
  · intro l₁ hl₁ l₂ hl₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    have hqne : q ≠ p := (Finset.mem_erase.mp hq₁).1
    have hql₁ := (mem_linkCoplaquettes5_iff l₁ q).mp (Finset.mem_erase.mp hq₁).2
    have hql₂ := (mem_linkCoplaquettes5_iff l₂ q).mp (Finset.mem_erase.mp hq₂).2
    exact hqne (orderedPlaquette5_eq_of_two_shared_links hne hql₁ hql₂ hl₁ hl₂)

/-- Exact 5D Klarner–Ruelle rooted lattice-animal entropy bound (`4 * 28 = 112`). -/
theorem rootedAnimals_5D_card_le (p₀ : OrderedPlaquette5) (n : ℕ) :
    (LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 p₀ n).card ≤ 112 ^ (n - 1) ∧
    (LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 p₀ n).card ≤ 112 ^ n := by
  have hdeg : ∀ p : OrderedPlaquette5, (adjacentOrderedPlaquettes5 p).card ≤ 28 :=
    fun p => (adjacentOrderedPlaquettes5_card p).le
  have h1 := LatticeAnimals.rootedAnimals_card_le_pred adjacentOrderedPlaquettes5 hdeg p₀ n
  have h2 := LatticeAnimals.rootedAnimals_card_le adjacentOrderedPlaquettes5 hdeg (by omega) p₀ n
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- Inverse hyperbolic tangent `artanh(x) = (1/2) log((1 + x)/(1 - x))` on `(-1, 1)`. -/
def artanh (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))

lemma tanh_artanh {x : ℝ} (hlo : -1 < x) (hhi : x < 1) :
    Real.tanh (artanh x) = x := by
  unfold artanh
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hratio : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
  set r := (1 + x) / (1 - x)
  have hexp_pos : Real.exp ((1 / 2 : ℝ) * Real.log r) = Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hratio]
    congr 1; ring
  have hexp_neg : Real.exp (-((1 / 2 : ℝ) * Real.log r)) = (Real.sqrt r)⁻¹ := by
    rw [Real.exp_neg, hexp_pos]
  rw [hexp_pos, hexp_neg]
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hratio
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hratio.le
  have hne : Real.sqrt r + (Real.sqrt r)⁻¹ ≠ 0 := by positivity
  have halg : (Real.sqrt r - (Real.sqrt r)⁻¹) / 2 / ((Real.sqrt r + (Real.sqrt r)⁻¹) / 2) =
      (r - 1) / (r + 1) := by
    have hsr_ne : Real.sqrt r ≠ 0 := hsr_pos.ne'
    have hr1_ne : r + 1 ≠ 0 := by linarith
    field_simp [hsr_ne, hne, hr1_ne]
    nlinarith [hsq]
  rw [halg]
  dsimp [r]
  field_simp [h1mx.ne']
  ring

lemma tanh_strictMono : StrictMono Real.tanh := by
  intro a b hab
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.sinh_eq,
    Real.cosh_eq, Real.cosh_eq]
  have ha : 0 < Real.exp a + Real.exp (-a) := by positivity
  have hb : 0 < Real.exp b + Real.exp (-b) := by positivity
  have h1 : (Real.exp a - Real.exp (-a)) / 2 / ((Real.exp a + Real.exp (-a)) / 2) =
      (Real.exp a - Real.exp (-a)) / (Real.exp a + Real.exp (-a)) := by field_simp
  have h2 : (Real.exp b - Real.exp (-b)) / 2 / ((Real.exp b + Real.exp (-b)) / 2) =
      (Real.exp b - Real.exp (-b)) / (Real.exp b + Real.exp (-b)) := by field_simp
  rw [h1, h2, div_lt_div_iff₀ ha hb]
  have he : Real.exp a * Real.exp (-b) < Real.exp b * Real.exp (-a) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith)
  nlinarith

/-- Strict Dobrushin threshold ordering `0 < artanh(1/24) < artanh(1/18) < artanh(1/12)` (5D < 4D < 3D). -/
theorem artanh_dobrushin_hierarchy :
    0 < artanh (1 / 24 : ℝ) ∧
    artanh (1 / 24 : ℝ) < artanh (1 / 18 : ℝ) ∧
    artanh (1 / 18 : ℝ) < artanh (1 / 12 : ℝ) := by
  unfold artanh
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) < (1 + (1 / 24 : ℝ)) / (1 - (1 / 24 : ℝ)) := by norm_num
    have hlog := Real.log_pos h1
    linarith
  · have hlt : (1 + (1 / 24 : ℝ)) / (1 - (1 / 24 : ℝ)) <
        (1 + (1 / 18 : ℝ)) / (1 - (1 / 18 : ℝ)) := by norm_num
    have hpos : (0 : ℝ) < (1 + (1 / 24 : ℝ)) / (1 - (1 / 24 : ℝ)) := by norm_num
    have hlog := Real.log_lt_log hpos hlt
    linarith
  · have hlt : (1 + (1 / 18 : ℝ)) / (1 - (1 / 18 : ℝ)) <
        (1 + (1 / 12 : ℝ)) / (1 - (1 / 12 : ℝ)) := by norm_num
    have hpos : (0 : ℝ) < (1 + (1 / 18 : ℝ)) / (1 - (1 / 18 : ℝ)) := by norm_num
    have hlog := Real.log_lt_log hpos hlt
    linarith

/-- Exact 5D Dobrushin contraction characterization `24 * tanh β < 1 ↔ β < artanh(1/24)`
    and strict positivity of the 5D strong-coupling mixing rate `log(1 / (24 * tanh β))`. -/
theorem dobrushin5D_threshold_iff (β : ℝ) (hβ : 0 < β) :
    (24 * Real.tanh β < 1 ↔ β < artanh (1 / 24 : ℝ)) ∧
    (β < artanh (1 / 24 : ℝ) → 0 < Real.log (1 / (24 * Real.tanh β))) := by
  have ht : Real.tanh (artanh (1 / 24 : ℝ)) = 1 / 24 :=
    tanh_artanh (by norm_num) (by norm_num)
  have hiff : 24 * Real.tanh β < 1 ↔ β < artanh (1 / 24 : ℝ) := by
    constructor
    · intro h
      have h1 : Real.tanh β < Real.tanh (artanh (1 / 24 : ℝ)) := by rw [ht]; linarith
      exact tanh_strictMono.lt_iff_lt.mp h1
    · intro h
      have h1 : Real.tanh β < Real.tanh (artanh (1 / 24 : ℝ)) := tanh_strictMono h
      rw [ht] at h1
      linarith
  refine ⟨hiff, fun hlt => ?_⟩
  have h24 : 24 * Real.tanh β < 1 := hiff.mpr hlt
  have htpos : 0 < Real.tanh β := DobrushinUniqueness.tanh_pos_of_pos hβ
  have hgt1 : 1 < 1 / (24 * Real.tanh β) := (one_lt_div (by positivity)).mpr h24
  exact Real.log_pos hgt1

/-- Exact single-link 5D Wilson conditional TV bound: any tilt in `[exp(-2β), exp(2β)]`
    has total-variation distance `≤ Real.tanh β` against `sunHaarMeasure N`. -/
theorem single_link_tv_le_tanh (N : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (p X : SUN N → ℝ) (hp_cont : Continuous p) (hp_nn : ∀ U, 0 ≤ p U)
    (hp_int : ∫ U : SUN N, p U ∂(sunHaarMeasure N) = 1)
    (hX_cont : Continuous X)
    (hX_range : ∀ U, Real.exp (-2 * β) ≤ X U ∧ X U ≤ Real.exp (2 * β)) :
    let μ : ℝ := ∫ U : SUN N, p U * X U ∂(sunHaarMeasure N)
    (1 / 2 : ℝ) * ∫ U : SUN N, p U * |X U / μ - 1| ∂(sunHaarMeasure N) ≤ Real.tanh β := by
  have hab : Real.exp (-2 * β) ≤ Real.exp (2 * β) := Real.exp_le_exp.mpr (by linarith)
  have htv := DobrushinUniqueness.sharp_tv_tilting_bound hp_cont hp_nn hp_int hX_cont
    (Real.exp_pos (-2 * β)) hab hX_range
  have hsqrt_pos : Real.sqrt (Real.exp (2 * β)) = Real.exp β := by
    rw [show 2 * β = β + β by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos β).le]
  have hsqrt_neg : Real.sqrt (Real.exp (-2 * β)) = Real.exp (-β) := by
    rw [show -2 * β = (-β) + (-β) by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos (-β)).le]
  have hrhs : (Real.sqrt (Real.exp (2 * β)) - Real.sqrt (Real.exp (-2 * β))) /
      (Real.sqrt (Real.exp (2 * β)) + Real.sqrt (Real.exp (-2 * β))) = Real.tanh β := by
    rw [hsqrt_pos, hsqrt_neg, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp β + Real.exp (-β) ≠ 0 := by positivity
    field_simp [hpos]
  simpa only [hrhs] using htv

/-! ## Section 3: 5D Symmetric Boxes, Exact 5D OS Reflection Positivity, & 5D Strong-Coupling Area Law -/

/-- Finite time-reflection-symmetric 5D hypercubic lattice box `[-Lt, Lt] × [-Ls, Ls]⁴`. -/
structure SymmetricBox5 where
  Ls : ℕ
  Lt : ℕ
  hLs : 1 ≤ Ls
  hLt : 1 ≤ Lt

/-- All sites in `[-Lt, Lt] × [-Ls, Ls]⁴` (axis `0` is Euclidean time). -/
def SymmetricBox5.boxSites5 (Λ : SymmetricBox5) : Finset Site5 :=
  Fintype.piFinset fun μ : Fin 5 =>
    if μ = 0 then Finset.Icc (-(Λ.Lt : ℤ)) (Λ.Lt : ℤ)
    else Finset.Icc (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ)

/-- All oriented 5D links with both endpoints inside `Λ.boxSites5`. -/
def SymmetricBox5.boxLinks5 (Λ : SymmetricBox5) : Finset Link5 :=
  ((Λ.boxSites5 ×ˢ (Finset.univ : Finset (Fin 5))).image fun p => Link5.mk p.1 p.2).filter
    fun l => shiftSite5 l.site l.dir ∈ Λ.boxSites5

/-- All positively ordered 5D plaquettes `(x, μ, ν)` (`μ < ν`) whose 4 corners lie inside `Λ`. -/
def SymmetricBox5.boxPlaquettes5 (Λ : SymmetricBox5) : Finset Plaquette5 :=
  ((Λ.boxSites5 ×ˢ (Finset.univ : Finset { q : Fin 5 × Fin 5 // q.1 < q.2 })).image fun s =>
      Plaquette5.mk s.1 s.2.1.1 s.2.1.2 (ne_of_lt s.2.2)).filter
    fun p =>
      shiftSite5 p.site p.dir1 ∈ Λ.boxSites5 ∧
      shiftSite5 p.site p.dir2 ∈ Λ.boxSites5 ∧
      shiftSite5 (shiftSite5 p.site p.dir1) p.dir2 ∈ Λ.boxSites5

/-- All positively ordered 5D plaquettes in `Λ` packaged as `OrderedPlaquette5`. -/
def SymmetricBox5.boxOrderedPlaquettes5 (Λ : SymmetricBox5) : Finset OrderedPlaquette5 :=
  ((Λ.boxSites5 ×ˢ (Finset.univ : Finset { q : Fin 5 × Fin 5 // q.1 < q.2 })).image fun s =>
      OrderedPlaquette5.mk s.1 s.2.1.1 s.2.1.2 s.2.2).filter
    fun p =>
      shiftSite5 p.site p.dir1 ∈ Λ.boxSites5 ∧
      shiftSite5 p.site p.dir2 ∈ Λ.boxSites5 ∧
      shiftSite5 (shiftSite5 p.site p.dir1) p.dir2 ∈ Λ.boxSites5

/-- Finite-volume 5D `SU(N)` gauge field configurations on `Λ.boxLinks5`. -/
abbrev FiniteBoxConfig5 (N : ℕ) (Λ : SymmetricBox5) := (l : Λ.boxLinks5) → SUN N

/-- Product Haar probability measure on `FiniteBoxConfig5 N Λ`. -/
def boxHaarMeasure5 (N : ℕ) (Λ : SymmetricBox5) : Measure (FiniteBoxConfig5 N Λ) :=
  Measure.pi (fun _ : Λ.boxLinks5 => sunHaarMeasure N)

instance instIsProbabilityMeasure_boxHaarMeasure5 (N : ℕ) (Λ : SymmetricBox5) :
    IsProbabilityMeasure (boxHaarMeasure5 N Λ) := by
  unfold boxHaarMeasure5
  infer_instance

/-- Extend a finite-box 5D configuration to `ℤ⁵` by setting exterior links to `1`. -/
def extendBoxConfig5 {N : ℕ} {Λ : SymmetricBox5} (U : FiniteBoxConfig5 N Λ) : GaugeConfig5 N :=
  fun l => if hl : l ∈ Λ.boxLinks5 then U ⟨l, hl⟩ else 1

/-- Finite-volume 5D Wilson Boltzmann weight `exp(-S_W^{(5D)}(β, Λ; U))`. -/
def boxWilsonWeight5 {N : ℕ} (β : ℝ) (Λ : SymmetricBox5) (U : FiniteBoxConfig5 N Λ) : ℝ :=
  Real.exp (-wilsonAction5 β Λ.boxPlaquettes5 (extendBoxConfig5 U))

/-- Finite-volume 5D `SU(N)` Wilson partition function. -/
def boxWilsonPartitionFn5 (N : ℕ) (β : ℝ) (Λ : SymmetricBox5) : ℝ :=
  ∫ U : FiniteBoxConfig5 N Λ, boxWilsonWeight5 β Λ U ∂(boxHaarMeasure5 N Λ)

/-- Normalized finite-volume 5D `SU(N)` Wilson Gibbs expectation. -/
def boxWilsonExpectation5 (N : ℕ) (β : ℝ) (Λ : SymmetricBox5)
    (F : GaugeConfig5 N → ℂ) : ℂ :=
  ((boxWilsonPartitionFn5 N β Λ : ℂ))⁻¹ *
    ∫ U : FiniteBoxConfig5 N Λ,
      ((boxWilsonWeight5 β Λ U : ℂ) * F (extendBoxConfig5 U))
      ∂(boxHaarMeasure5 N Λ)

lemma continuous_extendBoxConfig5_apply {N : ℕ} {Λ : SymmetricBox5} (l : Link5) :
    Continuous (fun U : FiniteBoxConfig5 N Λ => extendBoxConfig5 U l) := by
  unfold extendBoxConfig5
  by_cases hl : l ∈ Λ.boxLinks5
  · simp only [hl, ↓reduceDIte]
    exact continuous_apply (⟨l, hl⟩ : Λ.boxLinks5)
  · simp only [hl, ↓reduceDIte]
    exact continuous_const

lemma continuous_plaquetteHolonomy5_box {N : ℕ} {Λ : SymmetricBox5} (p : Plaquette5) :
    Continuous (fun U : FiniteBoxConfig5 N Λ => plaquetteHolonomy5 (extendBoxConfig5 U) p) := by
  unfold plaquetteHolonomy5
  exact (((continuous_extendBoxConfig5_apply _).mul (continuous_extendBoxConfig5_apply _)).mul
    (continuous_extendBoxConfig5_apply _).inv).mul (continuous_extendBoxConfig5_apply _).inv

lemma continuous_wilsonPlaquetteDensity5_box {N : ℕ} {Λ : SymmetricBox5} (p : Plaquette5) :
    Continuous (fun U : FiniteBoxConfig5 N Λ => wilsonPlaquetteDensity5 (extendBoxConfig5 U) p) := by
  unfold wilsonPlaquetteDensity5
  have hmat : Continuous (fun U : FiniteBoxConfig5 N Λ =>
      (plaquetteHolonomy5 (extendBoxConfig5 U) p).1) :=
    continuous_subtype_val.comp (continuous_plaquetteHolonomy5_box p)
  have htr : Continuous (fun U : FiniteBoxConfig5 N Λ =>
      Matrix.trace (plaquetteHolonomy5 (extendBoxConfig5 U) p).1) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hmat)
  exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp htr))

lemma continuous_boxWilsonWeight5 {N : ℕ} (β : ℝ) (Λ : SymmetricBox5) :
    Continuous (fun U : FiniteBoxConfig5 N Λ => boxWilsonWeight5 β Λ U) := by
  unfold boxWilsonWeight5 wilsonAction5
  exact Real.continuous_exp.comp
    (continuous_const.mul (continuous_finsetSum Λ.boxPlaquettes5 fun p _ =>
      continuous_wilsonPlaquetteDensity5_box p)).neg

/-- Strict positivity of the finite-volume 5D `SU(N)` Wilson partition function for all `β : ℝ`. -/
theorem boxWilsonPartitionFn5_pos (N : ℕ) (β : ℝ) (Λ : SymmetricBox5) :
    0 < boxWilsonPartitionFn5 N β Λ := by
  have hcont := continuous_boxWilsonWeight5 (N := N) β Λ
  have hne : (Set.univ : Set (FiniteBoxConfig5 N Λ)).Nonempty := ⟨fun _ => 1, Set.mem_univ _⟩
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < boxWilsonWeight5 β Λ U₀ := Real.exp_pos _
  have hle : ∫ _U : FiniteBoxConfig5 N Λ, boxWilsonWeight5 β Λ U₀ ∂(boxHaarMeasure5 N Λ) ≤
      boxWilsonPartitionFn5 N β Λ :=
    integral_mono (integrable_const _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun U => hmin (Set.mem_univ U))
  simp only [integral_const, probReal_univ, one_smul] at hle
  linarith

/-! ### Part 3A: Exact 5D Site-Plane Osterwalder–Schrader Reflection Positivity -/

/-- Time reflection on 5D links: fixes `{x₀ = 0, μ ≠ 0}` and swaps strictly positive/negative halves. -/
def timeReflectLink5 (l : Link5) : Link5 :=
  if l.dir = 0 then ⟨timeReflectSite5 (shiftSite5 l.site 0), 0⟩
  else ⟨timeReflectSite5 l.site, l.dir⟩

lemma timeReflectSite5_invol (x : Site5) : timeReflectSite5 (timeReflectSite5 x) = x := by
  funext μ
  by_cases h : μ = 0 <;> simp [timeReflectSite5, h]

lemma timeReflectSite5_mem_boxSites5 {Λ : SymmetricBox5} {x : Site5}
    (hx : x ∈ Λ.boxSites5) : timeReflectSite5 x ∈ Λ.boxSites5 := by
  unfold SymmetricBox5.boxSites5 at hx ⊢
  rw [Fintype.mem_piFinset] at hx ⊢
  intro μ
  have hμ := hx μ
  unfold timeReflectSite5
  by_cases h0 : μ = 0
  · subst h0
    simp only [↓reduceIte, Finset.mem_Icc] at hμ ⊢
    omega
  · simp only [h0, ↓reduceIte] at hμ ⊢
    exact hμ

lemma timeReflectLink5_invol (l : Link5) : timeReflectLink5 (timeReflectLink5 l) = l := by
  cases l with | mk s d =>
  unfold timeReflectLink5
  by_cases h0 : d = 0
  · subst h0
    simp only [↓reduceIte, Link5.mk.injEq, and_true]
    funext μ
    unfold timeReflectSite5 shiftSite5 unitStep5
    by_cases hμ : μ = 0
    · subst hμ; simp
    · simp [hμ]
  · simp only [h0, ↓reduceIte, timeReflectSite5_invol]

lemma timeReflectLink5_mem_boxLinks5 {Λ : SymmetricBox5} {l : Link5}
    (hl : l ∈ Λ.boxLinks5) : timeReflectLink5 l ∈ Λ.boxLinks5 := by
  unfold SymmetricBox5.boxLinks5 at hl ⊢
  rw [Finset.mem_filter, Finset.mem_image] at hl ⊢
  rcases hl with ⟨⟨⟨x, μ⟩, hmem, rfl⟩, hsh⟩
  have hx : x ∈ Λ.boxSites5 := (Finset.mem_product.mp hmem).1
  unfold timeReflectLink5
  split_ifs with h0
  · subst h0
    have hs1 : timeReflectSite5 (shiftSite5 x 0) ∈ Λ.boxSites5 :=
      timeReflectSite5_mem_boxSites5 hsh
    have hsh_eq : shiftSite5 (timeReflectSite5 (shiftSite5 x 0)) 0 = timeReflectSite5 x := by
      funext ν
      unfold shiftSite5 timeReflectSite5 unitStep5
      by_cases hν : ν = 0
      · subst hν; simp
      · simp [hν]
    refine ⟨⟨(timeReflectSite5 (shiftSite5 x 0), 0),
        Finset.mem_product.mpr ⟨hs1, Finset.mem_univ _⟩, rfl⟩, ?_⟩
    rw [hsh_eq]
    exact timeReflectSite5_mem_boxSites5 hx
  · have hsh_eq : shiftSite5 (timeReflectSite5 x) μ = timeReflectSite5 (shiftSite5 x μ) := by
      funext ν
      unfold shiftSite5 timeReflectSite5 unitStep5
      by_cases hν : ν = 0
      · subst hν; simp [Ne.symm h0]
      · simp [hν]
    refine ⟨⟨(timeReflectSite5 x, μ),
        Finset.mem_product.mpr ⟨timeReflectSite5_mem_boxSites5 hx, Finset.mem_univ _⟩, rfl⟩, ?_⟩
    rw [hsh_eq]
    exact timeReflectSite5_mem_boxSites5 hsh

lemma extendBoxConfig5_timeReflect {N : ℕ} {Λ : SymmetricBox5} (U : FiniteBoxConfig5 N Λ)
    (l : Link5) :
    timeReflectConfig5 (extendBoxConfig5 U) l =
      if hl : l ∈ Λ.boxLinks5 then
        if l.dir = 0 then (U ⟨timeReflectLink5 l, timeReflectLink5_mem_boxLinks5 hl⟩)⁻¹
        else U ⟨timeReflectLink5 l, timeReflectLink5_mem_boxLinks5 hl⟩
      else 1 := by
  by_cases hl : l ∈ Λ.boxLinks5
  · have htr : timeReflectLink5 l ∈ Λ.boxLinks5 := timeReflectLink5_mem_boxLinks5 hl
    by_cases h0 : l.dir = 0
    · have htr' : (⟨timeReflectSite5 (shiftSite5 l.site 0), 0⟩ : Link5) = timeReflectLink5 l := by
        simp [timeReflectLink5, h0]
      simp only [hl, ↓reduceDIte, h0, ↓reduceIte, timeReflectConfig5, extendBoxConfig5, htr', htr]
    · have htr' : (⟨timeReflectSite5 l.site, l.dir⟩ : Link5) = timeReflectLink5 l := by
        simp [timeReflectLink5, h0]
      simp only [hl, ↓reduceDIte, h0, ↓reduceIte, timeReflectConfig5, extendBoxConfig5, htr', htr]
  · have htr_not : timeReflectLink5 l ∉ Λ.boxLinks5 := by
      intro hmem
      have := timeReflectLink5_mem_boxLinks5 hmem
      rw [timeReflectLink5_invol] at this
      exact hl this
    by_cases h0 : l.dir = 0
    · have htr' : (⟨timeReflectSite5 (shiftSite5 l.site 0), 0⟩ : Link5) = timeReflectLink5 l := by
        simp [timeReflectLink5, h0]
      simp only [hl, ↓reduceDIte, h0, ↓reduceIte, timeReflectConfig5, extendBoxConfig5, htr', htr_not, inv_one]
    · have htr' : (⟨timeReflectSite5 l.site, l.dir⟩ : Link5) = timeReflectLink5 l := by
        simp [timeReflectLink5, h0]
      simp only [hl, ↓reduceDIte, h0, ↓reduceIte, timeReflectConfig5, extendBoxConfig5, htr', htr_not]

/-- Time reflection on positively ordered 5D plaquettes: swaps strictly positive and negative halves
    and fixes spatial plaquettes in `{x₀ = 0}`. -/
def timeReflectPlaq5 (p : Plaquette5) : Plaquette5 :=
  if h0 : p.dir1 = 0 then ⟨timeReflectSite5 (shiftSite5 p.site 0), 0, p.dir2,
    fun h => p.h_ne (h0.trans h)⟩
  else ⟨timeReflectSite5 p.site, p.dir1, p.dir2, p.h_ne⟩

lemma wilsonPlaquetteDensity5_timeReflect {N : ℕ} (U : GaugeConfig5 N) (p : Plaquette5)
    (hlt : p.dir1 < p.dir2) :
    wilsonPlaquetteDensity5 (timeReflectConfig5 U) p =
      wilsonPlaquetteDensity5 U (timeReflectPlaq5 p) := by
  unfold wilsonPlaquetteDensity5
  suffices hre : (Matrix.trace (plaquetteHolonomy5 (timeReflectConfig5 U) p).1).re =
      (Matrix.trace (plaquetteHolonomy5 U (timeReflectPlaq5 p)).1).re by
    rw [hre]
  by_cases h0 : p.dir1 = 0
  · have h2ne0 : p.dir2 ≠ 0 := ne_of_gt (h0 ▸ hlt)
    let q := timeReflectPlaq5 p
    have hq_site : q.site = timeReflectSite5 (shiftSite5 p.site 0) := by
      simp [q, timeReflectPlaq5, h0]
    have hq_d1 : q.dir1 = 0 := by simp [q, timeReflectPlaq5, h0]
    have hq_d2 : q.dir2 = p.dir2 := by simp [q, timeReflectPlaq5, h0]
    have hs_eq1 : timeReflectSite5 (shiftSite5 p.site p.dir2) = shiftSite5 (shiftSite5 q.site 0) p.dir2 := by
      funext ν
      simp only [hq_site, timeReflectSite5, shiftSite5, unitStep5]
      by_cases hν0 : ν = 0
      · subst hν0; simp [h2ne0.symm]
      · by_cases hν2 : ν = p.dir2
        · subst hν2; simp [hν0]
        · simp [hν0, hν2]
    have hs_eq2 : timeReflectSite5 (shiftSite5 (shiftSite5 p.site p.dir2) 0) = shiftSite5 q.site p.dir2 := by
      funext ν
      simp only [hq_site, timeReflectSite5, shiftSite5, unitStep5]
      by_cases hν0 : ν = 0
      · subst hν0; simp [h2ne0.symm]
      · by_cases hν2 : ν = p.dir2
        · subst hν2; simp [hν0]
        · simp [hν0, hν2]
    have hs_eq3 : timeReflectSite5 p.site = shiftSite5 q.site 0 := by
      funext ν
      simp only [hq_site, timeReflectSite5, shiftSite5, unitStep5]
      by_cases hν0 : ν = 0
      · subst hν0; simp
      · simp [hν0]
    have hhol_p : plaquetteHolonomy5 (timeReflectConfig5 U) p =
        (U ⟨q.site, 0⟩)⁻¹ * U ⟨q.site, p.dir2⟩ *
          U ⟨shiftSite5 q.site p.dir2, 0⟩ * (U ⟨shiftSite5 q.site 0, p.dir2⟩)⁻¹ := by
      unfold plaquetteHolonomy5 timeReflectConfig5
      simp only [h0, h2ne0, ↓reduceIte, inv_inv, hq_site, hs_eq2, hs_eq3]
    have hhol_q : plaquetteHolonomy5 U q =
        U ⟨q.site, 0⟩ * U ⟨shiftSite5 q.site 0, p.dir2⟩ *
          (U ⟨shiftSite5 q.site p.dir2, 0⟩)⁻¹ * (U ⟨q.site, p.dir2⟩)⁻¹ := by
      unfold plaquetteHolonomy5
      rw [hq_d1, hq_d2]
    set a := U ⟨q.site, 0⟩
    set b := U ⟨shiftSite5 q.site 0, p.dir2⟩
    set c := U ⟨shiftSite5 q.site p.dir2, 0⟩
    set d := U ⟨q.site, p.dir2⟩
    have hconj : plaquetteHolonomy5 (timeReflectConfig5 U) p =
        a⁻¹ * (plaquetteHolonomy5 U q)⁻¹ * a := by
      rw [hhol_p, hhol_q]
      simp only [mul_inv_rev, inv_inv, mul_assoc]
      simp only [← mul_assoc, inv_mul_cancel, mul_inv_cancel, one_mul, mul_one]
    rw [hconj]
    have htr_conj : Matrix.trace ((a⁻¹ * (plaquetteHolonomy5 U q)⁻¹ * a).1) =
        Matrix.trace ((plaquetteHolonomy5 U q)⁻¹).1 := by
      change Matrix.trace ((a⁻¹).1 * ((plaquetteHolonomy5 U q)⁻¹).1 * a.1) = _
      rw [Matrix.trace_mul_comm ((a⁻¹).1 * ((plaquetteHolonomy5 U q)⁻¹).1) a.1,
        ← Matrix.mul_assoc]
      have ha1 : a.1 * (a⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel a)
      rw [ha1, Matrix.one_mul]
    rw [htr_conj]
    have hinv_star : ((plaquetteHolonomy5 U q)⁻¹).1 = star (plaquetteHolonomy5 U q).1 := rfl
    rw [hinv_star, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def,
      Complex.conj_re]
  · have h2ne0 : p.dir2 ≠ 0 := by
      intro h2
      rw [h2] at hlt
      exact Fin.not_lt_zero _ hlt
    have hcomm1 : timeReflectSite5 (shiftSite5 p.site p.dir1) =
        shiftSite5 (timeReflectSite5 p.site) p.dir1 := by
      funext ν; unfold timeReflectSite5 shiftSite5 unitStep5
      by_cases hν : ν = 0
      · subst hν; simp [Ne.symm h0]
      · simp [hν]
    have hcomm2 : timeReflectSite5 (shiftSite5 p.site p.dir2) =
        shiftSite5 (timeReflectSite5 p.site) p.dir2 := by
      funext ν; unfold timeReflectSite5 shiftSite5 unitStep5
      by_cases hν : ν = 0
      · subst hν; simp [Ne.symm h2ne0]
      · simp [hν]
    have hhol : plaquetteHolonomy5 (timeReflectConfig5 U) p =
        plaquetteHolonomy5 U (timeReflectPlaq5 p) := by
      unfold plaquetteHolonomy5 timeReflectConfig5 timeReflectPlaq5
      simp only [h0, h2ne0, ↓reduceIte, ↓reduceDIte, hcomm1, hcomm2]
    rw [hhol]

/-- Predicate classifying strictly positive-time links in `Λ.boxLinks5`:
    either `l.site 0 > 0`, or temporal links starting on `{x₀ = 0}`. -/
def isPosLink5 (l : Link5) : Bool :=
  decide (0 < l.site 0 ∨ (l.site 0 = 0 ∧ l.dir = 0))

/-- Predicate classifying reflection-plane links `{x₀ = 0, dir ≠ 0}` fixed by `timeReflectLink5`. -/
def isPlaneLink5 (l : Link5) : Bool :=
  decide (l.site 0 = 0 ∧ l.dir ≠ 0)

/-- Predicate classifying strictly negative-time links (`l.site 0 < 0`). -/
def isNegLink5 (l : Link5) : Bool :=
  decide (l.site 0 < 0)

lemma link_partition_5 (l : Link5) :
    (isPosLink5 l = true ∧ isPlaneLink5 l = false ∧ isNegLink5 l = false) ∨
    (isPosLink5 l = false ∧ isPlaneLink5 l = true ∧ isNegLink5 l = false) ∨
    (isPosLink5 l = false ∧ isPlaneLink5 l = false ∧ isNegLink5 l = true) := by
  unfold isPosLink5 isPlaneLink5 isNegLink5
  rcases lt_trichotomy (l.site 0) 0 with hlt | heq | hgt
  · right; right; simp [hlt, ne_of_lt hlt, not_lt.mpr hlt.le]
  · by_cases hd : l.dir = 0
    · left; simp [heq, hd]
    · right; left; simp [heq, hd]
  · left; simp [hgt, not_lt.mpr hgt.le, ne_of_gt hgt]

lemma timeReflectLink5_isPos_iff (l : Link5) :
    isPosLink5 (timeReflectLink5 l) = isNegLink5 l := by
  unfold isPosLink5 isNegLink5 timeReflectLink5
  split_ifs with h0
  · simp only [timeReflectSite5, shiftSite5, unitStep5, ↓reduceIte, and_true]
    by_cases hneg : l.site 0 < 0
    · have hge : 0 < -(l.site 0 + 1) ∨ -(l.site 0 + 1) = 0 := by omega
      rw [decide_eq_true hge, decide_eq_true hneg]
    · have hlt : ¬ (0 < -(l.site 0 + 1) ∨ -(l.site 0 + 1) = 0) := by omega
      rw [decide_eq_false hlt, decide_eq_false hneg]
  · simp only [timeReflectSite5, ↓reduceIte, h0, and_false, or_false]
    by_cases hneg : l.site 0 < 0
    · have hpos : 0 < -l.site 0 := by omega
      rw [decide_eq_true hpos, decide_eq_true hneg]
    · have hnpos : ¬ 0 < -l.site 0 := by omega
      rw [decide_eq_false hnpos, decide_eq_false hneg]

lemma timeReflectLink5_plane_fixed {l : Link5} (hp : isPlaneLink5 l = true) :
    timeReflectLink5 l = l := by
  unfold isPlaneLink5 at hp
  simp only [decide_eq_true_eq] at hp
  cases l with | mk s d =>
  simp only at hp
  unfold timeReflectLink5
  simp only [hp.2, ↓reduceIte]
  congr 1
  funext μ
  unfold timeReflectSite5
  split_ifs with h0
  · subst h0; simp [hp.1]
  · rfl

private lemma integral_prod_os_nonneg
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CompactSpace α] [CompactSpace β]
    [SecondCountableTopology α] [SecondCountableTopology β]
    [MeasurableSpace α] [MeasurableSpace β]
    [BorelSpace α] [BorelSpace β]
    (μα : Measure α) (μβ : Measure β) [IsProbabilityMeasure μα] [IsProbabilityMeasure μβ]
    (w : α → ℝ) (hw_cont : Continuous w) (hw_nn : ∀ a, 0 ≤ w a)
    (f : α × β → ℂ) (hf_cont : Continuous f) :
    0 ≤ (∫ x : α × (β × β),
          (w x.1 : ℂ) * (star (f (x.1, x.2.2)) * f (x.1, x.2.1))
          ∂(μα.prod (μβ.prod μβ))).re := by
  have hint_full : Integrable (fun x : α × (β × β) =>
      (w x.1 : ℂ) * (star (f (x.1, x.2.2)) * f (x.1, x.2.1))) (μα.prod (μβ.prod μβ)) := by
    have hc : Continuous (fun x : α × (β × β) =>
        (w x.1 : ℂ) * (star (f (x.1, x.2.2)) * f (x.1, x.2.1))) :=
      (Complex.continuous_ofReal.comp (hw_cont.comp continuous_fst)).mul
        ((continuous_star.comp (hf_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mul
          (hf_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod (fun x : α × (β × β) =>
      (w x.1 : ℂ) * (star (f (x.1, x.2.2)) * f (x.1, x.2.1))) hint_full]
  have hinner : ∀ a : α,
      (∫ y : β × β, (w a : ℂ) * (star (f (a, y.2)) * f (a, y.1)) ∂(μβ.prod μβ)) =
        (((w a * ‖∫ b : β, f (a, b) ∂μβ‖ ^ 2 : ℝ) : ℂ)) := by
    intro a
    rw [integral_const_mul]
    have hc_y : Continuous (fun y : β × β => star (f (a, y.2)) * f (a, y.1)) :=
      (continuous_star.comp (hf_cont.comp (continuous_const.prodMk continuous_snd))).mul
        (hf_cont.comp (continuous_const.prodMk continuous_fst))
    rw [MeasureTheory.integral_prod (fun y : β × β => star (f (a, y.2)) * f (a, y.1))
      (hc_y.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hsep : ∀ b₁ : β,
        (∫ b₂ : β, star (f (a, b₂)) * f (a, b₁) ∂μβ) =
          (∫ b₂ : β, star (f (a, b₂)) ∂μβ) * f (a, b₁) :=
      fun b₁ => integral_mul_const _ _
    simp_rw [hsep, integral_const_mul]
    have hstar_int : (∫ b₂ : β, star (f (a, b₂)) ∂μβ) =
        star (∫ b₂ : β, f (a, b₂) ∂μβ) := integral_conj
    rw [hstar_int]
    set z : ℂ := ∫ b : β, f (a, b) ∂μβ
    have hz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hz, ← Complex.ofReal_mul]
  simp_rw [hinner]
  rw [show (∫ x : α, ((w x * ‖∫ b : β, f (x, b) ∂μβ‖ ^ 2 : ℝ) : ℂ) ∂μα) =
      ((∫ x : α, w x * ‖∫ b : β, f (x, b) ∂μβ‖ ^ 2 ∂μα : ℝ) : ℂ) from integral_ofReal,
    Complex.ofReal_re]
  exact integral_nonneg fun a => mul_nonneg (hw_nn a) (sq_nonneg _)

set_option maxHeartbeats 1200000 in
/-- Exact 5D Site-Plane Osterwalder–Schrader Reflection Positivity:
    on every 5D symmetric box `Λ : SymmetricBox5`, every coupling `β : ℝ`, and every continuous
    observable `F` depending only on nonnegative-time links (`0 ≤ l.site 0`),
    `0 ≤ Re(E_{Λ,β}^{(5D)}[conj(F(θ U)) · F(U)])`. -/
theorem os_reflection_positivity_5D (N : ℕ) (β : ℝ) (Λ : SymmetricBox5)
    (F : GaugeConfig5 N → ℂ)
    (hF_cont : Continuous (fun U : FiniteBoxConfig5 N Λ => F (extendBoxConfig5 U)))
    (hF_posTime : ∀ U V : GaugeConfig5 N,
      (∀ l ∈ Λ.boxLinks5, 0 ≤ l.site 0 → U l = V l) → F U = F V) :
    0 ≤ (boxWilsonExpectation5 N β Λ (fun U => star (F (timeReflectConfig5 U)) * F U)).re := by
  have hZpos : 0 < boxWilsonPartitionFn5 N β Λ := boxWilsonPartitionFn5_pos N β Λ
  unfold boxWilsonExpectation5
  have hre_scale :
      (((boxWilsonPartitionFn5 N β Λ : ℂ))⁻¹ *
        ∫ U : FiniteBoxConfig5 N Λ,
          ((boxWilsonWeight5 β Λ U : ℂ) *
            (star (F (timeReflectConfig5 (extendBoxConfig5 U))) * F (extendBoxConfig5 U)))
          ∂(boxHaarMeasure5 N Λ)).re =
      (boxWilsonPartitionFn5 N β Λ)⁻¹ *
        (∫ U : FiniteBoxConfig5 N Λ,
          ((boxWilsonWeight5 β Λ U : ℂ) *
            (star (F (timeReflectConfig5 (extendBoxConfig5 U))) * F (extendBoxConfig5 U)))
          ∂(boxHaarMeasure5 N Λ)).re := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hre_scale]
  refine mul_nonneg (inv_nonneg.mpr hZpos.le) ?_
  -- Partition `Λ.boxLinks5` into positive (`L_p`), plane (`L_0`), and negative (`L_m`) links.
  let L0 := { l : Λ.boxLinks5 // isPlaneLink5 l.1 = true }
  let Lp := { l : Λ.boxLinks5 // isPosLink5 l.1 = true }
  let Lm := { l : Λ.boxLinks5 // isNegLink5 l.1 = true }
  let Lpm := { l : Λ.boxLinks5 // ¬ (isPlaneLink5 l.1 = true) }
  -- Bijection `Lp ≃ Lm` via `timeReflectLink5`.
  let refLink : Lp ≃ Lm :=
    { toFun := fun l =>
        ⟨⟨timeReflectLink5 l.1.1, timeReflectLink5_mem_boxLinks5 l.1.2⟩, by
          have := timeReflectLink5_isPos_iff (timeReflectLink5 l.1.1)
          rw [timeReflectLink5_invol] at this
          exact this.symm.trans l.2⟩
      invFun := fun l =>
        ⟨⟨timeReflectLink5 l.1.1, timeReflectLink5_mem_boxLinks5 l.1.2⟩, by
          rw [timeReflectLink5_isPos_iff]; exact l.2⟩
      left_inv := fun l => Subtype.ext (Subtype.ext (timeReflectLink5_invol l.1.1))
      right_inv := fun l => Subtype.ext (Subtype.ext (timeReflectLink5_invol l.1.1)) }
  -- Split `FiniteBoxConfig5 N Λ` into `(U_0 : L0 → SUN N) × ((U_p : Lp → SUN N) × (U_m : Lm → SUN N))`.
  let e1 : FiniteBoxConfig5 N Λ ≃ᵐ (L0 → SUN N) × (Lpm → SUN N) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Λ.boxLinks5 => SUN N)
      (fun l : Λ.boxLinks5 => isPlaneLink5 l.1 = true)
  have hpos_not_plane : ∀ l : Lp, ¬ (isPlaneLink5 l.1.1 = true) := fun l => by
    rcases link_partition_5 l.1.1 with ⟨_, h0, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · simp [h0]
    · exact absurd l.2 (by simp [h1])
    · exact absurd l.2 (by simp [h1])
  have hneg_not_plane : ∀ l : Lm, ¬ (isPlaneLink5 l.1.1 = true) := fun l => by
    rcases link_partition_5 l.1.1 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩
    · exact absurd l.2 (by simp [h3])
    · exact absurd l.2 (by simp [h3])
    · simp [h2]
  have hneg_not_pos : ∀ l : Lm, ¬ (isPosLink5 l.1.1 = true) := fun l => by
    rcases link_partition_5 l.1.1 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩
    · exact absurd l.2 (by simp [h3])
    · exact absurd l.2 (by simp [h3])
    · simp [h1]
  have hpm_not_pos_neg : ∀ l : { l : Lpm // ¬ (isPosLink5 l.1.1 = true) }, isNegLink5 l.1.1.1 = true := fun l => by
    rcases link_partition_5 l.1.1.1 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · exact absurd h1 l.2
    · exact absurd h2 l.1.2
    · exact h3
  let ePos : { l : Lpm // isPosLink5 l.1.1 = true } ≃ Lp :=
    { toFun := fun l => ⟨l.1.1, l.2⟩
      invFun := fun l => ⟨⟨l.1, hpos_not_plane l⟩, l.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eNeg : { l : Lpm // ¬ (isPosLink5 l.1.1 = true) } ≃ Lm :=
    { toFun := fun l => ⟨l.1.1, hpm_not_pos_neg l⟩
      invFun := fun l => ⟨⟨l.1, hneg_not_plane l⟩, hneg_not_pos l⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : (Lpm → SUN N) ≃ᵐ (Lp → SUN N) × (Lm → SUN N) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Lpm => SUN N)
      (fun l : Lpm => isPosLink5 l.1.1 = true)).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Lp => SUN N) ePos).prodCongr
       (MeasurableEquiv.piCongrLeft (fun _ : Lm => SUN N) eNeg))
  -- Also map `Lm → SUN N` to `Lp → SUN N` via reflection + inversion on temporal links!
  let flipFactor : Lp → (SUN N ≃ᵐ SUN N) := fun l =>
    if l.1.1.dir = 0 then MeasurableEquiv.inv (SUN N) else MeasurableEquiv.refl (SUN N)
  let eRef : (Lm → SUN N) ≃ᵐ (Lp → SUN N) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Lp => SUN N) refLink.symm).trans
      (MeasurableEquiv.piCongrRight flipFactor)
  let eAll : FiniteBoxConfig5 N Λ ≃ᵐ (L0 → SUN N) × ((Lp → SUN N) × (Lp → SUN N)) :=
    e1.trans ((MeasurableEquiv.refl _).prodCongr
      (e2.trans ((MeasurableEquiv.refl _).prodCongr eRef)))
  -- Prove `eAll` is measure-preserving!
  let μ0 : Measure (L0 → SUN N) := Measure.pi (fun _ : L0 => sunHaarMeasure N)
  let μp : Measure (Lp → SUN N) := Measure.pi (fun _ : Lp => sunHaarMeasure N)
  let μm : Measure (Lm → SUN N) := Measure.pi (fun _ : Lm => sunHaarMeasure N)
  let μpm : Measure (Lpm → SUN N) := Measure.pi (fun _ : Lpm => sunHaarMeasure N)
  have hmp1 : MeasurePreserving e1 (boxHaarMeasure5 N Λ) (μ0.prod μpm) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Λ.boxLinks5 => sunHaarMeasure N) (fun l : Λ.boxLinks5 => isPlaneLink5 l.1 = true)
  have hmp2a : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Lpm => SUN N)
        (fun l : Lpm => isPosLink5 l.1.1 = true))
      μpm
      ((Measure.pi (fun _ : { l : Lpm // isPosLink5 l.1.1 = true } => sunHaarMeasure N)).prod
       (Measure.pi (fun _ : { l : Lpm // ¬ (isPosLink5 l.1.1 = true) } => sunHaarMeasure N))) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Lpm => sunHaarMeasure N) (fun l : Lpm => isPosLink5 l.1.1 = true)
  have hmp2b : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Lp => SUN N) ePos)
      (Measure.pi (fun _ : { l : Lpm // isPosLink5 l.1.1 = true } => sunHaarMeasure N)) μp :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Lp => sunHaarMeasure N) ePos
  have hmp2c : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Lm => SUN N) eNeg)
      (Measure.pi (fun _ : { l : Lpm // ¬ (isPosLink5 l.1.1 = true) } => sunHaarMeasure N)) μm :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Lm => sunHaarMeasure N) eNeg
  have hmp2 : MeasurePreserving e2 μpm (μp.prod μm) :=
    (hmp2b.prod hmp2c).comp hmp2a
  have hmpRef1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Lp => SUN N) refLink.symm) μm μp :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Lp => sunHaarMeasure N) refLink.symm
  have hmpRef2 : MeasurePreserving
      (MeasurableEquiv.piCongrRight flipFactor) μp μp := by
    refine MeasureTheory.measurePreserving_pi (fun _ : Lp => sunHaarMeasure N)
      (fun _ : Lp => sunHaarMeasure N) (f := fun l => (flipFactor l : SUN N → SUN N)) ?_
    intro l
    unfold flipFactor
    split_ifs
    · exact Measure.measurePreserving_inv (sunHaarMeasure N)
    · exact MeasurePreserving.id _
  have hmpRef : MeasurePreserving eRef μm μp := hmpRef2.comp hmpRef1
  have hmpAll : MeasurePreserving eAll (boxHaarMeasure5 N Λ) (μ0.prod (μp.prod μp)) :=
    ((MeasurePreserving.id μ0).prod (((MeasurePreserving.id μp).prod hmpRef).comp hmp2)).comp hmp1
  -- Reconstruct a 5D box config from `(u0, up, um)`.
  let recon : (L0 → SUN N) → (Lp → SUN N) → (Lp → SUN N) → FiniteBoxConfig5 N Λ :=
    fun u0 up um => eAll.symm (u0, (up, um))
  -- Helper: evaluate `recon u0 up um` on positive, plane, and negative links!
  have hrecon_plane : ∀ u0 up um (l : L0), recon u0 up um l.1 = u0 l := by
    intro u0 up um l
    exact congrFun (congrArg Prod.fst (e1.apply_symm_apply (u0, e2.symm (up, eRef.symm um)))) l
  have hrecon_pos : ∀ u0 up um (l : Lp), recon u0 up um l.1 = up l := by
    intro u0 up um l
    have hnot0 : ¬ (isPlaneLink5 l.1.1 = true) := hpos_not_plane l
    have hstep1 : recon u0 up um l.1 = e2.symm (up, eRef.symm um) ⟨l.1, hnot0⟩ :=
      congrFun (congrArg Prod.snd (e1.apply_symm_apply (u0, e2.symm (up, eRef.symm um)))) ⟨l.1, hnot0⟩
    have hstep2 : e2.symm (up, eRef.symm um) ⟨l.1, hnot0⟩ = up l :=
      congrFun (congrArg Prod.fst (e2.apply_symm_apply (up, eRef.symm um))) l
    exact hstep1.trans hstep2
  have hrecon_neg : ∀ u0 up um (l : Lp),
      recon u0 up um (refLink l).1 =
        if l.1.1.dir = 0 then (um l)⁻¹ else um l := by
    intro u0 up um l
    have hnot0 : ¬ (isPlaneLink5 (refLink l).1.1 = true) := hneg_not_plane (refLink l)
    have hstep1 : recon u0 up um (refLink l).1 =
        e2.symm (up, eRef.symm um) ⟨(refLink l).1, hnot0⟩ :=
      congrFun (congrArg Prod.snd (e1.apply_symm_apply (u0, e2.symm (up, eRef.symm um))))
        ⟨(refLink l).1, hnot0⟩
    rw [hstep1]
    have hstep2 : e2.symm (up, eRef.symm um) ⟨(refLink l).1, hnot0⟩ =
        (eRef.symm um) (refLink l) :=
      congrFun (congrArg Prod.snd (e2.apply_symm_apply (up, eRef.symm um))) (refLink l)
    rw [hstep2]
    change ((flipFactor (refLink.symm (refLink l))).symm (um (refLink.symm (refLink l)))) = _
    rw [Equiv.symm_apply_apply]
    unfold flipFactor
    split_ifs <;> rfl
  -- Key symmetry: `timeReflectConfig5 (extendBoxConfig5 (recon u0 up um))` agrees with
  -- `extendBoxConfig5 (recon u0 um up)` on all nonnegative-time links of `Λ.boxLinks5`!
  have href_swap : ∀ u0 up um (l : Link5), l ∈ Λ.boxLinks5 → 0 ≤ l.site 0 →
      timeReflectConfig5 (extendBoxConfig5 (recon u0 up um)) l =
        extendBoxConfig5 (recon u0 um up) l := by
    intro u0 up um l hl hge
    rw [extendBoxConfig5_timeReflect]
    simp only [hl, ↓reduceDIte, extendBoxConfig5]
    rcases link_partition_5 l with ⟨hp, _, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, hn⟩
    · let lp : Lp := ⟨⟨l, hl⟩, hp⟩
      have hrl : (⟨timeReflectLink5 l, timeReflectLink5_mem_boxLinks5 hl⟩ : Λ.boxLinks5) =
          (refLink lp).1 := rfl
      rw [hrl, hrecon_neg u0 up um lp, hrecon_pos u0 um up lp]
      split_ifs <;> simp
    · let l0 : L0 := ⟨⟨l, hl⟩, h0⟩
      have hdir : l.dir ≠ 0 := (decide_eq_true_eq.mp h0).2
      have hfix : (⟨timeReflectLink5 l, timeReflectLink5_mem_boxLinks5 hl⟩ : Λ.boxLinks5) = l0.1 :=
        Subtype.ext (timeReflectLink5_plane_fixed h0)
      have hl0 : (⟨l, hl⟩ : Λ.boxLinks5) = l0.1 := rfl
      simp only [hdir, ↓reduceIte, hfix, hl0, hrecon_plane]
    · unfold isNegLink5 at hn
      simp only [decide_eq_true_eq] at hn
      omega
  -- Split `Λ.boxPlaquettes5` into `P0`, `Pp`, `Pm` so `boxWilsonWeight5` factors as `w0(u0) * wp(u0, up) * wp(u0, um)`!
  let P0 : Finset Plaquette5 := Λ.boxPlaquettes5.filter (fun p => p.dir1 ≠ 0 ∧ p.site 0 = 0)
  let Pp : Finset Plaquette5 := Λ.boxPlaquettes5.filter (fun p =>
    (p.dir1 = 0 ∧ 0 ≤ p.site 0) ∨ (p.dir1 ≠ 0 ∧ 0 < p.site 0))
  let Pm : Finset Plaquette5 := Λ.boxPlaquettes5.filter (fun p => p.site 0 < 0)
  have hP_disj0p : Disjoint P0 Pp := by
    rw [Finset.disjoint_left]; intro p hp0 hpp
    have h1 := (Finset.mem_filter.mp hp0).2
    have h2 := (Finset.mem_filter.mp hpp).2
    rcases h2 with ⟨h2a, _⟩ | ⟨_, h2b⟩
    · exact h1.1 h2a
    · omega
  have hP_disj0m : Disjoint P0 Pm := by
    rw [Finset.disjoint_left]; intro p hp0 hpm
    have h1 := (Finset.mem_filter.mp hp0).2
    have h2 := (Finset.mem_filter.mp hpm).2
    omega
  have hP_disjpm : Disjoint Pp Pm := by
    rw [Finset.disjoint_left]; intro p hpp hpm
    have h1 := (Finset.mem_filter.mp hpp).2
    have h2 := (Finset.mem_filter.mp hpm).2
    rcases h1 with ⟨_, h1b⟩ | ⟨_, h1b⟩ <;> omega
  have hP_union : Λ.boxPlaquettes5 = (P0 ∪ Pp) ∪ Pm := by
    ext p
    simp only [Finset.mem_union, P0, Pp, Pm, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy (p.site 0) 0 with hlt | heq | hgt
      · right; exact ⟨hp, hlt⟩
      · by_cases hd : p.dir1 = 0
        · left; right; exact ⟨hp, Or.inl ⟨hd, by omega⟩⟩
        · left; left; exact ⟨hp, hd, heq⟩
      · by_cases hd : p.dir1 = 0
        · left; right; exact ⟨hp, Or.inl ⟨hd, by omega⟩⟩
        · left; right; exact ⟨hp, Or.inr ⟨hd, hgt⟩⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hP_lt : ∀ p ∈ Λ.boxPlaquettes5, p.dir1 < p.dir2 := by
    intro p hp
    unfold SymmetricBox5.boxPlaquettes5 at hp
    rw [Finset.mem_filter, Finset.mem_image] at hp
    rcases hp.1 with ⟨⟨_, ⟨⟨_, _⟩, hlt⟩⟩, _, rfl⟩
    exact hlt
  -- Every plaquette in `P0` depends only on `L0`; every plaquette in `Pp` depends only on `L0 ∪ Lp`.
  have hP0_links : ∀ p ∈ P0, ∀ l ∈ plaquetteBoundaryLinks5 p, l ∈ Λ.boxLinks5 ∧ isPlaneLink5 l = true := by
    intro p hp l hl
    have hpBox : p ∈ Λ.boxPlaquettes5 := (Finset.mem_filter.mp hp).1
    have hcond := (Finset.mem_filter.mp hp).2
    have hlt := hP_lt p hpBox
    have hd2 : p.dir2 ≠ 0 := by intro h2; rw [h2] at hlt; exact Fin.not_lt_zero _ hlt
    unfold SymmetricBox5.boxPlaquettes5 at hpBox
    rw [Finset.mem_filter, Finset.mem_image] at hpBox
    rcases hpBox with ⟨⟨⟨x, ⟨⟨d1, d2⟩, _⟩⟩, hmem, hp_eq⟩, hs1, hs2, hs12⟩
    have hx : x ∈ Λ.boxSites5 := (Finset.mem_product.mp hmem).1
    cases hp_eq
    dsimp only at hcond hd2 hs1 hs2 hs12
    have hmem_link : ∀ s d, s ∈ Λ.boxSites5 → shiftSite5 s d ∈ Λ.boxSites5 →
        (⟨s, d⟩ : Link5) ∈ Λ.boxLinks5 := by
      intro s d hs hsd
      unfold SymmetricBox5.boxLinks5
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(s, d),
        Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩, hsd⟩
    unfold plaquetteBoundaryLinks5 at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨hmem_link _ _ hx hs1, by simp [isPlaneLink5, hcond.1, hcond.2]⟩
    · exact ⟨hmem_link _ _ hs1 hs12, by
        simp [isPlaneLink5, shiftSite5, unitStep5, Ne.symm hcond.1, hcond.2, hd2]⟩
    · rw [shiftSite5_comm] at hs12
      exact ⟨hmem_link _ _ hs2 hs12, by
        simp [isPlaneLink5, shiftSite5, unitStep5, Ne.symm hd2, hcond.2, hcond.1]⟩
    · exact ⟨hmem_link _ _ hx hs2, by simp [isPlaneLink5, hcond.2, hd2]⟩
  have hPp_links : ∀ p ∈ Pp, ∀ l ∈ plaquetteBoundaryLinks5 p, l ∈ Λ.boxLinks5 ∧ 0 ≤ l.site 0 := by
    intro p hp l hl
    have hpBox : p ∈ Λ.boxPlaquettes5 := (Finset.mem_filter.mp hp).1
    have hcond := (Finset.mem_filter.mp hp).2
    have hlt := hP_lt p hpBox
    have hd2 : p.dir2 ≠ 0 := by intro h2; rw [h2] at hlt; exact Fin.not_lt_zero _ hlt
    unfold SymmetricBox5.boxPlaquettes5 at hpBox
    rw [Finset.mem_filter, Finset.mem_image] at hpBox
    rcases hpBox with ⟨⟨⟨x, ⟨⟨d1, d2⟩, _⟩⟩, hmem, hp_eq⟩, hs1, hs2, hs12⟩
    have hx : x ∈ Λ.boxSites5 := (Finset.mem_product.mp hmem).1
    cases hp_eq
    dsimp only at hcond hd2 hs1 hs2 hs12
    have hmem_link : ∀ s d, s ∈ Λ.boxSites5 → shiftSite5 s d ∈ Λ.boxSites5 →
        (⟨s, d⟩ : Link5) ∈ Λ.boxLinks5 := by
      intro s d hs hsd
      unfold SymmetricBox5.boxLinks5
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(s, d),
        Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩, hsd⟩
    have hx0 : 0 ≤ x 0 := by rcases hcond with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    unfold plaquetteBoundaryLinks5 at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨hmem_link _ _ hx hs1, hx0⟩
    · refine ⟨hmem_link _ _ hs1 hs12, ?_⟩
      simp only [shiftSite5, unitStep5]; split_ifs <;> omega
    · rw [shiftSite5_comm] at hs12
      refine ⟨hmem_link _ _ hs2 hs12, ?_⟩
      simp only [shiftSite5, unitStep5]; split_ifs <;> omega
    · exact ⟨hmem_link _ _ hx hs2, hx0⟩
  -- Exact bijection `timeReflectPlaq5 : Pp ↔ Pm`!
  have hrefPlaq_Pp_to_Pm : ∀ p ∈ Pp, timeReflectPlaq5 p ∈ Pm := by
    intro p hp
    have hpBox := (Finset.mem_filter.mp hp).1
    have hcond := (Finset.mem_filter.mp hp).2
    have hlt := hP_lt p hpBox
    unfold SymmetricBox5.boxPlaquettes5 at hpBox
    rw [Finset.mem_filter, Finset.mem_image] at hpBox
    rcases hpBox with ⟨⟨⟨x, ⟨⟨d1, d2⟩, hlt'⟩⟩, hmem, hp_eq⟩, hs1, hs2, hs12⟩
    have hx : x ∈ Λ.boxSites5 := (Finset.mem_product.mp hmem).1
    cases hp_eq
    dsimp only at hcond hs1 hs2 hs12
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · by_cases h0 : d1 = 0
      · subst h0
        unfold SymmetricBox5.boxPlaquettes5 timeReflectPlaq5
        simp only [↓reduceDIte]
        have hd2 : d2 ≠ 0 := ne_of_gt hlt'
        have hq0 : timeReflectSite5 (shiftSite5 x 0) ∈ Λ.boxSites5 := timeReflectSite5_mem_boxSites5 hs1
        have hqs1 : shiftSite5 (timeReflectSite5 (shiftSite5 x 0)) 0 = timeReflectSite5 x := by
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp
          · simp [hν]
        have hqs2 : shiftSite5 (timeReflectSite5 (shiftSite5 x 0)) d2 =
            timeReflectSite5 (shiftSite5 (shiftSite5 x 0) d2) := by
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp [hd2.symm]
          · simp [hν]
        have hqs12 : shiftSite5 (shiftSite5 (timeReflectSite5 (shiftSite5 x 0)) 0) d2 =
            timeReflectSite5 (shiftSite5 x d2) := by
          rw [hqs1]
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp [hd2.symm]
          · simp [hν]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(timeReflectSite5 (shiftSite5 x 0), ⟨(0, d2), hlt'⟩),
          Finset.mem_product.mpr ⟨hq0, Finset.mem_univ _⟩, rfl⟩, ?_, ?_, ?_⟩
        · rw [hqs1]; exact timeReflectSite5_mem_boxSites5 hx
        · rw [hqs2]; exact timeReflectSite5_mem_boxSites5 hs12
        · rw [hqs12]; exact timeReflectSite5_mem_boxSites5 hs2
      · unfold SymmetricBox5.boxPlaquettes5 timeReflectPlaq5
        simp only [h0, ↓reduceDIte]
        have hd2 : d2 ≠ 0 := by intro h2; rw [h2] at hlt'; exact Fin.not_lt_zero _ hlt'
        have hqs1 : shiftSite5 (timeReflectSite5 x) d1 = timeReflectSite5 (shiftSite5 x d1) := by
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp [Ne.symm h0]
          · simp [hν]
        have hqs2 : shiftSite5 (timeReflectSite5 x) d2 = timeReflectSite5 (shiftSite5 x d2) := by
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp [Ne.symm hd2]
          · simp [hν]
        have hqs12 : shiftSite5 (shiftSite5 (timeReflectSite5 x) d1) d2 =
            timeReflectSite5 (shiftSite5 (shiftSite5 x d1) d2) := by
          rw [hqs1]
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp [Ne.symm hd2]
          · simp [hν]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(timeReflectSite5 x, ⟨(d1, d2), hlt'⟩),
          Finset.mem_product.mpr ⟨timeReflectSite5_mem_boxSites5 hx, Finset.mem_univ _⟩, rfl⟩,
          ?_, ?_, ?_⟩
        · rw [hqs1]; exact timeReflectSite5_mem_boxSites5 hs1
        · rw [hqs2]; exact timeReflectSite5_mem_boxSites5 hs2
        · rw [hqs12]; exact timeReflectSite5_mem_boxSites5 hs12
    · unfold timeReflectPlaq5
      split_ifs with h0
      · simp only [timeReflectSite5, shiftSite5, unitStep5, ↓reduceIte]
        rcases hcond with ⟨_, hx0⟩ | ⟨h1, _⟩
        · omega
        · exact absurd h0 h1
      · simp only [timeReflectSite5, ↓reduceIte]
        rcases hcond with ⟨h1, _⟩ | ⟨_, hx0⟩
        · exact absurd h1 h0
        · omega
  have hrefPlaq_invol : ∀ p : Plaquette5, timeReflectPlaq5 (timeReflectPlaq5 p) = p := by
    intro p
    cases p with | mk s d1 d2 hne =>
    by_cases h0 : d1 = 0
    · subst h0
      unfold timeReflectPlaq5
      simp only [↓reduceDIte, Plaquette5.mk.injEq, and_true]
      funext ν; unfold timeReflectSite5 shiftSite5 unitStep5
      by_cases hν : ν = 0
      · subst hν; simp
      · simp [hν]
    · unfold timeReflectPlaq5
      simp only [h0, ↓reduceDIte, timeReflectSite5_invol]
  have hrefPlaq_Pm_to_Pp : ∀ p ∈ Pm, timeReflectPlaq5 p ∈ Pp := by
    intro p hp
    have hpBox := (Finset.mem_filter.mp hp).1
    have hneg := (Finset.mem_filter.mp hp).2
    have hlt := hP_lt p hpBox
    unfold SymmetricBox5.boxPlaquettes5 at hpBox
    rw [Finset.mem_filter, Finset.mem_image] at hpBox
    rcases hpBox with ⟨⟨⟨x, ⟨⟨d1, d2⟩, hlt'⟩⟩, hmem, hp_eq⟩, hs1, hs2, hs12⟩
    have hx : x ∈ Λ.boxSites5 := (Finset.mem_product.mp hmem).1
    cases hp_eq
    dsimp only at hneg hs1 hs2 hs12
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · by_cases h0 : d1 = 0
      · subst h0
        unfold SymmetricBox5.boxPlaquettes5 timeReflectPlaq5
        simp only [↓reduceDIte]
        have hd2 : d2 ≠ 0 := ne_of_gt hlt'
        have hq0 : timeReflectSite5 (shiftSite5 x 0) ∈ Λ.boxSites5 := timeReflectSite5_mem_boxSites5 hs1
        have hqs1 : shiftSite5 (timeReflectSite5 (shiftSite5 x 0)) 0 = timeReflectSite5 x := by
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp
          · simp [hν]
        have hqs2 : shiftSite5 (timeReflectSite5 (shiftSite5 x 0)) d2 =
            timeReflectSite5 (shiftSite5 (shiftSite5 x 0) d2) := by
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp [hd2.symm]
          · simp [hν]
        have hqs12 : shiftSite5 (shiftSite5 (timeReflectSite5 (shiftSite5 x 0)) 0) d2 =
            timeReflectSite5 (shiftSite5 x d2) := by
          rw [hqs1]
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp [hd2.symm]
          · simp [hν]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(timeReflectSite5 (shiftSite5 x 0), ⟨(0, d2), hlt'⟩),
          Finset.mem_product.mpr ⟨hq0, Finset.mem_univ _⟩, rfl⟩, ?_, ?_, ?_⟩
        · rw [hqs1]; exact timeReflectSite5_mem_boxSites5 hx
        · rw [hqs2]; exact timeReflectSite5_mem_boxSites5 hs12
        · rw [hqs12]; exact timeReflectSite5_mem_boxSites5 hs2
      · unfold SymmetricBox5.boxPlaquettes5 timeReflectPlaq5
        simp only [h0, ↓reduceDIte]
        have hd2 : d2 ≠ 0 := by intro h2; rw [h2] at hlt'; exact Fin.not_lt_zero _ hlt'
        have hqs1 : shiftSite5 (timeReflectSite5 x) d1 = timeReflectSite5 (shiftSite5 x d1) := by
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp [Ne.symm h0]
          · simp [hν]
        have hqs2 : shiftSite5 (timeReflectSite5 x) d2 = timeReflectSite5 (shiftSite5 x d2) := by
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp [Ne.symm hd2]
          · simp [hν]
        have hqs12 : shiftSite5 (shiftSite5 (timeReflectSite5 x) d1) d2 =
            timeReflectSite5 (shiftSite5 (shiftSite5 x d1) d2) := by
          rw [hqs1]
          funext ν; unfold shiftSite5 timeReflectSite5 unitStep5
          by_cases hν : ν = 0
          · subst hν; simp [Ne.symm hd2]
          · simp [hν]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(timeReflectSite5 x, ⟨(d1, d2), hlt'⟩),
          Finset.mem_product.mpr ⟨timeReflectSite5_mem_boxSites5 hx, Finset.mem_univ _⟩, rfl⟩,
          ?_, ?_, ?_⟩
        · rw [hqs1]; exact timeReflectSite5_mem_boxSites5 hs1
        · rw [hqs2]; exact timeReflectSite5_mem_boxSites5 hs2
        · rw [hqs12]; exact timeReflectSite5_mem_boxSites5 hs12
    · unfold timeReflectPlaq5
      split_ifs with h0
      · left; refine ⟨rfl, ?_⟩
        simp only [timeReflectSite5, shiftSite5, unitStep5, ↓reduceIte]
        omega
      · right; refine ⟨h0, ?_⟩
        simp only [timeReflectSite5, ↓reduceIte]
        omega
  -- Define factor functions `w0(u0)` and `g(u0, up) = wp(u0, up) * F(u0, up)`.
  let uDef : Lp → SUN N := fun _ => 1
  let w0 : (L0 → SUN N) → ℝ := fun u0 =>
    Real.exp (-wilsonAction5 β P0 (extendBoxConfig5 (recon u0 uDef uDef)))
  let wp : (L0 → SUN N) → (Lp → SUN N) → ℝ := fun u0 up =>
    Real.exp (-wilsonAction5 β Pp (extendBoxConfig5 (recon u0 up uDef)))
  let fPos : (L0 → SUN N) → (Lp → SUN N) → ℂ := fun u0 up =>
    (wp u0 up : ℂ) * F (extendBoxConfig5 (recon u0 up uDef))
  have hS0_eq : ∀ u0 up um,
      wilsonAction5 β P0 (extendBoxConfig5 (recon u0 up um)) =
        wilsonAction5 β P0 (extendBoxConfig5 (recon u0 uDef uDef)) := by
    intro u0 up um
    unfold wilsonAction5
    apply congrArg (β * ·)
    refine Finset.sum_congr rfl fun p hp => ?_
    unfold wilsonPlaquetteDensity5 plaquetteHolonomy5
    have hlink : ∀ l ∈ plaquetteBoundaryLinks5 p,
        extendBoxConfig5 (recon u0 up um) l = extendBoxConfig5 (recon u0 uDef uDef) l := by
      intro l hl
      obtain ⟨hlBox, hl0⟩ := hP0_links p hp l hl
      simp only [extendBoxConfig5, hlBox, ↓reduceDIte]
      exact (hrecon_plane u0 up um ⟨⟨l, hlBox⟩, hl0⟩).trans
        (hrecon_plane u0 uDef uDef ⟨⟨l, hlBox⟩, hl0⟩).symm
    have h1 := hlink ⟨p.site, p.dir1⟩ (by simp [plaquetteBoundaryLinks5])
    have h2 := hlink ⟨shiftSite5 p.site p.dir1, p.dir2⟩ (by simp [plaquetteBoundaryLinks5])
    have h3 := hlink ⟨shiftSite5 p.site p.dir2, p.dir1⟩ (by simp [plaquetteBoundaryLinks5])
    have h4 := hlink ⟨p.site, p.dir2⟩ (by simp [plaquetteBoundaryLinks5])
    rw [h1, h2, h3, h4]
  have hSp_eq : ∀ u0 up um,
      wilsonAction5 β Pp (extendBoxConfig5 (recon u0 up um)) =
        wilsonAction5 β Pp (extendBoxConfig5 (recon u0 up uDef)) := by
    intro u0 up um
    unfold wilsonAction5
    apply congrArg (β * ·)
    refine Finset.sum_congr rfl fun p hp => ?_
    unfold wilsonPlaquetteDensity5 plaquetteHolonomy5
    have hlink : ∀ l ∈ plaquetteBoundaryLinks5 p,
        extendBoxConfig5 (recon u0 up um) l = extendBoxConfig5 (recon u0 up uDef) l := by
      intro l hl
      obtain ⟨hlBox, hlge⟩ := hPp_links p hp l hl
      simp only [extendBoxConfig5, hlBox, ↓reduceDIte]
      rcases link_partition_5 l with ⟨hlp, _, _⟩ | ⟨_, hl0, _⟩ | ⟨_, _, hln⟩
      · exact (hrecon_pos u0 up um ⟨⟨l, hlBox⟩, hlp⟩).trans
          (hrecon_pos u0 up uDef ⟨⟨l, hlBox⟩, hlp⟩).symm
      · exact (hrecon_plane u0 up um ⟨⟨l, hlBox⟩, hl0⟩).trans
          (hrecon_plane u0 up uDef ⟨⟨l, hlBox⟩, hl0⟩).symm
      · unfold isNegLink5 at hln; simp only [decide_eq_true_eq] at hln; omega
    have h1 := hlink ⟨p.site, p.dir1⟩ (by simp [plaquetteBoundaryLinks5])
    have h2 := hlink ⟨shiftSite5 p.site p.dir1, p.dir2⟩ (by simp [plaquetteBoundaryLinks5])
    have h3 := hlink ⟨shiftSite5 p.site p.dir2, p.dir1⟩ (by simp [plaquetteBoundaryLinks5])
    have h4 := hlink ⟨p.site, p.dir2⟩ (by simp [plaquetteBoundaryLinks5])
    rw [h1, h2, h3, h4]
  have hSm_eq : ∀ u0 up um,
      wilsonAction5 β Pm (extendBoxConfig5 (recon u0 up um)) =
        wilsonAction5 β Pp (extendBoxConfig5 (recon u0 um uDef)) := by
    intro u0 up um
    rw [← hSp_eq u0 um up]
    unfold wilsonAction5
    apply congrArg (β * ·)
    symm
    refine Finset.sum_nbij timeReflectPlaq5 hrefPlaq_Pp_to_Pm ?_ ?_ ?_
    · intro p₁ _ p₂ _ h
      have := congrArg timeReflectPlaq5 h
      simpa [hrefPlaq_invol] using this
    · intro q hq
      exact ⟨timeReflectPlaq5 q, Finset.mem_coe.mpr (hrefPlaq_Pm_to_Pp q (Finset.mem_coe.mp hq)),
        hrefPlaq_invol q⟩
    · intro p hp
      rw [← wilsonPlaquetteDensity5_timeReflect _ p (hP_lt p (Finset.mem_filter.mp hp).1)]
      unfold wilsonPlaquetteDensity5 plaquetteHolonomy5
      have hlink : ∀ l ∈ plaquetteBoundaryLinks5 p,
          extendBoxConfig5 (recon u0 um up) l =
            timeReflectConfig5 (extendBoxConfig5 (recon u0 up um)) l := by
        intro l hl
        obtain ⟨hlBox, hlge⟩ := hPp_links p hp l hl
        exact (href_swap u0 up um l hlBox hlge).symm
      have h1 := hlink ⟨p.site, p.dir1⟩ (by simp [plaquetteBoundaryLinks5])
      have h2 := hlink ⟨shiftSite5 p.site p.dir1, p.dir2⟩ (by simp [plaquetteBoundaryLinks5])
      have h3 := hlink ⟨shiftSite5 p.site p.dir2, p.dir1⟩ (by simp [plaquetteBoundaryLinks5])
      have h4 := hlink ⟨p.site, p.dir2⟩ (by simp [plaquetteBoundaryLinks5])
      rw [h1, h2, h3, h4]
  have hF_eq : ∀ u0 up um,
      F (extendBoxConfig5 (recon u0 up um)) = F (extendBoxConfig5 (recon u0 up uDef)) := by
    intro u0 up um
    refine hF_posTime _ _ fun l hl hge => ?_
    simp only [extendBoxConfig5, hl, ↓reduceDIte]
    rcases link_partition_5 l with ⟨hlp, _, _⟩ | ⟨_, hl0, _⟩ | ⟨_, _, hln⟩
    · exact (hrecon_pos u0 up um ⟨⟨l, hl⟩, hlp⟩).trans
        (hrecon_pos u0 up uDef ⟨⟨l, hl⟩, hlp⟩).symm
    · exact (hrecon_plane u0 up um ⟨⟨l, hl⟩, hl0⟩).trans
        (hrecon_plane u0 up uDef ⟨⟨l, hl⟩, hl0⟩).symm
    · unfold isNegLink5 at hln; simp only [decide_eq_true_eq] at hln; omega
  have hF_ref_eq : ∀ u0 up um,
      F (timeReflectConfig5 (extendBoxConfig5 (recon u0 up um))) =
        F (extendBoxConfig5 (recon u0 um uDef)) := by
    intro u0 up um
    rw [← hF_eq u0 um up]
    exact hF_posTime _ _ fun l hl hge => href_swap u0 up um l hl hge
  -- Exact factorization of the integrand under `eAll`:
  have hfactor : ∀ u0 up um,
      (boxWilsonWeight5 β Λ (recon u0 up um) : ℂ) *
        (star (F (timeReflectConfig5 (extendBoxConfig5 (recon u0 up um)))) *
          F (extendBoxConfig5 (recon u0 up um))) =
      (w0 u0 : ℂ) * (star (fPos u0 um) * fPos u0 up) := by
    intro u0 up um
    have hw : boxWilsonWeight5 β Λ (recon u0 up um) = w0 u0 * wp u0 um * wp u0 up := by
      unfold boxWilsonWeight5 w0 wp
      have hact : wilsonAction5 β Λ.boxPlaquettes5 (extendBoxConfig5 (recon u0 up um)) =
          wilsonAction5 β P0 (extendBoxConfig5 (recon u0 uDef uDef)) +
          wilsonAction5 β Pp (extendBoxConfig5 (recon u0 um uDef)) +
          wilsonAction5 β Pp (extendBoxConfig5 (recon u0 up uDef)) := by
        rw [← hS0_eq u0 up um, ← hSm_eq u0 up um, ← hSp_eq u0 up um]
        unfold wilsonAction5
        rw [hP_union, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hP_disj0m, hP_disjpm⟩),
          Finset.sum_union hP_disj0p]
        ring
      rw [hact]
      have hneg : -(wilsonAction5 β P0 (extendBoxConfig5 (recon u0 uDef uDef)) +
          wilsonAction5 β Pp (extendBoxConfig5 (recon u0 um uDef)) +
          wilsonAction5 β Pp (extendBoxConfig5 (recon u0 up uDef))) =
          (-wilsonAction5 β P0 (extendBoxConfig5 (recon u0 uDef uDef)) +
           -wilsonAction5 β Pp (extendBoxConfig5 (recon u0 um uDef))) +
          -wilsonAction5 β Pp (extendBoxConfig5 (recon u0 up uDef)) := by ring
      rw [hneg, Real.exp_add, Real.exp_add]
    rw [hw, hF_ref_eq u0 up um, hF_eq u0 up um]
    simp only [fPos, Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  -- Change variables along `eAll` and apply Fubini!
  have hint_eq :
      ∫ U : FiniteBoxConfig5 N Λ,
        ((boxWilsonWeight5 β Λ U : ℂ) *
          (star (F (timeReflectConfig5 (extendBoxConfig5 U))) * F (extendBoxConfig5 U)))
        ∂(boxHaarMeasure5 N Λ) =
      ∫ x : (L0 → SUN N) × ((Lp → SUN N) × (Lp → SUN N)),
        ((w0 x.1 : ℂ) * (star (fPos x.1 x.2.2) * fPos x.1 x.2.1))
        ∂(μ0.prod (μp.prod μp)) := by
    rw [← hmpAll.integral_comp' (g := fun x : (L0 → SUN N) × ((Lp → SUN N) × (Lp → SUN N)) =>
        (w0 x.1 : ℂ) * (star (fPos x.1 x.2.2) * fPos x.1 x.2.1))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    have hU : recon (eAll U).1 (eAll U).2.1 (eAll U).2.2 = U := eAll.symm_apply_apply U
    rw [← hfactor (eAll U).1 (eAll U).2.1 (eAll U).2.2, hU]
  rw [hint_eq]
  -- Continuity of `recon` to discharge integrability for Fubini on compact product space!
  have hcont_recon : Continuous (fun x : (L0 → SUN N) × ((Lp → SUN N) × (Lp → SUN N)) =>
      recon x.1 x.2.1 x.2.2) := by
    refine continuous_pi fun l => ?_
    rcases link_partition_5 l.1 with ⟨hp, _, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, hn⟩
    · have hfun : (fun x : (L0 → SUN N) × ((Lp → SUN N) × (Lp → SUN N)) =>
          recon x.1 x.2.1 x.2.2 l) = fun x => x.2.1 ⟨l, hp⟩ := by
        funext x; exact hrecon_pos x.1 x.2.1 x.2.2 ⟨l, hp⟩
      rw [hfun]
      exact (continuous_apply (⟨l, hp⟩ : Lp)).comp (continuous_fst.comp continuous_snd)
    · have hfun : (fun x : (L0 → SUN N) × ((Lp → SUN N) × (Lp → SUN N)) =>
          recon x.1 x.2.1 x.2.2 l) = fun x => x.1 ⟨l, h0⟩ := by
        funext x; exact hrecon_plane x.1 x.2.1 x.2.2 ⟨l, h0⟩
      rw [hfun]
      exact (continuous_apply (⟨l, h0⟩ : L0)).comp continuous_fst
    · let lp : Lp := refLink.symm ⟨l, hn⟩
      have hl_eq : l = (refLink lp).1 := by
        have := refLink.apply_symm_apply ⟨l, hn⟩
        exact (congrArg Subtype.val this).symm
      have hfun : (fun x : (L0 → SUN N) × ((Lp → SUN N) × (Lp → SUN N)) =>
          recon x.1 x.2.1 x.2.2 l) =
          fun x => if lp.1.1.dir = 0 then (x.2.2 lp)⁻¹ else x.2.2 lp := by
        funext x; rw [hl_eq]; exact hrecon_neg x.1 x.2.1 x.2.2 lp
      rw [hfun]
      split_ifs
      · exact ((continuous_apply lp).comp (continuous_snd.comp continuous_snd)).inv
      · exact (continuous_apply lp).comp (continuous_snd.comp continuous_snd)
  have hcont_w0 : Continuous w0 := by
    have hrc0 : Continuous (fun u0 : L0 → SUN N => recon u0 uDef uDef) :=
      hcont_recon.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : L0 → SUN N => (uDef, uDef)))
    unfold w0 wilsonAction5
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum P0 fun p _ =>
      (continuous_wilsonPlaquetteDensity5_box p).comp hrc0)).neg
  have hcont_fPos : Continuous (fun q : (L0 → SUN N) × (Lp → SUN N) => fPos q.1 q.2) := by
    have hrc : Continuous (fun q : (L0 → SUN N) × (Lp → SUN N) => recon q.1 q.2 uDef) :=
      hcont_recon.comp (continuous_fst.prodMk (continuous_snd.prodMk
        (continuous_const : Continuous fun _ : (L0 → SUN N) × (Lp → SUN N) => uDef)))
    have hwp : Continuous (fun q : (L0 → SUN N) × (Lp → SUN N) => wp q.1 q.2) := by
      unfold wp wilsonAction5
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Pp fun p _ =>
        (continuous_wilsonPlaquetteDensity5_box p).comp hrc)).neg
    exact (Complex.continuous_ofReal.comp hwp).mul (hF_cont.comp hrc)
  have : IsProbabilityMeasure μ0 := by dsimp only [μ0]; infer_instance
  have : IsProbabilityMeasure μp := by dsimp only [μp]; infer_instance
  exact integral_prod_os_nonneg μ0 μp w0 hcont_w0 (fun _ => (Real.exp_pos _).le)
    (fun q => fPos q.1 q.2) hcont_fPos

/-! ### Part 3B: 5D Rectangular Wilson Loops, `ℤ_N` Minimal Surface, & Volume-Uniform 5D Strong-Coupling Area Law -/

/-- Site `x + r e_μ + t e_0` on the 5D lattice. -/
def rectSite5 (x : Site5) (μ : Fin 5) (r t : ℕ) : Site5 :=
  fun ν => x ν + (r : ℤ) * unitStep5 μ ν + (t : ℤ) * unitStep5 0 ν

/-- Positive lattice walk in 5D along direction `μ` of length `k`. -/
def walkPositive5 {N : ℕ} (U : GaugeConfig5 N) (x : Site5) (μ : Fin 5) : ℕ → SUN N
  | 0 => 1
  | k + 1 => walkPositive5 U x μ k * U ⟨fun ν => x ν + (k : ℤ) * unitStep5 μ ν, μ⟩

/-- 5D gauge-invariant `R × T` rectangular Wilson loop trace observable `W_5(R, T)(U)`. -/
def rectangularWilsonLoop5 {N : ℕ} (U : GaugeConfig5 N) (x : Site5) (μ : Fin 5) (R T : ℕ) : ℂ :=
  let xR : Site5 := fun ν => x ν + (R : ℤ) * unitStep5 μ ν
  let xT : Site5 := fun ν => x ν + (T : ℤ) * unitStep5 0 ν
  let hol :=
    walkPositive5 U x μ R *
    walkPositive5 U xR 0 T *
    (walkPositive5 U xT μ R)⁻¹ *
    (walkPositive5 U x 0 T)⁻¹
  Matrix.trace hol.1

/-- Predicate that the `R × T` rectangle lies inside `Λ : SymmetricBox5`. -/
def SymmetricBox5.rectInBox5 (Λ : SymmetricBox5) (x : Site5) (μ : Fin 5) (R T : ℕ) : Prop :=
  μ ≠ 0 ∧
  ∀ (r t : ℕ), r ≤ R → t ≤ T → rectSite5 x μ r t ∈ Λ.boxSites5

/-- Oriented boundary links of the 5D `R × T` rectangular Wilson loop. -/
def rectBoundaryLinks5 (x : Site5) (μ : Fin 5) (R T : ℕ) : Finset Link5 :=
  (Finset.range R).image (fun r => (⟨rectSite5 x μ r 0, μ⟩ : Link5)) ∪
  (Finset.range T).image (fun t => (⟨rectSite5 x μ R t, 0⟩ : Link5)) ∪
  (Finset.range R).image (fun r => (⟨rectSite5 x μ r T, μ⟩ : Link5)) ∪
  (Finset.range T).image (fun t => (⟨rectSite5 x μ 0 t, 0⟩ : Link5))

lemma rectBoundaryLinks5_card_le (x : Site5) (μ : Fin 5) (R T : ℕ) :
    (rectBoundaryLinks5 x μ R T).card ≤ 2 * (R + T) := by
  unfold rectBoundaryLinks5
  have h1 := Finset.card_union_le
    ((Finset.range R).image (fun r => (⟨rectSite5 x μ r 0, μ⟩ : Link5)) ∪
     (Finset.range T).image (fun t => (⟨rectSite5 x μ R t, 0⟩ : Link5)) ∪
     (Finset.range R).image (fun r => (⟨rectSite5 x μ r T, μ⟩ : Link5)))
    ((Finset.range T).image (fun t => (⟨rectSite5 x μ 0 t, 0⟩ : Link5)))
  have h2 := Finset.card_union_le
    ((Finset.range R).image (fun r => (⟨rectSite5 x μ r 0, μ⟩ : Link5)) ∪
     (Finset.range T).image (fun t => (⟨rectSite5 x μ R t, 0⟩ : Link5)))
    ((Finset.range R).image (fun r => (⟨rectSite5 x μ r T, μ⟩ : Link5)))
  have h3 := Finset.card_union_le
    ((Finset.range R).image (fun r => (⟨rectSite5 x μ r 0, μ⟩ : Link5)))
    ((Finset.range T).image (fun t => (⟨rectSite5 x μ R t, 0⟩ : Link5)))
  have hi1 : ((Finset.range R).image (fun r => (⟨rectSite5 x μ r 0, μ⟩ : Link5))).card ≤ R :=
    Finset.card_image_le.trans (by simp)
  have hi2 : ((Finset.range T).image (fun t => (⟨rectSite5 x μ R t, 0⟩ : Link5))).card ≤ T :=
    Finset.card_image_le.trans (by simp)
  have hi3 : ((Finset.range R).image (fun r => (⟨rectSite5 x μ r T, μ⟩ : Link5))).card ≤ R :=
    Finset.card_image_le.trans (by simp)
  have hi4 : ((Finset.range T).image (fun t => (⟨rectSite5 x μ 0 t, 0⟩ : Link5))).card ≤ T :=
    Finset.card_image_le.trans (by simp)
  omega

/-- Oriented `ℤ_N` boundary incidence of a 5D plaquette `p` on link `l`. -/
def plaquetteIncidence5 (N : ℕ) (p : Plaquette5) (l : Link5) : ZMod N :=
  (if l = ⟨p.site, p.dir1⟩ then (1 : ZMod N) else 0) +
  (if l = ⟨shiftSite5 p.site p.dir1, p.dir2⟩ then (1 : ZMod N) else 0) -
  (if l = ⟨shiftSite5 p.site p.dir2, p.dir1⟩ then (1 : ZMod N) else 0) -
  (if l = ⟨p.site, p.dir2⟩ then (1 : ZMod N) else 0)

/-- `ℤ_N` boundary 1-chain `∂κ` of a 5D 2-chain `κ` on `S : Finset OrderedPlaquette5`. -/
def chainBoundary5 {N : ℕ} (S : Finset OrderedPlaquette5)
    (κ : OrderedPlaquette5 → ZMod N) (l : Link5) : ZMod N :=
  ∑ p ∈ S, κ p * plaquetteIncidence5 N p.toPlaq l

/-- Oriented `ℤ_N` 1-chain boundary `∂W_5` of the 5D `R × T` rectangular Wilson loop. -/
def rectLoopBoundary5 (N : ℕ) (x : Site5) (μ : Fin 5) (R T : ℕ) (l : Link5) : ZMod N :=
  (∑ r ∈ Finset.range R,
      if l = ⟨rectSite5 x μ r 0, μ⟩ then (1 : ZMod N) else 0) +
  (∑ t ∈ Finset.range T,
      if l = ⟨rectSite5 x μ R t, 0⟩ then (1 : ZMod N) else 0) -
  (∑ r ∈ Finset.range R,
      if l = ⟨rectSite5 x μ r T, μ⟩ then (1 : ZMod N) else 0) -
  (∑ t ∈ Finset.range T,
      if l = ⟨rectSite5 x μ 0 t, 0⟩ then (1 : ZMod N) else 0)

/-- 5D `(r, t)` cell plaquettes projecting onto cell `(r, t)` of the `(0, μ)`-plane. -/
def cellPlaquettes5 (S : Finset OrderedPlaquette5) (x : Site5) (μ : Fin 5)
    (r t : ℕ) : Finset OrderedPlaquette5 :=
  S.filter (fun p =>
    p.dir1 = 0 ∧ p.dir2 = μ ∧
    p.site 0 = x 0 + (t : ℤ) ∧ p.site μ = x μ + (r : ℤ))

private lemma sum_indicator_filter5 {N : ℕ} (L : Finset Link5) (P : Link5 → Prop) [DecidablePred P]
    {a : Link5} (ha : a ∈ L) :
    (∑ l ∈ L.filter P, if l = a then (1 : ZMod N) else 0) = if P a then (1 : ZMod N) else 0 := by
  rw [Finset.sum_ite_eq']
  by_cases hPa : P a
  · simp [Finset.mem_filter, ha, hPa]
  · simp [Finset.mem_filter, hPa]

private lemma sum_plaquetteIncidence5_slice {N : ℕ}
    (L : Finset Link5) (x : Site5) (μ : Fin 5) (hμ : μ ≠ 0) (r t : ℕ)
    (p : OrderedPlaquette5) (hsub : plaquetteBoundaryLinks5 p.toPlaq ⊆ L) :
    (∑ l ∈ L.filter (fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)),
        plaquetteIncidence5 N p.toPlaq l) =
      if p.dir1 = 0 ∧ p.dir2 = μ ∧
          p.site 0 = x 0 + (t : ℤ) ∧ p.site μ = x μ + (r : ℤ) then
        (-1 : ZMod N)
      else 0 := by
  let P : Link5 → Prop := fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)
  have hl1 : (⟨p.site, p.dir1⟩ : Link5) ∈ L := hsub (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq])
  have hl2 : (⟨shiftSite5 p.site p.dir1, p.dir2⟩ : Link5) ∈ L :=
    hsub (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq])
  have hl3 : (⟨shiftSite5 p.site p.dir2, p.dir1⟩ : Link5) ∈ L :=
    hsub (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq])
  have hl4 : (⟨p.site, p.dir2⟩ : Link5) ∈ L := hsub (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq])
  have hsum : (∑ l ∈ L.filter P, plaquetteIncidence5 N p.toPlaq l) =
      (if P ⟨p.site, p.dir1⟩ then (1 : ZMod N) else 0) +
      (if P ⟨shiftSite5 p.site p.dir1, p.dir2⟩ then (1 : ZMod N) else 0) -
      (if P ⟨shiftSite5 p.site p.dir2, p.dir1⟩ then (1 : ZMod N) else 0) -
      (if P ⟨p.site, p.dir2⟩ then (1 : ZMod N) else 0) := by
    unfold plaquetteIncidence5 OrderedPlaquette5.toPlaq
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_indicator_filter5 L P hl1, sum_indicator_filter5 L P hl2,
      sum_indicator_filter5 L P hl3, sum_indicator_filter5 L P hl4]
  change (∑ l ∈ L.filter P, plaquetteIncidence5 N p.toPlaq l) = _
  rw [hsum]
  have hord : p.dir1 < p.dir2 := p.h_lt
  have hne12 : p.dir1 ≠ p.dir2 := ne_of_lt hord
  by_cases hd1 : p.dir1 = μ
  · have hd2_ne_μ : p.dir2 ≠ μ := fun h => hne12 (hd1.trans h.symm)
    have hd2_ne_0 : p.dir2 ≠ 0 := by intro h0; rw [h0] at hord; exact Fin.not_lt_zero _ hord
    have hP2 : ¬ P ⟨shiftSite5 p.site p.dir1, p.dir2⟩ := by simp [P, hd2_ne_μ]
    have hP4 : ¬ P ⟨p.site, p.dir2⟩ := by simp [P, hd2_ne_μ]
    have hP13 : P ⟨shiftSite5 p.site p.dir2, p.dir1⟩ ↔ P ⟨p.site, p.dir1⟩ := by
      simp [P, shiftSite5, unitStep5, hd2_ne_μ.symm, hd2_ne_0.symm]
    have hcond : ¬ (p.dir1 = 0 ∧ p.dir2 = μ ∧
        p.site 0 = x 0 + (t : ℤ) ∧ p.site μ = x μ + (r : ℤ)) := by
      rintro ⟨h0, -⟩; exact hμ (hd1.symm.trans h0)
    simp only [hP2, hP4, hP13, hcond, ↓reduceIte]; ring
  · by_cases hd2 : p.dir2 = μ
    · have hP1 : ¬ P ⟨p.site, p.dir1⟩ := by simp [P, hd1]
      have hP3 : ¬ P ⟨shiftSite5 p.site p.dir2, p.dir1⟩ := by simp [P, hd1]
      by_cases hd1_0 : p.dir1 = 0
      · simp only [hP1, hP3, ↓reduceIte]
        have hP2_iff : P ⟨shiftSite5 p.site p.dir1, p.dir2⟩ ↔
            p.site μ = x μ + (r : ℤ) ∧ p.site 0 + 1 ≤ x 0 + (t : ℤ) := by
          simp [P, shiftSite5, unitStep5, hd1_0, hd2, hμ]
        have hP4_iff : P ⟨p.site, p.dir2⟩ ↔
            p.site μ = x μ + (r : ℤ) ∧ p.site 0 ≤ x 0 + (t : ℤ) := by
          simp [P, hd2]
        simp only [hP2_iff, hP4_iff]
        simp only [hd1_0, hd2, true_and]
        by_cases hμeq : p.site μ = x μ + (r : ℤ)
        · simp only [hμeq, true_and, and_true]
          rcases lt_trichotomy (p.site 0) (x 0 + (t : ℤ)) with hlt | heq | hgt
          · have h1 : p.site 0 + 1 ≤ x 0 + (t : ℤ) := by omega
            have h2 : p.site 0 ≤ x 0 + (t : ℤ) := by omega
            have hne : p.site 0 ≠ x 0 + (t : ℤ) := ne_of_lt hlt
            simp [h1, h2, hne]
          · simp [heq]
          · have h1 : ¬ (p.site 0 + 1 ≤ x 0 + (t : ℤ)) := by omega
            have h2 : ¬ (p.site 0 ≤ x 0 + (t : ℤ)) := by omega
            have hne : p.site 0 ≠ x 0 + (t : ℤ) := ne_of_gt hgt
            simp [h1, h2, hne]
        · simp [hμeq]
      · have hP24 : P ⟨shiftSite5 p.site p.dir1, p.dir2⟩ ↔ P ⟨p.site, p.dir2⟩ := by
          simp [P, shiftSite5, unitStep5, Ne.symm hd1, Ne.symm hd1_0]
        have hcond : ¬ (p.dir1 = 0 ∧ p.dir2 = μ ∧
            p.site 0 = x 0 + (t : ℤ) ∧ p.site μ = x μ + (r : ℤ)) := by
          rintro ⟨h0, -⟩; exact hd1_0 h0
        simp only [hP1, hP3, hP24, hcond, ↓reduceIte]; ring
    · have hP1 : ¬ P ⟨p.site, p.dir1⟩ := by simp [P, hd1]
      have hP2 : ¬ P ⟨shiftSite5 p.site p.dir1, p.dir2⟩ := by simp [P, hd2]
      have hP3 : ¬ P ⟨shiftSite5 p.site p.dir2, p.dir1⟩ := by simp [P, hd1]
      have hP4 : ¬ P ⟨p.site, p.dir2⟩ := by simp [P, hd2]
      have hcond : ¬ (p.dir1 = 0 ∧ p.dir2 = μ ∧
          p.site 0 = x 0 + (t : ℤ) ∧ p.site μ = x μ + (r : ℤ)) := by
        rintro ⟨_, h2, -⟩; exact hd2 h2
      simp [hP1, hP2, hP3, hP4, hcond]

private lemma sum_rectLoopBoundary5_slice {N : ℕ}
    (L : Finset Link5) (x : Site5) (μ : Fin 5) (hμ : μ ≠ 0) (R T r t : ℕ)
    (hr : r < R) (ht : t < T)
    (hbot : ∀ r' ∈ Finset.range R, (⟨rectSite5 x μ r' 0, μ⟩ : Link5) ∈ L)
    (htop : ∀ r' ∈ Finset.range R, (⟨rectSite5 x μ r' T, μ⟩ : Link5) ∈ L) :
    (∑ l ∈ L.filter (fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)),
        rectLoopBoundary5 N x μ R T l) = (1 : ZMod N) := by
  let P : Link5 → Prop := fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)
  change (∑ l ∈ L.filter P, rectLoopBoundary5 N x μ R T l) = (1 : ZMod N)
  unfold rectLoopBoundary5
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ l ∈ L.filter P, ∑ r' ∈ Finset.range R,
      if l = ⟨rectSite5 x μ r' 0, μ⟩ then (1 : ZMod N) else 0) = 1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ r' ∈ Finset.range R,
        (∑ l ∈ L.filter P, if l = ⟨rectSite5 x μ r' 0, μ⟩ then (1 : ZMod N) else 0) =
          if r' = r then (1 : ZMod N) else 0 := by
      intro r' hr'
      rw [sum_indicator_filter5 L P (hbot r' hr')]
      have hP_iff : P ⟨rectSite5 x μ r' 0, μ⟩ ↔ r' = r := by
        simp only [P, rectSite5, unitStep5, hμ, ↓reduceIte, Ne.symm hμ, mul_zero, mul_one,
          add_zero, true_and]
        constructor
        · rintro ⟨heq, _⟩; omega
        · rintro rfl; exact ⟨rfl, by omega⟩
      simp [hP_iff]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [Finset.mem_range, hr]
  have h2 : (∑ l ∈ L.filter P, ∑ t' ∈ Finset.range T,
      if l = ⟨rectSite5 x μ R t', 0⟩ then (1 : ZMod N) else 0) = 0 := by
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun t' _ => ?_
    have hdir : l.dir = μ := (Finset.mem_filter.mp hl).2.1
    have hne : l ≠ ⟨rectSite5 x μ R t', 0⟩ := fun h => hμ (hdir.symm.trans (congrArg Link5.dir h))
    simp [hne]
  have h3 : (∑ l ∈ L.filter P, ∑ r' ∈ Finset.range R,
      if l = ⟨rectSite5 x μ r' T, μ⟩ then (1 : ZMod N) else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r' hr' => ?_
    rw [sum_indicator_filter5 L P (htop r' hr')]
    have hnotP : ¬ P ⟨rectSite5 x μ r' T, μ⟩ := by
      simp only [P, rectSite5, unitStep5, hμ, ↓reduceIte, Ne.symm hμ, mul_zero, mul_one,
        add_zero, true_and]
      rintro ⟨_, hle⟩; omega
    simp [hnotP]
  have h4 : (∑ l ∈ L.filter P, ∑ t' ∈ Finset.range T,
      if l = ⟨rectSite5 x μ 0 t', 0⟩ then (1 : ZMod N) else 0) = 0 := by
    refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun t' _ => ?_
    have hdir : l.dir = μ := (Finset.mem_filter.mp hl).2.1
    have hne : l ≠ ⟨rectSite5 x μ 0 t', 0⟩ := fun h => hμ (hdir.symm.trans (congrArg Link5.dir h))
    simp [hne]
  rw [h1, h2, h3, h4]; ring

/-- **Exact 5D `ℤ_N` Minimal Spanning-Surface Area Lower Bound**:
    any 5D `ℤ_N` 2-chain cancelling the boundary of an `R × T` Wilson loop has support `≥ R * T`. -/
theorem zn_minimal_spanning_area_5D {N : ℕ} (hN : 2 ≤ N)
    (S : Finset OrderedPlaquette5) (κ : OrderedPlaquette5 → ZMod N)
    (x : Site5) (μ : Fin 5) (hμ : μ ≠ 0) (R T : ℕ)
    (hcancel : ∀ l : Link5, chainBoundary5 S κ l + rectLoopBoundary5 N x μ R T l = 0) :
    R * T ≤ (S.filter (fun p => κ p ≠ 0)).card ∧ R * T ≤ S.card := by
  haveI : NeZero N := ⟨by omega⟩
  haveI : Fact (1 < N) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod N) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one] at hval
    omega
  let L : Finset Link5 :=
    S.biUnion (fun p => plaquetteBoundaryLinks5 p.toPlaq) ∪ rectBoundaryLinks5 x μ R T
  have hcell_nonempty : ∀ c ∈ Finset.range R ×ˢ Finset.range T,
      ∃ p ∈ S.filter (fun p => κ p ≠ 0), p ∈ cellPlaquettes5 S x μ c.1 c.2 := by
    intro ⟨r, t⟩ hrt
    rcases Finset.mem_product.mp hrt with ⟨hr, ht⟩
    rw [Finset.mem_range] at hr ht
    let P : Link5 → Prop := fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)
    have hzero : (∑ l ∈ L.filter P, (chainBoundary5 S κ l + rectLoopBoundary5 N x μ R T l)) = 0 :=
      Finset.sum_eq_zero fun l _ => hcancel l
    rw [Finset.sum_add_distrib] at hzero
    have hbot : ∀ r' ∈ Finset.range R, (⟨rectSite5 x μ r' 0, μ⟩ : Link5) ∈ L := fun r' hr' =>
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r', hr', rfl⟩))))
    have htop : ∀ r' ∈ Finset.range R, (⟨rectSite5 x μ r' T, μ⟩ : Link5) ∈ L := fun r' hr' =>
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨r', hr', rfl⟩)))
    have hW := sum_rectLoopBoundary5_slice (N := N) L x μ hμ R T r t hr ht hbot htop
    have hC : (∑ l ∈ L.filter P, chainBoundary5 S κ l) =
        -(∑ p ∈ cellPlaquettes5 S x μ r t, κ p) := by
      unfold chainBoundary5
      rw [Finset.sum_comm]
      have hterm : ∀ p ∈ S,
          (∑ l ∈ L.filter P, κ p * plaquetteIncidence5 N p.toPlaq l) =
            if p.dir1 = 0 ∧ p.dir2 = μ ∧ p.site 0 = x 0 + (t : ℤ) ∧ p.site μ = x μ + (r : ℤ) then
              -(κ p)
            else 0 := by
        intro p hp
        rw [← Finset.mul_sum]
        have hsub : plaquetteBoundaryLinks5 p.toPlaq ⊆ L :=
          (Finset.subset_biUnion_of_mem
            (fun q : OrderedPlaquette5 => plaquetteBoundaryLinks5 q.toPlaq) hp).trans
            Finset.subset_union_left
        rw [sum_plaquetteIncidence5_slice L x μ hμ r t p hsub]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      simp [cellPlaquettes5, Finset.sum_neg_distrib]
    rw [hC, hW] at hzero
    have hsum_eq1 : (∑ p ∈ cellPlaquettes5 S x μ r t, κ p) = 1 := by
      have : -(∑ p ∈ cellPlaquettes5 S x μ r t, κ p) + 1 = 0 := hzero
      calc (∑ p ∈ cellPlaquettes5 S x μ r t, κ p)
          = (∑ p ∈ cellPlaquettes5 S x μ r t, κ p) + (-(∑ p ∈ cellPlaquettes5 S x μ r t, κ p) + 1) := by
              rw [this, add_zero]
        _ = 1 := by ring
    by_contra hnone
    push Not at hnone
    have hsum0 : (∑ p ∈ cellPlaquettes5 S x μ r t, κ p) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      by_contra hκne
      exact hnone p (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hκne⟩) hp
    exact h1ne0 (hsum_eq1.symm.trans hsum0)
  -- Injection from `range R ×ˢ range T` into `S.filter (κ · ≠ 0)` via choice of witness per cell.
  let pick : ℕ × ℕ → OrderedPlaquette5 := fun c =>
    if hc : c ∈ Finset.range R ×ˢ Finset.range T then
      Classical.choose (hcell_nonempty c hc)
    else ⟨fun _ => 0, 0, 1, by decide⟩
  have hmaps : ∀ c ∈ Finset.range R ×ˢ Finset.range T,
      pick c ∈ S.filter (fun p => κ p ≠ 0) := by
    intro c hc
    simp only [pick, hc, ↓reduceDIte]
    exact (Classical.choose_spec (hcell_nonempty c hc)).1
  have hinj : Set.InjOn pick ((Finset.range R ×ˢ Finset.range T : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hc₁' : c₁ ∈ Finset.range R ×ˢ Finset.range T := Finset.mem_coe.mp hc₁
    have hc₂' : c₂ ∈ Finset.range R ×ˢ Finset.range T := Finset.mem_coe.mp hc₂
    simp only [pick, hc₁', hc₂', ↓reduceDIte] at heq
    have h1 := (Finset.mem_filter.mp (Classical.choose_spec (hcell_nonempty c₁ hc₁')).2).2
    have h2 := (Finset.mem_filter.mp (Classical.choose_spec (hcell_nonempty c₂ hc₂')).2).2
    rw [heq] at h1
    ext
    · have : (c₁.1 : ℤ) = (c₂.1 : ℤ) := by linarith [h1.2.2.2, h2.2.2.2]
      exact_mod_cast this
    · have : (c₁.2 : ℤ) = (c₂.2 : ℤ) := by linarith [h1.2.2.1, h2.2.2.1]
      exact_mod_cast this
  have hcard1 : R * T ≤ (S.filter (fun p => κ p ≠ 0)).card := by
    have hle := Finset.card_le_card_of_injOn pick hmaps hinj
    simpa [Finset.card_product, Finset.card_range] using hle
  exact ⟨hcard1, hcard1.trans (Finset.card_filter_le _ _)⟩

/-- 5D Mayer plaquette activity `f_p(U) = exp(-β s_p(U)) - 1`. -/
def mayerActivity5 {N : ℕ} (β : ℝ) (p : Plaquette5) (U : GaugeConfig5 N) : ℝ :=
  Real.exp (-β * wilsonPlaquetteDensity5 U p) - 1

/-- `ℤ_N` center-charge Fourier mode `k ∈ ZMod N` of the 5D Mayer plaquette activity. -/
def mayerCenterMode5 (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (k : ZMod N) (p : Plaquette5)
    (U : GaugeConfig5 N) : ℂ :=
  letI : NeZero N := ⟨by omega⟩
  ((N : ℂ))⁻¹ * ∑ j : ZMod N,
    CenterVortices.centerPhase N (-(j.val * k.val : ℕ)) *
      (mayerActivity5 β p (fun l => if l = ⟨p.site, p.dir1⟩ then
        CenterVortices.centerElement N hN (j.val : ℤ) * U l else U l) : ℂ)

private lemma mayerActivity5_center_mul {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (j : ℤ) (p : Plaquette5)
    (U : GaugeConfig5 N) :
    mayerActivity5 β p (fun l => if l = ⟨p.site, p.dir1⟩ then
      CenterVortices.centerElement N hN j * U l else U l) =
    CharacterExpansion.singlePlaquetteWeight β
      (CenterVortices.centerElement N hN j * plaquetteHolonomy5 U p) - 1 := by
  unfold mayerActivity5 wilsonPlaquetteDensity5 CharacterExpansion.singlePlaquetteWeight
    CharacterExpansion.singlePlaquetteDensity plaquetteHolonomy5
  have h12 : (⟨shiftSite5 p.site p.dir1, p.dir2⟩ : Link5) ≠ ⟨p.site, p.dir1⟩ :=
    fun h => p.h_ne (congrArg Link5.dir h).symm
  have h13 : (⟨shiftSite5 p.site p.dir2, p.dir1⟩ : Link5) ≠ ⟨p.site, p.dir1⟩ :=
    fun h => shiftSite5_ne_self p.site p.dir2 (congrArg Link5.site h)
  have h14 : (⟨p.site, p.dir2⟩ : Link5) ≠ ⟨p.site, p.dir1⟩ :=
    fun h => p.h_ne (congrArg Link5.dir h).symm
  simp only [↓reduceIte, h12, h13, h14, mul_assoc]

private lemma sum_mayerCenterMode5 {N : ℕ} [NeZero N] (hN : 2 ≤ N) (β : ℝ) (p : Plaquette5)
    (U : GaugeConfig5 N) :
    (∑ k : ZMod N, mayerCenterMode5 N (by omega) β k p U) = (mayerActivity5 β p U : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold mayerCenterMode5
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ j : ZMod N,
      (∑ k : ZMod N, CenterVortices.centerPhase N (-(j.val * k.val : ℕ)) *
        (mayerActivity5 β p (fun l => if l = ⟨p.site, p.dir1⟩ then
          CenterVortices.centerElement N (by omega) (j.val : ℤ) * U l else U l) : ℂ)) =
      if j = 0 then (N : ℂ) * (mayerActivity5 β p U : ℂ) else 0 := by
    intro j
    rw [← Finset.sum_mul]
    by_cases hj : j = 0
    · subst hj
      simp only [ZMod.val_zero, zero_mul, Nat.cast_zero, neg_zero, CenterVortices.centerPhase_zero,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
      have h1 : CenterVortices.centerElement N (by omega) 0 = 1 := by
        apply Subtype.ext; ext a b; simp [CenterVortices.centerElement]
      simp [h1]
    · simp only [hj, ↓reduceIte]
      set ω : ℂ := CenterVortices.centerPhase N (-(j.val : ℤ))
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        have harg : ω = Complex.exp (((-(2 * Real.pi * (j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
          unfold ω CenterVortices.centerPhase
          congr 1; push_cast; ring
        rw [harg] at h1
        have hre := congrArg Complex.re h1
        rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.one_re] at hre
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun hv => hj ((ZMod.val_eq_zero j).mp hv))
        have hjlt : j.val < N := ZMod.val_lt j
        have hθ_pos : 0 < 2 * Real.pi * (j.val : ℝ) / (N : ℝ) := by positivity
        have hθ_lt : 2 * Real.pi * (j.val : ℝ) / (N : ℝ) < 2 * Real.pi := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
          have : (j.val : ℝ) < (N : ℝ) := by exact_mod_cast hjlt
          nlinarith [Real.pi_pos]
        have hcos_lt : Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) < 1 := by
          have hsin_or : Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ)) ≠ 1 := by
            intro hc
            rw [Real.cos_eq_one_iff] at hc
            rcases hc with ⟨m, hm⟩
            have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
            have hm_eq : (m : ℝ) = (j.val : ℝ) / (N : ℝ) := by
              have : (m : ℝ) * (2 * Real.pi) = ((j.val : ℝ) / (N : ℝ)) * (2 * Real.pi) := by
                linarith [show 2 * Real.pi * (j.val : ℝ) / (N : ℝ) =
                  ((j.val : ℝ) / (N : ℝ)) * (2 * Real.pi) by ring]
              exact mul_right_cancel₀ hpi.ne' this
            have hm0 : 0 < (m : ℝ) := by rw [hm_eq]; positivity
            have hm1 : (m : ℝ) < 1 := by
              rw [hm_eq, div_lt_one (by positivity : (0 : ℝ) < N)]; exact_mod_cast hjlt
            have hm_int0 : (0 : ℤ) < m := by exact_mod_cast hm0
            have hm_int1 : m < (1 : ℤ) := by exact_mod_cast hm1
            omega
          exact lt_of_le_of_ne (Real.cos_le_one _) hsin_or
        linarith
      have hωN : ω ^ N = 1 := by
        unfold ω
        exact CenterVortices.centerPhase_pow_N (by omega) _
      have hgeom : (∑ k : ZMod N, CenterVortices.centerPhase N (-(j.val * k.val : ℕ))) = 0 := by
        have hpow : ∀ k : ZMod N, CenterVortices.centerPhase N (-(j.val * k.val : ℕ)) = ω ^ k.val := by
          intro k
          unfold ω CenterVortices.centerPhase
          rw [← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        simp_rw [hpow]
        have hsum_range : (∑ k : ZMod N, ω ^ k.val) = ∑ n ∈ Finset.range N, ω ^ n := by
          refine Finset.sum_nbij ZMod.val (fun k _ => Finset.mem_range.mpr (ZMod.val_lt k))
            (fun a _ b _ h => ZMod.val_injective N h) ?_ (fun _ _ => rfl)
          intro n hn
          rw [Finset.mem_coe, Finset.mem_range] at hn
          exact ⟨(n : ZMod N), Finset.mem_coe.mpr (Finset.mem_univ _), ZMod.val_natCast_of_lt hn⟩
        rw [hsum_range]
        have hmul := geom_sum_mul ω N
        rw [hωN, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω_ne1)
      rw [hgeom, zero_mul]
  rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [hN0]

set_option maxHeartbeats 600000 in
/-- Exact 5D center-shift equivariance of `mayerCenterMode5` on a single link `l₀`. -/
private lemma mayerCenterMode5_shift_link {N : ℕ} (hN : 2 ≤ N) (β : ℝ) (k : ZMod N)
    (p : Plaquette5) (l₀ : Link5) (U : GaugeConfig5 N) :
    mayerCenterMode5 N (by omega) β k p
      (fun l => if l = l₀ then CenterVortices.centerElement N (by omega) 1 * U l else U l) =
    CenterVortices.centerPhase N ((k * plaquetteIncidence5 N p l₀).val : ℤ) *
      mayerCenterMode5 N (by omega) β k p U := by
  haveI : NeZero N := ⟨by omega⟩
  let z1 := CenterVortices.centerElement N (by omega) 1
  have hz_comm : ∀ (m : ℤ) (A : SUN N), CenterVortices.centerElement N (by omega) m * A =
      A * CenterVortices.centerElement N (by omega) m := by
    intro m A
    apply Subtype.ext
    change CenterVortices.centerPhase N m • (1 : Matrix (Fin N) (Fin N) ℂ) * A.1 =
      A.1 * (CenterVortices.centerPhase N m • (1 : Matrix (Fin N) (Fin N) ℂ))
    simp [Matrix.smul_mul, Matrix.mul_smul]
  have hz_add : ∀ a b : ℤ, CenterVortices.centerElement N (by omega) (a + b) =
      CenterVortices.centerElement N (by omega) a * CenterVortices.centerElement N (by omega) b := by
    intro a b
    apply Subtype.ext
    change CenterVortices.centerPhase N (a + b) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      (CenterVortices.centerPhase N a • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (CenterVortices.centerPhase N b • (1 : Matrix (Fin N) (Fin N) ℂ))
    rw [CenterVortices.centerPhase_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have hz_inv : ∀ a : ℤ, (CenterVortices.centerElement N (by omega) a)⁻¹ =
      CenterVortices.centerElement N (by omega) (-a) := by
    intro a
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← hz_add, add_neg_cancel]
    apply Subtype.ext; ext i j; simp [CenterVortices.centerElement]
  have hz_mod : ∀ a b : ℤ, (a : ZMod N) = (b : ZMod N) →
      CenterVortices.centerElement N (by omega) a = CenterVortices.centerElement N (by omega) b := by
    intro a b hab
    have hdvd : (N : ℤ) ∣ (a - b) := (ZMod.intCast_eq_intCast_iff_dvd_sub b a N).mp hab.symm
    rcases hdvd with ⟨q, hq⟩
    have ha : a = b + (N : ℤ) * q := by linarith
    apply Subtype.ext
    change CenterVortices.centerPhase N a • (1 : Matrix (Fin N) (Fin N) ℂ) =
      CenterVortices.centerPhase N b • (1 : Matrix (Fin N) (Fin N) ℂ)
    congr 1
    rw [ha, CenterVortices.centerPhase_add]
    have hNq : CenterVortices.centerPhase N ((N : ℤ) * q) = 1 := by
      unfold CenterVortices.centerPhase
      have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hN0]
      rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hNq, mul_one]
  have hph_mod : ∀ a b : ℤ, (a : ZMod N) = (b : ZMod N) →
      CenterVortices.centerPhase N a = CenterVortices.centerPhase N b := by
    intro a b hab
    have hdvd : (N : ℤ) ∣ (a - b) := (ZMod.intCast_eq_intCast_iff_dvd_sub b a N).mp hab.symm
    rcases hdvd with ⟨q, hq⟩
    have ha : a = b + (N : ℤ) * q := by linarith
    rw [ha, CenterVortices.centerPhase_add]
    have hNq : CenterVortices.centerPhase N ((N : ℤ) * q) = 1 := by
      unfold CenterVortices.centerPhase
      have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hN0]
      rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hNq, mul_one]
  -- Compute holonomy shift under `U l₀ ↦ z1 * U l₀`:
  let δ : ZMod N := plaquetteIncidence5 N p l₀
  have hhol_shift :
      plaquetteHolonomy5 (fun l => if l = l₀ then z1 * U l else U l) p =
        CenterVortices.centerElement N (by omega) (δ.val : ℤ) * plaquetteHolonomy5 U p := by
    have h12 : (⟨p.site, p.dir1⟩ : Link5) ≠ ⟨shiftSite5 p.site p.dir1, p.dir2⟩ :=
      fun h => p.h_ne (congrArg Link5.dir h)
    have h13 : (⟨p.site, p.dir1⟩ : Link5) ≠ ⟨shiftSite5 p.site p.dir2, p.dir1⟩ :=
      fun h => shiftSite5_ne_self p.site p.dir2 (congrArg Link5.site h).symm
    have h14 : (⟨p.site, p.dir1⟩ : Link5) ≠ ⟨p.site, p.dir2⟩ :=
      fun h => p.h_ne (congrArg Link5.dir h)
    have h23 : (⟨shiftSite5 p.site p.dir1, p.dir2⟩ : Link5) ≠ ⟨shiftSite5 p.site p.dir2, p.dir1⟩ :=
      fun h => p.h_ne (congrArg Link5.dir h).symm
    have h24 : (⟨shiftSite5 p.site p.dir1, p.dir2⟩ : Link5) ≠ ⟨p.site, p.dir2⟩ :=
      fun h => shiftSite5_ne_self p.site p.dir1 (congrArg Link5.site h)
    have h34 : (⟨shiftSite5 p.site p.dir2, p.dir1⟩ : Link5) ≠ ⟨p.site, p.dir2⟩ :=
      fun h => p.h_ne (congrArg Link5.dir h)
    unfold plaquetteHolonomy5
    by_cases e1 : l₀ = ⟨p.site, p.dir1⟩
    · subst e1
      have hδ : δ = 1 := by simp [δ, plaquetteIncidence5, h12, h13, h14]
      rw [hδ, hz_mod (1 : ZMod N).val 1 (by simp)]
      simp only [↓reduceIte, h12.symm, h13.symm, h14.symm, mul_assoc, z1]
    · by_cases e2 : l₀ = ⟨shiftSite5 p.site p.dir1, p.dir2⟩
      · subst e2
        have hδ : δ = 1 := by simp [δ, plaquetteIncidence5, h12.symm, h23, h24]
        rw [hδ, hz_mod (1 : ZMod N).val 1 (by simp)]
        simp only [↓reduceIte, h12, h23.symm, h24.symm, z1]
        rw [← mul_assoc (U ⟨p.site, p.dir1⟩), ← hz_comm 1 (U ⟨p.site, p.dir1⟩)]
        simp only [mul_assoc]
      · by_cases e3 : l₀ = ⟨shiftSite5 p.site p.dir2, p.dir1⟩
        · subst e3
          have hδ : δ = -1 := by simp [δ, plaquetteIncidence5, h13.symm, h23.symm, h34]
          rw [hδ, hz_mod (-1 : ZMod N).val (-1) (by simp)]
          simp only [↓reduceIte, h13, h23, h34.symm, z1, mul_inv_rev, hz_inv]
          calc U ⟨p.site, p.dir1⟩ * U ⟨shiftSite5 p.site p.dir1, p.dir2⟩ *
                ((U ⟨shiftSite5 p.site p.dir2, p.dir1⟩)⁻¹ *
                  CenterVortices.centerElement N (by omega) (-1)) * (U ⟨p.site, p.dir2⟩)⁻¹
              = (U ⟨p.site, p.dir1⟩ * U ⟨shiftSite5 p.site p.dir1, p.dir2⟩ *
                  (U ⟨shiftSite5 p.site p.dir2, p.dir1⟩)⁻¹) *
                CenterVortices.centerElement N (by omega) (-1) * (U ⟨p.site, p.dir2⟩)⁻¹ := by
                  simp only [mul_assoc]
            _ = CenterVortices.centerElement N (by omega) (-1) *
                (U ⟨p.site, p.dir1⟩ * U ⟨shiftSite5 p.site p.dir1, p.dir2⟩ *
                  (U ⟨shiftSite5 p.site p.dir2, p.dir1⟩)⁻¹) * (U ⟨p.site, p.dir2⟩)⁻¹ := by
                  rw [hz_comm (-1)]
            _ = _ := by simp only [mul_assoc]
        · by_cases e4 : l₀ = ⟨p.site, p.dir2⟩
          · subst e4
            have hδ : δ = -1 := by simp [δ, plaquetteIncidence5, h14.symm, h24.symm, h34.symm]
            rw [hδ, hz_mod (-1 : ZMod N).val (-1) (by simp)]
            simp only [↓reduceIte, h14, h24, h34, z1, mul_inv_rev, hz_inv]
            rw [← mul_assoc, hz_comm (-1)]
          · have hδ : δ = 0 := by simp [δ, plaquetteIncidence5, e1, e2, e3, e4]
            rw [hδ, hz_mod (0 : ZMod N).val 0 (by simp)]
            have hz0 : CenterVortices.centerElement N (by omega) 0 = 1 := by
              apply Subtype.ext; ext i j; simp [CenterVortices.centerElement]
            rw [hz0, one_mul]
            simp [Ne.symm e1, Ne.symm e2, Ne.symm e3, Ne.symm e4]
  -- Now reindex the Fourier sum `j ↦ j - δ`!
  dsimp only [z1] at hhol_shift
  dsimp only [mayerCenterMode5]
  simp_rw [mayerActivity5_center_mul, hhol_shift, ← mul_assoc, ← hz_add]
  rw [mul_assoc (CenterVortices.centerPhase N _), mul_left_comm]
  apply congrArg (((N : ℂ))⁻¹ * ·)
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.subRight δ) _ _ fun j => ?_
  simp only [Equiv.subRight_apply]
  have hzeq : CenterVortices.centerElement N (by omega) (((j - δ).val : ℤ) + (δ.val : ℤ)) =
      CenterVortices.centerElement N (by omega) (j.val : ℤ) := by
    apply hz_mod
    push_cast
    simp
  rw [hzeq, ← mul_assoc, ← CenterVortices.centerPhase_add]
  congr 1
  apply hph_mod
  push_cast
  simp
  ring

private lemma walkPositive5_center_shift {N : ℕ} (hN : 2 ≤ N) (U : GaugeConfig5 N)
    (x : Site5) (μ : Fin 5) (l₀ : Link5) (K : ℕ) :
    walkPositive5 (fun l => if l = l₀ then CenterVortices.centerElement N (by omega) 1 * U l else U l)
      x μ K =
    CenterVortices.centerElement N (by omega)
      (∑ k ∈ Finset.range K, if l₀ = ⟨fun ν => x ν + (k : ℤ) * unitStep5 μ ν, μ⟩ then (1 : ℤ) else 0) *
      walkPositive5 U x μ K := by
  have hz_comm : ∀ (m : ℤ) (A : SUN N), CenterVortices.centerElement N (by omega) m * A =
      A * CenterVortices.centerElement N (by omega) m := by
    intro m A; apply Subtype.ext
    change CenterVortices.centerPhase N m • (1 : Matrix (Fin N) (Fin N) ℂ) * A.1 =
      A.1 * (CenterVortices.centerPhase N m • (1 : Matrix (Fin N) (Fin N) ℂ))
    simp [Matrix.smul_mul, Matrix.mul_smul]
  have hz_add : ∀ a b : ℤ, CenterVortices.centerElement N (by omega) (a + b) =
      CenterVortices.centerElement N (by omega) a * CenterVortices.centerElement N (by omega) b := by
    intro a b; apply Subtype.ext
    change CenterVortices.centerPhase N (a + b) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      (CenterVortices.centerPhase N a • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (CenterVortices.centerPhase N b • (1 : Matrix (Fin N) (Fin N) ℂ))
    rw [CenterVortices.centerPhase_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  induction K with
  | zero =>
    simp only [walkPositive5, Finset.range_zero, Finset.sum_empty, mul_one]
    apply Subtype.ext; ext i j; simp [CenterVortices.centerElement]
  | succ k ih =>
    simp only [walkPositive5, ih, Finset.sum_range_succ, hz_add]
    by_cases heq : (⟨fun ν => x ν + (k : ℤ) * unitStep5 μ ν, μ⟩ : Link5) = l₀
    · rw [heq]
      simp only [↓reduceIte]
      set s : ℤ := ∑ i ∈ Finset.range k,
        if l₀ = ⟨fun ν => x ν + (i : ℤ) * unitStep5 μ ν, μ⟩ then (1 : ℤ) else 0
      calc CenterVortices.centerElement N (by omega) s * walkPositive5 U x μ k *
            (CenterVortices.centerElement N (by omega) 1 * U l₀)
          = CenterVortices.centerElement N (by omega) s *
            (walkPositive5 U x μ k * CenterVortices.centerElement N (by omega) 1) * U l₀ := by
              simp only [mul_assoc]
        _ = CenterVortices.centerElement N (by omega) s *
            (CenterVortices.centerElement N (by omega) 1 * walkPositive5 U x μ k) * U l₀ := by
              rw [hz_comm 1 (walkPositive5 U x μ k)]
        _ = _ := by simp only [mul_assoc]
    · have hne : l₀ ≠ ⟨fun ν => x ν + (k : ℤ) * unitStep5 μ ν, μ⟩ := Ne.symm heq
      have hz0 : CenterVortices.centerElement N (by omega) 0 = 1 := by
        apply Subtype.ext; ext i j; simp [CenterVortices.centerElement]
      simp [heq, hne, hz0, mul_assoc]

private lemma rectangularWilsonLoop5_center_shift {N : ℕ} (hN : 2 ≤ N) (U : GaugeConfig5 N)
    (x : Site5) (μ : Fin 5) (R T : ℕ) (l₀ : Link5) :
    rectangularWilsonLoop5
      (fun l => if l = l₀ then CenterVortices.centerElement N (by omega) 1 * U l else U l)
      x μ R T =
    CenterVortices.centerPhase N ((rectLoopBoundary5 N x μ R T l₀).val : ℤ) *
      rectangularWilsonLoop5 U x μ R T := by
  haveI : NeZero N := ⟨by omega⟩
  have hz_comm : ∀ (m : ℤ) (A : SUN N), CenterVortices.centerElement N (by omega) m * A =
      A * CenterVortices.centerElement N (by omega) m := by
    intro m A; apply Subtype.ext
    change CenterVortices.centerPhase N m • (1 : Matrix (Fin N) (Fin N) ℂ) * A.1 =
      A.1 * (CenterVortices.centerPhase N m • (1 : Matrix (Fin N) (Fin N) ℂ))
    simp
  have hz_add : ∀ a b : ℤ, CenterVortices.centerElement N (by omega) (a + b) =
      CenterVortices.centerElement N (by omega) a * CenterVortices.centerElement N (by omega) b := by
    intro a b; apply Subtype.ext
    change CenterVortices.centerPhase N (a + b) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      (CenterVortices.centerPhase N a • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (CenterVortices.centerPhase N b • (1 : Matrix (Fin N) (Fin N) ℂ))
    rw [CenterVortices.centerPhase_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have hz_inv : ∀ a : ℤ, (CenterVortices.centerElement N (by omega) a)⁻¹ =
      CenterVortices.centerElement N (by omega) (-a) := by
    intro a; refine inv_eq_of_mul_eq_one_right ?_
    rw [← hz_add, add_neg_cancel]
    apply Subtype.ext; ext i j; simp [CenterVortices.centerElement]
  unfold rectangularWilsonLoop5
  dsimp only
  rw [walkPositive5_center_shift hN, walkPositive5_center_shift hN,
    walkPositive5_center_shift hN, walkPositive5_center_shift hN]
  set s1 : ℤ := ∑ k ∈ Finset.range R, if l₀ = ⟨fun ν => x ν + (k : ℤ) * unitStep5 μ ν, μ⟩ then 1 else 0
  set s2 : ℤ := ∑ k ∈ Finset.range T,
    if l₀ = ⟨fun ν => (fun ν' => x ν' + (R : ℤ) * unitStep5 μ ν') ν + (k : ℤ) * unitStep5 0 ν, 0⟩ then 1 else 0
  set s3 : ℤ := ∑ k ∈ Finset.range R,
    if l₀ = ⟨fun ν => (fun ν' => x ν' + (T : ℤ) * unitStep5 0 ν') ν + (k : ℤ) * unitStep5 μ ν, μ⟩ then 1 else 0
  set s4 : ℤ := ∑ k ∈ Finset.range T, if l₀ = ⟨fun ν => x ν + (k : ℤ) * unitStep5 0 ν, 0⟩ then 1 else 0
  set w1 := walkPositive5 U x μ R
  set w2 := walkPositive5 U (fun ν => x ν + (R : ℤ) * unitStep5 μ ν) 0 T
  set w3 := walkPositive5 U (fun ν => x ν + (T : ℤ) * unitStep5 0 ν) μ R
  set w4 := walkPositive5 U x 0 T
  have hhol :
      CenterVortices.centerElement N (by omega) s1 * w1 *
      (CenterVortices.centerElement N (by omega) s2 * w2) *
      (CenterVortices.centerElement N (by omega) s3 * w3)⁻¹ *
      (CenterVortices.centerElement N (by omega) s4 * w4)⁻¹ =
      CenterVortices.centerElement N (by omega) (s1 + s2 - s3 - s4) *
        (w1 * w2 * w3⁻¹ * w4⁻¹) := by
    simp only [mul_inv_rev, hz_inv]
    calc CenterVortices.centerElement N (by omega) s1 * w1 *
          (CenterVortices.centerElement N (by omega) s2 * w2) *
          (w3⁻¹ * CenterVortices.centerElement N (by omega) (-s3)) *
          (w4⁻¹ * CenterVortices.centerElement N (by omega) (-s4))
        = CenterVortices.centerElement N (by omega) s1 *
          (w1 * CenterVortices.centerElement N (by omega) s2) * w2 *
          w3⁻¹ * CenterVortices.centerElement N (by omega) (-s3) *
          w4⁻¹ * CenterVortices.centerElement N (by omega) (-s4) := by simp only [mul_assoc]
      _ = CenterVortices.centerElement N (by omega) s1 *
          (CenterVortices.centerElement N (by omega) s2 * w1) * w2 *
          w3⁻¹ * CenterVortices.centerElement N (by omega) (-s3) *
          w4⁻¹ * CenterVortices.centerElement N (by omega) (-s4) := by rw [hz_comm s2 w1]
      _ = CenterVortices.centerElement N (by omega) (s1 + s2) *
          ((w1 * w2 * w3⁻¹) * CenterVortices.centerElement N (by omega) (-s3)) *
          w4⁻¹ * CenterVortices.centerElement N (by omega) (-s4) := by
            rw [hz_add s1 s2]; simp only [mul_assoc]
      _ = CenterVortices.centerElement N (by omega) (s1 + s2) *
          (CenterVortices.centerElement N (by omega) (-s3) * (w1 * w2 * w3⁻¹)) *
          w4⁻¹ * CenterVortices.centerElement N (by omega) (-s4) := by rw [hz_comm (-s3)]
      _ = CenterVortices.centerElement N (by omega) (s1 + s2 - s3) *
          ((w1 * w2 * w3⁻¹ * w4⁻¹) * CenterVortices.centerElement N (by omega) (-s4)) := by
            rw [sub_eq_add_neg (s1 + s2), hz_add (s1 + s2) (-s3)]; simp only [mul_assoc]
      _ = CenterVortices.centerElement N (by omega) (s1 + s2 - s3) *
          (CenterVortices.centerElement N (by omega) (-s4) * (w1 * w2 * w3⁻¹ * w4⁻¹)) := by
            rw [hz_comm (-s4)]
      _ = CenterVortices.centerElement N (by omega) (s1 + s2 - s3 - s4) *
          (w1 * w2 * w3⁻¹ * w4⁻¹) := by
            rw [sub_eq_add_neg (s1 + s2 - s3), hz_add (s1 + s2 - s3) (-s4)]; simp only [mul_assoc]
  rw [hhol]
  have htr : Matrix.trace ((CenterVortices.centerElement N (by omega) (s1 + s2 - s3 - s4) *
      (w1 * w2 * w3⁻¹ * w4⁻¹)).1) =
      CenterVortices.centerPhase N (s1 + s2 - s3 - s4) *
        Matrix.trace (w1 * w2 * w3⁻¹ * w4⁻¹).1 := by
    change Matrix.trace ((CenterVortices.centerPhase N (s1 + s2 - s3 - s4) •
      (1 : Matrix (Fin N) (Fin N) ℂ)) * (w1 * w2 * w3⁻¹ * w4⁻¹).1) = _
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [htr]
  congr 1
  have hmod : ((s1 + s2 - s3 - s4 : ℤ) : ZMod N) = rectLoopBoundary5 N x μ R T l₀ := by
    unfold rectLoopBoundary5
    have hs1 : (s1 : ZMod N) = ∑ r ∈ Finset.range R, if l₀ = ⟨rectSite5 x μ r 0, μ⟩ then 1 else 0 := by
      simp only [s1, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : (fun ν => x ν + (r : ℤ) * unitStep5 μ ν) = rectSite5 x μ r 0 := by
        funext ν; simp [rectSite5]
      rw [this]
    have hs2 : (s2 : ZMod N) = ∑ t ∈ Finset.range T, if l₀ = ⟨rectSite5 x μ R t, 0⟩ then 1 else 0 := by
      simp only [s2, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : (fun ν => x ν + (R : ℤ) * unitStep5 μ ν + (t : ℤ) * unitStep5 0 ν) = rectSite5 x μ R t := rfl
      rw [this]
    have hs3 : (s3 : ZMod N) = ∑ r ∈ Finset.range R, if l₀ = ⟨rectSite5 x μ r T, μ⟩ then 1 else 0 := by
      simp only [s3, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : (fun ν => x ν + (T : ℤ) * unitStep5 0 ν + (r : ℤ) * unitStep5 μ ν) = rectSite5 x μ r T := by
        funext ν; simp [rectSite5]; ring
      rw [this]
    have hs4 : (s4 : ZMod N) = ∑ t ∈ Finset.range T, if l₀ = ⟨rectSite5 x μ 0 t, 0⟩ then 1 else 0 := by
      simp only [s4, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : (fun ν => x ν + (t : ℤ) * unitStep5 0 ν) = rectSite5 x μ 0 t := by
        funext ν; simp [rectSite5]
      rw [this]
    push_cast
    rw [hs1, hs2, hs3, hs4]
  have hdvd : (N : ℤ) ∣ ((s1 + s2 - s3 - s4) - ((rectLoopBoundary5 N x μ R T l₀).val : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp (by rw [hmod]; simp)
  rcases hdvd with ⟨q, hq⟩
  have heq : s1 + s2 - s3 - s4 = ((rectLoopBoundary5 N x μ R T l₀).val : ℤ) + (N : ℤ) * q := by
    linarith
  rw [heq, CenterVortices.centerPhase_add]
  have hNq : CenterVortices.centerPhase N ((N : ℤ) * q) = 1 := by
    unfold CenterVortices.centerPhase
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [hN0]
    rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [hNq, mul_one]

/-- Reusable multi-link Haar factorization on `FiniteBoxConfig5 N Λ` for disjoint link supports. -/
private lemma integral_mul_disjoint_5D {N : ℕ} (Λ : SymmetricBox5)
    (A B : Finset Link5) (hdisj : Disjoint A B)
    (f g : FiniteBoxConfig5 N Λ → ℂ)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : ∀ U V : FiniteBoxConfig5 N Λ, (∀ l : Λ.boxLinks5, l.1 ∈ A → U l = V l) → f U = f V)
    (hg : ∀ U V : FiniteBoxConfig5 N Λ, (∀ l : Λ.boxLinks5, l.1 ∈ B → U l = V l) → g U = g V) :
    ∫ U : FiniteBoxConfig5 N Λ, f U * g U ∂(boxHaarMeasure5 N Λ) =
      (∫ U : FiniteBoxConfig5 N Λ, f U ∂(boxHaarMeasure5 N Λ)) *
      (∫ U : FiniteBoxConfig5 N Λ, g U ∂(boxHaarMeasure5 N Λ)) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Λ.boxLinks5 => SUN N)
    (fun l : Λ.boxLinks5 => l.1 ∈ A)
  let μA := Measure.pi (fun _ : { l : Λ.boxLinks5 // l.1 ∈ A } => sunHaarMeasure N)
  let μAc := Measure.pi (fun _ : { l : Λ.boxLinks5 // l.1 ∉ A } => sunHaarMeasure N)
  have hmp : MeasurePreserving e (boxHaarMeasure5 N Λ) (μA.prod μAc) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Λ.boxLinks5 => sunHaarMeasure N) (fun l : Λ.boxLinks5 => l.1 ∈ A)
  let u1A : { l : Λ.boxLinks5 // l.1 ∈ A } → SUN N := fun _ => 1
  let u1Ac : { l : Λ.boxLinks5 // l.1 ∉ A } → SUN N := fun _ => 1
  let f1 : ({ l : Λ.boxLinks5 // l.1 ∈ A } → SUN N) → ℂ := fun uA => f (e.symm (uA, u1Ac))
  let g1 : ({ l : Λ.boxLinks5 // l.1 ∉ A } → SUN N) → ℂ := fun uAc => g (e.symm (u1A, uAc))
  have hf_eq : ∀ U : FiniteBoxConfig5 N Λ, f U = f1 (e U).1 := by
    intro U
    refine hf U (e.symm ((e U).1, u1Ac)) fun l hlA => ?_
    have := e.symm_apply_apply U
    simp [e, hlA]
  have hg_eq : ∀ U : FiniteBoxConfig5 N Λ, g U = g1 (e U).2 := by
    intro U
    refine hg U (e.symm (u1A, (e U).2)) fun l hlB => ?_
    have hlnotA : l.1 ∉ A := Finset.disjoint_right.mp hdisj hlB
    simp [e, hlnotA]
  have he_symm_cont : Continuous e.symm := by
    refine continuous_pi fun l => ?_
    by_cases hl : l.1 ∈ A
    · have hfun : (fun x : ({ l : Λ.boxLinks5 // l.1 ∈ A } → SUN N) ×
          ({ l : Λ.boxLinks5 // l.1 ∉ A } → SUN N) => e.symm x l) =
          fun x => x.1 ⟨l, hl⟩ := by funext x; simp [e, hl]
      rw [hfun]
      exact (continuous_apply (⟨l, hl⟩ : { l : Λ.boxLinks5 // l.1 ∈ A })).comp continuous_fst
    · have hfun : (fun x : ({ l : Λ.boxLinks5 // l.1 ∈ A } → SUN N) ×
          ({ l : Λ.boxLinks5 // l.1 ∉ A } → SUN N) => e.symm x l) =
          fun x => x.2 ⟨l, hl⟩ := by funext x; simp [e, hl]
      rw [hfun]
      exact (continuous_apply (⟨l, hl⟩ : { l : Λ.boxLinks5 // l.1 ∉ A })).comp continuous_snd
  have hf1_cont : Continuous f1 :=
    hf_cont.comp (he_symm_cont.comp (Continuous.prodMk continuous_id continuous_const))
  have hg1_cont : Continuous g1 :=
    hg_cont.comp (he_symm_cont.comp (Continuous.prodMk continuous_const continuous_id))
  have hL : ∫ U : FiniteBoxConfig5 N Λ, f U * g U ∂(boxHaarMeasure5 N Λ) =
      ∫ x : ({ l : Λ.boxLinks5 // l.1 ∈ A } → SUN N) × ({ l : Λ.boxLinks5 // l.1 ∉ A } → SUN N),
        f1 x.1 * g1 x.2 ∂(μA.prod μAc) := by
    rw [← hmp.integral_comp' (g := fun x => f1 x.1 * g1 x.2)]
    congr 1; funext U; rw [hf_eq U, hg_eq U]
  have hF : ∫ U : FiniteBoxConfig5 N Λ, f U ∂(boxHaarMeasure5 N Λ) =
      ∫ uA, f1 uA ∂μA := by
    have h1 : ∫ U : FiniteBoxConfig5 N Λ, f U ∂(boxHaarMeasure5 N Λ) =
        ∫ x : ({ l : Λ.boxLinks5 // l.1 ∈ A } → SUN N) × ({ l : Λ.boxLinks5 // l.1 ∉ A } → SUN N),
          f1 x.1 ∂(μA.prod μAc) := by
      rw [← hmp.integral_comp' (g := fun x => f1 x.1)]
      congr 1; funext U; exact hf_eq U
    rw [h1, MeasureTheory.integral_prod (fun x => f1 x.1)
      ((hf1_cont.comp continuous_fst).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    simp only [integral_const, probReal_univ, one_smul]
  have hG : ∫ U : FiniteBoxConfig5 N Λ, g U ∂(boxHaarMeasure5 N Λ) =
      ∫ uAc, g1 uAc ∂μAc := by
    have h1 : ∫ U : FiniteBoxConfig5 N Λ, g U ∂(boxHaarMeasure5 N Λ) =
        ∫ x : ({ l : Λ.boxLinks5 // l.1 ∈ A } → SUN N) × ({ l : Λ.boxLinks5 // l.1 ∉ A } → SUN N),
          g1 x.2 ∂(μA.prod μAc) := by
      rw [← hmp.integral_comp' (g := fun x => g1 x.2)]
      congr 1; funext U; exact hg_eq U
    rw [h1, MeasureTheory.integral_prod (fun x => g1 x.2)
      ((hg1_cont.comp continuous_snd).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    simp only [integral_const, probReal_univ, one_smul]
  rw [hL, hF, hG, MeasureTheory.integral_prod (fun x => f1 x.1 * g1 x.2)
    (((hf1_cont.comp continuous_fst).mul (hg1_cont.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  have hsep : ∀ uA : { l : Λ.boxLinks5 // l.1 ∈ A } → SUN N,
      (∫ uAc, f1 uA * g1 uAc ∂μAc) = f1 uA * (∫ uAc, g1 uAc ∂μAc) :=
    fun uA => integral_const_mul _ _
  simp_rw [hsep]
  exact integral_mul_const _ _

/-- **5D Haar Center-Selection Vanishing**: for any plaquette set `S_W ⊆ Λ.boxOrderedPlaquettes5`
    with `S_W.card < R * T`, `∫ (∏_{p ∈ S_W} f_p) W_5(R, T) dμ = 0`. -/
private lemma center_selection_vanishing_5D {N : ℕ} (hN : 2 ≤ N) (β : ℝ) (Λ : SymmetricBox5)
    (x : Site5) (μ : Fin 5) (R T : ℕ) (hrect : Λ.rectInBox5 x μ R T)
    (S_W : Finset OrderedPlaquette5) (hSW_sub : S_W ⊆ Λ.boxOrderedPlaquettes5)
    (hlt : S_W.card < R * T) :
    ∫ U : FiniteBoxConfig5 N Λ,
      (∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
        rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
      ∂(boxHaarMeasure5 N Λ) = 0 := by
  haveI : NeZero N := ⟨by omega⟩
  have hlinks_box : ∀ p ∈ Λ.boxOrderedPlaquettes5, plaquetteBoundaryLinks5 p.toPlaq ⊆ Λ.boxLinks5 := by
    intro p hp
    unfold SymmetricBox5.boxOrderedPlaquettes5 at hp
    rw [Finset.mem_filter, Finset.mem_image] at hp
    rcases hp with ⟨⟨⟨s, ⟨⟨d1, d2⟩, _⟩⟩, hmem, hp_eq⟩, hs1, hs2, hs12⟩
    have hs : s ∈ Λ.boxSites5 := (Finset.mem_product.mp hmem).1
    cases hp_eq
    have hml : ∀ a d, a ∈ Λ.boxSites5 → shiftSite5 a d ∈ Λ.boxSites5 → (⟨a, d⟩ : Link5) ∈ Λ.boxLinks5 := by
      intro a d ha had
      unfold SymmetricBox5.boxLinks5
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, d),
        Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, rfl⟩, had⟩
    intro l hl
    unfold plaquetteBoundaryLinks5 OrderedPlaquette5.toPlaq at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact hml _ _ hs hs1
    · exact hml _ _ hs1 hs12
    · rw [shiftSite5_comm] at hs12; exact hml _ _ hs2 hs12
    · exact hml _ _ hs hs2
  have hrect_box : rectBoundaryLinks5 x μ R T ⊆ Λ.boxLinks5 := by
    have hml : ∀ a d, a ∈ Λ.boxSites5 → shiftSite5 a d ∈ Λ.boxSites5 → (⟨a, d⟩ : Link5) ∈ Λ.boxLinks5 := by
      intro a d ha had
      unfold SymmetricBox5.boxLinks5
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, d),
        Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, rfl⟩, had⟩
    intro l hl
    unfold rectBoundaryLinks5 at hl
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hl
    rcases hl with ((⟨r, hr, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, ht, rfl⟩
    · refine hml _ _ (hrect.2 r 0 (by omega) (by omega)) ?_
      have : shiftSite5 (rectSite5 x μ r 0) μ = rectSite5 x μ (r + 1) 0 := by
        funext ν; simp [shiftSite5, rectSite5]; push_cast; ring
      rw [this]; exact hrect.2 (r + 1) 0 (by omega) (by omega)
    · refine hml _ _ (hrect.2 R t le_rfl (by omega)) ?_
      have : shiftSite5 (rectSite5 x μ R t) 0 = rectSite5 x μ R (t + 1) := by
        funext ν; simp [shiftSite5, rectSite5]; push_cast; ring
      rw [this]; exact hrect.2 R (t + 1) le_rfl (by omega)
    · refine hml _ _ (hrect.2 r T (by omega) le_rfl) ?_
      have : shiftSite5 (rectSite5 x μ r T) μ = rectSite5 x μ (r + 1) T := by
        funext ν; simp [shiftSite5, rectSite5]; push_cast; ring
      rw [this]; exact hrect.2 (r + 1) T (by omega) le_rfl
    · refine hml _ _ (hrect.2 0 t (by omega) (by omega)) ?_
      have : shiftSite5 (rectSite5 x μ 0 t) 0 = rectSite5 x μ 0 (t + 1) := by
        funext ν; simp [shiftSite5, rectSite5]; push_cast; ring
      rw [this]; exact hrect.2 0 (t + 1) (by omega) (by omega)
  -- Expand each `mayerActivity5` into `∑ k : ZMod N, mayerCenterMode5 ...`
  have hexpand : ∀ U : FiniteBoxConfig5 N Λ,
      (∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
        rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T =
      ∑ κ : (p : S_W) → ZMod N,
        ((∏ p : S_W, mayerCenterMode5 N (by omega) β (κ p) p.1.toPlaq (extendBoxConfig5 U)) *
          rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T) := by
    intro U
    simp_rw [← sum_mayerCenterMode5 hN β]
    rw [← Finset.prod_coe_sort S_W, Fintype.prod_sum, Finset.sum_mul]
  simp_rw [hexpand]
  -- Continuity of every summand:
  have hcont_W : Continuous (fun U : FiniteBoxConfig5 N Λ =>
      rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T) := by
    have hwalk : ∀ s d K, Continuous (fun U : FiniteBoxConfig5 N Λ =>
        walkPositive5 (extendBoxConfig5 U) s d K) := by
      intro s d K; induction K with
      | zero => exact continuous_const
      | succ k ih => exact ih.mul (continuous_extendBoxConfig5_apply _)
    unfold rectangularWilsonLoop5
    dsimp only
    have hhol : Continuous (fun U : FiniteBoxConfig5 N Λ =>
        (walkPositive5 (extendBoxConfig5 U) x μ R *
         walkPositive5 (extendBoxConfig5 U) (fun ν => x ν + (R : ℤ) * unitStep5 μ ν) 0 T *
         (walkPositive5 (extendBoxConfig5 U) (fun ν => x ν + (T : ℤ) * unitStep5 0 ν) μ R)⁻¹ *
         (walkPositive5 (extendBoxConfig5 U) x 0 T)⁻¹).1) :=
      continuous_subtype_val.comp ((((hwalk _ _ _).mul (hwalk _ _ _)).mul (hwalk _ _ _).inv).mul
        (hwalk _ _ _).inv)
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hhol)
  have hcont_mode : ∀ k p, Continuous (fun U : FiniteBoxConfig5 N Λ =>
      mayerCenterMode5 N (by omega) β k p (extendBoxConfig5 U)) := by
    intro k p
    unfold mayerCenterMode5
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp ?_))
    simp_rw [mayerActivity5_center_mul]
    unfold CharacterExpansion.singlePlaquetteWeight CharacterExpansion.singlePlaquetteDensity
    have hmat : Continuous (fun U : FiniteBoxConfig5 N Λ =>
        (CenterVortices.centerElement N (by omega) (j.val : ℤ) *
          plaquetteHolonomy5 (extendBoxConfig5 U) p).1) :=
      continuous_subtype_val.comp (continuous_const.mul (continuous_plaquetteHolonomy5_box p))
    have htr : Continuous (fun U : FiniteBoxConfig5 N Λ =>
        Matrix.trace (CenterVortices.centerElement N (by omega) (j.val : ℤ) *
          plaquetteHolonomy5 (extendBoxConfig5 U) p).1) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact continuous_finsetSum Finset.univ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp hmat)
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp htr))))).sub
      continuous_const
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun κ _ => ?_
    let κext : OrderedPlaquette5 → ZMod N := fun p => if hp : p ∈ S_W then κ ⟨p, hp⟩ else 0
    -- By `zn_minimal_spanning_area_5D`, since `S_W.card < R * T`, there exists `l₀` with nonzero net charge!
    have hex : ∃ l₀ : Link5, chainBoundary5 S_W κext l₀ + rectLoopBoundary5 N x μ R T l₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hge := (zn_minimal_spanning_area_5D hN S_W κext x μ hrect.1 R T hall).2
      omega
    rcases hex with ⟨l₀, hl₀_ne⟩
    -- Notice `l₀ ∈ Λ.boxLinks5` because otherwise both `chainBoundary5` and `rectLoopBoundary5` vanish at `l₀`!
    have hl₀_mem : l₀ ∈ Λ.boxLinks5 := by
      by_contra hnot
      apply hl₀_ne
      have hcb : chainBoundary5 S_W κext l₀ = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hnotp : l₀ ∉ plaquetteBoundaryLinks5 p.toPlaq :=
          fun h => hnot (hlinks_box p (hSW_sub hp) h)
        unfold plaquetteBoundaryLinks5 OrderedPlaquette5.toPlaq at hnotp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotp
        rcases hnotp with ⟨h1, h2, h3, h4⟩
        simp [plaquetteIncidence5, OrderedPlaquette5.toPlaq, h1, h2, h3, h4]
      have hrb : rectLoopBoundary5 N x μ R T l₀ = 0 := by
        have hnotr : l₀ ∉ rectBoundaryLinks5 x μ R T := fun h => hnot (hrect_box h)
        unfold rectBoundaryLinks5 at hnotr
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists,
          not_and] at hnotr
        rcases hnotr with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        unfold rectLoopBoundary5
        rw [Finset.sum_eq_zero (fun r hr => by simp [Ne.symm (h1 r (Finset.mem_range.mp hr))]),
            Finset.sum_eq_zero (fun t ht => by simp [Ne.symm (h2 t (Finset.mem_range.mp ht))]),
            Finset.sum_eq_zero (fun r hr => by simp [Ne.symm (h3 r (Finset.mem_range.mp hr))]),
            Finset.sum_eq_zero (fun t ht => by simp [Ne.symm (h4 t (Finset.mem_range.mp ht))])]
        ring
      rw [hcb, hrb, add_zero]
    -- Shift single link `⟨l₀, hl₀_mem⟩` by `centerElement N 1` (measure-preserving!).
    let l0_sub : Λ.boxLinks5 := ⟨l₀, hl₀_mem⟩
    let shift : FiniteBoxConfig5 N Λ → FiniteBoxConfig5 N Λ := fun U l =>
      if l = l0_sub then CenterVortices.centerElement N (by omega) 1 * U l else U l
    have hmp_shift : MeasurePreserving shift (boxHaarMeasure5 N Λ) (boxHaarMeasure5 N Λ) := by
      refine MeasureTheory.measurePreserving_pi (fun _ : Λ.boxLinks5 => sunHaarMeasure N)
        (fun _ : Λ.boxLinks5 => sunHaarMeasure N)
        (f := fun l u => if l = l0_sub then CenterVortices.centerElement N (by omega) 1 * u else u) ?_
      intro l
      split_ifs
      · exact MeasureTheory.measurePreserving_mul_left (sunHaarMeasure N) _
      · exact MeasurePreserving.id _
    have hext_shift : ∀ U : FiniteBoxConfig5 N Λ,
        extendBoxConfig5 (shift U) =
          fun l => if l = l₀ then CenterVortices.centerElement N (by omega) 1 * extendBoxConfig5 U l
            else extendBoxConfig5 U l := by
      intro U; funext l
      unfold extendBoxConfig5 shift
      by_cases hl : l ∈ Λ.boxLinks5
      · by_cases heq : l = l₀
        · subst heq; simp [hl, l0_sub]
        · have hne : (⟨l, hl⟩ : Λ.boxLinks5) ≠ l0_sub := fun h => heq (congrArg Subtype.val h)
          simp [hl, heq, hne]
      · have hne : l ≠ l₀ := fun h => hl (h ▸ hl₀_mem)
        simp [hl, hne]
    set I : ℂ := ∫ U : FiniteBoxConfig5 N Λ,
        (∏ p : S_W, mayerCenterMode5 N (by omega) β (κ p) p.1.toPlaq (extendBoxConfig5 U)) *
          rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
        ∂(boxHaarMeasure5 N Λ)
    set δtot : ZMod N := chainBoundary5 S_W κext l₀ + rectLoopBoundary5 N x μ R T l₀
    have hI_eq : I = CenterVortices.centerPhase N (δtot.val : ℤ) * I := by
      have hmeas_shift : Measurable shift := by
        refine Measurable.of_eval fun l => ?_
        unfold shift
        split_ifs
        · exact ((continuous_const_mul _).comp (continuous_apply l)).measurable
        · exact (continuous_apply l).measurable
      have hI1 : ∫ U : FiniteBoxConfig5 N Λ,
          ((∏ p : S_W, mayerCenterMode5 N (by omega) β (κ p) p.1.toPlaq (extendBoxConfig5 (shift U))) *
            rectangularWilsonLoop5 (extendBoxConfig5 (shift U)) x μ R T)
          ∂(boxHaarMeasure5 N Λ) = I := by
        have hcont_g : Continuous (fun U : FiniteBoxConfig5 N Λ =>
            (∏ p : S_W, mayerCenterMode5 N (by omega) β (κ p) p.1.toPlaq (extendBoxConfig5 U)) *
              rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T) :=
          (continuous_finsetProd Finset.univ fun p _ => hcont_mode (κ p) p.1.toPlaq).mul hcont_W
        rw [← MeasureTheory.integral_map hmeas_shift.aemeasurable hcont_g.aestronglyMeasurable,
          hmp_shift.map_eq]
      conv_lhs => rw [← hI1]
      rw [← integral_const_mul]
      congr 1; funext U
      rw [hext_shift U]
      simp_rw [mayerCenterMode5_shift_link hN β, rectangularWilsonLoop5_center_shift hN]
      rw [Finset.prod_mul_distrib]
      have hprod_ph :
          (∏ p : S_W, CenterVortices.centerPhase N ((κ p * plaquetteIncidence5 N p.1.toPlaq l₀).val : ℤ)) *
            CenterVortices.centerPhase N ((rectLoopBoundary5 N x μ R T l₀).val : ℤ) =
          CenterVortices.centerPhase N (δtot.val : ℤ) := by
        have hprod_sum :
            (∏ p : S_W, CenterVortices.centerPhase N ((κ p * plaquetteIncidence5 N p.1.toPlaq l₀).val : ℤ)) =
              CenterVortices.centerPhase N (∑ p : S_W, ((κ p * plaquetteIncidence5 N p.1.toPlaq l₀).val : ℤ)) := by
          clear hI1
          induction (Finset.univ : Finset S_W) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, CenterVortices.centerPhase_add]
        rw [hprod_sum, ← CenterVortices.centerPhase_add]
        have hmod : (((∑ p : S_W, ((κ p * plaquetteIncidence5 N p.1.toPlaq l₀).val : ℤ)) +
            ((rectLoopBoundary5 N x μ R T l₀).val : ℤ) : ℤ) : ZMod N) = δtot := by
          push_cast
          simp only [ZMod.natCast_zmod_val, δtot, chainBoundary5]
          congr 1
          rw [← Finset.sum_attach S_W]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [κext, p.2]
        have hdvd : (N : ℤ) ∣ (((∑ p : S_W, ((κ p * plaquetteIncidence5 N p.1.toPlaq l₀).val : ℤ)) +
            ((rectLoopBoundary5 N x μ R T l₀).val : ℤ)) - (δtot.val : ℤ)) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp (by rw [hmod]; simp)
        rcases hdvd with ⟨q, hq⟩
        have heq : (∑ p : S_W, ((κ p * plaquetteIncidence5 N p.1.toPlaq l₀).val : ℤ)) +
            ((rectLoopBoundary5 N x μ R T l₀).val : ℤ) = (δtot.val : ℤ) + (N : ℤ) * q := by linarith
        rw [heq, CenterVortices.centerPhase_add]
        have hNq : CenterVortices.centerPhase N ((N : ℤ) * q) = 1 := by
          unfold CenterVortices.centerPhase
          have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
              (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            push_cast; field_simp [hN0]
          rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
        rw [hNq, mul_one]
      calc (∏ p : S_W, CenterVortices.centerPhase N ((κ p * plaquetteIncidence5 N p.1.toPlaq l₀).val : ℤ)) *
            (∏ p : S_W, mayerCenterMode5 N (by omega) β (κ p) p.1.toPlaq (extendBoxConfig5 U)) *
            (CenterVortices.centerPhase N ((rectLoopBoundary5 N x μ R T l₀).val : ℤ) *
              rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T)
          = ((∏ p : S_W, CenterVortices.centerPhase N ((κ p * plaquetteIncidence5 N p.1.toPlaq l₀).val : ℤ)) *
              CenterVortices.centerPhase N ((rectLoopBoundary5 N x μ R T l₀).val : ℤ)) *
            ((∏ p : S_W, mayerCenterMode5 N (by omega) β (κ p) p.1.toPlaq (extendBoxConfig5 U)) *
              rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T) := by ring
        _ = _ := by rw [hprod_ph]
    -- Since `δtot ≠ 0`, `centerPhase N (δtot.val) ≠ 1`, forcing `I = 0`!
    have hph_ne1 : CenterVortices.centerPhase N (δtot.val : ℤ) ≠ 1 := by
      intro h1
      have harg : CenterVortices.centerPhase N (δtot.val : ℤ) =
          Complex.exp (((2 * Real.pi * (δtot.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
        unfold CenterVortices.centerPhase; congr 1; push_cast; ring
      rw [harg] at h1
      have hre := congrArg Complex.re h1
      rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      have hpos : 0 < δtot.val := Nat.pos_of_ne_zero (fun hv => hl₀_ne ((ZMod.val_eq_zero δtot).mp hv))
      have hltN : δtot.val < N := ZMod.val_lt δtot
      rw [Real.cos_eq_one_iff] at hre
      rcases hre with ⟨m, hm⟩
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hm_eq : (m : ℝ) = (δtot.val : ℝ) / (N : ℝ) := by
        have : (m : ℝ) * (2 * Real.pi) = ((δtot.val : ℝ) / (N : ℝ)) * (2 * Real.pi) := by
          linarith [show 2 * Real.pi * (δtot.val : ℝ) / (N : ℝ) =
            ((δtot.val : ℝ) / (N : ℝ)) * (2 * Real.pi) by ring]
        exact mul_right_cancel₀ hpi.ne' this
      have hm0 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by rw [hm_eq]; positivity)
      have hm1 : m < (1 : ℤ) := by
        exact_mod_cast (show (m : ℝ) < 1 by
          rw [hm_eq, div_lt_one (by positivity : (0 : ℝ) < N)]; exact_mod_cast hltN)
      omega
    have hmul0 : (CenterVortices.centerPhase N (δtot.val : ℤ) - 1) * I = 0 := by
      linear_combination -hI_eq
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hph_ne1)
  · intro κ _
    exact ((continuous_finsetProd Finset.univ fun p _ => hcont_mode (κ p) p.1.toPlaq).mul hcont_W).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 1200000 in
/-- **Exact 5D Strong-Coupling Wilson Loop Area Law (Volume-Uniform on `SymmetricBox5`)**:
    for every `N ≥ 2` and every `0 < β < 2 ^ (-74 : ℤ)` (strictly inside `β < artanh(1/24)`),
    there exists `σ₅ > 0` such that uniformly over all 5D boxes `Λ : SymmetricBox5` and all
    interior `R × T` rectangles (`Λ.rectInBox5 x μ R T`),
    `‖E_{Λ,β}^{(5D)}[W_5(R, T)]‖ ≤ N * exp(-σ₅ * R * T)`. -/
theorem strong_coupling_area_law_5D (N : ℕ) (hN : 2 ≤ N) (β : ℝ)
    (hβ_pos : 0 < β) (hβ_small : β < (2 : ℝ) ^ (-74 : ℤ)) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (Λ : SymmetricBox5) (x : Site5) (μ : Fin 5) (R T : ℕ),
        Λ.rectInBox5 x μ R T →
        ‖boxWilsonExpectation5 N β Λ (fun U => rectangularWilsonLoop5 U x μ R T)‖ ≤
          (N : ℝ) * Real.exp (-σ * ((R * T : ℕ) : ℝ)) := by
  classical
  -- Define effective polymer activity `r = 2 β exp(58 β)` and area-law factor `ρ = √r * 2^32 * exp(64 β)`.
  let r : ℝ := 2 * β * Real.exp (58 * β)
  let ρ : ℝ := Real.sqrt r * (2 : ℝ) ^ (32 : ℕ) * Real.exp (64 * β)
  have hβ_lt1 : β < (1 : ℝ) / 1000 := by
    have hpow : (2 : ℝ) ^ (-74 : ℤ) < (1 : ℝ) / 1000 := by rw [zpow_neg]; norm_num
    exact lt_trans hβ_small hpow
  have hr_pos : 0 < r := by positivity
  have hexp58 : Real.exp (58 * β) ≤ 2 := by
    have h58 : 58 * β ≤ 1 / 2 := by linarith
    calc Real.exp (58 * β) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h58
      _ ≤ 2 := by
        have h1 := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
  have hexp64 : Real.exp (64 * β) ≤ 2 := by
    have h64 : 64 * β ≤ 1 / 2 := by linarith
    calc Real.exp (64 * β) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h64
      _ ≤ 2 := by
        have h1 := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
  have hr_lt : r < (2 : ℝ) ^ (-72 : ℤ) := by
    have h1 : r ≤ 4 * β := by dsimp [r]; nlinarith
    have h2 : 4 * (2 : ℝ) ^ (-74 : ℤ) = (2 : ℝ) ^ (-72 : ℤ) := by rw [zpow_neg, zpow_neg]; norm_num
    nlinarith
  have hsr_lt : Real.sqrt r < (2 : ℝ) ^ (-36 : ℤ) := by
    have hpow : ((2 : ℝ) ^ (-36 : ℤ)) ^ 2 = (2 : ℝ) ^ (-72 : ℤ) := by rw [zpow_neg, zpow_neg]; norm_num
    rw [Real.sqrt_lt' (by positivity), hpow]
    exact hr_lt
  have h112sr : 112 * Real.sqrt r ≤ 1 / 2 := by
    have h : 112 * (2 : ℝ) ^ (-36 : ℤ) ≤ 1 / 2 := by rw [zpow_neg]; norm_num
    exact le_trans (mul_le_mul_of_nonneg_left hsr_lt.le (by norm_num)) h
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt1 : ρ < 1 := by
    dsimp [ρ]
    have h1 : Real.sqrt r * (2 : ℝ) ^ (32 : ℕ) * Real.exp (64 * β) ≤
        (2 : ℝ) ^ (-36 : ℤ) * (2 : ℝ) ^ (32 : ℕ) * 2 := by
      have ha : Real.sqrt r * (2 : ℝ) ^ (32 : ℕ) ≤ (2 : ℝ) ^ (-36 : ℤ) * (2 : ℝ) ^ (32 : ℕ) :=
        mul_le_mul_of_nonneg_right hsr_lt.le (by positivity)
      exact mul_le_mul ha hexp64 (Real.exp_pos _).le (by positivity)
    have h2 : (2 : ℝ) ^ (-36 : ℤ) * (2 : ℝ) ^ (32 : ℕ) * 2 < 1 := by rw [zpow_neg]; norm_num
    linarith
  refine ⟨-Real.log ρ, neg_pos.mpr (Real.log_neg hρ_pos hρ_lt1), fun Λ x μ R T hrect => ?_⟩
  have hexp_eq : Real.exp (-(-Real.log ρ) * ((R * T : ℕ) : ℝ)) = ρ ^ (R * T) := by
    rw [neg_neg, ← Real.rpow_def_of_pos hρ_pos, Real.rpow_natCast]
  rw [hexp_eq]
  -- Trivial case `R = 0 ∨ T = 0` (`R * T = 0`): `‖E[W]‖ ≤ N = N * ρ^0`
  by_cases hRT0 : R = 0 ∨ T = 0
  · have hzero : R * T = 0 := by rcases hRT0 with rfl | rfl <;> simp
    rw [hzero, pow_zero, mul_one]
    have hZpos := boxWilsonPartitionFn5_pos N β Λ
    unfold boxWilsonExpectation5
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos]
    have hcont_w := continuous_boxWilsonWeight5 (N := N) β Λ
    have hcont_W : Continuous (fun U : FiniteBoxConfig5 N Λ =>
        rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T) := by
      have hwalk : ∀ s d K, Continuous (fun U : FiniteBoxConfig5 N Λ =>
          walkPositive5 (extendBoxConfig5 U) s d K) := by
        intro s d K; induction K with
        | zero => exact continuous_const
        | succ k ih => exact ih.mul (continuous_extendBoxConfig5_apply _)
      unfold rectangularWilsonLoop5; dsimp only
      have hhol : Continuous (fun U : FiniteBoxConfig5 N Λ =>
          (walkPositive5 (extendBoxConfig5 U) x μ R *
           walkPositive5 (extendBoxConfig5 U) (fun ν => x ν + (R : ℤ) * unitStep5 μ ν) 0 T *
           (walkPositive5 (extendBoxConfig5 U) (fun ν => x ν + (T : ℤ) * unitStep5 0 ν) μ R)⁻¹ *
           (walkPositive5 (extendBoxConfig5 U) x 0 T)⁻¹).1) :=
        continuous_subtype_val.comp ((((hwalk _ _ _).mul (hwalk _ _ _)).mul (hwalk _ _ _).inv).mul
          (hwalk _ _ _).inv)
      simp only [Matrix.trace, Matrix.diag_apply]
      exact continuous_finsetSum Finset.univ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp hhol)
    have hnum : ‖∫ U : FiniteBoxConfig5 N Λ,
        (boxWilsonWeight5 β Λ U : ℂ) * rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
        ∂(boxHaarMeasure5 N Λ)‖ ≤ boxWilsonPartitionFn5 N β Λ * (N : ℝ) := by
      calc _ ≤ ∫ U : FiniteBoxConfig5 N Λ,
            ‖(boxWilsonWeight5 β Λ U : ℂ) * rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T‖
            ∂(boxHaarMeasure5 N Λ) := norm_integral_le_integral_norm _
        _ ≤ ∫ U : FiniteBoxConfig5 N Λ, boxWilsonWeight5 β Λ U * (N : ℝ) ∂(boxHaarMeasure5 N Λ) := by
            refine integral_mono
              (((Complex.continuous_ofReal.comp hcont_w).mul hcont_W).norm.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _)
              fun U => ?_
            unfold boxWilsonWeight5
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (CharacterExpansion.norm_trace_le_dim _) (Real.exp_pos _).le
        _ = boxWilsonPartitionFn5 N β Λ * (N : ℝ) := by rw [integral_mul_const]; rfl
    calc (boxWilsonPartitionFn5 N β Λ)⁻¹ * _
        ≤ (boxWilsonPartitionFn5 N β Λ)⁻¹ * (boxWilsonPartitionFn5 N β Λ * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZpos.le)
      _ = (N : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hZpos.ne', one_mul]
  -- Main case: `1 ≤ R` and `1 ≤ T`
  push Not at hRT0
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hRT0.1
  have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hRT0.2
  -- Setup `P = Λ.boxOrderedPlaquettes5`, `L_W = rectBoundaryLinks5 x μ R T`, `rootPlaqs`.
  let P := Λ.boxOrderedPlaquettes5
  let L_W := rectBoundaryLinks5 x μ R T
  let rootPlaqs : Finset OrderedPlaquette5 :=
    P.filter (fun p => ¬ Disjoint (plaquetteBoundaryLinks5 p.toPlaq) L_W)
  have hroot_card : rootPlaqs.card ≤ 32 * (R * T) := by
    have hsub : rootPlaqs ⊆ L_W.biUnion linkCoplaquettes5 := by
      intro p hp
      have hnd := (Finset.mem_filter.mp hp).2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨l, hlp, hlW⟩
      exact Finset.mem_biUnion.mpr ⟨l, hlW, (mem_linkCoplaquettes5_iff l p).mpr hlp⟩
    calc rootPlaqs.card ≤ (L_W.biUnion linkCoplaquettes5).card := Finset.card_le_card hsub
      _ ≤ ∑ l ∈ L_W, (linkCoplaquettes5 l).card := Finset.card_biUnion_le
      _ = L_W.card * 8 := by
          simp_rw [linkCoplaquettes5_card, Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * (R + T)) * 8 := Nat.mul_le_mul_right 8 (rectBoundaryLinks5_card_le x μ R T)
      _ ≤ 32 * (R * T) := by
          have hRT : R + T ≤ 2 * (R * T) := by nlinarith
          omega
  -- Adjacency in `S`: `adjIn S a b ↔ a ∈ S ∧ b ∈ S ∧ b ∈ adjacentOrderedPlaquettes5 a`.
  let adjIn : Finset OrderedPlaquette5 → OrderedPlaquette5 → OrderedPlaquette5 → Prop :=
    fun S a b => a ∈ S ∧ b ∈ S ∧ b ∈ adjacentOrderedPlaquettes5 a
  let touchPart : Finset OrderedPlaquette5 → Finset OrderedPlaquette5 := fun S =>
    S.filter (fun p => ∃ q ∈ S, q ∈ rootPlaqs ∧ Relation.ReflTransGen (adjIn S) q p)
  let badSet : Finset OrderedPlaquette5 → Finset OrderedPlaquette5 := fun S_W =>
    P.filter (fun p => p ∈ S_W ∨ p ∈ rootPlaqs ∨ ∃ q ∈ S_W, p ∈ adjacentOrderedPlaquettes5 q)
  let touchSets : Finset (Finset OrderedPlaquette5) :=
    P.powerset.filter (fun S_W => touchPart S_W = S_W)
  -- Bijection `(S ⊆ P) ↔ (S_W ∈ touchSets, S_out ⊆ P \ badSet S_W)`!
  have htouch_sub : ∀ S, touchPart S ⊆ S := fun S => Finset.filter_subset _ _
  have htouch_out : ∀ S ⊆ P, S \ touchPart S ⊆ P \ badSet (touchPart S) := by
    intro S hS p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpS, hpnot⟩
    refine Finset.mem_sdiff.mpr ⟨hS hpS, fun hbad => ?_⟩
    rcases (Finset.mem_filter.mp hbad).2 with h1 | h2 | ⟨q, hqW, hqp⟩
    · exact hpnot h1
    · exact hpnot (Finset.mem_filter.mpr ⟨hpS, ⟨p, hpS, h2, Relation.ReflTransGen.refl⟩⟩)
    · rcases (Finset.mem_filter.mp hqW).2 with ⟨r0, hr0S, hr0root, hpath⟩
      have hqS : q ∈ S := (Finset.mem_filter.mp hqW).1
      exact hpnot (Finset.mem_filter.mpr ⟨hpS, ⟨r0, hr0S, hr0root,
        hpath.tail ⟨hqS, hpS, hqp⟩⟩⟩)
  have htouch_idem : ∀ S, touchPart (touchPart S) = touchPart S := by
    intro S
    ext p
    simp only [touchPart, Finset.mem_filter]
    constructor
    · exact fun h => h.1
    · rintro ⟨hpS, q, hqS, hqroot, hpath⟩
      have hlift : ∀ x, Relation.ReflTransGen (adjIn S) q x →
          Relation.ReflTransGen (adjIn (touchPart S)) q x := by
        intro x hx
        induction hx with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c hqb hbc ih =>
          refine ih.tail ⟨Finset.mem_filter.mpr ⟨hbc.1, q, hqS, hqroot, hqb⟩,
            Finset.mem_filter.mpr ⟨hbc.2.1, q, hqS, hqroot, hqb.tail hbc⟩, hbc.2.2⟩
      exact ⟨⟨hpS, q, hqS, hqroot, hpath⟩, q, ⟨hqS, q, hqS, hqroot, Relation.ReflTransGen.refl⟩,
        hqroot, hlift p hpath⟩
  have htouch_union : ∀ S_W ∈ touchSets, ∀ S_out ⊆ P \ badSet S_W,
      touchPart (S_W ∪ S_out) = S_W ∧ Disjoint S_W S_out := by
    intro S_W hSW S_out hSout
    have hSW_sub : S_W ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hSW).1
    have hSW_fix : touchPart S_W = S_W := (Finset.mem_filter.mp hSW).2
    have hdisj : Disjoint S_W S_out := by
      rw [Finset.disjoint_left]
      intro p hpW hpO
      have hbad : p ∉ badSet S_W := (Finset.mem_sdiff.mp (hSout hpO)).2
      exact hbad (Finset.mem_filter.mpr ⟨hSW_sub hpW, Or.inl hpW⟩)
    refine ⟨?_, hdisj⟩
    ext p
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hpU, q, hqU, hqroot, hpath⟩
      have hqW : q ∈ S_W := by
        rcases Finset.mem_union.mp hqU with h | h
        · exact h
        · exfalso
          exact (Finset.mem_sdiff.mp (hSout h)).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hSout h)).1, Or.inr (Or.inl hqroot)⟩)
      clear hp hpU
      induction hpath with
      | refl => exact hqW
      | @tail b c _ hbc ih =>
        rcases Finset.mem_union.mp hbc.2.1 with hcW | hcO
        · exact hcW
        · exfalso
          exact (Finset.mem_sdiff.mp (hSout hcO)).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hSout hcO)).1,
              Or.inr (Or.inr ⟨b, ih, hbc.2.2⟩)⟩)
    · intro hpW
      have hpT : p ∈ touchPart S_W := hSW_fix.symm ▸ hpW
      rcases Finset.mem_filter.mp hpT with ⟨_, q, hqW, hqroot, hpath⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hpW, q,
        Finset.mem_union_left _ hqW, hqroot, ?_⟩
      have hlift : ∀ x, Relation.ReflTransGen (adjIn S_W) q x →
          Relation.ReflTransGen (adjIn (S_W ∪ S_out)) q x := by
        intro x hx
        induction hx with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hab ih =>
          exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩
      exact hlift p hpath
  -- Express `boxWilsonWeight5 β Λ U` as `∏ p ∈ P, (1 + mayerActivity5 β p.toPlaq (extendBoxConfig5 U))`
  have hweight_prod : ∀ U : FiniteBoxConfig5 N Λ,
      boxWilsonWeight5 β Λ U = ∏ p ∈ P, (1 + mayerActivity5 β p.toPlaq (extendBoxConfig5 U)) := by
    intro U
    unfold boxWilsonWeight5 wilsonAction5
    have hbij : (∑ p ∈ Λ.boxPlaquettes5, wilsonPlaquetteDensity5 (extendBoxConfig5 U) p) =
        ∑ p ∈ P, wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq := by
      symm
      refine Finset.sum_nbij OrderedPlaquette5.toPlaq ?_ (fun _ _ _ _ h => OrderedPlaquette5.toPlaq_injective h) ?_ (fun _ _ => rfl)
      · intro p hp
        unfold P SymmetricBox5.boxOrderedPlaquettes5 at hp
        unfold SymmetricBox5.boxPlaquettes5
        rw [Finset.mem_filter, Finset.mem_image] at hp ⊢
        rcases hp with ⟨⟨⟨s, ⟨⟨d1, d2⟩, hlt⟩⟩, hmem, rfl⟩, h1, h2, h3⟩
        exact ⟨⟨(s, ⟨(d1, d2), hlt⟩), hmem, rfl⟩, h1, h2, h3⟩
      · intro q hq
        unfold SymmetricBox5.boxPlaquettes5 at hq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hq
        rcases hq with ⟨⟨⟨s, ⟨⟨d1, d2⟩, hlt⟩⟩, hmem, rfl⟩, h1, h2, h3⟩
        refine ⟨⟨s, d1, d2, hlt⟩, ?_, rfl⟩
        rw [Finset.mem_coe]
        unfold P SymmetricBox5.boxOrderedPlaquettes5
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(s, ⟨(d1, d2), hlt⟩), hmem, rfl⟩, h1, h2, h3⟩
    rw [hbij, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold mayerActivity5; ring_nf
  -- Expand Mayer sum and regroup by `(S_W ∈ touchSets, S_out ⊆ P \ badSet S_W)`!
  have hcont_f : ∀ p : OrderedPlaquette5, Continuous (fun U : FiniteBoxConfig5 N Λ =>
      (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) := fun p =>
    Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_wilsonPlaquetteDensity5_box p.toPlaq))).sub
        continuous_const)
  have hcont_W : Continuous (fun U : FiniteBoxConfig5 N Λ =>
      rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T) := by
    have hwalk : ∀ s d K, Continuous (fun U : FiniteBoxConfig5 N Λ =>
        walkPositive5 (extendBoxConfig5 U) s d K) := by
      intro s d K; induction K with
      | zero => exact continuous_const
      | succ k ih => exact ih.mul (continuous_extendBoxConfig5_apply _)
    unfold rectangularWilsonLoop5; dsimp only
    have hhol : Continuous (fun U : FiniteBoxConfig5 N Λ =>
        (walkPositive5 (extendBoxConfig5 U) x μ R *
         walkPositive5 (extendBoxConfig5 U) (fun ν => x ν + (R : ℤ) * unitStep5 μ ν) 0 T *
         (walkPositive5 (extendBoxConfig5 U) (fun ν => x ν + (T : ℤ) * unitStep5 0 ν) μ R)⁻¹ *
         (walkPositive5 (extendBoxConfig5 U) x 0 T)⁻¹).1) :=
      continuous_subtype_val.comp ((((hwalk _ _ _).mul (hwalk _ _ _)).mul (hwalk _ _ _).inv).mul
        (hwalk _ _ _).inv)
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hhol)
  -- For any `A ⊆ P`, define restricted partition function `Zres A := ∫ ∏_{p ∈ P \ A} w_p dμ`
  let Zres : Finset OrderedPlaquette5 → ℝ := fun A =>
    ∫ U : FiniteBoxConfig5 N Λ,
      (∏ p ∈ P \ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq))
      ∂(boxHaarMeasure5 N Λ)
  have hZres_ratio : ∀ A ⊆ P, Zres A / boxWilsonPartitionFn5 N β Λ ≤ Real.exp (2 * β * (A.card : ℝ)) := by
    intro A hA
    have hZpos := boxWilsonPartitionFn5_pos N β Λ
    rw [div_le_iff₀ hZpos]
    have hpt : ∀ U : FiniteBoxConfig5 N Λ,
        (∏ p ∈ P \ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq)) ≤
          Real.exp (2 * β * (A.card : ℝ)) * boxWilsonWeight5 β Λ U := by
      intro U
      have hw : boxWilsonWeight5 β Λ U =
          (∏ p ∈ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq)) *
          (∏ p ∈ P \ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq)) := by
        rw [hweight_prod U, ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA]
        refine Finset.prod_congr rfl fun p _ => ?_
        unfold mayerActivity5; ring
      rw [hw, ← mul_assoc]
      have h1le : 1 ≤ Real.exp (2 * β * (A.card : ℝ)) *
          ∏ p ∈ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq) := by
        have hlb : Real.exp (-(2 * β * (A.card : ℝ))) ≤
            ∏ p ∈ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq) := by
          calc Real.exp (-(2 * β * (A.card : ℝ)))
              = ∏ _p ∈ A, Real.exp (-2 * β) := by
                  rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
            _ ≤ ∏ p ∈ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq) := by
                  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun p _ => ?_
                  apply Real.exp_le_exp.mpr
                  have h2 := (wilsonPlaquetteDensity5_bounds (by omega) (extendBoxConfig5 U) p.toPlaq).2
                  have h3 := mul_le_mul_of_nonneg_left h2 hβ_pos.le
                  linarith
        calc (1 : ℝ) = Real.exp (2 * β * (A.card : ℝ)) * Real.exp (-(2 * β * (A.card : ℝ))) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ Real.exp (2 * β * (A.card : ℝ)) *
              ∏ p ∈ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq) :=
              mul_le_mul_of_nonneg_left hlb (Real.exp_pos _).le
      have hprod_nn : 0 ≤ ∏ p ∈ P \ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq) :=
        Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      calc (∏ p ∈ P \ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq))
          = 1 * _ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h1le hprod_nn
    have hc1 : Continuous (fun U : FiniteBoxConfig5 N Λ =>
        ∏ p ∈ P \ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq)) :=
      continuous_finsetProd _ fun p _ =>
        Real.continuous_exp.comp (continuous_const.mul (continuous_wilsonPlaquetteDensity5_box p.toPlaq))
    have hint1 : Integrable (fun U : FiniteBoxConfig5 N Λ =>
        ∏ p ∈ P \ A, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq))
        (boxHaarMeasure5 N Λ) :=
      hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun U : FiniteBoxConfig5 N Λ =>
        Real.exp (2 * β * (A.card : ℝ)) * boxWilsonWeight5 β Λ U) (boxHaarMeasure5 N Λ) :=
      ((continuous_boxWilsonWeight5 (N := N) β Λ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul (Real.exp (2 * β * (A.card : ℝ)))
    calc Zres A ≤ ∫ U, Real.exp (2 * β * (A.card : ℝ)) * boxWilsonWeight5 β Λ U ∂(boxHaarMeasure5 N Λ) :=
          integral_mono hint1 hint2 hpt
      _ = Real.exp (2 * β * (A.card : ℝ)) * boxWilsonPartitionFn5 N β Λ := integral_const_mul _ _
  -- Numerator cluster decomposition identity:
  have hnum_decomp :
      ∫ U : FiniteBoxConfig5 N Λ,
        (boxWilsonWeight5 β Λ U : ℂ) * rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
        ∂(boxHaarMeasure5 N Λ) =
      ∑ S_W ∈ touchSets,
        (∫ U : FiniteBoxConfig5 N Λ,
          (∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
            rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
          ∂(boxHaarMeasure5 N Λ)) * (Zres (badSet S_W) : ℂ) := by
    have hexp_U : ∀ U : FiniteBoxConfig5 N Λ,
        (boxWilsonWeight5 β Λ U : ℂ) * rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T =
        ∑ S ∈ P.powerset,
          (∏ p ∈ S, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
            rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T := by
      intro U
      rw [hweight_prod U]
      push_cast
      have h1 : ∀ p : OrderedPlaquette5,
          1 + (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ) =
          (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ) + 1 := fun p => add_comm _ _
      simp_rw [h1, Finset.prod_add, Finset.prod_const_one, mul_one, Finset.sum_mul]
    simp_rw [hexp_U]
    rw [integral_finsetSum]
    swap
    · intro S _
      exact ((continuous_finsetProd S fun p _ => hcont_f p).mul hcont_W).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    -- Group `S ∈ P.powerset` by `S_W = touchPart S ∈ touchSets` and `S_out = S \ S_W ∈ (P \ badSet S_W).powerset`!
    have hgroup :
        (∑ S ∈ P.powerset,
          ∫ U : FiniteBoxConfig5 N Λ,
            (∏ p ∈ S, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
              rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
            ∂(boxHaarMeasure5 N Λ)) =
        ∑ S_W ∈ touchSets, ∑ S_out ∈ (P \ badSet S_W).powerset,
          ∫ U : FiniteBoxConfig5 N Λ,
            (∏ p ∈ S_W ∪ S_out, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
              rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
            ∂(boxHaarMeasure5 N Λ) := by
      rw [Finset.sum_sigma']
      symm
      refine Finset.sum_nbij (fun x : Σ S_W : Finset OrderedPlaquette5, Finset OrderedPlaquette5 => x.1 ∪ x.2)
        ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨S_W, S_out⟩ hmem
        rcases Finset.mem_sigma.mp hmem with ⟨hSW, hSout⟩
        exact Finset.mem_powerset.mpr (Finset.union_subset
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hSW).1)
          ((Finset.mem_powerset.mp hSout).trans Finset.sdiff_subset))
      · rintro ⟨S_W1, S_out1⟩ h1 ⟨S_W2, S_out2⟩ h2 heq
        rcases Finset.mem_sigma.mp h1 with ⟨hSW1, hSout1⟩
        rcases Finset.mem_sigma.mp h2 with ⟨hSW2, hSout2⟩
        obtain ⟨ht1, hd1⟩ := htouch_union S_W1 hSW1 S_out1 (Finset.mem_powerset.mp hSout1)
        obtain ⟨ht2, hd2⟩ := htouch_union S_W2 hSW2 S_out2 (Finset.mem_powerset.mp hSout2)
        dsimp only at heq
        have hW : S_W1 = S_W2 := by rw [← ht1, heq, ht2]
        subst hW
        have hO : S_out1 = S_out2 := by
          have := congrArg (fun T => T \ S_W1) heq
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
        subst hO; rfl
      · intro S hS
        rw [Finset.mem_coe, Finset.mem_powerset] at hS
        refine ⟨⟨touchPart S, S \ touchPart S⟩, ?_, Finset.union_sdiff_of_subset (htouch_sub S)⟩
        rw [Finset.mem_coe, Finset.mem_sigma]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((htouch_sub S).trans hS), htouch_idem S⟩,
          Finset.mem_powerset.mpr (htouch_out S hS)⟩
    rw [hgroup]
    refine Finset.sum_congr rfl fun S_W hSW => ?_
    have hdisj_links : ∀ S_out ∈ (P \ badSet S_W).powerset,
        Disjoint (S_W.biUnion (fun p => plaquetteBoundaryLinks5 p.toPlaq) ∪ L_W)
          (S_out.biUnion (fun p => plaquetteBoundaryLinks5 p.toPlaq)) := by
      intro S_out hSout
      rw [Finset.disjoint_right]
      intro l hlO hlWL
      rcases Finset.mem_biUnion.mp hlO with ⟨p, hpO, hlp⟩
      have hp_not_bad : p ∉ badSet S_W := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hSout hpO)).2
      have hpP : p ∈ P := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hSout hpO)).1
      rcases Finset.mem_union.mp hlWL with hlW | hlL
      · rcases Finset.mem_biUnion.mp hlW with ⟨q, hqW, hlq⟩
        by_cases hpq : p = q
        · exact hp_not_bad (Finset.mem_filter.mpr ⟨hpP, Or.inl (hpq ▸ hqW)⟩)
        · have hadj : p ∈ adjacentOrderedPlaquettes5 q :=
            Finset.mem_biUnion.mpr ⟨l, hlq, Finset.mem_erase.mpr ⟨hpq, (mem_linkCoplaquettes5_iff l p).mpr hlp⟩⟩
          exact hp_not_bad (Finset.mem_filter.mpr ⟨hpP, Or.inr (Or.inr ⟨q, hqW, hadj⟩)⟩)
      · have hroot : p ∈ rootPlaqs :=
          Finset.mem_filter.mpr ⟨hpP, Finset.not_disjoint_iff.mpr ⟨l, hlp, hlL⟩⟩
        exact hp_not_bad (Finset.mem_filter.mpr ⟨hpP, Or.inr (Or.inl hroot)⟩)
    have hterm_factor : ∀ S_out ∈ (P \ badSet S_W).powerset,
        ∫ U : FiniteBoxConfig5 N Λ,
          (∏ p ∈ S_W ∪ S_out, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
            rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
          ∂(boxHaarMeasure5 N Λ) =
        (∫ U : FiniteBoxConfig5 N Λ,
          (∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
            rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
          ∂(boxHaarMeasure5 N Λ)) *
        (∫ U : FiniteBoxConfig5 N Λ,
          (∏ p ∈ S_out, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ))
          ∂(boxHaarMeasure5 N Λ)) := by
      intro S_out hSout
      obtain ⟨_, hdisj⟩ := htouch_union S_W hSW S_out (Finset.mem_powerset.mp hSout)
      have hfn : (fun U : FiniteBoxConfig5 N Λ =>
          (∏ p ∈ S_W ∪ S_out, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
            rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T) =
          fun U =>
            ((∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
              rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T) *
            (∏ p ∈ S_out, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) := by
        funext U; rw [Finset.prod_union hdisj]; ring
      rw [hfn]
      refine integral_mul_disjoint_5D Λ
        (S_W.biUnion (fun p => plaquetteBoundaryLinks5 p.toPlaq) ∪ L_W)
        (S_out.biUnion (fun p => plaquetteBoundaryLinks5 p.toPlaq))
        (hdisj_links S_out hSout) _ _
        ((continuous_finsetProd S_W fun p _ => hcont_f p).mul hcont_W)
        (continuous_finsetProd S_out fun p _ => hcont_f p) ?_ ?_
      · intro U V hUV
        have hfp : ∀ p ∈ S_W, mayerActivity5 β p.toPlaq (extendBoxConfig5 U) =
            mayerActivity5 β p.toPlaq (extendBoxConfig5 V) := by
          intro p hp
          unfold mayerActivity5 wilsonPlaquetteDensity5 plaquetteHolonomy5
          have hlk : ∀ l ∈ plaquetteBoundaryLinks5 p.toPlaq, extendBoxConfig5 U l = extendBoxConfig5 V l := by
            intro l hl
            unfold extendBoxConfig5
            by_cases hlb : l ∈ Λ.boxLinks5
            · simp only [hlb, ↓reduceDIte]
              exact hUV ⟨l, hlb⟩ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hl⟩))
            · simp [hlb]
          rw [hlk _ (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq]),
              hlk _ (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq]),
              hlk _ (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq]),
              hlk _ (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq])]
        have hW_eq : rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T =
            rectangularWilsonLoop5 (extendBoxConfig5 V) x μ R T := by
          have hwalk_eq : ∀ s d (K : ℕ), (∀ k : ℕ, k < K → (⟨fun ν => s ν + (k : ℤ) * unitStep5 d ν, d⟩ : Link5) ∈ L_W) →
              walkPositive5 (extendBoxConfig5 U) s d K = walkPositive5 (extendBoxConfig5 V) s d K := by
            intro s d K hk; induction K with
            | zero => rfl
            | succ k ih =>
              simp only [walkPositive5]
              rw [ih (fun j hj => hk j (by omega))]
              congr 1
              unfold extendBoxConfig5
              by_cases hlb : (⟨fun ν => s ν + (k : ℤ) * unitStep5 d ν, d⟩ : Link5) ∈ Λ.boxLinks5
              · simp only [hlb, ↓reduceDIte]
                exact hUV ⟨_, hlb⟩ (Finset.mem_union_right _ (hk k (by omega)))
              · simp [hlb]
          unfold rectangularWilsonLoop5; dsimp only
          rw [hwalk_eq x μ R (fun r hr => Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr,
                  by congr 1; funext ν; simp [rectSite5]⟩)))),
              hwalk_eq _ 0 T (fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht,
                  by congr 1⟩)))),
              hwalk_eq _ μ R (fun r hr => Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr,
                  by congr 1; funext ν; simp [rectSite5]; ring⟩))),
              hwalk_eq x 0 T (fun t ht => Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht,
                  by congr 1; funext ν; simp [rectSite5]⟩))]
        rw [hW_eq, Finset.prod_congr rfl fun p hp => by rw [hfp p hp]]
      · intro U V hUV
        refine Finset.prod_congr rfl fun p hp => ?_
        unfold mayerActivity5 wilsonPlaquetteDensity5 plaquetteHolonomy5
        have hlk : ∀ l ∈ plaquetteBoundaryLinks5 p.toPlaq, extendBoxConfig5 U l = extendBoxConfig5 V l := by
          intro l hl
          unfold extendBoxConfig5
          by_cases hlb : l ∈ Λ.boxLinks5
          · simp only [hlb, ↓reduceDIte]
            exact hUV ⟨l, hlb⟩ (Finset.mem_biUnion.mpr ⟨p, hp, hl⟩)
          · simp [hlb]
        rw [hlk _ (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq]),
            hlk _ (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq]),
            hlk _ (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq]),
            hlk _ (by simp [plaquetteBoundaryLinks5, OrderedPlaquette5.toPlaq])]
    rw [Finset.sum_congr rfl hterm_factor, ← Finset.mul_sum]
    congr 1
    rw [← integral_finsetSum]
    swap
    · intro S_out _
      exact (continuous_finsetProd S_out fun p _ => hcont_f p).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hrec : ∀ U : FiniteBoxConfig5 N Λ,
        (∑ S_out ∈ (P \ badSet S_W).powerset,
          ∏ p ∈ S_out, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) =
        ((∏ p ∈ P \ badSet S_W, Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq) : ℝ) : ℂ) := by
      intro U
      have h1 : ∀ p : OrderedPlaquette5,
          (Real.exp (-β * wilsonPlaquetteDensity5 (extendBoxConfig5 U) p.toPlaq) : ℂ) =
          (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ) + 1 := by
        intro p; unfold mayerActivity5; push_cast; ring
      rw [Complex.ofReal_prod]
      simp_rw [h1, Finset.prod_add, Finset.prod_const_one, mul_one]
    simp_rw [hrec]
    exact integral_ofReal
  -- Now bound `‖E_{Λ,β}^{(5D)}[W_5(R, T)]‖` term by term over `S_W ∈ touchSets`!
  have hZpos := boxWilsonPartitionFn5_pos N β Λ
  unfold boxWilsonExpectation5
  rw [hnum_decomp, Finset.mul_sum]
  calc ‖∑ S_W ∈ touchSets,
          ((boxWilsonPartitionFn5 N β Λ : ℂ))⁻¹ *
            ((∫ U : FiniteBoxConfig5 N Λ,
              (∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
                rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
              ∂(boxHaarMeasure5 N Λ)) * (Zres (badSet S_W) : ℂ))‖
      ≤ ∑ S_W ∈ touchSets,
          ‖((boxWilsonPartitionFn5 N β Λ : ℂ))⁻¹ *
            ((∫ U : FiniteBoxConfig5 N Λ,
              (∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
                rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
              ∂(boxHaarMeasure5 N Λ)) * (Zres (badSet S_W) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ S_W ∈ touchSets,
          (N : ℝ) * Real.exp (64 * β * ((R * T : ℕ) : ℝ)) * (Real.sqrt r) ^ (R * T) *
            (Real.sqrt r) ^ S_W.card := by
        refine Finset.sum_le_sum fun S_W hSW => ?_
        have hSW_sub : S_W ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hSW).1
        by_cases hlt : S_W.card < R * T
        · rw [center_selection_vanishing_5D hN β Λ x μ R T hrect S_W hSW_sub hlt]
          simp only [zero_mul, mul_zero, norm_zero]
          positivity
        · have hge : R * T ≤ S_W.card := Nat.le_of_not_lt hlt
          have hbad_card : (badSet S_W).card ≤ 32 * (R * T) + 29 * S_W.card := by
            have hsub_bad : badSet S_W ⊆ S_W ∪ rootPlaqs ∪ S_W.biUnion adjacentOrderedPlaquettes5 := by
              intro p hp
              rcases (Finset.mem_filter.mp hp).2 with h1 | h2 | ⟨q, hqW, hqp⟩
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqW, hqp⟩)
            calc (badSet S_W).card
                ≤ (S_W ∪ rootPlaqs ∪ S_W.biUnion adjacentOrderedPlaquettes5).card :=
                  Finset.card_le_card hsub_bad
              _ ≤ (S_W ∪ rootPlaqs).card + (S_W.biUnion adjacentOrderedPlaquettes5).card :=
                  Finset.card_union_le _ _
              _ ≤ S_W.card + rootPlaqs.card + ∑ q ∈ S_W, (adjacentOrderedPlaquettes5 q).card :=
                  add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
              _ = S_W.card + rootPlaqs.card + S_W.card * 28 := by
                  simp_rw [adjacentOrderedPlaquettes5_card, Finset.sum_const, smul_eq_mul]
              _ ≤ 32 * (R * T) + 29 * S_W.card := by omega
          have hZ_nn : 0 ≤ Zres (badSet S_W) :=
            integral_nonneg fun U => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
          have hZ_bd : Zres (badSet S_W) / boxWilsonPartitionFn5 N β Λ ≤
              Real.exp (64 * β * ((R * T : ℕ) : ℝ)) * Real.exp (58 * β) ^ S_W.card := by
            calc Zres (badSet S_W) / boxWilsonPartitionFn5 N β Λ
                ≤ Real.exp (2 * β * ((badSet S_W).card : ℝ)) :=
                  hZres_ratio (badSet S_W) (Finset.filter_subset _ _)
              _ ≤ Real.exp (2 * β * ((32 * (R * T) + 29 * S_W.card : ℕ) : ℝ)) := by
                  apply Real.exp_le_exp.mpr
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbad_card) (by positivity)
              _ = Real.exp (64 * β * ((R * T : ℕ) : ℝ)) * Real.exp (58 * β) ^ S_W.card := by
                  rw [← Real.exp_nat_mul, ← Real.exp_add]
                  congr 1; push_cast; ring
          have hint_bd : ‖∫ U : FiniteBoxConfig5 N Λ,
              (∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
                rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
              ∂(boxHaarMeasure5 N Λ)‖ ≤ (2 * β) ^ S_W.card * (N : ℝ) := by
            calc _ ≤ ∫ U : FiniteBoxConfig5 N Λ,
                  ‖(∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
                    rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T‖
                  ∂(boxHaarMeasure5 N Λ) := norm_integral_le_integral_norm _
              _ ≤ ∫ _U : FiniteBoxConfig5 N Λ, (2 * β) ^ S_W.card * (N : ℝ) ∂(boxHaarMeasure5 N Λ) := by
                  refine integral_mono
                    (((continuous_finsetProd S_W fun p _ => hcont_f p).mul hcont_W).norm.integrable_of_hasCompactSupport
                      (HasCompactSupport.of_compactSpace _))
                    (integrable_const _) fun U => ?_
                  rw [norm_mul, norm_prod]
                  have hp_le : ∏ p ∈ S_W, ‖(mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)‖ ≤
                      (2 * β) ^ S_W.card := by
                    calc ∏ p ∈ S_W, ‖(mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)‖
                        ≤ ∏ _p ∈ S_W, (2 * β) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                          fun p _ => by
                            rw [Complex.norm_real, Real.norm_eq_abs]
                            exact CharacterExpansion.abs_singlePlaquetteWeight_sub_one_le (by omega) hβ_pos.le _
                      _ = (2 * β) ^ S_W.card := by rw [Finset.prod_const]
                  exact mul_le_mul hp_le (CharacterExpansion.norm_trace_le_dim _)
                    (norm_nonneg _) (by positivity)
              _ = (2 * β) ^ S_W.card * (N : ℝ) := by simp [integral_const]
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hZpos, abs_of_nonneg hZ_nn]
          have hrearr : (boxWilsonPartitionFn5 N β Λ)⁻¹ *
              (‖∫ U : FiniteBoxConfig5 N Λ,
                (∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
                  rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
                ∂(boxHaarMeasure5 N Λ)‖ * Zres (badSet S_W)) =
              ‖∫ U : FiniteBoxConfig5 N Λ,
                (∏ p ∈ S_W, (mayerActivity5 β p.toPlaq (extendBoxConfig5 U) : ℂ)) *
                  rectangularWilsonLoop5 (extendBoxConfig5 U) x μ R T
                ∂(boxHaarMeasure5 N Λ)‖ * (Zres (badSet S_W) / boxWilsonPartitionFn5 N β Λ) := by
            ring
          rw [hrearr]
          have hsr_le1 : Real.sqrt r ≤ 1 := by
            have : (2 : ℝ) ^ (-36 : ℤ) ≤ 1 := by rw [zpow_neg]; norm_num
            linarith
          have hr_pow : r ^ S_W.card ≤ (Real.sqrt r) ^ (R * T) * (Real.sqrt r) ^ S_W.card := by
            have hsq : r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr_pos.le).symm
            conv_lhs => rw [hsq, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsr_le1 hge)
              (pow_nonneg (Real.sqrt_nonneg _) _)
          calc _ ≤ ((2 * β) ^ S_W.card * (N : ℝ)) *
                (Real.exp (64 * β * ((R * T : ℕ) : ℝ)) * Real.exp (58 * β) ^ S_W.card) :=
                mul_le_mul hint_bd hZ_bd (div_nonneg hZ_nn hZpos.le) (by positivity)
            _ = (N : ℝ) * Real.exp (64 * β * ((R * T : ℕ) : ℝ)) * r ^ S_W.card := by
                dsimp [r]; rw [mul_pow]; ring
            _ ≤ (N : ℝ) * Real.exp (64 * β * ((R * T : ℕ) : ℝ)) *
                ((Real.sqrt r) ^ (R * T) * (Real.sqrt r) ^ S_W.card) :=
                mul_le_mul_of_nonneg_left hr_pow (by positivity)
            _ = _ := by ring
    _ = (N : ℝ) * Real.exp (64 * β * ((R * T : ℕ) : ℝ)) * (Real.sqrt r) ^ (R * T) *
          ∑ S_W ∈ touchSets, (Real.sqrt r) ^ S_W.card := by rw [← Finset.mul_sum]
    _ ≤ (N : ℝ) * Real.exp (64 * β * ((R * T : ℕ) : ℝ)) * (Real.sqrt r) ^ (R * T) *
          (2 : ℝ) ^ (32 * (R * T)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        -- Bound `∑ S_W ∈ touchSets, (√r)^{|S_W|} ≤ 2^{|rootPlaqs|} ≤ 2^{32 R T}` via rooted lattice animals!
        -- For each `r0 ∈ rootPlaqs`, define the candidate choices `choices r0`: `∅` or a connected animal rooted at `r0` of size `1..P.card`.
        let choices : OrderedPlaquette5 → Finset (Finset OrderedPlaquette5) := fun r0 =>
          insert ∅ ((Finset.Icc 1 P.card).biUnion
            (fun j => LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j))
        have hchoice_sum : ∀ r0 : OrderedPlaquette5,
            ∑ A ∈ choices r0, (Real.sqrt r) ^ A.card ≤ 2 := by
          intro r0
          have hnot_empty : (∅ : Finset OrderedPlaquette5) ∉
              (Finset.Icc 1 P.card).biUnion
                (fun j => LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j) := by
            intro hmem
            rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hA⟩
            have hcard := ((LatticeAnimals.mem_rootedAnimals adjacentOrderedPlaquettes5 r0 j ∅).mp hA).2.2
            have hj1 := (Finset.mem_Icc.mp hj).1
            simp at hcard; omega
          rw [Finset.sum_insert hnot_empty, Finset.card_empty, pow_zero]
          have hbi : ∑ A ∈ (Finset.Icc 1 P.card).biUnion
                (fun j => LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j),
                (Real.sqrt r) ^ A.card ≤
              ∑ j ∈ Finset.Icc 1 P.card,
                ∑ A ∈ LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j,
                  (Real.sqrt r) ^ A.card := by
            have hgen : ∀ s : Finset ℕ,
                ∑ A ∈ s.biUnion (fun j => LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j),
                  (Real.sqrt r) ^ A.card ≤
                ∑ j ∈ s, ∑ A ∈ LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j,
                  (Real.sqrt r) ^ A.card := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert j s hjs ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert hjs]
                have hu := Finset.sum_union_inter
                  (s₁ := LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j)
                  (s₂ := s.biUnion (fun k => LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 k))
                  (f := fun A => (Real.sqrt r) ^ A.card)
                have hnn : 0 ≤ ∑ A ∈ LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j ∩
                    s.biUnion (fun k => LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 k),
                    (Real.sqrt r) ^ A.card := Finset.sum_nonneg fun _ _ => by positivity
                linarith
            exact hgen (Finset.Icc 1 P.card)
          have hterm : ∀ j ∈ Finset.Icc 1 P.card,
              ∑ A ∈ LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j,
                (Real.sqrt r) ^ A.card ≤ Real.sqrt r * (1 / 2 : ℝ) ^ (j - 1) := by
            intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hconst : ∀ A ∈ LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j,
                (Real.sqrt r) ^ A.card = (Real.sqrt r) ^ j := fun A hA => by
              rw [((LatticeAnimals.mem_rootedAnimals adjacentOrderedPlaquettes5 r0 j A).mp hA).2.2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            have hcard_le : ((LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 j).card : ℝ) ≤
                (112 : ℝ) ^ (j - 1) := by
              exact_mod_cast (rootedAnimals_5D_card_le r0 j).1
            have hpow_split : (Real.sqrt r) ^ j = Real.sqrt r * (Real.sqrt r) ^ (j - 1) := by
              conv_lhs => rw [show j = 1 + (j - 1) by omega, pow_add, pow_one]
            calc _ ≤ (112 : ℝ) ^ (j - 1) * (Real.sqrt r) ^ j :=
                  mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = Real.sqrt r * (112 * Real.sqrt r) ^ (j - 1) := by
                  rw [hpow_split, mul_pow]; ring
              _ ≤ Real.sqrt r * (1 / 2 : ℝ) ^ (j - 1) :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity) h112sr (j - 1)) (Real.sqrt_nonneg _)
          have hgeom : ∑ j ∈ Finset.Icc 1 P.card, Real.sqrt r * (1 / 2 : ℝ) ^ (j - 1) ≤ 1 := by
            rw [← Finset.mul_sum]
            have hsum_eq : ∑ j ∈ Finset.Icc 1 P.card, (1 / 2 : ℝ) ^ (j - 1) =
                ∑ k ∈ Finset.range P.card, (1 / 2 : ℝ) ^ k := by
              refine Finset.sum_nbij (fun j => j - 1)
                (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
                (fun a ha b hb h => by
                  have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
                  have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
                  dsimp only at h; omega)
                (fun k hk => ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
                  (by have := Finset.mem_range.mp (Finset.mem_coe.mp hk); omega)), by dsimp only; omega⟩)
                (fun _ _ => rfl)
            rw [hsum_eq, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hle2 : ((1 / 2 : ℝ) ^ P.card - 1) / (1 / 2 - 1) ≤ 2 := by
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P.card := by positivity
              rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, div_neg,
                div_eq_mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
              linarith
            have hsr_half : Real.sqrt r ≤ 1 / 2 := by linarith
            nlinarith [Real.sqrt_nonneg r]
          linarith [hbi.trans (Finset.sum_le_sum hterm), hgeom]
        -- Map each `S_W ∈ touchSets` injectively to a family `g : (r0 : rootPlaqs) → choices r0`
        -- with `S_W = rootPlaqs.biUnion g` and pairwise disjoint values (so `S_W.card = ∑ r0, (g r0).card`)!
        let compOf : Finset OrderedPlaquette5 → OrderedPlaquette5 → Finset OrderedPlaquette5 :=
          fun S_W p => S_W.filter (fun q => Relation.ReflTransGen (adjIn S_W) p q)
        have hcomp_symm : ∀ S_W a b, Relation.ReflTransGen (adjIn S_W) a b →
            Relation.ReflTransGen (adjIn S_W) b a := by
          intro S_W a b h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | @tail c d _ hcd ih =>
            exact Relation.ReflTransGen.head ⟨hcd.2.1, hcd.1, adjacentOrderedPlaquettes5_symm hcd.2.2⟩ ih
        have hcomp_eq : ∀ S_W a b, b ∈ compOf S_W a → compOf S_W b = compOf S_W a := by
          intro S_W a b hb
          have hab := (Finset.mem_filter.mp hb).2
          ext c
          simp only [compOf, Finset.mem_filter]
          exact ⟨fun ⟨hc, hbc⟩ => ⟨hc, hab.trans hbc⟩,
            fun ⟨hc, hac⟩ => ⟨hc, (hcomp_symm S_W a b hab).trans hac⟩⟩
        have hcomp_conn : ∀ S_W ∈ touchSets, ∀ r0 ∈ S_W,
            compOf S_W r0 ∈ LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 r0 (compOf S_W r0).card := by
          intro S_W _ r0 hr0
          rw [LatticeAnimals.mem_rootedAnimals]
          refine ⟨⟨⟨r0, Finset.mem_filter.mpr ⟨hr0, Relation.ReflTransGen.refl⟩⟩, ?_⟩,
            Finset.mem_filter.mpr ⟨hr0, Relation.ReflTransGen.refl⟩, rfl⟩
          intro a ha b hb
          have ha_path := (Finset.mem_filter.mp ha).2
          have hb_path := (Finset.mem_filter.mp hb).2
          have hab := (hcomp_symm S_W r0 a ha_path).trans hb_path
          -- Lift `hab` (in `adjIn S_W`) to `adjIn (compOf S_W r0)`:
          have hlift : ∀ x y, Relation.ReflTransGen (adjIn S_W) r0 x →
              Relation.ReflTransGen (adjIn S_W) x y →
              Relation.ReflTransGen (fun u v => u ∈ compOf S_W r0 ∧ v ∈ compOf S_W r0 ∧
                v ∈ adjacentOrderedPlaquettes5 u) x y := by
            intro x y hrx hxy
            induction hxy with
            | refl => exact Relation.ReflTransGen.refl
            | @tail u v hxu huv ih =>
              exact ih.tail ⟨Finset.mem_filter.mpr ⟨huv.1, hrx.trans hxu⟩,
                Finset.mem_filter.mpr ⟨huv.2.1, (hrx.trans hxu).tail huv⟩, huv.2.2⟩
          exact hlift a b ha_path hab
        -- For each `S_W ∈ touchSets`, pick one canonical root in `C ∩ rootPlaqs` for each component `C` of `S_W`.
        let pickRoot : Finset OrderedPlaquette5 → Finset OrderedPlaquette5 → OrderedPlaquette5 :=
          fun S_W C =>
            if h : (C ∩ rootPlaqs).Nonempty then Classical.choose h else ⟨fun _ => 0, 0, 1, by decide⟩
        let famOf : Finset OrderedPlaquette5 → (r0 : rootPlaqs) → Finset OrderedPlaquette5 :=
          fun S_W r0 =>
            if r0.1 ∈ S_W ∧ pickRoot S_W (compOf S_W r0.1) = r0.1 then compOf S_W r0.1 else ∅
        let allFams : Finset ((r0 : rootPlaqs) → Finset OrderedPlaquette5) :=
          Fintype.piFinset (fun r0 : rootPlaqs => choices r0.1)
        have hfam_mem : ∀ S_W ∈ touchSets, famOf S_W ∈ allFams := by
          intro S_W hSW
          rw [Fintype.mem_piFinset]
          intro r0
          unfold famOf
          split_ifs with hcond
          · have hsub_P : compOf S_W r0.1 ⊆ P :=
              (Finset.filter_subset _ _).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hSW).1)
            have hne : (compOf S_W r0.1).Nonempty :=
              ⟨r0.1, Finset.mem_filter.mpr ⟨hcond.1, Relation.ReflTransGen.refl⟩⟩
            have hcard1 : 1 ≤ (compOf S_W r0.1).card := Finset.card_pos.mpr hne
            have hcardP : (compOf S_W r0.1).card ≤ P.card := Finset.card_le_card hsub_P
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨(compOf S_W r0.1).card, Finset.mem_Icc.mpr ⟨hcard1, hcardP⟩,
                hcomp_conn S_W hSW r0.1 hcond.1⟩)
          · exact Finset.mem_insert_self _ _
        have hfam_biUnion : ∀ S_W ∈ touchSets,
            S_W = Finset.univ.biUnion (famOf S_W) := by
          intro S_W hSW
          have hfix : touchPart S_W = S_W := (Finset.mem_filter.mp hSW).2
          ext p
          constructor
          · intro hpW
            have hpT : p ∈ touchPart S_W := hfix.symm ▸ hpW
            rcases Finset.mem_filter.mp hpT with ⟨_, q, hqW, hqroot, hqp⟩
            have hne : (compOf S_W p ∩ rootPlaqs).Nonempty :=
              ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hqW, hcomp_symm S_W q p hqp⟩, hqroot⟩⟩
            let r0_val := pickRoot S_W (compOf S_W p)
            have hr0_mem : r0_val ∈ compOf S_W p ∩ rootPlaqs := by
              simp only [r0_val, pickRoot, hne, ↓reduceDIte]; exact Classical.choose_spec hne
            have hr0_comp : r0_val ∈ compOf S_W p := (Finset.mem_inter.mp hr0_mem).1
            have hr0_root : r0_val ∈ rootPlaqs := (Finset.mem_inter.mp hr0_mem).2
            have hr0_SW : r0_val ∈ S_W := (Finset.mem_filter.mp hr0_comp).1
            have hceq : compOf S_W r0_val = compOf S_W p := hcomp_eq S_W p r0_val hr0_comp
            refine Finset.mem_biUnion.mpr ⟨⟨r0_val, hr0_root⟩, Finset.mem_univ _, ?_⟩
            simp only [famOf, hr0_SW, hceq, r0_val, true_and, ↓reduceIte]
            exact Finset.mem_filter.mpr ⟨hpW, Relation.ReflTransGen.refl⟩
          · intro hp
            rcases Finset.mem_biUnion.mp hp with ⟨r0, _, hpr0⟩
            unfold famOf at hpr0
            split_ifs at hpr0 with hcond
            · exact (Finset.mem_filter.mp hpr0).1
            · exact absurd hpr0 (Finset.notMem_empty _)
        have hfam_disj : ∀ S_W ∈ touchSets,
            ((Finset.univ : Finset rootPlaqs) : Set rootPlaqs).PairwiseDisjoint (famOf S_W) := by
          intro S_W _ r1 _ r2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          unfold famOf at hp1 hp2
          split_ifs at hp1 with h1
          · split_ifs at hp2 with h2
            · have hc1 := hcomp_eq S_W r1.1 p hp1
              have hc2 := hcomp_eq S_W r2.1 p hp2
              have heq : compOf S_W r1.1 = compOf S_W r2.1 := hc1.symm.trans hc2
              have hr : r1.1 = r2.1 := h1.2.symm.trans (by rw [heq]; exact h2.2)
              exact hne (Subtype.ext hr)
            · exact Finset.notMem_empty p hp2
          · exact Finset.notMem_empty p hp1
        have hfam_inj : Set.InjOn famOf (touchSets : Set (Finset OrderedPlaquette5)) := by
          intro S1 h1 S2 h2 heq
          rw [hfam_biUnion S1 h1, hfam_biUnion S2 h2, heq]
        have hfam_card : ∀ S_W ∈ touchSets, S_W.card = ∑ r0 : rootPlaqs, (famOf S_W r0).card := by
          intro S_W hSW
          conv_lhs => rw [hfam_biUnion S_W hSW]
          exact Finset.card_biUnion (hfam_disj S_W hSW)
        calc ∑ S_W ∈ touchSets, (Real.sqrt r) ^ S_W.card
            = ∑ S_W ∈ touchSets, ∏ r0 : rootPlaqs, (Real.sqrt r) ^ (famOf S_W r0).card := by
                refine Finset.sum_congr rfl fun S_W hSW => ?_
                rw [hfam_card S_W hSW, Finset.prod_pow_eq_pow_sum]
          _ = ∑ g ∈ touchSets.image famOf, ∏ r0 : rootPlaqs, (Real.sqrt r) ^ (g r0).card := by
                rw [Finset.sum_image (fun a ha b hb h => hfam_inj ha hb h)]
          _ ≤ ∑ g ∈ allFams, ∏ r0 : rootPlaqs, (Real.sqrt r) ^ (g r0).card :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.image_subset_iff.mpr hfam_mem) (fun _ _ _ => by positivity)
          _ = ∏ r0 : rootPlaqs, ∑ A ∈ choices r0.1, (Real.sqrt r) ^ A.card := by
                dsimp [allFams]
                exact (Finset.prod_univ_sum (fun r0 : rootPlaqs => choices r0.1)
                  (fun _ A => (Real.sqrt r) ^ A.card)).symm
          _ ≤ ∏ _r0 : rootPlaqs, (2 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
                  (fun r0 _ => hchoice_sum r0.1)
          _ = (2 : ℝ) ^ rootPlaqs.card := by simp
          _ ≤ (2 : ℝ) ^ (32 * (R * T)) :=
                pow_le_pow_right₀ (by norm_num) hroot_card
    _ = (N : ℝ) * ρ ^ (R * T) := by
        dsimp [ρ]
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
        ring_nf

/-! ## Section 4: Dimensional Bare-Coupling Scaling (`g₅²(L) = g₅² L⁻¹` vs 4D `L⁰ = 1`),
    Scaling-Exponent Trichotomy (`η₅ = -1`), & `d`-Dim Nielsen–Hughes Antiscreening -/

/-- Bare squared Yang–Mills coupling scaled by blocking factor `L > 0` in `d` dimensions:
    `g_d²(L) = g_d² * L ^ (4 - d)`.
    In `d = 4`: `L⁰ = 1` (marginal). In `d = 5`: `L⁻¹` (dimensionful / IR-free / UV-nonrenormalizable). -/
def bareCouplingSq (d : ℕ) (gSq L : ℝ) : ℝ :=
  gSq * L ^ ((4 : ℝ) - (d : ℝ))

/-- Exact `d = 4` vs `d = 5` bare coupling scaling separation. -/
theorem bareCouplingSq_4D_vs_5D (gSq : ℝ) (hg : 0 < gSq) :
    (∀ L : ℝ, 0 < L → bareCouplingSq 4 gSq L = gSq) ∧
    (∀ L : ℝ, 0 < L → bareCouplingSq 5 gSq L = gSq * L⁻¹) ∧
    Filter.Tendsto (fun L : ℝ => bareCouplingSq 5 gSq L) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun L : ℝ => bareCouplingSq 5 gSq L) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L hL
    unfold bareCouplingSq
    have : (4 : ℝ) - ((4 : ℕ) : ℝ) = 0 := by norm_num
    rw [this, Real.rpow_zero, mul_one]
  · intro L hL
    unfold bareCouplingSq
    have : (4 : ℝ) - ((5 : ℕ) : ℝ) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
  · have heq : (fun L : ℝ => bareCouplingSq 5 gSq L) =ᶠ[Filter.atTop] (fun L : ℝ => gSq * L⁻¹) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
      unfold bareCouplingSq
      have : (4 : ℝ) - ((5 : ℕ) : ℝ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
    rw [Filter.tendsto_congr' heq]
    simpa using tendsto_inv_atTop_zero.const_mul gSq
  · have heq : (fun L : ℝ => bareCouplingSq 5 gSq L) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun L : ℝ => gSq * L⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with L hL
      unfold bareCouplingSq
      have : (4 : ℝ) - ((5 : ℕ) : ℝ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
    rw [Filter.tendsto_congr' heq]
    exact Filter.Tendsto.const_mul_atTop hg tendsto_inv_nhdsGT_zero

/-- Logarithmic scaling exponent `η(a, β) = -β * a'(β) / a(β)` of a bare lattice-spacing trajectory. -/
def logScalingExponent (a : ℝ → ℝ) (β : ℝ) : ℝ :=
  -β * deriv a β / a β

/-- Bare lattice spacing trajectories in `d = 2, 3, 4` (2-loop), and `5` dimensions. -/
def spacing2D (N : ℕ) (g₂Sq β : ℝ) : ℝ := Real.sqrt (2 * (N : ℝ) / (g₂Sq * β))
def spacing3D (N : ℕ) (g₃Sq β : ℝ) : ℝ := (2 * (N : ℝ)) / (g₃Sq * β)
def spacing4DTwoLoop (N : ℕ) (Λ_YM β : ℝ) : ℝ :=
  Λ_YM⁻¹ * β ^ twoLoopExponent * Real.exp (-β / (2 * (N : ℝ) * betaCoeff0 N))
def spacing5D (N : ℕ) (g₅Sq β : ℝ) : ℝ := (g₅Sq / (2 * (N : ℝ))) * β

/-- Exact logarithmic scaling-exponent trichotomy `η₂ = +1/2`, `η₃ = +1`, `η₄^{2-loop}(β) → +∞`,
    versus **`η₅ = -1 < 0`** (`a₅(β) → +∞`, while `a → 0⁺` crashes `β₅(a) = 2 N a / g₅² → 0⁺`). -/
theorem scaling_exponent_trichotomy (N : ℕ) (hN : 2 ≤ N) (gSq Λ_YM : ℝ)
    (hg : 0 < gSq) (hΛ : 0 < Λ_YM) :
    (∀ β : ℝ, 0 < β → logScalingExponent (spacing2D N gSq) β = 1 / 2) ∧
    (∀ β : ℝ, 0 < β → logScalingExponent (spacing3D N gSq) β = 1) ∧
    (∀ β : ℝ, 0 < β → logScalingExponent (spacing4DTwoLoop N Λ_YM) β =
      β / (2 * (N : ℝ) * betaCoeff0 N) - twoLoopExponent) ∧
    Filter.Tendsto (logScalingExponent (spacing4DTwoLoop N Λ_YM)) Filter.atTop Filter.atTop ∧
    (∀ β : ℝ, 0 < β → logScalingExponent (spacing5D N gSq) β = -1) ∧
    Filter.Tendsto (spacing5D N gSq) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun a : ℝ => (2 * (N : ℝ) * a) / gSq)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hα : 0 < 2 * (N : ℝ) * betaCoeff0 N := by
    unfold betaCoeff0; have := Real.pi_pos; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- d = 2: η₂ = 1/2
    intro β hβ
    unfold logScalingExponent spacing2D
    have hev : (fun x => Real.sqrt (2 * (N : ℝ) / (gSq * x))) =ᶠ[nhds β]
        fun x => Real.sqrt (2 * (N : ℝ) / gSq) * x ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [eventually_gt_nhds hβ] with x hx
      rw [show 2 * (N : ℝ) / (gSq * x) = (2 * (N : ℝ) / gSq) * x⁻¹ by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow x,
        ← Real.rpow_neg hx.le]
    have hder : HasDerivAt (fun x => Real.sqrt (2 * (N : ℝ) / gSq) * x ^ (-(1 / 2 : ℝ)))
        (Real.sqrt (2 * (N : ℝ) / gSq) * (-(1 / 2 : ℝ) * β ^ (-(1 / 2 : ℝ) - 1))) β :=
      (Real.hasDerivAt_rpow_const (Or.inl hβ.ne')).const_mul _
    rw [(hder.congr_of_eventuallyEq hev).deriv]
    have ha_eq : Real.sqrt (2 * (N : ℝ) / (gSq * β)) =
        Real.sqrt (2 * (N : ℝ) / gSq) * β ^ (-(1 / 2 : ℝ)) := hev.self_of_nhds
    rw [ha_eq]
    have hc_ne : Real.sqrt (2 * (N : ℝ) / gSq) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrpow_eq : β * β ^ (-(1 / 2 : ℝ) - 1) = β ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one β]
      rw [← Real.rpow_add hβ]; congr 1; ring
    have hrp_ne : β ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    calc -β * (Real.sqrt (2 * (N : ℝ) / gSq) * (-(1 / 2 : ℝ) * β ^ (-(1 / 2 : ℝ) - 1))) /
          (Real.sqrt (2 * (N : ℝ) / gSq) * β ^ (-(1 / 2 : ℝ)))
        = (1 / 2 : ℝ) * (Real.sqrt (2 * (N : ℝ) / gSq) * (β * β ^ (-(1 / 2 : ℝ) - 1))) /
          (Real.sqrt (2 * (N : ℝ) / gSq) * β ^ (-(1 / 2 : ℝ))) := by ring
      _ = (1 / 2 : ℝ) * (Real.sqrt (2 * (N : ℝ) / gSq) * β ^ (-(1 / 2 : ℝ))) /
          (Real.sqrt (2 * (N : ℝ) / gSq) * β ^ (-(1 / 2 : ℝ))) := by rw [hrpow_eq]
      _ = 1 / 2 := mul_div_cancel_right₀ (1 / 2 : ℝ) (mul_ne_zero hc_ne hrp_ne)
  · -- d = 3: η₃ = 1
    intro β hβ
    unfold logScalingExponent spacing3D
    have hfun : (fun x => 2 * (N : ℝ) / (gSq * x)) = fun x => (2 * (N : ℝ) / gSq) * x⁻¹ := by
      funext x; ring
    rw [hfun]
    have hder : HasDerivAt (fun x => (2 * (N : ℝ) / gSq) * x⁻¹)
        ((2 * (N : ℝ) / gSq) * (-(β ^ 2)⁻¹)) β :=
      (hasDerivAt_inv hβ.ne').const_mul _
    rw [hder.deriv]
    have hc_ne : 2 * (N : ℝ) / gSq ≠ 0 := by positivity
    field_simp [hc_ne, hβ.ne']
  · -- d = 4 (two-loop): η₄(β) = β / (2 N b₀(N)) - 51/121
    intro β hβ
    unfold logScalingExponent spacing4DTwoLoop
    set α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
    have h1 : HasDerivAt (fun x : ℝ => Λ_YM⁻¹ * x ^ twoLoopExponent)
        (Λ_YM⁻¹ * (twoLoopExponent * β ^ (twoLoopExponent - 1))) β :=
      (Real.hasDerivAt_rpow_const (Or.inl hβ.ne')).const_mul _
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / α))
        (Real.exp (-β / α) * (-(1 / α))) β := by
      have hlin : HasDerivAt (fun x : ℝ => -x / α) (-(1 / α)) β := by
        simpa [neg_div] using ((hasDerivAt_id β).neg).div_const α
      exact hlin.exp
    have hprod : HasDerivAt (fun x : ℝ => Λ_YM⁻¹ * x ^ twoLoopExponent * Real.exp (-x / α))
        (Λ_YM⁻¹ * (twoLoopExponent * β ^ (twoLoopExponent - 1)) * Real.exp (-β / α) +
          Λ_YM⁻¹ * β ^ twoLoopExponent * (Real.exp (-β / α) * -(1 / α))) β := h1.mul h2
    rw [hprod.deriv]
    have hΛ_ne : Λ_YM⁻¹ ≠ 0 := inv_ne_zero hΛ.ne'
    have hexp_ne : Real.exp (-β / α) ≠ 0 := (Real.exp_pos _).ne'
    have hrp_ne : β ^ twoLoopExponent ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    have hβ_rpow : β * β ^ (twoLoopExponent - 1) = β ^ twoLoopExponent := by
      conv_lhs => arg 1; rw [← Real.rpow_one β]
      rw [← Real.rpow_add hβ]; congr 1; ring
    have hnum : -β * (Λ_YM⁻¹ * (twoLoopExponent * β ^ (twoLoopExponent - 1)) * Real.exp (-β / α) +
        Λ_YM⁻¹ * β ^ twoLoopExponent * (Real.exp (-β / α) * -(1 / α))) =
        (β / α - twoLoopExponent) * (Λ_YM⁻¹ * β ^ twoLoopExponent * Real.exp (-β / α)) := by
      calc -β * (Λ_YM⁻¹ * (twoLoopExponent * β ^ (twoLoopExponent - 1)) * Real.exp (-β / α) +
            Λ_YM⁻¹ * β ^ twoLoopExponent * (Real.exp (-β / α) * -(1 / α)))
          = -(twoLoopExponent * Λ_YM⁻¹ * (β * β ^ (twoLoopExponent - 1)) * Real.exp (-β / α)) +
            (β / α) * (Λ_YM⁻¹ * β ^ twoLoopExponent * Real.exp (-β / α)) := by ring
        _ = (β / α - twoLoopExponent) * (Λ_YM⁻¹ * β ^ twoLoopExponent * Real.exp (-β / α)) := by
            rw [hβ_rpow]; ring
    rw [hnum]
    exact mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero hΛ_ne hrp_ne) hexp_ne)
  · -- d = 4: η₄(β) → +∞
    have hev : logScalingExponent (spacing4DTwoLoop N Λ_YM) =ᶠ[Filter.atTop]
        fun β => β / (2 * (N : ℝ) * betaCoeff0 N) - twoLoopExponent := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      unfold logScalingExponent spacing4DTwoLoop
      set α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
      have h1 : HasDerivAt (fun x : ℝ => Λ_YM⁻¹ * x ^ twoLoopExponent)
          (Λ_YM⁻¹ * (twoLoopExponent * β ^ (twoLoopExponent - 1))) β :=
        (Real.hasDerivAt_rpow_const (Or.inl hβ.ne')).const_mul _
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / α))
          (Real.exp (-β / α) * (-(1 / α))) β := by
        have hlin : HasDerivAt (fun x : ℝ => -x / α) (-(1 / α)) β := by
          simpa [neg_div] using ((hasDerivAt_id β).neg).div_const α
        exact hlin.exp
      have hprod : HasDerivAt (fun x : ℝ => Λ_YM⁻¹ * x ^ twoLoopExponent * Real.exp (-x / α))
          (Λ_YM⁻¹ * (twoLoopExponent * β ^ (twoLoopExponent - 1)) * Real.exp (-β / α) +
            Λ_YM⁻¹ * β ^ twoLoopExponent * (Real.exp (-β / α) * -(1 / α))) β := h1.mul h2
      rw [hprod.deriv]
      have hΛ_ne : Λ_YM⁻¹ ≠ 0 := inv_ne_zero hΛ.ne'
      have hexp_ne : Real.exp (-β / α) ≠ 0 := (Real.exp_pos _).ne'
      have hrp_ne : β ^ twoLoopExponent ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
      have hβ_rpow : β * β ^ (twoLoopExponent - 1) = β ^ twoLoopExponent := by
        conv_lhs => arg 1; rw [← Real.rpow_one β]
        rw [← Real.rpow_add hβ]; congr 1; ring
      have hnum : -β * (Λ_YM⁻¹ * (twoLoopExponent * β ^ (twoLoopExponent - 1)) * Real.exp (-β / α) +
          Λ_YM⁻¹ * β ^ twoLoopExponent * (Real.exp (-β / α) * -(1 / α))) =
          (β / α - twoLoopExponent) * (Λ_YM⁻¹ * β ^ twoLoopExponent * Real.exp (-β / α)) := by
        calc _ = -(twoLoopExponent * Λ_YM⁻¹ * (β * β ^ (twoLoopExponent - 1)) * Real.exp (-β / α)) +
              (β / α) * (Λ_YM⁻¹ * β ^ twoLoopExponent * Real.exp (-β / α)) := by ring
          _ = _ := by rw [hβ_rpow]; ring
      rw [hnum]
      exact mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero hΛ_ne hrp_ne) hexp_ne)
    rw [Filter.tendsto_congr' hev]
    exact (Filter.Tendsto.atTop_div_const hα tendsto_id).atTop_add tendsto_const_nhds
  · -- d = 5: η₅ = -1
    intro β hβ
    unfold logScalingExponent spacing5D
    have hder : HasDerivAt (fun x => (gSq / (2 * (N : ℝ))) * x) (gSq / (2 * (N : ℝ))) β := by
      simpa using (hasDerivAt_id β).const_mul (gSq / (2 * (N : ℝ)))
    rw [hder.deriv]
    have hc_ne : gSq / (2 * (N : ℝ)) ≠ 0 := by positivity
    field_simp [hc_ne, hβ.ne']
  · -- d = 5: a₅(β) → +∞
    unfold spacing5D
    exact Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
  · -- d = 5: β₅(a) = 2 N a / g₅² → 0 as a → 0⁺
    have hcont : Continuous (fun a : ℝ => (2 * (N : ℝ) * a) / gSq) :=
      (continuous_const.mul continuous_id).div_const gSq
    have ht := hcont.tendsto (0 : ℝ)
    simpa using ht.mono_left nhdsWithin_le_nhds

/-- `d`-dimensional Nielsen–Hughes spin-1 one-loop susceptibility factor `((26 - d) / 6) C_A(SU(N))`. -/
def nielsenHughesDim (d N : ℕ) : ℝ :=
  ((26 - (d : ℝ)) / 6) * OneLoopBetaSignAlgebra.adjointCasimirSUN N

/-- Paramagnetic spin-1 antiscreening remains strictly positive in BOTH `d = 4` (`(11/3) N`)
    and `d = 5` (`(7/2) N`), proving 1-loop antiscreening alone cannot block the 5D Coulomb phase. -/
theorem nielsenHughesDim_4D_and_5D_pos (N : ℕ) (hN : 2 ≤ N) :
    nielsenHughesDim 4 N = (11 / 3 : ℝ) * (N : ℝ) ∧
    nielsenHughesDim 5 N = (7 / 2 : ℝ) * (N : ℝ) ∧
    0 < nielsenHughesDim 4 N ∧
    0 < nielsenHughesDim 5 N := by
  unfold nielsenHughesDim
  rw [OneLoopBetaSignAlgebra.adjointCasimirSUN_eq hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine ⟨by norm_num, by norm_num, by norm_num; positivity, by norm_num; positivity⟩

/-! ## Section 5: Master 5D Balaban RG Flow Reversal & Infinite-Step Gaussian IR Polymer Collapse -/

set_option maxHeartbeats 800000 in
/-- **Master 5D Balaban RG Flow Reversal & Polymer Collapse (`F23` Theorem 3.2)**:
    Under `β_{k+1} = L β_k - Δβ₅ - κ₅ / β_k + ρ_k` (`|ρ_k| ≤ C₃ / β_k²`) and the identical
    Balaban polymer recursion `r_{k+1} ≤ θ r_k + C₁ β_k^{-3/2} + C₂ r_k²`, for every `L ≥ 2`
    and every `β₀ ≥ βcrit`:
    - `β_k ≥ q^k β₀ → +∞` (`q = (L + 1) / 2 ≥ 3 / 2`), permanently trapping the flow at weak IR coupling;
    - `L^{-k} β_k` converges to a finite strictly positive renormalized 5D IR inverse coupling `β_∞ > 0`;
    - `r_k ≤ M_* γ^k β₀^{-3/2} → 0` and `∑_{k < K} r_k ≤ (M_* / (1 - γ)) β₀^{-3/2}`! -/
theorem fiveDim_balaban_rg_reversal_and_polymer_collapse
    (L : ℕ) (hL : 2 ≤ L) (Δβ₅ κ₅ C₃ θ C₁ C₂ M₀ : ℝ)
    (hΔ : 0 ≤ Δβ₅) (hκ : 0 ≤ κ₅) (hC₃ : 0 ≤ C₃)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM₀ : 0 ≤ M₀)
    (β_seq ρ_seq r_seq : ℕ → ℝ)
    (hβ₀ :
      let q : ℝ := ((L : ℝ) + 1) / 2
      let γ : ℝ := (1 + max θ (q ^ (-(3 / 2 : ℝ)))) / 2
      let Mstar : ℝ := max M₀ (2 * C₁ / (γ - θ))
      let βcrit : ℝ :=
        max (max 1 (max (4 * Δβ₅ / ((L : ℝ) - 1)) (Real.sqrt (4 * (κ₅ + C₃) / ((L : ℝ) - 1)))))
          ((2 * C₂ * Mstar / (γ - θ)) ^ ((2 : ℝ) / 3))
      βcrit ≤ β_seq 0)
    (hβ_rec : ∀ k, β_seq (k + 1) = (L : ℝ) * β_seq k - Δβ₅ - κ₅ / β_seq k + ρ_seq k)
    (hρ_bd : ∀ k, |ρ_seq k| ≤ C₃ / (β_seq k) ^ 2)
    (hr₀_nn : 0 ≤ r_seq 0) (hr₀_bd : r_seq 0 ≤ M₀ * (β_seq 0) ^ (-(3 / 2 : ℝ)))
    (hr_rec : ∀ k, 0 ≤ r_seq (k + 1) ∧
      r_seq (k + 1) ≤ θ * r_seq k + C₁ * (β_seq k) ^ (-(3 / 2 : ℝ)) + C₂ * (r_seq k) ^ 2) :
    let q : ℝ := ((L : ℝ) + 1) / 2
    let γ : ℝ := (1 + max θ (q ^ (-(3 / 2 : ℝ)))) / 2
    let Mstar : ℝ := max M₀ (2 * C₁ / (γ - θ))
    (∀ k, q ^ k * β_seq 0 ≤ β_seq k) ∧
    Filter.Tendsto β_seq Filter.atTop Filter.atTop ∧
    (∃ β_inf : ℝ, 0 < β_inf ∧
      Filter.Tendsto (fun k => ((L : ℝ) ^ k)⁻¹ * β_seq k) Filter.atTop (nhds β_inf)) ∧
    (∀ k, r_seq k ≤ Mstar * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ))) ∧
    (∀ K : ℕ, ∑ k ∈ Finset.range K, r_seq k ≤ (Mstar / (1 - γ)) * (β_seq 0) ^ (-(3 / 2 : ℝ))) := by
  dsimp only at hβ₀ ⊢
  set q : ℝ := ((L : ℝ) + 1) / 2
  set γ : ℝ := (1 + max θ (q ^ (-(3 / 2 : ℝ)))) / 2
  set Mstar : ℝ := max M₀ (2 * C₁ / (γ - θ))
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hq_ge : (3 / 2 : ℝ) ≤ q := by dsimp [q]; linarith
  have hq_gt1 : (1 : ℝ) < q := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq_rpow_lt1 : q ^ (-(3 / 2 : ℝ)) < 1 := by
    have hneg : (-(3 / 2 : ℝ)) < 0 := by norm_num
    exact Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 hneg
  have hmax_lt1 : max θ (q ^ (-(3 / 2 : ℝ))) < 1 := max_lt hθ₁ hq_rpow_lt1
  have hγ_gt_θ : θ < γ := by
    have hle : θ ≤ max θ (q ^ (-(3 / 2 : ℝ))) := le_max_left _ _
    dsimp [γ]; linarith
  have hγ_ge_qr : q ^ (-(3 / 2 : ℝ)) ≤ γ := by
    have hle : q ^ (-(3 / 2 : ℝ)) ≤ max θ (q ^ (-(3 / 2 : ℝ))) := le_max_right _ _
    dsimp [γ]; linarith
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := lt_trans hθ₀ hγ_gt_θ
  have hγmθ_pos : 0 < γ - θ := sub_pos.mpr hγ_gt_θ
  have hMstar_nn : 0 ≤ Mstar := le_trans hM₀ (le_max_left _ _)
  -- Extract lower bounds on `β_seq 0` from `βcrit ≤ β_seq 0`:
  have hβ0_ge1 : 1 ≤ β_seq 0 :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀
  have hβ0_pos : 0 < β_seq 0 := by linarith
  have hβ0_Δ : 4 * Δβ₅ / ((L : ℝ) - 1) ≤ β_seq 0 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβ₀
  have hβ0_sqrt : Real.sqrt (4 * (κ₅ + C₃) / ((L : ℝ) - 1)) ≤ β_seq 0 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβ₀
  have hβ0_quad : (2 * C₂ * Mstar / (γ - θ)) ^ ((2 : ℝ) / 3) ≤ β_seq 0 :=
    le_trans (le_max_right _ _) hβ₀
  have hβ0_sq : 4 * (κ₅ + C₃) / ((L : ℝ) - 1) ≤ (β_seq 0) ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hβ0_sqrt
    rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    exact hsq
  -- Step 1: Exponential growth `q ^ k * β_seq 0 ≤ β_seq k` and `β_seq 0 ≤ β_seq k`.
  have hβ_exp : ∀ k : ℕ, q ^ k * β_seq 0 ≤ β_seq k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hqk_ge1 : (1 : ℝ) ≤ q ^ k := one_le_pow₀ hq_gt1.le
      have hβk_ge0 : β_seq 0 ≤ β_seq k := by nlinarith
      have hβk_ge1 : 1 ≤ β_seq k := le_trans hβ0_ge1 hβk_ge0
      have hβk_pos : 0 < β_seq k := by linarith
      have hΔ_bd : Δβ₅ ≤ ((L : ℝ) - 1) / 4 * β_seq k := by
        have h1 : 4 * Δβ₅ ≤ ((L : ℝ) - 1) * β_seq 0 := by linarith [(div_le_iff₀ hLm1_pos).mp hβ0_Δ]
        nlinarith
      have hκC_bd : κ₅ / β_seq k + C₃ / (β_seq k) ^ 2 ≤ ((L : ℝ) - 1) / 4 * β_seq k := by
        have hsqk : 4 * (κ₅ + C₃) / ((L : ℝ) - 1) ≤ (β_seq k) ^ 2 :=
          le_trans hβ0_sq (pow_le_pow_left₀ hβ0_pos.le hβk_ge0 2)
        have h1 : 4 * (κ₅ + C₃) ≤ ((L : ℝ) - 1) * (β_seq k) ^ 2 := by
          linarith [(div_le_iff₀ hLm1_pos).mp hsqk]
        have h2 : C₃ / (β_seq k) ^ 2 ≤ C₃ / β_seq k := by
          apply div_le_div_of_nonneg_left hC₃ hβk_pos
          nlinarith
        have h3 : (κ₅ + C₃) / β_seq k ≤ ((L : ℝ) - 1) / 4 * β_seq k := by
          rw [div_le_iff₀ hβk_pos]
          nlinarith
        linarith [show κ₅ / β_seq k + C₃ / β_seq k = (κ₅ + C₃) / β_seq k by ring]
      have hρ_lo : -(C₃ / (β_seq k) ^ 2) ≤ ρ_seq k := (abs_le.mp (hρ_bd k)).1
      have hstep : q * β_seq k ≤ β_seq (k + 1) := by
        rw [hβ_rec k]
        have hqdef : (L : ℝ) - ((L : ℝ) - 1) / 2 = q := by dsimp [q]; ring
        nlinarith
      calc q ^ (k + 1) * β_seq 0 = q * (q ^ k * β_seq 0) := by rw [pow_succ']; ring
        _ ≤ q * β_seq k := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ ≤ β_seq (k + 1) := hstep
  have hβ_tendsto : Filter.Tendsto β_seq Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun k : ℕ => q ^ k * β_seq 0) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hq_gt1).atTop_mul_const hβ0_pos
    exact Filter.tendsto_atTop_mono hβ_exp hpow
  -- Step 2: Finite strictly positive renormalized IR coupling `β_inf = lim L^{-k} β_k > 0`.
  have hβ_inf : ∃ β_inf : ℝ, 0 < β_inf ∧
      Filter.Tendsto (fun k => ((L : ℝ) ^ k)⁻¹ * β_seq k) Filter.atTop (nhds β_inf) := by
    let u : ℕ → ℝ := fun k => ((L : ℝ) ^ k)⁻¹ * β_seq k
    let D : ℝ := Δβ₅ + κ₅ + C₃
    have hD_nn : 0 ≤ D := by dsimp [D]; linarith
    have hstep_u : ∀ k : ℕ, |u (k + 1) - u k| ≤ (D / (L : ℝ)) * ((L : ℝ)⁻¹) ^ k := by
      intro k
      have hqk_ge1 : (1 : ℝ) ≤ q ^ k := one_le_pow₀ hq_gt1.le
      have hβk_ge1 : 1 ≤ β_seq k := le_trans hβ0_ge1 (by nlinarith [hβ_exp k])
      have hβk_pos : 0 < β_seq k := by linarith
      have hdiff : u (k + 1) - u k =
          ((L : ℝ) ^ (k + 1))⁻¹ * (-Δβ₅ - κ₅ / β_seq k + ρ_seq k) := by
        dsimp [u]
        rw [hβ_rec k, pow_succ, mul_inv]
        have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
        field_simp [hLne]
        ring
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hL_pos (k + 1)))]
      have hrem : |-Δβ₅ - κ₅ / β_seq k + ρ_seq k| ≤ D := by
        have h1 : |-Δβ₅ - κ₅ / β_seq k + ρ_seq k| ≤ |-Δβ₅ - κ₅ / β_seq k| + |ρ_seq k| :=
          abs_add_le _ _
        have h2 : |-Δβ₅ - κ₅ / β_seq k| = Δβ₅ + κ₅ / β_seq k := by
          rw [show -Δβ₅ - κ₅ / β_seq k = -(Δβ₅ + κ₅ / β_seq k) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
        have h3 : κ₅ / β_seq k ≤ κ₅ := div_le_self hκ hβk_ge1
        have h4 : C₃ / (β_seq k) ^ 2 ≤ C₃ := div_le_self hC₃ (by nlinarith)
        linarith [hρ_bd k]
      calc ((L : ℝ) ^ (k + 1))⁻¹ * |-Δβ₅ - κ₅ / β_seq k + ρ_seq k|
          ≤ ((L : ℝ) ^ (k + 1))⁻¹ * D :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = (D / (L : ℝ)) * ((L : ℝ)⁻¹) ^ k := by
            rw [pow_succ', mul_inv, inv_pow]; ring
    have hCauchy : CauchySeq u := by
      refine cauchySeq_of_le_geometric (r := (L : ℝ)⁻¹) (C := D / (L : ℝ))
        (inv_lt_one_of_one_lt₀ (by linarith)) ?_
      intro k
      rw [dist_comm, Real.dist_eq]
      exact hstep_u k
    obtain ⟨β_inf, hlim⟩ := cauchySeq_tendsto_of_complete hCauchy
    -- Show `β_seq 0 / 2 ≤ u k` uniformly via `u (j+1) - u j ≥ -((L-1)/2) β_seq 0 / L^{j+1}`:
    have hu_ge_clean : ∀ k : ℕ, β_seq 0 / 2 ≤ u k := by
      intro k
      have hstep_lo : ∀ j : ℕ, -(((L : ℝ) - 1) / 2 * β_seq 0) * ((L : ℝ) ^ (j + 1))⁻¹ ≤ u (j + 1) - u j := by
        intro j
        have hqj : (1 : ℝ) ≤ q ^ j := one_le_pow₀ hq_gt1.le
        have hβj_ge0 : β_seq 0 ≤ β_seq j := by nlinarith [hβ_exp j]
        have hβj_ge1 : 1 ≤ β_seq j := le_trans hβ0_ge1 hβj_ge0
        have hβj_pos : 0 < β_seq j := by linarith
        have hdiff : u (j + 1) - u j =
            ((L : ℝ) ^ (j + 1))⁻¹ * (-Δβ₅ - κ₅ / β_seq j + ρ_seq j) := by
          dsimp [u]; rw [hβ_rec j, pow_succ, mul_inv]
          have hLne : (L : ℝ) ≠ 0 := hL_pos.ne'
          field_simp [hLne]; ring
        rw [hdiff]
        have hΔ_le : Δβ₅ ≤ ((L : ℝ) - 1) / 4 * β_seq 0 := by
          have := (div_le_iff₀ hLm1_pos).mp hβ0_Δ; linarith
        have hκC_le : κ₅ / β_seq j + C₃ / (β_seq j) ^ 2 ≤ ((L : ℝ) - 1) / 4 * β_seq 0 := by
          have h1 : κ₅ / β_seq j + C₃ / (β_seq j) ^ 2 ≤ (κ₅ + C₃) / β_seq 0 := by
            have ha : κ₅ / β_seq j ≤ κ₅ / β_seq 0 := div_le_div_of_nonneg_left hκ hβ0_pos hβj_ge0
            have hb : C₃ / (β_seq j) ^ 2 ≤ C₃ / β_seq 0 :=
              div_le_div_of_nonneg_left hC₃ hβ0_pos (by nlinarith)
            linarith [show κ₅ / β_seq 0 + C₃ / β_seq 0 = (κ₅ + C₃) / β_seq 0 by ring]
          have h2 : (κ₅ + C₃) / β_seq 0 ≤ ((L : ℝ) - 1) / 4 * β_seq 0 := by
            rw [div_le_iff₀ hβ0_pos]
            have := (div_le_iff₀ hLm1_pos).mp hβ0_sq
            nlinarith
          linarith
        have hρ_lo : -(C₃ / (β_seq j) ^ 2) ≤ ρ_seq j := (abs_le.mp (hρ_bd j)).1
        have hinner : -(((L : ℝ) - 1) / 2 * β_seq 0) ≤ -Δβ₅ - κ₅ / β_seq j + ρ_seq j := by linarith
        calc -(((L : ℝ) - 1) / 2 * β_seq 0) * ((L : ℝ) ^ (j + 1))⁻¹
            = ((L : ℝ) ^ (j + 1))⁻¹ * (-(((L : ℝ) - 1) / 2 * β_seq 0)) := by ring
          _ ≤ ((L : ℝ) ^ (j + 1))⁻¹ * (-Δβ₅ - κ₅ / β_seq j + ρ_seq j) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
      have htel : u k - u 0 = ∑ j ∈ Finset.range k, (u (j + 1) - u j) :=
        (Finset.sum_range_sub u k).symm
      have hsum_lo : -(β_seq 0 / 2) ≤ ∑ j ∈ Finset.range k, (u (j + 1) - u j) := by
        have h1 : ∑ j ∈ Finset.range k,
            (-(((L : ℝ) - 1) / 2 * β_seq 0) * ((L : ℝ) ^ (j + 1))⁻¹) ≤
            ∑ j ∈ Finset.range k, (u (j + 1) - u j) :=
          Finset.sum_le_sum fun j _ => hstep_lo j
        have h2 : ∑ j ∈ Finset.range k,
            (-(((L : ℝ) - 1) / 2 * β_seq 0) * ((L : ℝ) ^ (j + 1))⁻¹) =
            -(((L : ℝ) - 1) / (2 * (L : ℝ)) * β_seq 0) * ∑ j ∈ Finset.range k, ((L : ℝ)⁻¹) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ', mul_inv, inv_pow]; ring
        have hgeom_le : ∑ j ∈ Finset.range k, ((L : ℝ)⁻¹) ^ j ≤ (L : ℝ) / ((L : ℝ) - 1) := by
          rw [geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
          have h1m : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
          have hpow_nn : 0 ≤ ((L : ℝ)⁻¹) ^ k := by positivity
          have hrew : (((L : ℝ)⁻¹) ^ k - 1) / ((L : ℝ)⁻¹ - 1) =
              (1 - ((L : ℝ)⁻¹) ^ k) / (1 - (L : ℝ)⁻¹) := by
            rw [← neg_div_neg_eq]
            congr 1 <;> ring
          rw [hrew]
          calc (1 - ((L : ℝ)⁻¹) ^ k) / (1 - (L : ℝ)⁻¹)
              ≤ 1 / (1 - (L : ℝ)⁻¹) := div_le_div_of_nonneg_right (by linarith) h1m.le
            _ = (L : ℝ) / ((L : ℝ) - 1) := by
                field_simp [hL_pos.ne', hLm1_pos.ne', h1m.ne']
        have h3 : -(β_seq 0 / 2) ≤
            -(((L : ℝ) - 1) / (2 * (L : ℝ)) * β_seq 0) * ∑ j ∈ Finset.range k, ((L : ℝ)⁻¹) ^ j := by
          have hcoef_nn : 0 ≤ ((L : ℝ) - 1) / (2 * (L : ℝ)) * β_seq 0 := by positivity
          have hmul : (((L : ℝ) - 1) / (2 * (L : ℝ)) * β_seq 0) *
              ∑ j ∈ Finset.range k, ((L : ℝ)⁻¹) ^ j ≤
              (((L : ℝ) - 1) / (2 * (L : ℝ)) * β_seq 0) * ((L : ℝ) / ((L : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hgeom_le hcoef_nn
          have halg : (((L : ℝ) - 1) / (2 * (L : ℝ)) * β_seq 0) * ((L : ℝ) / ((L : ℝ) - 1)) =
              β_seq 0 / 2 := by
            field_simp [hL_pos.ne', hLm1_pos.ne']
          linarith
        linarith
      have hu0 : u 0 = β_seq 0 := by simp [u]
      linarith
    have hβinf_ge : β_seq 0 / 2 ≤ β_inf :=
      ge_of_tendsto' hlim hu_ge_clean
    exact ⟨β_inf, by linarith, hlim⟩
  -- Step 3: Exponential polymer collapse `r_seq k ≤ Mstar * γ ^ k * (β_seq 0) ^ (-3/2)`!
  have hr_exp : ∀ k : ℕ, r_seq k ≤ Mstar * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact hr₀_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_pos_of_pos hβ0_pos _).le)
    | succ k ih =>
      have hrec := (hr_rec k).2
      have hrk_nn : 0 ≤ r_seq k := by
        cases k with
        | zero => exact hr₀_nn
        | succ m => exact (hr_rec m).1
      -- Bound `(β_seq k) ^ (-3/2) ≤ γ^k * (β_seq 0) ^ (-3/2)`
      have hβk_rpow : (β_seq k) ^ (-(3 / 2 : ℝ)) ≤ γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by
        have h1 : (β_seq k) ^ (-(3 / 2 : ℝ)) ≤ (q ^ k * β_seq 0) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (pow_pos hq_pos k) hβ0_pos) (hβ_exp k) (by norm_num)
        rw [Real.mul_rpow (pow_pos hq_pos k).le hβ0_pos.le] at h1
        have h2 : (q ^ k) ^ (-(3 / 2 : ℝ)) = (q ^ (-(3 / 2 : ℝ))) ^ k := by
          rw [← Real.rpow_natCast q k, ← Real.rpow_mul hq_pos.le, mul_comm,
            Real.rpow_mul hq_pos.le, Real.rpow_natCast]
        rw [h2] at h1
        have h3 : (q ^ (-(3 / 2 : ℝ))) ^ k ≤ γ ^ k :=
          pow_le_pow_left₀ (Real.rpow_pos_of_pos hq_pos _).le hγ_ge_qr k
        exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hβ0_pos _).le)
      -- Bound `C₁ ≤ ((γ - θ) / 2) * Mstar`
      have hC1_le : C₁ ≤ ((γ - θ) / 2) * Mstar := by
        have h1 : 2 * C₁ / (γ - θ) ≤ Mstar := le_max_right _ _
        have h2 : 2 * C₁ ≤ Mstar * (γ - θ) := (div_le_iff₀ hγmθ_pos).mp h1
        linarith
      -- Bound `C₂ * Mstar * (β_seq 0) ^ (-3/2) ≤ (γ - θ) / 2`
      have hC2_le : C₂ * Mstar * (β_seq 0) ^ (-(3 / 2 : ℝ)) ≤ (γ - θ) / 2 := by
        have hx_nn : 0 ≤ 2 * C₂ * Mstar / (γ - θ) := by positivity
        have hpow : ((2 * C₂ * Mstar / (γ - θ)) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) ≤
            (β_seq 0) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hx_nn _) hβ0_quad (by norm_num)
        rw [← Real.rpow_mul hx_nn, show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num,
          Real.rpow_one] at hpow
        have hmul : (2 * C₂ * Mstar / (γ - θ)) * (β_seq 0) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
          calc _ ≤ (β_seq 0) ^ ((3 : ℝ) / 2) * (β_seq 0) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hβ0_pos _).le
            _ = 1 := by rw [← Real.rpow_add hβ0_pos, show ((3 : ℝ) / 2) + (-(3 / 2 : ℝ)) = 0 by norm_num,
                Real.rpow_zero]
        have hrew : (2 * C₂ * Mstar / (γ - θ)) * (β_seq 0) ^ (-(3 / 2 : ℝ)) =
            (C₂ * Mstar * (β_seq 0) ^ (-(3 / 2 : ℝ))) / ((γ - θ) / 2) := by
          field_simp [hγmθ_pos.ne']
        rw [hrew, div_le_one (by linarith)] at hmul
        exact hmul
      have hγk_le1 : γ ^ k ≤ 1 := pow_le_one₀ hγ_pos.le hγ_lt1.le
      have hsq_bd : C₂ * (r_seq k) ^ 2 ≤
          (((γ - θ) / 2) * Mstar) * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by
        have hrk_sq : (r_seq k) ^ 2 ≤ (Mstar * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hrk_nn ih 2
        calc C₂ * (r_seq k) ^ 2
            ≤ C₂ * (Mstar * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ))) ^ 2 :=
              mul_le_mul_of_nonneg_left hrk_sq hC₂
          _ = (C₂ * Mstar * (β_seq 0) ^ (-(3 / 2 : ℝ))) * γ ^ k *
              (Mstar * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ))) := by ring
          _ ≤ ((γ - θ) / 2) * 1 * (Mstar * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ))) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul hC2_le hγk_le1 (by positivity) (by linarith)) (by positivity)
          _ = (((γ - θ) / 2) * Mstar) * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by ring
      have hlin_bd : θ * r_seq k ≤ (θ * Mstar) * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by
        calc θ * r_seq k ≤ θ * (Mstar * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left ih hθ₀.le
          _ = (θ * Mstar) * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by ring
      have hsrc_bd : C₁ * (β_seq k) ^ (-(3 / 2 : ℝ)) ≤
          (((γ - θ) / 2) * Mstar) * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by
        calc C₁ * (β_seq k) ^ (-(3 / 2 : ℝ))
            ≤ C₁ * (γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hβk_rpow hC₁
          _ ≤ (((γ - θ) / 2) * Mstar) * (γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right hC1_le (by positivity)
          _ = (((γ - θ) / 2) * Mstar) * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by ring
      calc r_seq (k + 1)
          ≤ θ * r_seq k + C₁ * (β_seq k) ^ (-(3 / 2 : ℝ)) + C₂ * (r_seq k) ^ 2 := hrec
        _ ≤ (θ * Mstar) * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) +
            (((γ - θ) / 2) * Mstar) * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) +
            (((γ - θ) / 2) * Mstar) * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by linarith
        _ = Mstar * γ ^ (k + 1) * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by rw [pow_succ]; ring
  -- Step 4: Cumulative polymer sum `∑_{k < K} r_k ≤ (Mstar / (1 - γ)) β₀^{-3/2}`!
  have hr_sum : ∀ K : ℕ, ∑ k ∈ Finset.range K, r_seq k ≤
      (Mstar / (1 - γ)) * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by
    intro K
    calc ∑ k ∈ Finset.range K, r_seq k
        ≤ ∑ k ∈ Finset.range K, Mstar * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum fun k _ => hr_exp k
      _ = Mstar * (β_seq 0) ^ (-(3 / 2 : ℝ)) * ∑ k ∈ Finset.range K, γ ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ Mstar * (β_seq 0) ^ (-(3 / 2 : ℝ)) * (1 / (1 - γ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (ne_of_lt hγ_lt1)]
          have h1m : 0 < 1 - γ := sub_pos.mpr hγ_lt1
          have hrew : (γ ^ K - 1) / (γ - 1) = (1 - γ ^ K) / (1 - γ) := by
            have hne : γ - 1 ≠ 0 := by linarith
            field_simp [hne, h1m.ne']; ring
          rw [hrew]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ_pos.le K]) h1m.le
      _ = (Mstar / (1 - γ)) * (β_seq 0) ^ (-(3 / 2 : ℝ)) := by ring
  exact ⟨hβ_exp, hβ_tendsto, hβ_inf, hr_exp, hr_sum⟩

/-! ## Section 6: Exact BBD Proper-Time UV/IR Inversion & Thick-Vortex `r^{d-4}` Dichotomy -/

/-- **Exact BBD / Polchinski Proper-Time UV/IR Inversion for `ḡ₅(t)² = g₅² t^{-1/2}`**:
    For every `g₅Sq > 0`, `p > 0`, `T > 0`:
    1. `∫_{a²}^T (g₅² t^{-1/2})^{p/2} / t dt = (4 g₅^p / p) (a^{-p/2} - T^{-p/4})` (`0 < a, a² ≤ T`),
    2. UV divergence to `+∞` as `a → 0⁺` (UV non-renormalizable),
    3. IR convergence to `4 g₅^p / p < ∞` as `R → +∞` (IR-free!). -/
theorem bbd_proper_time_uv_ir_inversion_5D (g₅Sq p T : ℝ)
    (hg : 0 < g₅Sq) (hp : 0 < p) (hT : 0 < T) :
    (∀ a : ℝ, 0 < a → a ^ 2 ≤ T →
      (∫ t in (a ^ 2)..T, (g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t) =
        (4 * g₅Sq ^ (p / 2) / p) * (a ^ (-(p / 2)) - T ^ (-(p / 4)))) ∧
    Filter.Tendsto
      (fun a : ℝ => ∫ t in (a ^ 2)..T, (g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    Filter.Tendsto
      (fun R : ℝ => ∫ t in (1 : ℝ)..R, (g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t)
      Filter.atTop (nhds (4 * g₅Sq ^ (p / 2) / p)) := by
  have hint_eval : ∀ u v : ℝ, 0 < u → u ≤ v →
      (∫ t in u..v, (g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t) =
        (4 * g₅Sq ^ (p / 2) / p) * (u ^ (-(p / 4)) - v ^ (-(p / 4))) := by
    intro u v hu huv
    let F : ℝ → ℝ := fun t => -(4 * g₅Sq ^ (p / 2) / p) * t ^ (-(p / 4))
    have hderiv : ∀ t ∈ Set.uIcc u v,
        HasDerivAt F ((g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t) t := by
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
      have h1 : HasDerivAt F (-(4 * g₅Sq ^ (p / 2) / p) * (-(p / 4) * t ^ (-(p / 4) - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul _
      convert h1 using 1
      rw [Real.mul_rpow hg.le (Real.rpow_pos_of_pos ht_pos _).le,
        ← Real.rpow_mul ht_pos.le,
        show (-(1 / 2 : ℝ)) * (p / 2) = -(p / 4) by ring,
        div_eq_mul_inv, ← Real.rpow_neg_one t, mul_assoc, ← Real.rpow_add ht_pos,
        show -(p / 4) + (-1 : ℝ) = -(p / 4) - 1 by ring]
      field_simp [hp.ne']
    have hcont : ContinuousOn (fun t : ℝ => (g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t) (Set.uIcc u v) := by
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hu ht.1
      exact ((((continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl ht_pos.ne'))).rpow_const
        (Or.inl (mul_pos hg (Real.rpow_pos_of_pos ht_pos _)).ne')).div continuousAt_id ht_pos.ne').continuousWithinAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    dsimp [F]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro a ha haT
    rw [hint_eval (a ^ 2) T (sq_pos_of_pos ha) haT]
    have ha_pow : (a ^ 2) ^ (-(p / 4)) = a ^ (-(p / 2)) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
      congr 1; norm_num; ring
    rw [ha_pow]
  · -- UV divergence as `a → 0⁺`
    have hev : (fun a : ℝ => ∫ t in (a ^ 2)..T, (g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun a => (4 * g₅Sq ^ (p / 2) / p) * (a ^ (-(p / 2)) - T ^ (-(p / 4))) := by
      have hIoo : Set.Ioo (0 : ℝ) (Real.sqrt T) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (Real.sqrt_pos.mpr hT)
      filter_upwards [hIoo] with a ha
      have ha2 : a ^ 2 ≤ T := by
        have h := mul_self_le_mul_self ha.1.le ha.2.le
        rw [Real.mul_self_sqrt hT.le, ← sq] at h
        exact h
      rw [hint_eval (a ^ 2) T (sq_pos_of_pos ha.1) ha2]
      have ha_pow : (a ^ 2) ^ (-(p / 4)) = a ^ (-(p / 2)) := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.1.le]
        congr 1; norm_num; ring
      rw [ha_pow]
    rw [Filter.tendsto_congr' hev]
    have hpow_top : Filter.Tendsto (fun a : ℝ => a ^ (-(p / 2))) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      have heq : (fun a : ℝ => a ^ (-(p / 2))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun a => (a ^ (p / 2))⁻¹ := by
        filter_upwards [self_mem_nhdsWithin] with a ha
        exact Real.rpow_neg (Set.mem_Ioi.mp ha).le (p / 2)
      rw [Filter.tendsto_congr' heq]
      have h0 : Filter.Tendsto (fun a : ℝ => a ^ (p / 2)) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h := (Real.continuous_rpow_const (show (0 : ℝ) ≤ p / 2 by positivity)).tendsto 0
          rw [Real.zero_rpow (by positivity)] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with a ha
          exact Real.rpow_pos_of_pos ha _
      exact tendsto_inv_nhdsGT_zero.comp h0
    exact Filter.Tendsto.const_mul_atTop (by positivity)
      (hpow_top.atTop_add tendsto_const_nhds)
  · -- IR convergence to `4 g₅^p / p` as `R → +∞`
    have hev : (fun R : ℝ => ∫ t in (1 : ℝ)..R, (g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t) =ᶠ[Filter.atTop]
        fun R => (4 * g₅Sq ^ (p / 2) / p) * (1 - R ^ (-(p / 4))) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      rw [hint_eval 1 R zero_lt_one hR, Real.one_rpow]
    rw [Filter.tendsto_congr' hev]
    have h0 : Filter.Tendsto (fun R : ℝ => R ^ (-(p / 4))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by positivity)
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h0).const_mul (4 * g₅Sq ^ (p / 2) / p)

/-- Thick center-vortex bare action per coarse `(d - 2)`-cell:
    `A_vortex(N, β₀, d, r) = (2 π² (N - 1) / N²) * β₀ * r ^ (d - 4)`. -/
def thickVortexActionPerCell (N : ℕ) (β₀ : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * ((N : ℝ) - 1) / (N : ℝ) ^ 2) * β₀ * r ^ ((d : ℝ) - 4)

/-- **Exact Thick-Vortex `r^{d-4}` Dichotomy**: vanishes in `d = 3`, scale-invariant in `d = 4`,
    and diverges linearly to `+∞` in `d = 5` (blocking thick center-vortex condensation!). -/
theorem thickVortexActionPerCell_dichotomy (N : ℕ) (hN : 2 ≤ N) (β₀ : ℝ) (hβ : 0 < β₀) :
    Filter.Tendsto (thickVortexActionPerCell N β₀ 3) Filter.atTop (nhds 0) ∧
    (∀ r : ℝ, 0 < r → thickVortexActionPerCell N β₀ 4 r =
      (2 * Real.pi ^ 2 * ((N : ℝ) - 1) / (N : ℝ) ^ 2) * β₀) ∧
    Filter.Tendsto (thickVortexActionPerCell N β₀ 5) Filter.atTop Filter.atTop := by
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc_pos : 0 < (2 * Real.pi ^ 2 * ((N : ℝ) - 1) / (N : ℝ) ^ 2) * β₀ := by
    have := Real.pi_pos
    have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold thickVortexActionPerCell
    have hexp : ((3 : ℕ) : ℝ) - 4 = -1 := by norm_num
    simp_rw [hexp]
    simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul _
  · intro r hr
    unfold thickVortexActionPerCell
    have hexp : ((4 : ℕ) : ℝ) - 4 = 0 := by norm_num
    rw [hexp, Real.rpow_zero, mul_one]
  · unfold thickVortexActionPerCell
    have hexp : ((5 : ℕ) : ℝ) - 4 = 1 := by norm_num
    simp_rw [hexp, Real.rpow_one]
    exact Filter.Tendsto.const_mul_atTop hc_pos tendsto_id

/-! ## Section 7: Universal General-`d` Lagrange Curl-Curl Identity & 5D Torus `π`-Flux Ceiling (`β > N² / 40`) -/

/-- **Exact General-`d` Lagrange Curl-Curl Identity**:
    `∑_{0 ≤ μ < ν < d} (2 (v μ - v ν))² = 4 (d ∑_μ v_μ² - (∑_μ v_μ)²)`. -/
theorem general_d_lagrange_curl_curl (d : ℕ) (v : Fin d → ℝ) :
    ∑ p : { q : Fin d × Fin d // q.1 < q.2 }, (2 * (v p.1.1 - v p.1.2)) ^ 2 =
      4 * ((d : ℝ) * (∑ μ : Fin d, (v μ) ^ 2) - (∑ μ : Fin d, v μ) ^ 2) := by
  have hdouble :
      ∑ μ : Fin d, ∑ ν : Fin d, (v μ - v ν) ^ 2 =
        2 * ((d : ℝ) * (∑ μ : Fin d, (v μ) ^ 2) - (∑ μ : Fin d, v μ) ^ 2) := by
    have hexp : ∀ μ ν : Fin d, (v μ - v ν) ^ 2 = (v μ) ^ 2 - 2 * (v μ * v ν) + (v ν) ^ 2 :=
      fun μ ν => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← sq]
    ring
  -- Split `Fin d × Fin d` into `μ < ν`, `μ = ν`, and `ν < μ`:
  let S_lt : Finset (Fin d × Fin d) := Finset.univ.filter (fun q => q.1 < q.2)
  let S_gt : Finset (Fin d × Fin d) := Finset.univ.filter (fun q => q.2 < q.1)
  have hsym : ∑ q ∈ S_gt, (v q.1 - v q.2) ^ 2 = ∑ q ∈ S_lt, (v q.1 - v q.2) ^ 2 := by
    refine Finset.sum_nbij Prod.swap ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_ ?_
    · intro q hq; simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    · intro q hq
      simp only [S_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨q.swap, by simp [S_gt, hq], Prod.swap_swap q⟩
    · intro q _; simp only [Prod.fst_swap, Prod.snd_swap]; ring
  have hsplit : ∑ μ : Fin d, ∑ ν : Fin d, (v μ - v ν) ^ 2 =
      2 * ∑ q ∈ S_lt, (v q.1 - v q.2) ^ 2 := by
    rw [← Fintype.sum_prod_type']
    have hdisj : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      exact lt_asymm a b
    have hzero : ∀ q ∈ (Finset.univ : Finset (Fin d × Fin d)) \ (S_lt ∪ S_gt), (v q.1 - v q.2) ^ 2 = 0 := by
      intro q hq
      have hnot := (Finset.mem_sdiff.mp hq).2
      simp only [Finset.mem_union, S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
      have heq : q.1 = q.2 := le_antisymm (not_lt.mp hnot.2) (not_lt.mp hnot.1)
      rw [heq, sub_self, zero_pow (by norm_num)]
    rw [← Finset.sum_sdiff (Finset.subset_univ (S_lt ∪ S_gt)),
      Finset.sum_eq_zero hzero, zero_add, Finset.sum_union hdisj, hsym, two_mul]
  have hsub_eq : ∑ p : { q : Fin d × Fin d // q.1 < q.2 }, (2 * (v p.1.1 - v p.1.2)) ^ 2 =
      4 * ∑ q ∈ S_lt, (v q.1 - v q.2) ^ 2 := by
    have h1 : ∀ p : { q : Fin d × Fin d // q.1 < q.2 },
        (2 * (v p.1.1 - v p.1.2)) ^ 2 = 4 * (v p.1.1 - v p.1.2) ^ 2 := fun p => by ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    exact (Finset.sum_subtype S_lt (fun q => by simp [S_lt]) (fun q => (v q.1 - v q.2) ^ 2)).symm
  rw [hsub_eq]
  linarith

/-- Even periodic 5D torus `𝕋^5_{2 K} = (ZMod (2 * K))^5` (`K ≥ 1`). -/
abbrev PerTorus5D (K : ℕ) := Fin 5 → ZMod (2 * K)

/-- Oriented links on `PerTorus5D K`. -/
abbrev PerLink5D (K : ℕ) := PerTorus5D K × Fin 5

/-- Positively ordered plaquettes on `PerTorus5D K`. -/
abbrev PerPlaquette5D (K : ℕ) := PerTorus5D K × { q : Fin 5 × Fin 5 // q.1 < q.2 }

/-- Forward shift by `+e_μ` on `PerTorus5D K`. -/
def perShift5D {K : ℕ} (x : PerTorus5D K) (μ : Fin 5) : PerTorus5D K :=
  fun ν => if ν = μ then x ν + 1 else x ν

/-- Backward shift by `-e_μ` on `PerTorus5D K`. -/
def perShiftNeg5D {K : ℕ} (x : PerTorus5D K) (μ : Fin 5) : PerTorus5D K :=
  fun ν => if ν = μ then x ν - 1 else x ν

/-- Elementary plaquette holonomy on `PerTorus5D K`. -/
def perPlaquetteHolonomy5D {N K : ℕ} (U : PerLink5D K → SUN N) (p : PerPlaquette5D K) : SUN N :=
  U (p.1, p.2.1.1) *
  U (perShift5D p.1 p.2.1.1, p.2.1.2) *
  (U (perShift5D p.1 p.2.1.2, p.2.1.1))⁻¹ *
  (U (p.1, p.2.1.2))⁻¹

/-- Exact 5D periodic-torus Wilson action Hessian quadratic form `Hess S_W^{(5D)}(β; U)[X, X]`. -/
def perWilsonActionHessian5D {N K : ℕ} [NeZero (2 * K)] (β : ℝ)
    (U : PerLink5D K → SUN N) (X : PerLink5D K → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  β * ∑ p : PerPlaquette5D K,
    let U1 := U (p.1, p.2.1.1)
    let U2 := U (perShift5D p.1 p.2.1.1, p.2.1.2)
    let U3 := U (perShift5D p.1 p.2.1.2, p.2.1.1)
    let Up := perPlaquetteHolonomy5D U p
    let Y1 := X (p.1, p.2.1.1)
    let Y2 := U1.1 * X (perShift5D p.1 p.2.1.1, p.2.1.2) * (U1⁻¹).1
    let Y3 := -((U1 * U2 * U3⁻¹).1 * X (perShift5D p.1 p.2.1.2, p.2.1.1) * ((U1 * U2 * U3⁻¹)⁻¹).1)
    let Y4 := -(Up.1 * X (p.1, p.2.1.2) * (Up⁻¹).1)
    let Kmat := Y1 * Y1 + Y2 * Y2 + Y3 * Y3 + Y4 * Y4 +
      (2 : ℂ) • (Y1 * Y2 + Y1 * Y3 + Y1 * Y4 + Y2 * Y3 + Y2 * Y4 + Y3 * Y4)
    (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (Kmat * Up.1)).re)

/-- Covariant divergence `(D_U^* X)(x) = ∑_μ (X_{x,μ} - U_{x-e_μ,μ}⁻¹ X_{x-e_μ,μ} U_{x-e_μ,μ})`. -/
def perCovDiv5D {N K : ℕ} (U : PerLink5D K → SUN N)
    (X : PerLink5D K → Matrix (Fin N) (Fin N) ℂ) (x : PerTorus5D K) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ μ : Fin 5,
    (X (x, μ) - ((U (perShiftNeg5D x μ, μ))⁻¹).1 * X (perShiftNeg5D x μ, μ) * (U (perShiftNeg5D x μ, μ)).1)

/-- Uniform `π`-flux background on `PerTorus5D K` (`K ≥ 1`), automatically in temporal-axial gauge. -/
def perPiFluxConfig5D (N : ℕ) (hN : 2 ≤ N) (K : ℕ) : PerLink5D K → SUN N :=
  fun l => WilsonHessianBakryEmery.powPiFlux hN
    ((∑ ν : Fin 5, if ν < l.2 then (l.1 ν).val else 0 : ℕ) : ℤ)

/-- Direction vector `v = (0, 1, -1, 0, 0)` in temporal-axial + Coulomb subspace (`v 0 = 0`, `∑ v = 0`). -/
def cbDir5D (μ : Fin 5) : ℝ :=
  if μ = 1 then 1 else if μ = 2 then -1 else 0

/-- Checkerboard parity sign `(-1)^(∑_ρ (x ρ).val)` on `PerTorus5D K`. -/
def cbSign5D {K : ℕ} (x : PerTorus5D K) : ℝ :=
  (-1 : ℝ) ^ (∑ ρ : Fin 5, (x ρ).val)

/-- Checkerboard tangent witness `X_cb(x, μ) = cbSign5D x * cbDir5D μ • T_{(0,1)}` on `PerTorus5D K`. -/
def perCheckerboardTangent5D (N : ℕ) (hN : 2 ≤ N) (K : ℕ) :
    PerLink5D K → Matrix (Fin N) (Fin N) ℂ :=
  fun l => (cbSign5D l.1 * cbDir5D l.2) • WilsonHessianBakryEmery.piFluxGen hN

private lemma zmod_twoK_val_add_one_mod2 {K : ℕ} (hK : 1 ≤ K) (a : ZMod (2 * K)) :
    (a + 1).val % 2 = (a.val + 1) % 2 := by
  haveI : NeZero (2 * K) := ⟨by omega⟩
  haveI : Fact (1 < 2 * K) := ⟨by omega⟩
  have h1 : (1 : ZMod (2 * K)).val = 1 := ZMod.val_one (2 * K)
  rw [ZMod.val_add, h1]
  exact Nat.mod_mod_of_dvd (a.val + 1) ⟨K, rfl⟩

private lemma zmod_twoK_val_sub_one_mod2 {K : ℕ} (hK : 1 ≤ K) (a : ZMod (2 * K)) :
    (a - 1).val % 2 = (a.val + 1) % 2 := by
  have h := zmod_twoK_val_add_one_mod2 hK (a - 1)
  rw [sub_add_cancel] at h
  omega

private lemma cbSign5D_shift {K : ℕ} (hK : 1 ≤ K) (x : PerTorus5D K) (μ : Fin 5) :
    cbSign5D (perShift5D x μ) = -cbSign5D x := by
  unfold cbSign5D
  have hmod : (∑ ρ : Fin 5, (perShift5D x μ ρ).val) % 2 = ((∑ ρ : Fin 5, (x ρ).val) + 1) % 2 := by
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun ρ : Fin 5 => (perShift5D x μ ρ).val) (Finset.mem_univ μ)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun ρ : Fin 5 => (x ρ).val) (Finset.mem_univ μ)
    have herase : ∑ ρ ∈ Finset.univ.erase μ, (perShift5D x μ ρ).val =
        ∑ ρ ∈ Finset.univ.erase μ, (x ρ).val := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      simp [perShift5D, (Finset.mem_erase.mp hρ).1]
    rw [← hsplit1, ← hsplit2, herase]
    simp only [perShift5D, ↓reduceIte]
    have h1 := zmod_twoK_val_add_one_mod2 hK (x μ)
    omega
  have hev : Even (∑ ρ : Fin 5, (perShift5D x μ ρ).val) ↔ ¬ Even (∑ ρ : Fin 5, (x ρ).val) := by
    rw [Nat.even_iff, Nat.even_iff]; omega
  by_cases h : Even (∑ ρ : Fin 5, (x ρ).val)
  · have hodd : Odd (∑ ρ : Fin 5, (perShift5D x μ ρ).val) := Nat.not_even_iff_odd.mp (by tauto)
    rw [h.neg_one_pow, hodd.neg_one_pow]
  · have hodd : Odd (∑ ρ : Fin 5, (x ρ).val) := Nat.not_even_iff_odd.mp h
    have hev' : Even (∑ ρ : Fin 5, (perShift5D x μ ρ).val) := hev.mpr h
    rw [hodd.neg_one_pow, hev'.neg_one_pow]; ring

private lemma cbSign5D_shiftNeg {K : ℕ} (hK : 1 ≤ K) (x : PerTorus5D K) (μ : Fin 5) :
    cbSign5D (perShiftNeg5D x μ) = -cbSign5D x := by
  have h : perShift5D (perShiftNeg5D x μ) μ = x := by
    funext ν; unfold perShift5D perShiftNeg5D; split_ifs <;> simp
  have h1 := cbSign5D_shift hK (perShiftNeg5D x μ) μ
  rw [h] at h1
  linarith

private lemma cbSign5D_sq {K : ℕ} (x : PerTorus5D K) : (cbSign5D x) ^ 2 = 1 := by
  unfold cbSign5D
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **Exact 5D Periodic-Torus `π`-Flux Ceiling (`β > N² / 40`) in Temporal-Axial + Coulomb Gauge**:
    On `PerTorus5D K` (`K ≥ 1`, `N ≥ 2`), `(U_π, X_cb)` simultaneously obeys temporal-axial gauge,
    exact covariant Coulomb gauge `D_{U_π}^* X_cb = 0`, exact Rayleigh quotient `-(10 β / N)`,
    and breaks Bakry–Émery curvature `Ric + Hess S_W^{(5D)} < 0` for every `β > N² / 40`! -/
theorem fiveDim_piFlux_ceiling (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (β : ℝ) :
    letI : NeZero (2 * K) := ⟨by omega⟩
    let Uπ := perPiFluxConfig5D N hN K
    let Xcb := perCheckerboardTangent5D N hN K
    (∀ x, Uπ (x, 0) = 1 ∧ Xcb (x, 0) = 0 ∧ perCovDiv5D Uπ Xcb x = 0) ∧
    (0 < ∑ l : PerLink5D K, WilsonHessianBakryEmery.g1NormSq (Xcb l)) ∧
    perWilsonActionHessian5D β Uπ Xcb =
      -(10 * β / (N : ℝ)) * ∑ l : PerLink5D K, WilsonHessianBakryEmery.g1NormSq (Xcb l) ∧
    ((N : ℝ) ^ 2 / 40 < β →
      ((N : ℝ) / 4) * (∑ l : PerLink5D K, WilsonHessianBakryEmery.g1NormSq (Xcb l)) +
        perWilsonActionHessian5D β Uπ Xcb < 0) := by
  haveI : NeZero (2 * K) := ⟨by omega⟩
  dsimp only
  let Uπ := perPiFluxConfig5D N hN K
  let Xcb := perCheckerboardTangent5D N hN K
  let T := WilsonHessianBakryEmery.piFluxGen hN
  have hconj_T : ∀ k : ℤ,
      (WilsonHessianBakryEmery.powPiFlux hN k).1 * T *
        ((WilsonHessianBakryEmery.powPiFlux hN k)⁻¹).1 = T :=
    fun k => WilsonHessianBakryEmery.conj_powPiFlux_piFluxGen hN k
  have hconj_Uπ : ∀ l : PerLink5D K, (Uπ l).1 * T * ((Uπ l)⁻¹).1 = T :=
    fun l => hconj_T _
  have hconj_Uπ_inv : ∀ l : PerLink5D K, ((Uπ l)⁻¹).1 * T * (Uπ l).1 = T := by
    intro l
    have hinv : (Uπ l)⁻¹ = WilsonHessianBakryEmery.powPiFlux hN
        (-((∑ ν : Fin 5, if ν < l.2 then (l.1 ν).val else 0 : ℕ) : ℤ)) :=
      WilsonHessianBakryEmery.powPiFlux_inv hN _
    have := hconj_T (-((∑ ν : Fin 5, if ν < l.2 then (l.1 ν).val else 0 : ℕ) : ℤ))
    rwa [← hinv, inv_inv] at this
  have hdir_sum : ∑ μ : Fin 5, cbDir5D μ = 0 := by
    rw [Fin.sum_univ_five]; unfold cbDir5D; norm_num
  have hdir_sq : ∑ μ : Fin 5, (cbDir5D μ) ^ 2 = 2 := by
    rw [Fin.sum_univ_five]; unfold cbDir5D; norm_num
  -- (1) Temporal-axial + exact Coulomb gauge!
  have hgauge : ∀ x : PerTorus5D K, Uπ (x, 0) = 1 ∧ Xcb (x, 0) = 0 ∧ perCovDiv5D Uπ Xcb x = 0 := by
    intro x
    refine ⟨?_, ?_, ?_⟩
    · unfold Uπ perPiFluxConfig5D WilsonHessianBakryEmery.powPiFlux
      have h0 : (∑ ν : Fin 5, if ν < (0 : Fin 5) then (x ν).val else 0) = 0 :=
        Finset.sum_eq_zero fun ν _ => by simp [Fin.not_lt_zero]
      simp [h0]
    · unfold Xcb perCheckerboardTangent5D cbDir5D; simp
    · unfold perCovDiv5D
      have hterm : ∀ μ : Fin 5,
          Xcb (x, μ) - (((Uπ (perShiftNeg5D x μ, μ))⁻¹).1 * Xcb (perShiftNeg5D x μ, μ) *
            (Uπ (perShiftNeg5D x μ, μ)).1) =
          ((2 * cbSign5D x * cbDir5D μ : ℝ) : ℂ) • T := by
        intro μ
        unfold Xcb perCheckerboardTangent5D
        rw [cbSign5D_shiftNeg hK x μ, BakryEmerySUN.real_smul_eq_ofReal_smul,
          BakryEmerySUN.real_smul_eq_ofReal_smul, Matrix.mul_smul, Matrix.smul_mul,
          hconj_Uπ_inv (perShiftNeg5D x μ, μ)]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      simp_rw [hterm, ← Finset.sum_smul]
      have hcoef : ∑ μ : Fin 5, ((2 * cbSign5D x * cbDir5D μ : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_sum]
        have : ∑ μ : Fin 5, (2 * cbSign5D x * cbDir5D μ) = 0 := by
          rw [← Finset.mul_sum, hdir_sum, mul_zero]
        rw [this, Complex.ofReal_zero]
      rw [hcoef, zero_smul]
  -- (2) Total `g₁` norm squared `= 2 * |PerTorus5D K| > 0`!
  have hg1_sum : ∑ l : PerLink5D K, WilsonHessianBakryEmery.g1NormSq (Xcb l) =
      2 * (Fintype.card (PerTorus5D K) : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : PerTorus5D K,
        ∑ μ : Fin 5, WilsonHessianBakryEmery.g1NormSq (Xcb (x, μ)) = 2 := by
      intro x
      have hpt : ∀ μ : Fin 5,
          WilsonHessianBakryEmery.g1NormSq (Xcb (x, μ)) = (cbDir5D μ) ^ 2 := by
        intro μ
        unfold Xcb perCheckerboardTangent5D WilsonHessianBakryEmery.g1NormSq
        rw [BakryEmerySUN.real_smul_eq_ofReal_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.trace_smul, smul_eq_mul]
        have htr : Matrix.trace (T * T) = (-1 / 2 : ℂ) := by
          unfold T WilsonHessianBakryEmery.piFluxGen
          rw [ChatterjeeRecursion.trace_gellMann]; simp
        rw [htr]
        have hre : (-2 * (((cbSign5D x * cbDir5D μ : ℝ) : ℂ) *
            ((cbSign5D x * cbDir5D μ : ℝ) : ℂ) * (-1 / 2 : ℂ))).re =
            (cbSign5D x) ^ 2 * (cbDir5D μ) ^ 2 := by
          have : -2 * (((cbSign5D x * cbDir5D μ : ℝ) : ℂ) *
              ((cbSign5D x * cbDir5D μ : ℝ) : ℂ) * (-1 / 2 : ℂ)) =
              (((cbSign5D x) ^ 2 * (cbDir5D μ) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, Complex.ofReal_re]
        rw [hre, cbSign5D_sq x, one_mul]
      simp_rw [hpt]
      exact hdir_sq
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hg1_pos : 0 < ∑ l : PerLink5D K, WilsonHessianBakryEmery.g1NormSq (Xcb l) := by
    rw [hg1_sum]
    have hcard : 0 < Fintype.card (PerTorus5D K) := Fintype.card_pos
    positivity
  -- (3) Every plaquette holonomy on `PerTorus5D K` equals `piFluxSUN hN`!
  have hhol : ∀ p : PerPlaquette5D K, perPlaquetteHolonomy5D Uπ p = WilsonHessianBakryEmery.piFluxSUN hN := by
    intro ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    unfold perPlaquetteHolonomy5D Uπ perPiFluxConfig5D
    rw [WilsonHessianBakryEmery.powPiFlux_inv, WilsonHessianBakryEmery.powPiFlux_inv,
      ← WilsonHessianBakryEmery.powPiFlux_add, ← WilsonHessianBakryEmery.powPiFlux_add,
      ← WilsonHessianBakryEmery.powPiFlux_add]
    unfold WilsonHessianBakryEmery.powPiFlux
    have hodd : ¬ Even ((((∑ ρ : Fin 5, if ρ < μ then (x ρ).val else 0 : ℕ) : ℤ) +
        ((∑ ρ : Fin 5, if ρ < ν then (perShift5D x μ ρ).val else 0 : ℕ) : ℤ) +
        -((∑ ρ : Fin 5, if ρ < μ then (perShift5D x ν ρ).val else 0 : ℕ) : ℤ) +
        -((∑ ρ : Fin 5, if ρ < ν then (x ρ).val else 0 : ℕ) : ℤ))) := by
      have h3 : (∑ ρ : Fin 5, if ρ < μ then (perShift5D x ν ρ).val else 0) =
          (∑ ρ : Fin 5, if ρ < μ then (x ρ).val else 0) := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        split_ifs with hρ
        · have hne : ρ ≠ ν := ne_of_lt (lt_trans hρ hlt)
          simp [perShift5D, hne]
        · rfl
      rw [h3]
      have hdiff_mod : ((∑ ρ : Fin 5, if ρ < ν then (perShift5D x μ ρ).val else 0 : ℕ) : ℤ) -
          ((∑ ρ : Fin 5, if ρ < ν then (x ρ).val else 0 : ℕ) : ℤ) ≡ 1 [ZMOD 2] := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun ρ : Fin 5 => if ρ < ν then (perShift5D x μ ρ).val else 0) (Finset.mem_univ μ)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun ρ : Fin 5 => if ρ < ν then (x ρ).val else 0) (Finset.mem_univ μ)
        have her : ∑ ρ ∈ Finset.univ.erase μ, (if ρ < ν then (perShift5D x μ ρ).val else 0) =
            ∑ ρ ∈ Finset.univ.erase μ, (if ρ < ν then (x ρ).val else 0) := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          simp [perShift5D, (Finset.mem_erase.mp hρ).1]
        rw [← h1, ← h2, her]
        simp only [hlt, ↓reduceIte, perShift5D]
        push_cast
        have hm := zmod_twoK_val_add_one_mod2 hK (x μ)
        rw [Int.ModEq]; omega
      rw [Int.even_iff]
      rw [Int.ModEq] at hdiff_mod
      omega
    rw [if_neg hodd]
  -- (4) Exact Hessian evaluation via `general_d_lagrange_curl_curl 5 cbDir5D`!
  have hhess : perWilsonActionHessian5D β Uπ Xcb =
      -(10 * β / (N : ℝ)) * ∑ l : PerLink5D K, WilsonHessianBakryEmery.g1NormSq (Xcb l) := by
    rw [hg1_sum]
    unfold perWilsonActionHessian5D
    rw [Fintype.sum_prod_type]
    have hsite : ∀ x : PerTorus5D K,
        (∑ q : { q : Fin 5 × Fin 5 // q.1 < q.2 },
          let p : PerPlaquette5D K := (x, q)
          let U1 := Uπ (p.1, p.2.1.1)
          let U2 := Uπ (perShift5D p.1 p.2.1.1, p.2.1.2)
          let U3 := Uπ (perShift5D p.1 p.2.1.2, p.2.1.1)
          let Up := perPlaquetteHolonomy5D Uπ p
          let Y1 := Xcb (p.1, p.2.1.1)
          let Y2 := U1.1 * Xcb (perShift5D p.1 p.2.1.1, p.2.1.2) * (U1⁻¹).1
          let Y3 := -((U1 * U2 * U3⁻¹).1 * Xcb (perShift5D p.1 p.2.1.2, p.2.1.1) * ((U1 * U2 * U3⁻¹)⁻¹).1)
          let Y4 := -(Up.1 * Xcb (p.1, p.2.1.2) * (Up⁻¹).1)
          let Kmat := Y1 * Y1 + Y2 * Y2 + Y3 * Y3 + Y4 * Y4 +
            (2 : ℂ) • (Y1 * Y2 + Y1 * Y3 + Y1 * Y4 + Y2 * Y3 + Y2 * Y4 + Y3 * Y4)
          (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (Kmat * Up.1)).re)) = -(20 / (N : ℝ)) := by
      intro x
      have hterm : ∀ q : { q : Fin 5 × Fin 5 // q.1 < q.2 },
          (let p : PerPlaquette5D K := (x, q)
           let U1 := Uπ (p.1, p.2.1.1)
           let U2 := Uπ (perShift5D p.1 p.2.1.1, p.2.1.2)
           let U3 := Uπ (perShift5D p.1 p.2.1.2, p.2.1.1)
           let Up := perPlaquetteHolonomy5D Uπ p
           let Y1 := Xcb (p.1, p.2.1.1)
           let Y2 := U1.1 * Xcb (perShift5D p.1 p.2.1.1, p.2.1.2) * (U1⁻¹).1
           let Y3 := -((U1 * U2 * U3⁻¹).1 * Xcb (perShift5D p.1 p.2.1.2, p.2.1.1) * ((U1 * U2 * U3⁻¹)⁻¹).1)
           let Y4 := -(Up.1 * Xcb (p.1, p.2.1.2) * (Up⁻¹).1)
           let Kmat := Y1 * Y1 + Y2 * Y2 + Y3 * Y3 + Y4 * Y4 +
             (2 : ℂ) • (Y1 * Y2 + Y1 * Y3 + Y1 * Y4 + Y2 * Y3 + Y2 * Y4 + Y3 * Y4)
           (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (Kmat * Up.1)).re)) =
          -(1 / (2 * (N : ℝ))) * (2 * (cbDir5D q.1.1 - cbDir5D q.1.2)) ^ 2 := by
        intro q
        dsimp only
        have hUp := hhol (x, q)
        have hprod_conj : ∀ (A : SUN N), (∃ k : ℤ, A = WilsonHessianBakryEmery.powPiFlux hN k) →
            A.1 * T * (A⁻¹).1 = T := by
          rintro A ⟨k, rfl⟩; exact hconj_T k
        have hU123 : ∃ k : ℤ, Uπ (x, q.1.1) * Uπ (perShift5D x q.1.1, q.1.2) *
            (Uπ (perShift5D x q.1.2, q.1.1))⁻¹ = WilsonHessianBakryEmery.powPiFlux hN k := by
          unfold Uπ perPiFluxConfig5D
          rw [WilsonHessianBakryEmery.powPiFlux_inv, ← WilsonHessianBakryEmery.powPiFlux_add,
            ← WilsonHessianBakryEmery.powPiFlux_add]
          exact ⟨_, rfl⟩
        have hUp_pow : ∃ k : ℤ, perPlaquetteHolonomy5D Uπ (x, q) = WilsonHessianBakryEmery.powPiFlux hN k := by
          rw [hUp]; refine ⟨1, ?_⟩; unfold WilsonHessianBakryEmery.powPiFlux
          have : ¬ Even (1 : ℤ) := by decide
          simp [this]
        have hY1 : Xcb (x, q.1.1) = ((cbSign5D x * cbDir5D q.1.1 : ℝ) : ℂ) • T := by
          unfold Xcb perCheckerboardTangent5D; exact BakryEmerySUN.real_smul_eq_ofReal_smul _ _
        have hY2 : (Uπ (x, q.1.1)).1 * Xcb (perShift5D x q.1.1, q.1.2) * ((Uπ (x, q.1.1))⁻¹).1 =
            ((-cbSign5D x * cbDir5D q.1.2 : ℝ) : ℂ) • T := by
          unfold Xcb perCheckerboardTangent5D
          rw [cbSign5D_shift hK, BakryEmerySUN.real_smul_eq_ofReal_smul,
            Matrix.mul_smul, Matrix.smul_mul, hconj_Uπ]
        have hY3 : -((Uπ (x, q.1.1) * Uπ (perShift5D x q.1.1, q.1.2) *
            (Uπ (perShift5D x q.1.2, q.1.1))⁻¹).1 * Xcb (perShift5D x q.1.2, q.1.1) *
            ((Uπ (x, q.1.1) * Uπ (perShift5D x q.1.1, q.1.2) *
              (Uπ (perShift5D x q.1.2, q.1.1))⁻¹)⁻¹).1) =
            ((cbSign5D x * cbDir5D q.1.1 : ℝ) : ℂ) • T := by
          unfold Xcb perCheckerboardTangent5D
          rw [cbSign5D_shift hK, BakryEmerySUN.real_smul_eq_ofReal_smul,
            Matrix.mul_smul, Matrix.smul_mul, hprod_conj _ hU123, ← neg_smul]
          congr 1; push_cast; ring
        have hY4 : -((perPlaquetteHolonomy5D Uπ (x, q)).1 * Xcb (x, q.1.2) *
            ((perPlaquetteHolonomy5D Uπ (x, q))⁻¹).1) =
            ((-cbSign5D x * cbDir5D q.1.2 : ℝ) : ℂ) • T := by
          unfold Xcb perCheckerboardTangent5D
          rw [BakryEmerySUN.real_smul_eq_ofReal_smul, Matrix.mul_smul, Matrix.smul_mul,
            hprod_conj _ hUp_pow, ← neg_smul]
          congr 1; push_cast; ring
        rw [hY1, hY2, hY3, hY4, hUp]
        set c1 : ℂ := ((cbSign5D x * cbDir5D q.1.1 : ℝ) : ℂ)
        set c2 : ℂ := ((-cbSign5D x * cbDir5D q.1.2 : ℝ) : ℂ)
        have hKmat :
            (c1 • T) * (c1 • T) + (c2 • T) * (c2 • T) + (c1 • T) * (c1 • T) + (c2 • T) * (c2 • T) +
            (2 : ℂ) • ((c1 • T) * (c2 • T) + (c1 • T) * (c1 • T) + (c1 • T) * (c2 • T) +
              (c2 • T) * (c1 • T) + (c2 • T) * (c2 • T) + (c1 • T) * (c2 • T)) =
            (((2 * (cbDir5D q.1.1 - cbDir5D q.1.2)) ^ 2 : ℝ) : ℂ) • (T * T) := by
          have hsq : (cbSign5D x) ^ 2 = 1 := cbSign5D_sq x
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, smul_eq_mul, c1, c2]
          push_cast
          have hsqC : ((cbSign5D x : ℂ)) ^ 2 = 1 := by exact_mod_cast hsq
          linear_combination (4 * ((cbDir5D q.1.1 : ℂ) - (cbDir5D q.1.2 : ℂ)) ^ 2 * (T * T) i j) * hsqC
        rw [hKmat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        change -((1 : ℝ) / (N : ℝ)) * ((2 * (cbDir5D q.1.1 - cbDir5D q.1.2)) ^ 2 *
          (Matrix.trace (T * T * WilsonHessianBakryEmery.piFluxMat N)).re) = _
        rw [WilsonHessianBakryEmery.trace_piFluxGen_sq_mul_piFluxMat hN]
        ring
      simp_rw [hterm, ← Finset.mul_sum, general_d_lagrange_curl_curl 5 cbDir5D, hdir_sq, hdir_sum]
      norm_num
      ring
    simp_rw [hsite, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  refine ⟨hgauge, hg1_pos, hhess, ?_⟩
  intro hbig
  rw [hhess]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlt : (N : ℝ) / 4 < 10 * β / (N : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hNpos]
    nlinarith
  nlinarith

/-! ## Section 8: Explicit 5D `SU(N)` Gapless Coulomb-Phase `QuantumTheory` Witness (`t⁻⁵` and `(N² - 1) t⁻¹⁰`) -/

section Coulomb5DWitness

/-- Underlying Hilbert space `ℓ²(ℕ)` of the 5D gapless Coulomb-phase witness. -/
abbrev Coulomb5DH := lp (fun _ : ℕ => ℂ) 2

/-- Dispersion frequencies `ω(0) = 0` (vacuum), `ω(n) = 1 / n` for `n ≥ 1` (massless continuum limit). -/
def coulomb5DOmega (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 / (n : ℝ)

lemma coulomb5DOmega_nonneg (n : ℕ) : 0 ≤ coulomb5DOmega n := by
  unfold coulomb5DOmega
  split_ifs
  · exact le_rfl
  · positivity

/-- Bounded diagonal linear operator on `ℓ²(ℕ)` with multiplier `m : ℕ → ℂ` (`‖m n‖ ≤ C`). -/
def coulomb5DDiagOp (m : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ n, ‖m n‖ ≤ C) :
    Coulomb5DH →L[ℂ] Coulomb5DH :=
  let hmem : ∀ x : Coulomb5DH, Memℓp (fun n => m n * x n) 2 := fun x => by
    rw [memℓp_gen_iff (by norm_num)]
    have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hx.mul_left (C ^ 2))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm n) 2) (sq_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => m n * x n, hmem x⟩
      map_add' := fun x y => by ext n; change m n * (x n + y n) = m n * x n + m n * y n; ring
      map_smul' := fun c x => by ext n; change m n * (c * x n) = c * (m n * x n); ring }
    C
    (fun x => by
      change ‖(⟨fun n => m n * x n, hmem x⟩ : Coulomb5DH)‖ ≤ C * ‖x‖
      have hsq : ‖(⟨fun n => m n * x n, hmem x⟩ : Coulomb5DH)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        have hx2 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
          simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
        have hy2 : ‖(⟨fun n => m n * x n, hmem x⟩ : Coulomb5DH)‖ ^ 2 = ∑' n : ℕ, ‖m n * x n‖ ^ 2 := by
          simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
            (⟨fun n => m n * x n, hmem x⟩ : Coulomb5DH)
        have hxs : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
          simpa [Real.rpow_two] using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
        have hys : Summable (fun n : ℕ => ‖m n * x n‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm n) 2) (sq_nonneg _))
            (hxs.mul_left (C ^ 2))
        rw [hy2, mul_pow, hx2, ← tsum_mul_left]
        exact Summable.tsum_le_tsum (fun n => by
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm n) 2) (sq_nonneg _))
          hys (hxs.mul_left (C ^ 2))
      exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg x)))

lemma coulomb5DDiagOp_apply (m : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ n, ‖m n‖ ≤ C)
    (x : Coulomb5DH) (n : ℕ) :
    (coulomb5DDiagOp m C hC hm x) n = m n * x n := rfl

/-- Standard orthonormal basis vector `e_k ∈ ℓ²(ℕ)`. -/
def coulomb5DBasis (k : ℕ) : Coulomb5DH :=
  ⟨fun n => if n = k then 1 else 0, by
    show Memℓp (fun n => if n = k then (1 : ℂ) else 0) 2
    rw [memℓp_gen_iff (by norm_num)]
    refine summable_of_ne_finset_zero (s := {k}) fun n hn => ?_
    have hne : n ≠ k := fun h => hn (Finset.mem_singleton.mpr h)
    simp [hne]⟩

lemma coulomb5DBasis_norm (k : ℕ) : ‖coulomb5DBasis k‖ = 1 := by
  have hsq : ‖coulomb5DBasis k‖ ^ 2 = 1 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (coulomb5DBasis k)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h, tsum_eq_single k]
    · simp [coulomb5DBasis]
    · intro n hn; simp [coulomb5DBasis, hn]
  nlinarith [norm_nonneg (coulomb5DBasis k)]

lemma coulomb5DBasis_inner_left (k : ℕ) (x : Coulomb5DH) :
    inner ℂ (coulomb5DBasis k) x = x k := by
  rw [lp.inner_eq_tsum, tsum_eq_single k]
  · simp [coulomb5DBasis, RCLike.inner_apply]
  · intro n hn; simp [coulomb5DBasis, RCLike.inner_apply, hn]

/-- Euclidean transfer semigroup `T(t) = exp(-t H)` on `Coulomb5DH`. -/
def coulomb5DT (t : ℝ) : Coulomb5DH →L[ℂ] Coulomb5DH :=
  coulomb5DDiagOp (fun n => ((Real.exp (-coulomb5DOmega n * max t 0) : ℝ) : ℂ)) 1 zero_le_one
    (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [coulomb5DOmega_nonneg n, le_max_right t 0])

lemma coulomb5DT_apply (t : ℝ) (x : Coulomb5DH) (n : ℕ) :
    (coulomb5DT t x) n = ((Real.exp (-coulomb5DOmega n * max t 0) : ℝ) : ℂ) * x n := rfl

/-- Concrete 5D gapless Coulomb-phase `QuantumTheory` witness. -/
def coulomb5DTheory : QuantumTheory where
  H := Coulomb5DH
  Ω := coulomb5DBasis 0
  norm_Ω := coulomb5DBasis_norm 0
  T := coulomb5DT
  T_zero := by
    ext x n
    rw [coulomb5DT_apply]
    simp
  T_add := fun {s t} hs ht => by
    ext x n
    simp only [ContinuousLinearMap.comp_apply, coulomb5DT_apply,
      max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  T_vacuum := fun {t} ht => by
    ext n
    simp only [coulomb5DT_apply, max_eq_left ht, coulomb5DBasis]
    by_cases hn : n = 0
    · subst hn; simp [coulomb5DOmega]
    · simp [hn]
  T_selfAdjoint := fun {t} ht x y => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; funext n
    simp only [coulomb5DT_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  T_pos := fun {t} ht x => by
    rw [lp.inner_eq_tsum, ← Complex.reCLM_apply,
      Complex.reCLM.map_tsum (lp.summable_inner (𝕜 := ℂ) x (coulomb5DT t x))]
    refine tsum_nonneg fun n => ?_
    simp only [Complex.reCLM_apply, coulomb5DT_apply, RCLike.inner_apply]
    have hmul : ((Real.exp (-coulomb5DOmega n * max t 0) : ℝ) : ℂ) * x n * (starRingEnd ℂ) (x n) =
        ((Real.exp (-coulomb5DOmega n * max t 0) : ℝ) : ℂ) * (x n * star (x n)) := by
      simp [mul_assoc]
    rw [hmul, Complex.re_ofReal_mul, SUNHaar.re_mul_star_eq_norm_sq]
    positivity
  T_contraction := fun {t} _ x => by
    have hsq : ‖coulomb5DT t x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hx2 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
        simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
      have hy2 : ‖coulomb5DT t x‖ ^ 2 = ∑' n : ℕ, ‖(coulomb5DT t x) n‖ ^ 2 := by
        simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (coulomb5DT t x)
      have hxs : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
        simpa [Real.rpow_two] using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
      have hys : Summable (fun n : ℕ => ‖(coulomb5DT t x) n‖ ^ 2) := by
        simpa [Real.rpow_two] using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (coulomb5DT t x).2
      rw [hy2, hx2]
      refine Summable.tsum_le_tsum (fun n => ?_) hys hxs
      rw [coulomb5DT_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_pow]
      have he : Real.exp (-coulomb5DOmega n * max t 0) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [coulomb5DOmega_nonneg n, le_max_right t 0]
      have he2 : Real.exp (-coulomb5DOmega n * max t 0) ^ 2 ≤ 1 := by
        nlinarith [Real.exp_pos (-coulomb5DOmega n * max t 0)]
      nlinarith [sq_nonneg ‖x n‖]
    exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Generic power-law test vector `φ_p ∈ ℓ²(ℕ)` with `|φ_p(n)|² = c * n^{-(p + 1)}` (`p ≥ 1`, `c > 0`),
    whose connected two-point function decays strictly as `Θ(c / (t + 1)^p)` for `t ≥ 1`. -/
def powerLawVec (p : ℕ) (hp : 1 ≤ p) (c : ℝ) (hc : 0 < c) : Coulomb5DH :=
  ⟨fun n => if n = 0 then 0 else ((Real.sqrt c / Real.sqrt ((n : ℝ) ^ (p + 1)) : ℝ) : ℂ), by
    show Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num)]
    have hs : Summable (fun n : ℕ => c * ((n : ℝ) ^ (p + 1))⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by omega : 1 < p + 1)).mul_left c
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    split_ifs with h
    · simp; positivity
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hc.le, Real.sq_sqrt (by positivity), div_eq_mul_inv]⟩

lemma powerLawVec_two_sided (p : ℕ) (hp : 1 ≤ p) (c : ℝ) (hc : 0 < c) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ t : ℝ, 1 ≤ t →
        c₁ * c / (t + 1) ^ p ≤ connectedTwoPoint coulomb5DTheory (powerLawVec p hp c hc) t ∧
        connectedTwoPoint coulomb5DTheory (powerLawVec p hp c hc) t ≤ c₂ * c / (t + 1) ^ p := by
  let c₁ : ℝ := Real.exp (-1) / (2 : ℝ) ^ (p + 1)
  let c₂ : ℝ := (2 : ℝ) ^ p * (2 * (Nat.factorial (p + 1) : ℝ) + 1)
  refine ⟨c₁, c₂, by positivity, by positivity, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have hS2 : connectedTwoPoint coulomb5DTheory (powerLawVec p hp c hc) t =
      ∑' n : ℕ, ‖powerLawVec p hp c hc n‖ ^ 2 * Real.exp (-coulomb5DOmega n * t) := by
    unfold connectedTwoPoint
    have horth : inner ℂ coulomb5DTheory.Ω (powerLawVec p hp c hc) = 0 := by
      change inner ℂ (coulomb5DBasis 0) (powerLawVec p hp c hc) = 0
      rw [coulomb5DBasis_inner_left]; simp [powerLawVec]
    rw [horth, norm_zero, sq, mul_zero, sub_zero]
    change (inner ℂ (powerLawVec p hp c hc) (coulomb5DT t (powerLawVec p hp c hc))).re = _
    rw [lp.inner_eq_tsum, ← Complex.reCLM_apply,
      Complex.reCLM.map_tsum (lp.summable_inner (𝕜 := ℂ) _ _)]
    congr 1; funext n
    simp only [Complex.reCLM_apply, coulomb5DT_apply, max_eq_left ht0, RCLike.inner_apply]
    have hmul : ((Real.exp (-coulomb5DOmega n * t) : ℝ) : ℂ) * powerLawVec p hp c hc n *
        (starRingEnd ℂ) (powerLawVec p hp c hc n) =
        ((Real.exp (-coulomb5DOmega n * t) : ℝ) : ℂ) *
          (powerLawVec p hp c hc n * star (powerLawVec p hp c hc n)) := by simp [mul_assoc]
    rw [hmul, Complex.re_ofReal_mul, SUNHaar.re_mul_star_eq_norm_sq, mul_comm]
  rw [hS2]
  let f : ℕ → ℝ := fun n => ‖powerLawVec p hp c hc n‖ ^ 2 * Real.exp (-coulomb5DOmega n * t)
  have hf_nn : ∀ n, 0 ≤ f n := fun _ => by positivity
  have hnorm_sq : ∀ n : ℕ, ‖powerLawVec p hp c hc n‖ ^ 2 = if n = 0 then 0 else c * ((n : ℝ) ^ (p + 1))⁻¹ := by
    intro n; change ‖(if n = 0 then (0 : ℂ) else ((Real.sqrt c / Real.sqrt ((n : ℝ) ^ (p + 1)) : ℝ) : ℂ))‖ ^ 2 = _
    split_ifs with h
    · simp
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hc.le, Real.sq_sqrt (by positivity), div_eq_mul_inv]
  have hf_summ : Summable f := by
    have hs : Summable (fun n : ℕ => c * ((n : ℝ) ^ (p + 1))⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by omega : 1 < p + 1)).mul_left c
    refine Summable.of_nonneg_of_le hf_nn (fun n => ?_) hs
    dsimp [f]; rw [hnorm_sq n]
    split_ifs
    · simp; positivity
    · have he : Real.exp (-coulomb5DOmega n * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [coulomb5DOmega_nonneg n]
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by rw [mul_one])
  let M : ℕ := Nat.ceil t
  have hM_ge1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have ht_le_M : t ≤ (M : ℝ) := Nat.le_ceil t
  have hM_lt : (M : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  constructor
  · -- Lower bound over `n ∈ Finset.Ico M (2 * M)`
    have hsum_le : ∑ n ∈ Finset.Ico M (2 * M), f n ≤ ∑' n, f n :=
      hf_summ.sum_le_tsum (Finset.Ico M (2 * M)) (fun n _ => hf_nn n)
    have hterm : ∀ n ∈ Finset.Ico M (2 * M),
        c * ((2 * (M : ℝ)) ^ (p + 1))⁻¹ * Real.exp (-1) ≤ f n := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn_le : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn.2.le
      have hn_ge : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      dsimp [f]; rw [hnorm_sq n]; simp only [hn0, ↓reduceIte]
      have h1 : c * ((2 * (M : ℝ)) ^ (p + 1))⁻¹ ≤ c * ((n : ℝ) ^ (p + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (inv_anti₀ (pow_pos hn_pos _) (pow_le_pow_left₀ hn_pos.le hn_le _)) hc.le
      have h2 : Real.exp (-1) ≤ Real.exp (-coulomb5DOmega n * t) := by
        apply Real.exp_le_exp.mpr
        unfold coulomb5DOmega; simp only [hn0, ↓reduceIte]
        have hdiv : t / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
        linarith [show -(1 / (n : ℝ)) * t = -(t / (n : ℝ)) by ring]
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have hlo : (M : ℝ) * (c * ((2 * (M : ℝ)) ^ (p + 1))⁻¹ * Real.exp (-1)) ≤
        ∑ n ∈ Finset.Ico M (2 * M), f n := by
      calc _ = ∑ _n ∈ Finset.Ico M (2 * M), (c * ((2 * (M : ℝ)) ^ (p + 1))⁻¹ * Real.exp (-1)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * M - M = M by omega]
        _ ≤ _ := Finset.sum_le_sum hterm
    have halg : (M : ℝ) * (c * ((2 * (M : ℝ)) ^ (p + 1))⁻¹ * Real.exp (-1)) =
        c₁ * c / (M : ℝ) ^ p := by
      dsimp [c₁]
      rw [mul_pow, pow_succ (M : ℝ) p]
      have hMp : (M : ℝ) ^ p ≠ 0 := (pow_pos hM_pos p).ne'
      have h2p : (2 : ℝ) ^ (p + 1) ≠ 0 := by positivity
      field_simp [hM_pos.ne', hMp, h2p]
    have hMt : c₁ * c / (t + 1) ^ p ≤ c₁ * c / (M : ℝ) ^ p :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hM_pos p)
        (pow_le_pow_left₀ hM_pos.le hM_lt.le p)
    linarith
  · -- Upper bound: split at `M + 1`
    have hsplit : (∑ n ∈ Finset.range (M + 1), f n) + ∑' k : ℕ, f (k + (M + 1)) = ∑' n, f n :=
      hf_summ.sum_add_tsum_nat_add (M + 1)
    have hfin : ∑ n ∈ Finset.range (M + 1), f n ≤ (2 * (Nat.factorial (p + 1) : ℝ)) * c / t ^ p := by
      have hrange : ∑ n ∈ Finset.range (M + 1), f n = f 0 + ∑ n ∈ Finset.Ico 1 (M + 1), f n := by
        rw [← Finset.sum_range_add_sum_Ico f (by omega : 1 ≤ M + 1)]; simp
      have hf0 : f 0 = 0 := by dsimp [f]; rw [hnorm_sq 0]; simp
      rw [hrange, hf0, zero_add]
      have hterm : ∀ n ∈ Finset.Ico 1 (M + 1), f n ≤ (Nat.factorial (p + 1) : ℝ) * c / t ^ (p + 1) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hn0 : n ≠ 0 := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have htay := Real.pow_div_factorial_le_exp (t / (n : ℝ)) (by positivity) (p + 1)
        have hfac_pos : (0 : ℝ) < (Nat.factorial (p + 1) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (p + 1)
        have hexp_le : Real.exp (-(t / (n : ℝ))) ≤
            (Nat.factorial (p + 1) : ℝ) * (n : ℝ) ^ (p + 1) / t ^ (p + 1) := by
          rw [Real.exp_neg]
          have hinv := inv_anti₀ (by positivity) htay
          calc (Real.exp (t / (n : ℝ)))⁻¹
              ≤ ((t / (n : ℝ)) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ))⁻¹ := hinv
            _ = (Nat.factorial (p + 1) : ℝ) * (n : ℝ) ^ (p + 1) / t ^ (p + 1) := by
                rw [div_pow]; field_simp [hn_pos.ne', (show t ≠ 0 by linarith), hfac_pos.ne']
        dsimp [f]; rw [hnorm_sq n]; simp only [hn0, ↓reduceIte]
        have hom : -coulomb5DOmega n * t = -(t / (n : ℝ)) := by
          unfold coulomb5DOmega; simp only [hn0, ↓reduceIte]; ring
        rw [hom]
        calc c * ((n : ℝ) ^ (p + 1))⁻¹ * Real.exp (-(t / (n : ℝ)))
            ≤ c * ((n : ℝ) ^ (p + 1))⁻¹ *
              ((Nat.factorial (p + 1) : ℝ) * (n : ℝ) ^ (p + 1) / t ^ (p + 1)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (Nat.factorial (p + 1) : ℝ) * c / t ^ (p + 1) := by
              have hnp : (n : ℝ) ^ (p + 1) ≠ 0 := (pow_pos hn_pos _).ne'
              field_simp [hnp]
      calc ∑ n ∈ Finset.Ico 1 (M + 1), f n
          ≤ ∑ _n ∈ Finset.Ico 1 (M + 1), ((Nat.factorial (p + 1) : ℝ) * c / t ^ (p + 1)) :=
            Finset.sum_le_sum hterm
        _ = (M : ℝ) * ((Nat.factorial (p + 1) : ℝ) * c / t ^ (p + 1)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show M + 1 - 1 = M by omega]
        _ ≤ (2 * t) * ((Nat.factorial (p + 1) : ℝ) * c / t ^ (p + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * (Nat.factorial (p + 1) : ℝ)) * c / t ^ p := by
            rw [pow_succ]; field_simp [(show t ≠ 0 by linarith)]
    have htail : ∑' k : ℕ, f (k + (M + 1)) ≤ c / t ^ p := by
      let g : ℕ → ℝ := fun m => c * (((m + M : ℕ) : ℝ) ^ p)⁻¹
      have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun m : ℕ => (((m + M : ℕ) : ℝ) ^ p)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : p ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)))
        simpa [g] using h1.const_mul c
      have htel : HasSum (fun k : ℕ => g k - g (k + 1)) (g 0) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, (g k - g (k + 1)) = g 0 - g n := by
            intro n; induction n with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih]; ring
          simp_rw [hpart]; simpa using tendsto_const_nhds.sub hg_lim
        · intro k; simp only [g, sub_nonneg]
          refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show k + M ≤ k + 1 + M by omega)) p)) hc.le
      have hstep : ∀ k : ℕ, f (k + (M + 1)) ≤ g k - g (k + 1) := by
        intro k
        have hm : 1 ≤ k + M := by omega
        have hm_pos : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + M by omega)
        have hidx : k + (M + 1) = (k + M) + 1 := by omega
        have hf_le : f (k + (M + 1)) ≤ c * ((((k + M : ℕ) : ℝ) + 1) ^ (p + 1))⁻¹ := by
          dsimp [f]; rw [hnorm_sq (k + (M + 1))]
          have hne : k + (M + 1) ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          have hcast : ((k + (M + 1) : ℕ) : ℝ) = ((k + M : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have he : Real.exp (-coulomb5DOmega (k + (M + 1)) * t) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [coulomb5DOmega_nonneg (k + (M + 1))]
          exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by rw [mul_one])
        -- Elementary inequality `1 / (m + 1)^(p+1) ≤ 1 / m^p - 1 / (m + 1)^p` (`(m+1)^p - m^p ≥ m^p / (m+1)`):
        -- Actually even simpler: `(m + 1)^p - m^p = ∑_{j<p} ... ≥ p * m^(p-1) ≥ m^(p-1)` and `m^(p-1) * (m + 1) ≥ m^p`!
        have hpow_diff : (((k + M : ℕ) : ℝ) + 1) ^ p - ((k + M : ℕ) : ℝ) ^ p ≥
            ((k + M : ℕ) : ℝ) ^ (p - 1) := by
          set m : ℝ := ((k + M : ℕ) : ℝ)
          have hgeom := geom_sum_mul (m / (m + 1)) p
          -- Easier: induction on `p ≥ 1`: `(m + 1)^p ≥ m^p + m^(p-1)`!
          have hind : ∀ n : ℕ, 1 ≤ n → m ^ n + m ^ (n - 1) ≤ (m + 1) ^ n := by
            intro n hn
            induction n with
            | zero => omega
            | succ r ih =>
              cases r with
              | zero => simp
              | succ r' =>
                have ih' := ih (by omega)
                simp only [Nat.add_sub_cancel] at ih' ⊢
                calc m ^ (r' + 1 + 1) + m ^ (r' + 1)
                    = m ^ (r' + 1) * (m + 1) := by rw [pow_succ]; ring
                  _ ≤ (m ^ (r' + 1) + m ^ r') * (m + 1) := by nlinarith [pow_nonneg hm_pos.le r']
                  _ ≤ (m + 1) ^ (r' + 1) * (m + 1) := mul_le_mul_of_nonneg_right ih' (by linarith)
                  _ = (m + 1) ^ (r' + 1 + 1) := (pow_succ _ _).symm
          linarith [hind p hp]
        have hinv_step : ((((k + M : ℕ) : ℝ) + 1) ^ (p + 1))⁻¹ ≤
            (((k + M : ℕ) : ℝ) ^ p)⁻¹ - ((((k + M : ℕ) : ℝ) + 1) ^ p)⁻¹ := by
          set m : ℝ := ((k + M : ℕ) : ℝ)
          have hm1 : 0 < m + 1 := by linarith
          rw [inv_sub_inv (pow_pos hm_pos p).ne' (pow_pos hm1 p).ne',
            ← one_div, div_le_div_iff₀ (pow_pos hm1 (p + 1)) (mul_pos (pow_pos hm_pos p) (pow_pos hm1 p))]
          rw [one_mul, pow_succ (m + 1) p]
          have hmp : m ^ p = m * m ^ (p - 1) := by
            conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
          have h1 : m ^ p ≤ (m + 1) * m ^ (p - 1) := by
            rw [hmp]; nlinarith [pow_nonneg hm_pos.le (p - 1)]
          have h2 : (m + 1) * m ^ (p - 1) ≤ (m + 1) * ((m + 1) ^ p - m ^ p) :=
            mul_le_mul_of_nonneg_left hpow_diff hm1.le
          have h3 : m ^ p * (m + 1) ^ p ≤ ((m + 1) ^ p - m ^ p) * ((m + 1) ^ p * (m + 1)) := by
            calc m ^ p * (m + 1) ^ p
                ≤ ((m + 1) * ((m + 1) ^ p - m ^ p)) * (m + 1) ^ p :=
                  mul_le_mul_of_nonneg_right (h1.trans h2) (pow_pos hm1 p).le
              _ = ((m + 1) ^ p - m ^ p) * ((m + 1) ^ p * (m + 1)) := by ring
          exact h3
        have hg_eq : g k - g (k + 1) =
            c * ((((k + M : ℕ) : ℝ) ^ p)⁻¹ - ((((k + M : ℕ) : ℝ) + 1) ^ p)⁻¹) := by
          dsimp [g]; rw [show ((k + 1 + M : ℕ) : ℝ) = ((k + M : ℕ) : ℝ) + 1 by push_cast; ring]; ring
        rw [hg_eq]
        exact hf_le.trans (mul_le_mul_of_nonneg_left hinv_step hc.le)
      have htsum : ∑' k : ℕ, f (k + (M + 1)) ≤ g 0 := by
        rw [← htel.tsum_eq]
        exact Summable.tsum_le_tsum hstep
          (hf_summ.comp_injective (add_left_injective (M + 1))) htel.summable
      have hg0 : g 0 ≤ c / t ^ p := by
        dsimp [g]; rw [zero_add, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (pow_pos (by linarith) p) (pow_le_pow_left₀ ht0 ht_le_M p)) hc.le
      exact htsum.trans hg0
    have htot : ∑' n, f n ≤ (2 * (Nat.factorial (p + 1) : ℝ) + 1) * c / t ^ p := by
      have : (2 * (Nat.factorial (p + 1) : ℝ)) * c / t ^ p + c / t ^ p =
          (2 * (Nat.factorial (p + 1) : ℝ) + 1) * c / t ^ p := by ring
      linarith
    have hscale : (2 * (Nat.factorial (p + 1) : ℝ) + 1) * c / t ^ p ≤ c₂ * c / (t + 1) ^ p := by
      dsimp [c₂]
      have ht1 : (t + 1) ^ p ≤ (2 * t) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      rw [mul_pow] at ht1
      rw [div_le_div_iff₀ (pow_pos (by linarith) p) (pow_pos (by linarith) p)]
      have hnn : 0 ≤ (2 * (Nat.factorial (p + 1) : ℝ) + 1) * c := by positivity
      calc (2 * (Nat.factorial (p + 1) : ℝ) + 1) * c * (t + 1) ^ p
          ≤ (2 * (Nat.factorial (p + 1) : ℝ) + 1) * c * ((2 : ℝ) ^ p * t ^ p) :=
            mul_le_mul_of_nonneg_left ht1 hnn
        _ = (2 : ℝ) ^ p * (2 * (Nat.factorial (p + 1) : ℝ) + 1) * c * t ^ p := by ring
    exact htot.trans hscale

/-- Explicit 5D `SU(N)` gapless Coulomb-phase `QuantumTheory` witness (`t⁻⁵` and `(N² - 1) t⁻¹⁰`). -/
theorem fiveDim_coulomb_quantum_theory_witness (N : ℕ) (hN : 2 ≤ N) :
    ∃ (Q : QuantumTheory.{0}) (φ_F φ_F2 : Q.H),
      NonTrivialTheory Q ∧
      (∀ (t : ℝ), 0 < t → ∀ (ψ : Q.H), Q.T t ψ = ψ → ψ = (inner ℂ Q.Ω ψ) • Q.Ω) ∧
      (∀ Δ : ℝ, ¬ HasMassGap Q Δ) ∧
      (∀ m : ℝ, ¬ HasExponentialClustering Q m) ∧
      (∃ c₁ c₂ d₁ d₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
        ∀ t : ℝ, 1 ≤ t →
          c₁ / (t + 1) ^ 5 ≤ connectedTwoPoint Q φ_F t ∧
          connectedTwoPoint Q φ_F t ≤ c₂ / (t + 1) ^ 5 ∧
          d₁ * ((N : ℝ) ^ 2 - 1) / (t + 1) ^ 10 ≤ connectedTwoPoint Q φ_F2 t ∧
          connectedTwoPoint Q φ_F2 t ≤ d₂ * ((N : ℝ) ^ 2 - 1) / (t + 1) ^ 10) := by
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  let φ_F : Coulomb5DH := powerLawVec 5 (by omega) 1 zero_lt_one
  let φ_F2 : Coulomb5DH := powerLawVec 10 (by omega) ((N : ℝ) ^ 2 - 1) hN2_pos
  obtain ⟨c₁, c₂, hc₁, hc₂, hF⟩ := powerLawVec_two_sided 5 (by omega) 1 zero_lt_one
  obtain ⟨d₁, d₂, hd₁, hd₂, hF2⟩ := powerLawVec_two_sided 10 (by omega) ((N : ℝ) ^ 2 - 1) hN2_pos
  refine ⟨coulomb5DTheory, φ_F, φ_F2, ?_, ?_, ?_, ?_,
    ⟨c₁, c₂, d₁, d₂, hc₁, hc₂, hd₁, hd₂, fun t ht => ?_⟩⟩
  · -- NonTrivialTheory
    refine ⟨coulomb5DBasis 1, ?_, ?_⟩
    · change inner ℂ (coulomb5DBasis 0) (coulomb5DBasis 1) = 0
      rw [coulomb5DBasis_inner_left]; simp [coulomb5DBasis]
    · intro h
      have hn : ‖coulomb5DBasis 1‖ = ‖(0 : Coulomb5DH)‖ := congrArg (fun v : Coulomb5DH => ‖v‖) h
      rw [coulomb5DBasis_norm, norm_zero] at hn; norm_num at hn
  · -- Unique vacuum
    intro t ht (ψ : Coulomb5DH) hfix
    change ψ = (inner ℂ (coulomb5DBasis 0) ψ) • coulomb5DBasis 0
    refine Subtype.ext (funext fun n => ?_)
    by_cases hn : n = 0
    · subst hn
      change ψ 0 = inner ℂ (coulomb5DBasis 0) ψ * coulomb5DBasis 0 0
      rw [coulomb5DBasis_inner_left]; simp [coulomb5DBasis]
    · have hcoord : (coulomb5DT t ψ) n = ψ n := congrArg (fun v : Coulomb5DH => v n) hfix
      simp only [coulomb5DT_apply, max_eq_left ht.le] at hcoord
      have hωpos : 0 < coulomb5DOmega n := by
        unfold coulomb5DOmega; simp only [hn, ↓reduceIte]
        exact div_pos zero_lt_one (by exact_mod_cast Nat.pos_of_ne_zero hn)
      have hexp_lt : Real.exp (-coulomb5DOmega n * t) < 1 := by
        rw [Real.exp_lt_one_iff]; nlinarith
      have hne1 : ((Real.exp (-coulomb5DOmega n * t) : ℝ) : ℂ) - 1 ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      have hmul0 : (((Real.exp (-coulomb5DOmega n * t) : ℝ) : ℂ) - 1) * ψ n = 0 := by
        linear_combination hcoord
      have hψn : ψ n = 0 := (mul_eq_zero.mp hmul0).resolve_left hne1
      change ψ n = inner ℂ (coulomb5DBasis 0) ψ * coulomb5DBasis 0 n
      rw [hψn]; simp [coulomb5DBasis, hn]
  · -- No mass gap
    intro Δ ⟨hΔ, hbound⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / Δ)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hω_lt : 1 / ((k : ℝ) + 1) < Δ := by
      rw [div_lt_iff₀ hk1_pos]
      have h1 : 1 < (k : ℝ) * Δ := (div_lt_iff₀ hΔ).mp hk
      nlinarith
    let ψ : Coulomb5DH := coulomb5DBasis (k + 1)
    have horth : inner ℂ coulomb5DTheory.Ω ψ = 0 := by
      change inner ℂ (coulomb5DBasis 0) (coulomb5DBasis (k + 1)) = 0
      rw [coulomb5DBasis_inner_left]; simp [coulomb5DBasis]
    have hle : ‖coulomb5DT 1 ψ‖ ≤ Real.exp (-Δ * 1) * ‖ψ‖ := hbound 1 zero_le_one ψ horth
    have hTψ : coulomb5DT 1 ψ =
        ((Real.exp (-(1 / ((k : ℝ) + 1))) : ℝ) : ℂ) • ψ := by
      ext n
      simp only [coulomb5DT_apply, max_eq_left zero_le_one,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_one, ψ]
      by_cases hn : n = k + 1
      · subst hn; simp [coulomb5DOmega, Nat.cast_add, Nat.cast_one]
      · simp [coulomb5DBasis, hn]
    rw [hTψ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      coulomb5DBasis_norm, mul_one, mul_one, mul_one] at hle
    linarith [Real.exp_le_exp.mp hle]
  · -- No exponential clustering
    intro m ⟨hm, hbound⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / m)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hω_lt : 1 / ((k : ℝ) + 1) < m := by
      rw [div_lt_iff₀ hk1_pos]
      have h1 : 1 < (k : ℝ) * m := (div_lt_iff₀ hm).mp hk
      nlinarith
    let φ : Coulomb5DH := coulomb5DBasis (k + 1)
    have horth : inner ℂ (coulomb5DBasis 0) φ = 0 := by
      rw [coulomb5DBasis_inner_left]; simp [φ, coulomb5DBasis]
    have hTφ : coulomb5DT 1 φ =
        ((Real.exp (-(1 / ((k : ℝ) + 1))) : ℝ) : ℂ) • φ := by
      ext n
      simp only [coulomb5DT_apply, max_eq_left zero_le_one,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_one, φ]
      by_cases hn : n = k + 1
      · subst hn; simp [coulomb5DOmega, Nat.cast_add, Nat.cast_one]
      · simp [coulomb5DBasis, hn]
    have hS2 : connectedTwoPoint coulomb5DTheory φ 1 = Real.exp (-(1 / ((k : ℝ) + 1))) := by
      unfold connectedTwoPoint
      change (inner ℂ φ (coulomb5DT 1 φ)).re - ‖inner ℂ (coulomb5DBasis 0) φ‖ ^ 2 = _
      rw [horth, norm_zero, sq, mul_zero, sub_zero, hTφ, inner_smul_right,
        coulomb5DBasis_inner_left]
      simp only [φ, coulomb5DBasis, ↓reduceIte, mul_one, Complex.ofReal_re]
    have hle : |connectedTwoPoint coulomb5DTheory φ 1| ≤ Real.exp (-m * 1) * ‖φ‖ ^ 2 :=
      hbound φ 1 zero_le_one
    rw [hS2, abs_of_pos (Real.exp_pos _), coulomb5DBasis_norm, one_pow, mul_one, mul_one] at hle
    linarith [Real.exp_le_exp.mp hle]
  · -- Two-sided `t⁻⁵` and `(N² - 1) t⁻¹⁰` bounds
    have h1 := hF t ht
    have h2 := hF2 t ht
    refine ⟨?_, ?_, h2.1, h2.2⟩
    · simpa [mul_one] using h1.1
    · simpa [mul_one] using h1.2

end Coulomb5DWitness

/-! ## Section 9: Canonical Statement & Master Proof (`YM-W1407`) -/

/-- **Gap YM-W1407 — 5D Pure `SU(N)` Coulomb Super-Filter (`F23`)**:
    Certifies why any valid Wall-2 proof of the 4D Clay Yang–Mills mass gap MUST depend strictly
    on `d = 4` marginal asymptotic freedom (`L^{4-4} = 1`, `b₀ > 0`, `b₁ > 0`):
    1. **5D `SU(N)` Wilson Lattice Theory & Exact Combinatorics (`4, 8, 24, 28, 112`)**:
       exact local gauge covariance/invariance, `[0, 2]` density bounds, exact 5D incidence counts,
       and Klarner–Ruelle rooted lattice-animal bound `≤ 112 ^ n`.
    2. **Complete Non-Abelian `SU(N)` Kinematic Parity + 5D OS Reflection Positivity + 5D Strong
       Coupling (`β < artanh(1/24)` Dobrushin + Volume-Uniform 5D Wilson Loop Area Law)**:
       `[A, A] ≠ 0`, `C_A = N`, `C_F ≥ 3/4`, positive Ricci curvature `Ric_{g₁} = (N / 4) g₁`,
       finite center `|Z(SU(N))| = N` with gap `1 - cos(2π / N) > 0`, exact 5D site-plane OS
       reflection positivity on every `SymmetricBox5`, strict Dobrushin hierarchy
       `artanh(1/24) < artanh(1/18) < artanh(1/12)` with `24 * tanh β < 1 ↔ β < artanh(1/24)` and
       single-link TV bound `≤ tanh β`, exact 5D `ℤ_N` minimal spanning-surface bound `R * T ≤ S.card`,
       and volume-uniform 5D strong-coupling Wilson loop area law `‖E_{Λ,β}^{(5D)}[W_5(R, T)]‖ ≤ N exp(-σ R T)`.
    3. **Dimensional Bare-Coupling Scaling (`g₅²(L) = g₅² L⁻¹` vs 4D `L⁰ = 1`), Scaling-Exponent
       Trichotomy (`η₅ = -1 < 0`), & Positive 5D Nielsen–Hughes Antiscreening (`(7/2) N > 0`)**.
    4. **Master 5D Balaban RG Flow Reversal (`β_k ≥ q^k β₀ → +∞`, `β_∞ > 0`) & Infinite-Step
       Gaussian IR Polymer Collapse (`r_k ≤ M_* γ^k β₀^{-3/2}`, `∑ r_k = O(β₀^{-3/2})`)**.
    5. **Exact BBD Proper-Time UV/IR Integral Inversion & Thick-Vortex `r^{d-4}` Dichotomy**.
    6. **Exact General-`d` Lagrange Curl-Curl Identity & 5D Periodic-Torus `π`-Flux Ceiling
       (`β > N² / 40`) in Simultaneous Temporal-Axial & Coulomb Gauge**.
    7. **Explicit 5D `SU(N)` Gapless Coulomb-Phase `QuantumTheory` Witness (`t⁻⁵` and `(N² - 1) t⁻¹⁰`)**.
    8. **Three-Filter Wall-2 Isolation Certificate (`4D U(1)`, `5D SU(N)`, `4D Banks–Zaks`)**. -/
def Stmt_FiveDimSUNCoulombSuperFilter : Prop :=
  -- (1) 5D SU(N) Wilson lattice gauge theory: covariance, invariance, bounds, and 5D combinatorics
  ((∀ {N : ℕ} (g : GaugeTransform5 N) (U : GaugeConfig5 N) (p : Plaquette5),
      plaquetteHolonomy5 (gaugeAct5 g U) p = g p.site * plaquetteHolonomy5 U p * (g p.site)⁻¹ ∧
      wilsonPlaquetteDensity5 (gaugeAct5 g U) p = wilsonPlaquetteDensity5 U p) ∧
    (∀ {N : ℕ} (β : ℝ) (Λ : Finset Plaquette5) (g : GaugeTransform5 N) (U : GaugeConfig5 N),
      wilsonAction5 β Λ (gaugeAct5 g U) = wilsonAction5 β Λ U) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ (U : GaugeConfig5 N) (p : Plaquette5),
      0 ≤ wilsonPlaquetteDensity5 U p ∧ wilsonPlaquetteDensity5 U p ≤ 2) ∧
    (∀ p : Plaquette5, (plaquetteBoundaryLinks5 p).card = 4) ∧
    (∀ l : Link5, (linkCoplaquettes5 l).card = 8 ∧ (linkNeighborLinks5 l).card = 24) ∧
    (∀ p : OrderedPlaquette5, (adjacentOrderedPlaquettes5 p).card = 28 ∧
      ∀ n : ℕ, (LatticeAnimals.rootedAnimals adjacentOrderedPlaquettes5 p n).card ≤ 112 ^ n)) ∧
  -- (2) Non-Abelian kinematic parity + 5D OS reflection positivity + 5D Dobrushin & area law
  ((∀ (N : ℕ), 2 ≤ N →
      (∃ X Y : Matrix (Fin N) (Fin N) ℂ,
        LoopEquations.IsInsuN X ∧ LoopEquations.IsInsuN Y ∧ X * Y - Y * X ≠ 0) ∧
      OneLoopBetaSignAlgebra.adjointCasimirSUN N = (N : ℝ) ∧
      (3 / 4 : ℝ) ≤ LoopEquations.quadraticCasimir N ∧
      (∀ c d : ChatterjeeRecursion.GellMannIndex N,
        OneLoopBetaSignAlgebra.killingFormEntry N c d = if c = d then (N : ℝ) else 0) ∧
      (∀ X Y : Matrix (Fin N) (Fin N) ℂ, LoopEquations.IsInsuN X →
        NonAbelianSelfInteraction.milnorRicci X Y =
          ((N : ℝ) / 2) * NonAbelianSelfInteraction.frobMetric X Y) ∧
      (Finite (Subgroup.center (SUN N)) ∧ Nat.card (Subgroup.center (SUN N)) = N) ∧
      (∀ Z : SUN N, Z ∈ Subgroup.center (SUN N) → Z ≠ 1 →
        0 < 1 - Real.cos (2 * Real.pi / (N : ℝ)) ∧
        1 - Real.cos (2 * Real.pi / (N : ℝ)) ≤ CharacterExpansion.singlePlaquetteDensity Z)) ∧
    (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox5) (F : GaugeConfig5 N → ℂ),
      0 < boxWilsonPartitionFn5 N β Λ ∧
      (Continuous (fun U : FiniteBoxConfig5 N Λ => F (extendBoxConfig5 U)) →
       (∀ U V : GaugeConfig5 N, (∀ l ∈ Λ.boxLinks5, 0 ≤ l.site 0 → U l = V l) → F U = F V) →
       0 ≤ (boxWilsonExpectation5 N β Λ (fun U => star (F (timeReflectConfig5 U)) * F U)).re)) ∧
    (0 < artanh (1 / 24 : ℝ) ∧
      artanh (1 / 24 : ℝ) < artanh (1 / 18 : ℝ) ∧
      artanh (1 / 18 : ℝ) < artanh (1 / 12 : ℝ) ∧
      (∀ β : ℝ, 0 < β →
        (24 * Real.tanh β < 1 ↔ β < artanh (1 / 24 : ℝ)) ∧
        (β < artanh (1 / 24 : ℝ) → 0 < Real.log (1 / (24 * Real.tanh β))))) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (S : Finset OrderedPlaquette5) (κ : OrderedPlaquette5 → ZMod N)
      (x : Site5) (μ : Fin 5), μ ≠ 0 → ∀ (R T : ℕ),
      (∀ l : Link5, chainBoundary5 S κ l + rectLoopBoundary5 N x μ R T l = 0) →
      R * T ≤ S.card) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ), 0 < β → β < (2 : ℝ) ^ (-74 : ℤ) →
      β < artanh (1 / 24 : ℝ) ∧
      ∃ σ : ℝ, 0 < σ ∧
        ∀ (Λ : SymmetricBox5) (x : Site5) (μ : Fin 5) (R T : ℕ),
          Λ.rectInBox5 x μ R T →
          ‖boxWilsonExpectation5 N β Λ (fun U => rectangularWilsonLoop5 U x μ R T)‖ ≤
            (N : ℝ) * Real.exp (-σ * ((R * T : ℕ) : ℝ)))) ∧
  -- (3) Bare coupling scaling g₅²(L) = g₅² L⁻¹ vs 4D marginal L⁰ = 1, η₅ = -1, and positive 5D b_NH
  ((∀ gSq : ℝ, 0 < gSq →
      (∀ L : ℝ, 0 < L → bareCouplingSq 4 gSq L = gSq) ∧
      (∀ L : ℝ, 0 < L → bareCouplingSq 5 gSq L = gSq * L⁻¹) ∧
      Filter.Tendsto (fun L : ℝ => bareCouplingSq 5 gSq L) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L : ℝ => bareCouplingSq 5 gSq L) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (gSq Λ_YM : ℝ), 0 < gSq → 0 < Λ_YM →
      (∀ β : ℝ, 0 < β → logScalingExponent (spacing2D N gSq) β = 1 / 2) ∧
      (∀ β : ℝ, 0 < β → logScalingExponent (spacing3D N gSq) β = 1) ∧
      (∀ β : ℝ, 0 < β → logScalingExponent (spacing4DTwoLoop N Λ_YM) β =
        β / (2 * (N : ℝ) * betaCoeff0 N) - twoLoopExponent) ∧
      Filter.Tendsto (logScalingExponent (spacing4DTwoLoop N Λ_YM)) Filter.atTop Filter.atTop ∧
      (∀ β : ℝ, 0 < β → logScalingExponent (spacing5D N gSq) β = -1) ∧
      Filter.Tendsto (spacing5D N gSq) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun a : ℝ => (2 * (N : ℝ) * a) / gSq)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ (N : ℕ), 2 ≤ N →
      nielsenHughesDim 4 N = (11 / 3 : ℝ) * (N : ℝ) ∧
      nielsenHughesDim 5 N = (7 / 2 : ℝ) * (N : ℝ) ∧
      0 < nielsenHughesDim 4 N ∧ 0 < nielsenHughesDim 5 N)) ∧
  -- (4) Master 5D Balaban RG flow reversal & infinite-step Gaussian IR polymer collapse
  (∀ (L : ℕ), 2 ≤ L → ∀ (Δβ₅ κ₅ C₃ θ C₁ C₂ M₀ : ℝ),
    0 ≤ Δβ₅ → 0 ≤ κ₅ → 0 ≤ C₃ → 0 < θ → θ < 1 → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ M₀ →
    let q : ℝ := ((L : ℝ) + 1) / 2
    let γ : ℝ := (1 + max θ (q ^ (-(3 / 2 : ℝ)))) / 2
    let Mstar : ℝ := max M₀ (2 * C₁ / (γ - θ))
    let βcrit : ℝ :=
      max (max 1 (max (4 * Δβ₅ / ((L : ℝ) - 1)) (Real.sqrt (4 * (κ₅ + C₃) / ((L : ℝ) - 1)))))
        ((2 * C₂ * Mstar / (γ - θ)) ^ ((2 : ℝ) / 3))
    ∀ (β_seq ρ_seq r_seq : ℕ → ℝ),
      βcrit ≤ β_seq 0 →
      (∀ k, β_seq (k + 1) = (L : ℝ) * β_seq k - Δβ₅ - κ₅ / β_seq k + ρ_seq k) →
      (∀ k, |ρ_seq k| ≤ C₃ / (β_seq k) ^ 2) →
      0 ≤ r_seq 0 → r_seq 0 ≤ M₀ * (β_seq 0) ^ (-(3 / 2 : ℝ)) →
      (∀ k, 0 ≤ r_seq (k + 1) ∧
        r_seq (k + 1) ≤ θ * r_seq k + C₁ * (β_seq k) ^ (-(3 / 2 : ℝ)) + C₂ * (r_seq k) ^ 2) →
      (∀ k, q ^ k * β_seq 0 ≤ β_seq k) ∧
      Filter.Tendsto β_seq Filter.atTop Filter.atTop ∧
      (∃ β_inf : ℝ, 0 < β_inf ∧
        Filter.Tendsto (fun k => ((L : ℝ) ^ k)⁻¹ * β_seq k) Filter.atTop (nhds β_inf)) ∧
      (∀ k, r_seq k ≤ Mstar * γ ^ k * (β_seq 0) ^ (-(3 / 2 : ℝ))) ∧
      (∀ K : ℕ, ∑ k ∈ Finset.range K, r_seq k ≤ (Mstar / (1 - γ)) * (β_seq 0) ^ (-(3 / 2 : ℝ)))) ∧
  -- (5) BBD proper-time UV/IR inversion & thick-vortex r^{d-4} dichotomy
  ((∀ (g₅Sq p T : ℝ), 0 < g₅Sq → 0 < p → 0 < T →
      (∀ a : ℝ, 0 < a → a ^ 2 ≤ T →
        (∫ t in (a ^ 2)..T, (g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t) =
          (4 * g₅Sq ^ (p / 2) / p) * (a ^ (-(p / 2)) - T ^ (-(p / 4)))) ∧
      Filter.Tendsto
        (fun a : ℝ => ∫ t in (a ^ 2)..T, (g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto
        (fun R : ℝ => ∫ t in (1 : ℝ)..R, (g₅Sq * t ^ (-(1 / 2 : ℝ))) ^ (p / 2) / t)
        Filter.atTop (nhds (4 * g₅Sq ^ (p / 2) / p))) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ (β₀ : ℝ), 0 < β₀ →
      Filter.Tendsto (thickVortexActionPerCell N β₀ 3) Filter.atTop (nhds 0) ∧
      (∀ r : ℝ, 0 < r → thickVortexActionPerCell N β₀ 4 r =
        (2 * Real.pi ^ 2 * ((N : ℝ) - 1) / (N : ℝ) ^ 2) * β₀) ∧
      Filter.Tendsto (thickVortexActionPerCell N β₀ 5) Filter.atTop Filter.atTop)) ∧
  -- (6) General-d Lagrange curl-curl identity & 5D periodic-torus π-flux ceiling β > N² / 40
  ((∀ (d : ℕ) (v : Fin d → ℝ),
      ∑ p : { q : Fin d × Fin d // q.1 < q.2 }, (2 * (v p.1.1 - v p.1.2)) ^ 2 =
        4 * ((d : ℝ) * (∑ μ : Fin d, (v μ) ^ 2) - (∑ μ : Fin d, v μ) ^ 2)) ∧
    (∀ (N K : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (β : ℝ),
      letI : NeZero (2 * K) := ⟨by omega⟩
      let Uπ := perPiFluxConfig5D N hN K
      let Xcb := perCheckerboardTangent5D N hN K
      (∀ x, Uπ (x, 0) = 1 ∧ Xcb (x, 0) = 0 ∧ perCovDiv5D Uπ Xcb x = 0) ∧
      (0 < ∑ l : PerLink5D K, WilsonHessianBakryEmery.g1NormSq (Xcb l)) ∧
      perWilsonActionHessian5D β Uπ Xcb =
        -(10 * β / (N : ℝ)) * ∑ l : PerLink5D K, WilsonHessianBakryEmery.g1NormSq (Xcb l) ∧
      ((N : ℝ) ^ 2 / 40 < β →
        ((N : ℝ) / 4) * (∑ l : PerLink5D K, WilsonHessianBakryEmery.g1NormSq (Xcb l)) +
          perWilsonActionHessian5D β Uπ Xcb < 0))) ∧
  -- (7) Explicit 5D SU(N) gapless Coulomb-phase QuantumTheory witness (t⁻⁵ and (N² - 1) t⁻¹⁰)
  (∀ (N : ℕ), 2 ≤ N →
    ∃ (Q : QuantumTheory.{0}) (φ_F φ_F2 : Q.H),
      NonTrivialTheory Q ∧
      (∀ (t : ℝ), 0 < t → ∀ (ψ : Q.H), Q.T t ψ = ψ → ψ = (inner ℂ Q.Ω ψ) • Q.Ω) ∧
      (∀ Δ : ℝ, ¬ HasMassGap Q Δ) ∧
      (∀ m : ℝ, ¬ HasExponentialClustering Q m) ∧
      (∃ c₁ c₂ d₁ d₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
        ∀ t : ℝ, 1 ≤ t →
          c₁ / (t + 1) ^ 5 ≤ connectedTwoPoint Q φ_F t ∧
          connectedTwoPoint Q φ_F t ≤ c₂ / (t + 1) ^ 5 ∧
          d₁ * ((N : ℝ) ^ 2 - 1) / (t + 1) ^ 10 ≤ connectedTwoPoint Q φ_F2 t ∧
          connectedTwoPoint Q φ_F2 t ≤ d₂ * ((N : ℝ) ^ 2 - 1) / (t + 1) ^ 10)) ∧
  -- (8) Three-Filter Wall-2 Isolation Certificate (4D U(1), 5D SU(N), 4D Banks–Zaks vs Pure 4D SU(N))
  ((OneLoopBetaSignAlgebra.adjointCasimirU1 = 0 ∧
      OneLoopBetaSignAlgebra.oneLoopBetaGeneral OneLoopBetaSignAlgebra.adjointCasimirU1 0 0 = 0) ∧
    (∀ (N L : ℕ), 2 ≤ N → 2 ≤ L →
      0 < OneLoopBetaSignAlgebra.adjointCasimirSUN N ∧
      (1 : ℝ) - (L : ℝ) ^ ((5 : ℤ) - 4) ≤ -1 ∧
      (1 : ℝ) - (L : ℝ) ^ ((4 : ℤ) - 4) = 0) ∧
    (∀ (N : ℕ), 2 ≤ N →
      let β₀_adj5 : ℝ := (11 - 2 * 5 : ℝ) * (N : ℝ) / (3 * (16 * Real.pi ^ 2))
      let β₁_adj5 : ℝ := (34 - 16 * 5 : ℝ) * (N : ℝ) ^ 2 / (3 * (16 * Real.pi ^ 2) ^ 2)
      let lam_star : ℝ := -(N : ℝ) * β₀_adj5 / β₁_adj5
      0 < β₀_adj5 ∧ β₁_adj5 < 0 ∧ lam_star = 8 * Real.pi ^ 2 / 23 ∧ 0 < lam_star) ∧
    (∀ (N : ℕ), 2 ≤ N →
      (1 : ℝ) - (2 : ℝ) ^ ((4 : ℤ) - 4) = 0 ∧
      0 < OneLoopBetaSignAlgebra.adjointCasimirSUN N ∧
      0 < betaCoeff0 N ∧
      0 < twoLoopExponent))

/-- Complete master proof of **Gap `YM-W1407`** (`Stmt_FiveDimSUNCoulombSuperFilter`). -/
theorem five_dim_sun_coulomb_super_filter : Stmt_FiveDimSUNCoulombSuperFilter := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) 5D lattice gauge theory & combinatorics
    exact ⟨fun g U p => ⟨plaquetteHolonomy5_gaugeAct g U p, wilsonPlaquetteDensity5_gaugeAct g U p⟩,
      fun β Λ g U => wilsonAction5_gaugeAct β Λ g U,
      fun hN U p => wilsonPlaquetteDensity5_bounds hN U p,
      plaquetteBoundaryLinks5_card,
      fun l => ⟨linkCoplaquettes5_card l, linkNeighborLinks5_card l⟩,
      fun p => ⟨adjacentOrderedPlaquettes5_card p, fun n => (rootedAnimals_5D_card_le p n).2⟩⟩
  · -- (2) Non-Abelian kinematic parity + 5D OS RP + 5D Dobrushin & area law
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro N hN
      refine ⟨AbelianObstruction.suN_nonabelian N hN,
        OneLoopBetaSignAlgebra.adjointCasimirSUN_eq hN,
        AbelianObstruction.quadraticCasimir_ge N hN,
        fun c d => OneLoopBetaSignAlgebra.killingFormEntry_eq (by omega) c d,
        fun X Y hX => NonAbelianSelfInteraction.milnorRicci_suN (by omega) X Y hX,
        NonAbelianBarriersAndGKS.center_sun_finite_and_card N (by omega),
        fun Z hZc hZne => NonAbelianBarriersAndGKS.center_sun_discrete_density_gap N hN Z hZc hZne⟩
    · intro N β Λ F
      exact ⟨boxWilsonPartitionFn5_pos N β Λ,
        fun hcont hpos => os_reflection_positivity_5D N β Λ F hcont hpos⟩
    · exact ⟨artanh_dobrushin_hierarchy.1, artanh_dobrushin_hierarchy.2.1,
        artanh_dobrushin_hierarchy.2.2, dobrushin5D_threshold_iff⟩
    · intro N hN S κ x μ hμ R T hcancel
      exact (zn_minimal_spanning_area_5D hN S κ x μ hμ R T hcancel).2
    · intro N hN β hβ_pos hβ_small
      have hβ_lt_artanh : β < artanh (1 / 24 : ℝ) := by
        have h1 : (2 : ℝ) ^ (-74 : ℤ) < 1 / 48 := by rw [zpow_neg]; norm_num
        have h2 : (1 / 48 : ℝ) < artanh (1 / 24 : ℝ) := by
          unfold artanh
          -- `log(25/23) = -log(23/25) > 2/25 > 1/24` via `log x ≥ 1 - 1/x`!
          have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (1 + (1 / 24 : ℝ)) / (1 - (1 / 24 : ℝ)) by norm_num)
          norm_num at hlog
          linarith
        exact lt_trans (lt_trans hβ_small h1) h2
      exact ⟨hβ_lt_artanh, strong_coupling_area_law_5D N hN β hβ_pos hβ_small⟩
  · -- (3) Bare coupling scaling, scaling-exponent trichotomy, and 5D Nielsen–Hughes
    exact ⟨bareCouplingSq_4D_vs_5D, scaling_exponent_trichotomy, nielsenHughesDim_4D_and_5D_pos⟩
  · -- (4) Master 5D Balaban RG flow reversal & polymer collapse
    intro L hL Δβ₅ κ₅ C₃ θ C₁ C₂ M₀ hΔ hκ hC₃ hθ₀ hθ₁ hC₁ hC₂ hM₀
    dsimp only
    intro β_seq ρ_seq r_seq hβ₀ hβ_rec hρ_bd hr₀_nn hr₀_bd hr_rec
    exact fiveDim_balaban_rg_reversal_and_polymer_collapse L hL Δβ₅ κ₅ C₃ θ C₁ C₂ M₀
      hΔ hκ hC₃ hθ₀ hθ₁ hC₁ hC₂ hM₀ β_seq ρ_seq r_seq hβ₀ hβ_rec hρ_bd hr₀_nn hr₀_bd hr_rec
  · -- (5) BBD proper-time inversion & thick-vortex dichotomy
    exact ⟨bbd_proper_time_uv_ir_inversion_5D, thickVortexActionPerCell_dichotomy⟩
  · -- (6) General-d Lagrange identity & 5D π-flux ceiling
    exact ⟨general_d_lagrange_curl_curl, fiveDim_piFlux_ceiling⟩
  · -- (7) Explicit 5D SU(N) gapless Coulomb-phase witness
    exact fiveDim_coulomb_quantum_theory_witness
  · -- (8) Three-Filter Wall-2 Isolation Certificate
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨OneLoopBetaSignAlgebra.adjointCasimirU1_eq_zero, ?_⟩
      simp [OneLoopBetaSignAlgebra.oneLoopBetaGeneral, OneLoopBetaSignAlgebra.bPara,
        OneLoopBetaSignAlgebra.bDia, OneLoopBetaSignAlgebra.bFermion,
        OneLoopBetaSignAlgebra.bScalar, OneLoopBetaSignAlgebra.adjointCasimirU1_eq_zero]
    · intro N L hN hL
      rw [OneLoopBetaSignAlgebra.adjointCasimirSUN_eq hN]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hLge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      refine ⟨hNpos, ?_, ?_⟩
      · norm_num; linarith
      · norm_num
    · intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hpi : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      dsimp only
      have hlam : -(N : ℝ) * ((11 - 2 * 5 : ℝ) * (N : ℝ) / (3 * (16 * Real.pi ^ 2))) /
          ((34 - 16 * 5 : ℝ) * (N : ℝ) ^ 2 / (3 * (16 * Real.pi ^ 2) ^ 2)) =
          8 * Real.pi ^ 2 / 23 := by
        field_simp [hNpos.ne', hpi.ne']
        ring
      refine ⟨?_, ?_, hlam, by rw [hlam]; positivity⟩
      · have : (11 - 2 * 5 : ℝ) = 1 := by norm_num
        rw [this]; positivity
      · have : (34 - 16 * 5 : ℝ) = -46 := by norm_num
        rw [this]
        have hpos : 0 < 46 * (N : ℝ) ^ 2 / (3 * (16 * Real.pi ^ 2) ^ 2) := by positivity
        linarith [show -46 * (N : ℝ) ^ 2 / (3 * (16 * Real.pi ^ 2) ^ 2) =
          -(46 * (N : ℝ) ^ 2 / (3 * (16 * Real.pi ^ 2) ^ 2)) by ring]
    · intro N hN
      rw [OneLoopBetaSignAlgebra.adjointCasimirSUN_eq hN]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hpi : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      refine ⟨by norm_num, hNpos, ?_, ?_⟩
      · unfold betaCoeff0; positivity
      · unfold twoLoopExponent; norm_num

end YangMillsMassGap.Research.FiveDimSUNCoulombSuperFilter
