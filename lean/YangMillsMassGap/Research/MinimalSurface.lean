import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LatticeAnimals
import YangMillsMassGap.Research.CenterVortices

/-!
# Minimal Spanning-Surface Area Law & Connected-Cluster Time Separation

This module develops the topological and combinatorial engine supporting strong-coupling
quark confinement (`YM-S03`) and the Osterwalder–Seiler glueball mass gap (`YM-S02`)
directly on the canonical types of `YangMillsMassGap.Defs`, `LatticeAnimals`, and
`CenterVortices`:

1. **Gap `YM-MS01` (`Stmt_ZNMinimalSpanningArea`)**:
   - **Part A (Exact `ℤ_N` Homology Minimal Spanning-Surface Area Lower Bound)**:
     For every `N ≥ 2`, finite set `S : Finset OrderedPlaquette`, and `ℤ_N` 2-chain
     `κ : OrderedPlaquette → ZMod N`, if the oriented boundary `chainBoundary S κ`
     cancels the `R × T` rectangular Wilson loop boundary `rectLoopBoundary N x μ R T`
     (`μ ≠ 0`), then projecting onto the `(0, μ)`-plane telescopes every `(r, t)` column
     slice to `∑ p ∈ cellPlaquettes S x μ r t, κ p = 1 ≠ 0`, forcing
     `R * T ≤ (S.filter (fun p => κ p ≠ 0)).card` (and `R * T ≤ S.card`).
   - **Part B (Exact `ℤ_N` Center-Charge Fourier Decomposition & Haar Center-Selection Rule)**:
     Defines the `ℤ_N` center-charge Fourier modes `centerMode N hN β k U` of the single-
     plaquette Wilson Boltzmann weight, proving exact reconstruction
     `∑ k : ZMod N, centerMode N hN β k U = exp(-β s(U))`, exact equivariance under
     `CenterVortices.centerElement`, uniform strong-coupling `O(β)` decay
     `‖centerMode N hN β k U‖ ≤ 2 * β` for `k ≠ 0` (and `≤ 1` for all `k`), and the exact
     `Measure.pi` Haar center-selection vanishing rule for rectangular Wilson loops inside
     any `SymmetricBox Λ`.

2. **Gap `YM-MS02` (`Stmt_ConnectedClusterTimeSeparation`)**:
   - **1-Step Euclidean Time Lipschitz Bound**: adjacent positively ordered plaquettes in 4D
     satisfy `|q.1.site 0 - p.1.site 0| ≤ 1`.
   - **Connected Cluster Time-Diameter Lower Bound**: any connected cluster `C` under
     `orderedPlaquetteAdj` containing `p, q ∈ C` visits every integer time slice between
     `p.1.site 0` and `q.1.site 0`, yielding `|q.1.site 0 - p.1.site 0| + 1 ≤ (C.card : ℤ)`.
   - **Spatial Plaquette Time-Shift Separation Bound**: any connected cluster `C` sharing
     a boundary link with a spatial plaquette `p` (`p.dir1 ≠ 0, p.dir2 ≠ 0`) and a boundary
     link with `timeShiftPlaquette n p` satisfies the sharp lower bound `n ≤ C.card`
     (and `(n : ℤ) ≤ (C.card : ℤ) + 1`).
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory

namespace YangMillsMassGap.Research.MinimalSurface

/-! ## 1. `ℤ_N` Plaquette Incidence, 2-Chain Boundary & Minimal Spanning-Surface Area (`YM-MS01` Part A) -/

/-- Oriented `ℤ_N` boundary incidence coefficient of an elementary plaquette `p` on link `l`:
    `+1` on `⟨p.site, p.dir1⟩` and `⟨shiftSite p.site p.dir1, p.dir2⟩`,
    `-1` on `⟨shiftSite p.site p.dir2, p.dir1⟩` and `⟨p.site, p.dir2⟩`, and `0` elsewhere. -/
def plaquetteIncidence (N : ℕ) (p : Plaquette) (l : Link) : ZMod N :=
  (if l = ⟨p.site, p.dir1⟩ then (1 : ZMod N) else 0) +
  (if l = ⟨shiftSite p.site p.dir1, p.dir2⟩ then (1 : ZMod N) else 0) -
  (if l = ⟨shiftSite p.site p.dir2, p.dir1⟩ then (1 : ZMod N) else 0) -
  (if l = ⟨p.site, p.dir2⟩ then (1 : ZMod N) else 0)

lemma plaquetteIncidence_eq_zero_of_notMem (N : ℕ) {p : Plaquette} {l : Link}
    (hl : l ∉ LatticeAnimals.plaquetteBoundaryLinks p) :
    plaquetteIncidence N p l = 0 := by
  unfold LatticeAnimals.plaquetteBoundaryLinks at hl
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  rcases hl with ⟨h1, h2, h3, h4⟩
  simp [plaquetteIncidence, h1, h2, h3, h4]

/-- Duality between `CenterVortices.linkCoboundary` on a Dirac link pulse and `plaquetteIncidence`. -/
lemma linkCoboundary_dirac_cast (N : ℕ) (p : Plaquette) (l₀ : Link) :
    ((CenterVortices.linkCoboundary (fun l => if l = l₀ then (1 : ℤ) else 0) p : ℤ) : ZMod N) =
      plaquetteIncidence N p l₀ := by
  unfold CenterVortices.linkCoboundary plaquetteIncidence
  push_cast
  simp [eq_comm]

/-- `ℤ_N` boundary 1-chain `∂κ` of a `ℤ_N` 2-chain `κ` supported on a finite set
    `S : Finset LatticeAnimals.OrderedPlaquette`. -/
def chainBoundary {N : ℕ} (S : Finset LatticeAnimals.OrderedPlaquette)
    (κ : LatticeAnimals.OrderedPlaquette → ZMod N) (l : Link) : ZMod N :=
  ∑ p ∈ S, κ p * plaquetteIncidence N p.1 l

/-- `ℤ_N` boundary 1-chain of a plaquette charge assignment `κ : Plaquette → ZMod N`
    on the plaquette set `Λ.boxPlaquettes` of a symmetric 4D box `Λ`. -/
def boxChainBoundary {N : ℕ} (Λ : SymmetricBox) (κ : Plaquette → ZMod N) (l : Link) : ZMod N :=
  ∑ p ∈ Λ.boxPlaquettes, κ p * plaquetteIncidence N p l

/-- Oriented `ℤ_N` 1-chain boundary `∂W` of the `R × T` rectangular Wilson loop in the `(μ, 0)`
    plane starting at `x`: `+1` on bottom (`r < R`) and right (`t < T`) links,
    `-1` on top (`r < R`) and left (`t < T`) links, `0` elsewhere. -/
def rectLoopBoundary (N : ℕ) (x : Site) (μ : Fin 4) (R T : ℕ) (l : Link) : ZMod N :=
  (∑ r ∈ Finset.range R,
      if l = ⟨CenterVortices.rectSite x μ r 0, μ⟩ then (1 : ZMod N) else 0) +
  (∑ t ∈ Finset.range T,
      if l = ⟨CenterVortices.rectSite x μ R t, 0⟩ then (1 : ZMod N) else 0) -
  (∑ r ∈ Finset.range R,
      if l = ⟨CenterVortices.rectSite x μ r T, μ⟩ then (1 : ZMod N) else 0) -
  (∑ t ∈ Finset.range T,
      if l = ⟨CenterVortices.rectSite x μ 0 t, 0⟩ then (1 : ZMod N) else 0)

private lemma rectSite_zero_t (x : Site) (μ : Fin 4) (r : ℕ) :
    CenterVortices.rectSite x μ r 0 = fun ν => x ν + (r : ℤ) * unitStep μ ν := by
  funext ν
  simp [CenterVortices.rectSite]

private lemma rectSite_zero_r (x : Site) (μ : Fin 4) (t : ℕ) :
    CenterVortices.rectSite x μ 0 t = fun ν => x ν + (t : ℤ) * unitStep 0 ν := by
  funext ν
  simp [CenterVortices.rectSite]

private lemma rectSite_R_t (x : Site) (μ : Fin 4) (R t : ℕ) :
    CenterVortices.rectSite x μ R t =
      fun ν => (fun ν' => x ν' + (R : ℤ) * unitStep μ ν') ν + (t : ℤ) * unitStep 0 ν := by
  funext ν
  simp [CenterVortices.rectSite]

private lemma rectSite_r_T (x : Site) (μ : Fin 4) (r T : ℕ) :
    CenterVortices.rectSite x μ r T =
      fun ν => (fun ν' => x ν' + (T : ℤ) * unitStep 0 ν') ν + (r : ℤ) * unitStep μ ν := by
  funext ν
  simp [CenterVortices.rectSite]
  ring

/-- Duality between `CenterVortices.rectLoopCenterFlux` on a Dirac link pulse and `rectLoopBoundary`. -/
lemma rectLoopCenterFlux_dirac_cast (N : ℕ) (x : Site) (μ : Fin 4) (R T : ℕ) (l₀ : Link) :
    ((CenterVortices.rectLoopCenterFlux
        (fun l => if l = l₀ then (1 : ℤ) else 0) x μ R T : ℤ) : ZMod N) =
      rectLoopBoundary N x μ R T l₀ := by
  unfold CenterVortices.rectLoopCenterFlux rectLoopBoundary
  simp only [CenterVortices.walkCenterFlux_eq_sum]
  push_cast
  have h1 : ∀ r : ℕ,
      (⟨fun ν => x ν + (r : ℤ) * unitStep μ ν, μ⟩ : Link) =
        ⟨CenterVortices.rectSite x μ r 0, μ⟩ := fun r => by rw [rectSite_zero_t]
  have h2 : ∀ t : ℕ,
      (⟨fun ν => x ν + (R : ℤ) * unitStep μ ν + (t : ℤ) * unitStep 0 ν, 0⟩ : Link) =
        ⟨CenterVortices.rectSite x μ R t, 0⟩ := fun t => by rw [rectSite_R_t]
  have h3 : ∀ r : ℕ,
      (⟨fun ν => x ν + (T : ℤ) * unitStep 0 ν + (r : ℤ) * unitStep μ ν, μ⟩ : Link) =
        ⟨CenterVortices.rectSite x μ r T, μ⟩ := fun r => by rw [rectSite_r_T]
  have h4 : ∀ t : ℕ,
      (⟨fun ν => x ν + (t : ℤ) * unitStep 0 ν, 0⟩ : Link) =
        ⟨CenterVortices.rectSite x μ 0 t, 0⟩ := fun t => by rw [rectSite_zero_r]
  simp only [h1, h2, h3, h4, eq_comm]

/-- The fiber of ordered plaquettes in `S` projecting onto the unit `(r, t)`-cell of the
    `(0, μ)`-plane above `(x μ + r, x 0 + t)`. -/
def cellPlaquettes (S : Finset LatticeAnimals.OrderedPlaquette) (x : Site) (μ : Fin 4)
    (r t : ℕ) : Finset LatticeAnimals.OrderedPlaquette :=
  S.filter (fun p =>
    p.1.dir1 = 0 ∧ p.1.dir2 = μ ∧
    p.1.site 0 = x 0 + (t : ℤ) ∧ p.1.site μ = x μ + (r : ℤ))

private lemma sum_indicator_filter {N : ℕ} (L : Finset Link) (P : Link → Prop) [DecidablePred P]
    {a : Link} (ha : a ∈ L) :
    (∑ l ∈ L.filter P, if l = a then (1 : ZMod N) else 0) = if P a then (1 : ZMod N) else 0 := by
  rw [Finset.sum_ite_eq']
  by_cases hPa : P a
  · simp [Finset.mem_filter, ha, hPa]
  · simp [Finset.mem_filter, hPa]

private lemma sum_plaquetteIncidence_slice {N : ℕ}
    (L : Finset Link) (x : Site) (μ : Fin 4) (hμ : μ ≠ 0) (r t : ℕ)
    (p : LatticeAnimals.OrderedPlaquette)
    (hsub : LatticeAnimals.plaquetteBoundaryLinks p.1 ⊆ L) :
    (∑ l ∈ L.filter (fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)),
        plaquetteIncidence N p.1 l) =
      if p.1.dir1 = 0 ∧ p.1.dir2 = μ ∧
          p.1.site 0 = x 0 + (t : ℤ) ∧ p.1.site μ = x μ + (r : ℤ) then
        (-1 : ZMod N)
      else
        0 := by
  let P : Link → Prop := fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)
  have hl1 : (⟨p.1.site, p.1.dir1⟩ : Link) ∈ L :=
    hsub (by simp [LatticeAnimals.plaquetteBoundaryLinks])
  have hl2 : (⟨shiftSite p.1.site p.1.dir1, p.1.dir2⟩ : Link) ∈ L :=
    hsub (by simp [LatticeAnimals.plaquetteBoundaryLinks])
  have hl3 : (⟨shiftSite p.1.site p.1.dir2, p.1.dir1⟩ : Link) ∈ L :=
    hsub (by simp [LatticeAnimals.plaquetteBoundaryLinks])
  have hl4 : (⟨p.1.site, p.1.dir2⟩ : Link) ∈ L :=
    hsub (by simp [LatticeAnimals.plaquetteBoundaryLinks])
  have hsum :
      (∑ l ∈ L.filter P, plaquetteIncidence N p.1 l) =
        (if P ⟨p.1.site, p.1.dir1⟩ then (1 : ZMod N) else 0) +
        (if P ⟨shiftSite p.1.site p.1.dir1, p.1.dir2⟩ then (1 : ZMod N) else 0) -
        (if P ⟨shiftSite p.1.site p.1.dir2, p.1.dir1⟩ then (1 : ZMod N) else 0) -
        (if P ⟨p.1.site, p.1.dir2⟩ then (1 : ZMod N) else 0) := by
    unfold plaquetteIncidence
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_indicator_filter L P hl1, sum_indicator_filter L P hl2,
      sum_indicator_filter L P hl3, sum_indicator_filter L P hl4]
  change (∑ l ∈ L.filter P, plaquetteIncidence N p.1 l) = _
  rw [hsum]
  have hord : p.1.dir1 < p.1.dir2 := p.2
  have hne12 : p.1.dir1 ≠ p.1.dir2 := p.1.h_ne
  by_cases hd1 : p.1.dir1 = μ
  · have hd2_ne_μ : p.1.dir2 ≠ μ := fun h => hne12 (hd1.trans h.symm)
    have hd2_ne_0 : p.1.dir2 ≠ 0 := by
      intro h0
      rw [h0] at hord
      exact Fin.not_lt_zero _ hord
    have hP2 : ¬ P ⟨shiftSite p.1.site p.1.dir1, p.1.dir2⟩ := by
      simp [P, hd2_ne_μ]
    have hP4 : ¬ P ⟨p.1.site, p.1.dir2⟩ := by
      simp [P, hd2_ne_μ]
    have hP13 : P ⟨shiftSite p.1.site p.1.dir2, p.1.dir1⟩ ↔ P ⟨p.1.site, p.1.dir1⟩ := by
      simp [P, shiftSite, unitStep, hd2_ne_μ.symm, hd2_ne_0.symm]
    have hcond : ¬ (p.1.dir1 = 0 ∧ p.1.dir2 = μ ∧
        p.1.site 0 = x 0 + (t : ℤ) ∧ p.1.site μ = x μ + (r : ℤ)) := by
      rintro ⟨h0, -⟩
      exact hμ (hd1.symm.trans h0)
    simp only [hP2, hP4, hP13, hcond, ↓reduceIte]
    ring
  · by_cases hd2 : p.1.dir2 = μ
    · have hP1 : ¬ P ⟨p.1.site, p.1.dir1⟩ := by simp [P, hd1]
      have hP3 : ¬ P ⟨shiftSite p.1.site p.1.dir2, p.1.dir1⟩ := by simp [P, hd1]
      by_cases hd1_0 : p.1.dir1 = 0
      · simp only [hP1, hP3, ↓reduceIte]
        have hP2_iff :
            P ⟨shiftSite p.1.site p.1.dir1, p.1.dir2⟩ ↔
              p.1.site μ = x μ + (r : ℤ) ∧ p.1.site 0 + 1 ≤ x 0 + (t : ℤ) := by
          simp [P, shiftSite, unitStep, hd1_0, hd2, hμ]
        have hP4_iff :
            P ⟨p.1.site, p.1.dir2⟩ ↔
              p.1.site μ = x μ + (r : ℤ) ∧ p.1.site 0 ≤ x 0 + (t : ℤ) := by
          simp [P, hd2]
        simp only [hP2_iff, hP4_iff]
        simp only [hd1_0, hd2, true_and]
        by_cases hμeq : p.1.site μ = x μ + (r : ℤ)
        · simp only [hμeq, true_and, and_true]
          rcases lt_trichotomy (p.1.site 0) (x 0 + (t : ℤ)) with hlt | heq | hgt
          · have h1 : p.1.site 0 + 1 ≤ x 0 + (t : ℤ) := by omega
            have h2 : p.1.site 0 ≤ x 0 + (t : ℤ) := by omega
            have hne : p.1.site 0 ≠ x 0 + (t : ℤ) := ne_of_lt hlt
            simp [h1, h2, hne]
          · simp [heq]
          · have h1 : ¬ (p.1.site 0 + 1 ≤ x 0 + (t : ℤ)) := by omega
            have h2 : ¬ (p.1.site 0 ≤ x 0 + (t : ℤ)) := by omega
            have hne : p.1.site 0 ≠ x 0 + (t : ℤ) := ne_of_gt hgt
            simp [h1, h2, hne]
        · simp [hμeq]
      · have hP24 : P ⟨shiftSite p.1.site p.1.dir1, p.1.dir2⟩ ↔ P ⟨p.1.site, p.1.dir2⟩ := by
          simp [P, shiftSite, unitStep, Ne.symm hd1, Ne.symm hd1_0]
        have hcond : ¬ (p.1.dir1 = 0 ∧ p.1.dir2 = μ ∧
            p.1.site 0 = x 0 + (t : ℤ) ∧ p.1.site μ = x μ + (r : ℤ)) := by
          rintro ⟨h0, -⟩
          exact hd1_0 h0
        simp only [hP1, hP3, hP24, hcond, ↓reduceIte]
        ring
    · have hP1 : ¬ P ⟨p.1.site, p.1.dir1⟩ := by simp [P, hd1]
      have hP2 : ¬ P ⟨shiftSite p.1.site p.1.dir1, p.1.dir2⟩ := by simp [P, hd2]
      have hP3 : ¬ P ⟨shiftSite p.1.site p.1.dir2, p.1.dir1⟩ := by simp [P, hd1]
      have hP4 : ¬ P ⟨p.1.site, p.1.dir2⟩ := by simp [P, hd2]
      have hcond : ¬ (p.1.dir1 = 0 ∧ p.1.dir2 = μ ∧
          p.1.site 0 = x 0 + (t : ℤ) ∧ p.1.site μ = x μ + (r : ℤ)) := by
        rintro ⟨_, h2, -⟩
        exact hd2 h2
      simp [hP1, hP2, hP3, hP4, hcond]

private lemma sum_rectLoopBoundary_slice {N : ℕ}
    (L : Finset Link) (x : Site) (μ : Fin 4) (hμ : μ ≠ 0) (R T r t : ℕ)
    (hr : r < R) (ht : t < T)
    (hbot : ∀ r' ∈ Finset.range R, (⟨CenterVortices.rectSite x μ r' 0, μ⟩ : Link) ∈ L)
    (htop : ∀ r' ∈ Finset.range R, (⟨CenterVortices.rectSite x μ r' T, μ⟩ : Link) ∈ L) :
    (∑ l ∈ L.filter (fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)),
        rectLoopBoundary N x μ R T l) = (1 : ZMod N) := by
  let P : Link → Prop := fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)
  change (∑ l ∈ L.filter P, rectLoopBoundary N x μ R T l) = (1 : ZMod N)
  unfold rectLoopBoundary
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 :
      (∑ l ∈ L.filter P, ∑ r' ∈ Finset.range R,
          if l = ⟨CenterVortices.rectSite x μ r' 0, μ⟩ then (1 : ZMod N) else 0) = 1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ r' ∈ Finset.range R,
        (∑ l ∈ L.filter P,
          if l = ⟨CenterVortices.rectSite x μ r' 0, μ⟩ then (1 : ZMod N) else 0) =
          if r' = r then (1 : ZMod N) else 0 := by
      intro r' hr'
      rw [sum_indicator_filter L P (hbot r' hr')]
      have hP_iff : P ⟨CenterVortices.rectSite x μ r' 0, μ⟩ ↔ r' = r := by
        simp only [P, CenterVortices.rectSite, unitStep, hμ, ↓reduceIte,
          Ne.symm hμ, mul_zero, mul_one, add_zero, true_and]
        constructor
        · rintro ⟨heq, _⟩
          omega
        · rintro rfl
          exact ⟨rfl, by omega⟩
      simp [hP_iff]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [Finset.mem_range, hr]
  have h2 :
      (∑ l ∈ L.filter P, ∑ t' ∈ Finset.range T,
          if l = ⟨CenterVortices.rectSite x μ R t', 0⟩ then (1 : ZMod N) else 0) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hdir : l.dir = μ := (Finset.mem_filter.mp hl).2.1
    refine Finset.sum_eq_zero fun t' _ => ?_
    have hne : l ≠ ⟨CenterVortices.rectSite x μ R t', 0⟩ := by
      intro h
      exact hμ (hdir.symm.trans (congrArg Link.dir h))
    simp [hne]
  have h3 :
      (∑ l ∈ L.filter P, ∑ r' ∈ Finset.range R,
          if l = ⟨CenterVortices.rectSite x μ r' T, μ⟩ then (1 : ZMod N) else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r' hr' => ?_
    rw [sum_indicator_filter L P (htop r' hr')]
    have hnotP : ¬ P ⟨CenterVortices.rectSite x μ r' T, μ⟩ := by
      simp only [P, CenterVortices.rectSite, unitStep, Ne.symm hμ, ↓reduceIte,
        mul_zero, mul_one, add_zero]
      rintro ⟨_, _, hle⟩
      omega
    simp [hnotP]
  have h4 :
      (∑ l ∈ L.filter P, ∑ t' ∈ Finset.range T,
          if l = ⟨CenterVortices.rectSite x μ 0 t', 0⟩ then (1 : ZMod N) else 0) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hdir : l.dir = μ := (Finset.mem_filter.mp hl).2.1
    refine Finset.sum_eq_zero fun t' _ => ?_
    have hne : l ≠ ⟨CenterVortices.rectSite x μ 0 t', 0⟩ := by
      intro h
      exact hμ (hdir.symm.trans (congrArg Link.dir h))
    simp [hne]
  rw [h1, h2, h3, h4]
  ring

private lemma sum_chainBoundary_slice {N : ℕ}
    (L : Finset Link) (S : Finset LatticeAnimals.OrderedPlaquette)
    (κ : LatticeAnimals.OrderedPlaquette → ZMod N)
    (x : Site) (μ : Fin 4) (hμ : μ ≠ 0) (r t : ℕ)
    (hS : ∀ p ∈ S, LatticeAnimals.plaquetteBoundaryLinks p.1 ⊆ L) :
    (∑ l ∈ L.filter (fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)),
        chainBoundary S κ l) =
      -(∑ p ∈ cellPlaquettes S x μ r t, κ p) := by
  unfold chainBoundary
  rw [Finset.sum_comm]
  have hinner : ∀ p ∈ S,
      (∑ l ∈ L.filter (fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)),
          κ p * plaquetteIncidence N p.1 l) =
        if p.1.dir1 = 0 ∧ p.1.dir2 = μ ∧
            p.1.site 0 = x 0 + (t : ℤ) ∧ p.1.site μ = x μ + (r : ℤ) then
          -κ p
        else
          0 := by
    intro p hp
    rw [← Finset.mul_sum, sum_plaquetteIncidence_slice L x μ hμ r t p (hS p hp)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner]
  unfold cellPlaquettes
  rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

/-- **2D `(0, μ)`-Projection Telescoping Identity**:
    if a `ℤ_N` 2-chain `(S, κ)` satisfies `∂κ + ∂W = 0` on every link, then for every interior
    unit cell `(r, t)` (`r < R`, `t < T`), the sum of `κ` over the fiber `cellPlaquettes S x μ r t`
    equals `1` in `ZMod N`. -/
theorem sum_cellPlaquettes_eq_one {N : ℕ}
    (S : Finset LatticeAnimals.OrderedPlaquette)
    (κ : LatticeAnimals.OrderedPlaquette → ZMod N)
    (x : Site) (μ : Fin 4) (hμ : μ ≠ 0) (R T r t : ℕ)
    (hr : r < R) (ht : t < T)
    (hbdy : ∀ l : Link, chainBoundary S κ l + rectLoopBoundary N x μ R T l = 0) :
    (∑ p ∈ cellPlaquettes S x μ r t, κ p) = (1 : ZMod N) := by
  set L : Finset Link :=
    S.biUnion (fun p => LatticeAnimals.plaquetteBoundaryLinks p.1) ∪
    ((Finset.range R).image (fun r' => (⟨CenterVortices.rectSite x μ r' 0, μ⟩ : Link)) ∪
     (Finset.range R).image (fun r' => (⟨CenterVortices.rectSite x μ r' T, μ⟩ : Link))) with hL_def
  have hS : ∀ p ∈ S, LatticeAnimals.plaquetteBoundaryLinks p.1 ⊆ L := by
    intro p hp l hl
    rw [hL_def]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hl⟩)
  have hbot : ∀ r' ∈ Finset.range R, (⟨CenterVortices.rectSite x μ r' 0, μ⟩ : Link) ∈ L := by
    intro r' hr'
    rw [hL_def]
    exact Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r', hr', rfl⟩))
  have htop : ∀ r' ∈ Finset.range R, (⟨CenterVortices.rectSite x μ r' T, μ⟩ : Link) ∈ L := by
    intro r' hr'
    rw [hL_def]
    exact Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r', hr', rfl⟩))
  have hzero :
      (∑ l ∈ L.filter (fun l => l.dir = μ ∧ l.site μ = x μ + (r : ℤ) ∧ l.site 0 ≤ x 0 + (t : ℤ)),
          (chainBoundary S κ l + rectLoopBoundary N x μ R T l)) = 0 :=
    Finset.sum_eq_zero fun l _ => hbdy l
  rw [Finset.sum_add_distrib,
    sum_chainBoundary_slice L S κ x μ hμ r t hS,
    sum_rectLoopBoundary_slice L x μ hμ R T r t hr ht hbot htop] at hzero
  calc (∑ p ∈ cellPlaquettes S x μ r t, κ p)
      = (∑ p ∈ cellPlaquettes S x μ r t, κ p) +
          (-(∑ p ∈ cellPlaquettes S x μ r t, κ p) + 1) := by rw [hzero, add_zero]
    _ = (1 : ZMod N) := by ring

lemma zmod_one_ne_zero {N : ℕ} (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < N) := ⟨by omega⟩
  exact one_ne_zero

/-- **Exact `ℤ_N` Minimal Spanning-Surface Area Lower Bound**:
    for every `N ≥ 2`, finite set `S : Finset OrderedPlaquette`, `ℤ_N` 2-chain `κ`,
    and `R × T` rectangular Wilson loop (`μ ≠ 0`), the homology boundary condition
    `∀ l, chainBoundary S κ l + rectLoopBoundary N x μ R T l = 0` forces
    `R * T ≤ (S.filter (fun p => κ p ≠ 0)).card` (and hence `R * T ≤ S.card`). -/
theorem zn_minimal_spanning_area {N : ℕ} (hN : 2 ≤ N)
    (S : Finset LatticeAnimals.OrderedPlaquette)
    (κ : LatticeAnimals.OrderedPlaquette → ZMod N)
    (x : Site) (μ : Fin 4) (hμ : μ ≠ 0) (R T : ℕ)
    (hbdy : ∀ l : Link, chainBoundary S κ l + rectLoopBoundary N x μ R T l = 0) :
    R * T ≤ (S.filter (fun p => κ p ≠ 0)).card ∧ R * T ≤ S.card := by
  let fiber : ℕ × ℕ → Finset LatticeAnimals.OrderedPlaquette :=
    fun rt => (cellPlaquettes S x μ rt.1 rt.2).filter (fun p => κ p ≠ 0)
  have hfiber_pos : ∀ rt ∈ Finset.range R ×ˢ Finset.range T, 1 ≤ (fiber rt).card := by
    intro rt hrt
    rcases Finset.mem_product.mp hrt with ⟨hr, ht⟩
    rw [Finset.mem_range] at hr ht
    have hsum := sum_cellPlaquettes_eq_one S κ x μ hμ R T rt.1 rt.2 hr ht hbdy
    have hne0 : (∑ p ∈ cellPlaquettes S x μ rt.1 rt.2, κ p) ≠ 0 := by
      rw [hsum]
      exact zmod_one_ne_zero hN
    obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hp_ne⟩⟩
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.range R ×ˢ Finset.range T) : Set (ℕ × ℕ)) fiber := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hpa).1).2
    have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp hpb).1).2
    have h1 : a.1 = b.1 := by omega
    have h2 : a.2 = b.2 := by omega
    exact hab (Prod.ext h1 h2)
  have hsub : (Finset.range R ×ˢ Finset.range T).biUnion fiber ⊆ S.filter (fun p => κ p ≠ 0) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨rt, _, hprt⟩
    rcases Finset.mem_filter.mp hprt with ⟨hcell, hne⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hcell).1, hne⟩
  have hsupp : R * T ≤ (S.filter (fun p => κ p ≠ 0)).card := by
    calc R * T
        = (Finset.range R ×ˢ Finset.range T).card := by
            rw [Finset.card_product, Finset.card_range, Finset.card_range]
      _ = ∑ _rt ∈ Finset.range R ×ˢ Finset.range T, 1 := by simp
      _ ≤ ∑ rt ∈ Finset.range R ×ˢ Finset.range T, (fiber rt).card :=
            Finset.sum_le_sum hfiber_pos
      _ = ((Finset.range R ×ˢ Finset.range T).biUnion fiber).card :=
            (Finset.card_biUnion hdisj).symm
      _ ≤ (S.filter (fun p => κ p ≠ 0)).card := Finset.card_le_card hsub
  exact ⟨hsupp, hsupp.trans (Finset.card_filter_le S _)⟩

/-! ### Bridge to `SymmetricBox.boxPlaquettes` -/

/-- Every elementary plaquette in `Λ.boxPlaquettes` is positively ordered (`dir1 < dir2`). -/
lemma mem_boxPlaquettes_isOrdered {Λ : SymmetricBox} {p : Plaquette}
    (hp : p ∈ Λ.boxPlaquettes) : LatticeAnimals.IsOrderedPlaquette p := by
  unfold SymmetricBox.boxPlaquettes at hp
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_true] at hp
  rcases hp with ⟨⟨⟨_, ⟨⟨_, _⟩, hlt⟩⟩, _, hEq⟩, _⟩
  cases hEq
  exact hlt

/-- The plaquette set `Λ.boxPlaquettes` embedded as a finite set of `OrderedPlaquette`s. -/
def boxOrderedPlaquettes (Λ : SymmetricBox) : Finset LatticeAnimals.OrderedPlaquette :=
  Λ.boxPlaquettes.attach.map
    ⟨fun ⟨p, hp⟩ => ⟨p, mem_boxPlaquettes_isOrdered hp⟩,
     fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

lemma boxChainBoundary_eq_chainBoundary {N : ℕ} (Λ : SymmetricBox) (κ : Plaquette → ZMod N)
    (l : Link) :
    boxChainBoundary Λ κ l = chainBoundary (boxOrderedPlaquettes Λ) (fun p => κ p.1) l := by
  unfold boxChainBoundary chainBoundary boxOrderedPlaquettes
  rw [Finset.sum_map]
  exact (Finset.sum_attach Λ.boxPlaquettes (fun p => κ p * plaquetteIncidence N p l)).symm

lemma card_filter_boxOrderedPlaquettes {N : ℕ} (Λ : SymmetricBox) (κ : Plaquette → ZMod N) :
    ((boxOrderedPlaquettes Λ).filter (fun p => κ p.1 ≠ 0)).card =
      (Λ.boxPlaquettes.filter (fun p => κ p ≠ 0)).card := by
  unfold boxOrderedPlaquettes
  rw [Finset.filter_map, Finset.card_map]
  have hbij :
      (Λ.boxPlaquettes.attach.filter (fun p : {q // q ∈ Λ.boxPlaquettes} => κ p.1 ≠ 0)).card =
        (Λ.boxPlaquettes.filter (fun p => κ p ≠ 0)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h
      exact Subtype.ext h
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hne⟩
      exact ⟨⟨p, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hne⟩, rfl⟩
  exact hbij

/-- Direct `SymmetricBox` specialization of the exact `ℤ_N` minimal spanning-surface area law. -/
theorem box_zn_minimal_spanning_area {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (κ : Plaquette → ZMod N) (x : Site) (μ : Fin 4) (hμ : μ ≠ 0) (R T : ℕ)
    (hbdy : ∀ l : Link, boxChainBoundary Λ κ l + rectLoopBoundary N x μ R T l = 0) :
    R * T ≤ (Λ.boxPlaquettes.filter (fun p => κ p ≠ 0)).card := by
  have hbdy' : ∀ l : Link,
      chainBoundary (boxOrderedPlaquettes Λ) (fun p => κ p.1) l +
        rectLoopBoundary N x μ R T l = 0 := by
    intro l
    rw [← boxChainBoundary_eq_chainBoundary]
    exact hbdy l
  have h := (zn_minimal_spanning_area hN (boxOrderedPlaquettes Λ) (fun p => κ p.1) x μ hμ R T hbdy').1
  rwa [card_filter_boxOrderedPlaquettes] at h


/-! ## 2. Exact `ℤ_N` Center-Charge Fourier Decomposition & Haar Selection Rule (`YM-MS01` Part B) -/

/-- For `1 ≤ N`, `centerPhase N a = 1` iff `N` divides `a`. -/
theorem centerPhase_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    CenterVortices.centerPhase N a = 1 ↔ (N : ℤ) ∣ a := by
  unfold CenterVortices.centerPhase
  rw [Complex.exp_eq_one_iff]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (N : ℂ)) := by
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by
        calc 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)
            = (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (N : ℂ)) * (N : ℂ) := by
                field_simp [hN0]
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by rw [hn]
      rw [h1]
      ring
    have haC : (a : ℂ) = (n : ℂ) * (N : ℂ) := mul_left_cancel₀ h2piI hmul
    have haZ : a = (N : ℤ) * n := by
      have : (a : ℂ) = (((N : ℤ) * n : ℤ) : ℂ) := by
        push_cast
        linear_combination haC
      exact Int.cast_injective this
    exact ⟨n, haZ⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp [hN0]

private lemma centerPhase_mul_nat (N : ℕ) (a : ℤ) (j : ℕ) :
    CenterVortices.centerPhase N (a * (j : ℤ)) = (CenterVortices.centerPhase N a) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : a * ((j + 1 : ℕ) : ℤ) = a * (j : ℤ) + a := by push_cast; ring
    rw [hmul, CenterVortices.centerPhase_add, ih, pow_succ]

/-- Exact discrete Fourier orthogonality of `ℤ_N` center phases over `Fin N`. -/
theorem sum_centerPhase_fin {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    (∑ m : Fin N, CenterVortices.centerPhase N (a * (m.val : ℤ))) =
      if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  by_cases hdvd : (N : ℤ) ∣ a
  · simp only [hdvd, ↓reduceIte]
    have hone : CenterVortices.centerPhase N a = 1 :=
      (centerPhase_eq_one_iff hN a).mpr hdvd
    have hterm : ∀ m : Fin N, CenterVortices.centerPhase N (a * (m.val : ℤ)) = 1 := by
      intro m
      rw [centerPhase_mul_nat, hone, one_pow]
    simp [hterm]
  · simp only [hdvd, ↓reduceIte]
    have hne : CenterVortices.centerPhase N a ≠ 1 :=
      fun h => hdvd ((centerPhase_eq_one_iff hN a).mp h)
    have hsub_ne : CenterVortices.centerPhase N a - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hrange :
        (∑ m : Fin N, CenterVortices.centerPhase N (a * (m.val : ℤ))) =
          ∑ j ∈ Finset.range N, (CenterVortices.centerPhase N a) ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => CenterVortices.centerPhase N (a * (j : ℤ)))]
      exact Finset.sum_congr rfl fun j _ => centerPhase_mul_nat N a j
    rw [hrange]
    have hgeom :
        (∑ j ∈ Finset.range N, (CenterVortices.centerPhase N a) ^ j) *
            (CenterVortices.centerPhase N a - 1) = 0 := by
      rw [geom_sum_mul, CenterVortices.centerPhase_pow_N hN a, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right hsub_ne

/-- Canonical equivalence `ZMod N ≃ Fin N` via `ZMod.val` for `NeZero N`. -/
private def zmodEquivFin (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun k := ⟨k.val, ZMod.val_lt k⟩
  invFun m := (m.val : ZMod N)
  left_inv k := ZMod.natCast_zmod_val k
  right_inv m := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt m.isLt])

/-- Exact discrete Fourier orthogonality of `ℤ_N` center phases over `ZMod N`. -/
theorem sum_centerPhase_zmod {N : ℕ} [NeZero N] (hN : 1 ≤ N) (a : ℤ) :
    (∑ k : ZMod N, CenterVortices.centerPhase N (-(k.val : ℤ) * a)) =
      if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  have hsum :
      (∑ k : ZMod N, CenterVortices.centerPhase N (-(k.val : ℤ) * a)) =
        ∑ m : Fin N, CenterVortices.centerPhase N ((-a) * (m.val : ℤ)) := by
    refine Fintype.sum_equiv (zmodEquivFin N) _ _ fun k => ?_
    congr 1
    dsimp [zmodEquivFin]
    ring
  rw [hsum, sum_centerPhase_fin hN (-a)]
  simp [dvd_neg]

/-- The `k`-th `ℤ_N` center-charge Fourier mode of the single-plaquette `SU(N)` Wilson
    Boltzmann weight `exp(-β (1 - (1/N) Re Tr(U)))`. -/
def centerMode (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (k : ZMod N) (U : SUN N) : ℂ :=
  ((N : ℂ))⁻¹ *
    ∑ m : Fin N,
      CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ)) *
        (Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (CenterVortices.centerElement N hN (m.val : ℤ) * U).1).re)) : ℂ)

/-- **(Part B.i) Exact Reconstruction**: summing `centerMode N hN β k U` over all `k : ZMod N`
    recovers the exact single-plaquette Wilson Boltzmann weight `exp(-β s(U))`. -/
theorem sum_centerMode {N : ℕ} [NeZero N] (hN : 1 ≤ N) (β : ℝ) (U : SUN N) :
    (∑ k : ZMod N, centerMode N hN β k U) =
      (Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U.1).re)) : ℂ) := by
  unfold centerMode
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ m : Fin N,
      (∑ k : ZMod N,
        CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ)) *
          (Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (CenterVortices.centerElement N hN (m.val : ℤ) * U).1).re)) : ℂ)) =
        if m.val = 0 then
          (N : ℂ) * (Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U.1).re)) : ℂ)
        else 0 := by
    intro m
    rw [← Finset.sum_mul, sum_centerPhase_zmod hN (m.val : ℤ)]
    have hdvd : (N : ℤ) ∣ (m.val : ℤ) ↔ m.val = 0 := by
      constructor
      · rintro ⟨q, hq⟩
        have hlt : (m.val : ℤ) < (N : ℤ) := by exact_mod_cast m.isLt
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        exact_mod_cast hq
      · intro h0
        simp [h0]
    by_cases hm0 : m.val = 0
    · simp [hm0]
    · simp [hdvd, hm0]
  rw [Finset.sum_congr rfl fun m _ => hinner m]
  let m0 : Fin N := ⟨0, by omega⟩
  have hsingle :
      (∑ m : Fin N,
        if m.val = 0 then
          (N : ℂ) * (Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U.1).re)) : ℂ)
        else 0) =
        (N : ℂ) * (Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U.1).re)) : ℂ) := by
    rw [Finset.sum_eq_single m0]
    · simp [m0]
    · intro m _ hm
      have hne0 : m.val ≠ 0 := fun h => hm (Fin.ext h)
      simp [hne0]
    · intro hnot
      exact absurd (Finset.mem_univ m0) hnot
  rw [hsingle]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp [hN0]

/-- **(Part B.ii) Exact `ℤ_N` Center Equivariance**: multiplying `U` by `centerElement N hN m`
    multiplies `centerMode N hN β k U` by `centerPhase N (k.val * m)`. -/
theorem centerMode_centerElement_mul {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (k : ZMod N) (m : ℤ)
    (U : SUN N) :
    centerMode N hN β k (CenterVortices.centerElement N hN m * U) =
      CenterVortices.centerPhase N ((k.val : ℤ) * m) * centerMode N hN β k U := by
  have : NeZero N := ⟨by omega⟩
  unfold centerMode
  rw [← mul_assoc, mul_comm (CenterVortices.centerPhase N ((k.val : ℤ) * m)) ((N : ℂ))⁻¹,
    mul_assoc]
  apply congrArg (((N : ℂ))⁻¹ * ·)
  rw [Finset.mul_sum]
  let e : Fin N ≃ Fin N :=
    (zmodEquivFin N).symm.trans ((Equiv.addRight (m : ZMod N)).trans (zmodEquivFin N))
  refine Fintype.sum_equiv e _ _ fun j => ?_
  have hmod : ((e j).val : ℤ) ≡ (j.val : ℤ) + m [ZMOD (N : ℤ)] := by
    have hval : ((e j).val : ZMod N) = ((j.val : ℤ) + m : ZMod N) := by
      have h2 : (e j).val = (((j.val : ZMod N) + (m : ZMod N))).val := rfl
      rw [h2, ZMod.natCast_zmod_val]
      push_cast
      rfl
    have hcast : (((e j).val : ℤ) : ZMod N) = (((j.val : ℤ) + m : ℤ) : ZMod N) := by
      simpa using hval
    exact (ZMod.intCast_eq_intCast_iff _ _ N).mp hcast
  have hcel :
      CenterVortices.centerElement N hN (j.val : ℤ) * (CenterVortices.centerElement N hN m * U) =
        CenterVortices.centerElement N hN ((e j).val : ℤ) * U := by
    rw [← mul_assoc, ← CenterVortices.centerElement_add]
    rw [CenterVortices.centerElement_eq_of_modEq N hN hmod.symm]
  have hphase :
      CenterVortices.centerPhase N (-(k.val : ℤ) * (j.val : ℤ)) =
        CenterVortices.centerPhase N ((k.val : ℤ) * m) *
          CenterVortices.centerPhase N (-(k.val : ℤ) * ((e j).val : ℤ)) := by
    rw [← CenterVortices.centerPhase_add]
    refine CenterVortices.centerPhase_eq_of_modEq hN ?_
    have hmul : (-(k.val : ℤ)) * ((e j).val : ℤ) ≡ (-(k.val : ℤ)) * ((j.val : ℤ) + m) [ZMOD (N : ℤ)] :=
      hmod.mul_left (-(k.val : ℤ))
    have hadd : (k.val : ℤ) * m + (-(k.val : ℤ)) * ((e j).val : ℤ) ≡
        (k.val : ℤ) * m + (-(k.val : ℤ)) * ((j.val : ℤ) + m) [ZMOD (N : ℤ)] :=
      hmul.add_left ((k.val : ℤ) * m)
    have hsimp : (k.val : ℤ) * m + (-(k.val : ℤ)) * ((j.val : ℤ) + m) =
        -(k.val : ℤ) * (j.val : ℤ) := by ring
    rw [hsimp] at hadd
    exact hadd.symm
  rw [hcel, hphase, mul_assoc]

private lemma singleWeight_bounds {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (V : SUN N) :
    0 ≤ Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace V.1).re)) ∧
      Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace V.1).re)) ≤ 1 ∧
      |Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace V.1).re)) - 1| ≤ 2 * β := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hlow, hhigh⟩ := CenterVortices.sun_trace_re_bounds V
  have h1 : ((1 : ℝ) / (N : ℝ)) * (Matrix.trace V.1).re ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hNpos]
    linarith
  have h2 : -1 ≤ ((1 : ℝ) / (N : ℝ)) * (Matrix.trace V.1).re := by
    rw [one_div, le_inv_mul_iff₀ hNpos]
    linarith
  set s : ℝ := 1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace V.1).re
  have hs0 : 0 ≤ s := by linarith
  have hs2 : s ≤ 2 := by linarith
  have hx0 : 0 ≤ β * s := mul_nonneg hβ hs0
  have hx2 : β * s ≤ 2 * β := by nlinarith
  have hexp_le : Real.exp (-β * s) ≤ 1 := by
    calc Real.exp (-β * s) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hexp_ge : -β * s + 1 ≤ Real.exp (-β * s) := Real.add_one_le_exp (-β * s)
  refine ⟨(Real.exp_pos _).le, hexp_le, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Uniform bound `‖centerMode N hN β k U‖ ≤ 1` for every charge `k : ZMod N` and `β ≥ 0`. -/
theorem norm_centerMode_le_one {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (k : ZMod N) (U : SUN N) :
    ‖centerMode N hN β k U‖ ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold centerMode
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ *
        ‖∑ m : Fin N,
          CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ)) *
            (Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) *
              (Matrix.trace (CenterVortices.centerElement N hN (m.val : ℤ) * U).1).re)) : ℂ)‖
      ≤ (N : ℝ)⁻¹ *
        ∑ m : Fin N,
          ‖CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ)) *
            (Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) *
              (Matrix.trace (CenterVortices.centerElement N hN (m.val : ℤ) * U).1).re)) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _m : Fin N, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hNpos.le)
        rw [norm_mul, CenterVortices.centerPhase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
        obtain ⟨h0, h1, _⟩ :=
          singleWeight_bounds hN hβ (CenterVortices.centerElement N hN (m.val : ℤ) * U)
        rw [abs_of_nonneg h0]
        exact h1
    _ = 1 := by
        simp [inv_mul_cancel₀ hNpos.ne']

/-- **(Part B.iii) Exact Strong-Coupling `O(β)` Decay for Every Non-Zero Center Charge `k ≠ 0`**:
    for `1 ≤ N`, `0 ≤ β`, and `k ≠ 0` in `ZMod N`, `‖centerMode N hN β k U‖ ≤ 2 * β`. -/
theorem norm_centerMode_le_two_mul_beta {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {k : ZMod N} (hk : k ≠ 0) (U : SUN N) :
    ‖centerMode N hN β k U‖ ≤ 2 * β := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hkval_pos : 0 < k.val := by
    by_contra h0
    have hv : k.val = 0 := by omega
    exact hk (by rw [← ZMod.natCast_zmod_val k, hv]; simp)
  have hkval_lt : k.val < N := ZMod.val_lt k
  have hndvd : ¬ ((N : ℤ) ∣ -(k.val : ℤ)) := by
    rintro ⟨q, hq⟩
    have h1 : 0 < (k.val : ℤ) := by exact_mod_cast hkval_pos
    have h2 : (k.val : ℤ) < (N : ℤ) := by exact_mod_cast hkval_lt
    have hq_lt : q < 0 := by nlinarith
    have hq_le : q ≤ -1 := by omega
    nlinarith
  have hsum0 : (∑ m : Fin N, CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ))) = 0 := by
    rw [sum_centerPhase_fin hN (-(k.val : ℤ))]
    simp only [hndvd, ↓reduceIte]
  have hsub :
      centerMode N hN β k U =
        ((N : ℂ))⁻¹ *
          ∑ m : Fin N,
            CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ)) *
              ((Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) *
                (Matrix.trace (CenterVortices.centerElement N hN (m.val : ℤ) * U).1).re)) - 1 : ℝ) : ℂ) := by
    unfold centerMode
    congr 1
    have :
        (∑ m : Fin N,
          CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ)) *
            ((Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) *
              (Matrix.trace (CenterVortices.centerElement N hN (m.val : ℤ) * U).1).re)) - 1 : ℝ) : ℂ)) =
        (∑ m : Fin N,
          CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ)) *
            (Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) *
              (Matrix.trace (CenterVortices.centerElement N hN (m.val : ℤ) * U).1).re)) : ℂ)) -
        (∑ m : Fin N, CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      ring
    rw [this, hsum0, sub_zero]
  rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ *
        ‖∑ m : Fin N,
          CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ)) *
            ((Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) *
              (Matrix.trace (CenterVortices.centerElement N hN (m.val : ℤ) * U).1).re)) - 1 : ℝ) : ℂ)‖
      ≤ (N : ℝ)⁻¹ *
        ∑ m : Fin N,
          ‖CenterVortices.centerPhase N (-(k.val : ℤ) * (m.val : ℤ)) *
            ((Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) *
              (Matrix.trace (CenterVortices.centerElement N hN (m.val : ℤ) * U).1).re)) - 1 : ℝ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _m : Fin N, (2 * β) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hNpos.le)
        rw [norm_mul, CenterVortices.centerPhase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (singleWeight_bounds hN hβ (CenterVortices.centerElement N hN (m.val : ℤ) * U)).2.2
    _ = 2 * β := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-- Exact finite-volume `ℤ_N` center-charge Fourier expansion of `boxWilsonWeight β Λ U`. -/
theorem boxWilsonWeight_eq_sum_centerMode {N : ℕ} [NeZero N] (hN : 1 ≤ N)
    (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) :
    ((boxWilsonWeight β Λ U : ℂ)) =
      ∑ κ : (Λ.boxPlaquettes → ZMod N),
        ∏ p ∈ Λ.boxPlaquettes.attach,
          centerMode N hN β (κ p) (plaquetteHolonomy (extendBoxConfig U) p.1) := by
  have hprod :
      ((boxWilsonWeight β Λ U : ℂ)) =
        ∏ p ∈ Λ.boxPlaquettes,
          (Real.exp (-β * wilsonPlaquetteDensity (extendBoxConfig U) p) : ℂ) := by
    unfold boxWilsonWeight wilsonAction
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    congr 1
    ring
  rw [hprod]
  have hattach :
      (∏ p ∈ Λ.boxPlaquettes,
          (Real.exp (-β * wilsonPlaquetteDensity (extendBoxConfig U) p) : ℂ)) =
        ∏ p : Λ.boxPlaquettes,
          (∑ k : ZMod N, centerMode N hN β k (plaquetteHolonomy (extendBoxConfig U) p.1)) := by
    rw [← Finset.prod_attach Λ.boxPlaquettes]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact (sum_centerMode hN β (plaquetteHolonomy (extendBoxConfig U) p.1)).symm
  rw [hattach, Fintype.prod_sum]
  rfl

/-! ### Continuity, Interior Rectangle Links & `Measure.pi` Center-Selection Vanishing Rule -/

lemma continuous_centerMode {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (k : ZMod N) :
    Continuous (centerMode N hN β k) := by
  unfold centerMode
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun m _ => ?_)
  refine continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_))
  have hhol : Continuous (fun U : SUN N =>
      (CenterVortices.centerElement N hN (m.val : ℤ) * U).1) :=
    continuous_subtype_val.comp (continuous_const.mul continuous_id)
  have htr : Continuous (fun U : SUN N =>
      Matrix.trace (CenterVortices.centerElement N hN (m.val : ℤ) * U).1) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hhol)
  exact continuous_const.mul
    (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp htr)))

private lemma continuous_walkPositive_box {N : ℕ} {Λ : SymmetricBox} (x : Site) (μ : Fin 4) :
    ∀ k : ℕ, Continuous (fun U : FiniteBoxConfig N Λ => walkPositive (extendBoxConfig U) x μ k)
  | 0 => continuous_const
  | k + 1 =>
      (continuous_walkPositive_box x μ k).mul
        (CenterVortices.continuous_extendBoxConfig_apply
          ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩)

lemma continuous_rectangularWilsonLoop_box {N : ℕ} {Λ : SymmetricBox}
    (x : Site) (μ : Fin 4) (R T : ℕ) :
    Continuous (fun U : FiniteBoxConfig N Λ =>
      rectangularWilsonLoop (extendBoxConfig U) x μ R T) := by
  unfold rectangularWilsonLoop
  have hhol : Continuous (fun U : FiniteBoxConfig N Λ =>
      (walkPositive (extendBoxConfig U) x μ R *
        walkPositive (extendBoxConfig U) (fun ν => x ν + (R : ℤ) * unitStep μ ν) 0 T *
        (walkPositive (extendBoxConfig U) (fun ν => x ν + (T : ℤ) * unitStep 0 ν) μ R)⁻¹ *
        (walkPositive (extendBoxConfig U) x 0 T)⁻¹).1) := by
    refine continuous_subtype_val.comp ?_
    exact (((continuous_walkPositive_box x μ R).mul
      (continuous_walkPositive_box _ 0 T)).mul
      (continuous_walkPositive_box _ μ R).inv).mul
      (continuous_walkPositive_box x 0 T).inv
  simp only [Matrix.trace, Matrix.diag_apply]
  exact continuous_finsetSum Finset.univ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hhol)

private lemma walkPositive_eq_of_eq_on_links {N : ℕ} {U₁ U₂ : GaugeConfig N}
    (x : Site) (μ : Fin 4) :
    ∀ k : ℕ,
      (∀ j < k, U₁ ⟨fun ν => x ν + (j : ℤ) * unitStep μ ν, μ⟩ =
        U₂ ⟨fun ν => x ν + (j : ℤ) * unitStep μ ν, μ⟩) →
      walkPositive U₁ x μ k = walkPositive U₂ x μ k
  | 0, _ => rfl
  | k + 1, h => by
      simp only [walkPositive]
      rw [walkPositive_eq_of_eq_on_links x μ k (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        h k (Nat.lt_succ_self k)]

private lemma rectSite_shift_μ (x : Site) (μ : Fin 4) (r t : ℕ) :
    shiftSite (CenterVortices.rectSite x μ r t) μ = CenterVortices.rectSite x μ (r + 1) t := by
  funext ν
  simp [shiftSite, CenterVortices.rectSite, Nat.cast_add]
  ring

private lemma rectSite_shift_zero (x : Site) (μ : Fin 4) (r t : ℕ) :
    shiftSite (CenterVortices.rectSite x μ r t) 0 = CenterVortices.rectSite x μ r (t + 1) := by
  funext ν
  simp [shiftSite, CenterVortices.rectSite, Nat.cast_add]
  ring

/-- Every boundary link of an interior `R × T` rectangle (`Λ.rectInBox x μ R T`) belongs to
    `Λ.boxLinks`. -/
lemma rectInBox_links_mem {Λ : SymmetricBox} {x : Site} {μ : Fin 4} {R T : ℕ}
    (hrect : Λ.rectInBox x μ R T) :
    (∀ r < R, (⟨CenterVortices.rectSite x μ r 0, μ⟩ : Link) ∈ Λ.boxLinks) ∧
    (∀ t < T, (⟨CenterVortices.rectSite x μ R t, 0⟩ : Link) ∈ Λ.boxLinks) ∧
    (∀ r < R, (⟨CenterVortices.rectSite x μ r T, μ⟩ : Link) ∈ Λ.boxLinks) ∧
    (∀ t < T, (⟨CenterVortices.rectSite x μ 0 t, 0⟩ : Link) ∈ Λ.boxLinks) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [CenterVortices.mem_boxLinks_iff, rectSite_shift_μ]
    exact ⟨hrect.2 r 0 (le_of_lt hr) (Nat.zero_le T), hrect.2 (r + 1) 0 hr (Nat.zero_le T)⟩
  · intro t ht
    rw [CenterVortices.mem_boxLinks_iff, rectSite_shift_zero]
    exact ⟨hrect.2 R t (le_refl R) (le_of_lt ht), hrect.2 R (t + 1) (le_refl R) ht⟩
  · intro r hr
    rw [CenterVortices.mem_boxLinks_iff, rectSite_shift_μ]
    exact ⟨hrect.2 r T (le_of_lt hr) (le_refl T), hrect.2 (r + 1) T hr (le_refl T)⟩
  · intro t ht
    rw [CenterVortices.mem_boxLinks_iff, rectSite_shift_zero]
    exact ⟨hrect.2 0 t (Nat.zero_le R) (le_of_lt ht), hrect.2 0 (t + 1) (Nat.zero_le R) ht⟩

/-- Under `Λ.rectInBox x μ R T`, applying `finiteCenterShift` inside `Λ` multiplies the
    rectangular Wilson loop by the exact center phase `centerPhase N (rectLoopCenterFlux c x μ R T)`. -/
lemma rectangularWilsonLoop_extendBoxConfig_finiteCenterShift {N : ℕ} (hN : 1 ≤ N)
    {Λ : SymmetricBox} {x : Site} {μ : Fin 4} {R T : ℕ}
    (hrect : Λ.rectInBox x μ R T) (c : Link → ℤ) (U : FiniteBoxConfig N Λ) :
    rectangularWilsonLoop (extendBoxConfig (CenterVortices.finiteCenterShift hN c U)) x μ R T =
      CenterVortices.centerPhase N (CenterVortices.rectLoopCenterFlux c x μ R T) *
        rectangularWilsonLoop (extendBoxConfig U) x μ R T := by
  obtain ⟨hbot, hright, htop, hleft⟩ := rectInBox_links_mem hrect
  have hagree :
      rectangularWilsonLoop (extendBoxConfig (CenterVortices.finiteCenterShift hN c U)) x μ R T =
        rectangularWilsonLoop (CenterVortices.centerShiftConfig hN c (extendBoxConfig U)) x μ R T := by
    unfold rectangularWilsonLoop
    dsimp only
    have hw1 :
        walkPositive (extendBoxConfig (CenterVortices.finiteCenterShift hN c U)) x μ R =
          walkPositive (CenterVortices.centerShiftConfig hN c (extendBoxConfig U)) x μ R := by
      refine walkPositive_eq_of_eq_on_links x μ R fun r hr => ?_
      have hmem : (⟨fun ν => x ν + (r : ℤ) * unitStep μ ν, μ⟩ : Link) ∈ Λ.boxLinks := by
        simpa [rectSite_zero_t] using hbot r hr
      exact CenterVortices.extendBoxConfig_finiteCenterShift_of_mem hN c U hmem
    have hw2 :
        walkPositive (extendBoxConfig (CenterVortices.finiteCenterShift hN c U))
            (fun ν => x ν + (R : ℤ) * unitStep μ ν) 0 T =
          walkPositive (CenterVortices.centerShiftConfig hN c (extendBoxConfig U))
            (fun ν => x ν + (R : ℤ) * unitStep μ ν) 0 T := by
      refine walkPositive_eq_of_eq_on_links _ 0 T fun t ht => ?_
      have hmem :
          (⟨fun ν => x ν + (R : ℤ) * unitStep μ ν + (t : ℤ) * unitStep 0 ν, 0⟩ : Link) ∈
            Λ.boxLinks := by
        simpa [rectSite_R_t] using hright t ht
      exact CenterVortices.extendBoxConfig_finiteCenterShift_of_mem hN c U hmem
    have hw3 :
        walkPositive (extendBoxConfig (CenterVortices.finiteCenterShift hN c U))
            (fun ν => x ν + (T : ℤ) * unitStep 0 ν) μ R =
          walkPositive (CenterVortices.centerShiftConfig hN c (extendBoxConfig U))
            (fun ν => x ν + (T : ℤ) * unitStep 0 ν) μ R := by
      refine walkPositive_eq_of_eq_on_links _ μ R fun r hr => ?_
      have hmem :
          (⟨fun ν => x ν + (T : ℤ) * unitStep 0 ν + (r : ℤ) * unitStep μ ν, μ⟩ : Link) ∈
            Λ.boxLinks := by
        simpa [rectSite_r_T] using htop r hr
      exact CenterVortices.extendBoxConfig_finiteCenterShift_of_mem hN c U hmem
    have hw4 :
        walkPositive (extendBoxConfig (CenterVortices.finiteCenterShift hN c U)) x 0 T =
          walkPositive (CenterVortices.centerShiftConfig hN c (extendBoxConfig U)) x 0 T := by
      refine walkPositive_eq_of_eq_on_links x 0 T fun t ht => ?_
      have hmem : (⟨fun ν => x ν + (t : ℤ) * unitStep 0 ν, 0⟩ : Link) ∈ Λ.boxLinks := by
        simpa [rectSite_zero_r] using hleft t ht
      exact CenterVortices.extendBoxConfig_finiteCenterShift_of_mem hN c U hmem
    rw [hw1, hw2, hw3, hw4]
  rw [hagree]
  exact CenterVortices.rectangularWilsonLoop_centerShiftConfig hN c (extendBoxConfig U) x μ R T

/-- For any link `l ∉ Λ.boxLinks`, both `boxChainBoundary Λ κ l` and (under `Λ.rectInBox`)
    `rectLoopBoundary N x μ R T l` vanish identically. -/
lemma boxChainBoundary_add_rectLoopBoundary_eq_zero_of_notMem {N : ℕ}
    {Λ : SymmetricBox} {x : Site} {μ : Fin 4} {R T : ℕ}
    (hrect : Λ.rectInBox x μ R T) (κ : Plaquette → ZMod N) {l : Link}
    (hl : l ∉ Λ.boxLinks) :
    boxChainBoundary Λ κ l + rectLoopBoundary N x μ R T l = 0 := by
  have h1 : boxChainBoundary Λ κ l = 0 := by
    unfold boxChainBoundary
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨hl1, hl2, hl3, hl4⟩ := CenterVortices.boxPlaquettes_links_mem hp
    have hnot : l ∉ LatticeAnimals.plaquetteBoundaryLinks p := by
      unfold LatticeAnimals.plaquetteBoundaryLinks
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hl (h ▸ hl1), fun h => hl (h ▸ hl2),
        fun h => hl (h ▸ hl3), fun h => hl (h ▸ hl4)⟩
    rw [plaquetteIncidence_eq_zero_of_notMem N hnot, mul_zero]
  have h2 : rectLoopBoundary N x μ R T l = 0 := by
    obtain ⟨hbot, hright, htop, hleft⟩ := rectInBox_links_mem hrect
    unfold rectLoopBoundary
    have s1 : (∑ r ∈ Finset.range R,
        if l = ⟨CenterVortices.rectSite x μ r 0, μ⟩ then (1 : ZMod N) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hne : l ≠ ⟨CenterVortices.rectSite x μ r 0, μ⟩ :=
          fun h => hl (h ▸ hbot r (Finset.mem_range.mp hr))
        simp [hne]
    have s2 : (∑ t ∈ Finset.range T,
        if l = ⟨CenterVortices.rectSite x μ R t, 0⟩ then (1 : ZMod N) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have hne : l ≠ ⟨CenterVortices.rectSite x μ R t, 0⟩ :=
          fun h => hl (h ▸ hright t (Finset.mem_range.mp ht))
        simp [hne]
    have s3 : (∑ r ∈ Finset.range R,
        if l = ⟨CenterVortices.rectSite x μ r T, μ⟩ then (1 : ZMod N) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hne : l ≠ ⟨CenterVortices.rectSite x μ r T, μ⟩ :=
          fun h => hl (h ▸ htop r (Finset.mem_range.mp hr))
        simp [hne]
    have s4 : (∑ t ∈ Finset.range T,
        if l = ⟨CenterVortices.rectSite x μ 0 t, 0⟩ then (1 : ZMod N) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have hne : l ≠ ⟨CenterVortices.rectSite x μ 0 t, 0⟩ :=
          fun h => hl (h ▸ hleft t (Finset.mem_range.mp ht))
        simp [hne]
    rw [s1, s2, s3, s4]
    ring
  rw [h1, h2, add_zero]

private lemma centerPhase_finset_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℤ) :
    CenterVortices.centerPhase N (∑ i ∈ s, f i) =
      ∏ i ∈ s, CenterVortices.centerPhase N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, CenterVortices.centerPhase_add, ih]

/-- **(Part B.iv) Exact `Measure.pi` Haar Center-Selection Vanishing Rule**:
    for any `Λ : SymmetricBox` containing the `R × T` Wilson loop (`Λ.rectInBox x μ R T`) and
    any `ℤ_N` plaquette charge assignment `κ : Plaquette → ZMod N`, if there exists a link
    `l₀ ∈ Λ.boxLinks` where `boxChainBoundary Λ κ l₀ + rectLoopBoundary N x μ R T l₀ ≠ 0`,
    then the product Haar integral of `(∏ p, centerMode (κ p) U_p) * W(R, T)` vanishes identically. -/
theorem integral_prod_centerMode_mul_rectLoop_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (β : ℝ) (Λ : SymmetricBox) (x : Site) (μ : Fin 4) (R T : ℕ)
    (hrect : Λ.rectInBox x μ R T) (κ : Plaquette → ZMod N)
    (hviol : ∃ l ∈ Λ.boxLinks, boxChainBoundary Λ κ l + rectLoopBoundary N x μ R T l ≠ 0) :
    (∫ U : FiniteBoxConfig N Λ,
        (∏ p ∈ Λ.boxPlaquettes,
          centerMode N hN β (κ p) (plaquetteHolonomy (extendBoxConfig U) p)) *
          rectangularWilsonLoop (extendBoxConfig U) x μ R T
        ∂(MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) = 0 := by
  obtain ⟨l₀, _hl₀, hbdy_ne⟩ := hviol
  let c : Link → ℤ := fun l => if l = l₀ then 1 else 0
  let μpi := MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
  let F : FiniteBoxConfig N Λ → ℂ := fun U =>
    (∏ p ∈ Λ.boxPlaquettes,
      centerMode N hN β (κ p) (plaquetteHolonomy (extendBoxConfig U) p)) *
      rectangularWilsonLoop (extendBoxConfig U) x μ R T
  let E : ℤ :=
    (∑ p ∈ Λ.boxPlaquettes, ((κ p).val : ℤ) * CenterVortices.linkCoboundary c p) +
      CenterVortices.rectLoopCenterFlux c x μ R T
  have hF_shift : ∀ U : FiniteBoxConfig N Λ,
      F (CenterVortices.finiteCenterShift hN c U) =
        CenterVortices.centerPhase N E * F U := by
    intro U
    dsimp only [F, E]
    have hprod :
        (∏ p ∈ Λ.boxPlaquettes,
            centerMode N hN β (κ p)
              (plaquetteHolonomy (extendBoxConfig (CenterVortices.finiteCenterShift hN c U)) p)) =
          CenterVortices.centerPhase N
              (∑ p ∈ Λ.boxPlaquettes, ((κ p).val : ℤ) * CenterVortices.linkCoboundary c p) *
            (∏ p ∈ Λ.boxPlaquettes,
              centerMode N hN β (κ p) (plaquetteHolonomy (extendBoxConfig U) p)) := by
      rw [centerPhase_finset_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [CenterVortices.plaquetteHolonomy_extendBoxConfig_finiteCenterShift hN c U hp,
        centerMode_centerElement_mul]
    rw [hprod, rectangularWilsonLoop_extendBoxConfig_finiteCenterShift hN hrect c U,
      CenterVortices.centerPhase_add]
    ring
  have hF_cont : Continuous F := by
    refine (continuous_finsetProd Λ.boxPlaquettes fun p _ => ?_).mul
      (continuous_rectangularWilsonLoop_box x μ R T)
    exact (continuous_centerMode hN β (κ p)).comp
      (CenterVortices.continuous_plaquetteHolonomy_box p)
  have hmp : MeasurePreserving (CenterVortices.finiteCenterShift hN (Λ := Λ) c) μpi μpi :=
    CenterVortices.measurePreserving_finiteCenterShift hN Λ c
  have hint_eq : (∫ U, F U ∂μpi) = CenterVortices.centerPhase N E * (∫ U, F U ∂μpi) := by
    calc (∫ U, F U ∂μpi)
        = ∫ U, F U ∂(Measure.map (CenterVortices.finiteCenterShift hN c) μpi) := by
            rw [hmp.map_eq]
      _ = ∫ U, F (CenterVortices.finiteCenterShift hN c U) ∂μpi :=
            MeasureTheory.integral_map hmp.measurable.aemeasurable
              (by rw [hmp.map_eq]; exact hF_cont.aestronglyMeasurable)
      _ = ∫ U, CenterVortices.centerPhase N E * F U ∂μpi := by
            simp_rw [hF_shift]
      _ = CenterVortices.centerPhase N E * (∫ U, F U ∂μpi) :=
            MeasureTheory.integral_const_mul _ _
  have hE_cast : (E : ZMod N) = boxChainBoundary Λ κ l₀ + rectLoopBoundary N x μ R T l₀ := by
    have : NeZero N := ⟨by omega⟩
    dsimp only [E]
    push_cast
    rw [rectLoopCenterFlux_dirac_cast N x μ R T l₀]
    congr 1
    unfold boxChainBoundary
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ZMod.natCast_zmod_val, linkCoboundary_dirac_cast N p l₀]
  have hphase_ne : CenterVortices.centerPhase N E ≠ 1 := by
    intro h1
    have hdvd : (N : ℤ) ∣ E := (centerPhase_eq_one_iff hN E).mp h1
    have hE0 : (E : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd E N).mpr hdvd
    exact hbdy_ne (hE_cast.symm.trans hE0)
  have hfactor : (1 - CenterVortices.centerPhase N E) * (∫ U, F U ∂μpi) = 0 := by
    linear_combination hint_eq
  have hne0 : 1 - CenterVortices.centerPhase N E ≠ 0 := sub_ne_zero.mpr hphase_ne.symm
  exact (mul_eq_zero.mp hfactor).resolve_left hne0

/-- **Combined Spanning-Surface Selection Theorem on `SymmetricBox`**:
    if the center-charge mode integral for `κ` against `W(R, T)` inside `Λ` is non-zero,
    then the non-zero support of `κ` in `Λ.boxPlaquettes` has cardinality at least `R * T`. -/
theorem area_le_card_support_of_integral_ne_zero {N : ℕ} (hN : 2 ≤ N)
    (β : ℝ) (Λ : SymmetricBox) (x : Site) (μ : Fin 4) (R T : ℕ)
    (hrect : Λ.rectInBox x μ R T) (κ : Plaquette → ZMod N)
    (hne : (∫ U : FiniteBoxConfig N Λ,
        (∏ p ∈ Λ.boxPlaquettes,
          centerMode N (by omega) β (κ p) (plaquetteHolonomy (extendBoxConfig U) p)) *
          rectangularWilsonLoop (extendBoxConfig U) x μ R T
        ∂(MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) ≠ 0) :
    R * T ≤ (Λ.boxPlaquettes.filter (fun p => κ p ≠ 0)).card := by
  have hbdy : ∀ l : Link, boxChainBoundary Λ κ l + rectLoopBoundary N x μ R T l = 0 := by
    intro l
    by_cases hl : l ∈ Λ.boxLinks
    · by_contra hne0
      exact hne (integral_prod_centerMode_mul_rectLoop_eq_zero (by omega) β Λ x μ R T hrect κ
        ⟨l, hl, hne0⟩)
    · exact boxChainBoundary_add_rectLoopBoundary_eq_zero_of_notMem hrect κ hl
  exact box_zn_minimal_spanning_area hN Λ κ x μ hrect.1 R T hbdy

/-- **Gap `YM-MS01` (`Stmt_ZNMinimalSpanningArea`)**:
    Exact `ℤ_N` Minimal Spanning-Surface Area Law and Center-Charge Fourier Decomposition
    for 4D `SU(N)` Lattice Yang–Mills Theory:
    (1) **Exact `ℤ_N` Homology Area Lower Bound**: for every `N ≥ 2`, finite set
        `S : Finset OrderedPlaquette`, and `ℤ_N` 2-chain `κ`, `∂κ + ∂W = 0` forces
        `R * T ≤ (S.filter (fun p => κ p ≠ 0)).card` and `R * T ≤ S.card`.
    (2) **Exact Center-Charge Fourier Reconstruction**: summing `centerMode N hN β k U` over
        `k : ZMod N` recovers `exp(-β (1 - (1/N) Re Tr(U)))`.
    (3) **Exact Center Equivariance & Strong-Coupling `O(β)` Decay**:
        `centerMode` transforms with phase `centerPhase N (k.val * m)` under `centerElement`,
        obeys `‖centerMode‖ ≤ 1` for all `k`, and obeys `‖centerMode‖ ≤ 2 * β` for all `k ≠ 0`.
    (4) **Exact `Measure.pi` Center-Selection Vanishing Rule & Box Area Corollary**:
        on any `SymmetricBox Λ` with `Λ.rectInBox x μ R T`, any boundary violation forces the
        product Haar integral against `W(R, T)` to vanish; contrapositively, every non-vanishing
        charge sector has support size `≥ R * T`. -/
def Stmt_ZNMinimalSpanningArea : Prop :=
  (∀ (N : ℕ), 2 ≤ N →
    ∀ (S : Finset LatticeAnimals.OrderedPlaquette)
      (κ : LatticeAnimals.OrderedPlaquette → ZMod N)
      (x : Site) (μ : Fin 4) (R T : ℕ),
      μ ≠ 0 →
      (∀ l : Link, chainBoundary S κ l + rectLoopBoundary N x μ R T l = 0) →
      R * T ≤ (S.filter (fun p => κ p ≠ 0)).card ∧ R * T ≤ S.card) ∧
  (∀ (N : ℕ) [NeZero N] (hN : 2 ≤ N) (β : ℝ) (U : SUN N),
    (∑ k : ZMod N, centerMode N (by omega) β k U) =
      (Real.exp (-β * (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U.1).re)) : ℂ)) ∧
  (∀ (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (k : ZMod N) (U : SUN N),
    (∀ m : ℤ,
      centerMode N (by omega) β k (CenterVortices.centerElement N (by omega) m * U) =
        CenterVortices.centerPhase N ((k.val : ℤ) * m) * centerMode N (by omega) β k U) ∧
    (0 ≤ β → ‖centerMode N (by omega) β k U‖ ≤ 1) ∧
    (0 ≤ β → k ≠ 0 → ‖centerMode N (by omega) β k U‖ ≤ 2 * β)) ∧
  (∀ (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (Λ : SymmetricBox)
      (x : Site) (μ : Fin 4) (R T : ℕ),
    Λ.rectInBox x μ R T →
    ∀ (κ : Plaquette → ZMod N),
      ((∃ l ∈ Λ.boxLinks, boxChainBoundary Λ κ l + rectLoopBoundary N x μ R T l ≠ 0) →
        (∫ U : FiniteBoxConfig N Λ,
          (∏ p ∈ Λ.boxPlaquettes,
            centerMode N (by omega) β (κ p) (plaquetteHolonomy (extendBoxConfig U) p)) *
            rectangularWilsonLoop (extendBoxConfig U) x μ R T
          ∂(MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) = 0) ∧
      ((∫ U : FiniteBoxConfig N Λ,
          (∏ p ∈ Λ.boxPlaquettes,
            centerMode N (by omega) β (κ p) (plaquetteHolonomy (extendBoxConfig U) p)) *
            rectangularWilsonLoop (extendBoxConfig U) x μ R T
          ∂(MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) ≠ 0 →
        R * T ≤ (Λ.boxPlaquettes.filter (fun p => κ p ≠ 0)).card))

theorem zn_minimal_spanning_area_and_fourier : Stmt_ZNMinimalSpanningArea := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN S κ x μ R T hμ hbdy
    exact zn_minimal_spanning_area hN S κ x μ hμ R T hbdy
  · intro N _ hN β U
    exact sum_centerMode (by omega) β U
  · intro N hN β k U
    exact ⟨fun m => centerMode_centerElement_mul (by omega) β k m U,
      fun hβ => norm_centerMode_le_one (by omega) hβ k U,
      fun hβ hk => norm_centerMode_le_two_mul_beta (by omega) hβ hk U⟩
  · intro N hN β Λ x μ R T hrect κ
    exact ⟨fun hviol => integral_prod_centerMode_mul_rectLoop_eq_zero (by omega) β Λ x μ R T hrect κ hviol,
      fun hne => area_le_card_support_of_integral_ne_zero hN β Λ x μ R T hrect κ hne⟩


/-! ## 3. Connected-Cluster Euclidean Time-Separation Lower Bound (`YM-MS02`) -/

/-- Every boundary link `l` of an elementary plaquette `p` has time coordinate
    `l.site 0 ∈ {p.site 0, p.site 0 + 1}`. -/
lemma plaquetteBoundaryLink_site_zero_bounds {p : Plaquette} {l : Link}
    (hl : l ∈ LatticeAnimals.plaquetteBoundaryLinks p) :
    p.site 0 ≤ l.site 0 ∧ l.site 0 ≤ p.site 0 + 1 := by
  unfold LatticeAnimals.plaquetteBoundaryLinks at hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · simp
  · simp only [shiftSite, unitStep]
    split_ifs <;> omega
  · simp only [shiftSite, unitStep]
    split_ifs <;> omega
  · simp

/-- Every boundary link `l` of a spatial plaquette `p` (`p.dir1 ≠ 0`, `p.dir2 ≠ 0`) lies in
    the exact time slice `l.site 0 = p.site 0`. -/
lemma spatial_plaquetteBoundaryLink_site_zero {p : Plaquette} {l : Link}
    (hd1 : p.dir1 ≠ 0) (hd2 : p.dir2 ≠ 0)
    (hl : l ∈ LatticeAnimals.plaquetteBoundaryLinks p) :
    l.site 0 = p.site 0 := by
  unfold LatticeAnimals.plaquetteBoundaryLinks at hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · rfl
  · simp [shiftSite, unitStep, hd1.symm]
  · simp [shiftSite, unitStep, hd2.symm]
  · rfl

/-- Any two elementary plaquettes sharing a boundary link differ in time anchor by at most `1`. -/
theorem abs_site_zero_sub_le_one_of_shared_link {p q : Plaquette}
    (hshared : (LatticeAnimals.plaquetteBoundaryLinks p ∩
        LatticeAnimals.plaquetteBoundaryLinks q).Nonempty) :
    |q.site 0 - p.site 0| ≤ 1 := by
  obtain ⟨l, hl⟩ := hshared
  rcases Finset.mem_inter.mp hl with ⟨hlp, hlq⟩
  obtain ⟨hp1, hp2⟩ := plaquetteBoundaryLink_site_zero_bounds hlp
  obtain ⟨hq1, hq2⟩ := plaquetteBoundaryLink_site_zero_bounds hlq
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- **(YM-MS02.a) 1-Step Euclidean Time Lipschitz Property of Plaquette Adjacency**:
    if `q ∈ orderedPlaquetteAdj p`, then `|q.1.site 0 - p.1.site 0| ≤ 1`. -/
theorem abs_site_zero_sub_le_one_of_adj {p q : LatticeAnimals.OrderedPlaquette}
    (hadj : q ∈ LatticeAnimals.orderedPlaquetteAdj p) :
    |q.1.site 0 - p.1.site 0| ≤ 1 :=
  abs_site_zero_sub_le_one_of_shared_link
    ((LatticeAnimals.mem_orderedPlaquetteAdj p q).mp hadj).2

/-- Discrete Intermediate Value Theorem along any connected cluster path: every integer time
    slice `k` between `u.1.site 0` and `v.1.site 0` is realized by some plaquette `r ∈ C`. -/
lemma exists_mem_site_zero_eq_of_path {C : Finset LatticeAnimals.OrderedPlaquette}
    {u v : LatticeAnimals.OrderedPlaquette}
    (hpath : Relation.ReflTransGen
      (fun a b => a ∈ C ∧ b ∈ C ∧ b ∈ LatticeAnimals.orderedPlaquetteAdj a) u v)
    (hu : u ∈ C) :
    ∀ k : ℤ, u.1.site 0 ≤ k → k ≤ v.1.site 0 → ∃ r ∈ C, r.1.site 0 = k := by
  induction hpath with
  | refl =>
      intro k hk1 hk2
      exact ⟨u, hu, by omega⟩
  | tail hab hbc ih =>
      rename_i b c
      intro k hk1 hk2
      have hlip : |c.1.site 0 - b.1.site 0| ≤ 1 :=
        abs_site_zero_sub_le_one_of_adj hbc.2.2
      have hbounds := abs_le.mp hlip
      by_cases hkc : k = c.1.site 0
      · exact ⟨c, hbc.2.1, hkc.symm⟩
      · exact ih k hk1 (by omega)

/-- Every integer in `[min (p.1.site 0) (q.1.site 0), max (p.1.site 0) (q.1.site 0)]` belongs
    to the time-coordinate projection `C.image (fun r => r.1.site 0)`. -/
lemma Icc_subset_image_site_zero_of_connected {C : Finset LatticeAnimals.OrderedPlaquette}
    (hconn : LatticeAnimals.IsConnectedCluster LatticeAnimals.orderedPlaquetteAdj C)
    {p q : LatticeAnimals.OrderedPlaquette} (hp : p ∈ C) (hq : q ∈ C) :
    Finset.Icc (min (p.1.site 0) (q.1.site 0)) (max (p.1.site 0) (q.1.site 0)) ⊆
      C.image (fun r => r.1.site 0) := by
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
  rw [Finset.mem_image]
  rcases le_total (p.1.site 0) (q.1.site 0) with hpq | hqp
  · rw [min_eq_left hpq] at hk1
    rw [max_eq_right hpq] at hk2
    exact exists_mem_site_zero_eq_of_path (hconn.2 p hp q hq) hp k hk1 hk2
  · rw [min_eq_right hqp] at hk1
    rw [max_eq_left hqp] at hk2
    exact exists_mem_site_zero_eq_of_path (hconn.2 q hq p hp) hq k hk1 hk2

/-- **(YM-MS02.b) Connected Cluster Time-Diameter Lower Bound**:
    for any connected 4D plaquette cluster `C` containing `p` and `q`,
    `|q.1.site 0 - p.1.site 0| + 1 ≤ (C.card : ℤ)`. -/
theorem connectedCluster_time_diameter_le_card {C : Finset LatticeAnimals.OrderedPlaquette}
    (hconn : LatticeAnimals.IsConnectedCluster LatticeAnimals.orderedPlaquetteAdj C)
    {p q : LatticeAnimals.OrderedPlaquette} (hp : p ∈ C) (hq : q ∈ C) :
    |q.1.site 0 - p.1.site 0| + 1 ≤ (C.card : ℤ) := by
  set a : ℤ := min (p.1.site 0) (q.1.site 0)
  set b : ℤ := max (p.1.site 0) (q.1.site 0)
  have hab : a ≤ b := min_le_max
  have hsub := Icc_subset_image_site_zero_of_connected hconn hp hq
  have hcard_nat : (Finset.Icc a b).card ≤ C.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard_int : ((Finset.Icc a b).card : ℤ) ≤ (C.card : ℤ) := by
    exact_mod_cast hcard_nat
  have hIcc : ((Finset.Icc a b).card : ℤ) = b - a + 1 := by
    rw [Int.card_Icc]
    have hnonneg : 0 ≤ b + 1 - a := by omega
    rw [Int.toNat_of_nonneg hnonneg]
    ring
  have habs : b - a = |q.1.site 0 - p.1.site 0| := by
    dsimp only [a, b]
    rcases le_total (p.1.site 0) (q.1.site 0) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by omega)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by omega)]
      ring
  linarith

/-- Any plaquette `q` sharing a boundary link with a spatial plaquette `p` (`p.dir1 ≠ 0`,
    `p.dir2 ≠ 0`) has time anchor `q.site 0 ∈ {p.site 0 - 1, p.site 0}`. -/
lemma spatial_touching_site_zero_bounds {p q : Plaquette}
    (hd1 : p.dir1 ≠ 0) (hd2 : p.dir2 ≠ 0)
    (hshared : (LatticeAnimals.plaquetteBoundaryLinks p ∩
        LatticeAnimals.plaquetteBoundaryLinks q).Nonempty) :
    p.site 0 - 1 ≤ q.site 0 ∧ q.site 0 ≤ p.site 0 := by
  obtain ⟨l, hl⟩ := hshared
  rcases Finset.mem_inter.mp hl with ⟨hlp, hlq⟩
  have hlp0 : l.site 0 = p.site 0 := spatial_plaquetteBoundaryLink_site_zero hd1 hd2 hlp
  obtain ⟨hq1, hq2⟩ := plaquetteBoundaryLink_site_zero_bounds hlq
  omega

/-- **(YM-MS02.c) Sharp Spatial Plaquette Time-Shift Separation Bound**:
    any connected 4D plaquette cluster `C` sharing a boundary link with a spatial plaquette `p`
    (`p.dir1 ≠ 0`, `p.dir2 ≠ 0`) and a boundary link with `timeShiftPlaquette n p` has cardinality
    at least `n` (`n ≤ C.card`, and hence `(n : ℤ) ≤ (C.card : ℤ) + 1`). -/
theorem connectedCluster_timeShift_spatial_card_ge (p : Plaquette) (n : ℕ)
    (C : Finset LatticeAnimals.OrderedPlaquette)
    (hd1 : p.dir1 ≠ 0) (hd2 : p.dir2 ≠ 0)
    (hconn : LatticeAnimals.IsConnectedCluster LatticeAnimals.orderedPlaquetteAdj C)
    (h1 : ∃ q ∈ C,
      (LatticeAnimals.plaquetteBoundaryLinks p ∩
        LatticeAnimals.plaquetteBoundaryLinks q.1).Nonempty)
    (h2 : ∃ q' ∈ C,
      (LatticeAnimals.plaquetteBoundaryLinks (timeShiftPlaquette n p) ∩
        LatticeAnimals.plaquetteBoundaryLinks q'.1).Nonempty) :
    n ≤ C.card ∧ (n : ℤ) ≤ (C.card : ℤ) + 1 := by
  obtain ⟨q, hqC, hq_touch⟩ := h1
  obtain ⟨q', hq'C, hq'_touch⟩ := h2
  obtain ⟨_, hq_le⟩ := spatial_touching_site_zero_bounds hd1 hd2 hq_touch
  have hd1' : (timeShiftPlaquette n p).dir1 ≠ 0 := hd1
  have hd2' : (timeShiftPlaquette n p).dir2 ≠ 0 := hd2
  obtain ⟨hq'_ge, _⟩ := spatial_touching_site_zero_bounds hd1' hd2' hq'_touch
  have hshift0 : (timeShiftPlaquette n p).site 0 = p.site 0 + (n : ℤ) := by
    simp [timeShiftPlaquette, timeShiftSite]
  rw [hshift0] at hq'_ge
  have hdiam := connectedCluster_time_diameter_le_card hconn hqC hq'C
  have hle_abs : q'.1.site 0 - q.1.site 0 ≤ |q'.1.site 0 - q.1.site 0| := le_abs_self _
  have hcard_ge_int : (n : ℤ) ≤ (C.card : ℤ) := by linarith
  have hcard_ge : n ≤ C.card := by exact_mod_cast hcard_ge_int
  exact ⟨hcard_ge, by omega⟩

/-- Finite set of all positively ordered plaquettes sharing at least one boundary link with `p`. -/
def touchingOrderedPlaquettes (p : Plaquette) : Finset LatticeAnimals.OrderedPlaquette :=
  ((LatticeAnimals.plaquetteBoundaryLinks p).biUnion LatticeAnimals.linkCoplaquettes).attach.map
    ⟨fun ⟨q, hq⟩ =>
      ⟨q, by
        rcases Finset.mem_biUnion.mp hq with ⟨l, _, hql⟩
        exact ((LatticeAnimals.mem_linkCoplaquettes l q).mp hql).1⟩,
     fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

lemma mem_touchingOrderedPlaquettes (p : Plaquette) (q : LatticeAnimals.OrderedPlaquette) :
    q ∈ touchingOrderedPlaquettes p ↔
      (LatticeAnimals.plaquetteBoundaryLinks p ∩
        LatticeAnimals.plaquetteBoundaryLinks q.1).Nonempty := by
  unfold touchingOrderedPlaquettes
  simp only [Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨r, hr⟩, hreq⟩
    have hq1 : q.1 = r := congrArg Subtype.val hreq.symm
    rcases Finset.mem_biUnion.mp hr with ⟨l, hlp, hrl⟩
    have hlq := ((LatticeAnimals.mem_linkCoplaquettes l r).mp hrl).2
    rw [hq1]
    exact ⟨l, Finset.mem_inter.mpr ⟨hlp, hlq⟩⟩
  · rintro ⟨l, hl⟩
    rcases Finset.mem_inter.mp hl with ⟨hlp, hlq⟩
    have hmem : q.1 ∈ (LatticeAnimals.plaquetteBoundaryLinks p).biUnion
        LatticeAnimals.linkCoplaquettes :=
      Finset.mem_biUnion.mpr ⟨l, hlp, (LatticeAnimals.mem_linkCoplaquettes l q.1).mpr ⟨q.2, hlq⟩⟩
    exact ⟨⟨q.1, hmem⟩, rfl⟩

lemma touchingOrderedPlaquettes_card_le (p : Plaquette) :
    (touchingOrderedPlaquettes p).card ≤ 24 := by
  unfold touchingOrderedPlaquettes
  rw [Finset.card_map, Finset.card_attach]
  calc ((LatticeAnimals.plaquetteBoundaryLinks p).biUnion LatticeAnimals.linkCoplaquettes).card
      ≤ ∑ l ∈ LatticeAnimals.plaquetteBoundaryLinks p, (LatticeAnimals.linkCoplaquettes l).card :=
        Finset.card_biUnion_le
    _ = ∑ _l ∈ LatticeAnimals.plaquetteBoundaryLinks p, 6 :=
        Finset.sum_congr rfl fun l _ => LatticeAnimals.linkCoplaquettes_card l
    _ = 24 := by
        rw [Finset.sum_const, LatticeAnimals.plaquetteBoundaryLinks_card]
        rfl

/-- **Gap `YM-MS02` (`Stmt_ConnectedClusterTimeSeparation`)**:
    Exact Euclidean Time-Separation Lower Bounds for Connected 4D Plaquette Clusters:
    (a) Adjacent ordered plaquettes differ by at most `1` in Euclidean time coordinate.
    (b) Any connected cluster `C` containing `p, q ∈ C` satisfies
        `|q.1.site 0 - p.1.site 0| + 1 ≤ (C.card : ℤ)`.
    (c) Any connected cluster `C` sharing a boundary link with a spatial plaquette `p`
        (`p.dir1 ≠ 0`, `p.dir2 ≠ 0`) and with `timeShiftPlaquette n p` satisfies the sharp
        lower bound `n ≤ C.card` (and `(n : ℤ) ≤ (C.card : ℤ) + 1`). -/
def Stmt_ConnectedClusterTimeSeparation : Prop :=
  (∀ p q : LatticeAnimals.OrderedPlaquette,
    q ∈ LatticeAnimals.orderedPlaquetteAdj p → |q.1.site 0 - p.1.site 0| ≤ 1) ∧
  (∀ (C : Finset LatticeAnimals.OrderedPlaquette),
    LatticeAnimals.IsConnectedCluster LatticeAnimals.orderedPlaquetteAdj C →
    ∀ p ∈ C, ∀ q ∈ C, |q.1.site 0 - p.1.site 0| + 1 ≤ (C.card : ℤ)) ∧
  (∀ (p : Plaquette) (n : ℕ) (C : Finset LatticeAnimals.OrderedPlaquette),
    p.dir1 ≠ 0 → p.dir2 ≠ 0 →
    LatticeAnimals.IsConnectedCluster LatticeAnimals.orderedPlaquetteAdj C →
    (∃ q ∈ C,
      (LatticeAnimals.plaquetteBoundaryLinks p ∩
        LatticeAnimals.plaquetteBoundaryLinks q.1).Nonempty) →
    (∃ q' ∈ C,
      (LatticeAnimals.plaquetteBoundaryLinks (timeShiftPlaquette n p) ∩
        LatticeAnimals.plaquetteBoundaryLinks q'.1).Nonempty) →
    n ≤ C.card ∧ (n : ℤ) ≤ (C.card : ℤ) + 1)

theorem connected_cluster_time_separation : Stmt_ConnectedClusterTimeSeparation :=
  ⟨fun _ _ hadj => abs_site_zero_sub_le_one_of_adj hadj,
   fun _ hconn _ hp _ hq => connectedCluster_time_diameter_le_card hconn hp hq,
   fun p n C hd1 hd2 hconn h1 h2 =>
     connectedCluster_timeShift_spatial_card_ge p n C hd1 hd2 hconn h1 h2⟩

end YangMillsMassGap.Research.MinimalSurface
