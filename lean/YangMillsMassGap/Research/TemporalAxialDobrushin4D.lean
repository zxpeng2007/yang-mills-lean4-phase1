import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.StrongCoupling
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LatticeAnimals
import YangMillsMassGap.Research.DobrushinUniqueness
import YangMillsMassGap.Research.SusceptibilityDobrushin
import YangMillsMassGap.Research.MultiSlabTransfer
import YangMillsMassGap.Research.TransferSpectralGap
import YangMillsMassGap.Research.StrongCouplingTransferGap
import YangMillsMassGap.Research.OSTransferMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Temporal Axial Gauge 4D Dobrushin Uniqueness, Anisotropic Dispersion & Widened Mass Gap (`YM-W1020`)

Applies exact **temporal axial gauge** (`U_{x, 0} = 1` on any `SymmetricBox Λ`, where the Haar
Jacobian is identically `1` and all gauge-invariant expectations are preserved verbatim) inside
the 4D `SU(N)` Dobrushin uniqueness engine:

1. **Exact Neighbor-Count Reduction (`18 → 14 = 12 + 2`)**:
   Every spatial link `l = (x, i)` (`i ≠ 0`) interacts with `18` links in the unfixed Wilson
   measure (`DobrushinUniqueness.linkNeighbors_card`). Setting `U_{x, 0} = 1` removes all `4`
   temporal links in the two temporal coplaquettes `(x, 0, i)` and `(x - e₀, 0, i)`, leaving
   exactly `14` spatial neighbors: `12` same-time-slice spatial neighbors (`Δx₀ = 0`) and
   `2` temporal-shift neighbors `(x ± e₀, i)` (`Δx₀ = ±1`).
2. **Exact Anisotropic Dispersion Relation (`12 + 2 cosh m = 1 / c₁`)**:
   Weighting links by Euclidean-time distance `ψ(l) = (t_B - l.site 0).toNat` incurs zero
   `exp(m)` growth on the `12` same-slice neighbors and `exp(m) + exp(-m) = 2 cosh m` on the
   `2` temporal neighbors, yielding the exact mass-gap rate
   `m_ax = axialMassGap c₁ = log (1 / (2 c₁) - 6 + √((1 / (2 c₁) - 6)² - 1))`
   satisfying `(12 + 2 cosh m_ax) * c₁ = 1`.
3. **Combined TV & Haar-`L²` Widened 4D Uniqueness (`14 * c₁ < 1`)**:
   With `c₁ = min (tanh β) ((1 / 2) c_N β exp (3 β))`:
   - Widens unconditional all-`N` pure-TV 4D `SU(N)` uniqueness from `β < arctanh (1 / 18) ≈ 0.05561`
     to `β < arctanh (1 / 14) ≈ 0.07155` (certified at `β = 0.07`), and via Haar-`L²` to
     `7 c_N β exp (3 β) < 1` (certified at `β = 0.10` for `SU(2)`).
   - Proves uniform 4D anisotropic exponential clustering at rate `m_ax`, unique infinite-volume
     4D `SU(N)` Gibbs expectation at isotropic rate `m_iso = log (1 / (14 c₁))`, and exact
     `Ls`-uniform spectral mass gap of `MultiSlabTransfer.transferOp` at the full rate `m_ax`.
4. **Quantitative Mass-Gap Amplification at `β = 0.05` (`N = 2`)**:
   Proves `19 * m_507 < m_ax_tv` (`19.45×`) and `29.2 * m_507 < m_ax_l2` (`29.27× ≈ 29.3×`),
   with `m_507 < 0.1063` and `3.108 < m_ax_l2`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory
  YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.LatticeAnimals
  YangMillsMassGap.Research.DobrushinUniqueness
  YangMillsMassGap.Research.SusceptibilityDobrushin
open YangMillsMassGap.Research.PolymerCluster
  (splitPredEquiv measurePreserving_splitPredEquiv_symm isOrderedPlaquette_of_mem_boxPlaquettes)
open YangMillsMassGap.Research.CharacterExpansion
  (splitCoordEquiv measurePreserving_splitCoordEquiv_symm)

namespace YangMillsMassGap.Research.TemporalAxialDobrushin4D

/-! ## 1. Exact Spatial Neighbor Decomposition (`18 → 14 = 12 + 2`) -/

/-- All spatial links (`dir ≠ 0`) sharing a positively ordered plaquette with `l`. -/
def axialLinkNeighbors (l : Link) : Finset Link :=
  (DobrushinUniqueness.linkNeighbors l).filter (fun l' => l'.dir ≠ 0)

/-- The same-time-slice spatial neighbors (`l'.site 0 = l.site 0`) of `l` in temporal axial gauge. -/
def spatialSliceNeighbors (l : Link) : Finset Link :=
  (axialLinkNeighbors l).filter (fun l' => l'.site 0 = l.site 0)

/-- The two temporal-shift spatial neighbors `(l.site + e₀, l.dir)` and `(l.site - e₀, l.dir)`. -/
def temporalAdjacentNeighbors (l : Link) : Finset Link :=
  {⟨shiftSite l.site 0, l.dir⟩, ⟨LatticeAnimals.shiftSiteNeg l.site 0, l.dir⟩}

/-- Spatial coplaquettes of a link `l`: ordered coplaquettes with `p.dir1 ≠ 0` and `p.dir2 ≠ 0`. -/
def spatialCoplaquettes (l : Link) : Finset Plaquette :=
  (linkCoplaquettes l).filter (fun p => p.dir1 ≠ 0 ∧ p.dir2 ≠ 0)

/-- Temporal coplaquettes of a link `l`: ordered coplaquettes with `p.dir1 = 0`. -/
def temporalCoplaquettes (l : Link) : Finset Plaquette :=
  (linkCoplaquettes l).filter (fun p => p.dir1 = 0)

lemma mem_axialLinkNeighbors_iff (l l' : Link) :
    l' ∈ axialLinkNeighbors l ↔ l' ∈ DobrushinUniqueness.linkNeighbors l ∧ l'.dir ≠ 0 := by
  unfold axialLinkNeighbors
  exact Finset.mem_filter

lemma spatialCoplaquettes_card {l : Link} (hl : l.dir ≠ 0) :
    (spatialCoplaquettes l).card = 4 := by
  let S : Finset ({ν : Fin 4 // ν ≠ l.dir} × Bool) :=
    Finset.univ.filter (fun s => s.1.1 ≠ 0)
  have hEq : spatialCoplaquettes l = S.image (coplaquetteOfDirSign l) := by
    ext p
    simp only [spatialCoplaquettes, linkCoplaquettes, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨⟨⟨⟨ν, hν⟩, b⟩, rfl⟩, hd1, hd2⟩
      refine ⟨(⟨ν, hν⟩, b), ?_, rfl⟩
      dsimp only [coplaquetteOfDirSign, mkOrderedPlaquette] at hd1 hd2
      split_ifs at hd1 hd2 <;> first | exact hd2 | exact hd1
    · rintro ⟨⟨⟨ν, hν⟩, b⟩, hν0, rfl⟩
      refine ⟨⟨(⟨ν, hν⟩, b), rfl⟩, ?_⟩
      dsimp only [coplaquetteOfDirSign, mkOrderedPlaquette]
      split_ifs <;> first | exact ⟨hl, hν0⟩ | exact ⟨hν0, hl⟩
  rw [hEq, Finset.card_image_of_injective _ (coplaquetteOfDirSign_injective l)]
  have hcard : ∀ d : Fin 4, d ≠ 0 →
      (Finset.univ.filter (fun s : {ν : Fin 4 // ν ≠ d} × Bool => s.1.1 ≠ 0)).card = 4 := by
    intro d hd
    fin_cases d
    · exact absurd rfl hd
    · decide
    · decide
    · decide
  exact hcard l.dir hl

lemma temporalCoplaquettes_eq {l : Link} (hl : l.dir ≠ 0) :
    temporalCoplaquettes l =
      {⟨l.site, 0, l.dir, hl.symm⟩, ⟨shiftSiteNeg l.site 0, 0, l.dir, hl.symm⟩} := by
  ext p
  simp only [temporalCoplaquettes, Finset.mem_filter, mem_linkCoplaquettes,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hord, hmem⟩, hd1⟩
    unfold plaquetteBoundaryLinks at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3 | h4
    · exfalso; exact hl ((congrArg Link.dir h1).trans hd1)
    · right
      have hd2 : p.dir2 = l.dir := (congrArg Link.dir h2).symm
      have hs : shiftSite p.site 0 = l.site := by
        have := congrArg Link.site h2
        rw [hd1] at this
        exact this.symm
      have hp_site : p.site = shiftSiteNeg l.site 0 := by
        rw [← hs, shiftSiteNeg_shiftSite]
      cases p
      dsimp only at hd1 hd2 hp_site
      subst hp_site; subst hd1; subst hd2
      rfl
    · exfalso; exact hl ((congrArg Link.dir h3).trans hd1)
    · left
      have hd2 : p.dir2 = l.dir := (congrArg Link.dir h4).symm
      have hp_site : p.site = l.site := (congrArg Link.site h4).symm
      cases p
      dsimp only at hd1 hd2 hp_site
      subst hp_site; subst hd1; subst hd2
      rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨?_, ?_⟩, rfl⟩
      · unfold IsOrderedPlaquette; exact Fin.pos_iff_ne_zero.mpr hl
      · unfold plaquetteBoundaryLinks; simp
    · refine ⟨⟨?_, ?_⟩, rfl⟩
      · unfold IsOrderedPlaquette; exact Fin.pos_iff_ne_zero.mpr hl
      · unfold plaquetteBoundaryLinks
        simp [shiftSite_shiftSiteNeg]

lemma mem_spatialPlaquette_site0 {l l' : Link} {p : Plaquette}
    (hp1 : p.dir1 ≠ 0) (hp2 : p.dir2 ≠ 0)
    (hl : l ∈ plaquetteBoundaryLinks p) (hl' : l' ∈ plaquetteBoundaryLinks p) :
    l'.dir ≠ 0 ∧ l'.site 0 = l.site 0 := by
  have hpt : ∀ m ∈ plaquetteBoundaryLinks p, m.dir ≠ 0 ∧ m.site 0 = p.site 0 := by
    intro m hm
    unfold plaquetteBoundaryLinks at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨hp1, rfl⟩
    · exact ⟨hp2, by simp [shiftSite, unitStep, hp1.symm]⟩
    · exact ⟨hp1, by simp [shiftSite, unitStep, hp2.symm]⟩
    · exact ⟨hp2, rfl⟩
  have h1 := hpt l hl
  have h2 := hpt l' hl'
  exact ⟨h2.1, h2.2.trans h1.2.symm⟩

lemma temporalAdjacentNeighbors_card (l : Link) :
    (temporalAdjacentNeighbors l).card = 2 := by
  unfold temporalAdjacentNeighbors
  rw [Finset.card_pair]
  intro h
  have hs := congrFun (congrArg Link.site h) 0
  simp [shiftSite, shiftSiteNeg, unitStep] at hs
  omega

lemma spatialSliceNeighbors_eq_biUnion {l : Link} (hl : l.dir ≠ 0) :
    spatialSliceNeighbors l =
      (spatialCoplaquettes l).biUnion (fun p => (plaquetteBoundaryLinks p).erase l) := by
  ext l'
  simp only [spatialSliceNeighbors, axialLinkNeighbors, Finset.mem_filter,
    DobrushinUniqueness.mem_linkNeighbors, Finset.mem_biUnion, Finset.mem_erase,
    spatialCoplaquettes, mem_linkCoplaquettes]
  constructor
  · rintro ⟨⟨⟨hne, p, hord, hlp, hl'p⟩, hl'dir⟩, hsite0⟩
    refine ⟨p, ⟨⟨hord, hlp⟩, ?_⟩, hne, hl'p⟩
    by_cases hp1 : p.dir1 = 0
    · exfalso
      have hp_mem : p ∈ temporalCoplaquettes l :=
        Finset.mem_filter.mpr ⟨(mem_linkCoplaquettes l p).mpr ⟨hord, hlp⟩, hp1⟩
      rw [temporalCoplaquettes_eq hl] at hp_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
      rcases hp_mem with rfl | rfl
      · unfold plaquetteBoundaryLinks at hl'p
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl'p
        rcases hl'p with rfl | rfl | rfl | rfl
        · exact hl'dir rfl
        · simp [shiftSite, unitStep] at hsite0
        · exact hl'dir rfl
        · exact hne rfl
      · unfold plaquetteBoundaryLinks at hl'p
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl'p
        rcases hl'p with rfl | rfl | rfl | rfl
        · exact hl'dir rfl
        · rw [shiftSite_shiftSiteNeg] at hne; exact hne rfl
        · exact hl'dir rfl
        · simp [shiftSiteNeg, unitStep] at hsite0
    · have hp2 : p.dir2 ≠ 0 := by
        intro h2
        unfold IsOrderedPlaquette at hord
        rw [h2] at hord
        exact Nat.not_lt_zero _ hord
      exact ⟨hp1, hp2⟩
  · rintro ⟨p, ⟨⟨hord, hlp⟩, hp1, hp2⟩, hne, hl'p⟩
    obtain ⟨hl'dir, hsite0⟩ := mem_spatialPlaquette_site0 hp1 hp2 hlp hl'p
    exact ⟨⟨⟨hne, p, hord, hlp, hl'p⟩, hl'dir⟩, hsite0⟩

theorem spatialSliceNeighbors_card {l : Link} (hl : l.dir ≠ 0) :
    (spatialSliceNeighbors l).card = 12 := by
  rw [spatialSliceNeighbors_eq_biUnion hl, Finset.card_biUnion]
  · have hsum : ∀ p ∈ spatialCoplaquettes l, ((plaquetteBoundaryLinks p).erase l).card = 3 := by
      intro p hp
      have hlp : l ∈ plaquetteBoundaryLinks p :=
        ((mem_linkCoplaquettes l p).mp (Finset.mem_filter.mp hp).1).2
      rw [Finset.card_erase_of_mem hlp, plaquetteBoundaryLinks_card]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, spatialCoplaquettes_card hl]
    rfl
  · intro p₁ hp₁ p₂ hp₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro l' hl'₁ hl'₂
    rw [Finset.mem_erase] at hl'₁ hl'₂
    have hp₁' := (mem_linkCoplaquettes l p₁).mp (Finset.mem_filter.mp hp₁).1
    have hp₂' := (mem_linkCoplaquettes l p₂).mp (Finset.mem_filter.mp hp₂).1
    exact hne (plaquette_eq_of_two_shared_links p₁ p₂ hp₁'.1 hp₂'.1 l l' hl'₁.1.symm
      hp₁'.2 hl'₁.2 hp₂'.2 hl'₂.2)

theorem disjoint_spatialSlice_temporalAdjacent (l : Link) :
    Disjoint (spatialSliceNeighbors l) (temporalAdjacentNeighbors l) := by
  rw [Finset.disjoint_left]
  intro l' h1 h2
  have hsite0 : l'.site 0 = l.site 0 := (Finset.mem_filter.mp h1).2
  unfold temporalAdjacentNeighbors at h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  rcases h2 with rfl | rfl
  · simp [shiftSite, unitStep] at hsite0
  · simp [shiftSiteNeg, unitStep] at hsite0

theorem axialLinkNeighbors_eq_union {l : Link} (hl : l.dir ≠ 0) :
    axialLinkNeighbors l = spatialSliceNeighbors l ∪ temporalAdjacentNeighbors l := by
  ext l'
  rw [Finset.mem_union]
  constructor
  · intro h
    by_cases h0 : l'.site 0 = l.site 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨h, h0⟩)
    · right
      rcases (mem_axialLinkNeighbors_iff l l').mp h with ⟨hnbr, hl'dir⟩
      rcases (DobrushinUniqueness.mem_linkNeighbors l l').mp hnbr with ⟨hne, p, hord, hlp, hl'p⟩
      by_cases hp1 : p.dir1 = 0
      · have hp_mem : p ∈ temporalCoplaquettes l :=
          Finset.mem_filter.mpr ⟨(mem_linkCoplaquettes l p).mpr ⟨hord, hlp⟩, hp1⟩
        rw [temporalCoplaquettes_eq hl] at hp_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
        rcases hp_mem with rfl | rfl
        · unfold plaquetteBoundaryLinks at hl'p
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl'p
          rcases hl'p with rfl | rfl | rfl | rfl
          · exact absurd rfl hl'dir
          · simp [temporalAdjacentNeighbors]
          · exact absurd rfl hl'dir
          · exact absurd rfl hne
        · unfold plaquetteBoundaryLinks at hl'p
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl'p
          rcases hl'p with rfl | rfl | rfl | rfl
          · exact absurd rfl hl'dir
          · rw [shiftSite_shiftSiteNeg] at hne; exact absurd rfl hne
          · exact absurd rfl hl'dir
          · simp [temporalAdjacentNeighbors]
      · have hp2 : p.dir2 ≠ 0 := by
          intro h2; unfold IsOrderedPlaquette at hord; rw [h2] at hord
          exact Nat.not_lt_zero _ hord
        exact absurd (mem_spatialPlaquette_site0 hp1 hp2 hlp hl'p).2 h0
  · rintro (h1 | h2)
    · exact (Finset.mem_filter.mp h1).1
    · unfold temporalAdjacentNeighbors at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rw [mem_axialLinkNeighbors_iff, DobrushinUniqueness.mem_linkNeighbors]
      rcases h2 with rfl | rfl
      · refine ⟨⟨fun h => shiftSite_ne_self l.site 0 (congrArg Link.site h),
          ⟨l.site, 0, l.dir, hl.symm⟩, Fin.pos_iff_ne_zero.mpr hl, ?_, ?_⟩, hl⟩
        · unfold plaquetteBoundaryLinks; simp
        · unfold plaquetteBoundaryLinks; simp
      · refine ⟨⟨fun h => shiftSiteNeg_ne_self l.site 0 (congrArg Link.site h),
          ⟨shiftSiteNeg l.site 0, 0, l.dir, hl.symm⟩, Fin.pos_iff_ne_zero.mpr hl, ?_, ?_⟩, hl⟩
        · unfold plaquetteBoundaryLinks; simp [shiftSite_shiftSiteNeg]
        · unfold plaquetteBoundaryLinks; simp

/-- **Exact `18 → 14` Neighbor-Count Reduction in Temporal Axial Gauge**:
    every spatial link `l` (`l.dir ≠ 0`) has exactly `14` spatial plaquette neighbors
    (`12` same-time-slice + `2` temporal-shift). -/
theorem axialLinkNeighbors_card {l : Link} (hl : l.dir ≠ 0) :
    (axialLinkNeighbors l).card = 14 := by
  rw [axialLinkNeighbors_eq_union hl, Finset.card_union_of_disjoint (disjoint_spatialSlice_temporalAdjacent l),
    spatialSliceNeighbors_card hl, temporalAdjacentNeighbors_card l]

/-! ## 2. Exact Anisotropic Dispersion Relation (`12 + 2 cosh m = 1 / c₁`) -/

/-- Exact temporal-axial anisotropic mass gap `m = arccosh(1 / (2 c₁) - 6)`, expressed directly
    via `Real.log` and `Real.sqrt`. -/
def axialMassGap (c1 : ℝ) : ℝ :=
  Real.log (1 / (2 * c1) - 6 + Real.sqrt ((1 / (2 * c1) - 6) ^ 2 - 1))

lemma axialMassGap_arg_gt_one {c1 : ℝ} (hc1 : 0 < c1) (h14 : 14 * c1 < 1) :
    1 < 1 / (2 * c1) - 6 := by
  have h2c : 0 < 2 * c1 := by linarith
  have h7 : (7 : ℝ) < 1 / (2 * c1) := by
    rw [lt_div_iff₀ h2c]
    linarith
  linarith

theorem axialMassGap_pos {c1 : ℝ} (hc1 : 0 < c1) (h14 : 14 * c1 < 1) :
    0 < axialMassGap c1 := by
  unfold axialMassGap
  have hx : 1 < 1 / (2 * c1) - 6 := axialMassGap_arg_gt_one hc1 h14
  have hsq : 0 ≤ (1 / (2 * c1) - 6) ^ 2 - 1 := by nlinarith
  exact Real.log_pos (by linarith [Real.sqrt_nonneg ((1 / (2 * c1) - 6) ^ 2 - 1)])

/-- Exact algebraic dispersion identity `(12 + 2 cosh (axialMassGap c₁)) * c₁ = 1`. -/
theorem axial_dispersion_exact {c1 : ℝ} (hc1 : 0 < c1) (h14 : 14 * c1 < 1) :
    (12 + 2 * Real.cosh (axialMassGap c1)) * c1 = 1 := by
  set x : ℝ := 1 / (2 * c1) - 6
  have hx : 1 < x := axialMassGap_arg_gt_one hc1 h14
  set s : ℝ := Real.sqrt (x ^ 2 - 1)
  have hs_sq : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hxs_pos : 0 < x + s := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  have hexp : Real.exp (axialMassGap c1) = x + s := Real.exp_log hxs_pos
  have hexp_neg : Real.exp (-(axialMassGap c1)) = x - s := by
    rw [Real.exp_neg, hexp]
    have hmul : (x + s) * (x - s) = 1 := by nlinarith [hs_sq]
    exact inv_eq_of_mul_eq_one_right hmul
  have hcosh : Real.cosh (axialMassGap c1) = x := by
    rw [Real.cosh_eq, hexp, hexp_neg]
    ring
  rw [hcosh]
  dsimp only [x]
  field_simp [hc1.ne']
  ring

lemma cosh_strictMonoOn_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.cosh a < Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have h2 : 1 ≤ Real.exp a * Real.exp b := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have hdiff : (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) =
      (Real.exp b - Real.exp a) * (1 - (Real.exp a * Real.exp b)⁻¹) := by
    rw [Real.exp_neg, Real.exp_neg]
    have ha_ne : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    have hb_ne : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
    field_simp [ha_ne, hb_ne]
    ring
  have hinv_lt : (Real.exp a * Real.exp b)⁻¹ < 1 := by
    have hgt : 1 < Real.exp a * Real.exp b := by
      rw [← Real.exp_add]
      exact Real.one_lt_exp_iff.mpr (by linarith)
    exact inv_lt_one_of_one_lt₀ hgt
  have hpos : 0 < (Real.exp b - Real.exp a) * (1 - (Real.exp a * Real.exp b)⁻¹) :=
    mul_pos (sub_pos.mpr h1) (sub_pos.mpr hinv_lt)
  linarith

theorem axial_dispersion_strict_lt {c1 m' : ℝ} (hc1 : 0 < c1) (h14 : 14 * c1 < 1)
    (hm'_nn : 0 ≤ m') (hm'_lt : m' < axialMassGap c1) :
    (12 + 2 * Real.cosh m') * c1 < 1 := by
  have hcosh := cosh_strictMonoOn_nonneg hm'_nn hm'_lt
  have hexact := axial_dispersion_exact hc1 h14
  nlinarith

/-- The anisotropic gap strictly dominates the isotropic 14-neighbor rate `log (1 / (14 c₁))`. -/
theorem log_inv_14_lt_axialMassGap {c1 : ℝ} (hc1 : 0 < c1) (h14 : 14 * c1 < 1) :
    Real.log (1 / (14 * c1)) < axialMassGap c1 := by
  set x : ℝ := 1 / (2 * c1) - 6
  have hx : 1 < x := axialMassGap_arg_gt_one hc1 h14
  have h14_pos : 0 < 14 * c1 := by linarith
  have hinv_eq : 1 / (14 * c1) = (x + 6) / 7 := by
    dsimp only [x]
    field_simp [hc1.ne']
    ring
  unfold axialMassGap
  rw [hinv_eq]
  refine Real.log_lt_log (by linarith) ?_
  have hs_pos : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  change (x + 6) / 7 < x + Real.sqrt (x ^ 2 - 1)
  linarith

theorem log_inv_18_tanh_lt_axialMassGap {β c1 : ℝ} (hβ : 0 < β) (hc1 : 0 < c1)
    (h14 : 14 * c1 < 1) (hle : c1 ≤ Real.tanh β) :
    Real.log (1 / (18 * Real.tanh β)) < axialMassGap c1 := by
  have htanh_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have h1 : Real.log (1 / (18 * Real.tanh β)) < Real.log (1 / (14 * c1)) := by
    refine Real.log_lt_log (by positivity) ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact lt_trans h1 (log_inv_14_lt_axialMassGap hc1 h14)

/-! ## 3. Temporal Axial Gauge Configuration Space & Exact `SymmetricBox` Reduction -/

/-- Spatial box links (`l.dir ≠ 0`), definitionally aligned with `MultiSlabTransfer.isTemporalBoxLink`. -/
abbrev AxialBoxLink (Λ : SymmetricBox) :=
  { l : Λ.boxLinks // ¬ MultiSlabTransfer.isTemporalBoxLink l }

/-- Temporal axial gauge configuration space on `SymmetricBox Λ`: `SU(N)` variables on spatial links only. -/
abbrev AxialBoxConfig (N : ℕ) (Λ : SymmetricBox) :=
  AxialBoxLink Λ → SUN N

/-- Normalized product Haar probability measure on spatial box links. -/
def axialHaarMeasure (N : ℕ) (Λ : SymmetricBox) : Measure (AxialBoxConfig N Λ) :=
  Measure.pi (fun _ : AxialBoxLink Λ => sunHaarMeasure N)

instance instIsProbabilityMeasure_axialHaarMeasure (N : ℕ) (Λ : SymmetricBox) :
    IsProbabilityMeasure (axialHaarMeasure N Λ) := by
  unfold axialHaarMeasure; infer_instance

/-- Embed an axial spatial configuration into `FiniteBoxConfig N Λ` by setting all temporal links to `1`. -/
def axialToBoxConfig {N : ℕ} (Λ : SymmetricBox) (U : AxialBoxConfig N Λ) : FiniteBoxConfig N Λ :=
  fun l => if h : MultiSlabTransfer.isTemporalBoxLink l then 1 else U ⟨l, h⟩

/-- Restrict a full box configuration to its spatial links. -/
def boxToAxialConfig {N : ℕ} (Λ : SymmetricBox) (V : FiniteBoxConfig N Λ) : AxialBoxConfig N Λ :=
  fun l => V l.1

lemma boxToAxialConfig_axialToBoxConfig {N : ℕ} (Λ : SymmetricBox) (U : AxialBoxConfig N Λ) :
    boxToAxialConfig Λ (axialToBoxConfig Λ U) = U := by
  funext l
  simp [boxToAxialConfig, axialToBoxConfig, l.2]

lemma axialToBoxConfig_update {N : ℕ} (Λ : SymmetricBox) (U : AxialBoxConfig N Λ)
    (i : AxialBoxLink Λ) (u : SUN N) :
    axialToBoxConfig Λ (Function.update U i u) = Function.update (axialToBoxConfig Λ U) i.1 u := by
  funext l
  by_cases ht : MultiSlabTransfer.isTemporalBoxLink l
  · have hne : l ≠ i.1 := fun h => i.2 (h ▸ ht)
    simp [axialToBoxConfig, ht, Function.update_of_ne hne]
  · by_cases hl : l = i.1
    · subst hl
      have hsub : (⟨i.1, ht⟩ : AxialBoxLink Λ) = i := Subtype.ext rfl
      simp [axialToBoxConfig, ht, hsub]
    · have hsub : (⟨l, ht⟩ : AxialBoxLink Λ) ≠ i := fun h => hl (congrArg Subtype.val h)
      simp [axialToBoxConfig, ht, Function.update_of_ne hl, Function.update_of_ne hsub]

lemma boxToAxialConfig_update_spatial {N : ℕ} (Λ : SymmetricBox) (V : FiniteBoxConfig N Λ)
    (i : AxialBoxLink Λ) (u : SUN N) :
    boxToAxialConfig Λ (Function.update V i.1 u) = Function.update (boxToAxialConfig Λ V) i u := by
  funext l
  by_cases hl : l = i
  · subst hl; simp [boxToAxialConfig]
  · have hne : l.1 ≠ i.1 := fun h => hl (Subtype.ext h)
    simp [boxToAxialConfig, Function.update_of_ne hl, Function.update_of_ne hne]

lemma continuous_axialToBoxConfig {N : ℕ} (Λ : SymmetricBox) :
    Continuous (axialToBoxConfig (N := N) Λ) := by
  refine continuous_pi fun l => ?_
  unfold axialToBoxConfig
  split_ifs with h
  · exact continuous_const
  · exact continuous_apply (⟨l, h⟩ : AxialBoxLink Λ)

lemma continuous_boxToAxialConfig {N : ℕ} (Λ : SymmetricBox) :
    Continuous (boxToAxialConfig (N := N) Λ) :=
  continuous_pi fun l => continuous_apply l.1

lemma temporalGaugeBoxConfig_spatialToMultiSlice {N : ℕ} (Λ : SymmetricBox)
    (U : AxialBoxConfig N Λ) :
    MultiSlabTransfer.temporalGaugeBoxConfig Λ (MultiSlabTransfer.spatialToMultiSliceEquiv N Λ U) =
      axialToBoxConfig Λ U := by
  funext l
  unfold MultiSlabTransfer.temporalGaugeBoxConfig axialToBoxConfig
  split_ifs with h
  · rfl
  · simp only [MultiSlabTransfer.spatialToMultiSliceEquiv, MeasurableEquiv.trans_apply,
      MultiSlabTransfer.piProdCurryEquiv, MeasurableEquiv.piCongrLeft, MeasurableEquiv.symm_mk,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.piCongrLeft_symm_apply]
    change U (MultiSlabTransfer.spatialBoxLinkEquiv Λ ((MultiSlabTransfer.spatialBoxLinkEquiv Λ).symm ⟨l, h⟩)) = U ⟨l, h⟩
    rw [(MultiSlabTransfer.spatialBoxLinkEquiv Λ).apply_symm_apply]

/-- Plaquette Boltzmann weight on `AxialBoxConfig N Λ` for any finite plaquette set `P`. -/
def axialPlaqSetWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette)
    (U : AxialBoxConfig N Λ) : ℝ :=
  DobrushinUniqueness.plaqSetWeight β Λ P (axialToBoxConfig Λ U)

/-- Axial Wilson Boltzmann weight `exp(-S_W(β, Λ; U_axial))` on `AxialBoxConfig N Λ`. -/
def axialBoxWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : AxialBoxConfig N Λ) : ℝ :=
  boxWilsonWeight β Λ (axialToBoxConfig Λ U)

/-- Temporal axial gauge partition function `Z^ax_{Λ, β}`. -/
def axialBoxPartitionFn (N : ℕ) (β : ℝ) (Λ : SymmetricBox) : ℝ :=
  ∫ U : AxialBoxConfig N Λ, axialBoxWeight β Λ U ∂(axialHaarMeasure N Λ)

/-- Temporal axial gauge complex expectation functional `E^ax_{Λ, β}[F]`. -/
def axialBoxExpectation (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (F : GaugeConfig N → ℂ) : ℂ :=
  ((axialBoxPartitionFn N β Λ : ℂ))⁻¹ *
    ∫ U : AxialBoxConfig N Λ,
      (axialBoxWeight β Λ U : ℂ) * F (extendBoxConfig (axialToBoxConfig Λ U))
      ∂(axialHaarMeasure N Λ)

/-- Temporal axial gauge real expectation functional `E^ax_{Λ, β}[F]`. -/
def axialBoxExpectationReal (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (F : GaugeConfig N → ℝ) : ℝ :=
  (axialBoxPartitionFn N β Λ)⁻¹ *
    ∫ U : AxialBoxConfig N Λ,
      axialBoxWeight β Λ U * F (extendBoxConfig (axialToBoxConfig Λ U))
      ∂(axialHaarMeasure N Λ)

lemma continuous_axialPlaqSetWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette) :
    Continuous (axialPlaqSetWeight (N := N) β Λ P) :=
  (DobrushinUniqueness.continuous_plaqSetWeight β Λ P).comp (continuous_axialToBoxConfig Λ)

lemma continuous_axialBoxWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    Continuous (axialBoxWeight (N := N) β Λ) :=
  (LatticeOSTransfer.continuous_boxWilsonWeight β Λ).comp (continuous_axialToBoxConfig Λ)

lemma axialPlaqSetWeight_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette)
    (U : AxialBoxConfig N Λ) : 0 < axialPlaqSetWeight β Λ P U :=
  DobrushinUniqueness.plaqSetWeight_pos β Λ P _

lemma axialBoxWeight_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : AxialBoxConfig N Λ) :
    0 < axialBoxWeight β Λ U :=
  Real.exp_pos _

/-- Exact integral reduction from `FiniteBoxConfig N Λ` to `AxialBoxConfig N Λ` via
    `MultiSlabTransfer.temporal_gauge_reduction_integral`. -/
theorem boxWilsonIntegral_eq_axial (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ)
    (hGauge : ∀ g : GaugeTransform N, ∀ U : GaugeConfig N, F (gaugeAct g U) = F U)
    (hLoc : ∀ U V : GaugeConfig N, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V)
    (hCont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    ∫ U : FiniteBoxConfig N Λ,
        (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)
        ∂(Measure.pi fun _ : Λ.boxLinks => sunHaarMeasure N) =
      ∫ U : AxialBoxConfig N Λ,
        (axialBoxWeight β Λ U : ℂ) * F (extendBoxConfig (axialToBoxConfig Λ U))
        ∂(axialHaarMeasure N Λ) := by
  rw [MultiSlabTransfer.temporal_gauge_reduction_integral N β Λ F hGauge hLoc hCont]
  have hmp := MultiSlabTransfer.measurePreserving_spatialToMultiSliceEquiv N Λ
  have hcomp := hmp.integral_comp
    (MultiSlabTransfer.spatialToMultiSliceEquiv N Λ).measurableEmbedding
    (fun S : MultiSlabTransfer.MultiSliceConfig N Λ =>
      (boxWilsonWeight β Λ (MultiSlabTransfer.temporalGaugeBoxConfig Λ S) : ℂ) *
        F (extendBoxConfig (MultiSlabTransfer.temporalGaugeBoxConfig Λ S)))
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only [axialBoxWeight]
  rw [temporalGaugeBoxConfig_spatialToMultiSlice Λ U]

theorem boxWilsonPartitionFn_eq_axial (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    boxWilsonPartitionFn (sunHaarMeasure N) β Λ = axialBoxPartitionFn N β Λ := by
  have hC := boxWilsonIntegral_eq_axial N β Λ (fun _ => (1 : ℂ))
    (fun _ _ => rfl) (fun _ _ _ => rfl) continuous_const
  simp only [mul_one] at hC
  have h1 : (∫ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U : ℂ)
      ∂(Measure.pi fun _ : Λ.boxLinks => sunHaarMeasure N)) =
      ((boxWilsonPartitionFn (sunHaarMeasure N) β Λ : ℝ) : ℂ) := integral_ofReal
  have h2 : (∫ U : AxialBoxConfig N Λ, (axialBoxWeight β Λ U : ℂ)
      ∂(axialHaarMeasure N Λ)) = ((axialBoxPartitionFn N β Λ : ℝ) : ℂ) := integral_ofReal
  rw [h1, h2] at hC
  exact Complex.ofReal_injective hC

theorem axialBoxPartitionFn_pos {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) :
    0 < axialBoxPartitionFn N β Λ := by
  have _ := hN
  have _ := hβ
  rw [← boxWilsonPartitionFn_eq_axial]
  exact LatticeOSTransfer.boxWilsonPartitionFn_pos N β Λ

/-- **Exact Temporal Axial Gauge Expectation Identity on `SymmetricBox`**:
    for every continuous gauge-invariant observable `F` localized to `Λ.boxLinks`,
    `boxWilsonExpectation` equals `axialBoxExpectation`. -/
theorem boxWilsonExpectation_eq_axial (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ)
    (hGauge : ∀ g : GaugeTransform N, ∀ U : GaugeConfig N, F (gaugeAct g U) = F U)
    (hLoc : ∀ U V : GaugeConfig N, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V)
    (hCont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    boxWilsonExpectation (sunHaarMeasure N) β Λ F = axialBoxExpectation N β Λ F := by
  unfold boxWilsonExpectation axialBoxExpectation
  rw [boxWilsonPartitionFn_eq_axial N β Λ, boxWilsonIntegral_eq_axial N β Λ F hGauge hLoc hCont]

lemma axialBoxExpectation_ofReal (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (F : GaugeConfig N → ℝ) :
    axialBoxExpectation N β Λ (fun U => (F U : ℂ)) =
      ((axialBoxExpectationReal N β Λ F : ℝ) : ℂ) := by
  unfold axialBoxExpectation axialBoxExpectationReal
  have hfun :
      (fun U : AxialBoxConfig N Λ =>
        (axialBoxWeight β Λ U : ℂ) * (F (extendBoxConfig (axialToBoxConfig Λ U)) : ℂ)) =
      fun U : AxialBoxConfig N Λ =>
        ((axialBoxWeight β Λ U * F (extendBoxConfig (axialToBoxConfig Λ U)) : ℝ) : ℂ) := by
    funext U; push_cast; rfl
  have hint :
      (∫ U : AxialBoxConfig N Λ,
        ((axialBoxWeight β Λ U * F (extendBoxConfig (axialToBoxConfig Λ U)) : ℝ) : ℂ)
        ∂(axialHaarMeasure N Λ)) =
      ((∫ U : AxialBoxConfig N Λ,
        axialBoxWeight β Λ U * F (extendBoxConfig (axialToBoxConfig Λ U))
        ∂(axialHaarMeasure N Λ) : ℝ) : ℂ) := integral_ofReal
  rw [hfun, hint]
  push_cast; rfl

lemma boxWilsonExpectationReal_eq_axial (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℝ)
    (hGauge : ∀ g : GaugeTransform N, ∀ U : GaugeConfig N, F (gaugeAct g U) = F U)
    (hLoc : ∀ U V : GaugeConfig N, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V)
    (hCont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    DobrushinUniqueness.boxWilsonExpectationReal β Λ F = axialBoxExpectationReal N β Λ F := by
  have hC := boxWilsonExpectation_eq_axial N β Λ (fun U => (F U : ℂ))
    (fun g U => by simp [hGauge g U])
    (fun U V h => by simp [hLoc U V h])
    (Complex.continuous_ofReal.comp hCont)
  rw [DobrushinUniqueness.boxWilsonExpectation_ofReal, axialBoxExpectation_ofReal] at hC
  exact Complex.ofReal_injective hC

lemma norm_boxWilsonCovariance_eq_axial (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℝ)
    (hFGauge : ∀ g U, F (gaugeAct g U) = F U)
    (hGGauge : ∀ g U, G (gaugeAct g U) = G U)
    (hFLoc : ∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V)
    (hGLoc : ∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) → G U = G V)
    (hFCont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hGCont : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U))) :
    ‖boxWilsonCovariance (sunHaarMeasure N) β Λ (fun U => (F U : ℂ)) (fun U => (G U : ℂ))‖ =
      |axialBoxExpectationReal N β Λ (fun U => F U * G U) -
        axialBoxExpectationReal N β Λ F * axialBoxExpectationReal N β Λ G| := by
  rw [DobrushinUniqueness.norm_boxWilsonCovariance_ofReal]
  rw [boxWilsonExpectationReal_eq_axial N β Λ (fun U => F U * G U)
        (fun g U => by simp [hFGauge g U, hGGauge g U])
        (fun U V h => by simp [hFLoc U V h, hGLoc U V h])
        (hFCont.mul hGCont),
      boxWilsonExpectationReal_eq_axial N β Λ F hFGauge hFLoc hFCont,
      boxWilsonExpectationReal_eq_axial N β Λ G hGGauge hGLoc hGCont]

/-! ## 4. Axial Single-Link Gibbs Kernel & Combined TV / Haar-`L²` Dobrushin Matrix -/

/-- Haar-`L²` group constant `c_N`: `1` for `SU(2)` and `√2 / N` for `N ≥ 3`. -/
def haarConst (N : ℕ) : ℝ :=
  if N = 2 then 1 else Real.sqrt 2 / (N : ℝ)

/-- Combined single-plaquette Dobrushin tilt coefficient `c₁(N, β) = min (tanh β) ((1/2) c_N β exp(3β))`. -/
def axialTiltCoeff (N : ℕ) (β : ℝ) : ℝ :=
  min (Real.tanh β) ((1 / 2 : ℝ) * haarConst N * β * Real.exp (3 * β))

lemma haarConst_pos {N : ℕ} (hN : 2 ≤ N) : 0 < haarConst N := by
  unfold haarConst
  split_ifs
  · exact zero_lt_one
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    exact div_pos (Real.sqrt_pos.mpr zero_lt_two) hNpos

lemma axialTiltCoeff_pos {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    0 < axialTiltCoeff N β := by
  unfold axialTiltCoeff
  exact lt_min (tanh_pos_of_pos hβ) (by have := haarConst_pos hN; positivity)

lemma axialTiltCoeff_nonneg {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ axialTiltCoeff N β := by
  rcases eq_or_lt_of_le hβ with rfl | hpos
  · unfold axialTiltCoeff; simp
  · exact (axialTiltCoeff_pos hN hpos).le

/-- Single-link Boltzmann weight at spatial link `i` in temporal axial gauge. -/
def axialSingleLinkWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : AxialBoxLink Λ)
    (U : AxialBoxConfig N Λ) (u : SUN N) : ℝ :=
  DobrushinUniqueness.singleLinkWeight β Λ i.1 (axialToBoxConfig Λ U) u

/-- Local normalization `Z^ax_i(U_{-i})`. -/
def axialSingleLinkZ {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : AxialBoxLink Λ)
    (U : AxialBoxConfig N Λ) : ℝ :=
  DobrushinUniqueness.singleLinkZ β Λ i.1 (axialToBoxConfig Λ U)

/-- Single-link conditional expectation kernel `Π^ax_i` on `AxialBoxConfig N Λ`. -/
def axialSingleLinkKernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : AxialBoxLink Λ)
    (f : AxialBoxConfig N Λ → ℝ) (U : AxialBoxConfig N Λ) : ℝ :=
  (axialSingleLinkZ β Λ i U)⁻¹ *
    ∫ u : SUN N, axialSingleLinkWeight β Λ i U u * f (Function.update U i u) ∂(sunHaarMeasure N)

/-- Exact identification of `axialSingleLinkKernel` with `DobrushinUniqueness.singleLinkKernel`
    evaluated on the lifted observable `f ∘ boxToAxialConfig Λ`. -/
lemma axialSingleLinkKernel_eq_lift {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : AxialBoxLink Λ)
    (f : AxialBoxConfig N Λ → ℝ) (U : AxialBoxConfig N Λ) :
    axialSingleLinkKernel β Λ i f U =
      DobrushinUniqueness.singleLinkKernel β Λ i.1 (fun V => f (boxToAxialConfig Λ V))
        (axialToBoxConfig Λ U) := by
  unfold axialSingleLinkKernel axialSingleLinkZ axialSingleLinkWeight
    DobrushinUniqueness.singleLinkKernel
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [boxToAxialConfig_update_spatial, boxToAxialConfig_axialToBoxConfig]

lemma continuous_axialSingleLinkKernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : AxialBoxLink Λ)
    {f : AxialBoxConfig N Λ → ℝ} (hf : Continuous f) :
    Continuous (axialSingleLinkKernel β Λ i f) := by
  have heq : axialSingleLinkKernel β Λ i f =
      fun U => DobrushinUniqueness.singleLinkKernel β Λ i.1
        (fun V => f (boxToAxialConfig Λ V)) (axialToBoxConfig Λ U) :=
    funext (axialSingleLinkKernel_eq_lift β Λ i f)
  rw [heq]
  exact (DobrushinUniqueness.continuous_singleLinkKernel β Λ i.1
    (hf.comp (continuous_boxToAxialConfig Λ))).comp (continuous_axialToBoxConfig Λ)

lemma axialSingleLinkKernel_update_self {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : AxialBoxLink Λ)
    (f : AxialBoxConfig N Λ → ℝ) (U : AxialBoxConfig N Λ) (v : SUN N) :
    axialSingleLinkKernel β Λ i f (Function.update U i v) = axialSingleLinkKernel β Λ i f U := by
  rw [axialSingleLinkKernel_eq_lift, axialSingleLinkKernel_eq_lift, axialToBoxConfig_update,
    DobrushinUniqueness.singleLinkKernel_update_self]

lemma oscAt_axialSingleLinkKernel_self {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : AxialBoxLink Λ)
    {f : AxialBoxConfig N Λ → ℝ} (hf : Continuous f) :
    oscAt i (axialSingleLinkKernel β Λ i f) = 0 :=
  oscAt_eq_zero_of_indep i (bounded_of_continuous_compact (continuous_axialSingleLinkKernel β Λ i hf))
    (axialSingleLinkKernel_update_self β Λ i f)

/-- Pulling back `f` along `boxToAxialConfig Λ` preserves exact single-coordinate oscillation. -/
lemma oscAt_lift_eq {N : ℕ} (Λ : SymmetricBox) (i : AxialBoxLink Λ)
    {f : AxialBoxConfig N Λ → ℝ} :
    oscAt i.1 (fun V : FiniteBoxConfig N Λ => f (boxToAxialConfig Λ V)) = oscAt i f := by
  unfold oscAt
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨V, u, rfl⟩
    refine ⟨boxToAxialConfig Λ V, u, ?_⟩
    rw [boxToAxialConfig_update_spatial]
  · rintro ⟨U, u, rfl⟩
    refine ⟨axialToBoxConfig Λ U, u, ?_⟩
    rw [boxToAxialConfig_update_spatial, boxToAxialConfig_axialToBoxConfig]

/-- Temporal-axial Dobrushin interdependence matrix on spatial box links `AxialBoxLink Λ`. -/
def axialDobrushinMatrix (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (i j : AxialBoxLink Λ) : ℝ :=
  if j.1.1 ∈ axialLinkNeighbors i.1.1 then axialTiltCoeff N β else 0

/-- Combined TV + Haar-`L²` off-diagonal oscillation bound for `axialSingleLinkKernel`:
    proved cleanly by lifting to `DobrushinUniqueness.oscAt_singleLinkKernel_other` and
    `SusceptibilityDobrushin.oscAt_singleLinkKernel_other_haarL2`! -/
theorem oscAt_axialSingleLinkKernel_other {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : SymmetricBox) {i j : AxialBoxLink Λ} (hne : j ≠ i)
    {f : AxialBoxConfig N Λ → ℝ} (hf : Continuous f) :
    oscAt j (axialSingleLinkKernel β Λ i f) ≤
      oscAt j f + axialDobrushinMatrix N β Λ i j * oscAt i f := by
  let f_lift : FiniteBoxConfig N Λ → ℝ := fun V => f (boxToAxialConfig Λ V)
  have hf_lift : Continuous f_lift := hf.comp (continuous_boxToAxialConfig Λ)
  have hne_box : j.1 ≠ i.1 := fun h => hne (Subtype.ext h)
  have hle_lift : oscAt j (axialSingleLinkKernel β Λ i f) ≤
      oscAt j.1 (DobrushinUniqueness.singleLinkKernel β Λ i.1 f_lift) := by
    refine oscAt_le j fun U v => ?_
    rw [axialSingleLinkKernel_eq_lift, axialSingleLinkKernel_eq_lift, axialToBoxConfig_update]
    exact abs_sub_update_le_oscAt j.1
      (bounded_of_continuous_compact (DobrushinUniqueness.continuous_singleLinkKernel β Λ i.1 hf_lift))
      (axialToBoxConfig Λ U) v
  have htv := DobrushinUniqueness.oscAt_singleLinkKernel_other hN hβ Λ hne_box hf_lift
  have hl2 := SusceptibilityDobrushin.oscAt_singleLinkKernel_other_haarL2 hN hβ Λ hne_box hf_lift
  rw [oscAt_lift_eq Λ i, oscAt_lift_eq Λ j] at htv hl2
  have hnbr_iff : j.1.1 ∈ axialLinkNeighbors i.1.1 ↔ j.1.1 ∈ DobrushinUniqueness.linkNeighbors i.1.1 := by
    rw [mem_axialLinkNeighbors_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, j.2⟩⟩
  unfold axialDobrushinMatrix axialTiltCoeff haarConst
  by_cases hnbr : j.1.1 ∈ DobrushinUniqueness.linkNeighbors i.1.1
  · have hnbr_ax : j.1.1 ∈ axialLinkNeighbors i.1.1 := hnbr_iff.mpr hnbr
    simp only [hnbr_ax, ↓reduceIte]
    unfold DobrushinUniqueness.dobrushinMatrix at htv
    unfold SusceptibilityDobrushin.haarDobrushinMatrix at hl2
    simp only [hnbr, ↓reduceIte] at htv hl2
    have hosc_nn : 0 ≤ oscAt i f := oscAt_nonneg i (bounded_of_continuous_compact hf)
    rcases le_total (Real.tanh β) ((1 / 2 : ℝ) * (if N = 2 then 1 else Real.sqrt 2 / (N : ℝ)) * β * Real.exp (3 * β)) with hle | hle
    · rw [min_eq_left hle]; exact hle_lift.trans htv
    · rw [min_eq_right hle]; exact hle_lift.trans hl2
  · have hnbr_ax : j.1.1 ∉ axialLinkNeighbors i.1.1 := fun h => hnbr (hnbr_iff.mp h)
    simp only [hnbr_ax, ↓reduceIte, zero_mul, add_zero]
    unfold DobrushinUniqueness.dobrushinMatrix at htv
    simp only [hnbr, ↓reduceIte, zero_mul, add_zero] at htv
    exact hle_lift.trans htv

set_option maxHeartbeats 800000 in
/-- **Anisotropic Time-Weight Row-Sum Bound (`12 + 2 cosh m'`)**:
    for `ψ l = (tB - l.site 0).toNat` and `m' ≥ 0`, every spatial link `i` obeys
    `∑ j, C^ax(i, j) * exp(-m' * ψ j) ≤ ((12 + 2 cosh m') * c₁) * exp(-m' * ψ i)`. -/
theorem axialDobrushinMatrix_anisotropic_weighted_sum_le {N : ℕ} (hN : 2 ≤ N)
    {β m' : ℝ} (hβ : 0 ≤ β) (hm' : 0 ≤ m') (Λ : SymmetricBox) (tB : ℤ)
    (i : AxialBoxLink Λ) :
    let ψ : Link → ℕ := fun l => (tB - l.site 0).toNat
    ∑ j : AxialBoxLink Λ, axialDobrushinMatrix N β Λ i j * Real.exp (-m' * (ψ j.1.1 : ℝ)) ≤
      ((12 + 2 * Real.cosh m') * axialTiltCoeff N β) * Real.exp (-m' * (ψ i.1.1 : ℝ)) := by
  intro ψ
  have hc1_nn : 0 ≤ axialTiltCoeff N β := axialTiltCoeff_nonneg hN hβ
  set S : Finset (AxialBoxLink Λ) :=
    Finset.univ.filter (fun j : AxialBoxLink Λ => j.1.1 ∈ axialLinkNeighbors i.1.1)
  have hsum_S :
      ∑ j : AxialBoxLink Λ, axialDobrushinMatrix N β Λ i j * Real.exp (-m' * (ψ j.1.1 : ℝ)) =
        ∑ j ∈ S, axialTiltCoeff N β * Real.exp (-m' * (ψ j.1.1 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : AxialBoxLink Λ => j.1.1 ∈ axialLinkNeighbors i.1.1)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : AxialBoxLink Λ => j.1.1 ∉ axialLinkNeighbors i.1.1),
        axialDobrushinMatrix N β Λ i j * Real.exp (-m' * (ψ j.1.1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot : j.1.1 ∉ axialLinkNeighbors i.1.1 := (Finset.mem_filter.mp hj).2
        simp [axialDobrushinMatrix, hnot]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmem : j.1.1 ∈ axialLinkNeighbors i.1.1 := (Finset.mem_filter.mp hj).2
    simp [axialDobrushinMatrix, hmem]
  rw [hsum_S, ← Finset.mul_sum]
  -- Split `S` into same-time-slice spatial neighbors `S_sp` and temporal-adjacent neighbors `S_tm`.
  set S_sp : Finset (AxialBoxLink Λ) := S.filter (fun j => j.1.1.site 0 = i.1.1.site 0)
  set S_tm : Finset (AxialBoxLink Λ) := S.filter (fun j => j.1.1.site 0 ≠ i.1.1.site 0)
  have hsplit : ∑ j ∈ S, Real.exp (-m' * (ψ j.1.1 : ℝ)) =
      (∑ j ∈ S_sp, Real.exp (-m' * (ψ j.1.1 : ℝ))) +
      (∑ j ∈ S_tm, Real.exp (-m' * (ψ j.1.1 : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not S (fun j => j.1.1.site 0 = i.1.1.site 0) _).symm
  -- Map `j ↦ j.1.1` is injective on `AxialBoxLink Λ`.
  have hinj_link : Function.Injective (fun j : AxialBoxLink Λ => j.1.1) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  -- Spatial part: at most `12` terms, each with identical weight `exp(-m' * ψ i)`.
  have hS_sp_card : S_sp.card ≤ 12 := by
    have hsub : S_sp.image (fun j => j.1.1) ⊆ spatialSliceNeighbors i.1.1 := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      rcases Finset.mem_filter.mp hj with ⟨hjS, hsite0⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjS).2, hsite0⟩
    calc S_sp.card = (S_sp.image (fun j => j.1.1)).card :=
          (Finset.card_image_of_injective S_sp hinj_link).symm
      _ ≤ (spatialSliceNeighbors i.1.1).card := Finset.card_le_card hsub
      _ = 12 := spatialSliceNeighbors_card i.2
  have hsp_le : ∑ j ∈ S_sp, Real.exp (-m' * (ψ j.1.1 : ℝ)) ≤
      12 * Real.exp (-m' * (ψ i.1.1 : ℝ)) := by
    have heq : ∑ j ∈ S_sp, Real.exp (-m' * (ψ j.1.1 : ℝ)) =
        (S_sp.card : ℝ) * Real.exp (-m' * (ψ i.1.1 : ℝ)) := by
      have hpt : ∀ j ∈ S_sp, Real.exp (-m' * (ψ j.1.1 : ℝ)) = Real.exp (-m' * (ψ i.1.1 : ℝ)) := by
        intro j hj
        have h0 : j.1.1.site 0 = i.1.1.site 0 := (Finset.mem_filter.mp hj).2
        simp [ψ, h0]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS_sp_card) (Real.exp_pos _).le
  -- Temporal part: image lies inside `temporalAdjacentNeighbors i.1.1 = {l₊, l₋}`.
  let lPlus : Link := ⟨shiftSite i.1.1.site 0, i.1.1.dir⟩
  let lMinus : Link := ⟨shiftSiteNeg i.1.1.site 0, i.1.1.dir⟩
  have hS_tm_sub : S_tm.image (fun j => j.1.1) ⊆ temporalAdjacentNeighbors i.1.1 := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
    rcases Finset.mem_filter.mp hj with ⟨hjS, hne0⟩
    have hax : j.1.1 ∈ axialLinkNeighbors i.1.1 := (Finset.mem_filter.mp hjS).2
    rw [axialLinkNeighbors_eq_union i.2, Finset.mem_union] at hax
    rcases hax with hsp | htm
    · exact absurd (Finset.mem_filter.mp hsp).2 hne0
    · exact htm
  have htm_le_sum : ∑ j ∈ S_tm, Real.exp (-m' * (ψ j.1.1 : ℝ)) ≤
      Real.exp (-m' * (ψ lPlus : ℝ)) + Real.exp (-m' * (ψ lMinus : ℝ)) := by
    have himg : ∑ j ∈ S_tm, Real.exp (-m' * (ψ j.1.1 : ℝ)) =
        ∑ l ∈ S_tm.image (fun j => j.1.1), Real.exp (-m' * (ψ l : ℝ)) :=
      (Finset.sum_image (s := S_tm) (f := fun l : Link => Real.exp (-m' * (ψ l : ℝ)))
        (g := fun j : AxialBoxLink Λ => j.1.1) (fun a _ b _ h => hinj_link h)).symm
    rw [himg]
    calc ∑ l ∈ S_tm.image (fun j => j.1.1), Real.exp (-m' * (ψ l : ℝ))
        ≤ ∑ l ∈ temporalAdjacentNeighbors i.1.1, Real.exp (-m' * (ψ l : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_tm_sub (fun _ _ _ => (Real.exp_pos _).le)
      _ = Real.exp (-m' * (ψ lPlus : ℝ)) + Real.exp (-m' * (ψ lMinus : ℝ)) := by
          have hne_pm : lPlus ≠ lMinus := by
            intro h
            have hs := congrFun (congrArg Link.site h) 0
            simp [lPlus, lMinus, shiftSite, shiftSiteNeg, unitStep] at hs
            omega
          unfold temporalAdjacentNeighbors
          exact Finset.sum_pair hne_pm
  have htm_cosh : Real.exp (-m' * (ψ lPlus : ℝ)) + Real.exp (-m' * (ψ lMinus : ℝ)) ≤
      2 * Real.cosh m' * Real.exp (-m' * (ψ i.1.1 : ℝ)) := by
    have hlPlus_0 : lPlus.site 0 = i.1.1.site 0 + 1 := by simp [lPlus, shiftSite, unitStep]
    have hlMinus_0 : lMinus.site 0 = i.1.1.site 0 - 1 := by simp [lMinus, shiftSiteNeg, unitStep]
    by_cases hlt : i.1.1.site 0 < tB
    · have hψ_p : (ψ lPlus : ℝ) = (ψ i.1.1 : ℝ) - 1 := by
        have hnat : ψ lPlus + 1 = ψ i.1.1 := by dsimp only [ψ]; rw [hlPlus_0]; omega
        have hcast : (ψ lPlus : ℝ) + 1 = (ψ i.1.1 : ℝ) := by exact_mod_cast hnat
        linarith only [hcast]
      have hψ_m : (ψ lMinus : ℝ) = (ψ i.1.1 : ℝ) + 1 := by
        have hnat : ψ lMinus = ψ i.1.1 + 1 := by dsimp only [ψ]; rw [hlMinus_0]; omega
        exact_mod_cast hnat
      rw [hψ_p, hψ_m, Real.cosh_eq]
      have h1 : Real.exp (-m' * ((ψ i.1.1 : ℝ) - 1)) = Real.exp m' * Real.exp (-m' * (ψ i.1.1 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-m' * ((ψ i.1.1 : ℝ) + 1)) = Real.exp (-m') * Real.exp (-m' * (ψ i.1.1 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2]
      exact le_of_eq (by ring)
    · have hψ0 : ψ i.1.1 = 0 := by dsimp only [ψ]; omega
      rw [hψ0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      have h1 : Real.exp (-m' * (ψ lPlus : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hm', Nat.cast_nonneg (α := ℝ) (ψ lPlus)])
      have h2 : Real.exp (-m' * (ψ lMinus : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [hm', Nat.cast_nonneg (α := ℝ) (ψ lMinus)])
      have hcosh : 1 ≤ Real.cosh m' := by
        rw [Real.cosh_eq]
        linarith only [Real.add_one_le_exp m', Real.add_one_le_exp (-m')]
      linarith only [h1, h2, hcosh]
  rw [hsplit]
  calc axialTiltCoeff N β *
        ((∑ j ∈ S_sp, Real.exp (-m' * (ψ j.1.1 : ℝ))) +
         (∑ j ∈ S_tm, Real.exp (-m' * (ψ j.1.1 : ℝ))))
      ≤ axialTiltCoeff N β *
        (12 * Real.exp (-m' * (ψ i.1.1 : ℝ)) +
         2 * Real.cosh m' * Real.exp (-m' * (ψ i.1.1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hsp_le (htm_le_sum.trans htm_cosh)) hc1_nn
    _ = ((12 + 2 * Real.cosh m') * axialTiltCoeff N β) * Real.exp (-m' * (ψ i.1.1 : ℝ)) := by ring

/-- **Isotropic Depth-Weight Row-Sum Bound (`14 * c₁ * exp m'`)**:
    for any 1-Lipschitz `ψ : Link → ℕ` along `linkNeighbors` and `m' ≥ 0`, every spatial link `i`
    obeys `∑ j, C^ax(i, j) * exp(-m' * ψ j) ≤ (14 * c₁ * exp m') * exp(-m' * ψ i)`. -/
theorem axialDobrushinMatrix_isotropic_weighted_sum_le {N : ℕ} (hN : 2 ≤ N)
    {β m' : ℝ} (hβ : 0 ≤ β) (hm' : 0 ≤ m') (Λ : SymmetricBox) (ψ : Link → ℕ)
    (hψ_lip : ∀ l l' : Link, l' ∈ DobrushinUniqueness.linkNeighbors l → ψ l ≤ ψ l' + 1)
    (i : AxialBoxLink Λ) :
    ∑ j : AxialBoxLink Λ, axialDobrushinMatrix N β Λ i j * Real.exp (-m' * (ψ j.1.1 : ℝ)) ≤
      (14 * axialTiltCoeff N β * Real.exp m') * Real.exp (-m' * (ψ i.1.1 : ℝ)) := by
  have hc1_nn : 0 ≤ axialTiltCoeff N β := axialTiltCoeff_nonneg hN hβ
  set S : Finset (AxialBoxLink Λ) :=
    Finset.univ.filter (fun j : AxialBoxLink Λ => j.1.1 ∈ axialLinkNeighbors i.1.1)
  have hsum_S :
      ∑ j : AxialBoxLink Λ, axialDobrushinMatrix N β Λ i j * Real.exp (-m' * (ψ j.1.1 : ℝ)) =
        ∑ j ∈ S, axialTiltCoeff N β * Real.exp (-m' * (ψ j.1.1 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : AxialBoxLink Λ => j.1.1 ∈ axialLinkNeighbors i.1.1)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : AxialBoxLink Λ => j.1.1 ∉ axialLinkNeighbors i.1.1),
        axialDobrushinMatrix N β Λ i j * Real.exp (-m' * (ψ j.1.1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot : j.1.1 ∉ axialLinkNeighbors i.1.1 := (Finset.mem_filter.mp hj).2
        simp [axialDobrushinMatrix, hnot]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmem : j.1.1 ∈ axialLinkNeighbors i.1.1 := (Finset.mem_filter.mp hj).2
    simp [axialDobrushinMatrix, hmem]
  have hinj_link : Function.Injective (fun j : AxialBoxLink Λ => j.1.1) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  have hcard_le : S.card ≤ 14 := by
    have hsub : S.image (fun j => j.1.1) ⊆ axialLinkNeighbors i.1.1 := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    calc S.card = (S.image (fun j => j.1.1)).card :=
          (Finset.card_image_of_injective S hinj_link).symm
      _ ≤ (axialLinkNeighbors i.1.1).card := Finset.card_le_card hsub
      _ = 14 := axialLinkNeighbors_card i.2
  rw [hsum_S]
  calc ∑ j ∈ S, axialTiltCoeff N β * Real.exp (-m' * (ψ j.1.1 : ℝ))
      ≤ ∑ _j ∈ S, axialTiltCoeff N β * (Real.exp m' * Real.exp (-m' * (ψ i.1.1 : ℝ))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hnbr : j.1.1 ∈ DobrushinUniqueness.linkNeighbors i.1.1 :=
          ((mem_axialLinkNeighbors_iff i.1.1 j.1.1).mp (Finset.mem_filter.mp hj).2).1
        have hlip : (ψ i.1.1 : ℝ) ≤ (ψ j.1.1 : ℝ) + 1 := by exact_mod_cast hψ_lip i.1.1 j.1.1 hnbr
        have hexp : Real.exp (-m' * (ψ j.1.1 : ℝ)) ≤ Real.exp m' * Real.exp (-m' * (ψ i.1.1 : ℝ)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith only [hm', hlip])
        exact mul_le_mul_of_nonneg_left hexp hc1_nn
    _ = (S.card : ℝ) * (axialTiltCoeff N β * (Real.exp m' * Real.exp (-m' * (ψ i.1.1 : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (14 : ℝ) * (axialTiltCoeff N β * (Real.exp m' * Real.exp (-m' * (ψ i.1.1 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) ?_
        exact mul_nonneg hc1_nn (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = (14 * axialTiltCoeff N β * Real.exp m') * Real.exp (-m' * (ψ i.1.1 : ℝ)) := by ring

/-! ## 5. Axial Single-Link Fubini Invariance & Anisotropic Exponential Clustering (`m_ax`) -/

lemma integral_single_link_axialPlaqSetWeight_kernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (P : Finset Plaquette) (i : AxialBoxLink Λ)
    (hmatch : P.filter (fun p => i.1.1 ∈ plaquetteBoundaryLinks p) =
      Λ.boxPlaquettes.filter (fun p => i.1.1 ∈ plaquetteBoundaryLinks p))
    (f : AxialBoxConfig N Λ → ℝ) (U : AxialBoxConfig N Λ) :
    ∫ u : SUN N,
        axialPlaqSetWeight β Λ P (Function.update U i u) *
          axialSingleLinkKernel β Λ i f (Function.update U i u)
      ∂(sunHaarMeasure N) =
    ∫ u : SUN N,
        axialPlaqSetWeight β Λ P (Function.update U i u) * f (Function.update U i u)
      ∂(sunHaarMeasure N) := by
  have h1 : ∀ u : SUN N,
      axialPlaqSetWeight β Λ P (Function.update U i u) *
        axialSingleLinkKernel β Λ i f (Function.update U i u) =
      DobrushinUniqueness.plaqSetWeight β Λ P (Function.update (axialToBoxConfig Λ U) i.1 u) *
        DobrushinUniqueness.singleLinkKernel β Λ i.1 (fun V => f (boxToAxialConfig Λ V))
          (Function.update (axialToBoxConfig Λ U) i.1 u) := fun u => by
    unfold axialPlaqSetWeight
    rw [axialSingleLinkKernel_eq_lift, axialToBoxConfig_update]
  have h2 : ∀ u : SUN N,
      axialPlaqSetWeight β Λ P (Function.update U i u) * f (Function.update U i u) =
      DobrushinUniqueness.plaqSetWeight β Λ P (Function.update (axialToBoxConfig Λ U) i.1 u) *
        (fun V => f (boxToAxialConfig Λ V)) (Function.update (axialToBoxConfig Λ U) i.1 u) := fun u => by
    unfold axialPlaqSetWeight
    dsimp only
    rw [axialToBoxConfig_update, boxToAxialConfig_update_spatial, boxToAxialConfig_axialToBoxConfig]
  simp_rw [h1, h2]
  exact DobrushinUniqueness.integral_single_link_plaqSetWeight_kernel β Λ P i.1 hmatch
    (fun V => f (boxToAxialConfig Λ V)) (axialToBoxConfig Λ U)

/-- Axial conditioning normalization `Z^ax(u_B)` integrating over spatial links outside `B`. -/
def axialCondZ {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    (u_B : {l : AxialBoxLink Λ // l.1.1 ∈ B} → SUN N) : ℝ :=
  ∫ u_I : {l : AxialBoxLink Λ // l.1.1 ∉ B} → SUN N,
    axialBoxWeight β Λ
      ((splitPredEquiv (α := SUN N) (fun l : AxialBoxLink Λ => l.1.1 ∈ B)).symm (u_B, u_I))
    ∂(Measure.pi (fun _ : {l : AxialBoxLink Λ // l.1.1 ∉ B} => sunHaarMeasure N))

/-- Axial conditional Gibbs expectation `E^ax[f | U_B = u_B]`. -/
def axialCondExp {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    (u_B : {l : AxialBoxLink Λ // l.1.1 ∈ B} → SUN N) (f : AxialBoxConfig N Λ → ℝ) : ℝ :=
  (axialCondZ β Λ B u_B)⁻¹ *
    ∫ u_I : {l : AxialBoxLink Λ // l.1.1 ∉ B} → SUN N,
      axialBoxWeight β Λ
        ((splitPredEquiv (α := SUN N) (fun l : AxialBoxLink Λ => l.1.1 ∈ B)).symm (u_B, u_I)) *
      f ((splitPredEquiv (α := SUN N) (fun l : AxialBoxLink Λ => l.1.1 ∈ B)).symm (u_B, u_I))
      ∂(Measure.pi (fun _ : {l : AxialBoxLink Λ // l.1.1 ∉ B} => sunHaarMeasure N))

lemma axialCondZ_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    (u_B : {l : AxialBoxLink Λ // l.1.1 ∈ B} → SUN N) :
    0 < axialCondZ β Λ B u_B := by
  let eB := splitPredEquiv (α := SUN N) (fun l : AxialBoxLink Λ => l.1.1 ∈ B)
  let μI := Measure.pi (fun _ : {l : AxialBoxLink Λ // l.1.1 ∉ B} => sunHaarMeasure N)
  have hcont : Continuous (fun u_I : {l : AxialBoxLink Λ // l.1.1 ∉ B} → SUN N =>
      axialBoxWeight β Λ (eB.symm (u_B, u_I))) :=
    (continuous_axialBoxWeight β Λ).comp
      (continuous_splitPredEquiv_symm.comp (continuous_const.prodMk continuous_id))
  obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : ∫ _u_I, axialBoxWeight β Λ (eB.symm (u_B, u₀)) ∂μI ≤ axialCondZ β Λ B u_B :=
    integral_mono (integrable_const _) (integrable_of_cont hcont) (fun u_I => hmin (Set.mem_univ u_I))
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (axialBoxWeight_pos β Λ _) hle

lemma continuous_axialCondZ {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link) :
    Continuous (axialCondZ (N := N) β Λ B) := by
  let μI := Measure.pi (fun _ : {l : AxialBoxLink Λ // l.1.1 ∉ B} => sunHaarMeasure N)
  exact continuous_integral_compact_param μI
    ((continuous_axialBoxWeight β Λ).comp continuous_splitPredEquiv_symm)

lemma continuous_axialCondExp {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    {f : AxialBoxConfig N Λ → ℝ} (hf : Continuous f) :
    Continuous (fun u_B : {l : AxialBoxLink Λ // l.1.1 ∈ B} → SUN N => axialCondExp β Λ B u_B f) := by
  let eB := splitPredEquiv (α := SUN N) (fun l : AxialBoxLink Λ => l.1.1 ∈ B)
  let μI := Measure.pi (fun _ : {l : AxialBoxLink Λ // l.1.1 ∉ B} => sunHaarMeasure N)
  unfold axialCondExp
  have hinv : Continuous (fun u_B : {l : AxialBoxLink Λ // l.1.1 ∈ B} → SUN N =>
      (axialCondZ β Λ B u_B)⁻¹) :=
    (continuous_axialCondZ β Λ B).inv₀ fun u_B => (axialCondZ_pos β Λ B u_B).ne'
  have hnum : Continuous (fun u_B : {l : AxialBoxLink Λ // l.1.1 ∈ B} → SUN N =>
      ∫ u_I, axialBoxWeight β Λ (eB.symm (u_B, u_I)) * f (eB.symm (u_B, u_I)) ∂μI) :=
    continuous_integral_compact_param μI
      (((continuous_axialBoxWeight β Λ).mul hf).comp continuous_splitPredEquiv_symm)
  exact hinv.mul hnum

lemma axialCondExp_singleLinkKernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    (u_B : {l : AxialBoxLink Λ // l.1.1 ∈ B} → SUN N)
    (i : AxialBoxLink Λ) (hi : i.1.1 ∉ B)
    {f : AxialBoxConfig N Λ → ℝ} (hf : Continuous f) :
    axialCondExp β Λ B u_B (axialSingleLinkKernel β Λ i f) = axialCondExp β Λ B u_B f := by
  unfold axialCondExp
  congr 1
  let eB := splitPredEquiv (α := SUN N) (fun l : AxialBoxLink Λ => l.1.1 ∈ B)
  let V_I := {l : AxialBoxLink Λ // l.1.1 ∉ B}
  let i' : V_I := ⟨i, hi⟩
  let eI := splitCoordEquiv (α := SUN N) i'
  have hmp := measurePreserving_splitCoordEquiv_symm (sunHaarMeasure N) i'
  let μrest := Measure.pi (fun _ : {k : V_I // k ≠ i'} => sunHaarMeasure N)
  have heI_cont : Continuous eI.symm := by
    refine continuous_pi fun k => ?_
    change Continuous (fun p : SUN N × ({k : V_I // k ≠ i'} → SUN N) =>
      if hk : k = i' then p.1 else p.2 ⟨k, hk⟩)
    by_cases hk : k = i'
    · simp only [hk, ↓reduceDIte]; exact continuous_fst
    · simp only [hk, ↓reduceDIte]
      exact (continuous_apply (⟨k, hk⟩ : {k : V_I // k ≠ i'})).comp continuous_snd
  have hglue_cont : Continuous (fun z : SUN N × ({k : V_I // k ≠ i'} → SUN N) =>
      eB.symm (u_B, eI.symm z)) :=
    continuous_splitPredEquiv_symm.comp (continuous_const.prodMk heI_cont)
  have hint_lhs : Integrable
      (fun z : SUN N × ({k : V_I // k ≠ i'} → SUN N) =>
        axialBoxWeight β Λ (eB.symm (u_B, eI.symm z)) *
          axialSingleLinkKernel β Λ i f (eB.symm (u_B, eI.symm z)))
      ((sunHaarMeasure N).prod μrest) :=
    integrable_of_cont
      (((continuous_axialBoxWeight β Λ).mul (continuous_axialSingleLinkKernel β Λ i hf)).comp hglue_cont)
  have hint_rhs : Integrable
      (fun z : SUN N × ({k : V_I // k ≠ i'} → SUN N) =>
        axialBoxWeight β Λ (eB.symm (u_B, eI.symm z)) * f (eB.symm (u_B, eI.symm z)))
      ((sunHaarMeasure N).prod μrest) :=
    integrable_of_cont (((continuous_axialBoxWeight β Λ).mul hf).comp hglue_cont)
  change (∫ u_I : V_I → SUN N,
      axialBoxWeight β Λ (eB.symm (u_B, u_I)) * axialSingleLinkKernel β Λ i f (eB.symm (u_B, u_I))
      ∂(Measure.pi (fun _ : V_I => sunHaarMeasure N))) =
    ∫ u_I : V_I → SUN N,
      axialBoxWeight β Λ (eB.symm (u_B, u_I)) * f (eB.symm (u_B, u_I))
      ∂(Measure.pi (fun _ : V_I => sunHaarMeasure N))
  rw [← hmp.integral_comp' (fun u_I =>
        axialBoxWeight β Λ (eB.symm (u_B, u_I)) * axialSingleLinkKernel β Λ i f (eB.symm (u_B, u_I))),
      ← hmp.integral_comp' (fun u_I =>
        axialBoxWeight β Λ (eB.symm (u_B, u_I)) * f (eB.symm (u_B, u_I))),
      integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun rest => ?_)
  let U₀ : AxialBoxConfig N Λ := eB.symm (u_B, eI.symm (1, rest))
  have hupd : ∀ u : SUN N, eB.symm (u_B, eI.symm (u, rest)) = Function.update U₀ i u := by
    intro u; funext l
    by_cases hl : l = i
    · subst hl
      simp [eB, eI, i', splitPredEquiv, splitCoordEquiv, hi]
    · by_cases hlB : l.1.1 ∈ B
      · simp [eB, U₀, splitPredEquiv, hl, hlB]
      · have hne' : (⟨l, hlB⟩ : V_I) ≠ i' := fun h => hl (congrArg Subtype.val h)
        simp [eB, eI, U₀, splitPredEquiv, splitCoordEquiv, hl, hlB, hne']
  simp_rw [hupd]
  exact integral_single_link_axialPlaqSetWeight_kernel β Λ Λ.boxPlaquettes i rfl f U₀

lemma abs_axialCondExp_sub_le_osc {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    (u₁ u₂ : {l : AxialBoxLink Λ // l.1.1 ∈ B} → SUN N)
    {g : AxialBoxConfig N Λ → ℝ} (hg : Continuous g) {R : ℝ}
    (hosc : ∀ U U' : AxialBoxConfig N Λ, |g U - g U'| ≤ R) :
    |axialCondExp β Λ B u₁ g - axialCondExp β Λ B u₂ g| ≤ R := by
  let eB := splitPredEquiv (α := SUN N) (fun l : AxialBoxLink Λ => l.1.1 ∈ B)
  let μI := Measure.pi (fun _ : {l : AxialBoxLink Λ // l.1.1 ∉ B} => sunHaarMeasure N)
  have hZ1 : 0 < axialCondZ β Λ B u₁ := axialCondZ_pos β Λ B u₁
  have hZ2 : 0 < axialCondZ β Λ B u₂ := axialCondZ_pos β Λ B u₂
  have hw_cont : ∀ u_B : {l : AxialBoxLink Λ // l.1.1 ∈ B} → SUN N,
      Continuous (fun u_I : {l : AxialBoxLink Λ // l.1.1 ∉ B} → SUN N =>
        axialBoxWeight β Λ (eB.symm (u_B, u_I))) := fun u_B =>
    (continuous_axialBoxWeight β Λ).comp
      (continuous_splitPredEquiv_symm.comp (continuous_const.prodMk continuous_id))
  have hg_cont : ∀ u_B : {l : AxialBoxLink Λ // l.1.1 ∈ B} → SUN N,
      Continuous (fun u_I : {l : AxialBoxLink Λ // l.1.1 ∉ B} → SUN N =>
        g (eB.symm (u_B, u_I))) := fun u_B =>
    hg.comp (continuous_splitPredEquiv_symm.comp (continuous_const.prodMk continuous_id))
  have hpt : ∀ U : AxialBoxConfig N Λ, |g U - axialCondExp β Λ B u₂ g| ≤ R := by
    intro U
    have hrew : g U - axialCondExp β Λ B u₂ g =
        (axialCondZ β Λ B u₂)⁻¹ * ∫ u_I, axialBoxWeight β Λ (eB.symm (u₂, u_I)) *
          (g U - g (eB.symm (u₂, u_I))) ∂μI := by
      unfold axialCondExp
      have hfun : (fun u_I : {l : AxialBoxLink Λ // l.1.1 ∉ B} → SUN N =>
            axialBoxWeight β Λ (eB.symm (u₂, u_I)) * (g U - g (eB.symm (u₂, u_I)))) =
          fun u_I => g U * axialBoxWeight β Λ (eB.symm (u₂, u_I)) -
            axialBoxWeight β Λ (eB.symm (u₂, u_I)) * g (eB.symm (u₂, u_I)) := by
        funext u_I; ring
      have ha : Integrable (fun u_I => g U * axialBoxWeight β Λ (eB.symm (u₂, u_I))) μI :=
        (integrable_of_cont (hw_cont u₂)).const_mul (g U)
      have hb : Integrable (fun u_I =>
          axialBoxWeight β Λ (eB.symm (u₂, u_I)) * g (eB.symm (u₂, u_I))) μI :=
        integrable_of_cont ((hw_cont u₂).mul (hg_cont u₂))
      rw [hfun, integral_sub ha hb, integral_const_mul]
      dsimp only [μI, eB]
      change g U - (axialCondZ β Λ B u₂)⁻¹ * _ =
        (axialCondZ β Λ B u₂)⁻¹ * (g U * axialCondZ β Λ B u₂ - _)
      field_simp [hZ2.ne']
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hZ2)]
    have hnum : |∫ u_I, axialBoxWeight β Λ (eB.symm (u₂, u_I)) *
        (g U - g (eB.symm (u₂, u_I))) ∂μI| ≤ axialCondZ β Λ B u₂ * R := by
      calc |∫ u_I, axialBoxWeight β Λ (eB.symm (u₂, u_I)) * (g U - g (eB.symm (u₂, u_I))) ∂μI|
          ≤ ∫ u_I, |axialBoxWeight β Λ (eB.symm (u₂, u_I)) * (g U - g (eB.symm (u₂, u_I)))| ∂μI := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun u_I => axialBoxWeight β Λ (eB.symm (u₂, u_I)) * (g U - g (eB.symm (u₂, u_I))))
        _ ≤ ∫ u_I, axialBoxWeight β Λ (eB.symm (u₂, u_I)) * R ∂μI := by
            refine integral_mono
              (integrable_of_cont ((hw_cont u₂).mul (continuous_const.sub (hg_cont u₂))).abs)
              (integrable_of_cont ((hw_cont u₂).mul continuous_const)) fun u_I => ?_
            have hw_pos : 0 < axialBoxWeight β Λ (eB.symm (u₂, u_I)) := axialBoxWeight_pos β Λ _
            rw [abs_mul, abs_of_pos hw_pos]
            exact mul_le_mul_of_nonneg_left (hosc U _) hw_pos.le
        _ = axialCondZ β Λ B u₂ * R := by rw [integral_mul_const]; rfl
    calc (axialCondZ β Λ B u₂)⁻¹ * |∫ u_I, axialBoxWeight β Λ (eB.symm (u₂, u_I)) *
            (g U - g (eB.symm (u₂, u_I))) ∂μI|
        ≤ (axialCondZ β Λ B u₂)⁻¹ * (axialCondZ β Λ B u₂ * R) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZ2.le)
      _ = R := by field_simp [hZ2.ne']
  have hrew1 : axialCondExp β Λ B u₁ g - axialCondExp β Λ B u₂ g =
      (axialCondZ β Λ B u₁)⁻¹ * ∫ u_I, axialBoxWeight β Λ (eB.symm (u₁, u_I)) *
        (g (eB.symm (u₁, u_I)) - axialCondExp β Λ B u₂ g) ∂μI := by
    have hfun : (fun u_I : {l : AxialBoxLink Λ // l.1.1 ∉ B} → SUN N =>
          axialBoxWeight β Λ (eB.symm (u₁, u_I)) *
          (g (eB.symm (u₁, u_I)) - axialCondExp β Λ B u₂ g)) =
        fun u_I => axialBoxWeight β Λ (eB.symm (u₁, u_I)) * g (eB.symm (u₁, u_I)) -
          axialCondExp β Λ B u₂ g * axialBoxWeight β Λ (eB.symm (u₁, u_I)) := by
      funext u_I; ring
    have ha : Integrable (fun u_I =>
        axialBoxWeight β Λ (eB.symm (u₁, u_I)) * g (eB.symm (u₁, u_I))) μI :=
      integrable_of_cont ((hw_cont u₁).mul (hg_cont u₁))
    have hb : Integrable (fun u_I =>
        axialCondExp β Λ B u₂ g * axialBoxWeight β Λ (eB.symm (u₁, u_I))) μI :=
      (integrable_of_cont (hw_cont u₁)).const_mul _
    rw [hfun, integral_sub ha hb, integral_const_mul]
    unfold axialCondExp
    dsimp only [μI, eB]
    change (axialCondZ β Λ B u₁)⁻¹ * _ - _ =
      (axialCondZ β Λ B u₁)⁻¹ * (_ - _ * axialCondZ β Λ B u₁)
    field_simp [hZ1.ne']
  rw [hrew1, abs_mul, abs_of_pos (inv_pos.mpr hZ1)]
  have hnum1 : |∫ u_I, axialBoxWeight β Λ (eB.symm (u₁, u_I)) *
      (g (eB.symm (u₁, u_I)) - axialCondExp β Λ B u₂ g) ∂μI| ≤ axialCondZ β Λ B u₁ * R := by
    calc |∫ u_I, axialBoxWeight β Λ (eB.symm (u₁, u_I)) *
            (g (eB.symm (u₁, u_I)) - axialCondExp β Λ B u₂ g) ∂μI|
        ≤ ∫ u_I, |axialBoxWeight β Λ (eB.symm (u₁, u_I)) *
            (g (eB.symm (u₁, u_I)) - axialCondExp β Λ B u₂ g)| ∂μI := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun u_I => axialBoxWeight β Λ (eB.symm (u₁, u_I)) *
              (g (eB.symm (u₁, u_I)) - axialCondExp β Λ B u₂ g))
      _ ≤ ∫ u_I, axialBoxWeight β Λ (eB.symm (u₁, u_I)) * R ∂μI := by
          refine integral_mono
            (integrable_of_cont ((hw_cont u₁).mul ((hg_cont u₁).sub continuous_const)).abs)
            (integrable_of_cont ((hw_cont u₁).mul continuous_const)) fun u_I => ?_
          have hw_pos : 0 < axialBoxWeight β Λ (eB.symm (u₁, u_I)) := axialBoxWeight_pos β Λ _
          rw [abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_left (hpt _) hw_pos.le
      _ = axialCondZ β Λ B u₁ * R := by rw [integral_mul_const]; rfl
  calc (axialCondZ β Λ B u₁)⁻¹ * |∫ u_I, axialBoxWeight β Λ (eB.symm (u₁, u_I)) *
          (g (eB.symm (u₁, u_I)) - axialCondExp β Λ B u₂ g) ∂μI|
      ≤ (axialCondZ β Λ B u₁)⁻¹ * (axialCondZ β Λ B u₁ * R) :=
        mul_le_mul_of_nonneg_left hnum1 (inv_nonneg.mpr hZ1.le)
    _ = R := by field_simp [hZ1.ne']

set_option maxHeartbeats 800000 in
/-- **Anisotropic 4D Temporal-Axial Exponential Clustering Theorem**:
    for all `N ≥ 2`, `β > 0` with `14 * axialTiltCoeff N β < 1`, and all continuous bounded
    gauge-invariant real local observables `F, G` supported in `A, B ⊆ Λ.boxLinks` separated in
    Euclidean time by `d`, `|Cov_{Λ, β}(F, G)| ≤ |A| * M_F * M_G * exp(-m_ax * d)` where
    `m_ax = axialMassGap (axialTiltCoeff N β)` satisfies `(12 + 2 cosh m_ax) * c₁ = 1`. -/
theorem axial_anisotropic_clustering_4D {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (h14 : 14 * axialTiltCoeff N β < 1)
    (Λ : SymmetricBox) (A B : Finset Link) (F G : GaugeConfig N → ℝ) (d : ℕ)
    (hA_sub : A ⊆ Λ.boxLinks) (hB_sub : B ⊆ Λ.boxLinks)
    (hF_gauge : ∀ g U, F (gaugeAct g U) = F U)
    (hG_gauge : ∀ g U, G (gaugeAct g U) = G U)
    (hF_loc : ∀ U V, (∀ l ∈ A, U l = V l) → F U = F V)
    (hG_loc : ∀ U V, (∀ l ∈ B, U l = V l) → G U = G V)
    (hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hG_cont : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)))
    (hsep : ∀ l₁ ∈ A, ∀ l₂ ∈ B, (d : ℤ) ≤ l₂.site 0 - l₁.site 0)
    (M_F M_G : ℝ) (hMF : 0 ≤ M_F) (hMG : 0 ≤ M_G)
    (hF_bdd : ∀ U, |F U| ≤ M_F) (hG_bdd : ∀ U, |G U| ≤ M_G) :
    ‖boxWilsonCovariance (sunHaarMeasure N) β Λ
        (fun U => (F U : ℂ)) (fun U => (G U : ℂ))‖ ≤
      (A.card : ℝ) * M_F * M_G * Real.exp (-axialMassGap (axialTiltCoeff N β) * (d : ℝ)) := by
  set c1 : ℝ := axialTiltCoeff N β
  have hc1_pos : 0 < c1 := axialTiltCoeff_pos hN hβ
  set m : ℝ := axialMassGap c1
  have hm_pos : 0 < m := axialMassGap_pos hc1_pos h14
  have hF_boxLoc : ∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V :=
    fun U V h => hF_loc U V fun l hl => h l (hA_sub hl)
  have hG_boxLoc : ∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) → G U = G V :=
    fun U V h => hG_loc U V fun l hl => h l (hB_sub hl)
  rw [norm_boxWilsonCovariance_eq_axial N β Λ F G hF_gauge hG_gauge hF_boxLoc hG_boxLoc hF_cont hG_cont]
  have hZpos : 0 < axialBoxPartitionFn N β Λ := axialBoxPartitionFn_pos hN hβ.le Λ
  let f : AxialBoxConfig N Λ → ℝ := fun U => F (extendBoxConfig (axialToBoxConfig Λ U))
  let g : AxialBoxConfig N Λ → ℝ := fun U => G (extendBoxConfig (axialToBoxConfig Λ U))
  have hf_cont : Continuous f := hF_cont.comp (continuous_axialToBoxConfig Λ)
  have hg_cont : Continuous g := hG_cont.comp (continuous_axialToBoxConfig Λ)
  -- Case 1: `A = ∅`
  by_cases hA : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hF_const : ∀ U : GaugeConfig N, F U = F (fun _ => 1) := fun U =>
      hF_loc U (fun _ => 1) fun l hl => by rw [hA] at hl; exact (Finset.notMem_empty l hl).elim
    have hFG : axialBoxExpectationReal N β Λ (fun U => F U * G U) =
        F (fun _ => 1) * axialBoxExpectationReal N β Λ G := by
      unfold axialBoxExpectationReal
      simp_rw [hF_const]
      have hfun : (fun U : AxialBoxConfig N Λ =>
            axialBoxWeight β Λ U * (F (fun _ => 1) * G (extendBoxConfig (axialToBoxConfig Λ U)))) =
          fun U => F (fun _ => 1) * (axialBoxWeight β Λ U * G (extendBoxConfig (axialToBoxConfig Λ U))) := by
        funext U; ring
      rw [hfun, integral_const_mul]; ring
    have hF1 : axialBoxExpectationReal N β Λ F = F (fun _ => 1) := by
      unfold axialBoxExpectationReal
      simp_rw [hF_const]
      rw [integral_mul_const]
      change (axialBoxPartitionFn N β Λ)⁻¹ * (axialBoxPartitionFn N β Λ * F (fun _ => 1)) = F (fun _ => 1)
      field_simp [hZpos.ne']
    rw [hFG, hF1, sub_self, abs_zero, hA, Finset.card_empty]
    simp
  -- Case 2: `B = ∅`
  by_cases hB : B.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hG_const : ∀ U : GaugeConfig N, G U = G (fun _ => 1) := fun U =>
      hG_loc U (fun _ => 1) fun l hl => by rw [hB] at hl; exact (Finset.notMem_empty l hl).elim
    have hFG : axialBoxExpectationReal N β Λ (fun U => F U * G U) =
        axialBoxExpectationReal N β Λ F * G (fun _ => 1) := by
      unfold axialBoxExpectationReal
      simp_rw [hG_const]
      have hfun : (fun U : AxialBoxConfig N Λ =>
            axialBoxWeight β Λ U * (F (extendBoxConfig (axialToBoxConfig Λ U)) * G (fun _ => 1))) =
          fun U => (axialBoxWeight β Λ U * F (extendBoxConfig (axialToBoxConfig Λ U))) * G (fun _ => 1) := by
        funext U; ring
      rw [hfun, integral_mul_const]; ring
    have hG1 : axialBoxExpectationReal N β Λ G = G (fun _ => 1) := by
      unfold axialBoxExpectationReal
      simp_rw [hG_const]
      rw [integral_mul_const]
      change (axialBoxPartitionFn N β Λ)⁻¹ * (axialBoxPartitionFn N β Λ * G (fun _ => 1)) = G (fun _ => 1)
      field_simp [hZpos.ne']
    rw [hFG, hG1, sub_self, abs_zero]
    positivity
  -- Case 3: `d = 0`
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    let μΛ := axialHaarMeasure N Λ
    let p : AxialBoxConfig N Λ → ℝ := fun U => (axialBoxPartitionFn N β Λ)⁻¹ * axialBoxWeight β Λ U
    have hp_cont : Continuous p := continuous_const.mul (continuous_axialBoxWeight β Λ)
    have hp_nn : ∀ U, 0 ≤ p U := fun U => mul_nonneg (inv_nonneg.mpr hZpos.le) (axialBoxWeight_pos β Λ U).le
    have hp_int : ∫ U, p U ∂μΛ = 1 := by
      simp only [p]; rw [integral_const_mul]; exact inv_mul_cancel₀ hZpos.ne'
    have hcov_rew :
        axialBoxExpectationReal N β Λ (fun U => F U * G U) -
          axialBoxExpectationReal N β Λ F * axialBoxExpectationReal N β Λ G =
        (∫ U, p U * (f U * g U) ∂μΛ) - (∫ U, p U * f U ∂μΛ) * (∫ U, p U * g U ∂μΛ) := by
      unfold axialBoxExpectationReal
      simp only [p, f, g, mul_assoc, integral_const_mul]
      rfl
    rw [hcov_rew]
    have hcs := abs_weighted_cov_le_mul_bounds hp_cont hp_nn hp_int hf_cont hg_cont hMF hMG
      (fun U => hF_bdd _) (fun U => hG_bdd _)
    have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hA
    nlinarith [mul_nonneg hMF hMG]
  -- Case 4: `d ≥ 1`, `A.Nonempty`, `B.Nonempty`.
  let eB := splitPredEquiv (α := SUN N) (fun l : AxialBoxLink Λ => l.1.1 ∈ B)
  let V_B := {l : AxialBoxLink Λ // l.1.1 ∈ B}
  let V_I := {l : AxialBoxLink Λ // l.1.1 ∉ B}
  let μB := Measure.pi (fun _ : V_B => sunHaarMeasure N)
  let μI := Measure.pi (fun _ : V_I => sunHaarMeasure N)
  have hmpB := measurePreserving_splitPredEquiv_symm (sunHaarMeasure N)
    (fun l : AxialBoxLink Λ => l.1.1 ∈ B)
  let h : (V_B → SUN N) → ℝ := fun u_B => axialCondExp β Λ B u_B f
  let gB : (V_B → SUN N) → ℝ := fun u_B => g (eB.symm (u_B, fun _ => 1))
  let pB : (V_B → SUN N) → ℝ := fun u_B => (axialBoxPartitionFn N β Λ)⁻¹ * axialCondZ β Λ B u_B
  have hh_cont : Continuous h := continuous_axialCondExp β Λ B hf_cont
  have hgB_cont : Continuous gB :=
    hg_cont.comp (continuous_splitPredEquiv_symm.comp (continuous_id.prodMk continuous_const))
  have hpB_cont : Continuous pB := continuous_const.mul (continuous_axialCondZ β Λ B)
  have hpB_nn : ∀ u_B, 0 ≤ pB u_B := fun u_B =>
    mul_nonneg (inv_nonneg.mpr hZpos.le) (axialCondZ_pos β Λ B u_B).le
  have hgB_eq : ∀ u_B u_I, g (eB.symm (u_B, u_I)) = gB u_B := by
    intro u_B u_I
    refine hG_loc _ _ fun l hlB => ?_
    unfold extendBoxConfig
    by_cases hl : l ∈ Λ.boxLinks
    · simp only [hl, ↓reduceDIte, axialToBoxConfig]
      split_ifs with ht
      · rfl
      · simp [eB, splitPredEquiv, hlB]
    · simp [hl]
  have hZ_split : axialBoxPartitionFn N β Λ = ∫ u_B, axialCondZ β Λ B u_B ∂μB := by
    unfold axialBoxPartitionFn axialHaarMeasure
    have hint_w : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) => axialBoxWeight β Λ (eB.symm z)) (μB.prod μI) :=
      integrable_of_cont ((continuous_axialBoxWeight β Λ).comp continuous_splitPredEquiv_symm)
    rw [← hmpB.integral_comp' (axialBoxWeight β Λ), integral_prod _ hint_w]
    rfl
  have hpB_int : ∫ u_B, pB u_B ∂μB = 1 := by
    simp only [pB]
    rw [integral_const_mul, ← hZ_split, inv_mul_cancel₀ hZpos.ne']
  have hEF : axialBoxExpectationReal N β Λ F = ∫ u_B, pB u_B * h u_B ∂μB := by
    unfold axialBoxExpectationReal axialHaarMeasure
    have hint_wf : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) =>
          axialBoxWeight β Λ (eB.symm z) * f (eB.symm z)) (μB.prod μI) :=
      integrable_of_cont (((continuous_axialBoxWeight β Λ).mul hf_cont).comp continuous_splitPredEquiv_symm)
    rw [← hmpB.integral_comp' (fun U => axialBoxWeight β Λ U * f U),
        integral_prod _ hint_wf, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
    have hZ_ne : axialCondZ β Λ B u_B ≠ 0 := (axialCondZ_pos β Λ B u_B).ne'
    dsimp only [pB, h, axialCondExp, μI, eB, V_I]
    field_simp [hZ_ne]
  have hEG : axialBoxExpectationReal N β Λ G = ∫ u_B, pB u_B * gB u_B ∂μB := by
    unfold axialBoxExpectationReal axialHaarMeasure
    have hint_wg : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) =>
          axialBoxWeight β Λ (eB.symm z) * g (eB.symm z)) (μB.prod μI) :=
      integrable_of_cont (((continuous_axialBoxWeight β Λ).mul hg_cont).comp continuous_splitPredEquiv_symm)
    rw [← hmpB.integral_comp' (fun U => axialBoxWeight β Λ U * g U),
        integral_prod _ hint_wg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
    simp_rw [hgB_eq u_B]
    rw [integral_mul_const]
    simp only [pB, axialCondZ]
    ring
  have hEFG : axialBoxExpectationReal N β Λ (fun U => F U * G U) =
      ∫ u_B, pB u_B * (h u_B * gB u_B) ∂μB := by
    unfold axialBoxExpectationReal axialHaarMeasure
    have hint_wfg : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) =>
          axialBoxWeight β Λ (eB.symm z) * (f (eB.symm z) * g (eB.symm z))) (μB.prod μI) :=
      integrable_of_cont
        (((continuous_axialBoxWeight β Λ).mul (hf_cont.mul hg_cont)).comp continuous_splitPredEquiv_symm)
    rw [← hmpB.integral_comp' (fun U => axialBoxWeight β Λ U * (f U * g U)),
        integral_prod _ hint_wfg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
    dsimp only
    have hZ_ne : axialCondZ β Λ B u_B ≠ 0 := (axialCondZ_pos β Λ B u_B).ne'
    have hinner :
        (fun u_I => axialBoxWeight β Λ (eB.symm (u_B, u_I)) *
          (f (eB.symm (u_B, u_I)) * g (eB.symm (u_B, u_I)))) =
        fun u_I => (axialBoxWeight β Λ (eB.symm (u_B, u_I)) * f (eB.symm (u_B, u_I))) * gB u_B := by
      funext u_I; rw [hgB_eq u_B u_I]; ring
    rw [hinner, integral_mul_const]
    dsimp only [pB, h, axialCondExp, μI, eB, V_I]
    field_simp [hZ_ne]
  rw [hEFG, hEF, hEG]
  refine le_mul_exp_of_forall_lt hm_pos fun m' hm'_nn hm'_lt => ?_
  set tB : ℤ := (B.image (fun l => l.site 0)).min' (hB.image _)
  have htB_le : ∀ l ∈ B, tB ≤ l.site 0 := fun l hl =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hl)
  have htB_mem : ∃ l₂ ∈ B, l₂.site 0 = tB := by
    have hmem : tB ∈ B.image (fun l => l.site 0) := Finset.min'_mem _ _
    exact Finset.mem_image.mp hmem
  let ψ : Link → ℕ := fun l => (tB - l.site 0).toNat
  let I : Finset (AxialBoxLink Λ) := Finset.univ.filter (fun l : AxialBoxLink Λ => l.1.1 ∉ B)
  let w : AxialBoxLink Λ → ℝ := fun l => Real.exp (-m' * (ψ l.1.1 : ℝ))
  set θ : ℝ := (12 + 2 * Real.cosh m') * c1
  have hθ_lt : θ < 1 := axial_dispersion_strict_lt hc1_pos h14 hm'_nn hm'_lt
  have hosc_h : ∀ u₁ u₂ : V_B → SUN N,
      |h u₁ - h u₂| ≤ 2 * (A.card : ℝ) * M_F * Real.exp (-m' * (d : ℝ)) := by
    intro u₁ u₂
    have hcontr := greedy_weighted_oscillation_contraction
      I (axialSingleLinkKernel β Λ) (axialDobrushinMatrix N β Λ) w θ
      (fun j => Real.exp_pos _)
      (fun j hjOut => by
        have hjB : j.1.1 ∈ B := by
          by_contra hnot
          exact hjOut (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
        have hψ0 : ψ j.1.1 = 0 := by
          have hle := htB_le j.1.1 hjB
          dsimp only [ψ]; omega
        simp [w, hψ0])
      hθ_lt
      (fun i _ => axialDobrushinMatrix_anisotropic_weighted_sum_le hN hβ.le hm'_nn Λ tB i)
      (fun i _ g hg => continuous_axialSingleLinkKernel β Λ i hg)
      (fun i _ g hg => oscAt_axialSingleLinkKernel_self β Λ i hg)
      (fun i _ j hne g hg => oscAt_axialSingleLinkKernel_other hN hβ.le Λ hne hg)
      (fun i j => by
        unfold axialDobrushinMatrix
        split_ifs
        · exact hc1_pos.le
        · exact le_rfl)
      (axialCondExp β Λ B u₁) (axialCondExp β Λ B u₂)
      (fun i hi g hg => axialCondExp_singleLinkKernel β Λ B u₁ i (Finset.mem_filter.mp hi).2 hg)
      (fun i hi g hg => axialCondExp_singleLinkKernel β Λ B u₂ i (Finset.mem_filter.mp hi).2 hg)
      (fun g hg R hR => abs_axialCondExp_sub_le_osc β Λ B u₁ u₂ hg hR)
      f hf_cont
    set SA : Finset (AxialBoxLink Λ) := Finset.univ.filter (fun j : AxialBoxLink Λ => j.1.1 ∈ A)
    have hsum_restrict :
        ∑ j : AxialBoxLink Λ, w j * oscAt j f = ∑ j ∈ SA, w j * oscAt j f := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : AxialBoxLink Λ => j.1.1 ∈ A)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : AxialBoxLink Λ => j.1.1 ∉ A), w j * oscAt j f = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hjnot : j.1.1 ∉ A := (Finset.mem_filter.mp hj).2
          have hosc0 : oscAt j f = 0 := by
            refine oscAt_eq_zero_of_indep j (bounded_of_continuous_compact hf_cont) fun U u => ?_
            refine hF_loc _ _ fun l hlA => ?_
            unfold extendBoxConfig
            by_cases hl : l ∈ Λ.boxLinks
            · simp only [hl, ↓reduceDIte, axialToBoxConfig]
              split_ifs with ht
              · rfl
              · have hne : (⟨⟨l, hl⟩, ht⟩ : AxialBoxLink Λ) ≠ j :=
                  fun heq => hjnot (congrArg (fun x : AxialBoxLink Λ => x.1.1) heq ▸ hlA)
                exact Function.update_of_ne hne u U
            · simp [hl]
          rw [hosc0, mul_zero]
      rw [h0, add_zero]
    have hinj_link : Function.Injective (fun j : AxialBoxLink Λ => j.1.1) :=
      fun a b h => Subtype.ext (Subtype.ext h)
    have hSA_card : SA.card ≤ A.card := by
      have hsub : SA.image (fun j => j.1.1) ⊆ A := by
        intro l hl
        rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
      calc SA.card = (SA.image (fun j => j.1.1)).card :=
            (Finset.card_image_of_injective SA hinj_link).symm
        _ ≤ A.card := Finset.card_le_card hsub
    have hsum_le :
        ∑ j ∈ SA, w j * oscAt j f ≤ 2 * (A.card : ℝ) * M_F * Real.exp (-m' * (d : ℝ)) := by
      calc ∑ j ∈ SA, w j * oscAt j f
          ≤ ∑ _j ∈ SA, Real.exp (-m' * (d : ℝ)) * (2 * M_F) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjA : j.1.1 ∈ A := (Finset.mem_filter.mp hj).2
            have hd_le : d ≤ ψ j.1.1 := by
              obtain ⟨l₂, hl₂B, hl₂t⟩ := htB_mem
              have hle := hsep j.1.1 hjA l₂ hl₂B
              rw [hl₂t] at hle
              dsimp only [ψ]; omega
            have hw_le : w j ≤ Real.exp (-m' * (d : ℝ)) := by
              dsimp only [w]
              refine Real.exp_le_exp.mpr ?_
              have hcast : (d : ℝ) ≤ (ψ j.1.1 : ℝ) := by exact_mod_cast hd_le
              nlinarith only [hm'_nn, hcast]
            have hosc_le : oscAt j f ≤ 2 * M_F :=
              oscAt_le j fun U u => by
                calc |f U - f (Function.update U j u)|
                    ≤ |f U| + |f (Function.update U j u)| := abs_sub _ _
                  _ ≤ M_F + M_F := add_le_add (hF_bdd _) (hF_bdd _)
                  _ = 2 * M_F := by ring
            exact mul_le_mul hw_le hosc_le
              (oscAt_nonneg j (bounded_of_continuous_compact hf_cont)) (Real.exp_pos _).le
        _ = (SA.card : ℝ) * (Real.exp (-m' * (d : ℝ)) * (2 * M_F)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A.card : ℝ) * (Real.exp (-m' * (d : ℝ)) * (2 * M_F)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hSA_card) (by positivity)
        _ = 2 * (A.card : ℝ) * M_F * Real.exp (-m' * (d : ℝ)) := by ring
    exact le_trans hcontr (hsum_restrict ▸ hsum_le)
  have hcov_bound := abs_weighted_cov_le_half_osc_mul_bound hpB_cont hpB_nn hpB_int
    hh_cont hgB_cont (by positivity) hMG hosc_h (fun u_B => hG_bdd _)
  have hclean : (2 * (A.card : ℝ) * M_F * Real.exp (-m' * (d : ℝ)) / 2) * M_G =
      (A.card : ℝ) * M_F * M_G * Real.exp (-m' * (d : ℝ)) := by ring
  linarith

/-! ## 6. Widened Infinite-Volume 4D `SU(N)` Uniqueness (`14 * c₁ < 1`, up to `arctanh(1/14)`) -/

/-- Normalized expectation functional on `AxialBoxConfig N Λ` weighted by `axialPlaqSetWeight β Λ P`. -/
def axialPlaqSetExp {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette)
    (f : AxialBoxConfig N Λ → ℝ) : ℝ :=
  (∫ U : AxialBoxConfig N Λ, axialPlaqSetWeight β Λ P U ∂(axialHaarMeasure N Λ))⁻¹ *
    ∫ U : AxialBoxConfig N Λ, axialPlaqSetWeight β Λ P U * f U ∂(axialHaarMeasure N Λ)

lemma integral_axialPlaqSetWeight_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette) :
    0 < ∫ U : AxialBoxConfig N Λ, axialPlaqSetWeight β Λ P U ∂(axialHaarMeasure N Λ) := by
  have hcont := continuous_axialPlaqSetWeight (N := N) β Λ P
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : ∫ _U, axialPlaqSetWeight β Λ P U₀ ∂(axialHaarMeasure N Λ) ≤
      ∫ U, axialPlaqSetWeight β Λ P U ∂(axialHaarMeasure N Λ) :=
    integral_mono (integrable_const _) (integrable_of_cont hcont) (fun U => hmin (Set.mem_univ U))
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (axialPlaqSetWeight_pos β Λ P U₀) hle

lemma integral_axialPlaqSetWeight_mul_kernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (P : Finset Plaquette) (i : AxialBoxLink Λ)
    (hmatch : P.filter (fun p => i.1.1 ∈ plaquetteBoundaryLinks p) =
      Λ.boxPlaquettes.filter (fun p => i.1.1 ∈ plaquetteBoundaryLinks p))
    {f : AxialBoxConfig N Λ → ℝ} (hf : Continuous f) :
    ∫ U : AxialBoxConfig N Λ,
        axialPlaqSetWeight β Λ P U * axialSingleLinkKernel β Λ i f U
      ∂(axialHaarMeasure N Λ) =
    ∫ U : AxialBoxConfig N Λ, axialPlaqSetWeight β Λ P U * f U ∂(axialHaarMeasure N Λ) := by
  let e := splitCoordEquiv (α := SUN N) i
  have hmp := measurePreserving_splitCoordEquiv_symm (sunHaarMeasure N) i
  let μrest := Measure.pi (fun _ : {k : AxialBoxLink Λ // k ≠ i} => sunHaarMeasure N)
  have he_cont : Continuous e.symm := by
    refine continuous_pi fun k => ?_
    change Continuous (fun p : SUN N × ({k : AxialBoxLink Λ // k ≠ i} → SUN N) =>
      if hk : k = i then p.1 else p.2 ⟨k, hk⟩)
    by_cases hk : k = i
    · simp only [hk, ↓reduceDIte]; exact continuous_fst
    · simp only [hk, ↓reduceDIte]
      exact (continuous_apply (⟨k, hk⟩ : {k : AxialBoxLink Λ // k ≠ i})).comp continuous_snd
  have hint_lhs : Integrable
      (fun z : SUN N × ({k : AxialBoxLink Λ // k ≠ i} → SUN N) =>
        axialPlaqSetWeight β Λ P (e.symm z) * axialSingleLinkKernel β Λ i f (e.symm z))
      ((sunHaarMeasure N).prod μrest) :=
    integrable_of_cont
      (((continuous_axialPlaqSetWeight β Λ P).mul (continuous_axialSingleLinkKernel β Λ i hf)).comp he_cont)
  have hint_rhs : Integrable
      (fun z : SUN N × ({k : AxialBoxLink Λ // k ≠ i} → SUN N) =>
        axialPlaqSetWeight β Λ P (e.symm z) * f (e.symm z))
      ((sunHaarMeasure N).prod μrest) :=
    integrable_of_cont (((continuous_axialPlaqSetWeight β Λ P).mul hf).comp he_cont)
  unfold axialHaarMeasure
  rw [← hmp.integral_comp' (fun U => axialPlaqSetWeight β Λ P U * axialSingleLinkKernel β Λ i f U),
      ← hmp.integral_comp' (fun U => axialPlaqSetWeight β Λ P U * f U),
      integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun rest => ?_)
  let U₀ : AxialBoxConfig N Λ := e.symm (1, rest)
  have hupd : ∀ u : SUN N, e.symm (u, rest) = Function.update U₀ i u := by
    intro u; funext l
    by_cases hl : l = i
    · subst hl; simp [e, splitCoordEquiv]
    · simp [e, U₀, splitCoordEquiv, hl]
  simp_rw [hupd]
  exact integral_single_link_axialPlaqSetWeight_kernel β Λ P i hmatch f U₀

lemma abs_axialPlaqSetExp_sub_le_osc {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (P₁ P₂ : Finset Plaquette) {g : AxialBoxConfig N Λ → ℝ} (hg : Continuous g) {R : ℝ}
    (hosc : ∀ U U' : AxialBoxConfig N Λ, |g U - g U'| ≤ R) :
    |axialPlaqSetExp β Λ P₁ g - axialPlaqSetExp β Λ P₂ g| ≤ R := by
  let μΛ := axialHaarMeasure N Λ
  set Z₁ := ∫ U : AxialBoxConfig N Λ, axialPlaqSetWeight β Λ P₁ U ∂μΛ
  set Z₂ := ∫ U : AxialBoxConfig N Λ, axialPlaqSetWeight β Λ P₂ U ∂μΛ
  have hZ₁ : 0 < Z₁ := integral_axialPlaqSetWeight_pos β Λ P₁
  have hZ₂ : 0 < Z₂ := integral_axialPlaqSetWeight_pos β Λ P₂
  have hpt : ∀ U : AxialBoxConfig N Λ, |g U - axialPlaqSetExp β Λ P₂ g| ≤ R := by
    intro U
    have hrew : g U - axialPlaqSetExp β Λ P₂ g =
        Z₂⁻¹ * ∫ U', axialPlaqSetWeight β Λ P₂ U' * (g U - g U') ∂μΛ := by
      unfold axialPlaqSetExp
      have hfun : (fun U' => axialPlaqSetWeight β Λ P₂ U' * (g U - g U')) =
          fun U' => g U * axialPlaqSetWeight β Λ P₂ U' - axialPlaqSetWeight β Λ P₂ U' * g U' := by
        funext U'; ring
      have ha : Integrable (fun U' => g U * axialPlaqSetWeight β Λ P₂ U') μΛ :=
        (integrable_of_cont (continuous_axialPlaqSetWeight β Λ P₂)).const_mul _
      have hb : Integrable (fun U' => axialPlaqSetWeight β Λ P₂ U' * g U') μΛ :=
        integrable_of_cont ((continuous_axialPlaqSetWeight β Λ P₂).mul hg)
      rw [hfun, integral_sub ha hb, integral_const_mul]
      change g U - Z₂⁻¹ * _ = Z₂⁻¹ * (g U * Z₂ - _)
      field_simp [hZ₂.ne']
      rfl
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hZ₂)]
    have hnum : |∫ U', axialPlaqSetWeight β Λ P₂ U' * (g U - g U') ∂μΛ| ≤ Z₂ * R := by
      calc |∫ U', axialPlaqSetWeight β Λ P₂ U' * (g U - g U') ∂μΛ|
          ≤ ∫ U', |axialPlaqSetWeight β Λ P₂ U' * (g U - g U')| ∂μΛ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun U' => axialPlaqSetWeight β Λ P₂ U' * (g U - g U'))
        _ ≤ ∫ U', axialPlaqSetWeight β Λ P₂ U' * R ∂μΛ := by
            refine integral_mono
              (integrable_of_cont ((continuous_axialPlaqSetWeight β Λ P₂).mul
                (continuous_const.sub hg)).abs)
              (integrable_of_cont ((continuous_axialPlaqSetWeight β Λ P₂).mul continuous_const))
              fun U' => ?_
            have hw := axialPlaqSetWeight_pos β Λ P₂ U'
            rw [abs_mul, abs_of_pos hw]
            exact mul_le_mul_of_nonneg_left (hosc U U') hw.le
        _ = Z₂ * R := by rw [integral_mul_const]
    calc Z₂⁻¹ * |∫ U', axialPlaqSetWeight β Λ P₂ U' * (g U - g U') ∂μΛ|
        ≤ Z₂⁻¹ * (Z₂ * R) := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZ₂.le)
      _ = R := by field_simp [hZ₂.ne']
  have hrew1 : axialPlaqSetExp β Λ P₁ g - axialPlaqSetExp β Λ P₂ g =
      Z₁⁻¹ * ∫ U, axialPlaqSetWeight β Λ P₁ U * (g U - axialPlaqSetExp β Λ P₂ g) ∂μΛ := by
    have hfun : (fun U => axialPlaqSetWeight β Λ P₁ U * (g U - axialPlaqSetExp β Λ P₂ g)) =
        fun U => axialPlaqSetWeight β Λ P₁ U * g U -
          axialPlaqSetExp β Λ P₂ g * axialPlaqSetWeight β Λ P₁ U := by
      funext U; ring
    have ha : Integrable (fun U => axialPlaqSetWeight β Λ P₁ U * g U) μΛ :=
      integrable_of_cont ((continuous_axialPlaqSetWeight β Λ P₁).mul hg)
    have hb : Integrable (fun U => axialPlaqSetExp β Λ P₂ g * axialPlaqSetWeight β Λ P₁ U) μΛ :=
      (integrable_of_cont (continuous_axialPlaqSetWeight β Λ P₁)).const_mul _
    rw [hfun, integral_sub ha hb, integral_const_mul]
    unfold axialPlaqSetExp
    change Z₁⁻¹ * _ - _ = Z₁⁻¹ * (_ - _ * Z₁)
    field_simp [hZ₁.ne']
    rfl
  rw [hrew1, abs_mul, abs_of_pos (inv_pos.mpr hZ₁)]
  have hnum1 : |∫ U, axialPlaqSetWeight β Λ P₁ U * (g U - axialPlaqSetExp β Λ P₂ g) ∂μΛ| ≤
      Z₁ * R := by
    calc |∫ U, axialPlaqSetWeight β Λ P₁ U * (g U - axialPlaqSetExp β Λ P₂ g) ∂μΛ|
        ≤ ∫ U, |axialPlaqSetWeight β Λ P₁ U * (g U - axialPlaqSetExp β Λ P₂ g)| ∂μΛ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun U => axialPlaqSetWeight β Λ P₁ U * (g U - axialPlaqSetExp β Λ P₂ g))
      _ ≤ ∫ U, axialPlaqSetWeight β Λ P₁ U * R ∂μΛ := by
          refine integral_mono
            (integrable_of_cont ((continuous_axialPlaqSetWeight β Λ P₁).mul
              (hg.sub continuous_const)).abs)
            (integrable_of_cont ((continuous_axialPlaqSetWeight β Λ P₁).mul continuous_const))
            fun U => ?_
          have hw := axialPlaqSetWeight_pos β Λ P₁ U
          rw [abs_mul, abs_of_pos hw]
          exact mul_le_mul_of_nonneg_left (hpt U) hw.le
      _ = Z₁ * R := by rw [integral_mul_const]
  calc Z₁⁻¹ * |∫ U, axialPlaqSetWeight β Λ P₁ U * (g U - axialPlaqSetExp β Λ P₂ g) ∂μΛ|
      ≤ Z₁⁻¹ * (Z₁ * R) := mul_le_mul_of_nonneg_left hnum1 (inv_nonneg.mpr hZ₁.le)
    _ = R := by field_simp [hZ₁.ne']

lemma not_isTemporalBoxLink_cast {Λ₁ Λ₂ : SymmetricBox} {l : Λ₁.boxLinks}
    (hl : ¬ MultiSlabTransfer.isTemporalBoxLink l) (hmem : l.1 ∈ Λ₂.boxLinks) :
    ¬ MultiSlabTransfer.isTemporalBoxLink (⟨l.1, hmem⟩ : Λ₂.boxLinks) := by
  unfold MultiSlabTransfer.isTemporalBoxLink at hl ⊢
  exact hl

lemma integral_restrictAxial_eq_box {N : ℕ} {Λ₁ Λ₂ : SymmetricBox}
    (hLs : Λ₁.Ls ≤ Λ₂.Ls) (hLt : Λ₁.Lt ≤ Λ₂.Lt)
    (φ : AxialBoxConfig N Λ₁ → ℝ) (hφ : Continuous φ) :
    let hsub := boxLinks_subset_of_le hLs hLt
    let restrict : AxialBoxConfig N Λ₂ → AxialBoxConfig N Λ₁ :=
      fun U l => U ⟨⟨l.1.1, hsub l.1.2⟩, not_isTemporalBoxLink_cast l.2 (hsub l.1.2)⟩
    ∫ U : AxialBoxConfig N Λ₂, φ (restrict U) ∂(axialHaarMeasure N Λ₂) =
    ∫ U₁ : AxialBoxConfig N Λ₁, φ U₁ ∂(axialHaarMeasure N Λ₁) := by
  intro hsub restrict
  let p (l : AxialBoxLink Λ₂) : Prop := l.1.1 ∈ Λ₁.boxLinks
  let eP := splitPredEquiv (α := SUN N) p
  have hmpP := measurePreserving_splitPredEquiv_symm (sunHaarMeasure N) p
  let μ₁' := Measure.pi (fun _ : {l : AxialBoxLink Λ₂ // p l} => sunHaarMeasure N)
  let μ₂' := Measure.pi (fun _ : {l : AxialBoxLink Λ₂ // ¬ p l} => sunHaarMeasure N)
  let idxEquiv : {l : AxialBoxLink Λ₂ // p l} ≃ AxialBoxLink Λ₁ :=
    { toFun := fun l => ⟨⟨l.1.1.1, l.2⟩, not_isTemporalBoxLink_cast l.1.2 l.2⟩
      invFun := fun l => ⟨⟨⟨l.1.1, hsub l.1.2⟩, not_isTemporalBoxLink_cast l.2 (hsub l.1.2)⟩, l.1.2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let eIdx := reindexPiEquiv (α := SUN N) idxEquiv
  have hmpIdx := measurePreserving_reindexPiEquiv_symm (sunHaarMeasure N) idxEquiv
  have hrestrict_eq : ∀ q₁ q₂, restrict (eP.symm (q₁, q₂)) = eIdx q₁ := by
    intro q₁ q₂; funext l
    simp only [restrict, eP, splitPredEquiv, eIdx, reindexPiEquiv, idxEquiv, p]
    simp [l.1.2]
  have hrestrict_cont : Continuous restrict :=
    continuous_pi fun l =>
      continuous_apply (⟨⟨l.1.1, hsub l.1.2⟩, not_isTemporalBoxLink_cast l.2 (hsub l.1.2)⟩ : AxialBoxLink Λ₂)
  have hint_prod : Integrable
      (fun z : ({l : AxialBoxLink Λ₂ // p l} → SUN N) × ({l : AxialBoxLink Λ₂ // ¬ p l} → SUN N) =>
        φ (restrict (eP.symm z))) (μ₁'.prod μ₂') :=
    integrable_of_cont ((hφ.comp hrestrict_cont).comp continuous_splitPredEquiv_symm)
  unfold axialHaarMeasure
  rw [← hmpP.integral_comp' (fun U => φ (restrict U)), integral_prod _ hint_prod]
  have hinner : ∀ q₁ : {l : AxialBoxLink Λ₂ // p l} → SUN N,
      ∫ q₂, φ (restrict (eP.symm (q₁, q₂))) ∂μ₂' = φ (eIdx q₁) := by
    intro q₁
    simp_rw [hrestrict_eq q₁]
    simp [integral_const]
  simp_rw [hinner]
  rw [← hmpIdx.integral_comp' (fun q₁ => φ (eIdx q₁))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U₁ => ?_)
  simp [eIdx]

set_option maxHeartbeats 800000 in
/-- Nested-box exponential convergence bound in temporal axial gauge (`14 * c₁ < 1`). -/
theorem axial_nested_box_expectation_diff_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (h14 : 14 * axialTiltCoeff N β < 1)
    {Λ₁ Λ₂ : SymmetricBox} (hLs : Λ₁.Ls ≤ Λ₂.Ls) (hLt : Λ₁.Lt ≤ Λ₂.Lt)
    (A : Finset Link) (F : GaugeConfig N → ℝ) (M_F : ℝ)
    (hMF : 0 ≤ M_F) (hF_bdd : ∀ U, |F U| ≤ M_F)
    (hF_gauge : ∀ g U, F (gaugeAct g U) = F U)
    (hF_loc : ∀ U V, (∀ l ∈ A, U l = V l) → F U = F V)
    (hF_cont₁ : Continuous (fun U : FiniteBoxConfig N Λ₁ => F (extendBoxConfig U)))
    (hF_cont₂ : Continuous (fun U : FiniteBoxConfig N Λ₂ => F (extendBoxConfig U)))
    (D : ℕ) (hD : ∀ l ∈ A, (D : ℤ) ≤ linkDepthInt Λ₁ l) :
    |DobrushinUniqueness.boxWilsonExpectationReal β Λ₁ F -
      DobrushinUniqueness.boxWilsonExpectationReal β Λ₂ F| ≤
      2 * (A.card : ℝ) * M_F * Real.exp (-Real.log (1 / (14 * axialTiltCoeff N β)) * (D : ℝ)) := by
  set c1 : ℝ := axialTiltCoeff N β
  have hc1_pos : 0 < c1 := axialTiltCoeff_pos hN hβ
  have h14_pos : 0 < 14 * c1 := by linarith
  set m : ℝ := Real.log (1 / (14 * c1))
  have hm_pos : 0 < m := Real.log_pos (by rw [one_lt_div h14_pos]; exact h14)
  have hsubLinks := boxLinks_subset_of_le hLs hLt
  have hA_in_Λ₁ : A ⊆ Λ₁.boxLinks := fun l hlA =>
    mem_boxLinks_of_nonneg_depth Λ₁ l (le_trans (Nat.cast_nonneg D) (hD l hlA))
  have hA_in_Λ₂ : A ⊆ Λ₂.boxLinks := hA_in_Λ₁.trans hsubLinks
  rw [boxWilsonExpectationReal_eq_axial N β Λ₁ F hF_gauge
        (fun U V h => hF_loc U V fun l hl => h l (hA_in_Λ₁ hl)) hF_cont₁,
      boxWilsonExpectationReal_eq_axial N β Λ₂ F hF_gauge
        (fun U V h => hF_loc U V fun l hl => h l (hA_in_Λ₂ hl)) hF_cont₂]
  let restrict : AxialBoxConfig N Λ₂ → AxialBoxConfig N Λ₁ :=
    fun U l => U ⟨⟨l.1.1, hsubLinks l.1.2⟩, not_isTemporalBoxLink_cast l.2 (hsubLinks l.1.2)⟩
  have hw₁_eq : ∀ U : AxialBoxConfig N Λ₂,
      axialPlaqSetWeight β Λ₂ Λ₁.boxPlaquettes U = axialBoxWeight β Λ₁ (restrict U) := by
    intro U
    unfold axialPlaqSetWeight axialBoxWeight DobrushinUniqueness.plaqSetWeight boxWilsonWeight wilsonAction
    apply congrArg Real.exp
    apply congrArg Neg.neg
    apply congrArg (β * ·)
    refine Finset.sum_congr rfl fun p hp => ?_
    refine wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
    have hl₁ : l ∈ Λ₁.boxLinks := plaquetteBoundaryLinks_subset_boxLinks Λ₁ hp hl
    have hl₂ : l ∈ Λ₂.boxLinks := hsubLinks hl₁
    simp only [extendBoxConfig, hl₁, hl₂, ↓reduceDIte, axialToBoxConfig,
      MultiSlabTransfer.isTemporalBoxLink]
    split_ifs with ht
    · rfl
    · rfl
  have hF_eq : ∀ U : AxialBoxConfig N Λ₂,
      F (extendBoxConfig (axialToBoxConfig Λ₂ U)) =
        F (extendBoxConfig (axialToBoxConfig Λ₁ (restrict U))) := by
    intro U
    refine hF_loc _ _ fun l hlA => ?_
    have hl₁ : l ∈ Λ₁.boxLinks := hA_in_Λ₁ hlA
    have hl₂ : l ∈ Λ₂.boxLinks := hsubLinks hl₁
    simp only [extendBoxConfig, hl₁, hl₂, ↓reduceDIte, axialToBoxConfig,
      MultiSlabTransfer.isTemporalBoxLink]
    split_ifs with ht
    · rfl
    · rfl
  let f₂ : AxialBoxConfig N Λ₂ → ℝ := fun U => F (extendBoxConfig (axialToBoxConfig Λ₂ U))
  have hf₂_cont : Continuous f₂ := hF_cont₂.comp (continuous_axialToBoxConfig Λ₂)
  have hf₁_cont : Continuous (fun U₁ : AxialBoxConfig N Λ₁ =>
      F (extendBoxConfig (axialToBoxConfig Λ₁ U₁))) :=
    hF_cont₁.comp (continuous_axialToBoxConfig Λ₁)
  have hE₁_eq : axialBoxExpectationReal N β Λ₁ F = axialPlaqSetExp β Λ₂ Λ₁.boxPlaquettes f₂ := by
    unfold axialBoxExpectationReal axialBoxPartitionFn axialPlaqSetExp
    have hZ_eq :
        ∫ U : AxialBoxConfig N Λ₂, axialPlaqSetWeight β Λ₂ Λ₁.boxPlaquettes U ∂(axialHaarMeasure N Λ₂) =
        ∫ U₁ : AxialBoxConfig N Λ₁, axialBoxWeight β Λ₁ U₁ ∂(axialHaarMeasure N Λ₁) := by
      simp_rw [hw₁_eq]
      exact integral_restrictAxial_eq_box hLs hLt (axialBoxWeight β Λ₁) (continuous_axialBoxWeight β Λ₁)
    have hnum_eq :
        ∫ U : AxialBoxConfig N Λ₂, axialPlaqSetWeight β Λ₂ Λ₁.boxPlaquettes U * f₂ U ∂(axialHaarMeasure N Λ₂) =
        ∫ U₁ : AxialBoxConfig N Λ₁,
          axialBoxWeight β Λ₁ U₁ * F (extendBoxConfig (axialToBoxConfig Λ₁ U₁)) ∂(axialHaarMeasure N Λ₁) := by
      have hfun : (fun U : AxialBoxConfig N Λ₂ => axialPlaqSetWeight β Λ₂ Λ₁.boxPlaquettes U * f₂ U) =
          fun U => axialBoxWeight β Λ₁ (restrict U) *
            F (extendBoxConfig (axialToBoxConfig Λ₁ (restrict U))) := by
        funext U; simp only [f₂, hw₁_eq U, hF_eq U]
      rw [hfun]
      exact integral_restrictAxial_eq_box hLs hLt
        (fun U₁ => axialBoxWeight β Λ₁ U₁ * F (extendBoxConfig (axialToBoxConfig Λ₁ U₁)))
        ((continuous_axialBoxWeight β Λ₁).mul hf₁_cont)
    rw [hZ_eq, hnum_eq]
  have hE₂_eq : axialBoxExpectationReal N β Λ₂ F = axialPlaqSetExp β Λ₂ Λ₂.boxPlaquettes f₂ := rfl
  rw [hE₁_eq, hE₂_eq]
  refine le_mul_exp_of_forall_lt hm_pos fun m' hm'_nn hm'_lt => ?_
  let I : Finset (AxialBoxLink Λ₂) :=
    Finset.univ.filter (fun l : AxialBoxLink Λ₂ => 1 ≤ linkDepth Λ₁ l.1.1)
  let w : AxialBoxLink Λ₂ → ℝ := fun l => Real.exp (-m' * (linkDepth Λ₁ l.1.1 : ℝ))
  set θ : ℝ := 14 * c1 * Real.exp m'
  have hθ_lt : θ < 1 := by
    have hexp_lt : Real.exp m' < Real.exp m := Real.exp_lt_exp.mpr hm'_lt
    have hexp_m : Real.exp m = 1 / (14 * c1) := Real.exp_log (div_pos zero_lt_one h14_pos)
    rw [hexp_m] at hexp_lt
    calc θ = 14 * c1 * Real.exp m' := rfl
      _ < 14 * c1 * (1 / (14 * c1)) := mul_lt_mul_of_pos_left hexp_lt h14_pos
      _ = 1 := by field_simp [h14_pos.ne']
  have hmatch_I : ∀ i ∈ I,
      Λ₁.boxPlaquettes.filter (fun p => i.1.1 ∈ plaquetteBoundaryLinks p) =
        Λ₂.boxPlaquettes.filter (fun p => i.1.1 ∈ plaquetteBoundaryLinks p) := by
    intro i hi
    have hdepth : 1 ≤ linkDepth Λ₁ i.1.1 := (Finset.mem_filter.mp hi).2
    have hcopl := linkCoplaquettes_subset_boxPlaquettes_of_depth_pos Λ₁ hdepth
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp₁, hip⟩
      exact ⟨boxPlaquettes_subset_of_le hLs hLt hp₁, hip⟩
    · rintro ⟨hp₂, hip⟩
      have hmem : p ∈ linkCoplaquettes i.1.1 :=
        (mem_linkCoplaquettes i.1.1 p).mpr ⟨isOrderedPlaquette_of_mem_boxPlaquettes Λ₂ hp₂, hip⟩
      exact ⟨hcopl hmem, hip⟩
  have hcontr := greedy_weighted_oscillation_contraction
    I (axialSingleLinkKernel β Λ₂) (axialDobrushinMatrix N β Λ₂) w θ
    (fun j => Real.exp_pos _)
    (fun j hjOut => by
      have h0 : linkDepth Λ₁ j.1.1 = 0 := by
        by_contra hne
        have hpos : 1 ≤ linkDepth Λ₁ j.1.1 := Nat.one_le_iff_ne_zero.mpr hne
        exact hjOut (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      simp [w, h0])
    hθ_lt
    (fun i _ => axialDobrushinMatrix_isotropic_weighted_sum_le hN hβ.le hm'_nn Λ₂ (linkDepth Λ₁)
      (fun l l' hnbr => linkDepth_le_succ_of_neighbor Λ₁ hnbr) i)
    (fun i _ g hg => continuous_axialSingleLinkKernel β Λ₂ i hg)
    (fun i _ g hg => oscAt_axialSingleLinkKernel_self β Λ₂ i hg)
    (fun i _ j hne g hg => oscAt_axialSingleLinkKernel_other hN hβ.le Λ₂ hne hg)
    (fun i j => by
      unfold axialDobrushinMatrix
      split_ifs
      · exact hc1_pos.le
      · exact le_rfl)
    (axialPlaqSetExp β Λ₂ Λ₁.boxPlaquettes) (axialPlaqSetExp β Λ₂ Λ₂.boxPlaquettes)
    (fun i hi g hg => by
      unfold axialPlaqSetExp
      rw [integral_axialPlaqSetWeight_mul_kernel β Λ₂ Λ₁.boxPlaquettes i (hmatch_I i hi) hg])
    (fun i _ g hg => by
      unfold axialPlaqSetExp
      rw [integral_axialPlaqSetWeight_mul_kernel β Λ₂ Λ₂.boxPlaquettes i rfl hg])
    (fun g hg R hR => abs_axialPlaqSetExp_sub_le_osc β Λ₂ Λ₁.boxPlaquettes Λ₂.boxPlaquettes hg hR)
    f₂ hf₂_cont
  set SA : Finset (AxialBoxLink Λ₂) := Finset.univ.filter (fun j : AxialBoxLink Λ₂ => j.1.1 ∈ A)
  have hsum_restrict :
      ∑ j : AxialBoxLink Λ₂, w j * oscAt j f₂ = ∑ j ∈ SA, w j * oscAt j f₂ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : AxialBoxLink Λ₂ => j.1.1 ∈ A)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : AxialBoxLink Λ₂ => j.1.1 ∉ A), w j * oscAt j f₂ = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hjnot : j.1.1 ∉ A := (Finset.mem_filter.mp hj).2
        have hosc0 : oscAt j f₂ = 0 := by
          refine oscAt_eq_zero_of_indep j (bounded_of_continuous_compact hf₂_cont) fun U u => ?_
          refine hF_loc _ _ fun l hlA => ?_
          unfold extendBoxConfig
          by_cases hl : l ∈ Λ₂.boxLinks
          · simp only [hl, ↓reduceDIte, axialToBoxConfig]
            split_ifs with ht
            · rfl
            · have hne : (⟨⟨l, hl⟩, ht⟩ : AxialBoxLink Λ₂) ≠ j :=
                fun heq => hjnot (congrArg (fun x : AxialBoxLink Λ₂ => x.1.1) heq ▸ hlA)
              exact Function.update_of_ne hne u U
          · simp [hl]
        rw [hosc0, mul_zero]
    rw [h0, add_zero]
  have hinj_link : Function.Injective (fun j : AxialBoxLink Λ₂ => j.1.1) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  have hSA_card : SA.card ≤ A.card := by
    have hsub : SA.image (fun j => j.1.1) ⊆ A := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    calc SA.card = (SA.image (fun j => j.1.1)).card :=
          (Finset.card_image_of_injective SA hinj_link).symm
      _ ≤ A.card := Finset.card_le_card hsub
  have hsum_le :
      ∑ j ∈ SA, w j * oscAt j f₂ ≤ 2 * (A.card : ℝ) * M_F * Real.exp (-m' * (D : ℝ)) := by
    calc ∑ j ∈ SA, w j * oscAt j f₂
        ≤ ∑ _j ∈ SA, Real.exp (-m' * (D : ℝ)) * (2 * M_F) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjA : j.1.1 ∈ A := (Finset.mem_filter.mp hj).2
          have hw_le : w j ≤ Real.exp (-m' * (D : ℝ)) := by
            dsimp only [w]
            refine Real.exp_le_exp.mpr ?_
            have hDnat : D ≤ linkDepth Λ₁ j.1.1 :=
              le_linkDepth_of_le_linkDepthInt Λ₁ j.1.1 D (hD j.1.1 hjA)
            have hcast : (D : ℝ) ≤ (linkDepth Λ₁ j.1.1 : ℝ) := by exact_mod_cast hDnat
            nlinarith only [hm'_nn, hcast]
          have hosc_le : oscAt j f₂ ≤ 2 * M_F :=
            oscAt_le j fun U u => by
              calc |f₂ U - f₂ (Function.update U j u)|
                  ≤ |f₂ U| + |f₂ (Function.update U j u)| := abs_sub _ _
                _ ≤ M_F + M_F := add_le_add (hF_bdd _) (hF_bdd _)
                _ = 2 * M_F := by ring
          exact mul_le_mul hw_le hosc_le
            (oscAt_nonneg j (bounded_of_continuous_compact hf₂_cont)) (Real.exp_pos _).le
      _ = (SA.card : ℝ) * (Real.exp (-m' * (D : ℝ)) * (2 * M_F)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * (Real.exp (-m' * (D : ℝ)) * (2 * M_F)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSA_card) (by positivity)
      _ = 2 * (A.card : ℝ) * M_F * Real.exp (-m' * (D : ℝ)) := by ring
  exact le_trans hcontr (hsum_restrict ▸ hsum_le)

/-- **Unique Infinite-Volume 4D `SU(N)` Gibbs Expectation on `14 * axialTiltCoeff N β < 1`**:
    widens `YM-W507` unconditionally from `β < arctanh (1 / 18)` to `β < arctanh (1 / 14)`
    (for all `N ≥ 2`) and `7 c_N β exp (3 β) < 1`. -/
theorem axial_infinite_volume_gibbs_limit_4D {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (h14 : 14 * axialTiltCoeff N β < 1)
    (A : Finset Link) (F : GaugeConfig N → ℝ) (M_F : ℝ)
    (hMF : 0 ≤ M_F) (hF_bdd : ∀ U, |F U| ≤ M_F)
    (hF_gauge : ∀ g U, F (gaugeAct g U) = F U)
    (hF_loc : ∀ U V, (∀ l ∈ A, U l = V l) → F U = F V)
    (hF_cont : ∀ Λ : SymmetricBox, Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    ∃! E_inf : ℂ, ∀ (Λ : SymmetricBox) (D : ℕ),
      (∀ l ∈ A, (D : ℤ) ≤ linkDepthInt Λ l) →
      ‖boxWilsonExpectation (sunHaarMeasure N) β Λ (fun U => (F U : ℂ)) - E_inf‖ ≤
        2 * (A.card : ℝ) * M_F * Real.exp (-Real.log (1 / (14 * axialTiltCoeff N β)) * (D : ℝ)) := by
  set c1 : ℝ := axialTiltCoeff N β
  have hc1_pos : 0 < c1 := axialTiltCoeff_pos hN hβ
  have h14_pos : 0 < 14 * c1 := by linarith
  set m : ℝ := Real.log (1 / (14 * c1))
  have hm_pos : 0 < m := Real.log_pos (by rw [one_lt_div h14_pos]; exact h14)
  have hexR : ∃ R : ℕ, ∀ l ∈ A, ∀ ν : Fin 4,
      -(R : ℤ) ≤ l.site ν ∧ l.site ν + unitStep l.dir ν ≤ (R : ℤ) := by
    let rad : Link → ℕ := fun l =>
      max (max ((l.site 0).natAbs + 1) ((l.site 1).natAbs + 1))
          (max ((l.site 2).natAbs + 1) ((l.site 3).natAbs + 1))
    refine ⟨A.sup rad, fun l hl ν => ?_⟩
    have hle : rad l ≤ A.sup rad := Finset.le_sup (f := rad) hl
    have hu : unitStep l.dir ν ≤ 1 := by unfold unitStep; split_ifs <;> omega
    have hcoord : (l.site ν).natAbs + 1 ≤ rad l := by
      dsimp only [rad]
      fin_cases ν <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    omega
  obtain ⟨R, hR⟩ := hexR
  let a : ℕ → ℝ := fun k => DobrushinUniqueness.boxWilsonExpectationReal β (cubeBox k) F
  have hCauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hexp_tendsto :
        Filter.Tendsto (fun n : ℕ => (2 * (A.card : ℝ) * M_F) * Real.exp (-m * (n : ℝ)))
          Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => -m * (n : ℝ)) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hm_pos) tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * (A.card : ℝ) * M_F)
    rw [Metric.tendsto_atTop] at hexp_tendsto
    obtain ⟨N₀, hN₀⟩ := hexp_tendsto ε hε
    refine ⟨R + N₀, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    rw [Real.dist_eq]
    have hord : ∀ p q : ℕ, R + N₀ ≤ p → p ≤ q → |a p - a q| < ε := by
      intro p q hp hpq
      have hdepth_p : ∀ l ∈ A, ((p + 1 - R : ℕ) : ℤ) ≤ linkDepthInt (cubeBox p) l := by
        intro l hl
        rw [le_linkDepthInt_iff]
        intro ν
        have hν := hR l hl ν
        dsimp only [boxBound, cubeBox]
        split_ifs <;> omega
      have hdiff := axial_nested_box_expectation_diff_le hN hβ h14
        (show (cubeBox p).Ls ≤ (cubeBox q).Ls by dsimp [cubeBox]; omega)
        (show (cubeBox p).Lt ≤ (cubeBox q).Lt by dsimp [cubeBox]; omega)
        A F M_F hMF hF_bdd hF_gauge hF_loc (hF_cont _) (hF_cont _) (p + 1 - R) hdepth_p
      have hge : N₀ ≤ p + 1 - R := by omega
      have hsmall := hN₀ (p + 1 - R) hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
      exact lt_of_le_of_lt hdiff hsmall
    rcases le_total k₁ k₂ with hle | hle
    · exact hord k₁ k₂ hk₁ hle
    · rw [abs_sub_comm]; exact hord k₂ k₁ hk₂ hle
  obtain ⟨E_inf_real, hlim⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨(E_inf_real : ℂ), ?_, ?_⟩
  · intro Λ D hD
    rw [DobrushinUniqueness.boxWilsonExpectation_ofReal]
    have hnorm_eq :
        ‖((DobrushinUniqueness.boxWilsonExpectationReal β Λ F : ℝ) : ℂ) - (E_inf_real : ℂ)‖ =
          |DobrushinUniqueness.boxWilsonExpectationReal β Λ F - E_inf_real| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    have hev : ∀ᶠ k in Filter.atTop,
        |DobrushinUniqueness.boxWilsonExpectationReal β Λ F - a k| ≤
          2 * (A.card : ℝ) * M_F * Real.exp (-m * (D : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (max Λ.Ls Λ.Lt)] with k hk
      exact axial_nested_box_expectation_diff_le hN hβ h14
        (by dsimp [cubeBox]; omega) (by dsimp [cubeBox]; omega)
        A F M_F hMF hF_bdd hF_gauge hF_loc (hF_cont Λ) (hF_cont (cubeBox k)) D hD
    have hlim_abs :
        Filter.Tendsto (fun k => |DobrushinUniqueness.boxWilsonExpectationReal β Λ F - a k|)
          Filter.atTop (nhds |DobrushinUniqueness.boxWilsonExpectationReal β Λ F - E_inf_real|) :=
      (tendsto_const_nhds.sub hlim).abs
    exact le_of_tendsto hlim_abs hev
  · intro E' hE'
    have hlimE' : Filter.Tendsto (fun k => boxWilsonExpectation (sunHaarMeasure N) β (cubeBox k) (fun U => (F U : ℂ)))
        Filter.atTop (nhds E') := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hexp_tendsto :
          Filter.Tendsto (fun n : ℕ => (2 * (A.card : ℝ) * M_F) * Real.exp (-m * (n : ℝ)))
            Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => -m * (n : ℝ)) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hm_pos) tendsto_natCast_atTop_atTop
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * (A.card : ℝ) * M_F)
      rw [Metric.tendsto_atTop] at hexp_tendsto
      obtain ⟨N₀, hN₀⟩ := hexp_tendsto ε hε
      refine ⟨R + N₀, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hdepth_k : ∀ l ∈ A, ((k + 1 - R : ℕ) : ℤ) ≤ linkDepthInt (cubeBox k) l := by
        intro l hl
        rw [le_linkDepthInt_iff]
        intro ν
        have hν := hR l hl ν
        dsimp only [boxBound, cubeBox]
        split_ifs <;> omega
      have hbd := hE' (cubeBox k) (k + 1 - R) hdepth_k
      have hsmall := hN₀ (k + 1 - R) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
      exact lt_of_le_of_lt hbd hsmall
    have hlimC : Filter.Tendsto (fun k => boxWilsonExpectation (sunHaarMeasure N) β (cubeBox k) (fun U => (F U : ℂ)))
        Filter.atTop (nhds (E_inf_real : ℂ)) := by
      have hrew : (fun k => boxWilsonExpectation (sunHaarMeasure N) β (cubeBox k) (fun U => (F U : ℂ))) =
          fun k => ((a k : ℝ) : ℂ) := by
        funext k; exact DobrushinUniqueness.boxWilsonExpectation_ofReal β (cubeBox k) F
      rw [hrew]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
    exact tendsto_nhds_unique hlimE' hlimC

/-! ## 7. Exact `Ls`-Uniform Spectral Mass Gap of `MultiSlabTransfer.transferOp` at Rate `m_ax` -/

/-- `Ls`-uniform exponential moment decay at the full anisotropic rate `m_ax = axialMassGap c₁`. -/
theorem axial_transferOp_uniform_moment_bound_real {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (h14 : 14 * axialTiltCoeff N β < 1)
    {Ls : ℕ} (hLs : 1 ≤ Ls)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ τ : ℝ}
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀) (hτ_nn : 0 ≤ τ) (hτ_lt : τ < 1)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hφ₀_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A)
    (hgap : ∀ g : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∫ A, (φ₀ A : ℂ) * g A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls g A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * τ) ^ 2 * ∫ A, ‖g A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
    (g : C(MultiSlabTransfer.SliceConfig N Ls, ℝ))
    (hg_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      g (MultiSlabTransfer.sliceGaugeAct h A) = g A)
    (hg_orth : ∫ A, (φ₀ A : ℂ) * (g A : ℂ) ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
          ∫ A, (g A : ℂ) * ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A)
            ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)‖ ≤
        C * Real.exp (-axialMassGap (axialTiltCoeff N β) * (n : ℝ)) := by
  let X := MultiSlabTransfer.SliceConfig N Ls
  let F : X → ℝ := fun A => g A / φ₀ A
  have hF_cont : Continuous F := g.continuous.div hφ₀_cont fun A => (hφ₀_pos A).ne'
  have hF_gauge_3d : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : X),
      F (MultiSlabTransfer.sliceGaugeAct h A) = F A := fun h A => by
    dsimp only [F]; rw [hg_gauge h A, hφ₀_gauge h A]
  have hne : (Set.univ : Set X).Nonempty := ⟨fun _ => 1, Set.mem_univ _⟩
  obtain ⟨A_max, _, hM⟩ := isCompact_univ.exists_isMaxOn hne hF_cont.abs.continuousOn
  set M_F : ℝ := |F A_max|
  have hMF_nn : 0 ≤ M_F := abs_nonneg _
  have hF_bdd : ∀ A : X, |F A| ≤ M_F := fun A => hM (Set.mem_univ A)
  let A_sup : Finset Link := (MultiSlabTransfer.sliceLinks Ls).image (MultiSlabTransfer.embedLink 0)
  refine ⟨(A_sup.card : ℝ) * M_F * M_F, fun n => ?_⟩
  let F₀ : GaugeConfig N → ℝ := fun U => F (MultiSlabTransfer.extractSlice (Ls := Ls) 0 U)
  let Fₙ : GaugeConfig N → ℝ :=
    fun U => F (MultiSlabTransfer.extractSlice (Ls := Ls) 0 (timeShiftConfig n U))
  let B_sup : Finset Link :=
    (MultiSlabTransfer.sliceLinks Ls).image (MultiSlabTransfer.embedLink (n : ℤ))
  have hF₀_gauge : ∀ gt U, F₀ (gaugeAct gt U) = F₀ U := fun gt U => by
    dsimp only [F₀]; rw [MultiSlabTransfer.extractSlice_gaugeAct, hF_gauge_3d]
  have hFₙ_gauge : ∀ gt U, Fₙ (gaugeAct gt U) = Fₙ U := fun gt U => by
    dsimp only [Fₙ]
    rw [MultiSlabTransfer.extractSlice_timeShiftConfig, MultiSlabTransfer.extractSlice_timeShiftConfig,
      zero_add, MultiSlabTransfer.extractSlice_gaugeAct, hF_gauge_3d]
  have hF₀_loc : ∀ U V, (∀ l ∈ A_sup, U l = V l) → F₀ U = F₀ V := by
    intro U V hUV
    dsimp only [F₀]; congr 1; funext sl
    exact hUV _ (Finset.mem_image_of_mem _ sl.2)
  have hFₙ_loc : ∀ U V, (∀ l ∈ B_sup, U l = V l) → Fₙ U = Fₙ V := by
    intro U V hUV
    dsimp only [Fₙ]
    rw [MultiSlabTransfer.extractSlice_timeShiftConfig,
      MultiSlabTransfer.extractSlice_timeShiftConfig, zero_add]
    congr 1; funext sl
    exact hUV _ (Finset.mem_image_of_mem _ sl.2)
  have hsep : ∀ l₁ ∈ A_sup, ∀ l₂ ∈ B_sup, (n : ℤ) ≤ l₂.site 0 - l₁.site 0 := by
    intro l₁ hl₁ l₂ hl₂
    rcases Finset.mem_image.mp hl₁ with ⟨sl₁, _, rfl⟩
    rcases Finset.mem_image.mp hl₂ with ⟨sl₂, _, rfl⟩
    simp only [MultiSlabTransfer.embedLink, MultiSlabTransfer.embedSite_zero]
    omega
  have hbound : ∀ k : ℕ,
      ‖boxWilsonCovariance (sunHaarMeasure N) β ⟨Ls, k + n + 1, hLs, by omega⟩
          (fun U => (F₀ U : ℂ)) (fun U => (Fₙ U : ℂ))‖ ≤
        (A_sup.card : ℝ) * M_F * M_F *
          Real.exp (-axialMassGap (axialTiltCoeff N β) * (n : ℝ)) := by
    intro k
    let Λk : SymmetricBox := ⟨Ls, k + n + 1, hLs, by omega⟩
    have hA_sub : A_sup ⊆ Λk.boxLinks := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨sl, hsl, rfl⟩
      exact (MultiSlabTransfer.embedLink_mem_boxLinks_iff Λk 0 sl).mpr ⟨⟨by dsimp [Λk]; omega, by dsimp [Λk]; omega⟩, hsl⟩
    have hB_sub : B_sup ⊆ Λk.boxLinks := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨sl, hsl, rfl⟩
      exact (MultiSlabTransfer.embedLink_mem_boxLinks_iff Λk (n : ℤ) sl).mpr ⟨⟨by dsimp [Λk]; omega, by dsimp [Λk]; omega⟩, hsl⟩
    have hF₀_cont : Continuous (fun U : FiniteBoxConfig N Λk => F₀ (extendBoxConfig U)) :=
      hF_cont.comp (continuous_pi fun sl => LatticeOSTransfer.continuous_extendBoxConfig_apply _)
    have hFₙ_cont : Continuous (fun U : FiniteBoxConfig N Λk => Fₙ (extendBoxConfig U)) := by
      have heq : (fun U : FiniteBoxConfig N Λk => Fₙ (extendBoxConfig U)) =
          fun U => F (MultiSlabTransfer.extractSlice (Ls := Ls) (n : ℤ) (extendBoxConfig U)) := by
        funext U
        simp only [Fₙ, MultiSlabTransfer.extractSlice_timeShiftConfig, zero_add]
      rw [heq]
      exact hF_cont.comp
        (continuous_pi fun sl => LatticeOSTransfer.continuous_extendBoxConfig_apply _)
    exact axial_anisotropic_clustering_4D hN hβ h14 Λk
      A_sup B_sup F₀ Fₙ n hA_sub hB_sub hF₀_gauge hFₙ_gauge hF₀_loc hFₙ_loc
      hF₀_cont hFₙ_cont hsep M_F M_F hMF_nn hMF_nn (fun U => hF_bdd _) (fun U => hF_bdd _)
  have hlim := (StrongCouplingTransferGap.tendsto_boxWilsonCovariance_slice (by omega) hβ.le hLs
    hφ₀_cont hφ₀_pos hφ₀_norm hlam₀_pos hτ_nn hτ_lt hφ₀_eig hφ₀_gauge hgap g hg_gauge hg_orth n).norm
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hbound)

/-- Exact `Ls`-uniform spectral gap of `MultiSlabTransfer.transferOp` for real continuous
    3D-gauge-invariant observables `g ⊥ φ₀` at rate `m_ax = axialMassGap c₁`. -/
theorem axial_transferOp_uniform_spectral_gap_real {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (h14 : 14 * axialTiltCoeff N β < 1)
    {Ls : ℕ} (hLs : 1 ≤ Ls)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ τ : ℝ}
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀) (hτ_nn : 0 ≤ τ) (hτ_lt : τ < 1)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hφ₀_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A)
    (hgap : ∀ g : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∫ A, (φ₀ A : ℂ) * g A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls g A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * τ) ^ 2 * ∫ A, ‖g A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
    (g : C(MultiSlabTransfer.SliceConfig N Ls, ℝ))
    (hg_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      g (MultiSlabTransfer.sliceGaugeAct h A) = g A)
    (hg_orth : ∫ A, (φ₀ A : ℂ) * (g A : ℂ) ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
      (lam₀ * Real.exp (-axialMassGap (axialTiltCoeff N β))) ^ 2 *
        ∫ A, ‖(g A : ℂ)‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  let X := MultiSlabTransfer.SliceConfig N Ls
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let w1 : X → ℝ := fun _ => 1
  let m : ℝ := axialMassGap (axialTiltCoeff N β)
  let γ : ℝ := lam₀ * Real.exp (-m)
  have hγ_pos : 0 < γ := mul_pos hlam₀_pos (Real.exp_pos _)
  let core := TransferSpectralGap.weightedInnerCore (X := X) (w := w1) μ
    continuous_const (fun _ => zero_lt_one)
  let : NormedAddCommGroup (TransferSpectralGap.WeightedCont X w1) :=
    InnerProductSpace.Core.toNormedAddCommGroup (cd := core)
  let : InnerProductSpace ℂ (TransferSpectralGap.WeightedCont X w1) :=
    InnerProductSpace.ofCore core.toCore
  have hinner_eq : ∀ u v : TransferSpectralGap.WeightedCont X w1,
      inner ℂ u v = ∫ A, star (u.toContinuousMap A) * v.toContinuousMap A * (1 : ℂ) ∂μ :=
    fun _ _ => rfl
  have hnorm_sq : ∀ u : TransferSpectralGap.WeightedCont X w1,
      ‖u‖ ^ 2 = ∫ A, ‖u.toContinuousMap A‖ ^ 2 ∂μ := by
    intro u
    have h1 : (inner ℂ u u).re = ‖u‖ ^ 2 := by
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) u)
    rw [← h1, hinner_eq u u]
    have hpt : (fun A => star (u.toContinuousMap A) * u.toContinuousMap A * (1 : ℂ)) =
        fun A => ((‖u.toContinuousMap A‖ ^ 2 : ℝ) : ℂ) := by
      funext A; rw [mul_one, Complex.star_def, Complex.conj_mul']; simp
    have hofR : ∫ A, ((‖u.toContinuousMap A‖ ^ 2 : ℝ) : ℂ) ∂μ =
        ((∫ A, ‖u.toContinuousMap A‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
    rw [hpt, hofR, Complex.ofReal_re]
  let S : TransferSpectralGap.WeightedCont X w1 →ₗ[ℂ] TransferSpectralGap.WeightedCont X w1 :=
    { toFun := fun u =>
        ⟨⟨fun A => ((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls u.toContinuousMap A,
          continuous_const.mul
            (MultiSlabTransfer.continuous_transferOp N β Ls u.toContinuousMap.continuous)⟩⟩
      map_add' := fun u v => by
        apply TransferSpectralGap.WeightedCont.ext; ext A
        change ((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls
            (fun B => u.toContinuousMap B + v.toContinuousMap B) A =
          ((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls u.toContinuousMap A +
          ((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls v.toContinuousMap A
        rw [StrongCouplingTransferGap.transferOp_add N β Ls u.toContinuousMap.continuous v.toContinuousMap.continuous A]
        ring
      map_smul' := fun c u => by
        apply TransferSpectralGap.WeightedCont.ext; ext A
        change ((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls
            (fun B => c * u.toContinuousMap B) A =
          c * (((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls u.toContinuousMap A)
        rw [StrongCouplingTransferGap.transferOp_const_mul]
        ring }
  have hS_symm : ∀ u v : TransferSpectralGap.WeightedCont X w1,
      inner ℂ u (S v) = inner ℂ (S u) v := by
    intro u v
    rw [hinner_eq, hinner_eq]
    have hL : ∫ A, star (u.toContinuousMap A) * (S v).toContinuousMap A * (1 : ℂ) ∂μ =
        ((γ⁻¹ : ℝ) : ℂ) *
          ∫ A, star (u.toContinuousMap A) *
            MultiSlabTransfer.transferOp N β Ls v.toContinuousMap A ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
      change star (u.toContinuousMap A) *
          (((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls v.toContinuousMap A) * 1 = _
      ring
    have hR : ∫ A, star ((S u).toContinuousMap A) * v.toContinuousMap A * (1 : ℂ) ∂μ =
        ((γ⁻¹ : ℝ) : ℂ) *
          ∫ A, star (MultiSlabTransfer.transferOp N β Ls u.toContinuousMap A) *
            v.toContinuousMap A ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
      change star (((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls u.toContinuousMap A) *
          v.toContinuousMap A * 1 = _
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hL, hR, MultiSlabTransfer.transferOp_selfAdjoint N β Ls u.toContinuousMap v.toContinuousMap]
  let v₀ : TransferSpectralGap.WeightedCont X w1 :=
    ⟨⟨fun A => (g A : ℂ), Complex.continuous_ofReal.comp g.continuous⟩⟩
  have hSpow : ∀ (n : ℕ) (A : X),
      ((S ^ n) v₀).toContinuousMap A =
        (((γ⁻¹) ^ n : ℝ) : ℂ) *
          ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A) := by
    intro n
    induction n with
    | zero => intro A; simp [v₀]
    | succ n ih =>
      intro A
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
      change ((γ⁻¹ : ℝ) : ℂ) *
          MultiSlabTransfer.transferOp N β Ls ((S ^ n) v₀).toContinuousMap A = _
      have hfun : (⇑((S ^ n) v₀).toContinuousMap) =
          fun B => (((γ⁻¹) ^ n : ℝ) : ℂ) *
            ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun C => (g C : ℂ)) B) := funext ih
      rw [hfun, StrongCouplingTransferGap.transferOp_const_mul]
      push_cast; rw [pow_succ']; ring
  obtain ⟨C, hC⟩ := axial_transferOp_uniform_moment_bound_real hN hβ h14 hLs
    hφ₀_cont hφ₀_pos hφ₀_norm hlam₀_pos hτ_nn hτ_lt hφ₀_eig hφ₀_gauge hgap g hg_gauge hg_orth
  have hmoments : ∃ C : ℝ, ∀ n : ℕ, ‖inner ℂ v₀ ((S ^ n) v₀)‖ ≤ C := by
    refine ⟨C, fun n => ?_⟩
    rw [hinner_eq]
    have hrew : ∫ A, star (v₀.toContinuousMap A) * ((S ^ n) v₀).toContinuousMap A * (1 : ℂ) ∂μ =
        (((Real.exp (-m)) ^ n : ℝ)⁻¹ : ℂ) *
          (((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
            ∫ A, (g A : ℂ) *
              ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A) ∂μ) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
      dsimp only
      rw [hSpow n A]
      change star (g A : ℂ) *
          ((((γ⁻¹) ^ n : ℝ) : ℂ) *
            ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A)) * 1 = _
      rw [Complex.star_def, Complex.conj_ofReal]
      have hγpow : (γ⁻¹) ^ n = ((Real.exp (-m)) ^ n)⁻¹ * (lam₀ ^ n)⁻¹ := by
        dsimp only [γ]; rw [mul_inv, mul_pow, inv_pow, inv_pow]; ring
      rw [hγpow]; push_cast; ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos (Real.exp_pos _) n)]
    have hexp_eq : Real.exp (-m * (n : ℝ)) = (Real.exp (-m)) ^ n := by
      rw [mul_comm, Real.exp_nat_mul]
    have hCn := hC n
    dsimp only [m] at hexp_eq ⊢
    rw [hexp_eq] at hCn
    calc ((Real.exp (-m)) ^ n)⁻¹ *
          ‖((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
            ∫ A, (g A : ℂ) *
              ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A) ∂μ‖
        ≤ ((Real.exp (-m)) ^ n)⁻¹ * (C * (Real.exp (-m)) ^ n) :=
          mul_le_mul_of_nonneg_left hCn (inv_nonneg.mpr (pow_nonneg (Real.exp_pos _).le n))
      _ = C := by field_simp [(pow_pos (Real.exp_pos (-m)) n).ne']
  have hcontr : ‖S v₀‖ ≤ ‖v₀‖ :=
    OSTransferMatrix.norm_le_of_bounded_moments S hS_symm v₀ hmoments
  have hsq : ‖S v₀‖ ^ 2 ≤ ‖v₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcontr 2
  rw [hnorm_sq (S v₀), hnorm_sq v₀] at hsq
  change ∫ A, ‖(S v₀).toContinuousMap A‖ ^ 2 ∂μ ≤ ∫ A, ‖(g A : ℂ)‖ ^ 2 ∂μ at hsq
  have hSv₀_eq : ∫ A, ‖(S v₀).toContinuousMap A‖ ^ 2 ∂μ =
      (γ⁻¹) ^ 2 * ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    change ‖((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ_pos)]
    ring
  rw [hSv₀_eq] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)
  have hcancel : γ ^ 2 * ((γ⁻¹) ^ 2 *
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ) =
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ := by
    have h1 : γ ^ 2 * (γ⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hγ_pos.ne', one_pow]
    calc γ ^ 2 * ((γ⁻¹) ^ 2 *
          ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ)
        = (γ ^ 2 * (γ⁻¹) ^ 2) *
            ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ := by ring
      _ = ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ := by
            rw [h1, one_mul]
  change ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ ≤
    γ ^ 2 * ∫ A, ‖(g A : ℂ)‖ ^ 2 ∂μ
  linarith

/-- Exact `Ls`-uniform spectral gap of `MultiSlabTransfer.transferOp` for complex continuous
    3D-gauge-invariant observables `f ⊥ φ₀` at the full anisotropic rate `m_ax = axialMassGap c₁`. -/
theorem axial_transferOp_uniform_spectral_gap_complex {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (h14 : 14 * axialTiltCoeff N β < 1)
    {Ls : ℕ} (hLs : 1 ≤ Ls)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ τ : ℝ}
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀) (hτ_nn : 0 ≤ τ) (hτ_lt : τ < 1)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hφ₀_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A)
    (hgap : ∀ g : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∫ A, (φ₀ A : ℂ) * g A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls g A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * τ) ^ 2 * ∫ A, ‖g A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
    (f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ))
    (hf_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      f (MultiSlabTransfer.sliceGaugeAct h A) = f A)
    (hf_orth : ∫ A, (φ₀ A : ℂ) * f A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
      (lam₀ * Real.exp (-axialMassGap (axialTiltCoeff N β))) ^ 2 *
        ∫ A, ‖f A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let f_re : C(MultiSlabTransfer.SliceConfig N Ls, ℝ) :=
    ⟨fun A => (f A).re, Complex.continuous_re.comp f.continuous⟩
  let f_im : C(MultiSlabTransfer.SliceConfig N Ls, ℝ) :=
    ⟨fun A => (f A).im, Complex.continuous_im.comp f.continuous⟩
  have hre_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      f_re (MultiSlabTransfer.sliceGaugeAct h A) = f_re A := fun h A => by
    dsimp only [f_re, ContinuousMap.coe_mk]; rw [hf_gauge h A]
  have him_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      f_im (MultiSlabTransfer.sliceGaugeAct h A) = f_im A := fun h A => by
    dsimp only [f_im, ContinuousMap.coe_mk]; rw [hf_gauge h A]
  have horth_split :
      ((∫ A, φ₀ A * f_re A ∂μ : ℝ) : ℂ) + Complex.I * ((∫ A, φ₀ A * f_im A ∂μ : ℝ) : ℂ) = 0 := by
    have hpt : (fun A => (φ₀ A : ℂ) * f A) =
        fun A => ((φ₀ A * f_re A : ℝ) : ℂ) + Complex.I * ((φ₀ A * f_im A : ℝ) : ℂ) := by
      funext A; apply Complex.ext <;> simp [f_re, f_im]
    have hi1 : Integrable (fun A => ((φ₀ A * f_re A : ℝ) : ℂ)) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        (Complex.continuous_ofReal.comp (hφ₀_cont.mul f_re.continuous))
    have hi2 : Integrable (fun A => Complex.I * ((φ₀ A * f_im A : ℝ) : ℂ)) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        (continuous_const.mul (Complex.continuous_ofReal.comp (hφ₀_cont.mul f_im.continuous)))
    have hr1 : ∫ A, ((φ₀ A * f_re A : ℝ) : ℂ) ∂μ = ((∫ A, φ₀ A * f_re A ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    have hr2 : ∫ A, ((φ₀ A * f_im A : ℝ) : ℂ) ∂μ = ((∫ A, φ₀ A * f_im A ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hpt, integral_add hi1 hi2, integral_const_mul, hr1, hr2] at hf_orth
    exact hf_orth
  have hre_orth : ∫ A, (φ₀ A : ℂ) * (f_re A : ℂ) ∂μ = 0 := by
    have h0 : ∫ A, φ₀ A * f_re A ∂μ = 0 := by
      have := congrArg Complex.re horth_split; simpa using this
    have hpt : (fun A => (φ₀ A : ℂ) * (f_re A : ℂ)) = fun A => ((φ₀ A * f_re A : ℝ) : ℂ) := by
      funext A; push_cast; rfl
    have hr : ∫ A, ((φ₀ A * f_re A : ℝ) : ℂ) ∂μ = ((∫ A, φ₀ A * f_re A ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hpt, hr, h0, Complex.ofReal_zero]
  have him_orth : ∫ A, (φ₀ A : ℂ) * (f_im A : ℂ) ∂μ = 0 := by
    have h0 : ∫ A, φ₀ A * f_im A ∂μ = 0 := by
      have := congrArg Complex.im horth_split; simpa using this
    have hpt : (fun A => (φ₀ A : ℂ) * (f_im A : ℂ)) = fun A => ((φ₀ A * f_im A : ℝ) : ℂ) := by
      funext A; push_cast; rfl
    have hr : ∫ A, ((φ₀ A * f_im A : ℝ) : ℂ) ∂μ = ((∫ A, φ₀ A * f_im A ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hpt, hr, h0, Complex.ofReal_zero]
  have hbre := axial_transferOp_uniform_spectral_gap_real hN hβ h14 hLs
    hφ₀_cont hφ₀_pos hφ₀_norm hlam₀_pos hτ_nn hτ_lt hφ₀_eig hφ₀_gauge hgap f_re hre_gauge hre_orth
  have hbim := axial_transferOp_uniform_spectral_gap_real hN hβ h14 hLs
    hφ₀_cont hφ₀_pos hφ₀_norm hlam₀_pos hτ_nn hτ_lt hφ₀_eig hφ₀_gauge hgap f_im him_gauge him_orth
  have hLHS : ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ =
      (∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (f_re B : ℂ)) A‖ ^ 2 ∂μ) +
      (∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (f_im B : ℂ)) A‖ ^ 2 ∂μ) := by
    have hpt : (fun A => ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2) =
        fun A => ‖MultiSlabTransfer.transferOp N β Ls (fun B => (f_re B : ℂ)) A‖ ^ 2 +
          ‖MultiSlabTransfer.transferOp N β Ls (fun B => (f_im B : ℂ)) A‖ ^ 2 := by
      funext A; exact StrongCouplingTransferGap.norm_sq_transferOp_split N β Ls f.continuous A
    rw [hpt]
    exact integral_add
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((MultiSlabTransfer.continuous_transferOp N β Ls
          (Complex.continuous_ofReal.comp f_re.continuous)).norm.pow 2))
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((MultiSlabTransfer.continuous_transferOp N β Ls
          (Complex.continuous_ofReal.comp f_im.continuous)).norm.pow 2))
  have hRHS : ∫ A, ‖f A‖ ^ 2 ∂μ =
      (∫ A, ‖(f_re A : ℂ)‖ ^ 2 ∂μ) + (∫ A, ‖(f_im A : ℂ)‖ ^ 2 ∂μ) := by
    have hpt : (fun A => ‖f A‖ ^ 2) = fun A => ‖(f_re A : ℂ)‖ ^ 2 + ‖(f_im A : ℂ)‖ ^ 2 := by
      funext A; rw [StrongCouplingTransferGap.complex_norm_sq_eq_re_sq_add_im_sq]; simp [f_re, f_im]
    rw [hpt]
    exact integral_add
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((Complex.continuous_ofReal.comp f_re.continuous).norm.pow 2))
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((Complex.continuous_ofReal.comp f_im.continuous).norm.pow 2))
  change ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ ≤ _
  rw [hLHS, hRHS]
  linarith

/-! ## 8. Quantitative Threshold & `29.3×` Mass-Gap Amplification Certificates -/

/-- Self-contained 4th-order Taylor upper bound for `exp t` on `[0, 2]`:
    `exp t ≤ 1 + t + t² / 2 + t³ / 6 + t⁴ / 12`. -/
lemma exp_le_poly4 {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 12 := by
  let P : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12
  let g : ℝ → ℝ := fun x => P x * Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (((x ^ 3 / 12) * (2 - x)) * Real.exp (-x)) x := by
    intro x
    have hP : HasDerivAt P (1 + x + x ^ 2 / 2 + x ^ 3 / 3) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
        have := (hasDerivAt_pow 3 x).div_const 6
        convert this using 1; ring
      have h4 : HasDerivAt (fun y : ℝ => y ^ 4 / 12) (x ^ 3 / 3) x := by
        have := (hasDerivAt_pow 4 x).div_const 12
        convert this using 1; ring
      exact (((h1.fun_add h2).fun_add h3).fun_add h4)
    have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hmul := hP.mul he
    convert hmul using 1
    dsimp only [P]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    have hx0 : 0 ≤ x := hx.1.le
    have hx2 : 0 ≤ 2 - x := by linarith [hx.2]
    exact mul_nonneg (mul_nonneg (by positivity) hx2) (Real.exp_pos _).le
  have h0t : g 0 ≤ g t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht2⟩ ht0
  have hg0 : g 0 = 1 := by simp [g, P]
  rw [hg0] at h0t
  dsimp only [g, P] at h0t
  have hmul := mul_le_mul_of_nonneg_right h0t (Real.exp_pos t).le
  rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Self-contained 3rd-order Taylor lower bound for `exp t` on `[0, ∞)`:
    `1 + t + t² / 2 + t³ / 6 ≤ exp t`. -/
lemma poly3_le_exp {t : ℝ} (ht0 : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
  let Q : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6
  let g : ℝ → ℝ := fun x => Q x * Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (-(x ^ 3 / 6) * Real.exp (-x)) x := by
    intro x
    have hQ : HasDerivAt Q (1 + x + x ^ 2 / 2) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
        have := (hasDerivAt_pow 3 x).div_const 6
        convert this using 1; ring
      exact ((h1.fun_add h2).fun_add h3)
    have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hmul := hQ.mul he
    convert hmul using 1
    dsimp only [Q]
    ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    have hx0 : 0 ≤ x := hx.le
    have hneg : -(x ^ 3 / 6) ≤ 0 := by
      have : 0 ≤ x ^ 3 / 6 := by positivity
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
  have ht0' : g t ≤ g 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0
  have hg0 : g 0 = 1 := by simp [g, Q]
  rw [hg0] at ht0'
  dsimp only [g, Q] at ht0'
  have hmul := mul_le_mul_of_nonneg_right ht0' (Real.exp_pos t).le
  rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Express `tanh x = (exp(2 x) - 1) / (exp(2 x) + 1)`. -/
lemma tanh_eq_exp_two (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hpos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hden : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have hden2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  rw [h1, h2]
  field_simp [hpos, hden, hden2]

/-- **Window Widening Certificate (`β = 0.07`)**:
    `β = 7 / 100` lies strictly OUTSIDE `YM-W507` (`18 * tanh (7/100) > 1`) and strictly
    INSIDE universal all-`N` temporal-axial uniqueness (`14 * tanh (7/100) < 1`). -/
theorem window_widening_beta_007 :
    1 < 18 * Real.tanh (7 / 100 : ℝ) ∧ 14 * Real.tanh (7 / 100 : ℝ) < 1 := by
  rw [tanh_eq_exp_two]
  have hden : 0 < Real.exp (2 * (7 / 100 : ℝ)) + 1 := by positivity
  have hlo : (19 / 17 : ℝ) < Real.exp (2 * (7 / 100 : ℝ)) := by
    have h1 := Real.add_one_lt_exp (by norm_num : (2 * (7 / 100 : ℝ)) ≠ 0)
    linarith
  have hhi : Real.exp (2 * (7 / 100 : ℝ)) < (15 / 13 : ℝ) := by
    have h1 := exp_le_poly4 (t := 2 * (7 / 100 : ℝ)) (by norm_num) (by norm_num)
    linarith
  constructor
  · rw [mul_div_assoc', one_lt_div hden]; linarith
  · rw [mul_div_assoc', div_lt_one hden]; linarith

/-- **Haar-`L²` Axial Window Widening Certificate (`SU(2)`, `β = 0.10`)**:
    `β = 1 / 10` lies strictly inside `14 * axialTiltCoeff 2 (1 / 10) < 1`. -/
theorem window_widening_su2_beta_010 :
    14 * axialTiltCoeff 2 (1 / 10 : ℝ) < 1 := by
  have hmin : axialTiltCoeff 2 (1 / 10 : ℝ) ≤
      (1 / 2 : ℝ) * (1 / 10 : ℝ) * Real.exp (3 * (1 / 10 : ℝ)) := by
    unfold axialTiltCoeff haarConst
    simp only [↓reduceIte, mul_one]
    exact min_le_right _ _
  have hexp_neg : (7 / 10 : ℝ) < Real.exp (-(3 * (1 / 10 : ℝ))) := by
    have h1 := Real.add_one_lt_exp (by norm_num : -(3 * (1 / 10 : ℝ)) ≠ 0)
    linarith
  have hexp_lt : Real.exp (3 * (1 / 10 : ℝ)) < (10 / 7 : ℝ) := by
    rw [Real.exp_neg] at hexp_neg
    have hpos := Real.exp_pos (3 * (1 / 10 : ℝ))
    have hmul : (7 / 10 : ℝ) * Real.exp (3 * (1 / 10 : ℝ)) < 1 := by
      have := mul_lt_mul_of_pos_right hexp_neg hpos
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  linarith

/-- **Quantitative Mass-Gap Amplification at `β = 0.05` (`N = 2`)**:
    proves `m_507 < 0.1063`, `m_ax_tv > 2.06` (`> 19 * m_507`), and `m_ax_l2 > 3.108`
    (`> 29.2 * m_507`, matching `29.27× ≈ 29.3×`!). -/
theorem mass_gap_gain_beta_005 :
    let m_old : ℝ := Real.log (1 / (18 * Real.tanh (1 / 20 : ℝ)))
    let m_ax_tv : ℝ := axialMassGap (Real.tanh (1 / 20 : ℝ))
    let m_ax_l2 : ℝ := axialMassGap (axialTiltCoeff 2 (1 / 20 : ℝ))
    m_old < 1063 / 10000 ∧
    (206 / 100 : ℝ) < m_ax_tv ∧
    (3108 / 1000 : ℝ) < m_ax_l2 ∧
    19 * m_old < m_ax_tv ∧
    (292 / 10 : ℝ) * m_old < m_ax_l2 := by
  intro m_old m_ax_tv m_ax_l2
  have he1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  -- 1. Upper bound `m_old < 1063 / 10000`
  have hm_old_lt : m_old < 1063 / 10000 := by
    have htanh_lo : (49956 / 1000000 : ℝ) < Real.tanh (1 / 20 : ℝ) := by
      rw [tanh_eq_exp_two]
      have hden : 0 < Real.exp (2 * (1 / 20 : ℝ)) + 1 := by positivity
      have hexp_lo : (1105166 / 1000000 : ℝ) < Real.exp (2 * (1 / 20 : ℝ)) := by
        have h1 := poly3_le_exp (t := 2 * (1 / 20 : ℝ)) (by norm_num)
        linarith
      rw [lt_div_iff₀ hden]
      linarith
    have h18t_pos : 0 < 18 * Real.tanh (1 / 20 : ℝ) := by linarith
    have hinv_lt : 1 / (18 * Real.tanh (1 / 20 : ℝ)) < Real.exp (1063 / 10000 : ℝ) := by
      have hexp_lo : (111214 / 100000 : ℝ) < Real.exp (1063 / 10000 : ℝ) := by
        have h1 := poly3_le_exp (t := (1063 / 10000 : ℝ)) (by norm_num)
        linarith
      rw [div_lt_iff₀ h18t_pos]
      nlinarith
    dsimp only [m_old]
    rw [Real.log_lt_iff_lt_exp (div_pos zero_lt_one h18t_pos)]
    exact hinv_lt
  -- 2. Lower bound `2.06 < m_ax_tv`
  have hm_tv_gt : (206 / 100 : ℝ) < m_ax_tv := by
    have htanh_pos : 0 < Real.tanh (1 / 20 : ℝ) := tanh_pos_of_pos (by norm_num)
    have htanh_hi : Real.tanh (1 / 20 : ℝ) < (1 / 20 : ℝ) := by
      rw [tanh_eq_exp_two]
      have hden : 0 < Real.exp (2 * (1 / 20 : ℝ)) + 1 := by positivity
      have hexp_hi : Real.exp (2 * (1 / 20 : ℝ)) < (11052 / 10000 : ℝ) := by
        have h1 := exp_le_poly4 (t := 2 * (1 / 20 : ℝ)) (by norm_num) (by norm_num)
        linarith
      rw [div_lt_iff₀ hden]
      linarith
    set x : ℝ := 1 / (2 * Real.tanh (1 / 20 : ℝ)) - 6
    have hx_gt : (4 : ℝ) < x := by
      dsimp only [x]
      have h2t : 0 < 2 * Real.tanh (1 / 20 : ℝ) := by linarith
      have : (10 : ℝ) < 1 / (2 * Real.tanh (1 / 20 : ℝ)) := by
        rw [lt_div_iff₀ h2t]; linarith
      linarith
    have hsqrt_gt : (387 / 100 : ℝ) < Real.sqrt (x ^ 2 - 1) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    have hexp_206 : Real.exp (206 / 100 : ℝ) < (787 / 100 : ℝ) := by
      have hsplit : Real.exp (206 / 100 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (6 / 100 : ℝ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
      have h06 : Real.exp (6 / 100 : ℝ) ≤ (106184 / 100000 : ℝ) := by
        have h1 := exp_le_poly4 (t := (6 / 100 : ℝ)) (by norm_num) (by norm_num)
        linarith
      rw [hsplit]
      have hsq : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 := by nlinarith
      nlinarith [Real.exp_pos (6 / 100 : ℝ)]
    dsimp only [m_ax_tv, axialMassGap]
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    change Real.exp (206 / 100 : ℝ) < x + Real.sqrt (x ^ 2 - 1)
    linarith
  -- 3. Lower bound `3.108 < m_ax_l2`
  have hm_l2_gt : (3108 / 1000 : ℝ) < m_ax_l2 := by
    have hc1_pos : 0 < axialTiltCoeff 2 (1 / 20 : ℝ) := axialTiltCoeff_pos le_rfl (by norm_num)
    have hc1_le : axialTiltCoeff 2 (1 / 20 : ℝ) ≤ (1 / 40 : ℝ) * Real.exp (3 / 20 : ℝ) := by
      unfold axialTiltCoeff haarConst
      simp only [↓reduceIte, mul_one]
      have hrew : (1 / 2 : ℝ) * (1 / 20 : ℝ) * Real.exp (3 * (1 / 20 : ℝ)) =
          (1 / 40 : ℝ) * Real.exp (3 / 20 : ℝ) := by norm_num
      rw [← hrew]
      exact min_le_right _ _
    have hexp_015 : Real.exp (3 / 20 : ℝ) < (11619 / 10000 : ℝ) := by
      have h1 := exp_le_poly4 (t := (3 / 20 : ℝ)) (by norm_num) (by norm_num)
      linarith
    have h2c_lt : 2 * axialTiltCoeff 2 (1 / 20 : ℝ) < (58095 / 1000000 : ℝ) := by linarith
    set x : ℝ := 1 / (2 * axialTiltCoeff 2 (1 / 20 : ℝ)) - 6
    have hx_gt : (112131 / 10000 : ℝ) < x := by
      dsimp only [x]
      have h2c_pos : 0 < 2 * axialTiltCoeff 2 (1 / 20 : ℝ) := by linarith
      have : (172131 / 10000 : ℝ) < 1 / (2 * axialTiltCoeff 2 (1 / 20 : ℝ)) := by
        rw [lt_div_iff₀ h2c_pos]; linarith
      linarith
    have hsqrt_gt : (11168 / 1000 : ℝ) < Real.sqrt (x ^ 2 - 1) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    have hexp_3108 : Real.exp (3108 / 1000 : ℝ) < (223811 / 10000 : ℝ) := by
      have hsplit : Real.exp (3108 / 1000 : ℝ) =
          Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (108 / 1000 : ℝ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
      have h108 : Real.exp (108 / 1000 : ℝ) ≤ (111406 / 100000 : ℝ) := by
        have h1 := exp_le_poly4 (t := (108 / 1000 : ℝ)) (by norm_num) (by norm_num)
        linarith
      rw [hsplit]
      have hsq : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 := by nlinarith
      have hcb : Real.exp 1 * Real.exp 1 * Real.exp 1 <
          2.7182818286 * 2.7182818286 * 2.7182818286 := by nlinarith
      nlinarith [Real.exp_pos (108 / 1000 : ℝ)]
    dsimp only [m_ax_l2, axialMassGap]
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    change Real.exp (3108 / 1000 : ℝ) < x + Real.sqrt (x ^ 2 - 1)
    linarith
  exact ⟨hm_old_lt, hm_tv_gt, hm_l2_gt, by linarith, by linarith⟩

/-! ## 9. Canonical Target Statement (`YM-W1020`) & Master Proof -/

/-- **Gap `YM-W1020` (`Stmt_TemporalAxialDobrushin4D`)**:
    1. Exact temporal-axial neighbor reduction `18 → 14 = 12 + 2` for every spatial link.
    2. Exact temporal axial gauge reduction on `SymmetricBox` for all continuous gauge-invariant
       observables localized to `Λ.boxLinks`.
    3. Exact anisotropic dispersion relation `(12 + 2 cosh m) * c₁ = 1` with `0 < log(1/(14 c₁)) < m`.
    4. Widened unconditional 4D `SU(N)` Dobrushin uniqueness (`14 * c₁ < 1`, covering all
       `β < arctanh(1/14)` and Haar-`L²` `7 c_N β exp(3β) < 1`):
       - uniform anisotropic exponential clustering at rate `m_ax = axialMassGap c₁`,
       - unique infinite-volume 4D Gibbs expectation at rate `m_iso = log(1 / (14 c₁))`,
       - exact `Ls`-uniform spectral mass gap of `MultiSlabTransfer.transferOp` at rate `m_ax`.
    5. Quantitative threshold & mass-gap amplification certificates:
       - `β = 0.07` strictly widens `arctanh(1/18) → arctanh(1/14)` for all `N ≥ 2`,
       - `β = 0.10` lies strictly inside the `SU(2)` axial Haar-`L²` window,
       - at `β = 0.05` (`N = 2`), `19 * m_507 < m_ax_tv` and `29.2 * m_507 < m_ax_l2`
         (`m_507 < 0.1063`, `3.108 < m_ax_l2`, i.e., `29.3×` larger rigorous mass gap). -/
def Stmt_TemporalAxialDobrushin4D : Prop :=
  -- (1) Exact 18 -> 14 = 12 + 2 neighbor reduction for every spatial link
  (∀ l : Link, l.dir ≠ 0 →
    (DobrushinUniqueness.linkNeighbors l).card = 18 ∧
    (axialLinkNeighbors l).card = 14 ∧
    axialLinkNeighbors l = spatialSliceNeighbors l ∪ temporalAdjacentNeighbors l ∧
    Disjoint (spatialSliceNeighbors l) (temporalAdjacentNeighbors l) ∧
    (spatialSliceNeighbors l).card = 12 ∧
    (temporalAdjacentNeighbors l).card = 2) ∧
  -- (2) Exact temporal axial gauge expectation reduction on SymmetricBox
  (∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ) (Λ : SymmetricBox) (F : GaugeConfig N → ℂ),
    (∀ g U, F (gaugeAct g U) = F U) →
    (∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V) →
    Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) →
    boxWilsonPartitionFn (sunHaarMeasure N) β Λ = axialBoxPartitionFn N β Λ ∧
    boxWilsonExpectation (sunHaarMeasure N) β Λ F = axialBoxExpectation N β Λ F) ∧
  -- (3) Exact anisotropic dispersion relation 12 + 2 cosh m = 1 / c1
  (∀ c1 : ℝ, 0 < c1 → 14 * c1 < 1 →
    let m : ℝ := axialMassGap c1
    0 < m ∧ (12 + 2 * Real.cosh m) * c1 = 1 ∧ Real.log (1 / (14 * c1)) < m) ∧
  -- (4) Widened 4D SU(N) Dobrushin engine on 14 * axialTiltCoeff N β < 1
  --     (covers all 14 * tanh β < 1, i.e., β < arctanh(1/14), AND 7 * c_N * β * exp(3 β) < 1)
  (∀ (N : ℕ), 2 ≤ N →
    ∀ (β : ℝ), 0 < β → 14 * axialTiltCoeff N β < 1 →
      let c1 : ℝ := axialTiltCoeff N β
      let m_ax : ℝ := axialMassGap c1
      let m_iso : ℝ := Real.log (1 / (14 * c1))
      0 < m_iso ∧ m_iso < m_ax ∧ Real.log (1 / (18 * Real.tanh β)) < m_ax ∧
      -- (4a) Uniform 4D anisotropic exponential clustering at rate m_ax
      (∀ (Λ : SymmetricBox) (A B : Finset Link) (F G : GaugeConfig N → ℝ) (d : ℕ),
        A ⊆ Λ.boxLinks → B ⊆ Λ.boxLinks →
        (∀ g U, F (gaugeAct g U) = F U) → (∀ g U, G (gaugeAct g U) = G U) →
        (∀ U V, (∀ l ∈ A, U l = V l) → F U = F V) →
        (∀ U V, (∀ l ∈ B, U l = V l) → G U = G V) →
        Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) →
        Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)) →
        (∀ l₁ ∈ A, ∀ l₂ ∈ B, (d : ℤ) ≤ l₂.site 0 - l₁.site 0) →
        ∀ (M_F M_G : ℝ), 0 ≤ M_F → 0 ≤ M_G →
          (∀ U, |F U| ≤ M_F) → (∀ U, |G U| ≤ M_G) →
          ‖boxWilsonCovariance (sunHaarMeasure N) β Λ
              (fun U => (F U : ℂ)) (fun U => (G U : ℂ))‖ ≤
            (A.card : ℝ) * M_F * M_G * Real.exp (-m_ax * (d : ℝ))) ∧
      -- (4b) Unique infinite-volume 4D Gibbs expectation on 14 * c1 < 1
      (∀ (A : Finset Link) (F : GaugeConfig N → ℝ) (M_F : ℝ),
        0 ≤ M_F → (∀ U, |F U| ≤ M_F) →
        (∀ g U, F (gaugeAct g U) = F U) →
        (∀ U V, (∀ l ∈ A, U l = V l) → F U = F V) →
        (∀ Λ : SymmetricBox, Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) →
        ∃! E_inf : ℂ, ∀ (Λ : SymmetricBox) (D : ℕ),
          (∀ l ∈ A, (D : ℤ) ≤ linkDepthInt Λ l) →
          ‖boxWilsonExpectation (sunHaarMeasure N) β Λ (fun U => (F U : ℂ)) - E_inf‖ ≤
            2 * (A.card : ℝ) * M_F * Real.exp (-m_iso * (D : ℝ))) ∧
      -- (4c) Ls-uniform spectral mass gap of MultiSlabTransfer.transferOp at rate m_ax
      (∀ (Ls : ℕ), 1 ≤ Ls →
        let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
        (∃ (φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ) (lam₀ : ℝ),
          Continuous φ₀ ∧ (∀ A, 0 < φ₀ A) ∧ (∫ A, (φ₀ A) ^ 2 ∂μ = 1) ∧
          0 < lam₀ ∧ lam₀ ≤ 1 ∧
          MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
            (fun A => (lam₀ : ℂ) * (φ₀ A : ℂ)) ∧
          (∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
            φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A) ∧
          (∀ f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
            (∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
              f (MultiSlabTransfer.sliceGaugeAct h A) = f A) →
            (∫ A, (φ₀ A : ℂ) * f A ∂μ = 0) →
            ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ ≤
              (lam₀ * Real.exp (-m_ax)) ^ 2 * ∫ A, ‖f A‖ ^ 2 ∂μ)) ∧
        (∀ (φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ) (lam₀ : ℝ),
          Continuous φ₀ → (∀ A, 0 < φ₀ A) → 0 < lam₀ →
          MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
            (fun A => (lam₀ : ℂ) * (φ₀ A : ℂ)) →
          ∀ f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
            (∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
              f (MultiSlabTransfer.sliceGaugeAct h A) = f A) →
            (∫ A, (φ₀ A : ℂ) * f A ∂μ = 0) →
            ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ ≤
              (lam₀ * Real.exp (-m_ax)) ^ 2 * ∫ A, ‖f A‖ ^ 2 ∂μ))) ∧
  -- (5) Rigorous quantitative widening and 29.3x mass-gap amplification certificates
  ((1 < 18 * Real.tanh (7 / 100 : ℝ) ∧ 14 * Real.tanh (7 / 100 : ℝ) < 1) ∧
   (14 * axialTiltCoeff 2 (1 / 10 : ℝ) < 1) ∧
   (let m_old : ℝ := Real.log (1 / (18 * Real.tanh (1 / 20 : ℝ)))
    let m_ax_tv : ℝ := axialMassGap (Real.tanh (1 / 20 : ℝ))
    let m_ax_l2 : ℝ := axialMassGap (axialTiltCoeff 2 (1 / 20 : ℝ))
    m_old < 1063 / 10000 ∧
    (206 / 100 : ℝ) < m_ax_tv ∧
    (3108 / 1000 : ℝ) < m_ax_l2 ∧
    19 * m_old < m_ax_tv ∧
    (292 / 10 : ℝ) * m_old < m_ax_l2))

/-- Master proof of **Gap `YM-W1020`**. -/
theorem temporal_axial_dobrushin_4D : Stmt_TemporalAxialDobrushin4D := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    exact ⟨DobrushinUniqueness.linkNeighbors_card l,
      axialLinkNeighbors_card hl,
      axialLinkNeighbors_eq_union hl,
      disjoint_spatialSlice_temporalAdjacent l,
      spatialSliceNeighbors_card hl,
      temporalAdjacentNeighbors_card l⟩
  · intro N _hN β Λ F hGauge hLoc hCont
    exact ⟨boxWilsonPartitionFn_eq_axial N β Λ,
      boxWilsonExpectation_eq_axial N β Λ F hGauge hLoc hCont⟩
  · intro c1 hc1 h14
    exact ⟨axialMassGap_pos hc1 h14,
      axial_dispersion_exact hc1 h14,
      log_inv_14_lt_axialMassGap hc1 h14⟩
  · intro N hN β hβ h14
    have hc1_pos : 0 < axialTiltCoeff N β := axialTiltCoeff_pos hN hβ
    have h14_pos : 0 < 14 * axialTiltCoeff N β := by linarith
    have hm_iso_pos : 0 < Real.log (1 / (14 * axialTiltCoeff N β)) :=
      Real.log_pos (by rw [one_lt_div h14_pos]; exact h14)
    have hm_lt : Real.log (1 / (14 * axialTiltCoeff N β)) < axialMassGap (axialTiltCoeff N β) :=
      log_inv_14_lt_axialMassGap hc1_pos h14
    have hm_18 : Real.log (1 / (18 * Real.tanh β)) < axialMassGap (axialTiltCoeff N β) :=
      log_inv_18_tanh_lt_axialMassGap hβ hc1_pos h14 (min_le_left _ _)
    refine ⟨hm_iso_pos, hm_lt, hm_18, ?_, ?_, ?_⟩
    · intro Λ A B F G d hA_sub hB_sub hFg hGg hFl hGl hFc hGc hsep M_F M_G hMF hMG hFb hGb
      exact axial_anisotropic_clustering_4D hN hβ h14 Λ A B F G d hA_sub hB_sub
        hFg hGg hFl hGl hFc hGc hsep M_F M_G hMF hMG hFb hGb
    · intro A F M_F hMF hFb hFg hFl hFc
      exact axial_infinite_volume_gibbs_limit_4D hN hβ h14 A F M_F hMF hFb hFg hFl hFc
    · intro Ls hLs
      obtain ⟨⟨hτ_nn, hτ_lt⟩, _, φ₀, lam₀, hφ₀_cont, hφ₀_pos, hφ₀_norm, hlam₀_pos, hlam₀_le,
        hφ₀_eig, hφ₀_gauge, hgap_fv⟩ :=
        TransferSpectralGap.finite_volume_all_coupling_spectral_gap N hN β hβ.le Ls hLs
      have hmain : ∀ f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
          (∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
            f (MultiSlabTransfer.sliceGaugeAct h A) = f A) →
          (∫ A, (φ₀ A : ℂ) * f A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
          ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2
              ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
            (lam₀ * Real.exp (-axialMassGap (axialTiltCoeff N β))) ^ 2 *
              ∫ A, ‖f A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) :=
        fun f hf_gauge hf_orth =>
          axial_transferOp_uniform_spectral_gap_complex hN hβ h14 hLs
            hφ₀_cont hφ₀_pos hφ₀_norm hlam₀_pos hτ_nn hτ_lt hφ₀_eig hφ₀_gauge hgap_fv
            f hf_gauge hf_orth
      refine ⟨⟨φ₀, lam₀, hφ₀_cont, hφ₀_pos, hφ₀_norm, hlam₀_pos, hlam₀_le, hφ₀_eig, hφ₀_gauge,
        hmain⟩, ?_⟩
      intro φ₁ lam₁ hφ₁_cont hφ₁_pos _hlam₁_pos hφ₁_eig f hf_gauge hf_orth₁
      obtain ⟨hlam_eq, c, hc_pos, hφ_eq⟩ :=
        StrongCouplingTransferGap.positive_eigenpair_unique N β Ls hφ₀_cont hφ₀_pos hlam₀_pos
          hφ₀_eig hφ₁_cont hφ₁_pos hφ₁_eig
      have hf_orth₀ : ∫ A, (φ₀ A : ℂ) * f A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0 := by
        have hpt : (fun A => (φ₁ A : ℂ) * f A) = fun A => (c : ℂ) * ((φ₀ A : ℂ) * f A) := by
          funext A; rw [hφ_eq A]; push_cast; ring
        rw [hpt, integral_const_mul] at hf_orth₁
        rcases mul_eq_zero.mp hf_orth₁ with hc0 | h0
        · exact absurd hc0 (Complex.ofReal_ne_zero.mpr hc_pos.ne')
        · exact h0
      rw [hlam_eq]
      exact hmain f hf_gauge hf_orth₀
  · exact ⟨window_widening_beta_007, window_widening_su2_beta_010, mass_gap_gain_beta_005⟩

end YangMillsMassGap.Research.TemporalAxialDobrushin4D
