import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import YangMillsMassGap.Defs

/-!
# 4D Lattice Plaquette-Link Incidence & Klarner–Ruelle Lattice-Animal Bounds

This module builds the concrete 4D hypercubic lattice combinatorics engine for the
Osterwalder–Seiler strong-coupling cluster expansion (`YM-S02`, `YM-S03`) directly on the
canonical types `Site`, `Link`, and `Plaquette` from `YangMillsMassGap.Defs`:

1. **Gap `YM-A01` (`Stmt_PlaquetteLinkIncidence4D`)**:
   - Every elementary plaquette `p : Plaquette` has exactly `4` distinct boundary links
     `plaquetteBoundaryLinks p`.
   - Every oriented nearest-neighbor link `l : Link` is incident to exactly `6` positively
     ordered elementary plaquettes `linkCoplaquettes l` (`p.dir1 < p.dir2`), matching the
     exact 4D lattice coordination number `2 * (4 - 1) = 6`.
   - Two distinct positively ordered plaquettes share at most one boundary link, so every
     positively ordered plaquette `p` has exact adjacency degree `20 = 4 * (6 - 1)` in
     `adjacentOrderedPlaquettes p`.

2. **Gap `YM-A02` (`Stmt_LatticeAnimalCountBound`)**:
   - Constructive rooted lattice-animal enumeration `rootedAnimals adj v₀ n` for any
     symmetric bounded-degree neighbor map `adj : V → Finset V` (`∀ v, (adj v).card ≤ Δ`,
     `1 ≤ Δ`) without requiring `V` to be finite.
   - Exact Klarner–Ruelle exponential bound `(rootedAnimals adj v₀ n).card ≤ (4 * Δ) ^ (n - 1)`
     (hence `≤ (4 * Δ) ^ n`), proved constructively by growing a rooted spanning tree of
     every connected cluster and executing a deterministic DFS Euler-tour stack machine
     indexed by `(Fin (2 * (n - 1)) → Bool) × (Fin (n - 1) → Fin Δ)`.
   - Direct specialization to 4D positively ordered plaquettes (`OrderedPlaquette`, `Δ = 20`):
     at most `80 ^ (n - 1) ≤ 80 ^ n` connected 4D plaquette clusters of size `n` contain
     any fixed root plaquette `p₀`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap

namespace YangMillsMassGap.Research.LatticeAnimals

/-! ## 1. 4D Lattice Site Shifts & Plaquette–Link Incidence (`YM-A01`) -/

/-- Shift a lattice site `x` by `-e_μ`. -/
def shiftSiteNeg (x : Site) (μ : Fin 4) : Site :=
  fun ν => x ν - unitStep μ ν

lemma shiftSite_ne_self (x : Site) (μ : Fin 4) : shiftSite x μ ≠ x := by
  intro h
  have hμ := congrFun h μ
  simp [shiftSite, unitStep] at hμ

lemma shiftSiteNeg_ne_self (x : Site) (μ : Fin 4) : shiftSiteNeg x μ ≠ x := by
  intro h
  have hμ := congrFun h μ
  simp [shiftSiteNeg, unitStep] at hμ

lemma shiftSite_shiftSiteNeg (x : Site) (μ : Fin 4) :
    shiftSite (shiftSiteNeg x μ) μ = x := by
  funext ν
  simp [shiftSite, shiftSiteNeg]

lemma shiftSiteNeg_shiftSite (x : Site) (μ : Fin 4) :
    shiftSiteNeg (shiftSite x μ) μ = x := by
  funext ν
  simp [shiftSite, shiftSiteNeg]

/-- The 4 oriented nearest-neighbor links forming the boundary of an elementary plaquette `p`. -/
def plaquetteBoundaryLinks (p : Plaquette) : Finset Link :=
  {⟨p.site, p.dir1⟩,
   ⟨shiftSite p.site p.dir1, p.dir2⟩,
   ⟨shiftSite p.site p.dir2, p.dir1⟩,
   ⟨p.site, p.dir2⟩}

/-- Every elementary plaquette in 4D has exactly 4 distinct boundary links. -/
theorem plaquetteBoundaryLinks_card (p : Plaquette) :
    (plaquetteBoundaryLinks p).card = 4 := by
  unfold plaquetteBoundaryLinks
  have h12 : (⟨p.site, p.dir1⟩ : Link) ≠ ⟨shiftSite p.site p.dir1, p.dir2⟩ := by
    intro h
    exact p.h_ne (congrArg Link.dir h)
  have h13 : (⟨p.site, p.dir1⟩ : Link) ≠ ⟨shiftSite p.site p.dir2, p.dir1⟩ := by
    intro h
    exact shiftSite_ne_self p.site p.dir2 (congrArg Link.site h).symm
  have h14 : (⟨p.site, p.dir1⟩ : Link) ≠ ⟨p.site, p.dir2⟩ := by
    intro h
    exact p.h_ne (congrArg Link.dir h)
  have h23 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ≠ ⟨shiftSite p.site p.dir2, p.dir1⟩ := by
    intro h
    exact p.h_ne (congrArg Link.dir h).symm
  have h24 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ≠ ⟨p.site, p.dir2⟩ := by
    intro h
    exact shiftSite_ne_self p.site p.dir1 (congrArg Link.site h)
  have h34 : (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ≠ ⟨p.site, p.dir2⟩ := by
    intro h
    exact p.h_ne (congrArg Link.dir h)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

/-- Predicate selecting positively ordered elementary plaquettes `(x, μ, ν)` with `μ < ν`. -/
def IsOrderedPlaquette (p : Plaquette) : Prop :=
  p.dir1 < p.dir2

instance : DecidablePred IsOrderedPlaquette :=
  fun p => inferInstanceAs (Decidable (p.dir1 < p.dir2))

/-- Canonical positively ordered plaquette anchored at `y` spanned by distinct axes `a, b`. -/
def mkOrderedPlaquette (y : Site) (a b : Fin 4) (h : a ≠ b) : Plaquette :=
  if hlt : a < b then
    ⟨y, a, b, ne_of_lt hlt⟩
  else
    ⟨y, b, a, ne_of_lt (lt_of_le_of_ne (not_lt.mp hlt) h.symm)⟩

lemma mkOrderedPlaquette_ordered (y : Site) (a b : Fin 4) (h : a ≠ b) :
    IsOrderedPlaquette (mkOrderedPlaquette y a b h) := by
  unfold IsOrderedPlaquette mkOrderedPlaquette
  split_ifs with hlt
  · exact hlt
  · exact lt_of_le_of_ne (not_lt.mp hlt) h.symm

/-- Parameterization of the 6 positively ordered plaquettes containing a given link `l`:
    for each orthogonal direction `ν ≠ l.dir` (3 choices) and orientation offset `b : Bool`
    (2 choices: anchored at `l.site` or at `l.site - e_ν`). -/
def coplaquetteOfDirSign (l : Link) (s : {ν : Fin 4 // ν ≠ l.dir} × Bool) : Plaquette :=
  let y := if s.2 then shiftSiteNeg l.site s.1.1 else l.site
  mkOrderedPlaquette y l.dir s.1.1 s.1.2.symm

/-- The explicit finite set of all positively ordered plaquettes containing link `l`
    in their boundary. -/
def linkCoplaquettes (l : Link) : Finset Plaquette :=
  Finset.univ.image (coplaquetteOfDirSign l)

lemma coplaquetteOfDirSign_injective (l : Link) :
    Function.Injective (coplaquetteOfDirSign l) := by
  rintro ⟨⟨ν₁, h₁⟩, b₁⟩ ⟨⟨ν₂, h₂⟩, b₂⟩ heq
  have hν : ν₁ = ν₂ := by
    have hd1 := congrArg Plaquette.dir1 heq
    have hd2 := congrArg Plaquette.dir2 heq
    dsimp [coplaquetteOfDirSign, mkOrderedPlaquette] at hd1 hd2
    by_cases hlt₁ : l.dir < ν₁ <;> by_cases hlt₂ : l.dir < ν₂
    · simp only [hlt₁, hlt₂, ↓reduceDIte] at hd2
      exact hd2
    · simp only [hlt₁, hlt₂, ↓reduceDIte] at hd1
      exact absurd hd1.symm h₂
    · simp only [hlt₁, hlt₂, ↓reduceDIte] at hd1
      exact absurd hd1 h₁
    · simp only [hlt₁, hlt₂, ↓reduceDIte] at hd1
      exact hd1
  subst hν
  have hb : b₁ = b₂ := by
    have hsite := congrArg Plaquette.site heq
    dsimp [coplaquetteOfDirSign, mkOrderedPlaquette] at hsite
    by_cases hlt : l.dir < ν₁
    · simp only [hlt, ↓reduceDIte] at hsite
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd hsite.symm (shiftSiteNeg_ne_self l.site ν₁)
      · exact absurd hsite (shiftSiteNeg_ne_self l.site ν₁)
      · rfl
    · simp only [hlt, ↓reduceDIte] at hsite
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd hsite.symm (shiftSiteNeg_ne_self l.site ν₁)
      · exact absurd hsite (shiftSiteNeg_ne_self l.site ν₁)
      · rfl
  subst hb
  rfl

/-- Exact characterization of `linkCoplaquettes l`: positively ordered plaquettes containing `l`. -/
theorem mem_linkCoplaquettes (l : Link) (p : Plaquette) :
    p ∈ linkCoplaquettes l ↔ IsOrderedPlaquette p ∧ l ∈ plaquetteBoundaryLinks p := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨⟨⟨ν, hν⟩, b⟩, -, rfl⟩
    refine ⟨mkOrderedPlaquette_ordered _ _ _ hν.symm, ?_⟩
    cases b <;> by_cases hlt : l.dir < ν
    · simp [coplaquetteOfDirSign, mkOrderedPlaquette, plaquetteBoundaryLinks, hlt]
    · simp [coplaquetteOfDirSign, mkOrderedPlaquette, plaquetteBoundaryLinks, hlt]
    · simp [coplaquetteOfDirSign, mkOrderedPlaquette, plaquetteBoundaryLinks, hlt,
        shiftSite_shiftSiteNeg]
    · simp [coplaquetteOfDirSign, mkOrderedPlaquette, plaquetteBoundaryLinks, hlt,
        shiftSite_shiftSiteNeg]
  · rintro ⟨hord, hmem⟩
    unfold linkCoplaquettes
    rw [Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    unfold plaquetteBoundaryLinks at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨(⟨p.dir2, p.h_ne.symm⟩, false), ?_⟩
      cases p with | mk x d1 d2 hne =>
        dsimp [IsOrderedPlaquette] at hord
        simp [coplaquetteOfDirSign, mkOrderedPlaquette, hord]
    · refine ⟨(⟨p.dir1, p.h_ne⟩, true), ?_⟩
      cases p with | mk x d1 d2 hne =>
        dsimp [IsOrderedPlaquette] at hord
        have hnot : ¬ (d2 < d1) := not_lt.mpr (le_of_lt hord)
        simp [coplaquetteOfDirSign, mkOrderedPlaquette, hnot, shiftSiteNeg_shiftSite]
    · refine ⟨(⟨p.dir2, p.h_ne.symm⟩, true), ?_⟩
      cases p with | mk x d1 d2 hne =>
        dsimp [IsOrderedPlaquette] at hord
        simp [coplaquetteOfDirSign, mkOrderedPlaquette, hord, shiftSiteNeg_shiftSite]
    · refine ⟨(⟨p.dir1, p.h_ne⟩, false), ?_⟩
      cases p with | mk x d1 d2 hne =>
        dsimp [IsOrderedPlaquette] at hord
        have hnot : ¬ (d2 < d1) := not_lt.mpr (le_of_lt hord)
        simp [coplaquetteOfDirSign, mkOrderedPlaquette, hnot]

/-- Exact 4D link–plaquette coordination number: every link belongs to exactly `6` ordered plaquettes. -/
theorem linkCoplaquettes_card (l : Link) :
    (linkCoplaquettes l).card = 6 := by
  unfold linkCoplaquettes
  rw [Finset.card_image_of_injective _ (coplaquetteOfDirSign_injective l),
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
  have h3 : ∀ d : Fin 4, Fintype.card {ν : Fin 4 // ν ≠ d} = 3 := by
    intro d
    fin_cases d <;> decide
  rw [h3 l.dir]

/-- All positively ordered plaquettes `q ≠ p` sharing at least one boundary link with `p`. -/
def adjacentOrderedPlaquettes (p : Plaquette) : Finset Plaquette :=
  ((plaquetteBoundaryLinks p).biUnion linkCoplaquettes).erase p

/-- Exact characterization of `adjacentOrderedPlaquettes p`. -/
theorem mem_adjacentOrderedPlaquettes (p q : Plaquette) :
    q ∈ adjacentOrderedPlaquettes p ↔
      q ≠ p ∧ IsOrderedPlaquette q ∧
      (plaquetteBoundaryLinks p ∩ plaquetteBoundaryLinks q).Nonempty := by
  unfold adjacentOrderedPlaquettes
  rw [Finset.mem_erase, Finset.mem_biUnion]
  constructor
  · rintro ⟨hne, l, hlp, hql⟩
    rcases (mem_linkCoplaquettes l q).mp hql with ⟨hord, hlq⟩
    exact ⟨hne, hord, ⟨l, Finset.mem_inter.mpr ⟨hlp, hlq⟩⟩⟩
  · rintro ⟨hne, hord, ⟨l, hl⟩⟩
    rcases Finset.mem_inter.mp hl with ⟨hlp, hlq⟩
    exact ⟨hne, l, hlp, (mem_linkCoplaquettes l q).mpr ⟨hord, hlq⟩⟩

private lemma mem_plaquetteBoundaryLinks_iff (p : Plaquette) (l : Link) :
    l ∈ plaquetteBoundaryLinks p ↔
      (l.dir = p.dir1 ∧ (l.site = p.site ∨ l.site = shiftSite p.site p.dir2)) ∨
      (l.dir = p.dir2 ∧ (l.site = p.site ∨ l.site = shiftSite p.site p.dir1)) := by
  cases l with | mk x d =>
    unfold plaquetteBoundaryLinks
    simp only [Finset.mem_insert, Finset.mem_singleton, Link.mk.injEq]
    tauto

private lemma site_eq_of_eq_or_shiftSite {x s : Site} {μ ν : Fin 4}
    (h : s = x ∨ s = shiftSite x μ) (hν : ν ≠ μ) : s ν = x ν := by
  rcases h with rfl | rfl
  · rfl
  · simp [shiftSite, unitStep, hν]

private lemma site_dir_eq_of_two_same_dir {x y s₁ s₂ : Site} {μ ν : Fin 4}
    (hne : s₁ ≠ s₂)
    (h1x : s₁ = x ∨ s₁ = shiftSite x μ) (h2x : s₂ = x ∨ s₂ = shiftSite x μ)
    (h1y : s₁ = y ∨ s₁ = shiftSite y ν) (h2y : s₂ = y ∨ s₂ = shiftSite y ν) :
    x = y ∧ μ = ν := by
  have hx : (s₁ = x ∧ s₂ = shiftSite x μ) ∨ (s₁ = shiftSite x μ ∧ s₂ = x) := by
    rcases h1x with rfl | rfl <;> rcases h2x with h2 | h2
    · exact absurd h2.symm hne
    · exact Or.inl ⟨rfl, h2⟩
    · exact Or.inr ⟨rfl, h2⟩
    · exact absurd h2.symm hne
  have hy : (s₁ = y ∧ s₂ = shiftSite y ν) ∨ (s₁ = shiftSite y ν ∧ s₂ = y) := by
    rcases h1y with rfl | rfl <;> rcases h2y with h2 | h2
    · exact absurd h2.symm hne
    · exact Or.inl ⟨rfl, h2⟩
    · exact Or.inr ⟨rfl, h2⟩
    · exact absurd h2.symm hne
  have hsame : ∀ {a b : Site} {α β : Fin 4}, a = b → shiftSite a α = shiftSite b β →
      a = b ∧ α = β := by
    intro a b α β hab hsh
    refine ⟨hab, ?_⟩
    subst hab
    by_contra hαβ
    have hval := congrFun hsh α
    simp [shiftSite, unitStep, hαβ] at hval
  have hopp : ∀ {a b : Site} {α β : Fin 4}, a = shiftSite b β → shiftSite a α = b → False := by
    intro a b α β h1 h2
    rw [h1] at h2
    have hval := congrFun h2 α
    simp only [shiftSite, unitStep, ite_true] at hval
    split_ifs at hval <;> omega
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · exact hsame (hx1.symm.trans hy1) (hx2.symm.trans hy2)
  · exact False.elim (hopp (hx1.symm.trans hy1) (hx2.symm.trans hy2))
  · exact False.elim (hopp (hx2.symm.trans hy2) (hx1.symm.trans hy1))
  · exact hsame (hx2.symm.trans hy2) (hx1.symm.trans hy1)

private lemma plaquette_eq_of_fields {p q : Plaquette}
    (hs : p.site = q.site) (h1 : p.dir1 = q.dir1) (h2 : p.dir2 = q.dir2) : p = q := by
  cases p; cases q; simp_all

/-- Two positively ordered plaquettes sharing two distinct boundary links must be identical. -/
theorem plaquette_eq_of_two_shared_links (p q : Plaquette)
    (hp : IsOrderedPlaquette p) (hq : IsOrderedPlaquette q)
    (l₁ l₂ : Link) (hne : l₁ ≠ l₂)
    (h1p : l₁ ∈ plaquetteBoundaryLinks p) (h2p : l₂ ∈ plaquetteBoundaryLinks p)
    (h1q : l₁ ∈ plaquetteBoundaryLinks q) (h2q : l₂ ∈ plaquetteBoundaryLinks q) :
    p = q := by
  rw [mem_plaquetteBoundaryLinks_iff] at h1p h2p h1q h2q
  by_cases hdir : l₁.dir = l₂.dir
  · have hsite_ne : l₁.site ≠ l₂.site := by
      intro hs
      apply hne
      cases l₁; cases l₂; simp_all
    rcases h1p with ⟨hd1p, hs1p⟩ | ⟨hd1p, hs1p⟩ <;>
    rcases h2p with ⟨hd2p, hs2p⟩ | ⟨hd2p, hs2p⟩
    · rcases h1q with ⟨hd1q, hs1q⟩ | ⟨hd1q, hs1q⟩ <;>
      rcases h2q with ⟨hd2q, hs2q⟩ | ⟨hd2q, hs2q⟩
      · obtain ⟨hs, h2⟩ := site_dir_eq_of_two_same_dir hsite_ne hs1p hs2p hs1q hs2q
        exact plaquette_eq_of_fields hs (hd1p.symm.trans hd1q) h2
      · exact absurd (hd1q.symm.trans (hdir.trans hd2q)) q.h_ne
      · exact absurd (hd2q.symm.trans (hdir.symm.trans hd1q)) q.h_ne
      · obtain ⟨hs, h2⟩ := site_dir_eq_of_two_same_dir hsite_ne hs1p hs2p hs1q hs2q
        have h1 : p.dir1 = q.dir2 := hd1p.symm.trans hd1q
        exfalso
        dsimp [IsOrderedPlaquette] at hp hq
        rw [h1, h2] at hp
        exact lt_asymm hp hq
    · exact absurd (hd1p.symm.trans (hdir.trans hd2p)) p.h_ne
    · exact absurd (hd2p.symm.trans (hdir.symm.trans hd1p)) p.h_ne
    · rcases h1q with ⟨hd1q, hs1q⟩ | ⟨hd1q, hs1q⟩ <;>
      rcases h2q with ⟨hd2q, hs2q⟩ | ⟨hd2q, hs2q⟩
      · obtain ⟨hs, h1⟩ := site_dir_eq_of_two_same_dir hsite_ne hs1p hs2p hs1q hs2q
        have h2 : p.dir2 = q.dir1 := hd1p.symm.trans hd1q
        exfalso
        dsimp [IsOrderedPlaquette] at hp hq
        rw [h1, h2] at hp
        exact lt_asymm hp hq
      · exact absurd (hd1q.symm.trans (hdir.trans hd2q)) q.h_ne
      · exact absurd (hd2q.symm.trans (hdir.symm.trans hd1q)) q.h_ne
      · obtain ⟨hs, h1⟩ := site_dir_eq_of_two_same_dir hsite_ne hs1p hs2p hs1q hs2q
        exact plaquette_eq_of_fields hs h1 (hd1p.symm.trans hd1q)
  · have hpair : ∀ {a₁ a₂ b₁ b₂ : Fin 4}, a₁ < a₂ → b₁ < b₂ →
        (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) → a₁ = b₁ ∧ a₂ = b₂ := by
      intro a₁ a₂ b₁ b₂ ha hb hor
      rcases hor with h | ⟨rfl, rfl⟩
      · exact h
      · exact absurd hb (lt_asymm ha)
    have hdirs : p.dir1 = q.dir1 ∧ p.dir2 = q.dir2 := by
      apply hpair hp hq
      rcases h1p with ⟨hd1p, _⟩ | ⟨hd1p, _⟩ <;>
      rcases h2p with ⟨hd2p, _⟩ | ⟨hd2p, _⟩
      · exact absurd (hd1p.trans hd2p.symm) hdir
      · rcases h1q with ⟨hd1q, _⟩ | ⟨hd1q, _⟩ <;>
        rcases h2q with ⟨hd2q, _⟩ | ⟨hd2q, _⟩
        · exact absurd (hd1q.trans hd2q.symm) hdir
        · exact Or.inl ⟨hd1p.symm.trans hd1q, hd2p.symm.trans hd2q⟩
        · exact Or.inr ⟨hd1p.symm.trans hd1q, hd2p.symm.trans hd2q⟩
        · exact absurd (hd1q.trans hd2q.symm) hdir
      · rcases h1q with ⟨hd1q, _⟩ | ⟨hd1q, _⟩ <;>
        rcases h2q with ⟨hd2q, _⟩ | ⟨hd2q, _⟩
        · exact absurd (hd1q.trans hd2q.symm) hdir
        · exact Or.inr ⟨hd2p.symm.trans hd2q, hd1p.symm.trans hd1q⟩
        · exact Or.inl ⟨hd2p.symm.trans hd2q, hd1p.symm.trans hd1q⟩
        · exact absurd (hd1q.trans hd2q.symm) hdir
      · exact absurd (hd1p.trans hd2p.symm) hdir
    obtain ⟨hd1, hd2⟩ := hdirs
    have hsite_eq : p.site = q.site := by
      have hcoord : ∀ {s : Site} {μ : Fin 4},
          (s = p.site ∨ s = shiftSite p.site μ) →
          (s = q.site ∨ s = shiftSite q.site μ) →
          ∀ k : Fin 4, k ≠ μ → p.site k = q.site k := by
        intro s μ hsp hsq k hk
        rw [← site_eq_of_eq_or_shiftSite hsp hk, site_eq_of_eq_or_shiftSite hsq hk]
      have hneq12 : p.dir1 ≠ p.dir2 := p.h_ne
      rcases h1p with ⟨h1dp, hs1p⟩ | ⟨h1dp, hs1p⟩ <;>
      rcases h2p with ⟨h2dp, hs2p⟩ | ⟨h2dp, hs2p⟩
      · exact absurd (h1dp.trans h2dp.symm) hdir
      · have hs1q : l₁.site = q.site ∨ l₁.site = shiftSite q.site p.dir2 := by
          rcases h1q with ⟨h1dq, h⟩ | ⟨h1dq, h⟩
          · simpa [hd2] using h
          · exfalso; exact hneq12 (h1dp.symm.trans (h1dq.trans hd2.symm))
        have hs2q : l₂.site = q.site ∨ l₂.site = shiftSite q.site p.dir1 := by
          rcases h2q with ⟨h2dq, h⟩ | ⟨h2dq, h⟩
          · exfalso; exact hneq12 (hd1.trans (h2dq.symm.trans h2dp))
          · simpa [hd1] using h
        funext k
        by_cases hk : k = p.dir2
        · subst hk
          exact hcoord hs2p hs2q p.dir2 hneq12.symm
        · exact hcoord hs1p hs1q k hk
      · have hs1q : l₁.site = q.site ∨ l₁.site = shiftSite q.site p.dir1 := by
          rcases h1q with ⟨h1dq, h⟩ | ⟨h1dq, h⟩
          · exfalso; exact hneq12 (hd1.trans (h1dq.symm.trans h1dp))
          · simpa [hd1] using h
        have hs2q : l₂.site = q.site ∨ l₂.site = shiftSite q.site p.dir2 := by
          rcases h2q with ⟨h2dq, h⟩ | ⟨h2dq, h⟩
          · simpa [hd2] using h
          · exfalso; exact hneq12 (h2dp.symm.trans (h2dq.trans hd2.symm))
        funext k
        by_cases hk : k = p.dir2
        · subst hk
          exact hcoord hs1p hs1q p.dir2 hneq12.symm
        · exact hcoord hs2p hs2q k hk
      · exact absurd (h1dp.trans h2dp.symm) hdir
    exact plaquette_eq_of_fields hsite_eq hd1 hd2

/-- Exact 4D plaquette–plaquette adjacency degree: every positively ordered plaquette
    has exactly `20 = 4 * (6 - 1)` adjacent positively ordered plaquettes. -/
theorem adjacentOrderedPlaquettes_card (p : Plaquette) (hp : IsOrderedPlaquette p) :
    (adjacentOrderedPlaquettes p).card = 20 := by
  have heq : adjacentOrderedPlaquettes p =
      (plaquetteBoundaryLinks p).biUnion (fun l => (linkCoplaquettes l).erase p) := by
    ext q
    simp only [adjacentOrderedPlaquettes, Finset.mem_erase, Finset.mem_biUnion]
    tauto
  rw [heq, Finset.card_biUnion]
  · have hsum : ∀ l ∈ plaquetteBoundaryLinks p, ((linkCoplaquettes l).erase p).card = 5 := by
      intro l hl
      have hp_mem : p ∈ linkCoplaquettes l := (mem_linkCoplaquettes l p).mpr ⟨hp, hl⟩
      rw [Finset.card_erase_of_mem hp_mem, linkCoplaquettes_card]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, plaquetteBoundaryLinks_card]
    rfl
  · intro l₁ hl₁ l₂ hl₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rw [Finset.mem_erase] at hq₁ hq₂
    have hq₁' := (mem_linkCoplaquettes l₁ q).mp hq₁.2
    have hq₂' := (mem_linkCoplaquettes l₂ q).mp hq₂.2
    exact hq₁.1 (plaquette_eq_of_two_shared_links q p hq₁'.1 hp l₁ l₂ hne hq₁'.2 hq₂'.2 hl₁ hl₂)

theorem adjacentOrderedPlaquettes_card_le (p : Plaquette) (hp : IsOrderedPlaquette p) :
    (adjacentOrderedPlaquettes p).card ≤ 20 :=
  le_of_eq (adjacentOrderedPlaquettes_card p hp)

/-- **Gap `YM-A01` (`Stmt_PlaquetteLinkIncidence4D`)**:
    Exact 4D hypercubic plaquette–link incidence and coordination geometry on the canonical
    `Site`, `Link`, and `Plaquette` types of `YangMillsMassGap.Defs`:
    (1) Every plaquette has exactly `4` distinct boundary links.
    (2) `linkCoplaquettes l` is the exact finite set of positively ordered plaquettes containing `l`.
    (3) Every link is incident to exactly `6` positively ordered plaquettes.
    (4) `adjacentOrderedPlaquettes p` is the exact set of positively ordered plaquettes `q ≠ p`
        sharing a boundary link with `p`.
    (5) Every positively ordered plaquette has exact degree `20` (and hence `≤ 20`) in
        `adjacentOrderedPlaquettes`. -/
def Stmt_PlaquetteLinkIncidence4D : Prop :=
  (∀ p : Plaquette, (plaquetteBoundaryLinks p).card = 4) ∧
  (∀ (l : Link) (p : Plaquette),
    p ∈ linkCoplaquettes l ↔ IsOrderedPlaquette p ∧ l ∈ plaquetteBoundaryLinks p) ∧
  (∀ l : Link, (linkCoplaquettes l).card = 6) ∧
  (∀ (p q : Plaquette),
    q ∈ adjacentOrderedPlaquettes p ↔
      q ≠ p ∧ IsOrderedPlaquette q ∧
      (plaquetteBoundaryLinks p ∩ plaquetteBoundaryLinks q).Nonempty) ∧
  (∀ p : Plaquette, IsOrderedPlaquette p →
    (adjacentOrderedPlaquettes p).card = 20 ∧ (adjacentOrderedPlaquettes p).card ≤ 20)

theorem plaquette_link_incidence_4D : Stmt_PlaquetteLinkIncidence4D :=
  ⟨plaquetteBoundaryLinks_card,
   mem_linkCoplaquettes,
   linkCoplaquettes_card,
   mem_adjacentOrderedPlaquettes,
   fun p hp => ⟨adjacentOrderedPlaquettes_card p hp, adjacentOrderedPlaquettes_card_le p hp⟩⟩


/-! ## 2. Klarner–Ruelle Rooted Lattice-Animal Count Bound (`YM-A02`) -/

/-- A finite vertex set `S` is a connected cluster under neighbor map `adj` if `S` is nonempty
    and any two vertices `u, v ∈ S` are joined by a finite `adj`-path remaining inside `S`. -/
def IsConnectedCluster {V : Type*} (adj : V → Finset V) (S : Finset V) : Prop :=
  S.Nonempty ∧
  ∀ u ∈ S, ∀ v ∈ S,
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ adj a) u v

/-- Finite graph ball of radius `k` centered at `v₀` under neighbor map `adj`. -/
def graphBall {V : Type*} [DecidableEq V] (adj : V → Finset V) (v₀ : V) : ℕ → Finset V
  | 0 => {v₀}
  | k + 1 => graphBall adj v₀ k ∪ (graphBall adj v₀ k).biUnion adj

lemma mem_graphBall_zero {V : Type*} [DecidableEq V] (adj : V → Finset V) (v₀ : V) :
    v₀ ∈ graphBall adj v₀ 0 :=
  Finset.mem_singleton_self v₀

lemma graphBall_subset_succ {V : Type*} [DecidableEq V] (adj : V → Finset V) (v₀ : V) (k : ℕ) :
    graphBall adj v₀ k ⊆ graphBall adj v₀ (k + 1) :=
  Finset.subset_union_left

lemma mem_graphBall_succ_of_adj {V : Type*} [DecidableEq V] (adj : V → Finset V) (v₀ : V)
    {k : ℕ} {u v : V} (hu : u ∈ graphBall adj v₀ k) (huv : v ∈ adj u) :
    v ∈ graphBall adj v₀ (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, huv⟩)

/-- Any finite path starting inside a predicate `P` and ending outside `P` must cross a single
    edge from inside `P` to outside `P`. -/
lemma reflTransGen_exists_boundary_step {V : Type*} {R : V → V → Prop} {P : V → Prop}
    {u v : V} (h : Relation.ReflTransGen R u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b, P a ∧ ¬ P b ∧ R a b := by
  induction h with
  | refl => exact absurd hu hv
  | tail hab hbc ih =>
    rename_i b c
    by_cases hb : P b
    · exact ⟨b, c, hb, hv, hbc⟩
    · exact ih hb

/-- Every connected cluster `S` containing `v₀` lies inside `graphBall adj v₀ S.card`. -/
lemma subset_graphBall_of_connected {V : Type*} [DecidableEq V] {adj : V → Finset V}
    {v₀ : V} {S : Finset V} (hconn : IsConnectedCluster adj S) (hv₀ : v₀ ∈ S) :
    S ⊆ graphBall adj v₀ S.card := by
  have hstep : ∀ k : ℕ, S ⊆ graphBall adj v₀ k ∨ k + 1 ≤ (S ∩ graphBall adj v₀ k).card := by
    intro k
    induction k with
    | zero =>
      right
      have hmem : v₀ ∈ S ∩ graphBall adj v₀ 0 :=
        Finset.mem_inter.mpr ⟨hv₀, mem_graphBall_zero adj v₀⟩
      exact Finset.card_pos.mpr ⟨v₀, hmem⟩
    | succ k ih =>
      rcases ih with hsub | hcard
      · exact Or.inl (hsub.trans (graphBall_subset_succ adj v₀ k))
      · by_cases hsub' : S ⊆ graphBall adj v₀ k
        · exact Or.inl (hsub'.trans (graphBall_subset_succ adj v₀ k))
        · right
          obtain ⟨w, hwS, hwB⟩ := Finset.not_subset.mp hsub'
          have hpath := hconn.2 v₀ hv₀ w hwS
          have hv₀B : v₀ ∈ graphBall adj v₀ k := by
            clear hcard hsub' hwS hwB hpath
            induction k with
            | zero => exact mem_graphBall_zero adj v₀
            | succ m ihm => exact graphBall_subset_succ adj v₀ m ihm
          obtain ⟨a, b, haB, hbB, ⟨_, hbS, hab⟩⟩ :=
            reflTransGen_exists_boundary_step (P := fun x => x ∈ graphBall adj v₀ k)
              hpath hv₀B hwB
          have hsub_inter : S ∩ graphBall adj v₀ k ⊂ S ∩ graphBall adj v₀ (k + 1) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨b, Finset.mem_inter.mpr ⟨hbS, mem_graphBall_succ_of_adj adj v₀ haB hab⟩,
                fun h => hbB (Finset.mem_inter.mp h).2⟩
            · exact Finset.inter_subset_inter_left (graphBall_subset_succ adj v₀ k)
          have hlt := Finset.card_lt_card hsub_inter
          omega
  rcases hstep S.card with hsub | hcard
  · exact hsub
  · have hle : (S ∩ graphBall adj v₀ S.card).card ≤ S.card :=
      Finset.card_le_card Finset.inter_subset_left
    omega

/-- The finite set of all connected clusters (rooted lattice animals) of size `n`
    containing root vertex `v₀`. -/
def rootedAnimals {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (v₀ : V) (n : ℕ) : Finset (Finset V) :=
  letI := Classical.decPred (fun S : Finset V => v₀ ∈ S ∧ IsConnectedCluster adj S)
  ((graphBall adj v₀ n).powersetCard n).filter (fun S => v₀ ∈ S ∧ IsConnectedCluster adj S)

/-- Exact characterization of `rootedAnimals adj v₀ n`. -/
theorem mem_rootedAnimals {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (v₀ : V) (n : ℕ) (S : Finset V) :
    S ∈ rootedAnimals adj v₀ n ↔ IsConnectedCluster adj S ∧ v₀ ∈ S ∧ S.card = n := by
  unfold rootedAnimals
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, hv₀, hconn⟩
    exact ⟨hconn, hv₀, hcard⟩
  · rintro ⟨hconn, hv₀, hcard⟩
    refine ⟨⟨?_, hcard⟩, hv₀, hconn⟩
    rw [← hcard]
    exact subset_graphBall_of_connected hconn hv₀

/-! ### Spanning Trees & Deterministic DFS Euler-Tour Stack Machine -/

universe u

mutual
  /-- Ordered rooted tree on vertex type `V`. -/
  inductive RootedTree (V : Type u) where
    | node (root : V) (children : RootedForest V) : RootedTree V

  /-- Ordered forest of sibling `RootedTree`s. -/
  inductive RootedForest (V : Type u) where
    | nil : RootedForest V
    | cons (head : RootedTree V) (tail : RootedForest V) : RootedForest V
end

def RootedTree.root {V : Type*} : RootedTree V → V
  | .node r _ => r

mutual
  def RootedTree.size {V : Type*} : RootedTree V → ℕ
    | .node _ f => 1 + f.size

  def RootedForest.size {V : Type*} : RootedForest V → ℕ
    | .nil => 0
    | .cons t f => t.size + f.size
end

lemma RootedTree.size_pos {V : Type*} (t : RootedTree V) : 1 ≤ t.size := by
  cases t
  simp [RootedTree.size]

mutual
  def RootedTree.verts {V : Type*} [DecidableEq V] : RootedTree V → Finset V
    | .node r f => insert r f.verts

  def RootedForest.verts {V : Type*} [DecidableEq V] : RootedForest V → Finset V
    | .nil => ∅
    | .cons t f => t.verts ∪ f.verts
end

lemma RootedTree.root_mem_verts {V : Type*} [DecidableEq V] (t : RootedTree V) :
    t.root ∈ t.verts := by
  cases t
  simp [RootedTree.root, RootedTree.verts]

mutual
  /-- Every parent-to-child edge of `t` is an edge of `adj`. -/
  def RootedTree.IsValid {V : Type*} (adj : V → Finset V) : RootedTree V → Prop
    | .node r f => f.IsValidUnder adj r

  /-- Every tree in forest `f` is valid and has its root in `adj parent`. -/
  def RootedForest.IsValidUnder {V : Type*} (adj : V → Finset V) (parent : V) :
      RootedForest V → Prop
    | .nil => True
    | .cons t f => t.root ∈ adj parent ∧ t.IsValid adj ∧ f.IsValidUnder adj parent
end

mutual
  /-- Attach leaf `node x nil` as a child of the first occurrence of `u` in `t`. -/
  def RootedTree.attach {V : Type*} [DecidableEq V] (u x : V) :
      RootedTree V → Bool × RootedTree V
    | .node r f =>
        if r = u then
          (true, .node r (.cons (.node x .nil) f))
        else
          let res := f.attach u x
          (res.1, .node r res.2)

  /-- Attach leaf `node x nil` inside the first tree in forest `f` containing `u`. -/
  def RootedForest.attach {V : Type*} [DecidableEq V] (u x : V) :
      RootedForest V → Bool × RootedForest V
    | .nil => (false, .nil)
    | .cons t f =>
        let res := t.attach u x
        if res.1 then
          (true, .cons res.2 f)
        else
          let res2 := f.attach u x
          (res2.1, .cons t res2.2)
end

/-- Combined specification for `RootedTree.attach` and `RootedForest.attach`. -/
private def AttachTreeSpec {V : Type*} [DecidableEq V] (adj : V → Finset V) (u x : V)
    (t : RootedTree V) : Prop :=
  (u ∈ t.verts →
    (t.attach u x).1 = true ∧
    (t.attach u x).2.root = t.root ∧
    (t.attach u x).2.verts = insert x t.verts ∧
    (t.attach u x).2.size = t.size + 1 ∧
    (t.IsValid adj → x ∈ adj u → (t.attach u x).2.IsValid adj)) ∧
  (u ∉ t.verts → (t.attach u x).1 = false)

private def AttachForestSpec {V : Type*} [DecidableEq V] (adj : V → Finset V) (u x : V)
    (f : RootedForest V) : Prop :=
  (u ∈ f.verts →
    (f.attach u x).1 = true ∧
    (f.attach u x).2.verts = insert x f.verts ∧
    (f.attach u x).2.size = f.size + 1 ∧
    (∀ parent, f.IsValidUnder adj parent → x ∈ adj u →
      (f.attach u x).2.IsValidUnder adj parent)) ∧
  (u ∉ f.verts → (f.attach u x).1 = false)

private lemma attach_spec_tree {V : Type*} [DecidableEq V] (adj : V → Finset V) (u x : V)
    (t : RootedTree V) : AttachTreeSpec adj u x t := by
  exact @RootedTree.rec V
    (motive_1 := AttachTreeSpec adj u x)
    (motive_2 := AttachForestSpec adj u x)
    (fun r f ihf => by
      constructor
      · intro hu
        by_cases hru : r = u
        · subst hru
          refine ⟨by simp [RootedTree.attach], by simp [RootedTree.attach, RootedTree.root],
            ?_, ?_, ?_⟩
          · ext v
            simp [RootedTree.attach, RootedTree.verts, RootedForest.verts]
            tauto
          · simp [RootedTree.attach, RootedTree.size, RootedForest.size]
            omega
          · intro hval hx
            simp only [RootedTree.IsValid] at hval
            simp only [RootedTree.attach, ↓reduceIte, RootedTree.IsValid,
              RootedForest.IsValidUnder, RootedTree.root]
            exact ⟨hx, trivial, hval⟩
        · have huf : u ∈ f.verts := by
            simp only [RootedTree.verts, Finset.mem_insert] at hu
            exact hu.resolve_left (Ne.symm hru)
          obtain ⟨hf1, hfv, hfs, hfval⟩ := ihf.1 huf
          refine ⟨by simp [RootedTree.attach, hru, hf1],
            by simp [RootedTree.attach, hru, RootedTree.root], ?_, ?_, ?_⟩
          · ext v
            simp [RootedTree.attach, hru, RootedTree.verts, hfv]
            tauto
          · simp [RootedTree.attach, hru, RootedTree.size, hfs]
            omega
          · intro hval hx
            simp only [RootedTree.IsValid] at hval
            simp only [RootedTree.attach, hru, ↓reduceIte, RootedTree.IsValid]
            exact hfval r hval hx
      · intro hu
        simp only [RootedTree.verts, Finset.mem_insert, not_or] at hu
        have hru : r ≠ u := Ne.symm hu.1
        simp [RootedTree.attach, hru, ihf.2 hu.2])
    (by
      constructor
      · intro hu; simp [RootedForest.verts] at hu
      · intro _; simp [RootedForest.attach])
    (fun t f iht ihf => by
      constructor
      · intro hu
        simp only [RootedForest.verts, Finset.mem_union] at hu
        by_cases hut : u ∈ t.verts
        · obtain ⟨ht1, htr, htv, hts, htval⟩ := iht.1 hut
          refine ⟨by simp [RootedForest.attach, ht1], ?_, ?_, ?_⟩
          · ext v
            simp [RootedForest.attach, ht1, RootedForest.verts, htv]
          · simp [RootedForest.attach, ht1, RootedForest.size, hts]
            omega
          · intro parent hpf hx
            simp only [RootedForest.IsValidUnder] at hpf
            rcases hpf with ⟨hroot, htV, hfV⟩
            simp only [RootedForest.attach, ht1, ↓reduceIte, RootedForest.IsValidUnder]
            exact ⟨htr.symm ▸ hroot, htval htV hx, hfV⟩
        · have huf : u ∈ f.verts := hu.resolve_left hut
          have ht0 : (t.attach u x).1 = false := iht.2 hut
          obtain ⟨hf1, hfv, hfs, hfval⟩ := ihf.1 huf
          refine ⟨by simp [RootedForest.attach, ht0, hf1], ?_, ?_, ?_⟩
          · ext v
            simp [RootedForest.attach, ht0, RootedForest.verts, hfv]
          · simp [RootedForest.attach, ht0, RootedForest.size, hfs]
            omega
          · intro parent hpf hx
            simp only [RootedForest.IsValidUnder] at hpf
            rcases hpf with ⟨hroot, htV, hfV⟩
            simp only [RootedForest.attach, ht0, Bool.false_eq_true, ↓reduceIte,
              RootedForest.IsValidUnder]
            exact ⟨hroot, htV, hfval parent hfV hx⟩
      · intro hu
        simp only [RootedForest.verts, Finset.mem_union, not_or] at hu
        simp [RootedForest.attach, iht.2 hu.1, ihf.2 hu.2])
    t

/-- Every connected cluster `S` containing `v₀` admits a valid rooted spanning tree
    `t` rooted at `v₀` with `t.verts = S` and `t.size = S.card`. -/
theorem exists_spanning_tree {V : Type*} [DecidableEq V] {adj : V → Finset V}
    {v₀ : V} {S : Finset V} (hconn : IsConnectedCluster adj S) (hv₀ : v₀ ∈ S) :
    ∃ t : RootedTree V, t.root = v₀ ∧ t.IsValid adj ∧ t.verts = S ∧ t.size = S.card := by
  have hgrow : ∀ k : ℕ, ∀ t : RootedTree V,
      t.root = v₀ → t.IsValid adj → t.verts ⊆ S → t.size = t.verts.card →
      S.card - t.verts.card = k →
      ∃ T : RootedTree V, T.root = v₀ ∧ T.IsValid adj ∧ T.verts = S ∧ T.size = S.card := by
    intro k
    induction k with
    | zero =>
      intro t hroot hval hsub hsize hdiff
      have hcard_eq : t.verts.card = S.card := by
        have hle := Finset.card_le_card hsub
        omega
      have hverts_eq : t.verts = S := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      exact ⟨t, hroot, hval, hverts_eq, hsize.trans hcard_eq⟩
    | succ k ih =>
      intro t hroot hval hsub hsize hdiff
      have hlt : t.verts.card < S.card := by omega
      have hnot_sub : ¬ (S ⊆ t.verts) := by
        intro h
        have := Finset.card_le_card h
        omega
      obtain ⟨w, hwS, hwt⟩ := Finset.not_subset.mp hnot_sub
      have hv₀_mem : v₀ ∈ t.verts := hroot ▸ t.root_mem_verts
      obtain ⟨u, x, hu_in, hx_not, ⟨_, hxS, hux⟩⟩ :=
        reflTransGen_exists_boundary_step (P := fun z => z ∈ t.verts)
          (hconn.2 v₀ hv₀ w hwS) hv₀_mem hwt
      obtain ⟨_, ht_root, ht_verts, ht_size, ht_val⟩ :=
        (attach_spec_tree adj u x t).1 hu_in
      let t' := (t.attach u x).2
      apply ih t'
      · exact ht_root.trans hroot
      · exact ht_val hval hux
      · rw [ht_verts]
        exact Finset.insert_subset hxS hsub
      · rw [ht_size, ht_verts, Finset.card_insert_of_notMem hx_not, hsize]
      · rw [ht_verts, Finset.card_insert_of_notMem hx_not]
        omega
  let t₀ : RootedTree V := .node v₀ .nil
  apply hgrow (S.card - 1) t₀ rfl (by simp [t₀, RootedTree.IsValid, RootedForest.IsValidUnder])
  · simp [t₀, RootedTree.verts, RootedForest.verts, hv₀]
  · simp [t₀, RootedTree.size, RootedForest.size, RootedTree.verts, RootedForest.verts]
  · simp [t₀, RootedTree.verts, RootedForest.verts]

/-- Neighbor indexing map `Fin Δ → Option V` covering every neighbor in `adj v`. -/
def nbrOf {V : Type*} (Δ : ℕ) (adj : V → Finset V)
    (v : V) (i : Fin Δ) : Option V :=
  if h : i.val < (adj v).card then
    some (((adj v).equivFin.symm ⟨i.val, h⟩).1)
  else
    none

lemma exists_nbrOf {V : Type*} {Δ : ℕ} (adj : V → Finset V) (hdeg : ∀ v, (adj v).card ≤ Δ)
    {v u : V} (hu : u ∈ adj v) :
    ∃ i : Fin Δ, nbrOf Δ adj v i = some u := by
  let j : Fin (adj v).card := (adj v).equivFin ⟨u, hu⟩
  refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (hdeg v)⟩, ?_⟩
  simp [nbrOf, j.isLt, j]

/-- Deterministic DFS Euler-tour stack machine decoding a step bitmask `dirs : List Bool`
    (`true` = step forward along neighbor index, `false` = backtrack to parent on stack)
    and neighbor choices `choices : List (Fin Δ)` into the set of visited vertices. -/
def runWalk {V : Type*} [DecidableEq V] {Δ : ℕ}
    (nbr : V → Fin Δ → Option V) :
    List Bool → List (Fin Δ) → V → List V → Finset V →
      (List (Fin Δ) × V × List V × Finset V)
  | [], choices, cur, stk, vis => (choices, cur, stk, vis)
  | true :: _, [], cur, stk, vis => ([], cur, stk, vis)
  | true :: dirs, i :: choices, cur, stk, vis =>
      match nbr cur i with
      | some next => runWalk nbr dirs choices next (cur :: stk) (insert next vis)
      | none      => runWalk nbr dirs choices cur (cur :: stk) vis
  | false :: _, choices, cur, [], vis => (choices, cur, [], vis)
  | false :: dirs, choices, _cur, parent :: stk, vis =>
      runWalk nbr dirs choices parent stk vis

private def TreeWalkSpec {V : Type*} [DecidableEq V] {Δ : ℕ}
    (adj : V → Finset V) (nbr : V → Fin Δ → Option V) (t : RootedTree V) : Prop :=
  t.IsValid adj →
    ∃ (dirs : List Bool) (choices : List (Fin Δ)),
      dirs.length = 2 * (t.size - 1) ∧
      choices.length = t.size - 1 ∧
      ∀ (dr : List Bool) (cr : List (Fin Δ)) (stk : List V) (vis : Finset V),
        runWalk nbr (dirs ++ dr) (choices ++ cr) t.root stk (insert t.root vis) =
          runWalk nbr dr cr t.root stk (t.verts ∪ vis)

private def ForestWalkSpec {V : Type*} [DecidableEq V] {Δ : ℕ}
    (adj : V → Finset V) (nbr : V → Fin Δ → Option V) (f : RootedForest V) : Prop :=
  ∀ r : V, f.IsValidUnder adj r →
    ∃ (dirs : List Bool) (choices : List (Fin Δ)),
      dirs.length = 2 * f.size ∧
      choices.length = f.size ∧
      ∀ (dr : List Bool) (cr : List (Fin Δ)) (stk : List V) (vis : Finset V),
        runWalk nbr (dirs ++ dr) (choices ++ cr) r stk vis =
          runWalk nbr dr cr r stk (f.verts ∪ vis)

/-- Every valid rooted spanning tree admits an Euler-tour encoding `(dirs, choices)` of exact
    lengths `(2 * (t.size - 1), t.size - 1)` executed compositionally by `runWalk`. -/
lemma exists_tree_euler_walk {V : Type*} [DecidableEq V] {Δ : ℕ}
    (adj : V → Finset V) (hdeg : ∀ v, (adj v).card ≤ Δ) (t : RootedTree V) :
    TreeWalkSpec adj (nbrOf Δ adj) t := by
  exact @RootedTree.rec V
    (motive_1 := TreeWalkSpec adj (nbrOf Δ adj))
    (motive_2 := ForestWalkSpec adj (nbrOf Δ adj))
    (fun r f ihf hval => by
      simp only [RootedTree.IsValid] at hval
      obtain ⟨dirs, choices, hd, hc, hrun⟩ := ihf r hval
      refine ⟨dirs, choices, ?_, ?_, ?_⟩
      · simp [RootedTree.size, hd]
      · simp [RootedTree.size, hc]
      · intro dr cr stk vis
        simp only [RootedTree.root]
        rw [hrun dr cr stk (insert r vis)]
        congr 1
        ext v
        simp [RootedTree.verts])
    (fun r _ => ⟨[], [], rfl, rfl, fun dr cr stk vis => by simp [RootedForest.verts]⟩)
    (fun t f iht ihf r hval => by
      simp only [RootedForest.IsValidUnder] at hval
      rcases hval with ⟨hroot, htV, hfV⟩
      obtain ⟨i, hi⟩ := exists_nbrOf adj hdeg hroot
      obtain ⟨dt, ct, hdt, hct, hrunt⟩ := iht htV
      obtain ⟨df, cf, hdf, hcf, hrunf⟩ := ihf r hfV
      refine ⟨true :: dt ++ false :: df, i :: ct ++ cf, ?_, ?_, ?_⟩
      · have hpos := t.size_pos
        simp [RootedForest.size, hdt, hdf]
        omega
      · have hpos := t.size_pos
        simp [RootedForest.size, hct, hcf]
        omega
      · intro dr cr stk vis
        have h1 : (true :: dt ++ false :: df) ++ dr = true :: (dt ++ (false :: (df ++ dr))) := by
          simp [List.append_assoc]
        have h2 : (i :: ct ++ cf) ++ cr = i :: (ct ++ (cf ++ cr)) := by
          simp [List.append_assoc]
        rw [h1, h2]
        simp only [runWalk, hi]
        rw [hrunt (false :: (df ++ dr)) (cf ++ cr) (r :: stk) vis]
        simp only [runWalk]
        rw [hrunf dr cr stk (t.verts ∪ vis)]
        congr 1
        ext v
        simp [RootedForest.verts]
        tauto)
    t

/-- Decoder from fixed-length Euler-tour codes `(Fin (2 * (n - 1)) → Bool) × (Fin (n - 1) → Fin Δ)`
    to visited vertex sets. -/
def decodeAnimal {V : Type*} [DecidableEq V] (Δ : ℕ)
    (adj : V → Finset V) (v₀ : V) (n : ℕ)
    (c : (Fin (2 * (n - 1)) → Bool) × (Fin (n - 1) → Fin Δ)) : Finset V :=
  (runWalk (nbrOf Δ adj) (List.ofFn c.1) (List.ofFn c.2) v₀ [] {v₀}).2.2.2

/-- **Klarner–Ruelle Exponential Bound on Rooted Lattice Animals**:
    For any vertex type `V`, neighbor map `adj : V → Finset V` of maximum degree `≤ Δ`,
    root `v₀ : V`, and size `n : ℕ`, the number of connected clusters of size `n` containing
    `v₀` is at most `(4 * Δ) ^ (n - 1)`. -/
theorem rootedAnimals_card_le_pred {V : Type*} [DecidableEq V] {Δ : ℕ}
    (adj : V → Finset V) (hdeg : ∀ v, (adj v).card ≤ Δ) (v₀ : V) (n : ℕ) :
    (rootedAnimals adj v₀ n).card ≤ (4 * Δ) ^ (n - 1) := by
  have hsub : rootedAnimals adj v₀ n ⊆ Finset.univ.image (decodeAnimal Δ adj v₀ n) := by
    intro S hS
    obtain ⟨hconn, hv₀, hcard⟩ := (mem_rootedAnimals adj v₀ n S).mp hS
    obtain ⟨t, ht_root, ht_val, ht_verts, ht_size⟩ := exists_spanning_tree hconn hv₀
    obtain ⟨dirs, choices, hdirs, hchoices, hrun⟩ := exists_tree_euler_walk adj hdeg t ht_val
    have hdirs' : dirs.length = 2 * (n - 1) := by rw [hdirs, ht_size, hcard]
    have hchoices' : choices.length = n - 1 := by rw [hchoices, ht_size, hcard]
    let f₁ : Fin (2 * (n - 1)) → Bool := fun k => dirs[k.val]'(by omega)
    let f₂ : Fin (n - 1) → Fin Δ := fun k => choices[k.val]'(by omega)
    have hf₁ : List.ofFn f₁ = dirs := by
      apply List.ext_getElem
      · simp [hdirs']
      · intro i hi₁ hi₂
        simp [f₁]
    have hf₂ : List.ofFn f₂ = choices := by
      apply List.ext_getElem
      · simp [hchoices']
      · intro i hi₁ hi₂
        simp [f₂]
    refine Finset.mem_image.mpr ⟨(f₁, f₂), Finset.mem_univ _, ?_⟩
    unfold decodeAnimal
    rw [hf₁, hf₂]
    have hrun0 := hrun [] [] [] {v₀}
    simp only [List.append_nil, ht_root, Finset.insert_eq_of_mem (Finset.mem_singleton_self v₀),
      ht_verts] at hrun0
    rw [hrun0]
    simp only [runWalk]
    exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hv₀)
  calc
    (rootedAnimals adj v₀ n).card
        ≤ (Finset.univ.image (decodeAnimal Δ adj v₀ n)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ :
          Finset ((Fin (2 * (n - 1)) → Bool) × (Fin (n - 1) → Fin Δ))).card :=
        Finset.card_image_le
    _ = Fintype.card ((Fin (2 * (n - 1)) → Bool) × (Fin (n - 1) → Fin Δ)) := Finset.card_univ
    _ = 2 ^ (2 * (n - 1)) * Δ ^ (n - 1) := by
        simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
    _ = (4 * Δ) ^ (n - 1) := by
        rw [pow_mul, mul_pow]
        norm_num

/-- Corollary for `1 ≤ Δ`: `(rootedAnimals adj v₀ n).card ≤ (4 * Δ) ^ n`. -/
theorem rootedAnimals_card_le {V : Type*} [DecidableEq V] {Δ : ℕ}
    (adj : V → Finset V) (hdeg : ∀ v, (adj v).card ≤ Δ) (hΔ : 1 ≤ Δ) (v₀ : V) (n : ℕ) :
    (rootedAnimals adj v₀ n).card ≤ (4 * Δ) ^ n :=
  (rootedAnimals_card_le_pred adj hdeg v₀ n).trans
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1))


/-! ## 3. Direct 4D Ordered-Plaquette Lattice-Animal Bound (`Δ = 20`, `c = 80`) -/

/-- The canonical type of positively ordered elementary plaquettes `(x, μ, ν)` (`μ < ν`) in `ℤ⁴`. -/
abbrev OrderedPlaquette := { p : Plaquette // IsOrderedPlaquette p }

/-- Symmetric neighbor map on `OrderedPlaquette`: two ordered plaquettes are adjacent
    iff they are distinct and share at least one boundary link. -/
def orderedPlaquetteAdj (p : OrderedPlaquette) : Finset OrderedPlaquette :=
  (adjacentOrderedPlaquettes p.1).attach.map
    ⟨fun ⟨q, hq⟩ => ⟨q, ((mem_adjacentOrderedPlaquettes p.1 q).mp hq).2.1⟩,
     fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

theorem mem_orderedPlaquetteAdj (p q : OrderedPlaquette) :
    q ∈ orderedPlaquetteAdj p ↔
      q ≠ p ∧ (plaquetteBoundaryLinks p.1 ∩ plaquetteBoundaryLinks q.1).Nonempty := by
  unfold orderedPlaquetteAdj
  simp only [Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨r, hr⟩, hreq⟩
    have hr' := (mem_adjacentOrderedPlaquettes p.1 r).mp hr
    have hq1 : q.1 = r := congrArg Subtype.val hreq.symm
    refine ⟨?_, ?_⟩
    · intro hqp
      exact hr'.1 (hq1.symm.trans (congrArg Subtype.val hqp))
    · rw [hq1]
      exact hr'.2.2
  · rintro ⟨hne, hinter⟩
    have hne1 : q.1 ≠ p.1 := fun h => hne (Subtype.ext h)
    have hmem : q.1 ∈ adjacentOrderedPlaquettes p.1 :=
      (mem_adjacentOrderedPlaquettes p.1 q.1).mpr ⟨hne1, q.2, hinter⟩
    exact ⟨⟨q.1, hmem⟩, rfl⟩

theorem orderedPlaquetteAdj_symm (p q : OrderedPlaquette) :
    p ∈ orderedPlaquetteAdj q → q ∈ orderedPlaquetteAdj p := by
  rw [mem_orderedPlaquetteAdj, mem_orderedPlaquetteAdj]
  rintro ⟨hne, hinter⟩
  exact ⟨hne.symm, by rwa [Finset.inter_comm]⟩

theorem orderedPlaquetteAdj_card (p : OrderedPlaquette) :
    (orderedPlaquetteAdj p).card = 20 := by
  unfold orderedPlaquetteAdj
  rw [Finset.card_map, Finset.card_attach, adjacentOrderedPlaquettes_card p.1 p.2]

/-- Direct 4D specialization: for every root ordered plaquette `p₀` and cluster size `n`,
    the number of connected 4D plaquette clusters of size `n` containing `p₀` is at most
    `80 ^ (n - 1)` (and hence `≤ 80 ^ n`). -/
theorem orderedPlaquette_animals_card_le (p₀ : OrderedPlaquette) (n : ℕ) :
    (rootedAnimals orderedPlaquetteAdj p₀ n).card ≤ 80 ^ (n - 1) ∧
    (rootedAnimals orderedPlaquetteAdj p₀ n).card ≤ 80 ^ n := by
  have hdeg : ∀ p : OrderedPlaquette, (orderedPlaquetteAdj p).card ≤ 20 :=
    fun p => le_of_eq (orderedPlaquetteAdj_card p)
  exact ⟨rootedAnimals_card_le_pred orderedPlaquetteAdj hdeg p₀ n,
         rootedAnimals_card_le orderedPlaquetteAdj hdeg (by omega) p₀ n⟩

/-- **Gap `YM-A02` (`Stmt_LatticeAnimalCountBound`)**:
    Constructive Klarner–Ruelle rooted lattice-animal count bound and its direct 4D
    Yang–Mills plaquette specialization:
    (1) For any type `V : Type` with `[DecidableEq V]`, any symmetric neighbor map
        `adj : V → Finset V` of degree bounded by `Δ` (`1 ≤ Δ`), any root `v₀ : V`, and
        any cluster size `n : ℕ`:
        (a) `S ∈ rootedAnimals adj v₀ n ↔ IsConnectedCluster adj S ∧ v₀ ∈ S ∧ S.card = n`,
        (b) `(rootedAnimals adj v₀ n).card ≤ (4 * Δ) ^ (n - 1)` and `≤ (4 * Δ) ^ n`.
    (2) Specializing to 4D positively ordered plaquettes (`orderedPlaquetteAdj`, `Δ = 20`):
        for every `p₀ : OrderedPlaquette` and `n : ℕ`,
        `(rootedAnimals orderedPlaquetteAdj p₀ n).card ≤ 80 ^ (n - 1)` and `≤ 80 ^ n`. -/
def Stmt_LatticeAnimalCountBound : Prop :=
  (∀ (V : Type) [DecidableEq V] (adj : V → Finset V) (Δ : ℕ),
    1 ≤ Δ →
    (∀ u v : V, u ∈ adj v → v ∈ adj u) →
    (∀ v : V, (adj v).card ≤ Δ) →
    ∀ (v₀ : V) (n : ℕ),
      (∀ S : Finset V,
        S ∈ rootedAnimals adj v₀ n ↔ IsConnectedCluster adj S ∧ v₀ ∈ S ∧ S.card = n) ∧
      (rootedAnimals adj v₀ n).card ≤ (4 * Δ) ^ (n - 1) ∧
      (rootedAnimals adj v₀ n).card ≤ (4 * Δ) ^ n) ∧
  (∀ (p₀ : OrderedPlaquette) (n : ℕ),
    (rootedAnimals orderedPlaquetteAdj p₀ n).card ≤ 80 ^ (n - 1) ∧
    (rootedAnimals orderedPlaquetteAdj p₀ n).card ≤ 80 ^ n)

theorem lattice_animal_count_bound : Stmt_LatticeAnimalCountBound :=
  ⟨fun _ _ adj _ hΔ _ hdeg v₀ n =>
     ⟨mem_rootedAnimals adj v₀ n,
      rootedAnimals_card_le_pred adj hdeg v₀ n,
      rootedAnimals_card_le adj hdeg hΔ v₀ n⟩,
   orderedPlaquette_animals_card_le⟩

end YangMillsMassGap.Research.LatticeAnimals
