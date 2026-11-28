import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LatticeAnimals
import YangMillsMassGap.Research.CharacterExpansion

/-!
# Gruber–Kunz / Kotecký–Preiss Polymer Cluster Expansion Engine

This module formalizes the finite-induction Gruber–Kunz / Kotecký–Preiss polymer cluster
expansion engine and its 4D `SU(N)` lattice Yang–Mills specialization, directly powering
the strong-coupling mass gap (`YM-S02`) and Wilson loop area law (`YM-S03`):

1. **Gap `YM-KP01` (`Stmt_KoteckyPreissRatioBound`)**:
   - Finite polymer partition function `polymerZ Pol supp z B` over compatible (pairwise
     disjoint-support) polymer families avoiding a forbidden set `B : Finset L`.
   - Exact single-vertex pinning recursion `polymerZ_pin_vertex`.
   - Elementary strong-induction proof of the Gruber–Kunz / Kotecký–Preiss ratio theorem:
     under `∀ l, ∑_{γ ∋ l} ‖z γ‖ exp(a |supp γ|) ≤ exp a - 1` (`a > 0`), for every
     `B D : Finset L`, `polymerZ Pol supp z B ≠ 0` and
     `‖polymerZ Pol supp z (B ∪ D) / polymerZ Pol supp z B‖ ≤ exp (a * D.card)`.
   - Reusable multi-link Haar factorization lemmas `integral_mul_of_disjoint_link_support`
     and `integral_finset_prod_of_pairwise_disjoint_support` on `(FiniteBoxConfig N Λ, μ_Haar^⊗)`.

2. **Gap `YM-KP02` (`Stmt_4DPlaquettePolymerConvergence`)**:
   - Concrete 4D ordered-plaquette polymers `boxPolymers Λ` on any `SymmetricBox Λ`, with
     boundary-link support `polymerLinks γ` satisfying `1 ≤ (polymerLinks γ).card ≤ 4 * γ.card`.
   - Exact 4D Kotecký–Preiss convergence bound (uniform over all `SymmetricBox Λ` and `N ≥ 2`)
     using the `YM-A01` link coordination `6` and `YM-A02` Klarner–Ruelle entropy `80^(k-1)`,
     both for general activity bounds `‖z γ‖ ≤ r ^ γ.card` (including `C * β`) and explicitly
     for `a = 1 / 4`, `β_KP = 1 / 4000`, `‖z γ‖ ≤ (2 * β) ^ γ.card`.
   - Exact connected-component bijection between plaquette subsets `S ⊆ boxOrderedPlaquettes Λ`
     and compatible polymer families, yielding the exact Mayer-to-polymer partition function
     identity `(boxWilsonPartitionFn (sunHaarMeasure N) β Λ : ℂ) = polymerZ ... ∅` and the
     uniform partition-function ratio bound `‖polymerZ ... D / Z_{Λ, β}‖ ≤ exp (a * D.card)`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory
  YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.LatticeAnimals
  YangMillsMassGap.Research.CharacterExpansion

namespace YangMillsMassGap.Research.PolymerCluster

/-! ## 1. Abstract Polymer Gas & Gruber–Kunz / Kotecký–Preiss Ratio Theorem (`YM-KP01`) -/

/-- The finite set of compatible polymer families drawn from `Pol` whose supports avoid
    the forbidden vertex/link set `B` and are pairwise disjoint. -/
def compatibleFamilies {Γ L : Type*} [DecidableEq Γ] [DecidableEq L]
    (Pol : Finset Γ) (supp : Γ → Finset L) (B : Finset L) : Finset (Finset Γ) :=
  letI := Classical.decPred (fun F : Finset Γ =>
    (∀ γ ∈ F, Disjoint (supp γ) B) ∧
    (F : Set Γ).Pairwise (fun γ₁ γ₂ => Disjoint (supp γ₁) (supp γ₂)))
  Pol.powerset.filter (fun F =>
    (∀ γ ∈ F, Disjoint (supp γ) B) ∧
    (F : Set Γ).Pairwise (fun γ₁ γ₂ => Disjoint (supp γ₁) (supp γ₂)))

/-- Membership characterization for `compatibleFamilies`. -/
lemma mem_compatibleFamilies {Γ L : Type*} [DecidableEq Γ] [DecidableEq L]
    {Pol : Finset Γ} {supp : Γ → Finset L} {B : Finset L} {F : Finset Γ} :
    F ∈ compatibleFamilies Pol supp B ↔
      F ⊆ Pol ∧
      (∀ γ ∈ F, Disjoint (supp γ) B) ∧
      (F : Set Γ).Pairwise (fun γ₁ γ₂ => Disjoint (supp γ₁) (supp γ₂)) := by
  unfold compatibleFamilies
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- Restricted polymer partition function avoiding the forbidden set `B : Finset L`. -/
def polymerZ {Γ L : Type*} [DecidableEq Γ] [DecidableEq L]
    (Pol : Finset Γ) (supp : Γ → Finset L) (z : Γ → ℂ) (B : Finset L) : ℂ :=
  ∑ F ∈ compatibleFamilies Pol supp B, ∏ γ ∈ F, z γ

/-- Available polymers in `Pol` whose support is disjoint from `B`. -/
def availablePolymers {Γ L : Type*} [DecidableEq L]
    (Pol : Finset Γ) (supp : Γ → Finset L) (B : Finset L) : Finset Γ :=
  Pol.filter (fun γ => Disjoint (supp γ) B)

lemma empty_mem_compatibleFamilies {Γ L : Type*} [DecidableEq Γ] [DecidableEq L]
    (Pol : Finset Γ) (supp : Γ → Finset L) (B : Finset L) :
    (∅ : Finset Γ) ∈ compatibleFamilies Pol supp B := by
  rw [mem_compatibleFamilies]
  exact ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩

/-- If no polymer in `Pol` is disjoint from `B`, the only compatible family is `∅`
    and `polymerZ Pol supp z B = 1`. -/
lemma polymerZ_eq_one_of_available_empty {Γ L : Type*} [DecidableEq Γ] [DecidableEq L]
    (Pol : Finset Γ) (supp : Γ → Finset L) (z : Γ → ℂ) (B : Finset L)
    (hempty : availablePolymers Pol supp B = ∅) :
    polymerZ Pol supp z B = 1 := by
  have hfam : compatibleFamilies Pol supp B = {∅} := by
    ext F
    rw [Finset.mem_singleton]
    constructor
    · intro hF
      rw [mem_compatibleFamilies] at hF
      refine Finset.eq_empty_of_forall_notMem fun γ hγ => ?_
      have hmem : γ ∈ availablePolymers Pol supp B :=
        Finset.mem_filter.mpr ⟨hF.1 hγ, hF.2.1 γ hγ⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty γ hmem
    · rintro rfl
      exact empty_mem_compatibleFamilies Pol supp B
  unfold polymerZ
  rw [hfam, Finset.sum_singleton, Finset.prod_empty]

/-- **Single-Vertex Pinning Recursion**:
    For any forbidden set `B : Finset L` and vertex/link `l : L`, every compatible polymer
    family avoiding `B` contains at most one polymer covering `l`, yielding the exact
    Gruber–Kunz / Kotecký–Preiss recursion. -/
theorem polymerZ_pin_vertex {Γ L : Type*} [DecidableEq Γ] [DecidableEq L]
    (Pol : Finset Γ) (supp : Γ → Finset L) (z : Γ → ℂ) (B : Finset L) (l : L) :
    polymerZ Pol supp z B =
      polymerZ Pol supp z (insert l B) +
      ∑ γ ∈ Pol.filter (fun γ => l ∈ supp γ ∧ Disjoint (supp γ) B),
        z γ * polymerZ Pol supp z (B ∪ supp γ) := by
  classical
  let P : Finset Γ → Prop := fun F => ∀ γ ∈ F, l ∉ supp γ
  unfold polymerZ
  rw [← Finset.sum_filter_add_sum_filter_not (compatibleFamilies Pol supp B) P]
  congr 1
  · -- First part: families avoiding `l` are exactly `compatibleFamilies Pol supp (insert l B)`.
    have hC0 : (compatibleFamilies Pol supp B).filter P = compatibleFamilies Pol supp (insert l B) := by
      ext F
      simp only [Finset.mem_filter, mem_compatibleFamilies, P]
      constructor
      · rintro ⟨⟨hsub, hdisjB, hpair⟩, hnotl⟩
        refine ⟨hsub, fun γ hγ => ?_, hpair⟩
        exact Finset.disjoint_insert_right.mpr ⟨hnotl γ hγ, hdisjB γ hγ⟩
      · rintro ⟨hsub, hdisjIns, hpair⟩
        refine ⟨⟨hsub, fun γ hγ => (Finset.disjoint_insert_right.mp (hdisjIns γ hγ)).2, hpair⟩,
          fun γ hγ => (Finset.disjoint_insert_right.mp (hdisjIns γ hγ)).1⟩
    rw [hC0]
  · -- Second part: families containing a (necessarily unique) polymer `γ` covering `l`.
    let Poll : Finset Γ := Pol.filter (fun γ => l ∈ supp γ ∧ Disjoint (supp γ) B)
    have hnotmem : ∀ γ ∈ Poll, ∀ F' ∈ compatibleFamilies Pol supp (B ∪ supp γ), γ ∉ F' := by
      intro γ hγ F' hF' hγF'
      have hlγ : l ∈ supp γ := (Finset.mem_filter.mp hγ).2.1
      have hdisj : Disjoint (supp γ) (B ∪ supp γ) := (mem_compatibleFamilies.mp hF').2.1 γ hγF'
      have hdisj_self : Disjoint (supp γ) (supp γ) :=
        (Finset.disjoint_union_right.mp hdisj).2
      exact (Finset.disjoint_left.mp hdisj_self) hlγ hlγ
    have hC1 :
        (compatibleFamilies Pol supp B).filter (fun F => ¬ P F) =
          Poll.biUnion (fun γ => (compatibleFamilies Pol supp (B ∪ supp γ)).image (insert γ)) := by
      ext F
      simp only [Finset.mem_filter, mem_compatibleFamilies, Finset.mem_biUnion,
        Finset.mem_image, P, not_forall, not_not]
      constructor
      · rintro ⟨⟨hsub, hdisjB, hpair⟩, ⟨γ, hγF, hlγ⟩⟩
        have hγPoll : γ ∈ Poll := Finset.mem_filter.mpr ⟨hsub hγF, hlγ, hdisjB γ hγF⟩
        refine ⟨γ, hγPoll, F.erase γ, ?_, Finset.insert_erase hγF⟩
        refine ⟨(Finset.erase_subset γ F).trans hsub, fun δ hδ => ?_, ?_⟩
        · have hδne : δ ≠ γ := (Finset.mem_erase.mp hδ).1
          have hδF : δ ∈ F := (Finset.mem_erase.mp hδ).2
          exact Finset.disjoint_union_right.mpr
            ⟨hdisjB δ hδF, hpair hδF hγF hδne⟩
        · exact hpair.mono (Finset.coe_subset.mpr (Finset.erase_subset γ F))
      · rintro ⟨γ, hγPoll, F', ⟨hsub', hdisj', hpair'⟩, rfl⟩
        have hγmem := Finset.mem_filter.mp hγPoll
        refine ⟨⟨Finset.insert_subset hγmem.1 hsub', fun δ hδ => ?_, ?_⟩,
          ⟨γ, Finset.mem_insert_self γ F', hγmem.2.1⟩⟩
        · rcases Finset.mem_insert.mp hδ with rfl | hδ'
          · exact hγmem.2.2
          · exact (Finset.disjoint_union_right.mp (hdisj' δ hδ')).1
        · intro δ₁ hδ₁ δ₂ hδ₂ hne
          rw [Finset.mem_coe, Finset.mem_insert] at hδ₁ hδ₂
          rcases hδ₁ with rfl | hδ₁' <;> rcases hδ₂ with rfl | hδ₂'
          · exact (hne rfl).elim
          · exact (Finset.disjoint_union_right.mp (hdisj' δ₂ hδ₂')).2.symm
          · exact (Finset.disjoint_union_right.mp (hdisj' δ₁ hδ₁')).2
          · exact hpair' hδ₁' hδ₂' hne
    rw [hC1, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun F' hF' => ?_
        rw [Finset.prod_insert (hnotmem γ hγ F' hF')]
      · intro F₁ hF₁ F₂ hF₂ heq
        have h1 : γ ∉ F₁ := hnotmem γ hγ F₁ hF₁
        have h2 : γ ∉ F₂ := hnotmem γ hγ F₂ hF₂
        have herase := congrArg (fun S => S.erase γ) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using herase
    · intro γ₁ hγ₁ γ₂ hγ₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro F hF₁ hF₂
      rcases Finset.mem_image.mp hF₁ with ⟨F₁, hF₁', rfl⟩
      rcases Finset.mem_image.mp hF₂ with ⟨F₂, hF₂', heq⟩
      have hγ₂_in : γ₂ ∈ insert γ₁ F₁ := heq ▸ Finset.mem_insert_self γ₂ F₂
      rcases Finset.mem_insert.mp hγ₂_in with hEq | hγ₂_in_F₁
      · exact hne hEq.symm
      · have hdisj : Disjoint (supp γ₂) (B ∪ supp γ₁) :=
          (mem_compatibleFamilies.mp hF₁').2.1 γ₂ hγ₂_in_F₁
        have hdisj12 : Disjoint (supp γ₂) (supp γ₁) :=
          (Finset.disjoint_union_right.mp hdisj).2
        have hl₁ : l ∈ supp γ₁ := (Finset.mem_filter.mp hγ₁).2.1
        have hl₂ : l ∈ supp γ₂ := (Finset.mem_filter.mp hγ₂).2.1
        exact (Finset.disjoint_left.mp hdisj12) hl₂ hl₁

/-- If no available polymer in `Pol` disjoint from `B` contains `l`, then adding `l` to any
    forbidden superset `B ∪ D'` leaves `polymerZ` completely unchanged. -/
lemma polymerZ_insert_eq_of_no_available_containing {Γ L : Type*} [DecidableEq Γ] [DecidableEq L]
    (Pol : Finset Γ) (supp : Γ → Finset L) (z : Γ → ℂ)
    (B D' : Finset L) (l : L)
    (hnone : Pol.filter (fun γ => l ∈ supp γ ∧ Disjoint (supp γ) B) = ∅) :
    polymerZ Pol supp z (B ∪ insert l D') = polymerZ Pol supp z (B ∪ D') := by
  have hfam : compatibleFamilies Pol supp (B ∪ insert l D') = compatibleFamilies Pol supp (B ∪ D') := by
    ext F
    simp only [mem_compatibleFamilies]
    constructor
    · rintro ⟨hsub, hdisj, hpair⟩
      refine ⟨hsub, fun γ hγ => ?_, hpair⟩
      exact (hdisj γ hγ).mono_right (Finset.union_subset_union_right (Finset.subset_insert l D'))
    · rintro ⟨hsub, hdisj, hpair⟩
      refine ⟨hsub, fun γ hγ => ?_, hpair⟩
      have hB : Disjoint (supp γ) B := (Finset.disjoint_union_right.mp (hdisj γ hγ)).1
      have hD' : Disjoint (supp γ) D' := (Finset.disjoint_union_right.mp (hdisj γ hγ)).2
      have hnotl : l ∉ supp γ := by
        intro hl
        have hmem : γ ∈ Pol.filter (fun γ => l ∈ supp γ ∧ Disjoint (supp γ) B) :=
          Finset.mem_filter.mpr ⟨hsub hγ, hl, hB⟩
        rw [hnone] at hmem
        exact Finset.notMem_empty γ hmem
      exact Finset.disjoint_union_right.mpr ⟨hB, Finset.disjoint_insert_right.mpr ⟨hnotl, hD'⟩⟩
  unfold polymerZ
  rw [hfam]

/-- **Gruber–Kunz / Kotecký–Preiss Polymer Ratio Theorem** (universe-polymorphic version):
    Under the Kotecký–Preiss convergence criterion
    `∀ l : L, ∑_{γ ∈ Pol, l ∈ supp γ} ‖z γ‖ exp(a |supp γ|) ≤ exp a - 1` (`a > 0`),
    for EVERY pair of forbidden sets `B D : Finset L`:
    (1) `polymerZ Pol supp z B ≠ 0`, and
    (2) `‖polymerZ Pol supp z (B ∪ D) / polymerZ Pol supp z B‖ ≤ Real.exp (a * (D.card : ℝ))`. -/
theorem kotecky_preiss_ratio_bound {Γ L : Type*} [DecidableEq Γ] [DecidableEq L]
    (Pol : Finset Γ) (supp : Γ → Finset L)
    (hsupp : ∀ γ ∈ Pol, (supp γ).Nonempty)
    (z : Γ → ℂ) (a : ℝ) (ha : 0 < a)
    (hKP : ∀ l : L,
      ∑ γ ∈ Pol.filter (fun γ => l ∈ supp γ),
        ‖z γ‖ * Real.exp (a * ((supp γ).card : ℝ)) ≤ Real.exp a - 1) :
    ∀ (B D : Finset L),
      polymerZ Pol supp z B ≠ 0 ∧
      ‖polymerZ Pol supp z (B ∪ D) / polymerZ Pol supp z B‖ ≤
        Real.exp (a * (D.card : ℝ)) := by
  have hstrong :
      ∀ n : ℕ, ∀ B : Finset L, (availablePolymers Pol supp B).card ≤ n →
        polymerZ Pol supp z B ≠ 0 ∧
        ∀ D : Finset L,
          ‖polymerZ Pol supp z (B ∪ D) / polymerZ Pol supp z B‖ ≤
            Real.exp (a * (D.card : ℝ)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro B hcardB
      -- Base case: no polymers are available outside `B`.
      by_cases havail : availablePolymers Pol supp B = ∅
      · have hZB : polymerZ Pol supp z B = 1 :=
          polymerZ_eq_one_of_available_empty Pol supp z B havail
        refine ⟨by rw [hZB]; exact one_ne_zero, fun D => ?_⟩
        have havailD : availablePolymers Pol supp (B ∪ D) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun γ hγ => ?_
          have hmem : γ ∈ availablePolymers Pol supp B := by
            rw [availablePolymers, Finset.mem_filter] at hγ ⊢
            exact ⟨hγ.1, (Finset.disjoint_union_right.mp hγ.2).1⟩
          rw [havail] at hmem
          exact Finset.notMem_empty γ hmem
        rw [polymerZ_eq_one_of_available_empty Pol supp z (B ∪ D) havailD, hZB, div_one, norm_one]
        exact Real.one_le_exp (mul_nonneg ha.le (Nat.cast_nonneg _))
      · -- Helper: whenever some available polymer covers `l`, `insert l B` has strictly fewer
        -- available polymers, so the IH yields both `polymerZ B ≠ 0` and the single-vertex ratio.
        have hstep_l :
            ∀ l : L, (Pol.filter (fun γ => l ∈ supp γ ∧ Disjoint (supp γ) B)).Nonempty →
              polymerZ Pol supp z (insert l B) ≠ 0 ∧
              polymerZ Pol supp z B ≠ 0 ∧
              ‖polymerZ Pol supp z (insert l B) / polymerZ Pol supp z B‖ ≤ Real.exp a ∧
              (∀ D' : Finset L,
                ‖polymerZ Pol supp z ((insert l B) ∪ D') / polymerZ Pol supp z (insert l B)‖ ≤
                  Real.exp (a * (D'.card : ℝ))) := by
          intro l hPl_nonempty
          set Poll := Pol.filter (fun γ => l ∈ supp γ ∧ Disjoint (supp γ) B)
          have hlt : (availablePolymers Pol supp (insert l B)).card < n := by
            have hssub : availablePolymers Pol supp (insert l B) ⊂ availablePolymers Pol supp B := by
              rw [Finset.ssubset_iff_of_subset]
              · obtain ⟨γ₀, hγ₀⟩ := hPl_nonempty
                have hγ₀' := Finset.mem_filter.mp hγ₀
                refine ⟨γ₀, Finset.mem_filter.mpr ⟨hγ₀'.1, hγ₀'.2.2⟩, ?_⟩
                intro hmem
                have hdisj := (Finset.mem_filter.mp hmem).2
                exact (Finset.disjoint_insert_right.mp hdisj).1 hγ₀'.2.1
              · intro γ hγ
                rw [availablePolymers, Finset.mem_filter] at hγ ⊢
                exact ⟨hγ.1, (Finset.disjoint_insert_right.mp hγ.2).2⟩
            exact lt_of_lt_of_le (Finset.card_lt_card hssub) hcardB
          obtain ⟨hZl_ne, hZl_ratio⟩ := ih _ hlt (insert l B) le_rfl
          -- Divide the pinning recursion by `Z_l := polymerZ Pol supp z (insert l B)`.
          set Zl : ℂ := polymerZ Pol supp z (insert l B)
          have hpin := polymerZ_pin_vertex Pol supp z B l
          have hdiff :
              polymerZ Pol supp z B / Zl - 1 =
                ∑ γ ∈ Poll, z γ * (polymerZ Pol supp z (B ∪ supp γ) / Zl) := by
            have hdiv :
                polymerZ Pol supp z B / Zl =
                  1 + ∑ γ ∈ Poll, z γ * (polymerZ Pol supp z (B ∪ supp γ) / Zl) := by
              rw [hpin, add_div, div_self hZl_ne, Finset.sum_div]
              congr 1
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [mul_div_assoc]
            rw [hdiv]
            ring
          have hterm : ∀ γ ∈ Poll,
              ‖z γ * (polymerZ Pol supp z (B ∪ supp γ) / Zl)‖ ≤
                Real.exp (-a) * (‖z γ‖ * Real.exp (a * ((supp γ).card : ℝ))) := by
            intro γ hγ
            have hlγ : l ∈ supp γ := (Finset.mem_filter.mp hγ).2.1
            have hunion : B ∪ supp γ = insert l B ∪ (supp γ).erase l := by
              ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (hxB | hxγ)
                · exact Or.inl (Or.inr hxB)
                · by_cases hxl : x = l
                  · exact Or.inl (Or.inl hxl)
                  · exact Or.inr ⟨hxl, hxγ⟩
              · rintro ((rfl | hxB) | ⟨_, hxγ⟩)
                · exact Or.inr hlγ
                · exact Or.inl hxB
                · exact Or.inr hxγ
            have hratio :
                ‖polymerZ Pol supp z (B ∪ supp γ) / Zl‖ ≤
                  Real.exp (a * (((supp γ).erase l).card : ℝ)) := by
              rw [hunion]
              exact hZl_ratio ((supp γ).erase l)
            have hcard_pos : 1 ≤ (supp γ).card := Finset.one_le_card.mpr ⟨l, hlγ⟩
            have hcard_erase :
                (((supp γ).erase l).card : ℝ) = ((supp γ).card : ℝ) - 1 := by
              rw [Finset.card_erase_of_mem hlγ, Nat.cast_sub hcard_pos, Nat.cast_one]
            have hexp_eq :
                Real.exp (a * (((supp γ).erase l).card : ℝ)) =
                  Real.exp (-a) * Real.exp (a * ((supp γ).card : ℝ)) := by
              rw [hcard_erase, ← Real.exp_add]
              congr 1
              ring
            rw [norm_mul]
            calc ‖z γ‖ * ‖polymerZ Pol supp z (B ∪ supp γ) / Zl‖
                ≤ ‖z γ‖ * Real.exp (a * (((supp γ).erase l).card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
              _ = Real.exp (-a) * (‖z γ‖ * Real.exp (a * ((supp γ).card : ℝ))) := by
                  rw [hexp_eq]; ring
          have hnorm_diff : ‖polymerZ Pol supp z B / Zl - 1‖ ≤ 1 - Real.exp (-a) := by
            calc ‖polymerZ Pol supp z B / Zl - 1‖
                = ‖∑ γ ∈ Poll, z γ * (polymerZ Pol supp z (B ∪ supp γ) / Zl)‖ := by rw [hdiff]
              _ ≤ ∑ γ ∈ Poll, ‖z γ * (polymerZ Pol supp z (B ∪ supp γ) / Zl)‖ := norm_sum_le _ _
              _ ≤ ∑ γ ∈ Poll, Real.exp (-a) * (‖z γ‖ * Real.exp (a * ((supp γ).card : ℝ))) :=
                  Finset.sum_le_sum hterm
              _ = Real.exp (-a) * ∑ γ ∈ Poll, ‖z γ‖ * Real.exp (a * ((supp γ).card : ℝ)) := by
                  rw [← Finset.mul_sum]
              _ ≤ Real.exp (-a) *
                    ∑ γ ∈ Pol.filter (fun γ => l ∈ supp γ),
                      ‖z γ‖ * Real.exp (a * ((supp γ).card : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun γ _ _ =>
                    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
                  intro γ hγ
                  rw [Finset.mem_filter] at hγ ⊢
                  exact ⟨hγ.1, hγ.2.1⟩
              _ ≤ Real.exp (-a) * (Real.exp a - 1) :=
                  mul_le_mul_of_nonneg_left (hKP l) (Real.exp_pos _).le
              _ = 1 - Real.exp (-a) := by
                  rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have hrev : Real.exp (-a) ≤ ‖polymerZ Pol supp z B / Zl‖ := by
            have htri : ‖(1 : ℂ)‖ - ‖polymerZ Pol supp z B / Zl‖ ≤
                ‖(1 : ℂ) - polymerZ Pol supp z B / Zl‖ := norm_sub_norm_le _ _
            rw [norm_one, norm_sub_rev] at htri
            linarith
          have hnorm_pos : 0 < ‖polymerZ Pol supp z B / Zl‖ :=
            lt_of_lt_of_le (Real.exp_pos _) hrev
          have hZB_ne : polymerZ Pol supp z B ≠ 0 := by
            intro h0
            rw [h0, zero_div, norm_zero] at hnorm_pos
            exact lt_irrefl 0 hnorm_pos
          have hinv_ratio : ‖Zl / polymerZ Pol supp z B‖ ≤ Real.exp a := by
            have hinv_eq : Zl / polymerZ Pol supp z B = (polymerZ Pol supp z B / Zl)⁻¹ := by
              rw [inv_div]
            rw [hinv_eq, norm_inv]
            calc (‖polymerZ Pol supp z B / Zl‖)⁻¹
                ≤ (Real.exp (-a))⁻¹ := inv_anti₀ (Real.exp_pos _) hrev
              _ = Real.exp a := by rw [← Real.exp_neg, neg_neg]
          exact ⟨hZl_ne, hZB_ne, hinv_ratio, hZl_ratio⟩
        -- Since `availablePolymers Pol supp B` is nonempty, pick `γ₀` and `l₀ ∈ supp γ₀`
        -- to obtain `polymerZ Pol supp z B ≠ 0`.
        have hZB_ne : polymerZ Pol supp z B ≠ 0 := by
          obtain ⟨γ₀, hγ₀⟩ := Finset.nonempty_iff_ne_empty.mpr havail
          have hγ₀' := Finset.mem_filter.mp hγ₀
          obtain ⟨l₀, hl₀⟩ := hsupp γ₀ hγ₀'.1
          have hPl₀ : (Pol.filter (fun γ => l₀ ∈ supp γ ∧ Disjoint (supp γ) B)).Nonempty :=
            ⟨γ₀, Finset.mem_filter.mpr ⟨hγ₀'.1, hl₀, hγ₀'.2⟩⟩
          exact (hstep_l l₀ hPl₀).2.1
        refine ⟨hZB_ne, fun D => ?_⟩
        -- Induct on `D : Finset L` to telescope the ratio bound.
        induction D using Finset.induction_on with
        | empty =>
          rw [Finset.union_empty, div_self hZB_ne, norm_one, Finset.card_empty,
            Nat.cast_zero, mul_zero, Real.exp_zero]
        | @insert l D' hlD' ihD =>
          rw [Finset.card_insert_of_notMem hlD', Nat.cast_add, Nat.cast_one]
          by_cases hPl : (Pol.filter (fun γ => l ∈ supp γ ∧ Disjoint (supp γ) B)).Nonempty
          · obtain ⟨hZl_ne, _, hinv_ratio, hZl_ratio⟩ := hstep_l l hPl
            have hunion : B ∪ insert l D' = insert l B ∪ D' := by
              ext x
              simp only [Finset.mem_union, Finset.mem_insert]
              tauto
            have hmul_div :
                polymerZ Pol supp z (B ∪ insert l D') / polymerZ Pol supp z B =
                  (polymerZ Pol supp z (insert l B ∪ D') / polymerZ Pol supp z (insert l B)) *
                  (polymerZ Pol supp z (insert l B) / polymerZ Pol supp z B) := by
              rw [hunion, div_mul_div_cancel₀ hZl_ne]
            rw [hmul_div, norm_mul]
            calc ‖polymerZ Pol supp z (insert l B ∪ D') / polymerZ Pol supp z (insert l B)‖ *
                  ‖polymerZ Pol supp z (insert l B) / polymerZ Pol supp z B‖
                ≤ Real.exp (a * (D'.card : ℝ)) * Real.exp a :=
                  mul_le_mul (hZl_ratio D') hinv_ratio (norm_nonneg _) (Real.exp_pos _).le
              _ = Real.exp (a * ((D'.card : ℝ) + 1)) := by
                  rw [← Real.exp_add]
                  congr 1
                  ring
          · have hnone : Pol.filter (fun γ => l ∈ supp γ ∧ Disjoint (supp γ) B) = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp hPl
            rw [polymerZ_insert_eq_of_no_available_containing Pol supp z B D' l hnone]
            calc ‖polymerZ Pol supp z (B ∪ D') / polymerZ Pol supp z B‖
                ≤ Real.exp (a * (D'.card : ℝ)) := ihD
              _ ≤ Real.exp (a * ((D'.card : ℝ) + 1)) :=
                  Real.exp_le_exp.mpr (by nlinarith)
  intro B D
  obtain ⟨hne, hratio⟩ := hstrong (availablePolymers Pol supp B).card B le_rfl
  exact ⟨hne, hratio D⟩

/-- **Gap `YM-KP01` (`Stmt_KoteckyPreissRatioBound`)**:
    Finite-induction Gruber–Kunz / Kotecký–Preiss polymer partition-function non-vanishing
    and exponential ratio bound for any finite polymer system with nonempty supports. -/
def Stmt_KoteckyPreissRatioBound : Prop :=
  ∀ (Γ L : Type) [DecidableEq Γ] [DecidableEq L]
    (Pol : Finset Γ) (supp : Γ → Finset L),
    (∀ γ ∈ Pol, (supp γ).Nonempty) →
    ∀ (z : Γ → ℂ) (a : ℝ), 0 < a →
    (∀ l : L,
      ∑ γ ∈ Pol.filter (fun γ => l ∈ supp γ),
        ‖z γ‖ * Real.exp (a * ((supp γ).card : ℝ)) ≤ Real.exp a - 1) →
    ∀ (B D : Finset L),
      polymerZ Pol supp z B ≠ 0 ∧
      ‖polymerZ Pol supp z (B ∪ D) / polymerZ Pol supp z B‖ ≤
        Real.exp (a * (D.card : ℝ))

/-- Proof of **YM-KP01** (`Stmt_KoteckyPreissRatioBound`). -/
theorem kotecky_preiss_ratio_bound_stmt : Stmt_KoteckyPreissRatioBound :=
  fun _ _ _ _ Pol supp hsupp z a ha hKP =>
    kotecky_preiss_ratio_bound Pol supp hsupp z a ha hKP


/-! ## 2. Multi-Link Haar Factorization on Finite Product Probability Spaces -/

/-- Measurable equivalence splitting a finite product `ι → α` along a decidable predicate `p`
    into `({ i // p i } → α) × ({ i // ¬ p i } → α)`. -/
def splitPredEquiv {α : Type*} [MeasurableSpace α] {ι : Type*}
    (p : ι → Prop) [DecidablePred p] :
    (ι → α) ≃ᵐ (({ i : ι // p i } → α) × ({ i : ι // ¬ p i } → α)) where
  toFun U := (fun i => U i.1, fun i => U i.1)
  invFun q i := if hi : p i then q.1 ⟨i, hi⟩ else q.2 ⟨i, hi⟩
  left_inv U := by
    funext i
    by_cases hi : p i <;> simp [hi]
  right_inv q := by
    rcases q with ⟨q₁, q₂⟩
    apply Prod.ext <;> funext x <;> simp [x.2]
  measurable_toFun :=
    (Measurable.of_eval fun i => measurable_pi_apply i.1).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply i.1)
  measurable_invFun := Measurable.of_eval fun i => by
    change Measurable (fun q : ({ i : ι // p i } → α) × ({ i : ι // ¬ p i } → α) =>
      if hi : p i then q.1 ⟨i, hi⟩ else q.2 ⟨i, hi⟩)
    by_cases hi : p i
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i, hi⟩ : { i : ι // p i })).comp measurable_fst
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i, hi⟩ : { i : ι // ¬ p i })).comp measurable_snd

/-- Splitting a finite product probability measure `Measure.pi` along a decidable predicate `p`
    strictly preserves measure. -/
lemma measurePreserving_splitPredEquiv_symm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (splitPredEquiv (α := α) p).symm
      ((Measure.pi (fun _ : { i : ι // p i } => μ)).prod
        (Measure.pi (fun _ : { i : ι // ¬ p i } => μ)))
      (Measure.pi (fun _ : ι => μ)) := by
  let e := splitPredEquiv (α := α) p
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s _hs => ?_).symm⟩
  rw [e.symm.map_apply]
  have hpre : e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : { i : ι // p i } => s i.1) ×ˢ
        Set.univ.pi (fun i : { i : ι // ¬ p i } => s i.1) := by
    ext ⟨q₁, q₂⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    change (∀ i, (if hi : p i then q₁ ⟨i, hi⟩ else q₂ ⟨i, hi⟩) ∈ s i) ↔
      (∀ i : { i : ι // p i }, q₁ i ∈ s i.1) ∧ (∀ i : { i : ι // ¬ p i }, q₂ i ∈ s i.1)
    constructor
    · intro h
      refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
      · simpa [hi] using h i
      · simpa [hi] using h i
    · rintro ⟨h₁, h₂⟩ i
      by_cases hi : p i
      · simpa [hi] using h₁ ⟨i, hi⟩
      · simpa [hi] using h₂ ⟨i, hi⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hprod :
      ∏ i : ι, μ (s i) =
        (∏ i : { i : ι // p i }, μ (s i.1)) *
        (∏ i : { i : ι // ¬ p i }, μ (s i.1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p (fun i => μ (s i))]
    congr 1
    · rw [Finset.prod_subtype (Finset.univ.filter p) (p := p) (fun i => by simp)]
    · rw [Finset.prod_subtype (Finset.univ.filter (fun i => ¬ p i))
        (p := fun i => ¬ p i) (fun i => by simp)]
  exact hprod.symm

/-- **General Product-Space Factorization for Disjoint Coordinate Supports**:
    On any finite product probability space `(ι → α, Measure.pi (fun _ => μ))`, if `f` depends
    only on coordinates satisfying `p` and `g` depends only on coordinates satisfying `¬ p`,
    then `∫ f * g = (∫ f) * (∫ g)`. -/
theorem integral_mul_of_disjoint_coord_support {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] [Nonempty α]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p]
    (f g : (ι → α) → ℂ)
    (hf : ∀ U V : ι → α, (∀ i, p i → U i = V i) → f U = f V)
    (hg : ∀ U V : ι → α, (∀ i, ¬ p i → U i = V i) → g U = g V) :
    ∫ U : ι → α, f U * g U ∂(Measure.pi (fun _ : ι => μ)) =
      (∫ U : ι → α, f U ∂(Measure.pi (fun _ : ι => μ))) *
      (∫ U : ι → α, g U ∂(Measure.pi (fun _ : ι => μ))) := by
  let e := splitPredEquiv (α := α) p
  have hmp_symm := measurePreserving_splitPredEquiv_symm μ p
  obtain ⟨u₀⟩ := ‹Nonempty α›
  let μ₁ := Measure.pi (fun _ : { i : ι // p i } => μ)
  let μ₂ := Measure.pi (fun _ : { i : ι // ¬ p i } => μ)
  let f₁ : ({ i : ι // p i } → α) → ℂ := fun q₁ => f (e.symm (q₁, fun _ => u₀))
  let g₂ : ({ i : ι // ¬ p i } → α) → ℂ := fun q₂ => g (e.symm (fun _ => u₀, q₂))
  have hf_eq : ∀ z : ({ i : ι // p i } → α) × ({ i : ι // ¬ p i } → α),
      f (e.symm z) = f₁ z.1 := by
    rintro ⟨q₁, q₂⟩
    refine hf (e.symm (q₁, q₂)) (e.symm (q₁, fun _ => u₀)) fun i hi => ?_
    change (if h : p i then q₁ ⟨i, h⟩ else q₂ ⟨i, h⟩) =
      (if h : p i then q₁ ⟨i, h⟩ else u₀)
    simp [hi]
  have hg_eq : ∀ z : ({ i : ι // p i } → α) × ({ i : ι // ¬ p i } → α),
      g (e.symm z) = g₂ z.2 := by
    rintro ⟨q₁, q₂⟩
    refine hg (e.symm (q₁, q₂)) (e.symm (fun _ => u₀, q₂)) fun i hi => ?_
    change (if h : p i then q₁ ⟨i, h⟩ else q₂ ⟨i, h⟩) =
      (if h : p i then u₀ else q₂ ⟨i, h⟩)
    simp [hi]
  have hfactor : ∀ (F G : (ι → α) → ℂ)
      (F₁ : ({ i : ι // p i } → α) → ℂ) (G₂ : ({ i : ι // ¬ p i } → α) → ℂ),
      (∀ z, F (e.symm z) = F₁ z.1) →
      (∀ z, G (e.symm z) = G₂ z.2) →
      ∫ U : ι → α, F U * G U ∂(Measure.pi (fun _ : ι => μ)) =
        (∫ q₁, F₁ q₁ ∂μ₁) * (∫ q₂, G₂ q₂ ∂μ₂) := by
    intro F G F₁ G₂ hF hG
    calc ∫ U : ι → α, F U * G U ∂(Measure.pi (fun _ : ι => μ))
        = ∫ z, F (e.symm z) * G (e.symm z) ∂(μ₁.prod μ₂) :=
          (hmp_symm.integral_comp' (fun U => F U * G U)).symm
      _ = ∫ z, F₁ z.1 * G₂ z.2 ∂(μ₁.prod μ₂) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [hF z, hG z]
      _ = (∫ q₁, F₁ q₁ ∂μ₁) * (∫ q₂, G₂ q₂ ∂μ₂) := integral_prod_mul F₁ G₂
  have hfg := hfactor f g f₁ g₂ hf_eq hg_eq
  have hf_int : ∫ U : ι → α, f U ∂(Measure.pi (fun _ : ι => μ)) = ∫ q₁, f₁ q₁ ∂μ₁ := by
    have h1 := hfactor f (fun _ => 1) f₁ (fun _ => 1) hf_eq (fun _ => rfl)
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    exact h1
  have hg_int : ∫ U : ι → α, g U ∂(Measure.pi (fun _ : ι => μ)) = ∫ q₂, g₂ q₂ ∂μ₂ := by
    have h1 := hfactor (fun _ => 1) g (fun _ => 1) g₂ (fun _ => rfl) hg_eq
    simp only [one_mul, integral_const, probReal_univ, one_smul] at h1
    exact h1
  rw [hfg, hf_int, hg_int]

/-- **Multi-Link Haar Factorization on `FiniteBoxConfig N Λ`** (for any probability measure `μ`
    on `SUN N`): two observables depending on disjoint link sets `L₁, L₂ : Finset Link`
    factorize cleanly under the product measure `Measure.pi (fun _ : Λ.boxLinks => μ)`. -/
theorem integral_mul_of_disjoint_link_support_of_measure {N : ℕ}
    [MeasurableSpace (SUN N)] (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    (Λ : SymmetricBox) (L₁ L₂ : Finset Link) (hdisj : Disjoint L₁ L₂)
    (f g : FiniteBoxConfig N Λ → ℂ)
    (hf : ∀ U V : FiniteBoxConfig N Λ,
      (∀ l : Λ.boxLinks, l.1 ∈ L₁ → U l = V l) → f U = f V)
    (hg : ∀ U V : FiniteBoxConfig N Λ,
      (∀ l : Λ.boxLinks, l.1 ∈ L₂ → U l = V l) → g U = g V) :
    ∫ U : FiniteBoxConfig N Λ, f U * g U ∂(Measure.pi (fun _ : Λ.boxLinks => μ)) =
      (∫ U : FiniteBoxConfig N Λ, f U ∂(Measure.pi (fun _ : Λ.boxLinks => μ))) *
      (∫ U : FiniteBoxConfig N Λ, g U ∂(Measure.pi (fun _ : Λ.boxLinks => μ))) := by
  refine @integral_mul_of_disjoint_coord_support (SUN N) _ μ _ ⟨1⟩ Λ.boxLinks _ _
    (fun l : Λ.boxLinks => l.1 ∈ L₁) _ f g hf ?_
  intro U V hUV
  refine hg U V fun l hl₂ => hUV l ?_
  intro hl₁
  exact (Finset.disjoint_left.mp hdisj) hl₁ hl₂

/-- **Reusable Haar Factorization for Disjoint Link Supports on `SymmetricBox`**:
    specialization to the canonical Haar probability measure `SUNHaar.sunHaarMeasure N`. -/
theorem integral_mul_of_disjoint_link_support {N : ℕ} (Λ : SymmetricBox)
    (L₁ L₂ : Finset Link) (hdisj : Disjoint L₁ L₂)
    (f g : FiniteBoxConfig N Λ → ℂ)
    (hf : ∀ U V : FiniteBoxConfig N Λ,
      (∀ l : Λ.boxLinks, l.1 ∈ L₁ → U l = V l) → f U = f V)
    (hg : ∀ U V : FiniteBoxConfig N Λ,
      (∀ l : Λ.boxLinks, l.1 ∈ L₂ → U l = V l) → g U = g V) :
    ∫ U : FiniteBoxConfig N Λ, f U * g U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
      (∫ U : FiniteBoxConfig N Λ, f U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) *
      (∫ U : FiniteBoxConfig N Λ, g U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) :=
  integral_mul_of_disjoint_link_support_of_measure (SUNHaar.sunHaarMeasure N) Λ L₁ L₂ hdisj f g hf hg

/-- **Finite-Product Haar Factorization for Pairwise Disjoint Link Supports** (general measure):
    any finite family `s` of observables with pairwise disjoint link supports `supp i` factorizes
    completely under `Measure.pi (fun _ : Λ.boxLinks => μ)`. -/
theorem integral_finset_prod_of_pairwise_disjoint_support_of_measure {N : ℕ}
    [MeasurableSpace (SUN N)] (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    (Λ : SymmetricBox) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (supp : ι → Finset Link)
    (hdisj : (s : Set ι).Pairwise (fun i j => Disjoint (supp i) (supp j)))
    (f : ι → FiniteBoxConfig N Λ → ℂ)
    (hsupp : ∀ i ∈ s, ∀ U V : FiniteBoxConfig N Λ,
      (∀ l : Λ.boxLinks, l.1 ∈ supp i → U l = V l) → f i U = f i V) :
    ∫ U : FiniteBoxConfig N Λ, (∏ i ∈ s, f i U)
        ∂(Measure.pi (fun _ : Λ.boxLinks => μ)) =
      ∏ i ∈ s, ∫ U : FiniteBoxConfig N Λ, f i U
        ∂(Measure.pi (fun _ : Λ.boxLinks => μ)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [integral_const, probReal_univ]
  | @insert a s' ha ih =>
    have hprod : ∀ U : FiniteBoxConfig N Λ,
        (∏ i ∈ insert a s', f i U) = f a U * (∏ i ∈ s', f i U) :=
      fun U => Finset.prod_insert ha
    simp_rw [hprod]
    have hdisj_a : Disjoint (supp a) (s'.biUnion supp) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s') (Finset.mem_insert_of_mem hi)
        (fun hEq => ha (hEq ▸ hi))
    have hfa : ∀ U V : FiniteBoxConfig N Λ,
        (∀ l : Λ.boxLinks, l.1 ∈ supp a → U l = V l) → f a U = f a V :=
      hsupp a (Finset.mem_insert_self a s')
    have hgs : ∀ U V : FiniteBoxConfig N Λ,
        (∀ l : Λ.boxLinks, l.1 ∈ s'.biUnion supp → U l = V l) →
          (∏ i ∈ s', f i U) = (∏ i ∈ s', f i V) := by
      intro U V hUV
      refine Finset.prod_congr rfl fun i hi => hsupp i (Finset.mem_insert_of_mem hi) U V ?_
      intro l hl
      exact hUV l (Finset.mem_biUnion.mpr ⟨i, hi, hl⟩)
    rw [integral_mul_of_disjoint_link_support_of_measure μ Λ (supp a) (s'.biUnion supp)
      hdisj_a (f a) (fun U => ∏ i ∈ s', f i U) hfa hgs]
    rw [Finset.prod_insert ha]
    congr 1
    exact ih (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s')))
      (fun i hi => hsupp i (Finset.mem_insert_of_mem hi))

/-- **Reusable Finite-Product Haar Factorization on `SymmetricBox`**:
    specialization to the canonical Haar probability measure `SUNHaar.sunHaarMeasure N`. -/
theorem integral_finset_prod_of_pairwise_disjoint_support {N : ℕ} (Λ : SymmetricBox)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (supp : ι → Finset Link)
    (hdisj : (s : Set ι).Pairwise (fun i j => Disjoint (supp i) (supp j)))
    (f : ι → FiniteBoxConfig N Λ → ℂ)
    (hsupp : ∀ i ∈ s, ∀ U V : FiniteBoxConfig N Λ,
      (∀ l : Λ.boxLinks, l.1 ∈ supp i → U l = V l) → f i U = f i V) :
    ∫ U : FiniteBoxConfig N Λ, (∏ i ∈ s, f i U)
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
      ∏ i ∈ s, ∫ U : FiniteBoxConfig N Λ, f i U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
  integral_finset_prod_of_pairwise_disjoint_support_of_measure
    (SUNHaar.sunHaarMeasure N) Λ s supp hdisj f hsupp


/-! ## 3. 4D Ordered-Plaquette Polymers & Connected-Component Decomposition (`YM-KP02`) -/

/-- Every plaquette in `Λ.boxPlaquettes` is positively ordered (`p.dir1 < p.dir2`). -/
lemma isOrderedPlaquette_of_mem_boxPlaquettes (Λ : SymmetricBox) {p : Plaquette}
    (hp : p ∈ Λ.boxPlaquettes) : IsOrderedPlaquette p := by
  unfold SymmetricBox.boxPlaquettes at hp
  rw [Finset.mem_filter, Finset.mem_image] at hp
  rcases hp.1 with ⟨⟨_, ⟨⟨_, _⟩, hlt⟩⟩, _, rfl⟩
  exact hlt

/-- All positively ordered plaquettes in `Λ.boxPlaquettes`, packaged as `OrderedPlaquette`. -/
def boxOrderedPlaquettes (Λ : SymmetricBox) : Finset OrderedPlaquette :=
  Λ.boxPlaquettes.attach.map
    ⟨fun ⟨p, hp⟩ => ⟨p, isOrderedPlaquette_of_mem_boxPlaquettes Λ hp⟩,
     fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

lemma mem_boxOrderedPlaquettes (Λ : SymmetricBox) (p : OrderedPlaquette) :
    p ∈ boxOrderedPlaquettes Λ ↔ p.1 ∈ Λ.boxPlaquettes := by
  unfold boxOrderedPlaquettes
  simp only [Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨q, hq⟩, hEq⟩
    have hval : q = p.1 := congrArg Subtype.val hEq
    exact hval ▸ hq
  · intro hp
    exact ⟨⟨p.1, hp⟩, Subtype.ext rfl⟩

/-- All nonempty connected subsets (`IsConnectedCluster orderedPlaquetteAdj`) of a finite set
    `U` of ordered plaquettes. -/
def polymersOf (U : Finset OrderedPlaquette) : Finset (Finset OrderedPlaquette) :=
  letI := Classical.decPred (IsConnectedCluster orderedPlaquetteAdj)
  U.powerset.filter (IsConnectedCluster orderedPlaquetteAdj)

lemma mem_polymersOf (U : Finset OrderedPlaquette) (γ : Finset OrderedPlaquette) :
    γ ∈ polymersOf U ↔ γ ⊆ U ∧ IsConnectedCluster orderedPlaquetteAdj γ := by
  unfold polymersOf
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- The finite set of all 4D plaquette polymers in `Λ`: nonempty connected subsets of
    `boxOrderedPlaquettes Λ` under `orderedPlaquetteAdj`. -/
def boxPolymers (Λ : SymmetricBox) : Finset (Finset OrderedPlaquette) :=
  polymersOf (boxOrderedPlaquettes Λ)

lemma mem_boxPolymers (Λ : SymmetricBox) (γ : Finset OrderedPlaquette) :
    γ ∈ boxPolymers Λ ↔
      γ ⊆ boxOrderedPlaquettes Λ ∧ IsConnectedCluster orderedPlaquetteAdj γ :=
  mem_polymersOf (boxOrderedPlaquettes Λ) γ

/-- The set of all boundary links touched by a plaquette polymer `γ`. -/
def polymerLinks (γ : Finset OrderedPlaquette) : Finset Link :=
  γ.biUnion (fun p => plaquetteBoundaryLinks p.1)

lemma polymerLinks_nonempty_of_nonempty {γ : Finset OrderedPlaquette} (hγ : γ.Nonempty) :
    (polymerLinks γ).Nonempty := by
  obtain ⟨p, hp⟩ := hγ
  refine ⟨⟨p.1.site, p.1.dir1⟩, Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩⟩
  simp [plaquetteBoundaryLinks]

lemma polymerLinks_nonempty_of_mem_boxPolymers {Λ : SymmetricBox}
    {γ : Finset OrderedPlaquette} (hγ : γ ∈ boxPolymers Λ) :
    (polymerLinks γ).Nonempty :=
  polymerLinks_nonempty_of_nonempty ((mem_boxPolymers Λ γ).mp hγ).2.1

lemma polymerLinks_card_le (γ : Finset OrderedPlaquette) :
    (polymerLinks γ).card ≤ 4 * γ.card := by
  unfold polymerLinks
  calc (γ.biUnion (fun p => plaquetteBoundaryLinks p.1)).card
      ≤ ∑ p ∈ γ, (plaquetteBoundaryLinks p.1).card := Finset.card_biUnion_le
    _ = ∑ _p ∈ γ, 4 := Finset.sum_congr rfl fun p _ => plaquetteBoundaryLinks_card p.1
    _ = 4 * γ.card := by simp [mul_comm]

/-- Positively ordered coplaquettes incident to a link `l`, packaged as `OrderedPlaquette`. -/
def orderedLinkCoplaquettes (l : Link) : Finset OrderedPlaquette :=
  (linkCoplaquettes l).attach.map
    ⟨fun ⟨p, hp⟩ => ⟨p, ((mem_linkCoplaquettes l p).mp hp).1⟩,
     fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

lemma mem_orderedLinkCoplaquettes (l : Link) (p : OrderedPlaquette) :
    p ∈ orderedLinkCoplaquettes l ↔ l ∈ plaquetteBoundaryLinks p.1 := by
  unfold orderedLinkCoplaquettes
  simp only [Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨q, hq⟩, hEq⟩
    have hval : q = p.1 := congrArg Subtype.val hEq
    exact hval ▸ ((mem_linkCoplaquettes l q).mp hq).2
  · intro hl
    have hmem : p.1 ∈ linkCoplaquettes l := (mem_linkCoplaquettes l p.1).mpr ⟨p.2, hl⟩
    exact ⟨⟨p.1, hmem⟩, Subtype.ext rfl⟩

lemma orderedLinkCoplaquettes_card (l : Link) :
    (orderedLinkCoplaquettes l).card = 6 := by
  unfold orderedLinkCoplaquettes
  rw [Finset.card_map, Finset.card_attach, linkCoplaquettes_card l]

/-! ### Exact 4D Polymer Kotecký–Preiss Convergence Bounds -/

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s'.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

/-- General finite-geometric-series Kotecký–Preiss bound for 4D plaquette polymers:
    if `0 < a`, `0 ≤ r`, `ρ := r * exp (4 * a)` obeys `80 * ρ < 1` and
    `6 * ρ / (1 - 80 * ρ) ≤ exp a - 1`, then ANY polymer activity `z` with
    `‖z γ‖ ≤ r ^ γ.card` satisfies the exact Kotecký–Preiss criterion at every link `l`
    uniformly over all `SymmetricBox Λ`. -/
theorem polymer_kp_bound_of_radius (Λ : SymmetricBox) (a r : ℝ)
    (ha : 0 < a) (hr : 0 ≤ r)
    (hsub : 80 * (r * Real.exp (4 * a)) < 1)
    (hbound : 6 * (r * Real.exp (4 * a)) / (1 - 80 * (r * Real.exp (4 * a))) ≤ Real.exp a - 1)
    (z : Finset OrderedPlaquette → ℂ)
    (hz : ∀ γ ∈ boxPolymers Λ, ‖z γ‖ ≤ r ^ γ.card)
    (l : Link) :
    ∑ γ ∈ (boxPolymers Λ).filter (fun γ => l ∈ polymerLinks γ),
      ‖z γ‖ * Real.exp (a * ((polymerLinks γ).card : ℝ)) ≤ Real.exp a - 1 := by
  set ρ : ℝ := r * Real.exp (4 * a)
  have hρ_nonneg : 0 ≤ ρ := mul_nonneg hr (Real.exp_pos _).le
  set M : ℕ := (boxOrderedPlaquettes Λ).card
  set Fl := (boxPolymers Λ).filter (fun γ => l ∈ polymerLinks γ)
  have hterm : ∀ γ ∈ Fl,
      ‖z γ‖ * Real.exp (a * ((polymerLinks γ).card : ℝ)) ≤ ρ ^ γ.card := by
    intro γ hγ
    have hγP : γ ∈ boxPolymers Λ := (Finset.mem_filter.mp hγ).1
    have hcards : ((polymerLinks γ).card : ℝ) ≤ 4 * (γ.card : ℝ) := by
      exact_mod_cast polymerLinks_card_le γ
    have hexp : Real.exp (a * ((polymerLinks γ).card : ℝ)) ≤ (Real.exp (4 * a)) ^ γ.card := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    calc ‖z γ‖ * Real.exp (a * ((polymerLinks γ).card : ℝ))
        ≤ r ^ γ.card * (Real.exp (4 * a)) ^ γ.card :=
          mul_le_mul (hz γ hγP) hexp (Real.exp_pos _).le (pow_nonneg hr _)
      _ = ρ ^ γ.card := by rw [← mul_pow]
  have hcover :
      Fl ⊆ (orderedLinkCoplaquettes l).biUnion (fun p₀ =>
        (Finset.range M).biUnion (fun k => rootedAnimals orderedPlaquetteAdj p₀ (k + 1))) := by
    intro γ hγ
    have hγ' := Finset.mem_filter.mp hγ
    have hγP := (mem_boxPolymers Λ γ).mp hγ'.1
    obtain ⟨p₀, hp₀γ, hlp₀⟩ := Finset.mem_biUnion.mp hγ'.2
    have hp₀_co : p₀ ∈ orderedLinkCoplaquettes l :=
      (mem_orderedLinkCoplaquettes l p₀).mpr hlp₀
    have hcard_pos : 1 ≤ γ.card := Finset.one_le_card.mpr hγP.2.1
    have hcard_le : γ.card ≤ M := Finset.card_le_card hγP.1
    refine Finset.mem_biUnion.mpr ⟨p₀, hp₀_co, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨γ.card - 1, Finset.mem_range.mpr (by omega), ?_⟩
    exact (mem_rootedAnimals orderedPlaquetteAdj p₀ (γ.card - 1 + 1) γ).mpr
      ⟨hγP.2, hp₀γ, by omega⟩
  have hgeom : ∀ p₀ : OrderedPlaquette,
      ∑ k ∈ Finset.range M,
        ∑ γ ∈ rootedAnimals orderedPlaquetteAdj p₀ (k + 1), ρ ^ γ.card ≤
          ρ / (1 - 80 * ρ) := by
    intro p₀
    have hinner : ∀ k ∈ Finset.range M,
        ∑ γ ∈ rootedAnimals orderedPlaquetteAdj p₀ (k + 1), ρ ^ γ.card ≤
          ρ * (80 * ρ) ^ k := by
      intro k _
      have hconst :
          ∑ γ ∈ rootedAnimals orderedPlaquetteAdj p₀ (k + 1), ρ ^ γ.card =
            ((rootedAnimals orderedPlaquetteAdj p₀ (k + 1)).card : ℝ) * ρ ^ (k + 1) := by
        have hcongr :
            ∑ γ ∈ rootedAnimals orderedPlaquetteAdj p₀ (k + 1), ρ ^ γ.card =
              ∑ _γ ∈ rootedAnimals orderedPlaquetteAdj p₀ (k + 1), ρ ^ (k + 1) :=
          Finset.sum_congr rfl fun γ hγ => by
            rw [((mem_rootedAnimals orderedPlaquetteAdj p₀ (k + 1) γ).mp hγ).2.2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have hcard_nat : (rootedAnimals orderedPlaquetteAdj p₀ (k + 1)).card ≤ 80 ^ k := by
        simpa using (orderedPlaquette_animals_card_le p₀ (k + 1)).1
      have hcard_real :
          ((rootedAnimals orderedPlaquetteAdj p₀ (k + 1)).card : ℝ) ≤ (80 : ℝ) ^ k := by
        exact_mod_cast hcard_nat
      calc ((rootedAnimals orderedPlaquetteAdj p₀ (k + 1)).card : ℝ) * ρ ^ (k + 1)
          ≤ (80 : ℝ) ^ k * ρ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hcard_real (pow_nonneg hρ_nonneg _)
        _ = ρ * (80 * ρ) ^ k := by
            rw [pow_succ', mul_pow]
            ring
    have hq_nonneg : 0 ≤ 80 * ρ := by linarith
    have h1sub_pos : 0 < 1 - 80 * ρ := by linarith
    have hgeom_le : ∑ k ∈ Finset.range M, (80 * ρ) ^ k ≤ 1 / (1 - 80 * ρ) := by
      rw [le_div_iff₀ h1sub_pos]
      have hmul : (∑ k ∈ Finset.range M, (80 * ρ) ^ k) * (1 - 80 * ρ) = 1 - (80 * ρ) ^ M := by
        induction M with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, add_mul, ihm, pow_succ]
          ring
      have hpow_nonneg : 0 ≤ (80 * ρ) ^ M := pow_nonneg hq_nonneg M
      linarith
    calc ∑ k ∈ Finset.range M,
            ∑ γ ∈ rootedAnimals orderedPlaquetteAdj p₀ (k + 1), ρ ^ γ.card
        ≤ ∑ k ∈ Finset.range M, ρ * (80 * ρ) ^ k := Finset.sum_le_sum hinner
      _ = ρ * ∑ k ∈ Finset.range M, (80 * ρ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ ρ * (1 / (1 - 80 * ρ)) := mul_le_mul_of_nonneg_left hgeom_le hρ_nonneg
      _ = ρ / (1 - 80 * ρ) := by ring
  calc ∑ γ ∈ Fl, ‖z γ‖ * Real.exp (a * ((polymerLinks γ).card : ℝ))
      ≤ ∑ γ ∈ Fl, ρ ^ γ.card := Finset.sum_le_sum hterm
    _ ≤ ∑ γ ∈ (orderedLinkCoplaquettes l).biUnion (fun p₀ =>
          (Finset.range M).biUnion (fun k => rootedAnimals orderedPlaquetteAdj p₀ (k + 1))),
          ρ ^ γ.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun γ _ _ => pow_nonneg hρ_nonneg _)
    _ ≤ ∑ p₀ ∈ orderedLinkCoplaquettes l,
          ∑ γ ∈ (Finset.range M).biUnion (fun k => rootedAnimals orderedPlaquetteAdj p₀ (k + 1)),
            ρ ^ γ.card :=
        sum_biUnion_le_of_nonneg _ _ _ (fun _ => pow_nonneg hρ_nonneg _)
    _ ≤ ∑ p₀ ∈ orderedLinkCoplaquettes l,
          ∑ k ∈ Finset.range M,
            ∑ γ ∈ rootedAnimals orderedPlaquetteAdj p₀ (k + 1), ρ ^ γ.card :=
        Finset.sum_le_sum fun _ _ =>
          sum_biUnion_le_of_nonneg _ _ _ (fun _ => pow_nonneg hρ_nonneg _)
    _ ≤ ∑ _p₀ ∈ orderedLinkCoplaquettes l, (ρ / (1 - 80 * ρ)) :=
        Finset.sum_le_sum fun p₀ _ => hgeom p₀
    _ = 6 * ρ / (1 - 80 * ρ) := by
        rw [Finset.sum_const, orderedLinkCoplaquettes_card l, nsmul_eq_mul]
        ring
    _ ≤ Real.exp a - 1 := hbound

/-- Explicit canonical decay parameter `a = 1 / 4` for the 4D plaquette polymer expansion. -/
def kpDecayParam : ℝ := 1 / 4

/-- Explicit canonical strong-coupling threshold `β_KP = 1 / 4000` for the 4D polymer expansion. -/
def kpBetaThreshold : ℝ := 1 / 4000

/-- Concrete Kotecký–Preiss convergence bound for any activity radius `0 ≤ r ≤ 1 / 2000`
    at `a = 1 / 4` (directly covering both Mayer `r = 2 β` and general `r = C β` activities). -/
theorem polymer_kp_bound_of_le_inv2000 (Λ : SymmetricBox) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2000)
    (z : Finset OrderedPlaquette → ℂ)
    (hz : ∀ γ ∈ boxPolymers Λ, ‖z γ‖ ≤ r ^ γ.card)
    (l : Link) :
    ∑ γ ∈ (boxPolymers Λ).filter (fun γ => l ∈ polymerLinks γ),
      ‖z γ‖ * Real.exp (kpDecayParam * ((polymerLinks γ).card : ℝ)) ≤
        Real.exp kpDecayParam - 1 := by
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h4a : (4 : ℝ) * kpDecayParam = 1 := by unfold kpDecayParam; ring
  have hρ_le : r * Real.exp (4 * kpDecayParam) ≤ 3 / 2000 := by
    rw [h4a]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hsub : 80 * (r * Real.exp (4 * kpDecayParam)) < 1 := by linarith
  have h1sub_pos : 0 < 1 - 80 * (r * Real.exp (4 * kpDecayParam)) := by linarith
  have hexp_a : (1 / 4 : ℝ) ≤ Real.exp kpDecayParam - 1 := by
    have h := Real.add_one_le_exp kpDecayParam
    unfold kpDecayParam at h ⊢
    linarith
  have hbound :
      6 * (r * Real.exp (4 * kpDecayParam)) / (1 - 80 * (r * Real.exp (4 * kpDecayParam))) ≤
        Real.exp kpDecayParam - 1 := by
    refine le_trans ?_ hexp_a
    rw [div_le_iff₀ h1sub_pos]
    linarith
  exact polymer_kp_bound_of_radius Λ kpDecayParam r (by unfold kpDecayParam; norm_num)
    hr0 hsub hbound z hz l

/-- General `C * β` polymer activity Kotecký–Preiss bound (useful for `YM-S03` center-charge
    expansions): for any `C > 0` and `0 ≤ β ≤ 1 / (2000 * C)`, any activity `z` with
    `‖z γ‖ ≤ (C * β) ^ γ.card` obeys the Kotecký–Preiss criterion at `a = 1 / 4`. -/
theorem polymer_kp_bound_of_const_mul_beta (Λ : SymmetricBox) (C β : ℝ)
    (hC : 0 < C) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (2000 * C))
    (z : Finset OrderedPlaquette → ℂ)
    (hz : ∀ γ ∈ boxPolymers Λ, ‖z γ‖ ≤ (C * β) ^ γ.card)
    (l : Link) :
    ∑ γ ∈ (boxPolymers Λ).filter (fun γ => l ∈ polymerLinks γ),
      ‖z γ‖ * Real.exp (kpDecayParam * ((polymerLinks γ).card : ℝ)) ≤
        Real.exp kpDecayParam - 1 := by
  have hr : C * β ≤ 1 / 2000 := by
    have h2000C : 0 < 2000 * C := by linarith
    have h1 : β * (2000 * C) ≤ 1 := (le_div_iff₀ h2000C).mp hβ
    linarith
  exact polymer_kp_bound_of_le_inv2000 Λ (C * β) (mul_nonneg hC.le hβ0) hr z hz l

/-! ### Connected-Component Decomposition Bijection on Finite Plaquette Subsets -/

/-- Connected component of vertex `v` inside a finite subset `S` under neighbor map `adj`. -/
def connComp {V : Type*} [DecidableEq V] (adj : V → Finset V) (S : Finset V) (v : V) : Finset V :=
  letI := Classical.decPred
    (fun w => Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ adj a) v w)
  S.filter (fun w => Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ adj a) v w)

/-- The finite set of all connected components of `S` under neighbor map `adj`. -/
def connComponents {V : Type*} [DecidableEq V] (adj : V → Finset V) (S : Finset V) :
    Finset (Finset V) :=
  S.image (connComp adj S)

lemma mem_connComp {V : Type*} [DecidableEq V] (adj : V → Finset V) (S : Finset V) (v w : V) :
    w ∈ connComp adj S v ↔
      w ∈ S ∧ Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ adj a) v w := by
  unfold connComp
  simp only [Finset.mem_filter]

lemma self_mem_connComp {V : Type*} [DecidableEq V] (adj : V → Finset V) (S : Finset V)
    {v : V} (hv : v ∈ S) :
    v ∈ connComp adj S v :=
  (mem_connComp adj S v v).mpr ⟨hv, Relation.ReflTransGen.refl⟩

lemma connComp_subset {V : Type*} [DecidableEq V] (adj : V → Finset V) (S : Finset V) (v : V) :
    connComp adj S v ⊆ S :=
  fun _ hw => ((mem_connComp adj S v _).mp hw).1

lemma reflTransGen_in_symm {V : Type*} {adj : V → Finset V}
    (hsymm : ∀ a b, a ∈ adj b → b ∈ adj a) (S : Finset V) {u v : V}
    (h : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ adj a) u v) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ adj a) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hsymm _ _ hbc.2.2⟩ ih

lemma isConnectedCluster_connComp {V : Type*} [DecidableEq V] {adj : V → Finset V}
    (hsymm : ∀ a b, a ∈ adj b → b ∈ adj a) (S : Finset V) {v : V} (hv : v ∈ S) :
    IsConnectedCluster adj (connComp adj S v) := by
  refine ⟨⟨v, self_mem_connComp adj S hv⟩, fun u hu w hw => ?_⟩
  have hvu := ((mem_connComp adj S v u).mp hu).2
  have hvw := ((mem_connComp adj S v w).mp hw).2
  have huw : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ adj a) u w :=
    (reflTransGen_in_symm hsymm S hvu).trans hvw
  have hlift : ∀ {x y : V},
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ adj a) x y →
      x ∈ connComp adj S v →
      Relation.ReflTransGen
        (fun a b => a ∈ connComp adj S v ∧ b ∈ connComp adj S v ∧ b ∈ adj a) x y := by
    intro x y hxy hx
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      rename_i b c
      have hvx := ((mem_connComp adj S v x).mp hx).2
      have hb : b ∈ connComp adj S v :=
        (mem_connComp adj S v b).mpr ⟨hbc.1, hvx.trans hab⟩
      have hc : c ∈ connComp adj S v :=
        (mem_connComp adj S v c).mpr
          ⟨hbc.2.1, (hvx.trans hab).trans (Relation.ReflTransGen.single hbc)⟩
      exact Relation.ReflTransGen.tail ih ⟨hb, hc, hbc.2.2⟩
  exact hlift huw hu

lemma connComp_eq_of_path {V : Type*} [DecidableEq V] {adj : V → Finset V}
    (hsymm : ∀ a b, a ∈ adj b → b ∈ adj a) (S : Finset V) {u v : V}
    (huv : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ adj a) u v) :
    connComp adj S u = connComp adj S v := by
  ext w
  simp only [mem_connComp]
  constructor
  · rintro ⟨hwS, huw⟩
    exact ⟨hwS, (reflTransGen_in_symm hsymm S huv).trans huw⟩
  · rintro ⟨hwS, hvw⟩
    exact ⟨hwS, huv.trans hvw⟩

lemma connComponents_biUnion_id {V : Type*} [DecidableEq V] (adj : V → Finset V) (S : Finset V) :
    (connComponents adj S).biUnion id = S := by
  ext v
  simp only [connComponents, Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨C, ⟨u, _, rfl⟩, hvC⟩
    exact connComp_subset adj S u hvC
  · intro hvS
    exact ⟨connComp adj S v, ⟨v, hvS, rfl⟩, self_mem_connComp adj S hvS⟩

/-- Every plaquette subset `S ⊆ U` avoiding forbidden links `B`
    decomposes into a compatible polymer family `connComponents orderedPlaquetteAdj S`. -/
lemma connComponents_mem_compatibleFamilies (U : Finset OrderedPlaquette) (B : Finset Link)
    {S : Finset OrderedPlaquette}
    (hS : S ⊆ U) (hdisjB : Disjoint (polymerLinks S) B) :
    connComponents orderedPlaquetteAdj S ∈
      compatibleFamilies (polymersOf U) polymerLinks B := by
  rw [mem_compatibleFamilies]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨v, hvS, rfl⟩
    exact (mem_polymersOf U _).mpr
      ⟨(connComp_subset orderedPlaquetteAdj S v).trans hS,
       isConnectedCluster_connComp orderedPlaquetteAdj_symm S hvS⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
    refine hdisjB.mono_left ?_
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (connComp_subset orderedPlaquetteAdj S v)
  · intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.mem_coe] at hC₁ hC₂
    rcases Finset.mem_image.mp hC₁ with ⟨v₁, hv₁S, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨v₂, hv₂S, rfl⟩
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    obtain ⟨p, hp₁, hlp⟩ := Finset.mem_biUnion.mp hl₁
    obtain ⟨q, hq₂, hlq⟩ := Finset.mem_biUnion.mp hl₂
    have hp' := (mem_connComp orderedPlaquetteAdj S v₁ p).mp hp₁
    have hq' := (mem_connComp orderedPlaquetteAdj S v₂ q).mp hq₂
    have hpq : Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ orderedPlaquetteAdj a) p q := by
      by_cases heq : p = q
      · subst heq; exact Relation.ReflTransGen.refl
      · have hadj : q ∈ orderedPlaquetteAdj p :=
          (mem_orderedPlaquetteAdj p q).mpr
            ⟨Ne.symm heq, ⟨l, Finset.mem_inter.mpr ⟨hlp, hlq⟩⟩⟩
        exact Relation.ReflTransGen.single ⟨hp'.1, hq'.1, hadj⟩
    have hv₁v₂ : Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ b ∈ orderedPlaquetteAdj a) v₁ v₂ :=
      (hp'.2.trans hpq).trans (reflTransGen_in_symm orderedPlaquetteAdj_symm S hq'.2)
    exact hne (connComp_eq_of_path orderedPlaquetteAdj_symm S hv₁v₂)

/-- Conversely, flattening any pairwise link-disjoint family `F` of connected plaquette
    clusters and taking connected components recovers `F` identically. -/
lemma connComponents_biUnion_of_compatible
    {F : Finset (Finset OrderedPlaquette)}
    (hconn : ∀ γ ∈ F, IsConnectedCluster orderedPlaquetteAdj γ)
    (hpair : (F : Set (Finset OrderedPlaquette)).Pairwise
      (fun γ₁ γ₂ => Disjoint (polymerLinks γ₁) (polymerLinks γ₂))) :
    connComponents orderedPlaquetteAdj (F.biUnion id) = F := by
  set S := F.biUnion id
  have hcomp_eq : ∀ γ ∈ F, ∀ v ∈ γ, connComp orderedPlaquetteAdj S v = γ := by
    intro γ hγ v hvγ
    have hγP := hconn γ hγ
    ext w
    rw [mem_connComp]
    constructor
    · rintro ⟨_, hpath⟩
      induction hpath with
      | refl => exact hvγ
      | @tail b c _ hbc ih =>
        have hcS : c ∈ S := hbc.2.1
        obtain ⟨γ', hγ'F, hcγ'⟩ := Finset.mem_biUnion.mp hcS
        have heq : γ' = γ := by
          by_contra hne
          have hdisj := hpair hγ'F hγ hne
          have hinter := ((mem_orderedPlaquetteAdj b c).mp hbc.2.2).2
          obtain ⟨l, hl⟩ := hinter
          have hlb : l ∈ plaquetteBoundaryLinks b.1 := (Finset.mem_inter.mp hl).1
          have hlc : l ∈ plaquetteBoundaryLinks c.1 := (Finset.mem_inter.mp hl).2
          exact (Finset.disjoint_left.mp hdisj)
            (Finset.mem_biUnion.mpr ⟨c, hcγ', hlc⟩)
            (Finset.mem_biUnion.mpr ⟨b, ih hbc.1, hlb⟩)
        exact heq ▸ hcγ'
    · intro hwγ
      refine ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hwγ⟩, ?_⟩
      have hpath := hγP.2 v hvγ w hwγ
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact Relation.ReflTransGen.tail (ih hbc.1)
          ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hbc.1⟩,
           Finset.mem_biUnion.mpr ⟨γ, hγ, hbc.2.1⟩, hbc.2.2⟩
  ext γ
  simp only [connComponents, Finset.mem_image]
  constructor
  · rintro ⟨v, hvS, rfl⟩
    obtain ⟨γ₀, hγ₀F, hvγ₀⟩ := Finset.mem_biUnion.mp hvS
    rw [hcomp_eq γ₀ hγ₀F v hvγ₀]
    exact hγ₀F
  · intro hγF
    obtain ⟨v, hvγ⟩ := (hconn γ hγF).1
    exact ⟨v, Finset.mem_biUnion.mpr ⟨γ, hγF, hvγ⟩, hcomp_eq γ hγF v hvγ⟩

lemma biUnion_mem_powerset_disjoint {U : Finset OrderedPlaquette} {B : Finset Link}
    {F : Finset (Finset OrderedPlaquette)}
    (hF : F ∈ compatibleFamilies (polymersOf U) polymerLinks B) :
    F.biUnion id ⊆ U ∧ Disjoint (polymerLinks (F.biUnion id)) B := by
  have hF' := mem_compatibleFamilies.mp hF
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨γ, hγF, hpγ⟩ := Finset.mem_biUnion.mp hp
    exact ((mem_polymersOf U γ).mp (hF'.1 hγF)).1 hpγ
  · rw [Finset.disjoint_left]
    intro l hl hlB
    obtain ⟨p, hp, hlp⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨γ, hγF, hpγ⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.disjoint_left.mp (hF'.2.1 γ hγF))
      (Finset.mem_biUnion.mpr ⟨p, hpγ, hlp⟩) hlB

lemma pairwise_disjoint_of_pairwise_disjoint_polymerLinks
    {F : Finset (Finset OrderedPlaquette)}
    (hpair : (F : Set (Finset OrderedPlaquette)).Pairwise
      (fun γ₁ γ₂ => Disjoint (polymerLinks γ₁) (polymerLinks γ₂))) :
    (F : Set (Finset OrderedPlaquette)).PairwiseDisjoint id := by
  intro γ₁ hγ₁ γ₂ hγ₂ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have hl : (⟨p.1.site, p.1.dir1⟩ : Link) ∈ plaquetteBoundaryLinks p.1 := by
    simp [plaquetteBoundaryLinks]
  exact (Finset.disjoint_left.mp (hpair hγ₁ hγ₂ hne))
    (Finset.mem_biUnion.mpr ⟨p, hp₁, hl⟩)
    (Finset.mem_biUnion.mpr ⟨p, hp₂, hl⟩)

/-! ### Exact 4D Mayer Polymer Activity, Partition Function Identity & Uniform Ratio Bound -/

/-- Complex Mayer plaquette-polymer activity on `SymmetricBox Λ` against any probability
    measure `μ` on `SUN N`. -/
def boxPolymerActivityOfMeasure {N : ℕ} [MeasurableSpace (SUN N)]
    (μ : Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox)
    (γ : Finset OrderedPlaquette) : ℂ :=
  ∫ U : FiniteBoxConfig N Λ,
    (∏ p ∈ γ, (CharacterExpansion.mayerActivity β p.1 (extendBoxConfig U) : ℂ))
    ∂(Measure.pi (fun _ : Λ.boxLinks => μ))

/-- Canonical complex Mayer plaquette-polymer activity on `SymmetricBox Λ` against
    `SUNHaar.sunHaarMeasure N`. -/
def boxPolymerActivity (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (γ : Finset OrderedPlaquette) : ℂ :=
  boxPolymerActivityOfMeasure (SUNHaar.sunHaarMeasure N) β Λ γ

lemma extendBoxConfig_eq_of_agree {N : ℕ} {Λ : SymmetricBox} {L : Finset Link}
    {U V : FiniteBoxConfig N Λ}
    (hUV : ∀ l : Λ.boxLinks, l.1 ∈ L → U l = V l)
    {l : Link} (hl : l ∈ L) :
    extendBoxConfig U l = extendBoxConfig V l := by
  unfold extendBoxConfig
  by_cases hbox : l ∈ Λ.boxLinks
  · simp only [hbox, ↓reduceDIte]
    exact hUV ⟨l, hbox⟩ hl
  · simp [hbox]

lemma mayerActivity_depends_on_boundaryLinks {N : ℕ} (Λ : SymmetricBox) (β : ℝ)
    (p : Plaquette) (U V : FiniteBoxConfig N Λ)
    (hUV : ∀ l : Λ.boxLinks, l.1 ∈ plaquetteBoundaryLinks p → U l = V l) :
    mayerActivity β p (extendBoxConfig U) = mayerActivity β p (extendBoxConfig V) := by
  have hlink : ∀ l ∈ plaquetteBoundaryLinks p, extendBoxConfig U l = extendBoxConfig V l :=
    fun l hl => extendBoxConfig_eq_of_agree hUV hl
  have hhol : plaquetteHolonomy (extendBoxConfig U) p = plaquetteHolonomy (extendBoxConfig V) p := by
    unfold plaquetteHolonomy
    have h1 := hlink ⟨p.site, p.dir1⟩ (by simp [plaquetteBoundaryLinks])
    have h2 := hlink ⟨shiftSite p.site p.dir1, p.dir2⟩ (by simp [plaquetteBoundaryLinks])
    have h3 := hlink ⟨shiftSite p.site p.dir2, p.dir1⟩ (by simp [plaquetteBoundaryLinks])
    have h4 := hlink ⟨p.site, p.dir2⟩ (by simp [plaquetteBoundaryLinks])
    rw [h1, h2, h3, h4]
  unfold mayerActivity wilsonPlaquetteDensity
  rw [hhol]

lemma prod_mayerActivity_depends_on_polymerLinks {N : ℕ} (Λ : SymmetricBox) (β : ℝ)
    (γ : Finset OrderedPlaquette) (U V : FiniteBoxConfig N Λ)
    (hUV : ∀ l : Λ.boxLinks, l.1 ∈ polymerLinks γ → U l = V l) :
    (∏ p ∈ γ, (mayerActivity β p.1 (extendBoxConfig U) : ℂ)) =
      (∏ p ∈ γ, (mayerActivity β p.1 (extendBoxConfig V) : ℂ)) := by
  refine Finset.prod_congr rfl fun p hp => ?_
  exact congrArg Complex.ofReal
    (mayerActivity_depends_on_boundaryLinks Λ β p.1 U V fun l hl =>
      hUV l (Finset.mem_biUnion.mpr ⟨p, hp, hl⟩))

lemma continuous_extendBoxConfig_apply {N : ℕ} (Λ : SymmetricBox) (l : Link) :
    Continuous (fun U : FiniteBoxConfig N Λ => extendBoxConfig U l) := by
  unfold extendBoxConfig
  by_cases hl : l ∈ Λ.boxLinks
  · simp only [hl, ↓reduceDIte]
    exact continuous_apply (⟨l, hl⟩ : Λ.boxLinks)
  · simp only [hl, ↓reduceDIte]
    exact continuous_const

lemma continuous_mayerActivity_box {N : ℕ} (Λ : SymmetricBox) (β : ℝ) (p : Plaquette) :
    Continuous (fun U : FiniteBoxConfig N Λ => mayerActivity β p (extendBoxConfig U)) := by
  have hhol : Continuous (fun U : FiniteBoxConfig N Λ => plaquetteHolonomy (extendBoxConfig U) p) := by
    unfold plaquetteHolonomy
    exact (((continuous_extendBoxConfig_apply Λ _).mul (continuous_extendBoxConfig_apply Λ _)).mul
      (continuous_extendBoxConfig_apply Λ _).inv).mul (continuous_extendBoxConfig_apply Λ _).inv
  unfold mayerActivity wilsonPlaquetteDensity
  exact (Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_const.sub
        (continuous_const.mul
          (Complex.continuous_re.comp ((continuous_trace_sun N).comp hhol)))))).sub continuous_const

lemma continuous_prod_mayerActivity_box {N : ℕ} (Λ : SymmetricBox) (β : ℝ)
    (S : Finset Plaquette) :
    Continuous (fun U : FiniteBoxConfig N Λ =>
      ∏ p ∈ S, (mayerActivity β p (extendBoxConfig U) : ℂ)) :=
  continuous_finsetProd S fun p _ =>
    Complex.continuous_ofReal.comp (continuous_mayerActivity_box Λ β p)

/-- Exact `O(β)^|γ|` norm bound on `boxPolymerActivityOfMeasure` for `N ≥ 2`, `β ≥ 0`. -/
theorem norm_boxPolymerActivityOfMeasure_le {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) (γ : Finset OrderedPlaquette) :
    ‖boxPolymerActivityOfMeasure μ β Λ γ‖ ≤ (2 * β) ^ γ.card := by
  unfold boxPolymerActivityOfMeasure
  have hcont : Continuous (fun U : FiniteBoxConfig N Λ =>
      ‖∏ p ∈ γ, (mayerActivity β p.1 (extendBoxConfig U) : ℂ)‖) :=
    (continuous_finsetProd γ fun p _ =>
      Complex.continuous_ofReal.comp (continuous_mayerActivity_box Λ β p.1)).norm
  have hint : Integrable (fun U : FiniteBoxConfig N Λ =>
      ‖∏ p ∈ γ, (mayerActivity β p.1 (extendBoxConfig U) : ℂ)‖)
      (Measure.pi (fun _ : Λ.boxLinks => μ)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ‖∫ U : FiniteBoxConfig N Λ,
          (∏ p ∈ γ, (mayerActivity β p.1 (extendBoxConfig U) : ℂ))
          ∂(Measure.pi (fun _ : Λ.boxLinks => μ))‖
      ≤ ∫ U : FiniteBoxConfig N Λ,
          ‖∏ p ∈ γ, (mayerActivity β p.1 (extendBoxConfig U) : ℂ)‖
          ∂(Measure.pi (fun _ : Λ.boxLinks => μ)) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U : FiniteBoxConfig N Λ, (2 * β) ^ γ.card
          ∂(Measure.pi (fun _ : Λ.boxLinks => μ)) := by
        refine integral_mono hint (integrable_const _) fun U => ?_
        rw [norm_prod]
        calc ∏ p ∈ γ, ‖(mayerActivity β p.1 (extendBoxConfig U) : ℂ)‖
            ≤ ∏ _p ∈ γ, (2 * β) := by
              have hle : ∀ (s : Finset OrderedPlaquette),
                  ∏ p ∈ s, ‖(mayerActivity β p.1 (extendBoxConfig U) : ℂ)‖ ≤
                    ∏ _p ∈ s, (2 * β) := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert p s' hp ih =>
                  rw [Finset.prod_insert hp, Finset.prod_insert hp]
                  refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                    (by linarith)
                  rw [Complex.norm_real, Real.norm_eq_abs]
                  exact abs_mayerActivity_le hN hβ p.1 (extendBoxConfig U)
              exact hle γ
          _ = (2 * β) ^ γ.card := by rw [Finset.prod_const]
    _ = (2 * β) ^ γ.card := by simp [integral_const, probReal_univ]

/-- Exact `O(β)^|γ|` norm bound on `boxPolymerActivity N β Λ γ` for `N ≥ 2`, `β ≥ 0`. -/
theorem norm_boxPolymerActivity_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) (γ : Finset OrderedPlaquette) :
    ‖boxPolymerActivity N β Λ γ‖ ≤ (2 * β) ^ γ.card :=
  norm_boxPolymerActivityOfMeasure_le hN (SUNHaar.sunHaarMeasure N) hβ Λ γ

/-- **General Connected-Component Polymer Factorization Identity**:
    For any finite set `U` of ordered plaquettes, any forbidden link set `B`, and any weight
    `w : Finset OrderedPlaquette → ℂ` that factorizes over pairwise link-disjoint polymer
    families, the restricted polymer partition function equals the sum of `w S` over all
    subsets `S ⊆ U` avoiding `B`. -/
theorem polymerZ_eq_sum_powerset_disjoint_general
    (U : Finset OrderedPlaquette) (B : Finset Link)
    (w : Finset OrderedPlaquette → ℂ)
    (hmul : ∀ F : Finset (Finset OrderedPlaquette),
      (F : Set (Finset OrderedPlaquette)).Pairwise
        (fun γ₁ γ₂ => Disjoint (polymerLinks γ₁) (polymerLinks γ₂)) →
      w (F.biUnion id) = ∏ γ ∈ F, w γ) :
    polymerZ (polymersOf U) polymerLinks w B =
      ∑ S ∈ U.powerset.filter (fun S => Disjoint (polymerLinks S) B), w S := by
  unfold polymerZ
  refine Finset.sum_nbij (fun F => F.biUnion id) ?_ ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact biUnion_mem_powerset_disjoint hF
  · intro F₁ hF₁ F₂ hF₂ heq
    rw [Finset.mem_coe] at hF₁ hF₂
    have hF₁' := mem_compatibleFamilies.mp hF₁
    have hF₂' := mem_compatibleFamilies.mp hF₂
    dsimp only at heq
    have h1 : connComponents orderedPlaquetteAdj (F₁.biUnion id) = F₁ :=
      connComponents_biUnion_of_compatible
        (fun γ hγ => ((mem_polymersOf U γ).mp (hF₁'.1 hγ)).2) hF₁'.2.2
    have h2 : connComponents orderedPlaquetteAdj (F₂.biUnion id) = F₂ :=
      connComponents_biUnion_of_compatible
        (fun γ hγ => ((mem_polymersOf U γ).mp (hF₂'.1 hγ)).2) hF₂'.2.2
    rw [← h1, ← h2, heq]
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
    exact ⟨connComponents orderedPlaquetteAdj S,
      Finset.mem_coe.mpr (connComponents_mem_compatibleFamilies U B hS.1 hS.2),
      connComponents_biUnion_id orderedPlaquetteAdj S⟩
  · intro F hF
    have hF' := mem_compatibleFamilies.mp hF
    exact (hmul F hF'.2.2).symm

/-- **Exact Restricted Polymer Partition Function Identity**:
    For every forbidden link set `B : Finset Link`, `polymerZ ... B` equals the sum of
    integrated Mayer products over all plaquette subsets `S ⊆ boxOrderedPlaquettes Λ`
    whose boundary links avoid `B`. -/
theorem polymerZ_eq_sum_powerset_disjoint_of_measure {N : ℕ}
    [MeasurableSpace (SUN N)] (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    (β : ℝ) (Λ : SymmetricBox) (B : Finset Link) :
    polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μ β Λ) B =
      ∑ S ∈ (boxOrderedPlaquettes Λ).powerset.filter (fun S => Disjoint (polymerLinks S) B),
        boxPolymerActivityOfMeasure μ β Λ S := by
  refine polymerZ_eq_sum_powerset_disjoint_general (boxOrderedPlaquettes Λ) B
    (boxPolymerActivityOfMeasure μ β Λ) fun F hpair => ?_
  have hdisj_sets : (F : Set (Finset OrderedPlaquette)).PairwiseDisjoint id :=
    pairwise_disjoint_of_pairwise_disjoint_polymerLinks hpair
  unfold boxPolymerActivityOfMeasure
  have hprod : ∀ U : FiniteBoxConfig N Λ,
      (∏ p ∈ F.biUnion id, (mayerActivity β p.1 (extendBoxConfig U) : ℂ)) =
        ∏ γ ∈ F, (∏ p ∈ γ, (mayerActivity β p.1 (extendBoxConfig U) : ℂ)) :=
    fun U => Finset.prod_biUnion hdisj_sets
  simp_rw [hprod]
  exact integral_finset_prod_of_pairwise_disjoint_support_of_measure μ Λ F polymerLinks
    hpair
    (fun γ U => ∏ p ∈ γ, (mayerActivity β p.1 (extendBoxConfig U) : ℂ))
    (fun γ _ => prod_mayerActivity_depends_on_polymerLinks Λ β γ)

/-- **Exact Mayer-to-Polymer Partition Function Identity** (general Borel probability measure):
    `(boxWilsonPartitionFn μ β Λ : ℂ) = polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μ β Λ) ∅`. -/
theorem boxWilsonPartitionFn_eq_polymerZ_of_measure {N : ℕ}
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    (β : ℝ) (Λ : SymmetricBox) :
    (boxWilsonPartitionFn μ β Λ : ℂ) =
      polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μ β Λ) ∅ := by
  rw [polymerZ_eq_sum_powerset_disjoint_of_measure μ β Λ ∅]
  have hfilter :
      (boxOrderedPlaquettes Λ).powerset.filter (fun S => Disjoint (polymerLinks S) ∅) =
        (boxOrderedPlaquettes Λ).powerset := by
    ext S
    simp
  rw [hfilter]
  unfold boxWilsonPartitionFn
  have hofReal :
      ((∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U
          ∂(Measure.pi (fun _ : Λ.boxLinks => μ)) : ℝ) : ℂ) =
        ∫ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U : ℂ)
          ∂(Measure.pi (fun _ : Λ.boxLinks => μ)) :=
    (integral_ofReal (f := fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U)
      (μ := Measure.pi (fun _ : Λ.boxLinks => μ))).symm
  rw [hofReal]
  have hexpand : ∀ U : FiniteBoxConfig N Λ,
      (boxWilsonWeight β Λ U : ℂ) =
        ∑ S ∈ Λ.boxPlaquettes.powerset,
          ∏ p ∈ S, (mayerActivity β p (extendBoxConfig U) : ℂ) := by
    intro U
    rw [boxWilsonWeight_eq_mayer_expansion Λ β U]
    push_cast
    rfl
  simp_rw [hexpand]
  rw [integral_finsetSum Λ.boxPlaquettes.powerset fun S _ =>
    (continuous_prod_mayerActivity_box Λ β S).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  -- Reindex `S ∈ Λ.boxPlaquettes.powerset` by `T ∈ (boxOrderedPlaquettes Λ).powerset` via `Subtype.val`.
  symm
  refine Finset.sum_nbij (fun T => T.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨q, hqT, rfl⟩
    exact (mem_boxOrderedPlaquettes Λ q).mp (hT hqT)
  · intro T₁ _ T₂ _ heq
    dsimp only at heq
    ext q
    have hmem : q.1 ∈ T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
        q.1 ∈ T₂.map ⟨Subtype.val, Subtype.val_injective⟩ := by rw [heq]
    simpa [Finset.mem_map] using hmem
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powerset] at hS
    let T : Finset OrderedPlaquette :=
      S.attach.map
        ⟨fun ⟨p, hp⟩ => ⟨p, isOrderedPlaquette_of_mem_boxPlaquettes Λ (hS hp)⟩,
         fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
    refine ⟨T, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powerset]
      intro q hq
      rcases Finset.mem_map.mp hq with ⟨⟨p, hp⟩, _, rfl⟩
      exact (mem_boxOrderedPlaquettes Λ _).mpr (hS hp)
    · ext p
      simp only [T, Finset.mem_map, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
        exact hq
      · intro hp
        exact ⟨⟨p, isOrderedPlaquette_of_mem_boxPlaquettes Λ (hS hp)⟩, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
  · intro T _
    unfold boxPolymerActivityOfMeasure
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [Finset.prod_map]
    rfl

/-- **Exact Mayer-to-Polymer Partition Function Identity** on `SUNHaar.sunHaarMeasure N`:
    `(boxWilsonPartitionFn (sunHaarMeasure N) β Λ : ℂ) = polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivity N β Λ) ∅`. -/
theorem boxWilsonPartitionFn_eq_polymerZ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ) =
      polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivity N β Λ) ∅ :=
  boxWilsonPartitionFn_eq_polymerZ_of_measure (SUNHaar.sunHaarMeasure N) β Λ

/-- **Gap `YM-KP02` (`Stmt_4DPlaquettePolymerConvergence`)**:
    Uniform 4D `SU(N)` plaquette-polymer Kotecký–Preiss convergence across all `N ≥ 2` and
    all finite symmetric 4D boxes `Λ`:
    (1) Every polymer `γ ∈ boxPolymers Λ` has nonempty link support of size `≤ 4 * γ.card`.
    (2) There exist explicit universal constants `a > 0` (`1 / 4`) and `β_KP > 0` (`1 / 4000`)
        such that for all `N ≥ 2`, all `SymmetricBox Λ`, and all `0 < β < β_KP`:
        - Every polymer activity `z` with `‖z γ‖ ≤ (2 * β) ^ γ.card` satisfies the exact
          Kotecký–Preiss convergence bound at every link `l : Link`.
        - The exact Mayer plaquette-polymer activity `boxPolymerActivity N β Λ` obeys
          `‖boxPolymerActivity N β Λ γ‖ ≤ (2 * β) ^ γ.card`.
        - `(boxWilsonPartitionFn (sunHaarMeasure N) β Λ : ℂ)` equals
          `polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivity N β Λ) ∅` and is nonzero.
        - For every link exclusion set `D : Finset Link`,
          `‖polymerZ ... D / (boxWilsonPartitionFn ... : ℂ)‖ ≤ exp (a * D.card)`. -/
def Stmt_4DPlaquettePolymerConvergence : Prop :=
  (∀ (Λ : SymmetricBox) (γ : Finset OrderedPlaquette),
    γ ∈ boxPolymers Λ →
      (polymerLinks γ).Nonempty ∧ (polymerLinks γ).card ≤ 4 * γ.card) ∧
  (∃ a β_KP : ℝ, 0 < a ∧ 0 < β_KP ∧
    ∀ (N : ℕ), 2 ≤ N →
      ∀ (Λ : SymmetricBox) (β : ℝ), 0 < β → β < β_KP →
        (∀ (z : Finset OrderedPlaquette → ℂ),
          (∀ γ ∈ boxPolymers Λ, ‖z γ‖ ≤ (2 * β) ^ γ.card) →
          ∀ l : Link,
            ∑ γ ∈ (boxPolymers Λ).filter (fun γ => l ∈ polymerLinks γ),
              ‖z γ‖ * Real.exp (a * ((polymerLinks γ).card : ℝ)) ≤ Real.exp a - 1) ∧
        (∀ γ ∈ boxPolymers Λ, ‖boxPolymerActivity N β Λ γ‖ ≤ (2 * β) ^ γ.card) ∧
        ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ) =
          polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivity N β Λ) ∅) ∧
        ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ) ≠ 0) ∧
        (∀ D : Finset Link,
          ‖polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivity N β Λ) D /
            (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ)‖ ≤
            Real.exp (a * (D.card : ℝ))))

/-- Explicit uniform ratio bound for arbitrary forbidden sets `B D : Finset Link` and
    any Borel probability measure `μ` on `SUN N` (directly ready for `YM-S02` and `YM-S03`). -/
theorem polymerZ_ratio_bound_of_measure {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    (Λ : SymmetricBox) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ kpBetaThreshold)
    (B D : Finset Link) :
    polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μ β Λ) B ≠ 0 ∧
    ‖polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μ β Λ) (B ∪ D) /
      polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μ β Λ) B‖ ≤
      Real.exp (kpDecayParam * (D.card : ℝ)) := by
  have hact : ∀ γ ∈ boxPolymers Λ,
      ‖boxPolymerActivityOfMeasure μ β Λ γ‖ ≤ (2 * β) ^ γ.card :=
    fun γ _ => norm_boxPolymerActivityOfMeasure_le hN μ hβ0 Λ γ
  have hKP : ∀ l : Link,
      ∑ γ ∈ (boxPolymers Λ).filter (fun γ => l ∈ polymerLinks γ),
        ‖boxPolymerActivityOfMeasure μ β Λ γ‖ *
          Real.exp (kpDecayParam * ((polymerLinks γ).card : ℝ)) ≤
          Real.exp kpDecayParam - 1 :=
    polymer_kp_bound_of_le_inv2000 Λ (2 * β) (by linarith)
      (by unfold kpBetaThreshold at hβ; linarith) _ hact
  exact kotecky_preiss_ratio_bound (boxPolymers Λ) polymerLinks
    (fun _ hγ => polymerLinks_nonempty_of_mem_boxPolymers hγ)
    (boxPolymerActivityOfMeasure μ β Λ) kpDecayParam
    (by unfold kpDecayParam; norm_num) hKP B D

/-- Proof of **YM-KP02** (`Stmt_4DPlaquettePolymerConvergence`). -/
theorem plaquette_polymer_convergence_4D : Stmt_4DPlaquettePolymerConvergence := by
  refine ⟨fun Λ γ hγ => ⟨polymerLinks_nonempty_of_mem_boxPolymers hγ, polymerLinks_card_le γ⟩,
    kpDecayParam, kpBetaThreshold,
    by unfold kpDecayParam; norm_num,
    by unfold kpBetaThreshold; norm_num, ?_⟩
  intro N hN Λ β hβ0 hβlt
  have hKP_any : ∀ (z : Finset OrderedPlaquette → ℂ),
      (∀ γ ∈ boxPolymers Λ, ‖z γ‖ ≤ (2 * β) ^ γ.card) →
      ∀ l : Link,
        ∑ γ ∈ (boxPolymers Λ).filter (fun γ => l ∈ polymerLinks γ),
          ‖z γ‖ * Real.exp (kpDecayParam * ((polymerLinks γ).card : ℝ)) ≤
            Real.exp kpDecayParam - 1 :=
    fun z hz l => polymer_kp_bound_of_le_inv2000 Λ (2 * β) (by linarith)
      (by unfold kpBetaThreshold at hβlt; linarith) z hz l
  have hact : ∀ γ ∈ boxPolymers Λ, ‖boxPolymerActivity N β Λ γ‖ ≤ (2 * β) ^ γ.card :=
    fun γ _ => norm_boxPolymerActivity_le hN hβ0.le Λ γ
  have hZeq : (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ) =
      polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivity N β Λ) ∅ :=
    boxWilsonPartitionFn_eq_polymerZ N β Λ
  have hratio0 := polymerZ_ratio_bound_of_measure hN (SUNHaar.sunHaarMeasure N) Λ hβ0.le hβlt.le ∅
  have hact_eq : boxPolymerActivity N β Λ =
      boxPolymerActivityOfMeasure (SUNHaar.sunHaarMeasure N) β Λ :=
    funext fun _ => rfl
  refine ⟨hKP_any, hact, hZeq, ?_, fun D => ?_⟩
  · rw [hZeq, hact_eq]
    exact (hratio0 ∅).1
  · rw [hZeq, hact_eq]
    simpa [Finset.empty_union] using (hratio0 D).2

end YangMillsMassGap.Research.PolymerCluster
