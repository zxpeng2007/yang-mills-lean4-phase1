import YangMillsMassGap.Defs
import YangMillsMassGap.Research.BalabanSmallField
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.SUNHaar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 4D Block-Spin Discrete Bochner–Weitzenböck Decoupling & Gauge Coercivity (`YM-W509`)

This module establishes the foundational weak-coupling quadratic coercivity theory for the
linearized 4D `SU(N)` Wilson gauge action on any finite hypercubic block `B_L = [0, L]^4 ⊂ ℤ⁴`
(`L ≥ 1`, `N ≥ 1`), with free boundary conditions:

1. **Positive-Semidefiniteness & Exact Quadratic Form**:
   `0 ≤ linearizedWilsonAction L A` and
   `linearizedWilsonAction L A = blockInner L A (blockGaugeLaplacian L A)`,
   where `blockGaugeLaplacian L = d₁^* d₁` is the self-adjoint block gauge Laplacian.
2. **Exact 4D Discrete Poincaré Lemma (`ker d₁ = im d₀`)**:
   For `su(N)`-valued link fields `A`, `linearizedWilsonAction L A = 0` if and only if
   `A = d0Block L χ` for some `su(N)`-valued site potential `χ`, constructed explicitly via
   path integration along the complete axial spanning tree `axialSpanningTree L`.
3. **Exact Free-BC Discrete Bochner–Weitzenböck Decoupling & Sharp Landau Coercivity**:
   On `[0, L]^4`, the Hodge Laplacian energy `Q_L(A) + ‖d₀^* A‖_F²` decouples identically
   across link directions `μ ∈ Fin 4` into 1D Dirichlet energies plus transverse 1D Neumann
   energies, with every off-diagonal cross-term cancelling identically even at all free
   boundaries. Splitting each 1D Dirichlet interval at `m = (L + 1) / 2` yields sharp Landau
   coercivity `((2 : ℝ) / (m * (m + 1))) * ∑ l, frobNormSq (A l) ≤ linearizedWilsonAction L A`
   for every field satisfying `d0AdjBlock L A = 0` (`≥ 1` at `L = 2`).
4. **Complete Tree-Axial Gauge Coercivity**:
   For every link field `A` vanishing on `axialSpanningTree L`, canonical 3-stage plaquette
   telescoping yields
   `((1 : ℝ) / (3 * L^2 * (L + 1)^2)) * ∑ l, frobNormSq (A l) ≤ linearizedWilsonAction L A`
   (`≥ 1 / 108` at `L = 2`).
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap

namespace YangMillsMassGap.Research.BalabanLaplacian

/-! ## Section 1: 4D Hypercubic Block Geometry `[0, L]^4` -/

/-- Shift a lattice site `x` backward by `-e_μ`. -/
def unshiftSite (x : Site) (μ : Fin 4) : Site :=
  fun ν => x ν - unitStep μ ν

/-- Construct a 4D lattice site from four explicit integer coordinates. -/
def mkSite (x0 x1 x2 x3 : ℤ) : Site :=
  fun i =>
    match i with
    | 0 => x0
    | 1 => x1
    | 2 => x2
    | 3 => x3

@[simp] lemma mkSite_0 (x0 x1 x2 x3 : ℤ) : mkSite x0 x1 x2 x3 0 = x0 := rfl
@[simp] lemma mkSite_1 (x0 x1 x2 x3 : ℤ) : mkSite x0 x1 x2 x3 1 = x1 := rfl
@[simp] lemma mkSite_2 (x0 x1 x2 x3 : ℤ) : mkSite x0 x1 x2 x3 2 = x2 := rfl
@[simp] lemma mkSite_3 (x0 x1 x2 x3 : ℤ) : mkSite x0 x1 x2 x3 3 = x3 := rfl

lemma mkSite_eta (x : Site) : mkSite (x 0) (x 1) (x 2) (x 3) = x := by
  funext i
  fin_cases i <;> rfl

lemma shiftSite_apply_same (x : Site) (μ : Fin 4) : shiftSite x μ μ = x μ + 1 := by
  simp [shiftSite, unitStep]

lemma shiftSite_apply_ne (x : Site) {μ ν : Fin 4} (h : ν ≠ μ) : shiftSite x μ ν = x ν := by
  simp [shiftSite, unitStep, h]

lemma unshiftSite_apply_same (x : Site) (μ : Fin 4) : unshiftSite x μ μ = x μ - 1 := by
  simp [unshiftSite, unitStep]

lemma unshiftSite_apply_ne (x : Site) {μ ν : Fin 4} (h : ν ≠ μ) : unshiftSite x μ ν = x ν := by
  simp [unshiftSite, unitStep, h]

lemma shiftSite_unshiftSite (x : Site) (μ : Fin 4) : shiftSite (unshiftSite x μ) μ = x := by
  funext ν
  simp [shiftSite, unshiftSite]

lemma unshiftSite_shiftSite (x : Site) (μ : Fin 4) : unshiftSite (shiftSite x μ) μ = x := by
  funext ν
  simp [shiftSite, unshiftSite]

lemma shiftSite_comm (x : Site) (μ ν : Fin 4) :
    shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ := by
  funext α
  simp [shiftSite]
  ring

lemma unshiftSite_comm (x : Site) (μ ν : Fin 4) :
    unshiftSite (unshiftSite x μ) ν = unshiftSite (unshiftSite x ν) μ := by
  funext α
  simp [unshiftSite]
  ring

lemma shiftSite_unshiftSite_comm (x : Site) (μ ν : Fin 4) :
    shiftSite (unshiftSite x μ) ν = unshiftSite (shiftSite x ν) μ := by
  funext α
  simp [shiftSite, unshiftSite]
  ring

lemma shiftSite_mkSite_0 (x0 x1 x2 x3 : ℤ) :
    shiftSite (mkSite x0 x1 x2 x3) 0 = mkSite (x0 + 1) x1 x2 x3 := by
  funext i
  fin_cases i <;> simp [shiftSite, unitStep, mkSite]

lemma shiftSite_mkSite_1 (x0 x1 x2 x3 : ℤ) :
    shiftSite (mkSite x0 x1 x2 x3) 1 = mkSite x0 (x1 + 1) x2 x3 := by
  funext i
  fin_cases i <;> simp [shiftSite, unitStep, mkSite]

lemma shiftSite_mkSite_2 (x0 x1 x2 x3 : ℤ) :
    shiftSite (mkSite x0 x1 x2 x3) 2 = mkSite x0 x1 (x2 + 1) x3 := by
  funext i
  fin_cases i <;> simp [shiftSite, unitStep, mkSite]

lemma shiftSite_mkSite_3 (x0 x1 x2 x3 : ℤ) :
    shiftSite (mkSite x0 x1 x2 x3) 3 = mkSite x0 x1 x2 (x3 + 1) := by
  funext i
  fin_cases i <;> simp [shiftSite, unitStep, mkSite]

/-- All sites in the 4D hypercubic block `B_L = [0, L]^4 ⊂ ℤ⁴`. -/
def blockSites (L : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (0 : ℤ) (L : ℤ)

/-- All oriented nearest-neighbor links with both endpoints inside `blockSites L`. -/
def blockLinks (L : ℕ) : Finset Link :=
  ((blockSites L ×ˢ (Finset.univ : Finset (Fin 4))).image fun p => Link.mk p.1 p.2).filter
    fun l => shiftSite l.site l.dir ∈ blockSites L

/-- All positively ordered elementary plaquettes `(x, μ, ν)` (`μ < ν`) whose four corners
    lie inside `blockSites L`. -/
def blockPlaquettes (L : ℕ) : Finset Plaquette :=
  ((blockSites L ×ˢ (Finset.univ : Finset { q : Fin 4 × Fin 4 // q.1 < q.2 })).image fun s =>
      Plaquette.mk s.1 s.2.1.1 s.2.1.2 (ne_of_lt s.2.2)).filter
    fun p =>
      shiftSite p.site p.dir1 ∈ blockSites L ∧
      shiftSite p.site p.dir2 ∈ blockSites L ∧
      shiftSite (shiftSite p.site p.dir1) p.dir2 ∈ blockSites L

/-- Predicate characterizing links belonging to the complete axial spanning tree rooted at `0`:
    `μ = 0` everywhere; `μ = 1` on `x₀ = 0`; `μ = 2` on `x₀ = x₁ = 0`; `μ = 3` on `x₀ = x₁ = x₂ = 0`. -/
def isAxialTreeLink (l : Link) : Prop :=
  ∀ ν : Fin 4, ν < l.dir → l.site ν = 0

lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; left; rfl
  | 3 => right; right; right; rfl
  | n + 4 => omega

instance : DecidablePred isAxialTreeLink := fun _ =>
  Fintype.decidableForallFintype

/-- Complete axial spanning tree `T_L ⊆ blockLinks L` rooted at the origin `0 ∈ B_L`. -/
def axialSpanningTree (L : ℕ) : Finset Link :=
  (blockLinks L).filter isAxialTreeLink

lemma mem_blockSites_iff {L : ℕ} {x : Site} :
    x ∈ blockSites L ↔ ∀ μ : Fin 4, 0 ≤ x μ ∧ x μ ≤ (L : ℤ) := by
  simp [blockSites, Fintype.mem_piFinset, Finset.mem_Icc]

lemma mem_blockLinks_iff {L : ℕ} {l : Link} :
    l ∈ blockLinks L ↔ l.site ∈ blockSites L ∧ shiftSite l.site l.dir ∈ blockSites L := by
  unfold blockLinks
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨⟨x, μ⟩, hx, rfl⟩, hsh⟩
    exact ⟨hx, hsh⟩
  · rintro ⟨hx, hsh⟩
    exact ⟨⟨(l.site, l.dir), hx, by cases l; rfl⟩, hsh⟩

lemma mem_blockSites_site_of_mem_blockLinks {L : ℕ} {l : Link} (hl : l ∈ blockLinks L) :
    l.site ∈ blockSites L :=
  (mem_blockLinks_iff.mp hl).1

lemma mem_blockSites_shift_of_mem_blockLinks {L : ℕ} {l : Link} (hl : l ∈ blockLinks L) :
    shiftSite l.site l.dir ∈ blockSites L :=
  (mem_blockLinks_iff.mp hl).2

lemma mem_blockLinks_iff_lt {L : ℕ} {l : Link} :
    l ∈ blockLinks L ↔ l.site ∈ blockSites L ∧ l.site l.dir < (L : ℤ) := by
  rw [mem_blockLinks_iff]
  constructor
  · rintro ⟨hx, hsh⟩
    refine ⟨hx, ?_⟩
    have hle := (mem_blockSites_iff.mp hsh l.dir).2
    rw [shiftSite_apply_same] at hle
    omega
  · rintro ⟨hx, hlt⟩
    refine ⟨hx, mem_blockSites_iff.mpr fun α => ?_⟩
    have hα := mem_blockSites_iff.mp hx α
    by_cases h : α = l.dir
    · subst h
      rw [shiftSite_apply_same]
      omega
    · rw [shiftSite_apply_ne _ h]
      exact hα

lemma mem_blockSites_shift_of_lt {L : ℕ} {x : Site} {μ : Fin 4}
    (hx : x ∈ blockSites L) (hlt : x μ < (L : ℤ)) :
    shiftSite x μ ∈ blockSites L :=
  mem_blockSites_shift_of_mem_blockLinks (l := ⟨x, μ⟩) (mem_blockLinks_iff_lt.mpr ⟨hx, hlt⟩)

lemma mem_blockLinks_unshift_iff {L : ℕ} {x : Site} {μ : Fin 4} (hx : x ∈ blockSites L) :
    Link.mk (unshiftSite x μ) μ ∈ blockLinks L ↔ 1 ≤ x μ := by
  rw [mem_blockLinks_iff]
  dsimp only
  rw [shiftSite_unshiftSite]
  constructor
  · rintro ⟨hu, _⟩
    have h0 := (mem_blockSites_iff.mp hu μ).1
    rw [unshiftSite_apply_same] at h0
    omega
  · intro h1
    refine ⟨mem_blockSites_iff.mpr fun α => ?_, hx⟩
    have hα := mem_blockSites_iff.mp hx α
    by_cases h : α = μ
    · subst h
      rw [unshiftSite_apply_same]
      omega
    · rw [unshiftSite_apply_ne _ h]
      exact hα

lemma mem_blockPlaquettes_iff {L : ℕ} {p : Plaquette} :
    p ∈ blockPlaquettes L ↔
      p.dir1 < p.dir2 ∧
      p.site ∈ blockSites L ∧
      shiftSite p.site p.dir1 ∈ blockSites L ∧
      shiftSite p.site p.dir2 ∈ blockSites L ∧
      shiftSite (shiftSite p.site p.dir1) p.dir2 ∈ blockSites L := by
  unfold blockPlaquettes
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩, hx, rfl⟩, h1, h2, h12⟩
    exact ⟨hlt, hx, h1, h2, h12⟩
  · rintro ⟨hlt, hx, h1, h2, h12⟩
    refine ⟨⟨(p.site, ⟨(p.dir1, p.dir2), hlt⟩), hx, ?_⟩, h1, h2, h12⟩
    cases p
    rfl

lemma mem_blockPlaquettes_iff_lt {L : ℕ} {p : Plaquette} :
    p ∈ blockPlaquettes L ↔
      p.dir1 < p.dir2 ∧ p.site ∈ blockSites L ∧
      p.site p.dir1 < (L : ℤ) ∧ p.site p.dir2 < (L : ℤ) := by
  rw [mem_blockPlaquettes_iff]
  constructor
  · rintro ⟨hlt, hx, h1, h2, _⟩
    have h1' := (mem_blockSites_iff.mp h1 p.dir1).2
    have h2' := (mem_blockSites_iff.mp h2 p.dir2).2
    rw [shiftSite_apply_same] at h1' h2'
    exact ⟨hlt, hx, by omega, by omega⟩
  · rintro ⟨hlt, hx, hd1, hd2⟩
    have h1 : shiftSite p.site p.dir1 ∈ blockSites L :=
      mem_blockSites_shift_of_lt hx hd1
    have h2 : shiftSite p.site p.dir2 ∈ blockSites L :=
      mem_blockSites_shift_of_lt hx hd2
    have h12 : shiftSite (shiftSite p.site p.dir1) p.dir2 ∈ blockSites L := by
      refine mem_blockSites_iff.mpr fun α => ?_
      have hα := mem_blockSites_iff.mp hx α
      have hne : p.dir1 ≠ p.dir2 := ne_of_lt hlt
      by_cases hα2 : α = p.dir2
      · subst hα2
        rw [shiftSite_apply_same, shiftSite_apply_ne _ hne.symm]
        omega
      · rw [shiftSite_apply_ne _ hα2]
        by_cases hα1 : α = p.dir1
        · subst hα1
          rw [shiftSite_apply_same]
          omega
        · rw [shiftSite_apply_ne _ hα1]
          exact hα
    exact ⟨hlt, hx, h1, h2, h12⟩

lemma plaq_link1_mem {L : ℕ} {p : Plaquette} (hp : p ∈ blockPlaquettes L) :
    Link.mk p.site p.dir1 ∈ blockLinks L := by
  rcases mem_blockPlaquettes_iff.mp hp with ⟨_, hx, h1, _, _⟩
  exact mem_blockLinks_iff.mpr ⟨hx, h1⟩

lemma plaq_link2_mem {L : ℕ} {p : Plaquette} (hp : p ∈ blockPlaquettes L) :
    Link.mk (shiftSite p.site p.dir1) p.dir2 ∈ blockLinks L := by
  rcases mem_blockPlaquettes_iff.mp hp with ⟨_, _, h1, _, h12⟩
  exact mem_blockLinks_iff.mpr ⟨h1, h12⟩

lemma plaq_link3_mem {L : ℕ} {p : Plaquette} (hp : p ∈ blockPlaquettes L) :
    Link.mk (shiftSite p.site p.dir2) p.dir1 ∈ blockLinks L := by
  rcases mem_blockPlaquettes_iff.mp hp with ⟨_, _, _, h2, h12⟩
  refine mem_blockLinks_iff.mpr ⟨h2, ?_⟩
  rw [shiftSite_comm]
  exact h12

lemma plaq_link4_mem {L : ℕ} {p : Plaquette} (hp : p ∈ blockPlaquettes L) :
    Link.mk p.site p.dir2 ∈ blockLinks L := by
  rcases mem_blockPlaquettes_iff.mp hp with ⟨_, hx, _, h2, _⟩
  exact mem_blockLinks_iff.mpr ⟨hx, h2⟩

lemma mem_axialSpanningTree_iff {L : ℕ} {l : Link} :
    l ∈ axialSpanningTree L ↔ l ∈ blockLinks L ∧ isAxialTreeLink l := by
  simp [axialSpanningTree]

/-! ## Section 2: Frobenius Inner Product & Matrix-Valued Cochain Operators -/

/-- Real Hilbert–Schmidt / Frobenius inner product `⟨X, Y⟩_F = Re Tr(X† Y)` on `M_N(ℂ)`. -/
def frobInner {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (Matrix.trace (star X * Y)).re

lemma frobInner_eq_sum_re_im {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner X Y =
      ∑ i : Fin N, ∑ j : Fin N, ((X i j).re * (Y i j).re + (X i j).im * (Y i j).im) := by
  unfold frobInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]

lemma frobNormSq_eq_sum_re_im {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    BalabanSmallField.frobNormSq X =
      ∑ i : Fin N, ∑ j : Fin N, ((X i j).re ^ 2 + (X i j).im ^ 2) := by
  unfold BalabanSmallField.frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma frobInner_self {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    frobInner X X = BalabanSmallField.frobNormSq X := by
  rw [frobInner_eq_sum_re_im, frobNormSq_eq_sum_re_im]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma frobNormSq_eq_zero_iff {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    BalabanSmallField.frobNormSq X = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [frobNormSq_eq_sum_re_im] at h
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        ∑ j : Fin N, ((X i j).re ^ 2 + (X i j).im ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => by positivity).mp h
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp
      (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hre : (X i j).re = 0 := by nlinarith [sq_nonneg (X i j).re, sq_nonneg (X i j).im]
    have him : (X i j).im = 0 := by nlinarith [sq_nonneg (X i j).re, sq_nonneg (X i j).im]
    exact Complex.ext hre him
  · rintro rfl
    simp [BalabanSmallField.frobNormSq]

lemma frobInner_comm {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner X Y = frobInner Y X := by
  rw [frobInner_eq_sum_re_im, frobInner_eq_sum_re_im]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma frobInner_zero_left {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (0 : Matrix (Fin N) (Fin N) ℂ) Y = 0 := by
  simp [frobInner]

lemma frobInner_zero_right {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    frobInner X (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  simp [frobInner]

lemma frobInner_add_left {N : ℕ} (X₁ X₂ Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (X₁ + X₂) Y = frobInner X₁ Y + frobInner X₂ Y := by
  simp [frobInner, Matrix.add_mul]

lemma frobInner_add_right {N : ℕ} (X Y₁ Y₂ : Matrix (Fin N) (Fin N) ℂ) :
    frobInner X (Y₁ + Y₂) = frobInner X Y₁ + frobInner X Y₂ := by
  simp [frobInner, Matrix.mul_add]

lemma frobInner_sub_left {N : ℕ} (X₁ X₂ Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (X₁ - X₂) Y = frobInner X₁ Y - frobInner X₂ Y := by
  simp [frobInner, Matrix.sub_mul]

lemma frobInner_sub_right {N : ℕ} (X Y₁ Y₂ : Matrix (Fin N) (Fin N) ℂ) :
    frobInner X (Y₁ - Y₂) = frobInner X Y₁ - frobInner X Y₂ := by
  simp [frobInner, Matrix.mul_sub]

lemma frobInner_sum_right {N : ℕ} {ι : Type*} (s : Finset ι)
    (X : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner X (∑ k ∈ s, f k) = ∑ k ∈ s, frobInner X (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobInner_add_right, ih, Finset.sum_insert ha]

/-- Zero-extension of a block link field `A : blockLinks L → M_N(ℂ)` to all of `Link`. -/
def extendBlockField {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    Link → Matrix (Fin N) (Fin N) ℂ :=
  fun l => if hl : l ∈ blockLinks L then A ⟨l, hl⟩ else 0

lemma extendBlockField_mem {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    {l : Link} (hl : l ∈ blockLinks L) :
    extendBlockField L A l = A ⟨l, hl⟩ := by
  simp [extendBlockField, hl]

lemma extendBlockField_not_mem {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    {l : Link} (hl : l ∉ blockLinks L) :
    extendBlockField L A l = 0 := by
  simp [extendBlockField, hl]

/-- Discrete exterior derivative `d₀ : 0-cochains → 1-cochains` on `B_L`:
    `(d₀ χ)(x, μ) = χ(x + e_μ) - χ(x)`. -/
def d0Block {N : ℕ} (L : ℕ) (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    blockLinks L → Matrix (Fin N) (Fin N) ℂ :=
  fun l =>
    χ ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩ -
    χ ⟨l.1.site, mem_blockSites_site_of_mem_blockLinks l.2⟩

/-- Discrete linearized curvature `d₁ : 1-cochains → 2-cochains` on `B_L`:
    `(d₁ A)(x, μ, ν) = A(x, μ) + A(x + e_μ, ν) - A(x + e_ν, μ) - A(x, ν)`. -/
def d1Block {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    blockPlaquettes L → Matrix (Fin N) (Fin N) ℂ :=
  fun p =>
    let e := extendBlockField L A
    e ⟨p.1.site, p.1.dir1⟩ +
    e ⟨shiftSite p.1.site p.1.dir1, p.1.dir2⟩ -
    e ⟨shiftSite p.1.site p.1.dir2, p.1.dir1⟩ -
    e ⟨p.1.site, p.1.dir2⟩

/-- Discrete divergence `d₀^* : 1-cochains → 0-cochains` on `B_L` with free boundary conditions:
    `(d₀^* A)(x) = ∑_{μ : Fin 4} (A(x - e_μ, μ) - A(x, μ))` (restricted to links inside `B_L`). -/
def d0AdjBlock {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    blockSites L → Matrix (Fin N) (Fin N) ℂ :=
  fun x =>
    let e := extendBlockField L A
    ∑ μ : Fin 4, (e ⟨unshiftSite x.1 μ, μ⟩ - e ⟨x.1, μ⟩)

/-- Adjoint exterior derivative `d₁^* : 2-cochains → 1-cochains` on `B_L`. -/
def d1AdjBlock {N : ℕ} (L : ℕ) (F : blockPlaquettes L → Matrix (Fin N) (Fin N) ℂ) :
    blockLinks L → Matrix (Fin N) (Fin N) ℂ :=
  fun l =>
    ∑ p : blockPlaquettes L,
      ((if l.1 = ⟨p.1.site, p.1.dir1⟩ then F p else 0) +
       (if l.1 = ⟨shiftSite p.1.site p.1.dir1, p.1.dir2⟩ then F p else 0) -
       (if l.1 = ⟨shiftSite p.1.site p.1.dir2, p.1.dir1⟩ then F p else 0) -
       (if l.1 = ⟨p.1.site, p.1.dir2⟩ then F p else 0))

/-- Block gauge Laplacian `Δ_block = d₁^* d₁` on `B_L`. -/
def blockGaugeLaplacian {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    blockLinks L → Matrix (Fin N) (Fin N) ℂ :=
  d1AdjBlock L (d1Block L A)

/-- Real Frobenius inner product on 1-cochains `blockLinks L → M_N(ℂ)`. -/
def blockInner {N : ℕ} (L : ℕ) (A B : blockLinks L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ l : blockLinks L, frobInner (A l) (B l)

/-- Linearized Wilson quadratic action `Q_L(A) = ∑_{p ∈ P(B_L)} ‖(d₁ A)_p‖_F²`. -/
def linearizedWilsonAction {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ p : blockPlaquettes L, BalabanSmallField.frobNormSq (d1Block L A p)

/-! ### Part 1: Positive-Semidefiniteness, Adjointness, and Quadratic Form Identity -/

theorem linearizedWilsonAction_nonneg {N : ℕ} (L : ℕ)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ linearizedWilsonAction L A :=
  Finset.sum_nonneg fun _ _ => BalabanSmallField.frobNormSq_nonneg _

lemma sum_blockLinks_ite_frobInner {N : ℕ} (L : ℕ)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) (l₀ : Link) (X : Matrix (Fin N) (Fin N) ℂ) :
    (∑ l : blockLinks L, frobInner (A l) (if l.1 = l₀ then X else 0)) =
      frobInner (extendBlockField L A l₀) X := by
  by_cases hl : l₀ ∈ blockLinks L
  · rw [extendBlockField_mem L A hl]
    have hrewrite :
        (∑ l : blockLinks L, frobInner (A l) (if l.1 = l₀ then X else 0)) =
          ∑ l : blockLinks L, if l = ⟨l₀, hl⟩ then frobInner (A l) X else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases heq : l = ⟨l₀, hl⟩
      · subst heq; simp
      · have hne : l.1 ≠ l₀ := fun h => heq (Subtype.ext h)
        simp [heq, hne, frobInner_zero_right]
    rw [hrewrite, Finset.sum_ite_eq']
    simp
  · rw [extendBlockField_not_mem L A hl, frobInner_zero_left]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hne : l.1 ≠ l₀ := fun h => hl (h ▸ l.2)
    simp [hne, frobInner_zero_right]

/-- Exact adjoint identity `⟨A, d₁^* F⟩_F = ⟨d₁ A, F⟩_F` on `B_L`. -/
theorem blockInner_d1AdjBlock {N : ℕ} (L : ℕ)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (F : blockPlaquettes L → Matrix (Fin N) (Fin N) ℂ) :
    blockInner L A (d1AdjBlock L F) =
      ∑ p : blockPlaquettes L, frobInner (d1Block L A p) (F p) := by
  unfold blockInner d1AdjBlock
  simp only [frobInner_sum_right, frobInner_add_right, frobInner_sub_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_blockLinks_ite_frobInner]
  simp only [d1Block, frobInner_sub_left, frobInner_add_left]

/-- Exact quadratic form identity `Q_L(A) = ⟨A, Δ_block A⟩_F`. -/
theorem linearizedWilsonAction_eq_blockInner {N : ℕ} (L : ℕ)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    linearizedWilsonAction L A = blockInner L A (blockGaugeLaplacian L A) := by
  unfold linearizedWilsonAction blockGaugeLaplacian
  rw [blockInner_d1AdjBlock]
  refine Finset.sum_congr rfl fun p _ => (frobInner_self (d1Block L A p)).symm

/-- Symmetry of the block gauge Laplacian `Δ_block = d₁^* d₁`. -/
theorem blockGaugeLaplacian_symm {N : ℕ} (L : ℕ)
    (A B : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    blockInner L A (blockGaugeLaplacian L B) = blockInner L (blockGaugeLaplacian L A) B := by
  unfold blockGaugeLaplacian
  rw [blockInner_d1AdjBlock]
  have hcomm : blockInner L (d1AdjBlock L (d1Block L A)) B =
      blockInner L B (d1AdjBlock L (d1Block L A)) := by
    unfold blockInner
    exact Finset.sum_congr rfl fun l _ => frobInner_comm _ _
  rw [hcomm, blockInner_d1AdjBlock]
  exact Finset.sum_congr rfl fun p _ => frobInner_comm _ _

/-! ## Section 3: Scalar Cochain Operators & Entrywise Complex-to-Real Bridge -/

/-- Zero-extension of a real scalar link field `a : blockLinks L → ℝ` to all of `Link`. -/
def extendScalar (L : ℕ) (a : blockLinks L → ℝ) : Link → ℝ :=
  fun l => if hl : l ∈ blockLinks L then a ⟨l, hl⟩ else 0

lemma extendScalar_mem (L : ℕ) (a : blockLinks L → ℝ) {l : Link} (hl : l ∈ blockLinks L) :
    extendScalar L a l = a ⟨l, hl⟩ := by
  simp [extendScalar, hl]

lemma extendScalar_not_mem (L : ℕ) (a : blockLinks L → ℝ) {l : Link} (hl : l ∉ blockLinks L) :
    extendScalar L a l = 0 := by
  simp [extendScalar, hl]

/-- Scalar discrete curvature `F(x, μ, ν) = e(x, μ) + e(x + e_μ, ν) - e(x + e_ν, μ) - e(x, ν)`. -/
def curvScalar (L : ℕ) (a : blockLinks L → ℝ) (x : Site) (μ ν : Fin 4) : ℝ :=
  let e := extendScalar L a
  e ⟨x, μ⟩ + e ⟨shiftSite x μ, ν⟩ - e ⟨shiftSite x ν, μ⟩ - e ⟨x, ν⟩

/-- Scalar linearized curvature `d₁ a` on `blockPlaquettes L`. -/
def d1Scalar (L : ℕ) (a : blockLinks L → ℝ) (p : blockPlaquettes L) : ℝ :=
  curvScalar L a p.1.site p.1.dir1 p.1.dir2

/-- Scalar free-BC discrete divergence `d₀^* a` on `blockSites L`. -/
def d0AdjScalar (L : ℕ) (a : blockLinks L → ℝ) (x : blockSites L) : ℝ :=
  let e := extendScalar L a
  ∑ μ : Fin 4, (e ⟨unshiftSite x.1 μ, μ⟩ - e ⟨x.1, μ⟩)

/-- Scalar linearized Wilson quadratic action `∑_p (d₁ a(p))²`. -/
def scalarWilsonAction (L : ℕ) (a : blockLinks L → ℝ) : ℝ :=
  ∑ p : blockPlaquettes L, (d1Scalar L a p) ^ 2

/-- Scalar squared `ℓ²` norm `∑_l a(l)²`. -/
def scalarNormSq (L : ℕ) (a : blockLinks L → ℝ) : ℝ :=
  ∑ l : blockLinks L, (a l) ^ 2

/-- Real part of matrix entry `(i, j)` of a matrix-valued link field. -/
def entryRe {N : ℕ} {L : ℕ} (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    blockLinks L → ℝ :=
  fun l => (A l i j).re

/-- Imaginary part of matrix entry `(i, j)` of a matrix-valued link field. -/
def entryIm {N : ℕ} {L : ℕ} (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    blockLinks L → ℝ :=
  fun l => (A l i j).im

lemma extendBlockField_entry_re {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (l : Link) :
    (extendBlockField L A l i j).re = extendScalar L (entryRe A i j) l := by
  by_cases hl : l ∈ blockLinks L
  · simp [extendBlockField, extendScalar, entryRe, hl]
  · simp [extendBlockField, extendScalar, hl]

lemma extendBlockField_entry_im {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (l : Link) :
    (extendBlockField L A l i j).im = extendScalar L (entryIm A i j) l := by
  by_cases hl : l ∈ blockLinks L
  · simp [extendBlockField, extendScalar, entryIm, hl]
  · simp [extendBlockField, extendScalar, hl]

lemma d1Block_entry_re {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (p : blockPlaquettes L) :
    (d1Block L A p i j).re = d1Scalar L (entryRe A i j) p := by
  simp [d1Block, d1Scalar, curvScalar, extendBlockField_entry_re]

lemma d1Block_entry_im {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (p : blockPlaquettes L) :
    (d1Block L A p i j).im = d1Scalar L (entryIm A i j) p := by
  simp [d1Block, d1Scalar, curvScalar, extendBlockField_entry_im]

lemma d0AdjBlock_entry_re {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (x : blockSites L) :
    (d0AdjBlock L A x i j).re = d0AdjScalar L (entryRe A i j) x := by
  simp [d0AdjBlock, d0AdjScalar, Matrix.sum_apply, Complex.re_sum, extendBlockField_entry_re]

lemma d0AdjBlock_entry_im {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) (x : blockSites L) :
    (d0AdjBlock L A x i j).im = d0AdjScalar L (entryIm A i j) x := by
  simp [d0AdjBlock, d0AdjScalar, Matrix.sum_apply, Complex.im_sum, extendBlockField_entry_im]

lemma linearizedWilsonAction_eq_sum_scalar {N : ℕ} (L : ℕ)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    linearizedWilsonAction L A =
      ∑ i : Fin N, ∑ j : Fin N,
        (scalarWilsonAction L (entryRe A i j) + scalarWilsonAction L (entryIm A i j)) := by
  unfold linearizedWilsonAction scalarWilsonAction
  simp_rw [frobNormSq_eq_sum_re_im, d1Block_entry_re, d1Block_entry_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_add_distrib]

lemma sum_frobNormSq_eq_sum_scalar {N : ℕ} (L : ℕ)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    (∑ l : blockLinks L, BalabanSmallField.frobNormSq (A l)) =
      ∑ i : Fin N, ∑ j : Fin N,
        (scalarNormSq L (entryRe A i j) + scalarNormSq L (entryIm A i j)) := by
  unfold scalarNormSq entryRe entryIm
  simp_rw [frobNormSq_eq_sum_re_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_add_distrib]

/-! ## Section 4: Exact Free-BC Discrete Bochner–Weitzenböck Identity & Sharp Landau Coercivity -/

/-- Set of base sites `x ∈ B_L` for `(μ, ν)`-plaquettes (`x μ < L` and `x ν < L`). -/
def plaqSites (L : ℕ) (μ ν : Fin 4) : Finset Site :=
  (blockSites L).filter fun x => x μ < (L : ℤ) ∧ x ν < (L : ℤ)

/-- 1D Dirichlet energy along direction `μ` on `[0, L]^4` (with zero exterior links). -/
def dirichletEnergy1D (L : ℕ) (μ : Fin 4) (a : blockLinks L → ℝ) : ℝ :=
  let e := extendScalar L a
  ∑ y ∈ blockSites L, (e ⟨unshiftSite y μ, μ⟩ - e ⟨y, μ⟩) ^ 2

/-- Sum of all transverse 1D Neumann energies across distinct link/difference directions `μ ≠ ν`. -/
def neumannTransverseEnergy (L : ℕ) (a : blockLinks L → ℝ) : ℝ :=
  let e := extendScalar L a
  ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
    ∑ x ∈ plaqSites L q.1.1 q.1.2,
      ((e ⟨shiftSite x q.1.2, q.1.1⟩ - e ⟨x, q.1.1⟩) ^ 2 +
       (e ⟨shiftSite x q.1.1, q.1.2⟩ - e ⟨x, q.1.2⟩) ^ 2)

lemma neumannTransverseEnergy_nonneg (L : ℕ) (a : blockLinks L → ℝ) :
    0 ≤ neumannTransverseEnergy L a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma sum_lt_pairs_fin4 (h : Fin 4 → Fin 4 → ℝ) :
    (∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 }, h q.1.1 q.1.2) =
      h 0 1 + h 0 2 + h 0 3 + h 1 2 + h 1 3 + h 2 3 := by
  have h1 :
      (∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 }, h q.1.1 q.1.2) =
        ∑ p : Fin 4 × Fin 4, if p.1 < p.2 then h p.1 p.2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun q => q.1)
      (fun p => if hp : p.1 < p.2 then ⟨p, hp⟩ else ⟨(0, 1), by decide⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro q _
      simp [q.2]
    · intro p _
      exact Finset.mem_univ _
    · intro q _
      simp [q.2]
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp [hlt]
    · intro q _
      rfl
  rw [h1, Fintype.sum_prod_type]
  simp [Fin.sum_univ_four]
  ring

lemma sq_sum_fin4 (f : Fin 4 → ℝ) :
    (∑ μ : Fin 4, f μ) ^ 2 =
      (∑ μ : Fin 4, (f μ) ^ 2) +
        2 * ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 }, f q.1.1 * f q.1.2 := by
  rw [sum_lt_pairs_fin4 (fun μ ν => f μ * f ν)]
  simp only [Fin.sum_univ_four]
  ring

lemma sum_blockPlaquettes_eq (L : ℕ) (f : Plaquette → ℝ) :
    (∑ p : blockPlaquettes L, f p.1) =
      ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
        ∑ x ∈ plaqSites L q.1.1 q.1.2,
          f ⟨x, q.1.1, q.1.2, ne_of_lt q.2⟩ := by
  have hsig :
      (∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
        ∑ x ∈ plaqSites L q.1.1 q.1.2, f ⟨x, q.1.1, q.1.2, ne_of_lt q.2⟩) =
      ∑ s ∈ (Finset.univ : Finset { q : Fin 4 × Fin 4 // q.1 < q.2 }).sigma
          (fun q => plaqSites L q.1.1 q.1.2),
        f ⟨s.2, s.1.1.1, s.1.1.2, ne_of_lt s.1.2⟩ :=
    Finset.sum_sigma' (Finset.univ : Finset { q : Fin 4 × Fin 4 // q.1 < q.2 })
      (fun q => plaqSites L q.1.1 q.1.2)
      (fun q x => f ⟨x, q.1.1, q.1.2, ne_of_lt q.2⟩)
  rw [Finset.sum_coe_sort (blockPlaquettes L) f, hsig]
  refine Finset.sum_nbij'
    (fun p =>
      if hp : p.dir1 < p.dir2 then ⟨⟨(p.dir1, p.dir2), hp⟩, p.site⟩
      else ⟨⟨(0, 1), by decide⟩, p.site⟩)
    (fun s => Plaquette.mk s.2 s.1.1.1 s.1.1.2 (ne_of_lt s.1.2))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases mem_blockPlaquettes_iff_lt.mp hp with ⟨hlt, hx, hd1, hd2⟩
    simp only [hlt, ↓reduceDIte, Finset.mem_sigma, Finset.mem_univ, true_and, plaqSites,
      Finset.mem_filter]
    exact ⟨hx, hd1, hd2⟩
  · intro s hs
    have hmem : s.2 ∈ plaqSites L s.1.1.1 s.1.1.2 := (Finset.mem_sigma.mp hs).2
    rcases Finset.mem_filter.mp hmem with ⟨hx, hd1, hd2⟩
    exact mem_blockPlaquettes_iff_lt.mpr ⟨s.1.2, hx, hd1, hd2⟩
  · intro p hp
    have hlt : p.dir1 < p.dir2 := (mem_blockPlaquettes_iff_lt.mp hp).1
    simp only [hlt, ↓reduceDIte]
  · intro s _
    simp only [s.1.2, ↓reduceDIte]
  · intro p hp
    have hlt : p.dir1 < p.dir2 := (mem_blockPlaquettes_iff_lt.mp hp).1
    simp only [hlt, ↓reduceDIte]

/-- Exact free-BC off-diagonal cross-term cancellation for any distinct directions `μ ≠ ν`:
    every cross-term between `μ` and `ν` in `∑_y (d₀^* a(y))²` matches the corresponding
    cross-term in `Q_L(a)` identically, including at all boundaries of `[0, L]^4`. -/
lemma cross_term_cancellation (L : ℕ) (a : blockLinks L → ℝ) (μ ν : Fin 4) (hne : μ ≠ ν) :
    (∑ y ∈ blockSites L,
      (extendScalar L a ⟨unshiftSite y μ, μ⟩ - extendScalar L a ⟨y, μ⟩) *
      (extendScalar L a ⟨unshiftSite y ν, ν⟩ - extendScalar L a ⟨y, ν⟩)) =
    ∑ x ∈ plaqSites L μ ν,
      (extendScalar L a ⟨shiftSite x ν, μ⟩ - extendScalar L a ⟨x, μ⟩) *
      (extendScalar L a ⟨shiftSite x μ, ν⟩ - extendScalar L a ⟨x, ν⟩) := by
  set e := extendScalar L a
  have h1 :
      (∑ y ∈ blockSites L, e ⟨unshiftSite y μ, μ⟩ * e ⟨unshiftSite y ν, ν⟩) =
        ∑ x ∈ plaqSites L μ ν, e ⟨shiftSite x ν, μ⟩ * e ⟨shiftSite x μ, ν⟩ := by
    let S₁ : Finset Site := (blockSites L).filter fun y => 1 ≤ y μ ∧ 1 ≤ y ν
    have hsub :
        (∑ y ∈ S₁, e ⟨unshiftSite y μ, μ⟩ * e ⟨unshiftSite y ν, ν⟩) =
          ∑ y ∈ blockSites L, e ⟨unshiftSite y μ, μ⟩ * e ⟨unshiftSite y ν, ν⟩ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
      simp only [S₁, Finset.mem_filter, hy, true_and, not_and_or] at hnot
      rcases hnot with hμ | hν
      · have hnotL : Link.mk (unshiftSite y μ) μ ∉ blockLinks L := by
          rw [mem_blockLinks_unshift_iff hy]
          exact hμ
        simp [e, extendScalar_not_mem L a hnotL]
      · have hnotL : Link.mk (unshiftSite y ν) ν ∉ blockLinks L := by
          rw [mem_blockLinks_unshift_iff hy]
          exact hν
        simp [e, extendScalar_not_mem L a hnotL]
    rw [← hsub]
    refine Finset.sum_nbij'
      (fun y => unshiftSite (unshiftSite y ν) μ)
      (fun x => shiftSite (shiftSite x μ) ν)
      ?_ ?_ ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, hμ, hν⟩
      have hB : unshiftSite (unshiftSite y ν) μ ∈ blockSites L := by
        refine mem_blockSites_iff.mpr fun α => ?_
        have hα := mem_blockSites_iff.mp hyB α
        by_cases hαμ : α = μ
        · subst hαμ
          rw [unshiftSite_apply_same, unshiftSite_apply_ne _ hne]
          omega
        · rw [unshiftSite_apply_ne _ hαμ]
          by_cases hαν : α = ν
          · subst hαν
            rw [unshiftSite_apply_same]
            omega
          · rw [unshiftSite_apply_ne _ hαν]
            exact hα
      refine Finset.mem_filter.mpr ⟨hB, ?_, ?_⟩
      · have hle := (mem_blockSites_iff.mp hyB μ).2
        rw [unshiftSite_apply_same, unshiftSite_apply_ne _ hne]
        omega
      · have hle := (mem_blockSites_iff.mp hyB ν).2
        rw [unshiftSite_apply_ne _ hne.symm, unshiftSite_apply_same]
        omega
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hμ, hν⟩
      have hB : shiftSite (shiftSite x μ) ν ∈ blockSites L := by
        refine mem_blockSites_iff.mpr fun α => ?_
        have hα := mem_blockSites_iff.mp hxB α
        by_cases hαν : α = ν
        · subst hαν
          rw [shiftSite_apply_same, shiftSite_apply_ne _ hne.symm]
          omega
        · rw [shiftSite_apply_ne _ hαν]
          by_cases hαμ : α = μ
          · subst hαμ
            rw [shiftSite_apply_same]
            omega
          · rw [shiftSite_apply_ne _ hαμ]
            exact hα
      refine Finset.mem_filter.mpr ⟨hB, ?_, ?_⟩
      · have h0 := (mem_blockSites_iff.mp hxB μ).1
        rw [shiftSite_apply_ne _ hne, shiftSite_apply_same]
        omega
      · have h0 := (mem_blockSites_iff.mp hxB ν).1
        rw [shiftSite_apply_same, shiftSite_apply_ne _ hne.symm]
        omega
    · intro y _
      rw [shiftSite_unshiftSite, shiftSite_unshiftSite]
    · intro x _
      rw [unshiftSite_shiftSite, unshiftSite_shiftSite]
    · intro y _
      have heq1 : shiftSite (unshiftSite (unshiftSite y ν) μ) ν = unshiftSite y μ := by
        rw [shiftSite_unshiftSite_comm, shiftSite_unshiftSite]
      have heq2 : shiftSite (unshiftSite (unshiftSite y ν) μ) μ = unshiftSite y ν := by
        rw [shiftSite_unshiftSite]
      rw [heq1, heq2]
  have h2 :
      (∑ y ∈ blockSites L, e ⟨unshiftSite y μ, μ⟩ * e ⟨y, ν⟩) =
        ∑ x ∈ plaqSites L μ ν, e ⟨x, μ⟩ * e ⟨shiftSite x μ, ν⟩ := by
    let S₂ : Finset Site := (blockSites L).filter fun y => 1 ≤ y μ ∧ y ν < (L : ℤ)
    have hsub :
        (∑ y ∈ S₂, e ⟨unshiftSite y μ, μ⟩ * e ⟨y, ν⟩) =
          ∑ y ∈ blockSites L, e ⟨unshiftSite y μ, μ⟩ * e ⟨y, ν⟩ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
      simp only [S₂, Finset.mem_filter, hy, true_and, not_and_or] at hnot
      rcases hnot with hμ | hν
      · have hnotL : Link.mk (unshiftSite y μ) μ ∉ blockLinks L := by
          rw [mem_blockLinks_unshift_iff hy]
          exact hμ
        simp [e, extendScalar_not_mem L a hnotL]
      · have hnotL : Link.mk y ν ∉ blockLinks L := by
          rw [mem_blockLinks_iff_lt]
          exact fun h => hν h.2
        simp [e, extendScalar_not_mem L a hnotL]
    rw [← hsub]
    refine Finset.sum_nbij' (fun y => unshiftSite y μ) (fun x => shiftSite x μ) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, hμ, hν⟩
      have hB : unshiftSite y μ ∈ blockSites L :=
        mem_blockSites_site_of_mem_blockLinks ((mem_blockLinks_unshift_iff hyB).mpr hμ)
      refine Finset.mem_filter.mpr ⟨hB, ?_, ?_⟩
      · have hle := (mem_blockSites_iff.mp hyB μ).2
        rw [unshiftSite_apply_same]
        omega
      · rw [unshiftSite_apply_ne _ hne.symm]
        exact hν
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hμ, hν⟩
      have hB : shiftSite x μ ∈ blockSites L :=
        mem_blockSites_shift_of_lt hxB hμ
      refine Finset.mem_filter.mpr ⟨hB, ?_, ?_⟩
      · have h0 := (mem_blockSites_iff.mp hxB μ).1
        rw [shiftSite_apply_same]
        omega
      · rw [shiftSite_apply_ne _ hne.symm]
        exact hν
    · intro y _
      exact shiftSite_unshiftSite y μ
    · intro x _
      exact unshiftSite_shiftSite x μ
    · intro y _
      rw [shiftSite_unshiftSite]
  have h3 :
      (∑ y ∈ blockSites L, e ⟨y, μ⟩ * e ⟨unshiftSite y ν, ν⟩) =
        ∑ x ∈ plaqSites L μ ν, e ⟨shiftSite x ν, μ⟩ * e ⟨x, ν⟩ := by
    let S₃ : Finset Site := (blockSites L).filter fun y => y μ < (L : ℤ) ∧ 1 ≤ y ν
    have hsub :
        (∑ y ∈ S₃, e ⟨y, μ⟩ * e ⟨unshiftSite y ν, ν⟩) =
          ∑ y ∈ blockSites L, e ⟨y, μ⟩ * e ⟨unshiftSite y ν, ν⟩ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
      simp only [S₃, Finset.mem_filter, hy, true_and, not_and_or] at hnot
      rcases hnot with hμ | hν
      · have hnotL : Link.mk y μ ∉ blockLinks L := by
          rw [mem_blockLinks_iff_lt]
          exact fun h => hμ h.2
        simp [e, extendScalar_not_mem L a hnotL]
      · have hnotL : Link.mk (unshiftSite y ν) ν ∉ blockLinks L := by
          rw [mem_blockLinks_unshift_iff hy]
          exact hν
        simp [e, extendScalar_not_mem L a hnotL]
    rw [← hsub]
    refine Finset.sum_nbij' (fun y => unshiftSite y ν) (fun x => shiftSite x ν) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, hμ, hν⟩
      have hB : unshiftSite y ν ∈ blockSites L :=
        mem_blockSites_site_of_mem_blockLinks ((mem_blockLinks_unshift_iff hyB).mpr hν)
      refine Finset.mem_filter.mpr ⟨hB, ?_, ?_⟩
      · rw [unshiftSite_apply_ne _ hne]
        exact hμ
      · have hle := (mem_blockSites_iff.mp hyB ν).2
        rw [unshiftSite_apply_same]
        omega
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hμ, hν⟩
      have hB : shiftSite x ν ∈ blockSites L :=
        mem_blockSites_shift_of_lt hxB hν
      refine Finset.mem_filter.mpr ⟨hB, ?_, ?_⟩
      · rw [shiftSite_apply_ne _ hne]
        exact hμ
      · have h0 := (mem_blockSites_iff.mp hxB ν).1
        rw [shiftSite_apply_same]
        omega
    · intro y _
      exact shiftSite_unshiftSite y ν
    · intro x _
      exact unshiftSite_shiftSite x ν
    · intro y _
      rw [shiftSite_unshiftSite]
  have h4 :
      (∑ y ∈ blockSites L, e ⟨y, μ⟩ * e ⟨y, ν⟩) =
        ∑ x ∈ plaqSites L μ ν, e ⟨x, μ⟩ * e ⟨x, ν⟩ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
    simp only [plaqSites, Finset.mem_filter, hy, true_and, not_and_or] at hnot
    rcases hnot with hμ | hν
    · have hnotL : Link.mk y μ ∉ blockLinks L := by
        rw [mem_blockLinks_iff_lt]
        exact fun h => hμ h.2
      simp [e, extendScalar_not_mem L a hnotL]
    · have hnotL : Link.mk y ν ∉ blockLinks L := by
        rw [mem_blockLinks_iff_lt]
        exact fun h => hν h.2
      simp [e, extendScalar_not_mem L a hnotL]
  have hlhs :
      (∑ y ∈ blockSites L, (e ⟨unshiftSite y μ, μ⟩ - e ⟨y, μ⟩) *
        (e ⟨unshiftSite y ν, ν⟩ - e ⟨y, ν⟩)) =
      (∑ y ∈ blockSites L, e ⟨unshiftSite y μ, μ⟩ * e ⟨unshiftSite y ν, ν⟩) -
      (∑ y ∈ blockSites L, e ⟨unshiftSite y μ, μ⟩ * e ⟨y, ν⟩) -
      (∑ y ∈ blockSites L, e ⟨y, μ⟩ * e ⟨unshiftSite y ν, ν⟩) +
      (∑ y ∈ blockSites L, e ⟨y, μ⟩ * e ⟨y, ν⟩) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hrhs :
      (∑ x ∈ plaqSites L μ ν, (e ⟨shiftSite x ν, μ⟩ - e ⟨x, μ⟩) *
        (e ⟨shiftSite x μ, ν⟩ - e ⟨x, ν⟩)) =
      (∑ x ∈ plaqSites L μ ν, e ⟨shiftSite x ν, μ⟩ * e ⟨shiftSite x μ, ν⟩) -
      (∑ x ∈ plaqSites L μ ν, e ⟨x, μ⟩ * e ⟨shiftSite x μ, ν⟩) -
      (∑ x ∈ plaqSites L μ ν, e ⟨shiftSite x ν, μ⟩ * e ⟨x, ν⟩) +
      (∑ x ∈ plaqSites L μ ν, e ⟨x, μ⟩ * e ⟨x, ν⟩) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hlhs, hrhs, h1, h2, h3, h4]

/-- **Exact Free-BC Discrete Bochner–Weitzenböck Identity** on `B_L = [0, L]^4`:
    `Q_L(a) + ‖d₀^* a‖² = ∑_μ E_Dir^(μ)(a_μ) + ∑_{μ ≠ ν} E_Neu^(ν)(a_μ)`. -/
theorem bochner_weitzenbock_scalar (L : ℕ) (a : blockLinks L → ℝ) :
    scalarWilsonAction L a + ∑ y : blockSites L, (d0AdjScalar L a y) ^ 2 =
      (∑ μ : Fin 4, dirichletEnergy1D L μ a) + neumannTransverseEnergy L a := by
  set e := extendScalar L a
  have hQ :
      scalarWilsonAction L a =
        neumannTransverseEnergy L a -
          2 * ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
            ∑ x ∈ plaqSites L q.1.1 q.1.2,
              (e ⟨shiftSite x q.1.2, q.1.1⟩ - e ⟨x, q.1.1⟩) *
              (e ⟨shiftSite x q.1.1, q.1.2⟩ - e ⟨x, q.1.2⟩) := by
    unfold scalarWilsonAction d1Scalar neumannTransverseEnergy
    rw [sum_blockPlaquettes_eq L (fun p => (curvScalar L a p.site p.dir1 p.dir2) ^ 2)]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold curvScalar
    dsimp only [e]
    ring
  have hDiv :
      (∑ y : blockSites L, (d0AdjScalar L a y) ^ 2) =
        (∑ μ : Fin 4, dirichletEnergy1D L μ a) +
          2 * ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
            ∑ y ∈ blockSites L,
              (e ⟨unshiftSite y q.1.1, q.1.1⟩ - e ⟨y, q.1.1⟩) *
              (e ⟨unshiftSite y q.1.2, q.1.2⟩ - e ⟨y, q.1.2⟩) := by
    have hattach :
        (∑ y : blockSites L, (d0AdjScalar L a y) ^ 2) =
          ∑ y ∈ blockSites L, (∑ μ : Fin 4, (e ⟨unshiftSite y μ, μ⟩ - e ⟨y, μ⟩)) ^ 2 := by
      unfold d0AdjScalar
      exact Finset.sum_coe_sort (blockSites L)
        (fun y => (∑ μ : Fin 4, (e ⟨unshiftSite y μ, μ⟩ - e ⟨y, μ⟩)) ^ 2)
    rw [hattach]
    simp_rw [sq_sum_fin4]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      rfl
    · congr 1
      rw [Finset.sum_comm]
  have hcross :
      (∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
        ∑ y ∈ blockSites L,
          (e ⟨unshiftSite y q.1.1, q.1.1⟩ - e ⟨y, q.1.1⟩) *
          (e ⟨unshiftSite y q.1.2, q.1.2⟩ - e ⟨y, q.1.2⟩)) =
      ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
        ∑ x ∈ plaqSites L q.1.1 q.1.2,
          (e ⟨shiftSite x q.1.2, q.1.1⟩ - e ⟨x, q.1.1⟩) *
          (e ⟨shiftSite x q.1.1, q.1.2⟩ - e ⟨x, q.1.2⟩) :=
    Finset.sum_congr rfl fun q _ => cross_term_cancellation L a q.1.1 q.1.2 (ne_of_lt q.2)
  rw [hQ, hDiv, hcross]
  ring

/-! ### 1D Dirichlet Poincaré Inequality & Sharp Landau Coercivity -/

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g
  simpa using h

lemma sum_Icc_nat_cast (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ) = ((n : ℝ) * ((n : ℝ) + 1)) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    push_cast
    ring

lemma sum_Ico_sub_succ (F : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (F (r + 1) - F r) = F b - F a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    simp
  | succ k ih =>
    by_cases h : a ≤ k
    · rw [Finset.sum_Ico_succ_top h, ih h]
      ring
    · have ha : a = k + 1 := by omega
      subst ha
      simp

/-- Sharp 1D Dirichlet Poincaré inequality on `{1, ..., L}` (`L ≥ 1`) by splitting at
    `m = (L + 1) / 2` into disjoint left and right halves. -/
lemma poincare_1d_dirichlet (L : ℕ) (hL : 1 ≤ L) (F : ℕ → ℝ)
    (h0 : F 0 = 0) (hEnd : F (L + 1) = 0) :
    let m : ℕ := (L + 1) / 2
    ∑ j ∈ Finset.Icc 1 L, (F j) ^ 2 ≤
      (((m : ℝ) * ((m : ℝ) + 1)) / 2) *
        ∑ r ∈ Finset.range (L + 1), (F (r + 1) - F r) ^ 2 := by
  intro m
  have hm_ge : 1 ≤ m := by omega
  have hm_le : m ≤ L := by omega
  have hLm_le : L - m ≤ m := by omega
  let d : ℕ → ℝ := fun r => (F (r + 1) - F r) ^ 2
  have hd_nn : ∀ r, 0 ≤ d r := fun r => sq_nonneg _
  have hsplit : Finset.Icc 1 L = Finset.Icc 1 m ∪ Finset.Icc (m + 1) L := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) L) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Left half: `1 ≤ j ≤ m`
  have hleft :
      ∑ j ∈ Finset.Icc 1 m, (F j) ^ 2 ≤
        (((m : ℝ) * ((m : ℝ) + 1)) / 2) * ∑ r ∈ Finset.range m, d r := by
    have hterm : ∀ j ∈ Finset.Icc 1 m, (F j) ^ 2 ≤ (j : ℝ) * ∑ r ∈ Finset.range m, d r := by
      intro j hj
      have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
      have htel : F j = ∑ r ∈ Finset.range j, (F (r + 1) - F r) := by
        rw [Finset.sum_range_sub F j, h0, sub_zero]
      rw [htel]
      have hcs := sq_sum_le_card_mul_sum_sq (Finset.range j) (fun r => F (r + 1) - F r)
      rw [Finset.card_range] at hcs
      have hsub : ∑ r ∈ Finset.range j, d r ≤ ∑ r ∈ Finset.range m, d r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj_le) (fun r _ _ => hd_nn r)
      exact le_trans hcs (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg j))
    calc ∑ j ∈ Finset.Icc 1 m, (F j) ^ 2
        ≤ ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * ∑ r ∈ Finset.range m, d r :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.Icc 1 m, (j : ℝ)) * ∑ r ∈ Finset.range m, d r := by
          rw [← Finset.sum_mul]
      _ = (((m : ℝ) * ((m : ℝ) + 1)) / 2) * ∑ r ∈ Finset.range m, d r := by
          rw [sum_Icc_nat_cast]
  -- Right half: `m + 1 ≤ j ≤ L`
  have hright :
      ∑ j ∈ Finset.Icc (m + 1) L, (F j) ^ 2 ≤
        (((m : ℝ) * ((m : ℝ) + 1)) / 2) * ∑ r ∈ Finset.Ico (m + 1) (L + 1), d r := by
    have hterm : ∀ j ∈ Finset.Icc (m + 1) L,
        (F j) ^ 2 ≤ ((L + 1 - j : ℕ) : ℝ) * ∑ r ∈ Finset.Ico (m + 1) (L + 1), d r := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      have htel : -F j = ∑ r ∈ Finset.Ico j (L + 1), (F (r + 1) - F r) := by
        rw [sum_Ico_sub_succ F (by omega), hEnd, zero_sub]
      have hsq : (F j) ^ 2 = (-F j) ^ 2 := by ring
      rw [hsq, htel]
      have hcs := sq_sum_le_card_mul_sum_sq (Finset.Ico j (L + 1)) (fun r => F (r + 1) - F r)
      rw [Nat.card_Ico] at hcs
      have hsub : ∑ r ∈ Finset.Ico j (L + 1), d r ≤ ∑ r ∈ Finset.Ico (m + 1) (L + 1), d r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hj1 le_rfl)
          (fun r _ _ => hd_nn r)
      exact le_trans hcs (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
    have hwt :
        ∑ j ∈ Finset.Icc (m + 1) L, ((L + 1 - j : ℕ) : ℝ) =
          ∑ t ∈ Finset.Icc 1 (L - m), (t : ℝ) := by
      refine Finset.sum_nbij' (fun j => L + 1 - j) (fun t => L + 1 - t) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        omega
      · intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
        omega
      · intro _ _
        rfl
    have hwt_le : ∑ t ∈ Finset.Icc 1 (L - m), (t : ℝ) ≤ ((m : ℝ) * ((m : ℝ) + 1)) / 2 := by
      rw [sum_Icc_nat_cast]
      have hcast : ((L - m : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hLm_le
      nlinarith
    have hnn_sum : 0 ≤ ∑ r ∈ Finset.Ico (m + 1) (L + 1), d r :=
      Finset.sum_nonneg fun r _ => hd_nn r
    calc ∑ j ∈ Finset.Icc (m + 1) L, (F j) ^ 2
        ≤ ∑ j ∈ Finset.Icc (m + 1) L,
            ((L + 1 - j : ℕ) : ℝ) * ∑ r ∈ Finset.Ico (m + 1) (L + 1), d r :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.Icc (m + 1) L, ((L + 1 - j : ℕ) : ℝ)) *
            ∑ r ∈ Finset.Ico (m + 1) (L + 1), d r := by
          rw [← Finset.sum_mul]
      _ = (∑ t ∈ Finset.Icc 1 (L - m), (t : ℝ)) *
            ∑ r ∈ Finset.Ico (m + 1) (L + 1), d r := by
          rw [hwt]
      _ ≤ (((m : ℝ) * ((m : ℝ) + 1)) / 2) * ∑ r ∈ Finset.Ico (m + 1) (L + 1), d r :=
          mul_le_mul_of_nonneg_right hwt_le hnn_sum
  -- Combine disjoint left and right difference intervals inside `range (L + 1)`
  have hdisj_d : Disjoint (Finset.range m) (Finset.Ico (m + 1) (L + 1)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have hsub_d : Finset.range m ∪ Finset.Ico (m + 1) (L + 1) ⊆ Finset.range (L + 1) := by
    intro r hr
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hr ⊢
    omega
  have hsum_d :
      (∑ r ∈ Finset.range m, d r) + (∑ r ∈ Finset.Ico (m + 1) (L + 1), d r) ≤
        ∑ r ∈ Finset.range (L + 1), d r := by
    rw [← Finset.sum_union hdisj_d]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun r _ _ => hd_nn r)
  have hcoeff_nn : 0 ≤ ((m : ℝ) * ((m : ℝ) + 1)) / 2 := by positivity
  calc (∑ j ∈ Finset.Icc 1 m, (F j) ^ 2) + (∑ j ∈ Finset.Icc (m + 1) L, (F j) ^ 2)
      ≤ (((m : ℝ) * ((m : ℝ) + 1)) / 2) * ∑ r ∈ Finset.range m, d r +
        (((m : ℝ) * ((m : ℝ) + 1)) / 2) * ∑ r ∈ Finset.Ico (m + 1) (L + 1), d r :=
        add_le_add hleft hright
    _ = (((m : ℝ) * ((m : ℝ) + 1)) / 2) *
        ((∑ r ∈ Finset.range m, d r) + ∑ r ∈ Finset.Ico (m + 1) (L + 1), d r) := by
        ring
    _ ≤ (((m : ℝ) * ((m : ℝ) + 1)) / 2) * ∑ r ∈ Finset.range (L + 1), d r :=
        mul_le_mul_of_nonneg_left hsum_d hcoeff_nn

/-- Transverse face `x μ = 0` of `B_L = [0, L]^4`. -/
def faceSites (L : ℕ) (μ : Fin 4) : Finset Site :=
  (blockSites L).filter fun x => x μ = 0

lemma sum_blockSites_fiber (L : ℕ) (μ : Fin 4) (g : Site → ℝ) :
    (∑ y ∈ blockSites L, g y) =
      ∑ x ∈ faceSites L μ, ∑ k ∈ Finset.range (L + 1), g (Function.update x μ (k : ℤ)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun y => (Function.update y μ 0, (y μ).toNat))
    (fun p => Function.update p.1 μ (p.2 : ℤ))
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have hμ := mem_blockSites_iff.mp hy μ
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, by simp⟩, ?_⟩
    · refine mem_blockSites_iff.mpr fun α => ?_
      by_cases h : α = μ
      · subst h; simp
      · simp [Function.update_of_ne h, mem_blockSites_iff.mp hy α]
    · simp only [Finset.mem_range]
      omega
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, hk⟩
    have hxB := (Finset.mem_filter.mp hx).1
    have hk' : p.2 < L + 1 := Finset.mem_range.mp hk
    refine mem_blockSites_iff.mpr fun α => ?_
    by_cases h : α = μ
    · subst h; simp; omega
    · simp [Function.update_of_ne h, mem_blockSites_iff.mp hxB α]
  · intro y hy
    have hμ0 : 0 ≤ y μ := (mem_blockSites_iff.mp hy μ).1
    funext α
    by_cases h : α = μ
    · subst h; simp; omega
    · simp [Function.update_of_ne h]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, _⟩
    have hx0 : p.1 μ = 0 := (Finset.mem_filter.mp hx).2
    ext α
    · by_cases h : α = μ
      · subst h; simp [hx0]
      · simp [Function.update_of_ne h]
    · simp
  · intro y hy
    have hμ0 : 0 ≤ y μ := (mem_blockSites_iff.mp hy μ).1
    congr 1
    funext α
    by_cases h : α = μ
    · subst h; simp; omega
    · simp [Function.update_of_ne h]

lemma sum_blockLinks_dir_fiber (L : ℕ) (μ : Fin 4) (g : Link → ℝ) :
    (∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ), g l) =
      ∑ x ∈ faceSites L μ, ∑ k ∈ Finset.range L, g ⟨Function.update x μ (k : ℤ), μ⟩ := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun l => (Function.update l.site μ 0, (l.site μ).toNat))
    (fun p => Link.mk (Function.update p.1 μ (p.2 : ℤ)) μ)
    ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
    rcases mem_blockLinks_iff_lt.mp hlB with ⟨hxB, hlt⟩
    rw [hdir] at hlt
    have hμ0 := (mem_blockSites_iff.mp hxB μ).1
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, by simp⟩, ?_⟩
    · refine mem_blockSites_iff.mpr fun α => ?_
      by_cases h : α = μ
      · subst h; simp
      · simp [Function.update_of_ne h, mem_blockSites_iff.mp hxB α]
    · simp only [Finset.mem_range]
      omega
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, hk⟩
    have hxB := (Finset.mem_filter.mp hx).1
    have hk' : p.2 < L := Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨mem_blockLinks_iff_lt.mpr ⟨?_, by simp; omega⟩, rfl⟩
    refine mem_blockSites_iff.mpr fun α => ?_
    by_cases h : α = μ
    · subst h; simp; omega
    · simp [Function.update_of_ne h, mem_blockSites_iff.mp hxB α]
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
    have hxB := mem_blockSites_site_of_mem_blockLinks hlB
    have hμ0 := (mem_blockSites_iff.mp hxB μ).1
    cases l with
    | mk x d =>
      simp only at hdir
      subst hdir
      congr 1
      funext α
      by_cases h : α = d
      · subst h; simp; omega
      · simp [Function.update_of_ne h]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, _⟩
    have hx0 : p.1 μ = 0 := (Finset.mem_filter.mp hx).2
    ext α
    · by_cases h : α = μ
      · subst h; simp [hx0]
      · simp [Function.update_of_ne h]
    · simp
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
    have hxB := mem_blockSites_site_of_mem_blockLinks hlB
    have hμ0 := (mem_blockSites_iff.mp hxB μ).1
    cases l with
    | mk x d =>
      simp only at hdir
      subst hdir
      congr 1
      congr 1
      funext α
      by_cases h : α = d
      · subst h; simp; omega
      · simp [Function.update_of_ne h]

lemma dirichletEnergy1D_coercive (L : ℕ) (hL : 1 ≤ L) (μ : Fin 4) (a : blockLinks L → ℝ) :
    let m : ℕ := (L + 1) / 2
    ∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ), (extendScalar L a l) ^ 2 ≤
      (((m : ℝ) * ((m : ℝ) + 1)) / 2) * dirichletEnergy1D L μ a := by
  intro m
  set e := extendScalar L a
  rw [sum_blockLinks_dir_fiber L μ (fun l => (e l) ^ 2)]
  unfold dirichletEnergy1D
  dsimp only
  rw [sum_blockSites_fiber L μ (fun y => (e ⟨unshiftSite y μ, μ⟩ - e ⟨y, μ⟩) ^ 2)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  let F : ℕ → ℝ := fun j =>
    match j with
    | 0 => 0
    | k + 1 => e ⟨Function.update x μ (k : ℤ), μ⟩
  have h0 : F 0 = 0 := rfl
  have hEnd : F (L + 1) = 0 := by
    change e ⟨Function.update x μ (L : ℤ), μ⟩ = 0
    have hnot : Link.mk (Function.update x μ (L : ℤ)) μ ∉ blockLinks L := by
      rw [mem_blockLinks_iff_lt]
      simp
    exact extendScalar_not_mem L a hnot
  have h1d := poincare_1d_dirichlet L hL F h0 hEnd
  have hlhs :
      (∑ k ∈ Finset.range L, (e ⟨Function.update x μ (k : ℤ), μ⟩) ^ 2) =
        ∑ j ∈ Finset.Icc 1 L, (F j) ^ 2 := by
    refine Finset.sum_nbij' (fun k => k + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact Finset.mem_range.mpr (by omega)
    · intro k _; omega
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨h1, _⟩
      omega
    · intro k _; rfl
  have hrhs :
      (∑ r ∈ Finset.range (L + 1), (F (r + 1) - F r) ^ 2) =
        ∑ r ∈ Finset.range (L + 1),
          (e ⟨unshiftSite (Function.update x μ (r : ℤ)) μ, μ⟩ -
           e ⟨Function.update x μ (r : ℤ), μ⟩) ^ 2 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    cases r with
    | zero =>
      have hnot : Link.mk (unshiftSite (Function.update x μ (0 : ℤ)) μ) μ ∉ blockLinks L := by
        intro hmem
        have h0' := (mem_blockSites_iff.mp (mem_blockSites_site_of_mem_blockLinks hmem) μ).1
        dsimp only at h0'
        rw [unshiftSite_apply_same] at h0'
        simp at h0'
      have he0 : e ⟨unshiftSite (Function.update x μ (0 : ℤ)) μ, μ⟩ = 0 :=
        extendScalar_not_mem L a hnot
      change (e ⟨Function.update x μ (0 : ℤ), μ⟩ - 0) ^ 2 = _
      rw [Nat.cast_zero, he0]
      ring
    | succ k =>
      have hunsh : unshiftSite (Function.update x μ ((k + 1 : ℕ) : ℤ)) μ =
          Function.update x μ (k : ℤ) := by
        funext α
        by_cases h : α = μ
        · subst h
          rw [unshiftSite_apply_same]
          simp
        · rw [unshiftSite_apply_ne _ h, Function.update_of_ne h, Function.update_of_ne h]
      change (e ⟨Function.update x μ ((k + 1 : ℕ) : ℤ), μ⟩ -
        e ⟨Function.update x μ (k : ℤ), μ⟩) ^ 2 = _
      rw [hunsh]
      ring
  rw [hlhs, ← hrhs]
  exact h1d

/-- **Scalar Sharp Landau-Gauge Coercivity** on `B_L = [0, L]^4` (`L ≥ 1`). -/
theorem landau_coercivity_scalar (L : ℕ) (hL : 1 ≤ L) (a : blockLinks L → ℝ)
    (hdiv : ∀ x : blockSites L, d0AdjScalar L a x = 0) :
    let m : ℕ := (L + 1) / 2
    ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) * scalarNormSq L a ≤ scalarWilsonAction L a := by
  intro m
  have hm_ge : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by positivity
  have hpart :
      scalarNormSq L a =
        ∑ μ : Fin 4, ∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ), (extendScalar L a l) ^ 2 := by
    unfold scalarNormSq
    have h1 : (∑ l : blockLinks L, (a l) ^ 2) = ∑ l ∈ blockLinks L, (extendScalar L a l) ^ 2 := by
      rw [← Finset.sum_coe_sort (blockLinks L) (fun l => (extendScalar L a l) ^ 2)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [extendScalar_mem L a l.2]
    rw [h1]
    exact (Finset.sum_fiberwise_of_maps_to (g := fun l : Link => l.dir)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _)
      (fun l => (extendScalar L a l) ^ 2)).symm
  have hsum_dir :
      scalarNormSq L a ≤
        (((m : ℝ) * ((m : ℝ) + 1)) / 2) * ∑ μ : Fin 4, dirichletEnergy1D L μ a := by
    rw [hpart, Finset.mul_sum]
    exact Finset.sum_le_sum fun μ _ => dirichletEnergy1D_coercive L hL μ a
  have hbw := bochner_weitzenbock_scalar L a
  have hdiv_zero : ∑ y : blockSites L, (d0AdjScalar L a y) ^ 2 = 0 :=
    Finset.sum_eq_zero fun y _ => by rw [hdiv y]; ring
  rw [hdiv_zero, add_zero] at hbw
  have hdir_le : ∑ μ : Fin 4, dirichletEnergy1D L μ a ≤ scalarWilsonAction L a := by
    linarith [neumannTransverseEnergy_nonneg L a]
  have hle : scalarNormSq L a ≤ (((m : ℝ) * ((m : ℝ) + 1)) / 2) * scalarWilsonAction L a :=
    le_trans hsum_dir (mul_le_mul_of_nonneg_left hdir_le (by positivity))
  have hmul :
      ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) * (((m : ℝ) * ((m : ℝ) + 1)) / 2) = 1 := by
    field_simp [ne_of_gt hm_pos]
  calc ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) * scalarNormSq L a
      ≤ ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) *
          ((((m : ℝ) * ((m : ℝ) + 1)) / 2) * scalarWilsonAction L a) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (((2 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) * (((m : ℝ) * ((m : ℝ) + 1)) / 2)) *
          scalarWilsonAction L a := by ring
    _ = scalarWilsonAction L a := by rw [hmul, one_mul]

/-- **Part 3 (Matrix-Valued Sharp Landau-Gauge Coercivity on `[0, L]^4`)**:
    For every `A : blockLinks L → M_N(ℂ)` satisfying `d0AdjBlock L A = 0` (`L ≥ 1`),
    `((2 : ℝ) / (m * (m + 1))) * ∑ l, frobNormSq (A l) ≤ linearizedWilsonAction L A`
    where `m = (L + 1) / 2` (`≥ 1` at `L = 2`). -/
theorem landau_coercivity_block {N : ℕ} (L : ℕ) (hL : 1 ≤ L)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (hdiv : ∀ x : blockSites L, d0AdjBlock L A x = 0) :
    let m : ℕ := (L + 1) / 2
    ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) *
        (∑ l : blockLinks L, BalabanSmallField.frobNormSq (A l)) ≤
      linearizedWilsonAction L A := by
  intro m
  rw [sum_frobNormSq_eq_sum_scalar, linearizedWilsonAction_eq_sum_scalar, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_add]
  have hre : ∀ x : blockSites L, d0AdjScalar L (entryRe A i j) x = 0 := by
    intro x
    rw [← d0AdjBlock_entry_re, hdiv x]
    simp
  have him : ∀ x : blockSites L, d0AdjScalar L (entryIm A i j) x = 0 := by
    intro x
    rw [← d0AdjBlock_entry_im, hdiv x]
    simp
  exact add_le_add (landau_coercivity_scalar L hL _ hre) (landau_coercivity_scalar L hL _ him)

/-! ## Section 5: Complete Tree-Axial Telescoping & Coercivity (`1 / (3 L² (L + 1)²)`) -/

/-- Axis-aligned 4D rectangular integer box `[0, b0) × [0, b1) × [0, b2) × [0, b3)`. -/
def rectSites (b0 b1 b2 b3 : ℕ) : Finset Site :=
  Fintype.piFinset fun i : Fin 4 =>
    match i with
    | 0 => Finset.Ico (0 : ℤ) (b0 : ℤ)
    | 1 => Finset.Ico (0 : ℤ) (b1 : ℤ)
    | 2 => Finset.Ico (0 : ℤ) (b2 : ℤ)
    | 3 => Finset.Ico (0 : ℤ) (b3 : ℤ)

lemma mem_rectSites_iff {b0 b1 b2 b3 : ℕ} {x : Site} :
    x ∈ rectSites b0 b1 b2 b3 ↔
      (0 ≤ x 0 ∧ x 0 < (b0 : ℤ)) ∧
      (0 ≤ x 1 ∧ x 1 < (b1 : ℤ)) ∧
      (0 ≤ x 2 ∧ x 2 < (b2 : ℤ)) ∧
      (0 ≤ x 3 ∧ x 3 < (b3 : ℤ)) := by
  simp only [rectSites, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨Finset.mem_Ico.mp (h 0), Finset.mem_Ico.mp (h 1),
      Finset.mem_Ico.mp (h 2), Finset.mem_Ico.mp (h 3)⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact Finset.mem_Ico.mpr h0
    · exact Finset.mem_Ico.mpr h1
    · exact Finset.mem_Ico.mpr h2
    · exact Finset.mem_Ico.mpr h3

lemma sum_rectSites (b0 b1 b2 b3 : ℕ) (f : Site → ℝ) :
    (∑ x ∈ rectSites b0 b1 b2 b3, f x) =
      ∑ x0 ∈ Finset.range b0, ∑ x1 ∈ Finset.range b1,
        ∑ x2 ∈ Finset.range b2, ∑ x3 ∈ Finset.range b3,
          f (mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) := by
  let D : Finset (((ℕ × ℕ) × ℕ) × ℕ) :=
    ((Finset.range b0 ×ˢ Finset.range b1) ×ˢ Finset.range b2) ×ˢ Finset.range b3
  have hprod :
      (∑ t ∈ D, f (mkSite (t.1.1.1 : ℤ) (t.1.1.2 : ℤ) (t.1.2 : ℤ) (t.2 : ℤ))) =
        ∑ x0 ∈ Finset.range b0, ∑ x1 ∈ Finset.range b1,
          ∑ x2 ∈ Finset.range b2, ∑ x3 ∈ Finset.range b3,
            f (mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) := by
    simp only [D, Finset.sum_product]
  rw [← hprod]
  refine Finset.sum_nbij'
    (fun x => ((((x 0).toNat, (x 1).toNat), (x 2).toNat), (x 3).toNat))
    (fun t => mkSite (t.1.1.1 : ℤ) (t.1.1.2 : ℤ) (t.1.2 : ℤ) (t.2 : ℤ))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases mem_rectSites_iff.mp hx with ⟨h0, h1, h2, h3⟩
    simp only [D, Finset.mem_product, Finset.mem_range]
    omega
  · intro t ht
    simp only [D, Finset.mem_product, Finset.mem_range] at ht
    refine mem_rectSites_iff.mpr ?_
    simp only [mkSite_0, mkSite_1, mkSite_2, mkSite_3]
    omega
  · intro x hx
    rcases mem_rectSites_iff.mp hx with ⟨h0, h1, h2, h3⟩
    funext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp <;> omega
  · intro t _
    simp
  · intro x hx
    rcases mem_rectSites_iff.mp hx with ⟨h0, h1, h2, h3⟩
    congr 1
    funext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp <;> omega

lemma plaqSites_01 (L : ℕ) : plaqSites L 0 1 = rectSites L L (L + 1) (L + 1) := by
  ext x
  simp only [plaqSites, Finset.mem_filter, mem_blockSites_iff, mem_rectSites_iff]
  constructor
  · rintro ⟨hx, h0, h1⟩
    have c0 := hx 0; have c1 := hx 1; have c2 := hx 2; have c3 := hx 3
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun i => ?_, by omega, by omega⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega

lemma plaqSites_02 (L : ℕ) : plaqSites L 0 2 = rectSites L (L + 1) L (L + 1) := by
  ext x
  simp only [plaqSites, Finset.mem_filter, mem_blockSites_iff, mem_rectSites_iff]
  constructor
  · rintro ⟨hx, h0, h2⟩
    have c0 := hx 0; have c1 := hx 1; have c2 := hx 2; have c3 := hx 3
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun i => ?_, by omega, by omega⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega

lemma plaqSites_03 (L : ℕ) : plaqSites L 0 3 = rectSites L (L + 1) (L + 1) L := by
  ext x
  simp only [plaqSites, Finset.mem_filter, mem_blockSites_iff, mem_rectSites_iff]
  constructor
  · rintro ⟨hx, h0, h3⟩
    have c0 := hx 0; have c1 := hx 1; have c2 := hx 2; have c3 := hx 3
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun i => ?_, by omega, by omega⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega

lemma plaqSites_12 (L : ℕ) : plaqSites L 1 2 = rectSites (L + 1) L L (L + 1) := by
  ext x
  simp only [plaqSites, Finset.mem_filter, mem_blockSites_iff, mem_rectSites_iff]
  constructor
  · rintro ⟨hx, h1, h2⟩
    have c0 := hx 0; have c1 := hx 1; have c2 := hx 2; have c3 := hx 3
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun i => ?_, by omega, by omega⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega

lemma plaqSites_13 (L : ℕ) : plaqSites L 1 3 = rectSites (L + 1) L (L + 1) L := by
  ext x
  simp only [plaqSites, Finset.mem_filter, mem_blockSites_iff, mem_rectSites_iff]
  constructor
  · rintro ⟨hx, h1, h3⟩
    have c0 := hx 0; have c1 := hx 1; have c2 := hx 2; have c3 := hx 3
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun i => ?_, by omega, by omega⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega

lemma plaqSites_23 (L : ℕ) : plaqSites L 2 3 = rectSites (L + 1) (L + 1) L L := by
  ext x
  simp only [plaqSites, Finset.mem_filter, mem_blockSites_iff, mem_rectSites_iff]
  constructor
  · rintro ⟨hx, h2, h3⟩
    have c0 := hx 0; have c1 := hx 1; have c2 := hx 2; have c3 := hx 3
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun i => ?_, by omega, by omega⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega

lemma sum_links_dir1 (L : ℕ) (f : Site → ℝ) :
    (∑ l ∈ (blockLinks L).filter (fun l => l.dir = 1), f l.site) =
      ∑ x ∈ rectSites (L + 1) L (L + 1) (L + 1), f x := by
  refine Finset.sum_nbij' (fun l => l.site) (fun x => Link.mk x 1) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
    rcases mem_blockLinks_iff_lt.mp hlB with ⟨hxB, hlt⟩
    rw [hdir] at hlt
    have c0 := mem_blockSites_iff.mp hxB 0
    have c1 := mem_blockSites_iff.mp hxB 1
    have c2 := mem_blockSites_iff.mp hxB 2
    have c3 := mem_blockSites_iff.mp hxB 3
    exact mem_rectSites_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  · intro x hx
    rcases mem_rectSites_iff.mp hx with ⟨h0, h1, h2, h3⟩
    refine Finset.mem_filter.mpr ⟨mem_blockLinks_iff_lt.mpr ⟨?_, by dsimp only; omega⟩, rfl⟩
    refine mem_blockSites_iff.mpr fun i => ?_
    dsimp only
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega
  · intro l hl
    have hdir := (Finset.mem_filter.mp hl).2
    cases l
    simp only at hdir
    subst hdir
    rfl
  · intro _ _; rfl
  · intro _ _; rfl

lemma sum_links_dir2 (L : ℕ) (f : Site → ℝ) :
    (∑ l ∈ (blockLinks L).filter (fun l => l.dir = 2), f l.site) =
      ∑ x ∈ rectSites (L + 1) (L + 1) L (L + 1), f x := by
  refine Finset.sum_nbij' (fun l => l.site) (fun x => Link.mk x 2) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
    rcases mem_blockLinks_iff_lt.mp hlB with ⟨hxB, hlt⟩
    rw [hdir] at hlt
    have c0 := mem_blockSites_iff.mp hxB 0
    have c1 := mem_blockSites_iff.mp hxB 1
    have c2 := mem_blockSites_iff.mp hxB 2
    have c3 := mem_blockSites_iff.mp hxB 3
    exact mem_rectSites_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  · intro x hx
    rcases mem_rectSites_iff.mp hx with ⟨h0, h1, h2, h3⟩
    refine Finset.mem_filter.mpr ⟨mem_blockLinks_iff_lt.mpr ⟨?_, by dsimp only; omega⟩, rfl⟩
    refine mem_blockSites_iff.mpr fun i => ?_
    dsimp only
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega
  · intro l hl
    have hdir := (Finset.mem_filter.mp hl).2
    cases l
    simp only at hdir
    subst hdir
    rfl
  · intro _ _; rfl
  · intro _ _; rfl

lemma sum_links_dir3 (L : ℕ) (f : Site → ℝ) :
    (∑ l ∈ (blockLinks L).filter (fun l => l.dir = 3), f l.site) =
      ∑ x ∈ rectSites (L + 1) (L + 1) (L + 1) L, f x := by
  refine Finset.sum_nbij' (fun l => l.site) (fun x => Link.mk x 3) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
    rcases mem_blockLinks_iff_lt.mp hlB with ⟨hxB, hlt⟩
    rw [hdir] at hlt
    have c0 := mem_blockSites_iff.mp hxB 0
    have c1 := mem_blockSites_iff.mp hxB 1
    have c2 := mem_blockSites_iff.mp hxB 2
    have c3 := mem_blockSites_iff.mp hxB 3
    exact mem_rectSites_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  · intro x hx
    rcases mem_rectSites_iff.mp hx with ⟨h0, h1, h2, h3⟩
    refine Finset.mem_filter.mpr ⟨mem_blockLinks_iff_lt.mpr ⟨?_, by dsimp only; omega⟩, rfl⟩
    refine mem_blockSites_iff.mpr fun i => ?_
    dsimp only
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega
  · intro l hl
    have hdir := (Finset.mem_filter.mp hl).2
    cases l
    simp only at hdir
    subst hdir
    rfl
  · intro _ _; rfl
  · intro _ _; rfl

/-- Total squared curvature of all plaquettes of orientation `(μ, ν)` in `B_L`. -/
def plaqTypeEnergy (L : ℕ) (a : blockLinks L → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ x ∈ plaqSites L μ ν, (curvScalar L a x μ ν) ^ 2

lemma plaqTypeEnergy_nonneg (L : ℕ) (a : blockLinks L → ℝ) (μ ν : Fin 4) :
    0 ≤ plaqTypeEnergy L a μ ν :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma scalarWilsonAction_eq_sum_six (L : ℕ) (a : blockLinks L → ℝ) :
    scalarWilsonAction L a =
      plaqTypeEnergy L a 0 1 + plaqTypeEnergy L a 0 2 + plaqTypeEnergy L a 0 3 +
      plaqTypeEnergy L a 1 2 + plaqTypeEnergy L a 1 3 + plaqTypeEnergy L a 2 3 := by
  unfold scalarWilsonAction d1Scalar plaqTypeEnergy
  rw [sum_blockPlaquettes_eq L (fun p => (curvScalar L a p.site p.dir1 p.dir2) ^ 2)]
  exact sum_lt_pairs_fin4 (fun μ ν => ∑ x ∈ plaqSites L μ ν, (curvScalar L a x μ ν) ^ 2)

/-- Elementary prefix-sum Cauchy–Schwarz bound:
    `∑_{k=0}^L (∑_{j < k} g j)² ≤ L² ∑_{j < L} (g j)²`. -/
lemma sum_range_sq_prefix_le (L : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (L + 1), (∑ j ∈ Finset.range k, g j) ^ 2 ≤
      (L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, (g j) ^ 2 := by
  rw [Finset.sum_range_succ']
  simp only [Finset.range_zero, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have hterm : ∀ k ∈ Finset.range L,
      (∑ j ∈ Finset.range (k + 1), g j) ^ 2 ≤ (L : ℝ) * ∑ j ∈ Finset.range L, (g j) ^ 2 := by
    intro k hk
    have hk_le : k + 1 ≤ L := Finset.mem_range.mp hk
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.range (k + 1)) g
    rw [Finset.card_range] at hcs
    have hsub : ∑ j ∈ Finset.range (k + 1), (g j) ^ 2 ≤ ∑ j ∈ Finset.range L, (g j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le) (fun j _ _ => sq_nonneg _)
    have hnn : 0 ≤ ∑ j ∈ Finset.range L, (g j) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hk_le
    calc (∑ j ∈ Finset.range (k + 1), g j) ^ 2
        ≤ ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), (g j) ^ 2 := hcs
      _ ≤ ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range L, (g j) ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
      _ ≤ (L : ℝ) * ∑ j ∈ Finset.range L, (g j) ^ 2 :=
          mul_le_mul_of_nonneg_right hcast hnn
  calc ∑ k ∈ Finset.range L, (∑ j ∈ Finset.range (k + 1), g j) ^ 2
      ≤ ∑ _k ∈ Finset.range L, ((L : ℝ) * ∑ j ∈ Finset.range L, (g j) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, (g j) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

lemma extendScalar_eq_zero_of_tree {L : ℕ} {a : blockLinks L → ℝ}
    (hax : ∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → a l = 0)
    (l : Link) (htree : isAxialTreeLink l) :
    extendScalar L a l = 0 := by
  by_cases hl : l ∈ blockLinks L
  · rw [extendScalar_mem L a hl]
    exact hax ⟨l, hl⟩ (mem_axialSpanningTree_iff.mpr ⟨hl, htree⟩)
  · exact extendScalar_not_mem L a hl

lemma telescope_axis0 {L : ℕ} {a : blockLinks L → ℝ}
    (hax : ∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → a l = 0)
    (ν : Fin 4) (x0 : ℕ) (x1 x2 x3 : ℤ) :
    extendScalar L a ⟨mkSite (x0 : ℤ) x1 x2 x3, ν⟩ -
      extendScalar L a ⟨mkSite 0 x1 x2 x3, ν⟩ =
    ∑ j ∈ Finset.range x0, curvScalar L a (mkSite (j : ℤ) x1 x2 x3) 0 ν := by
  have h0 : ∀ y : Site, extendScalar L a ⟨y, 0⟩ = 0 := by
    intro y
    refine extendScalar_eq_zero_of_tree hax ⟨y, 0⟩ fun α hα => ?_
    exact absurd hα (Fin.not_lt_zero α)
  have hstep : ∀ j : ℕ,
      extendScalar L a ⟨mkSite ((j + 1 : ℕ) : ℤ) x1 x2 x3, ν⟩ -
        extendScalar L a ⟨mkSite (j : ℤ) x1 x2 x3, ν⟩ =
      curvScalar L a (mkSite (j : ℤ) x1 x2 x3) 0 ν := by
    intro j
    unfold curvScalar
    dsimp only
    rw [h0, h0, shiftSite_mkSite_0]
    push_cast
    ring
  have htel := Finset.sum_range_sub (fun j => extendScalar L a ⟨mkSite (j : ℤ) x1 x2 x3, ν⟩) x0
  simp only [Nat.cast_zero] at htel
  rw [← htel]
  exact Finset.sum_congr rfl fun j _ => hstep j

lemma telescope_axis1 {L : ℕ} {a : blockLinks L → ℝ}
    (hax : ∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → a l = 0)
    (ν : Fin 4) (hν : ν ≠ 0) (x1 : ℕ) (x2 x3 : ℤ) :
    extendScalar L a ⟨mkSite 0 (x1 : ℤ) x2 x3, ν⟩ -
      extendScalar L a ⟨mkSite 0 0 x2 x3, ν⟩ =
    ∑ j ∈ Finset.range x1, curvScalar L a (mkSite 0 (j : ℤ) x2 x3) 1 ν := by
  have h1 : ∀ y : Site, y 0 = 0 → extendScalar L a ⟨y, 1⟩ = 0 := by
    intro y hy0
    refine extendScalar_eq_zero_of_tree hax ⟨y, 1⟩ fun α hα => ?_
    dsimp only at hα
    rcases fin4_cases α with rfl | rfl | rfl | rfl
    · exact hy0
    · exact absurd hα (by decide)
    · exact absurd hα (by decide)
    · exact absurd hα (by decide)
  have hstep : ∀ j : ℕ,
      extendScalar L a ⟨mkSite 0 ((j + 1 : ℕ) : ℤ) x2 x3, ν⟩ -
        extendScalar L a ⟨mkSite 0 (j : ℤ) x2 x3, ν⟩ =
      curvScalar L a (mkSite 0 (j : ℤ) x2 x3) 1 ν := by
    intro j
    unfold curvScalar
    dsimp only
    have hshift0 : shiftSite (mkSite 0 (j : ℤ) x2 x3) ν 0 = 0 := by
      rw [shiftSite_apply_ne _ hν.symm]
      rfl
    rw [h1 _ rfl, h1 _ hshift0, shiftSite_mkSite_1]
    push_cast
    ring
  have htel := Finset.sum_range_sub (fun j => extendScalar L a ⟨mkSite 0 (j : ℤ) x2 x3, ν⟩) x1
  simp only [Nat.cast_zero] at htel
  rw [← htel]
  exact Finset.sum_congr rfl fun j _ => hstep j

lemma telescope_axis2 {L : ℕ} {a : blockLinks L → ℝ}
    (hax : ∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → a l = 0)
    (x2 : ℕ) (x3 : ℤ) :
    extendScalar L a ⟨mkSite 0 0 (x2 : ℤ) x3, 3⟩ -
      extendScalar L a ⟨mkSite 0 0 0 x3, 3⟩ =
    ∑ j ∈ Finset.range x2, curvScalar L a (mkSite 0 0 (j : ℤ) x3) 2 3 := by
  have h2 : ∀ y : Site, y 0 = 0 → y 1 = 0 → extendScalar L a ⟨y, 2⟩ = 0 := by
    intro y hy0 hy1
    refine extendScalar_eq_zero_of_tree hax ⟨y, 2⟩ fun α hα => ?_
    dsimp only at hα
    rcases fin4_cases α with rfl | rfl | rfl | rfl
    · exact hy0
    · exact hy1
    · exact absurd hα (by decide)
    · exact absurd hα (by decide)
  have hstep : ∀ j : ℕ,
      extendScalar L a ⟨mkSite 0 0 ((j + 1 : ℕ) : ℤ) x3, 3⟩ -
        extendScalar L a ⟨mkSite 0 0 (j : ℤ) x3, 3⟩ =
      curvScalar L a (mkSite 0 0 (j : ℤ) x3) 2 3 := by
    intro j
    unfold curvScalar
    dsimp only
    rw [h2 _ rfl rfl, shiftSite_mkSite_3, h2 _ rfl rfl, shiftSite_mkSite_2]
    push_cast
    ring
  have htel := Finset.sum_range_sub (fun j => extendScalar L a ⟨mkSite 0 0 (j : ℤ) x3, 3⟩) x2
  simp only [Nat.cast_zero] at htel
  rw [← htel]
  exact Finset.sum_congr rfl fun j _ => hstep j

lemma sum_pull_out_3 {α β γ δ : Type*} (s1 : Finset α) (s2 : Finset β) (s3 : Finset γ)
    (s4 : Finset δ) (f : α → β → γ → δ → ℝ) :
    (∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, f a b c d) =
      ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, ∑ a ∈ s1, f a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

lemma sum_pull_out_2 {α β γ : Type*} (s1 : Finset α) (s2 : Finset β) (s3 : Finset γ)
    (f : α → β → γ → ℝ) :
    (∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, f a b c) =
      ∑ b ∈ s2, ∑ c ∈ s3, ∑ a ∈ s1, f a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

lemma sum_range_sq_prefix_outer3 (L : ℕ) (s1 s2 s3 : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3,
      (∑ j ∈ Finset.range x0, f j x1 x2 x3) ^ 2 ≤
    (L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3,
      (f j x1 x2 x3) ^ 2 := by
  rw [sum_pull_out_3]
  calc ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ x0 ∈ Finset.range (L + 1),
          (∑ j ∈ Finset.range x0, f j x1 x2 x3) ^ 2
      ≤ ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3,
          ((L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, (f j x1 x2 x3) ^ 2) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => sum_range_sq_prefix_le L _
    _ = (L : ℝ) ^ 2 * ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ j ∈ Finset.range L, (f j x1 x2 x3) ^ 2 := by
        simp_rw [← Finset.mul_sum]
    _ = (L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3, (f j x1 x2 x3) ^ 2 := by
        rw [← sum_pull_out_3]

lemma sum_range_sq_prefix_outer2 (L : ℕ) (s2 s3 : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ x1 ∈ Finset.range (L + 1), ∑ x2 ∈ s2, ∑ x3 ∈ s3,
      (∑ j ∈ Finset.range x1, f j x2 x3) ^ 2 ≤
    (L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, ∑ x2 ∈ s2, ∑ x3 ∈ s3,
      (f j x2 x3) ^ 2 := by
  rw [sum_pull_out_2]
  calc ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ x1 ∈ Finset.range (L + 1),
          (∑ j ∈ Finset.range x1, f j x2 x3) ^ 2
      ≤ ∑ x2 ∈ s2, ∑ x3 ∈ s3,
          ((L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, (f j x2 x3) ^ 2) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => sum_range_sq_prefix_le L _
    _ = (L : ℝ) ^ 2 * ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ j ∈ Finset.range L, (f j x2 x3) ^ 2 := by
        simp_rw [← Finset.mul_sum]
    _ = (L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, ∑ x2 ∈ s2, ∑ x3 ∈ s3, (f j x2 x3) ^ 2 := by
        rw [← sum_pull_out_2]

lemma sum_range_sq_prefix_outer1 (L : ℕ) (s3 : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ s3,
      (∑ j ∈ Finset.range x2, f j x3) ^ 2 ≤
    (L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, ∑ x3 ∈ s3, (f j x3) ^ 2 := by
  rw [Finset.sum_comm]
  calc ∑ x3 ∈ s3, ∑ x2 ∈ Finset.range (L + 1), (∑ j ∈ Finset.range x2, f j x3) ^ 2
      ≤ ∑ x3 ∈ s3, ((L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, (f j x3) ^ 2) :=
        Finset.sum_le_sum fun _ _ => sum_range_sq_prefix_le L _
    _ = (L : ℝ) ^ 2 * ∑ x3 ∈ s3, ∑ j ∈ Finset.range L, (f j x3) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (L : ℝ) ^ 2 * ∑ j ∈ Finset.range L, ∑ x3 ∈ s3, (f j x3) ^ 2 := by
        rw [Finset.sum_comm]

/-- **Scalar Complete Tree-Axial Coercivity** on `B_L = [0, L]^4`:
    if `a|_{T_L} = 0`, then `‖a‖² ≤ 3 L² (L + 1)² Q_L(a)`. -/
theorem axial_coercivity_scalar_mul (L : ℕ) (a : blockLinks L → ℝ)
    (hax : ∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → a l = 0) :
    scalarNormSq L a ≤
      3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * scalarWilsonAction L a := by
  set e := extendScalar L a
  have hpart :
      scalarNormSq L a =
        (∑ l ∈ (blockLinks L).filter (fun l => l.dir = 0), (e l) ^ 2) +
        (∑ l ∈ (blockLinks L).filter (fun l => l.dir = 1), (e l) ^ 2) +
        (∑ l ∈ (blockLinks L).filter (fun l => l.dir = 2), (e l) ^ 2) +
        (∑ l ∈ (blockLinks L).filter (fun l => l.dir = 3), (e l) ^ 2) := by
    unfold scalarNormSq
    have h1 : (∑ l : blockLinks L, (a l) ^ 2) = ∑ l ∈ blockLinks L, (e l) ^ 2 := by
      rw [← Finset.sum_coe_sort (blockLinks L) (fun l => (e l) ^ 2)]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [e]
      rw [extendScalar_mem L a l.2]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun l : Link => l.dir)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _)]
    simp only [Fin.sum_univ_four]
  have hbase1 : ∀ x1 x2 x3 : ℤ, extendScalar L a ⟨mkSite 0 x1 x2 x3, 1⟩ = 0 := by
    intro x1 x2 x3
    refine extendScalar_eq_zero_of_tree hax _ fun α hα => ?_
    dsimp only at hα
    rcases fin4_cases α with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hα (by decide)
    · exact absurd hα (by decide)
    · exact absurd hα (by decide)
  have hbase2 : ∀ x2 x3 : ℤ, extendScalar L a ⟨mkSite 0 0 x2 x3, 2⟩ = 0 := by
    intro x2 x3
    refine extendScalar_eq_zero_of_tree hax _ fun α hα => ?_
    dsimp only at hα
    rcases fin4_cases α with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact absurd hα (by decide)
    · exact absurd hα (by decide)
  have hbase3 : ∀ x3 : ℤ, extendScalar L a ⟨mkSite 0 0 0 x3, 3⟩ = 0 := by
    intro x3
    refine extendScalar_eq_zero_of_tree hax _ fun α hα => ?_
    dsimp only at hα
    rcases fin4_cases α with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact absurd hα (by decide)
  -- Direction 0: every link is in `T_L`
  have hdir0 : ∑ l ∈ (blockLinks L).filter (fun l => l.dir = 0), (e l) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hdir := (Finset.mem_filter.mp hl).2
    have htr : isAxialTreeLink l := fun α hα => by
      rw [hdir] at hα
      exact absurd hα (Fin.not_lt_zero α)
    dsimp only [e]
    rw [extendScalar_eq_zero_of_tree hax l htr]
    ring
  -- Direction 1: bounded by `L² * E_{0,1}`
  have hdir1 :
      ∑ l ∈ (blockLinks L).filter (fun l => l.dir = 1), (e l) ^ 2 ≤
        (L : ℝ) ^ 2 * plaqTypeEnergy L a 0 1 := by
    have hrew :
        (∑ l ∈ (blockLinks L).filter (fun l => l.dir = 1), (e l) ^ 2) =
          ∑ l ∈ (blockLinks L).filter (fun l => l.dir = 1), (e ⟨l.site, 1⟩) ^ 2 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hdir := (Finset.mem_filter.mp hl).2
      cases l; simp only at hdir; subst hdir; rfl
    rw [hrew, sum_links_dir1 L (fun x => (e ⟨x, 1⟩) ^ 2), sum_rectSites]
    unfold plaqTypeEnergy
    rw [plaqSites_01, sum_rectSites]
    have hform1 : ∀ x0 x1 x2 x3 : ℕ,
        e ⟨mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 1⟩ =
          ∑ j ∈ Finset.range x0, curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 1 := by
      intro x0 x1 x2 x3
      have ht := telescope_axis0 hax 1 x0 (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)
      rw [hbase1, sub_zero] at ht
      exact ht
    simp_rw [hform1]
    exact sum_range_sq_prefix_outer3 L (Finset.range L) (Finset.range (L + 1)) (Finset.range (L + 1))
      (fun j x1 x2 x3 => curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 1)
  -- Direction 2: bounded by `2 L² E_{0,2} + 2 L² (L + 1) E_{1,2}`
  have hdir2 :
      ∑ l ∈ (blockLinks L).filter (fun l => l.dir = 2), (e l) ^ 2 ≤
        2 * (L : ℝ) ^ 2 * plaqTypeEnergy L a 0 2 +
        2 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) * plaqTypeEnergy L a 1 2 := by
    have hrew :
        (∑ l ∈ (blockLinks L).filter (fun l => l.dir = 2), (e l) ^ 2) =
          ∑ l ∈ (blockLinks L).filter (fun l => l.dir = 2), (e ⟨l.site, 2⟩) ^ 2 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hdir := (Finset.mem_filter.mp hl).2
      cases l; simp only at hdir; subst hdir; rfl
    rw [hrew, sum_links_dir2 L (fun x => (e ⟨x, 2⟩) ^ 2), sum_rectSites]
    have hform2 : ∀ x0 x1 x2 x3 : ℕ,
        (e ⟨mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 2⟩) ^ 2 ≤
          2 * (∑ j ∈ Finset.range x0,
                curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 2) ^ 2 +
          2 * (∑ j ∈ Finset.range x1,
                curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 2) ^ 2 := by
      intro x0 x1 x2 x3
      have ht0 := telescope_axis0 hax 2 x0 (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)
      have ht1 := telescope_axis1 hax 2 (by decide) x1 (x2 : ℤ) (x3 : ℤ)
      rw [hbase2, sub_zero] at ht1
      have hsum : e ⟨mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 2⟩ =
          (∑ j ∈ Finset.range x0, curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 2) +
          (∑ j ∈ Finset.range x1, curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 2) := by
        linarith
      rw [hsum]
      nlinarith [sq_nonneg
        ((∑ j ∈ Finset.range x0, curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 2) -
         (∑ j ∈ Finset.range x1, curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 2))]
    have hstep1 :
        (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
          ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range (L + 1),
            (e ⟨mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 2⟩) ^ 2) ≤
        2 * (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
              ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range (L + 1),
                (∑ j ∈ Finset.range x0,
                  curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 2) ^ 2) +
        2 * (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
              ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range (L + 1),
                (∑ j ∈ Finset.range x1,
                  curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 2) ^ 2) := by
      calc (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
            ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range (L + 1),
              (e ⟨mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 2⟩) ^ 2)
          ≤ ∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
              ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range (L + 1),
                (2 * (∑ j ∈ Finset.range x0,
                  curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 2) ^ 2 +
                 2 * (∑ j ∈ Finset.range x1,
                  curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 2) ^ 2) :=
            Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun x1 _ =>
              Finset.sum_le_sum fun x2 _ => Finset.sum_le_sum fun x3 _ => hform2 x0 x1 x2 x3
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hu :
        (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
          ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range (L + 1),
            (∑ j ∈ Finset.range x0,
              curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 2) ^ 2) ≤
          (L : ℝ) ^ 2 * plaqTypeEnergy L a 0 2 := by
      unfold plaqTypeEnergy
      rw [plaqSites_02, sum_rectSites]
      exact sum_range_sq_prefix_outer3 L (Finset.range (L + 1)) (Finset.range L)
        (Finset.range (L + 1))
        (fun j x1 x2 x3 => curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 2)
    have hv :
        (∑ _x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
          ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range (L + 1),
            (∑ j ∈ Finset.range x1,
              curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 2) ^ 2) ≤
          (L : ℝ) ^ 2 * ((L : ℝ) + 1) * plaqTypeEnergy L a 1 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 := sum_range_sq_prefix_outer2 L (Finset.range L) (Finset.range (L + 1))
        (fun j x2 x3 => curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 2)
      have hslice :
          (∑ j ∈ Finset.range L, ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range (L + 1),
            (curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 2) ^ 2) ≤
            plaqTypeEnergy L a 1 2 := by
        unfold plaqTypeEnergy
        rw [plaqSites_12, sum_rectSites]
        simpa only [Nat.cast_zero] using
          Finset.single_le_sum
            (f := fun x0 : ℕ => ∑ x1 ∈ Finset.range L, ∑ x2 ∈ Finset.range L,
              ∑ x3 ∈ Finset.range (L + 1),
                (curvScalar L a (mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 2) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_range.mpr (Nat.succ_pos L))
      have hle' := le_trans h2 (mul_le_mul_of_nonneg_left hslice (sq_nonneg _))
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      nlinarith
    linarith
  -- Direction 3: bounded by `3 L² E_{0,3} + 3 L² (L + 1) E_{1,3} + 3 L² (L + 1)² E_{2,3}`
  have hdir3 :
      ∑ l ∈ (blockLinks L).filter (fun l => l.dir = 3), (e l) ^ 2 ≤
        3 * (L : ℝ) ^ 2 * plaqTypeEnergy L a 0 3 +
        3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) * plaqTypeEnergy L a 1 3 +
        3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * plaqTypeEnergy L a 2 3 := by
    have hrew :
        (∑ l ∈ (blockLinks L).filter (fun l => l.dir = 3), (e l) ^ 2) =
          ∑ l ∈ (blockLinks L).filter (fun l => l.dir = 3), (e ⟨l.site, 3⟩) ^ 2 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hdir := (Finset.mem_filter.mp hl).2
      cases l; simp only at hdir; subst hdir; rfl
    rw [hrew, sum_links_dir3 L (fun x => (e ⟨x, 3⟩) ^ 2), sum_rectSites]
    have hform3 : ∀ x0 x1 x2 x3 : ℕ,
        (e ⟨mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 3⟩) ^ 2 ≤
          3 * (∑ j ∈ Finset.range x0,
                curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 3) ^ 2 +
          3 * (∑ j ∈ Finset.range x1,
                curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 3) ^ 2 +
          3 * (∑ j ∈ Finset.range x2,
                curvScalar L a (mkSite 0 0 (j : ℤ) (x3 : ℤ)) 2 3) ^ 2 := by
      intro x0 x1 x2 x3
      have ht0 := telescope_axis0 hax 3 x0 (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)
      have ht1 := telescope_axis1 hax 3 (by decide) x1 (x2 : ℤ) (x3 : ℤ)
      have ht2 := telescope_axis2 hax x2 (x3 : ℤ)
      rw [hbase3, sub_zero] at ht2
      set u := ∑ j ∈ Finset.range x0,
        curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 3
      set v := ∑ j ∈ Finset.range x1,
        curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 3
      set w := ∑ j ∈ Finset.range x2,
        curvScalar L a (mkSite 0 0 (j : ℤ) (x3 : ℤ)) 2 3
      have hsum : e ⟨mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 3⟩ = u + v + w := by
        linarith
      rw [hsum]
      nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
    have hstep1 :
        (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
          ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range L,
            (e ⟨mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 3⟩) ^ 2) ≤
        3 * (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
              ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range L,
                (∑ j ∈ Finset.range x0,
                  curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 3) ^ 2) +
        3 * (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
              ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range L,
                (∑ j ∈ Finset.range x1,
                  curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 3) ^ 2) +
        3 * (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
              ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range L,
                (∑ j ∈ Finset.range x2,
                  curvScalar L a (mkSite 0 0 (j : ℤ) (x3 : ℤ)) 2 3) ^ 2) := by
      calc (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
            ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range L,
              (e ⟨mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 3⟩) ^ 2)
          ≤ ∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
              ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range L,
                (3 * (∑ j ∈ Finset.range x0,
                  curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 3) ^ 2 +
                 3 * (∑ j ∈ Finset.range x1,
                  curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 3) ^ 2 +
                 3 * (∑ j ∈ Finset.range x2,
                  curvScalar L a (mkSite 0 0 (j : ℤ) (x3 : ℤ)) 2 3) ^ 2) :=
            Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun x1 _ =>
              Finset.sum_le_sum fun x2 _ => Finset.sum_le_sum fun x3 _ => hform3 x0 x1 x2 x3
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hu :
        (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
          ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range L,
            (∑ j ∈ Finset.range x0,
              curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 3) ^ 2) ≤
          (L : ℝ) ^ 2 * plaqTypeEnergy L a 0 3 := by
      unfold plaqTypeEnergy
      rw [plaqSites_03, sum_rectSites]
      exact sum_range_sq_prefix_outer3 L (Finset.range (L + 1)) (Finset.range (L + 1))
        (Finset.range L)
        (fun j x1 x2 x3 => curvScalar L a (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 0 3)
    have hv :
        (∑ _x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
          ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range L,
            (∑ j ∈ Finset.range x1,
              curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 3) ^ 2) ≤
          (L : ℝ) ^ 2 * ((L : ℝ) + 1) * plaqTypeEnergy L a 1 3 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 := sum_range_sq_prefix_outer2 L (Finset.range (L + 1)) (Finset.range L)
        (fun j x2 x3 => curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 3)
      have hslice :
          (∑ j ∈ Finset.range L, ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range L,
            (curvScalar L a (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 3) ^ 2) ≤
            plaqTypeEnergy L a 1 3 := by
        unfold plaqTypeEnergy
        rw [plaqSites_13, sum_rectSites]
        simpa only [Nat.cast_zero] using
          Finset.single_le_sum
            (f := fun x0 : ℕ => ∑ x1 ∈ Finset.range L, ∑ x2 ∈ Finset.range (L + 1),
              ∑ x3 ∈ Finset.range L,
                (curvScalar L a (mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 1 3) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_range.mpr (Nat.succ_pos L))
      have hle' := le_trans h2 (mul_le_mul_of_nonneg_left hslice (sq_nonneg _))
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      nlinarith
    have hw :
        (∑ _x0 ∈ Finset.range (L + 1), ∑ _x1 ∈ Finset.range (L + 1),
          ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range L,
            (∑ j ∈ Finset.range x2,
              curvScalar L a (mkSite 0 0 (j : ℤ) (x3 : ℤ)) 2 3) ^ 2) ≤
          (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * plaqTypeEnergy L a 2 3 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 := sum_range_sq_prefix_outer1 L (Finset.range L)
        (fun j x3 => curvScalar L a (mkSite 0 0 (j : ℤ) (x3 : ℤ)) 2 3)
      have hslice :
          (∑ j ∈ Finset.range L, ∑ x3 ∈ Finset.range L,
            (curvScalar L a (mkSite 0 0 (j : ℤ) (x3 : ℤ)) 2 3) ^ 2) ≤
            plaqTypeEnergy L a 2 3 := by
        unfold plaqTypeEnergy
        rw [plaqSites_23, sum_rectSites]
        have hs1 :
            (∑ j ∈ Finset.range L, ∑ x3 ∈ Finset.range L,
              (curvScalar L a (mkSite 0 0 (j : ℤ) (x3 : ℤ)) 2 3) ^ 2) ≤
            ∑ x1 ∈ Finset.range (L + 1), ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range L,
              (curvScalar L a (mkSite 0 (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 2 3) ^ 2 := by
          simpa only [Nat.cast_zero] using
            Finset.single_le_sum
              (f := fun x1 : ℕ => ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range L,
                (curvScalar L a (mkSite 0 (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 2 3) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.mem_range.mpr (Nat.succ_pos L))
        have hs2 :
            (∑ x1 ∈ Finset.range (L + 1), ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range L,
              (curvScalar L a (mkSite 0 (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 2 3) ^ 2) ≤
            ∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
              ∑ x2 ∈ Finset.range L, ∑ x3 ∈ Finset.range L,
                (curvScalar L a (mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 2 3) ^ 2 := by
          simpa only [Nat.cast_zero] using
            Finset.single_le_sum
              (f := fun x0 : ℕ => ∑ x1 ∈ Finset.range (L + 1), ∑ x2 ∈ Finset.range L,
                ∑ x3 ∈ Finset.range L,
                  (curvScalar L a (mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) 2 3) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.mem_range.mpr (Nat.succ_pos L))
        exact le_trans hs1 hs2
      have hle' := le_trans h1 (mul_le_mul_of_nonneg_left hslice (sq_nonneg _))
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      nlinarith
    linarith
  -- Combine all six disjoint plaquette orientations
  rw [hpart, hdir0, zero_add, scalarWilsonAction_eq_sum_six]
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hE01 := plaqTypeEnergy_nonneg L a 0 1
  have hE02 := plaqTypeEnergy_nonneg L a 0 2
  have hE03 := plaqTypeEnergy_nonneg L a 0 3
  have hE12 := plaqTypeEnergy_nonneg L a 1 2
  have hE13 := plaqTypeEnergy_nonneg L a 1 3
  have hE23 := plaqTypeEnergy_nonneg L a 2 3
  have hc01 : (L : ℝ) ^ 2 ≤ 3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 := by nlinarith
  have hc02 : 2 * (L : ℝ) ^ 2 ≤ 3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 := by nlinarith
  have hc03 : 3 * (L : ℝ) ^ 2 ≤ 3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 := by nlinarith
  have hc12 : 2 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ≤ 3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 := by nlinarith
  have hc13 : 3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ≤ 3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

theorem axial_coercivity_scalar (L : ℕ) (hL : 1 ≤ L) (a : blockLinks L → ℝ)
    (hax : ∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → a l = 0) :
    ((1 : ℝ) / (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2)) * scalarNormSq L a ≤
      scalarWilsonAction L a := by
  have hpos : (0 : ℝ) < 3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hmul := axial_coercivity_scalar_mul L a hax
  have hinv :
      ((1 : ℝ) / (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2)) *
        (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2) = 1 := by
    field_simp [ne_of_gt hpos]
  calc ((1 : ℝ) / (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2)) * scalarNormSq L a
      ≤ ((1 : ℝ) / (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2)) *
          (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * scalarWilsonAction L a) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (((1 : ℝ) / (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2)) *
          (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2)) * scalarWilsonAction L a := by ring
    _ = scalarWilsonAction L a := by rw [hinv, one_mul]

/-- **Part 4 (Matrix-Valued Complete Tree-Axial Gauge Coercivity on `[0, L]^4`)**:
    For every `A : blockLinks L → M_N(ℂ)` vanishing on `axialSpanningTree L` (`L ≥ 1`),
    `((1 : ℝ) / (3 * L^2 * (L + 1)^2)) * ∑ l, frobNormSq (A l) ≤ linearizedWilsonAction L A`
    (`≥ 1 / 108` at `L = 2`). -/
theorem axial_coercivity_block {N : ℕ} (L : ℕ) (hL : 1 ≤ L)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (hax : ∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → A l = 0) :
    ((1 : ℝ) / (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2)) *
        (∑ l : blockLinks L, BalabanSmallField.frobNormSq (A l)) ≤
      linearizedWilsonAction L A := by
  rw [sum_frobNormSq_eq_sum_scalar, linearizedWilsonAction_eq_sum_scalar, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_add]
  have hre : ∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → entryRe A i j l = 0 := by
    intro l hl
    simp [entryRe, hax l hl]
  have him : ∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → entryIm A i j l = 0 := by
    intro l hl
    simp [entryIm, hax l hl]
  exact add_le_add (axial_coercivity_scalar L hL _ hre) (axial_coercivity_scalar L hL _ him)

/-! ## Section 6: Exact 4D Discrete Poincaré Lemma (`ker d₁ = im d₀`) -/

lemma isInsuN_zero {N : ℕ} : LoopEquations.IsInsuN (0 : Matrix (Fin N) (Fin N) ℂ) := by
  exact ⟨by simp, by simp⟩

lemma isInsuN_add {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (X + Y) := by
  refine ⟨?_, ?_⟩
  · rw [star_add, hX.1, hY.1, neg_add]
  · rw [Matrix.trace_add, hX.2, hY.2, add_zero]

lemma isInsuN_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin N) (Fin N) ℂ)
    (hf : ∀ a ∈ s, LoopEquations.IsInsuN (f a)) :
    LoopEquations.IsInsuN (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInsuN_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isInsuN_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Exact chain-complex identity `d₁ (d₀ χ) = 0` on `B_L = [0, L]^4`. -/
theorem d1Block_d0Block_eq_zero {N : ℕ} (L : ℕ)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) (p : blockPlaquettes L) :
    d1Block L (d0Block L χ) p = 0 := by
  unfold d1Block
  dsimp only
  rw [extendBlockField_mem L _ (plaq_link1_mem p.2),
      extendBlockField_mem L _ (plaq_link2_mem p.2),
      extendBlockField_mem L _ (plaq_link3_mem p.2),
      extendBlockField_mem L _ (plaq_link4_mem p.2)]
  unfold d0Block
  dsimp only
  have hcomm :
      (⟨shiftSite (shiftSite p.1.site p.1.dir1) p.1.dir2,
          mem_blockSites_shift_of_mem_blockLinks (plaq_link2_mem p.2)⟩ : blockSites L) =
      ⟨shiftSite (shiftSite p.1.site p.1.dir2) p.1.dir1,
          mem_blockSites_shift_of_mem_blockLinks (plaq_link3_mem p.2)⟩ :=
    Subtype.ext (shiftSite_comm p.1.site p.1.dir1 p.1.dir2)
  rw [hcomm]
  abel

lemma d1Block_sub {N : ℕ} (L : ℕ)
    (A B : blockLinks L → Matrix (Fin N) (Fin N) ℂ) (p : blockPlaquettes L) :
    d1Block L (fun l => A l - B l) p = d1Block L A p - d1Block L B p := by
  unfold d1Block
  dsimp only
  rw [extendBlockField_mem L _ (plaq_link1_mem p.2),
      extendBlockField_mem L _ (plaq_link2_mem p.2),
      extendBlockField_mem L _ (plaq_link3_mem p.2),
      extendBlockField_mem L _ (plaq_link4_mem p.2),
      extendBlockField_mem L A (plaq_link1_mem p.2),
      extendBlockField_mem L A (plaq_link2_mem p.2),
      extendBlockField_mem L A (plaq_link3_mem p.2),
      extendBlockField_mem L A (plaq_link4_mem p.2),
      extendBlockField_mem L B (plaq_link1_mem p.2),
      extendBlockField_mem L B (plaq_link2_mem p.2),
      extendBlockField_mem L B (plaq_link3_mem p.2),
      extendBlockField_mem L B (plaq_link4_mem p.2)]
  abel

/-- Canonical tree-path potential `χ(x)` obtained by summing `A` along the unique path in
    `axialSpanningTree L` from the origin `0` to `x` (axes `3 → 2 → 1 → 0`). -/
def axialPathPotential {N : ℕ} (L : ℕ) (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (x : blockSites L) : Matrix (Fin N) (Fin N) ℂ :=
  let e := extendBlockField L A
  (∑ k ∈ Finset.range (x.1 3).toNat, e ⟨mkSite 0 0 0 (k : ℤ), 3⟩) +
  (∑ k ∈ Finset.range (x.1 2).toNat, e ⟨mkSite 0 0 (k : ℤ) (x.1 3), 2⟩) +
  (∑ k ∈ Finset.range (x.1 1).toNat, e ⟨mkSite 0 (k : ℤ) (x.1 2) (x.1 3), 1⟩) +
  (∑ k ∈ Finset.range (x.1 0).toNat, e ⟨mkSite (k : ℤ) (x.1 1) (x.1 2) (x.1 3), 0⟩)

lemma axialPathPotential_isInsuN {N : ℕ} (L : ℕ)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ l, LoopEquations.IsInsuN (A l)) (x : blockSites L) :
    LoopEquations.IsInsuN (axialPathPotential L A x) := by
  have he : ∀ l : Link, LoopEquations.IsInsuN (extendBlockField L A l) := by
    intro l
    by_cases hl : l ∈ blockLinks L
    · rw [extendBlockField_mem L A hl]; exact hA ⟨l, hl⟩
    · rw [extendBlockField_not_mem L A hl]; exact isInsuN_zero
  unfold axialPathPotential
  exact isInsuN_add (isInsuN_add (isInsuN_add
    (isInsuN_sum _ _ fun _ _ => he _)
    (isInsuN_sum _ _ fun _ _ => he _))
    (isInsuN_sum _ _ fun _ _ => he _))
    (isInsuN_sum _ _ fun _ _ => he _)

/-- On every link of the axial spanning tree `T_L`, `d₀ (axialPathPotential L A)` recovers `A`. -/
theorem d0Block_axialPathPotential_eq_on_tree {N : ℕ} (L : ℕ)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (l : blockLinks L) (hl : l.1 ∈ axialSpanningTree L) :
    d0Block L (axialPathPotential L A) l = A l := by
  have htr : isAxialTreeLink l.1 := (mem_axialSpanningTree_iff.mp hl).2
  have hxB : l.1.site ∈ blockSites L := mem_blockSites_site_of_mem_blockLinks l.2
  have hc0 : 0 ≤ l.1.site 0 := (mem_blockSites_iff.mp hxB 0).1
  have hc1 : 0 ≤ l.1.site 1 := (mem_blockSites_iff.mp hxB 1).1
  have hc2 : 0 ≤ l.1.site 2 := (mem_blockSites_iff.mp hxB 2).1
  have hc3 : 0 ≤ l.1.site 3 := (mem_blockSites_iff.mp hxB 3).1
  cases l with
  | mk lk hlk =>
    cases lk with
    | mk x μ =>
      simp only at htr hxB hc0 hc1 hc2 hc3
      unfold d0Block axialPathPotential
      dsimp only
      rcases fin4_cases μ with rfl | rfl | rfl | rfl
      · -- `μ = 0`
        have hs0 : (shiftSite x 0 0).toNat = (x 0).toNat + 1 := by
          rw [shiftSite_apply_same]; omega
        have hs1 : shiftSite x 0 1 = x 1 := shiftSite_apply_ne x (by decide)
        have hs2 : shiftSite x 0 2 = x 2 := shiftSite_apply_ne x (by decide)
        have hs3 : shiftSite x 0 3 = x 3 := shiftSite_apply_ne x (by decide)
        rw [hs0, hs1, hs2, hs3, Finset.sum_range_succ]
        have hmk : mkSite ((x 0).toNat : ℤ) (x 1) (x 2) (x 3) = x := by
          have h0 : ((x 0).toNat : ℤ) = x 0 := by omega
          rw [h0, mkSite_eta]
        rw [hmk, extendBlockField_mem L A hlk]
        abel
      · -- `μ = 1`, `x 0 = 0`
        have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
        have hs0 : shiftSite x 1 0 = 0 := by rw [shiftSite_apply_ne x (by decide), hx0]
        have hs1 : (shiftSite x 1 1).toNat = (x 1).toNat + 1 := by
          rw [shiftSite_apply_same]; omega
        have hs2 : shiftSite x 1 2 = x 2 := shiftSite_apply_ne x (by decide)
        have hs3 : shiftSite x 1 3 = x 3 := shiftSite_apply_ne x (by decide)
        rw [hs0, hx0, hs1, hs2, hs3, Finset.sum_range_succ]
        simp only [Int.toNat_zero, Finset.range_zero, Finset.sum_empty, add_zero]
        have hmk : mkSite 0 ((x 1).toNat : ℤ) (x 2) (x 3) = x := by
          have h1 : ((x 1).toNat : ℤ) = x 1 := by omega
          rw [← hx0, h1, mkSite_eta]
        rw [hmk, extendBlockField_mem L A hlk]
        abel
      · -- `μ = 2`, `x 0 = 0 ∧ x 1 = 0`
        have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
        have hx1 : x 1 = 0 := htr 1 (by dsimp only; decide)
        have hs0 : shiftSite x 2 0 = 0 := by rw [shiftSite_apply_ne x (by decide), hx0]
        have hs1 : shiftSite x 2 1 = 0 := by rw [shiftSite_apply_ne x (by decide), hx1]
        have hs2 : (shiftSite x 2 2).toNat = (x 2).toNat + 1 := by
          rw [shiftSite_apply_same]; omega
        have hs3 : shiftSite x 2 3 = x 3 := shiftSite_apply_ne x (by decide)
        rw [hs0, hx0, hs1, hx1, hs2, hs3, Finset.sum_range_succ]
        simp only [Int.toNat_zero, Finset.range_zero, Finset.sum_empty, add_zero]
        have hmk : mkSite 0 0 ((x 2).toNat : ℤ) (x 3) = x := by
          funext i
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [mkSite, hx0, hx1]
          omega
        rw [hmk, extendBlockField_mem L A hlk]
        abel
      · -- `μ = 3`, `x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0`
        have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
        have hx1 : x 1 = 0 := htr 1 (by dsimp only; decide)
        have hx2 : x 2 = 0 := htr 2 (by dsimp only; decide)
        have hs0 : shiftSite x 3 0 = 0 := by rw [shiftSite_apply_ne x (by decide), hx0]
        have hs1 : shiftSite x 3 1 = 0 := by rw [shiftSite_apply_ne x (by decide), hx1]
        have hs2 : shiftSite x 3 2 = 0 := by rw [shiftSite_apply_ne x (by decide), hx2]
        have hs3 : (shiftSite x 3 3).toNat = (x 3).toNat + 1 := by
          rw [shiftSite_apply_same]; omega
        rw [hs0, hx0, hs1, hx1, hs2, hx2, hs3, Finset.sum_range_succ]
        simp only [Int.toNat_zero, Finset.range_zero, Finset.sum_empty, add_zero]
        have hmk : mkSite 0 0 0 ((x 3).toNat : ℤ) = x := by
          funext i
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [mkSite, hx0, hx1, hx2]
          omega
        rw [hmk, extendBlockField_mem L A hlk]
        abel

/-- **Part 2 (Exact 4D Discrete Poincaré Lemma on `[0, L]^4`)**:
    For every `su(N)`-valued 1-cochain `A` on `B_L` (`L ≥ 1`), `Q_L(A) = 0` if and only if
    `A = d₀ χ` for some `su(N)`-valued 0-cochain `χ`. -/
theorem discrete_poincare_block {N : ℕ} (L : ℕ) (hL : 1 ≤ L)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ l, LoopEquations.IsInsuN (A l)) :
    linearizedWilsonAction L A = 0 ↔
      ∃ χ : blockSites L → Matrix (Fin N) (Fin N) ℂ,
        (∀ x, LoopEquations.IsInsuN (χ x)) ∧ A = d0Block L χ := by
  constructor
  · intro hQ0
    let χ := axialPathPotential L A
    let B : blockLinks L → Matrix (Fin N) (Fin N) ℂ := fun l => A l - d0Block L χ l
    have hQB : linearizedWilsonAction L B = 0 := by
      unfold linearizedWilsonAction
      have hcongr :
          (∑ p : blockPlaquettes L, BalabanSmallField.frobNormSq (d1Block L B p)) =
            ∑ p : blockPlaquettes L, BalabanSmallField.frobNormSq (d1Block L A p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [d1Block_sub, d1Block_d0Block_eq_zero, sub_zero]
      rw [hcongr]
      exact hQ0
    have hBtree : ∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → B l = 0 := by
      intro l hl
      dsimp only [B]
      rw [d0Block_axialPathPotential_eq_on_tree L A l hl, sub_self]
    have hcoerc := axial_coercivity_block L hL B hBtree
    rw [hQB] at hcoerc
    have hpos : (0 : ℝ) < (1 : ℝ) / (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2) := by
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hsum_nn : 0 ≤ ∑ l : blockLinks L, BalabanSmallField.frobNormSq (B l) :=
      Finset.sum_nonneg fun l _ => BalabanSmallField.frobNormSq_nonneg _
    have hsum_zero : ∑ l : blockLinks L, BalabanSmallField.frobNormSq (B l) = 0 := by
      nlinarith
    have hBzero : ∀ l : blockLinks L, B l = 0 := by
      intro l
      have hfl := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => BalabanSmallField.frobNormSq_nonneg (B k))).mp hsum_zero l (Finset.mem_univ l)
      exact (frobNormSq_eq_zero_iff (B l)).mp hfl
    refine ⟨χ, axialPathPotential_isInsuN L A hA, ?_⟩
    funext l
    exact sub_eq_zero.mp (hBzero l)
  · rintro ⟨χ, _, rfl⟩
    unfold linearizedWilsonAction
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [d1Block_d0Block_eq_zero]
    exact (frobNormSq_eq_zero_iff 0).mpr rfl

/-! ## Section 7: Canonical Gap Statement & Main Theorem (`YM-W509`) -/

/-- **Gap YM-W509 (4D Block-Spin Discrete Bochner–Weitzenböck Decoupling & Gauge Coercivity)**:
    On the 4D hypercubic block `B_L = [0, L]^4` (`N ≥ 1`, `L ≥ 1`):
    1. Positive-semidefiniteness and exact quadratic form `Q_L(A) = ⟨A, Δ_block A⟩_F`;
    2. Exact 4D discrete Poincaré lemma (`ker d₁ = im d₀`) on `su(N)`-valued 1-cochains;
    3. Sharp Landau-gauge coercivity `2 / (m(m+1))` (`m = (L+1)/2`, `≥ 1` at `L = 2`) via
       exact free-BC Bochner–Weitzenböck diagonalization;
    4. Complete tree-axial gauge coercivity `1 / (3 L² (L + 1)²)` (`≥ 1 / 108` at `L = 2`). -/
def Stmt_BlockGaugeLaplacianCoercivity : Prop :=
  ∀ (N L : ℕ), 1 ≤ N → 1 ≤ L →
    (∀ A : blockLinks L → Matrix (Fin N) (Fin N) ℂ,
      0 ≤ linearizedWilsonAction L A ∧
      linearizedWilsonAction L A = blockInner L A (blockGaugeLaplacian L A)) ∧
    (∀ A : blockLinks L → Matrix (Fin N) (Fin N) ℂ,
      (∀ l, LoopEquations.IsInsuN (A l)) →
      (linearizedWilsonAction L A = 0 ↔
        ∃ χ : blockSites L → Matrix (Fin N) (Fin N) ℂ,
          (∀ x, LoopEquations.IsInsuN (χ x)) ∧ A = d0Block L χ)) ∧
    (∀ A : blockLinks L → Matrix (Fin N) (Fin N) ℂ,
      (∀ x : blockSites L, d0AdjBlock L A x = 0) →
      let m : ℕ := (L + 1) / 2
      ((2 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1))) * (∑ l : blockLinks L, BalabanSmallField.frobNormSq (A l)) ≤
        linearizedWilsonAction L A) ∧
    (∀ A : blockLinks L → Matrix (Fin N) (Fin N) ℂ,
      (∀ l : blockLinks L, l.1 ∈ axialSpanningTree L → A l = 0) →
      ((1 : ℝ) / (3 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2)) *
          (∑ l : blockLinks L, BalabanSmallField.frobNormSq (A l)) ≤
        linearizedWilsonAction L A)

theorem block_gauge_laplacian_coercivity : Stmt_BlockGaugeLaplacianCoercivity := by
  intro N L _hN hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    exact ⟨linearizedWilsonAction_nonneg L A, linearizedWilsonAction_eq_blockInner L A⟩
  · intro A hA
    exact discrete_poincare_block L hL A hA
  · intro A hdiv
    exact landau_coercivity_block L hL A hdiv
  · intro A hax
    exact axial_coercivity_block L hL A hax

end YangMillsMassGap.Research.BalabanLaplacian
