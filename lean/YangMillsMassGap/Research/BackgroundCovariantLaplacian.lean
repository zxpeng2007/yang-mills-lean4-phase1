import YangMillsMassGap.Defs
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.BalabanSmallField
import YangMillsMassGap.Research.BalabanBlockSpin
import YangMillsMassGap.Research.BalabanLaplacian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Background-Field Covariant Derivative & Faddeev–Popov Ghost Laplacian Coercivity (`YM-W617`)

Building directly on `YangMillsMassGap.Research.BalabanLaplacian` (`YM-W509`), this module
formalizes the discrete 4D lattice background-field covariant derivative `D_U`, its exact
adjoint covariant divergence `D_U^*`, and the Faddeev–Popov ghost Laplacian
`Δ_U^ghost = D_U^* D_U` on `su(N)`-valued site fields over the hypercubic block
`B_L = blockSites L = [0, L]^4 ⊂ ℤ⁴` (`N ≥ 1`, `L ≥ 1`):

- `(D_U χ)(x, μ) = U(x, μ) χ(x + e_μ) U(x, μ)⁻¹ - χ(x)` for `(x, μ) ∈ blockLinks L`,
- `(D_U^* A)(y) = ∑_{μ : Fin 4} (U(y - e_μ, μ)⁻¹ A(y - e_μ, μ) U(y - e_μ, μ) - A(y, μ))`
  (restricted to in-box links via `extendBlockField L A`),
- `Δ_U^ghost χ = D_U^* (D_U χ)`.

We prove:
0. **Lie-Algebra Closure & Flat Agreement**: `D_U`, `D_U^*`, and `Δ_U^ghost` preserve `su(N)`
   (`LoopEquations.IsInsuN`), and at the flat configuration `U ≡ 1` they agree identically with
   `BalabanLaplacian.d0Block` and `BalabanLaplacian.d0AdjBlock`.
1. **Exact Local Gauge Covariance**: under `U ↦ gaugeAct g U`,
   `D_{g · U} (Ad_g χ) = Ad_g (D_U χ)`, `D_{g · U}^* (Ad_g A) = Ad_g (D_U^* A)`, and
   `Δ_{g · U}^ghost (Ad_g χ) = Ad_g (Δ_U^ghost χ)`.
2. **Exact Adjointness, Symmetry & Positive-Semidefiniteness**:
   `⟨D_U χ, A⟩_link = ⟨χ, D_U^* A⟩_site`, symmetry `⟨χ, Δ_U^ghost ψ⟩ = ⟨Δ_U^ghost χ, ψ⟩`,
   and `0 ≤ ⟨χ, Δ_U^ghost χ⟩_site = ∑_l ‖(D_U χ)(l)‖_F²`.
3. **Exact Kernel Characterization at Flat Background `U = 1`**:
   `Δ_1^ghost χ = 0` if and only if `χ` is constant on `blockSites L`.
4. **Uniform Strict Coercivity**:
   - **(4a) Mean-Zero Subspace (`1^⊥`, `∑ x, χ x = 0`)**: via an elementary zero-FFT 1D Neumann
     Poincaré inequality (`8 / (L + 1)²`), 4D ANOVA variance tensorization, and exact Frobenius
     perturbation bounds, every small-field background configuration obeying
     `‖(U l).1 - 1‖_F ≤ 1 / (4 * (L + 1))` on `blockLinks L` satisfies the scale-optimal lower bound
     `(3 / (L + 1)²) * ∑ x, ‖χ x‖_F² ≤ ⟨χ, Δ_U^ghost χ⟩_site`.
   - **(4b) Pinned-Origin Subspace (`χ(0) = 0`)**: via exact non-abelian parallel-transport gauge
     fixing along `axialSpanningTree L` and 4-stage prefix telescoping, EVERY background
     configuration `U : GaugeConfig N` satisfies
     `(1 / (4 * L² * (L + 1)³)) * ∑ x, ‖χ x‖_F² ≤ ⟨χ, Δ_U^ghost χ⟩_site`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap YangMillsMassGap.Research
open YangMillsMassGap.Research.BalabanLaplacian

namespace YangMillsMassGap.Research.BackgroundCovariantLaplacian

/-! ## Section 1: `SU(N)` Unitary Algebra & Adjoint Representation -/

/-- The flat background gauge configuration `U ≡ 1` on `ℤ⁴`. -/
def flatConfig (N : ℕ) : GaugeConfig N :=
  fun _ => (1 : SUN N)

/-- The origin lattice site `0 ∈ ℤ⁴`. -/
def zeroSite : Site :=
  fun _ => 0

lemma zeroSite_mem_blockSites (L : ℕ) : zeroSite ∈ blockSites L := by
  rw [mem_blockSites_iff]
  intro μ
  simp [zeroSite]

/-- The origin `0` viewed as a site in `blockSites L`. -/
def zeroBlockSite (L : ℕ) : blockSites L :=
  ⟨zeroSite, zeroSite_mem_blockSites L⟩

lemma sun_mul_star_self {N : ℕ} (u : SUN N) :
    u.1 * star u.1 = (1 : Matrix (Fin N) (Fin N) ℂ) :=
  (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_specialUnitaryGroup_iff).mp u.2).1

lemma sun_star_mul_self {N : ℕ} (u : SUN N) :
    star u.1 * u.1 = (1 : Matrix (Fin N) (Fin N) ℂ) :=
  (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_specialUnitaryGroup_iff).mp u.2).1

lemma sun_mul_inv_val {N : ℕ} (u : SUN N) :
    u.1 * (u⁻¹).1 = (1 : Matrix (Fin N) (Fin N) ℂ) :=
  congrArg Subtype.val (mul_inv_cancel u)

lemma sun_inv_mul_val {N : ℕ} (u : SUN N) :
    (u⁻¹).1 * u.1 = (1 : Matrix (Fin N) (Fin N) ℂ) :=
  congrArg Subtype.val (inv_mul_cancel u)

lemma sun_inv_val_eq_star {N : ℕ} (u : SUN N) :
    (u⁻¹).1 = star u.1 := by
  calc
    (u⁻¹).1 = 1 * (u⁻¹).1 := (Matrix.one_mul _).symm
    _ = (star u.1 * u.1) * (u⁻¹).1 := by rw [sun_star_mul_self u]
    _ = star u.1 * (u.1 * (u⁻¹).1) := Matrix.mul_assoc _ _ _
    _ = star u.1 * 1 := by rw [sun_mul_inv_val u]
    _ = star u.1 := Matrix.mul_one _

lemma sun_star_inv_val {N : ℕ} (u : SUN N) :
    star (u⁻¹).1 = u.1 := by
  rw [sun_inv_val_eq_star u, star_star]

/-- Adjoint action `Ad_u(X) = u X u⁻¹` of `u ∈ SU(N)` on `M_N(ℂ)`. -/
def adjointAct {N : ℕ} (u : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  u.1 * X * (u⁻¹).1

@[simp] lemma adjointAct_one {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    adjointAct (1 : SUN N) X = X := by
  unfold adjointAct
  have h1 : ((1 : SUN N)).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
  have hinv : ((1 : SUN N)⁻¹).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [inv_one]; rfl
  rw [h1, hinv, Matrix.one_mul, Matrix.mul_one]

@[simp] lemma adjointAct_zero {N : ℕ} (u : SUN N) :
    adjointAct u (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  simp [adjointAct]

lemma adjointAct_add {N : ℕ} (u : SUN N) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    adjointAct u (X + Y) = adjointAct u X + adjointAct u Y := by
  simp [adjointAct, Matrix.mul_add, Matrix.add_mul]

lemma adjointAct_sub {N : ℕ} (u : SUN N) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    adjointAct u (X - Y) = adjointAct u X - adjointAct u Y := by
  simp [adjointAct, Matrix.mul_sub, Matrix.sub_mul]

lemma adjointAct_sum {N : ℕ} {ι : Type*} (s : Finset ι) (u : SUN N)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    adjointAct u (∑ i ∈ s, f i) = ∑ i ∈ s, adjointAct u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjointAct_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, adjointAct_add, ih, Finset.sum_insert ha]

lemma adjointAct_mul {N : ℕ} (u v : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) :
    adjointAct (u * v) X = adjointAct u (adjointAct v X) := by
  unfold adjointAct
  have hmul : (u * v).1 = u.1 * v.1 := rfl
  have hinv : ((u * v)⁻¹).1 = (v⁻¹).1 * (u⁻¹).1 := by
    rw [mul_inv_rev]; rfl
  rw [hmul, hinv]
  simp only [Matrix.mul_assoc]

lemma adjointAct_inv_cancel {N : ℕ} (u : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) :
    adjointAct u⁻¹ (adjointAct u X) = X := by
  rw [← adjointAct_mul, inv_mul_cancel, adjointAct_one]

lemma adjointAct_cancel_inv {N : ℕ} (u : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) :
    adjointAct u (adjointAct u⁻¹ X) = X := by
  rw [← adjointAct_mul, mul_inv_cancel, adjointAct_one]

lemma adjointAct_isInsuN {N : ℕ} (u : SUN N) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    LoopEquations.IsInsuN (adjointAct u X) := by
  unfold adjointAct
  refine ⟨?_, ?_⟩
  · rw [star_mul, star_mul, sun_star_inv_val u, ← sun_inv_val_eq_star u, hX.1]
    simp [Matrix.mul_assoc]
  · rw [Matrix.trace_mul_cycle, sun_inv_mul_val u, Matrix.one_mul, hX.2]

lemma isInsuN_sub {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (X - Y) := by
  refine ⟨?_, ?_⟩
  · rw [star_sub, hX.1, hY.1]; abel
  · rw [Matrix.trace_sub, hX.2, hY.2, sub_zero]

/-- Exact unitary adjointness of `Ad_u` in the Frobenius inner product:
    `⟨Ad_u X, Y⟩_F = ⟨X, Ad_{u⁻¹} Y⟩_F`. -/
lemma frobInner_adjointAct_left {N : ℕ} (u : SUN N) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (adjointAct u X) Y = frobInner X (adjointAct u⁻¹ Y) := by
  unfold frobInner adjointAct
  congr 1
  rw [star_mul, star_mul, sun_star_inv_val u, ← sun_inv_val_eq_star u, inv_inv]
  have h1 : u.1 * (star X * (u⁻¹).1) * Y = u.1 * (star X * ((u⁻¹).1 * Y)) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Exact unitary invariance of the Frobenius inner product under `Ad_u`. -/
lemma frobInner_adjointAct {N : ℕ} (u : SUN N) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (adjointAct u X) (adjointAct u Y) = frobInner X Y := by
  rw [frobInner_adjointAct_left, adjointAct_inv_cancel]

/-- Exact unitary invariance of `frobNormSq` under `Ad_u`. -/
lemma frobNormSq_adjointAct {N : ℕ} (u : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) :
    BalabanSmallField.frobNormSq (adjointAct u X) = BalabanSmallField.frobNormSq X := by
  rw [← frobInner_self, ← frobInner_self, frobInner_adjointAct]

/-- Exact right-unitary invariance of `frobNormSq` (`‖X u‖_F² = ‖X‖_F²`). -/
lemma frobNormSq_mul_sun {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (u : SUN N) :
    BalabanSmallField.frobNormSq (X * u.1) = BalabanSmallField.frobNormSq X := by
  rw [BalabanSmallField.frobNormSq_eq_re_trace_mul_star,
    BalabanSmallField.frobNormSq_eq_re_trace_mul_star]
  congr 1
  rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc u.1 (star u.1) (star X),
    sun_mul_star_self u, Matrix.one_mul]

/-- Exact right-unitary invariance of `frobNorm` (`‖X u‖_F = ‖X‖_F`). -/
lemma frobNorm_mul_sun {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (u : SUN N) :
    BalabanBlockSpin.frobNorm (X * u.1) = BalabanBlockSpin.frobNorm X := by
  unfold BalabanBlockSpin.frobNorm
  rw [frobNormSq_mul_sun]

/-! ## Section 2: Background-Field Covariant Derivative `D_U`, Adjoint `D_U^*`, & Ghost Laplacian -/

/-- Local adjoint gauge action on site fields over `B_L`: `(Ad_g χ)(x) = g(x) χ(x) g(x)⁻¹`. -/
def siteGaugeAct {N : ℕ} (L : ℕ) (g : GaugeTransform N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    blockSites L → Matrix (Fin N) (Fin N) ℂ :=
  fun x => adjointAct (g x.1) (χ x)

/-- Local adjoint gauge action on link fields over `B_L`: `(Ad_g A)(x, μ) = g(x) A(x, μ) g(x)⁻¹`. -/
def linkGaugeAct {N : ℕ} (L : ℕ) (g : GaugeTransform N)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    blockLinks L → Matrix (Fin N) (Fin N) ℂ :=
  fun l => adjointAct (g l.1.site) (A l)

/-- Real Frobenius inner product on 0-cochains (site fields) over `B_L`. -/
def siteInner {N : ℕ} (L : ℕ)
    (χ ψ : blockSites L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ x : blockSites L, frobInner (χ x) (ψ x)

/-- Total Frobenius norm squared `‖χ‖_site² = ∑_{x ∈ B_L} ‖χ(x)‖_F²` on site fields. -/
def siteNormSq {N : ℕ} (L : ℕ)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ x : blockSites L, BalabanSmallField.frobNormSq (χ x)

lemma siteInner_self {N : ℕ} (L : ℕ) (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    siteInner L χ χ = siteNormSq L χ :=
  Finset.sum_congr rfl fun x _ => frobInner_self (χ x)

lemma siteInner_comm {N : ℕ} (L : ℕ) (χ ψ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    siteInner L χ ψ = siteInner L ψ χ :=
  Finset.sum_congr rfl fun x _ => frobInner_comm (χ x) (ψ x)

lemma siteNormSq_nonneg {N : ℕ} (L : ℕ) (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ siteNormSq L χ :=
  Finset.sum_nonneg fun x _ => BalabanSmallField.frobNormSq_nonneg (χ x)

lemma siteNormSq_siteGaugeAct {N : ℕ} (L : ℕ) (g : GaugeTransform N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    siteNormSq L (siteGaugeAct L g χ) = siteNormSq L χ :=
  Finset.sum_congr rfl fun x _ => frobNormSq_adjointAct (g x.1) (χ x)

/-- Discrete lattice background-field covariant derivative `D_U` on `B_L = [0, L]^4`:
    `(D_U χ)(x, μ) = U(x, μ) χ(x + e_μ) U(x, μ)⁻¹ - χ(x)`. -/
def covDerivBlock {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    blockLinks L → Matrix (Fin N) (Fin N) ℂ :=
  fun l =>
    adjointAct (U l.1)
      (χ ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩) -
    χ ⟨l.1.site, mem_blockSites_site_of_mem_blockLinks l.2⟩

/-- Discrete lattice background-field covariant divergence `D_U^*` on `B_L = [0, L]^4`
    (exact Frobenius adjoint of `D_U` with free boundary conditions):
    `(D_U^* A)(y) = ∑_{μ : Fin 4} (U(y - e_μ, μ)⁻¹ A(y - e_μ, μ) U(y - e_μ, μ) - A(y, μ))`,
    where exterior links vanish via `extendBlockField L A`. -/
def covDivBlock {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    blockSites L → Matrix (Fin N) (Fin N) ℂ :=
  fun y =>
    let e := extendBlockField L A
    ∑ μ : Fin 4,
      (adjointAct (U ⟨unshiftSite y.1 μ, μ⟩)⁻¹ (e ⟨unshiftSite y.1 μ, μ⟩) - e ⟨y.1, μ⟩)

/-- Faddeev–Popov background-field ghost Laplacian `Δ_U^ghost = D_U^* D_U` on `B_L`. -/
def ghostLaplacianBlock {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    blockSites L → Matrix (Fin N) (Fin N) ℂ :=
  covDivBlock L U (covDerivBlock L U χ)

/-- Ghost Dirichlet energy `E_U(χ) = ∑_{l ∈ E_L} ‖(D_U χ)(l)‖_F²`. -/
def ghostEnergy {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ l : blockLinks L, BalabanSmallField.frobNormSq (covDerivBlock L U χ l)

/-! ### Part 0: `su(N)` Preservation and Exact Flat-Background Agreement with `BalabanLaplacian` -/

lemma covDerivBlock_isInsuN {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ)
    (hχ : ∀ x, LoopEquations.IsInsuN (χ x)) :
    ∀ l, LoopEquations.IsInsuN (covDerivBlock L U χ l) := fun l =>
  isInsuN_sub (adjointAct_isInsuN (U l.1) (hχ _)) (hχ _)

lemma covDivBlock_isInsuN {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ l, LoopEquations.IsInsuN (A l)) :
    ∀ y, LoopEquations.IsInsuN (covDivBlock L U A y) := by
  have he : ∀ l : Link, LoopEquations.IsInsuN (extendBlockField L A l) := by
    intro l
    by_cases hl : l ∈ blockLinks L
    · rw [extendBlockField_mem L A hl]; exact hA ⟨l, hl⟩
    · rw [extendBlockField_not_mem L A hl]; exact isInsuN_zero
  intro y
  unfold covDivBlock
  exact isInsuN_sum Finset.univ _ fun μ _ =>
    isInsuN_sub (adjointAct_isInsuN _ (he _)) (he _)

lemma ghostLaplacianBlock_isInsuN {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ)
    (hχ : ∀ x, LoopEquations.IsInsuN (χ x)) :
    ∀ y, LoopEquations.IsInsuN (ghostLaplacianBlock L U χ y) :=
  covDivBlock_isInsuN L U (covDerivBlock L U χ) (covDerivBlock_isInsuN L U χ hχ)

theorem covDerivBlock_flat {N : ℕ} (L : ℕ)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    covDerivBlock L (flatConfig N) χ = d0Block L χ := by
  funext l
  simp [covDerivBlock, flatConfig, d0Block]

theorem covDivBlock_flat {N : ℕ} (L : ℕ)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    covDivBlock L (flatConfig N) A = d0AdjBlock L A := by
  funext y
  simp [covDivBlock, flatConfig, d0AdjBlock]

/-! ### Part 1: Exact Gauge Covariance of `D_U`, `D_U^*`, and `Δ_U^ghost` -/

/-- Exact gauge covariance `D_{g · U} (Ad_g χ) = Ad_g (D_U χ)`. -/
theorem covDerivBlock_gaugeAct {N : ℕ} (L : ℕ) (g : GaugeTransform N) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    covDerivBlock L (gaugeAct g U) (siteGaugeAct L g χ) =
      linkGaugeAct L g (covDerivBlock L U χ) := by
  funext l
  unfold covDerivBlock siteGaugeAct linkGaugeAct gaugeAct
  dsimp only
  rw [← adjointAct_mul, mul_assoc (g l.1.site * U l.1), inv_mul_cancel, mul_one,
    adjointAct_mul, ← adjointAct_sub]

/-- Exact gauge covariance `D_{g · U}^* (Ad_g A) = Ad_g (D_U^* A)`. -/
theorem covDivBlock_gaugeAct {N : ℕ} (L : ℕ) (g : GaugeTransform N) (U : GaugeConfig N)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    covDivBlock L (gaugeAct g U) (linkGaugeAct L g A) =
      siteGaugeAct L g (covDivBlock L U A) := by
  funext y
  unfold covDivBlock siteGaugeAct
  dsimp only
  rw [adjointAct_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [adjointAct_sub]
  have hext : ∀ l : Link,
      extendBlockField L (linkGaugeAct L g A) l = adjointAct (g l.site) (extendBlockField L A l) := by
    intro l
    by_cases hl : l ∈ blockLinks L
    · rw [extendBlockField_mem L _ hl, extendBlockField_mem L _ hl]; rfl
    · rw [extendBlockField_not_mem L _ hl, extendBlockField_not_mem L _ hl, adjointAct_zero]
  rw [hext ⟨unshiftSite y.1 μ, μ⟩, hext ⟨y.1, μ⟩]
  dsimp only
  have hterm :
      adjointAct (gaugeAct g U ⟨unshiftSite y.1 μ, μ⟩)⁻¹
          (adjointAct (g (unshiftSite y.1 μ)) (extendBlockField L A ⟨unshiftSite y.1 μ, μ⟩)) =
        adjointAct (g y.1)
          (adjointAct (U ⟨unshiftSite y.1 μ, μ⟩)⁻¹ (extendBlockField L A ⟨unshiftSite y.1 μ, μ⟩)) := by
    rw [← adjointAct_mul, ← adjointAct_mul]
    have hgrp :
        (gaugeAct g U ⟨unshiftSite y.1 μ, μ⟩)⁻¹ * g (unshiftSite y.1 μ) =
          g y.1 * (U ⟨unshiftSite y.1 μ, μ⟩)⁻¹ := by
      unfold gaugeAct
      dsimp only
      rw [shiftSite_unshiftSite, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, mul_assoc,
        inv_mul_cancel, mul_one]
    rw [hgrp]
  rw [hterm]

/-- Exact gauge covariance `Δ_{g · U}^ghost (Ad_g χ) = Ad_g (Δ_U^ghost χ)`. -/
theorem ghostLaplacianBlock_gaugeAct {N : ℕ} (L : ℕ) (g : GaugeTransform N) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    ghostLaplacianBlock L (gaugeAct g U) (siteGaugeAct L g χ) =
      siteGaugeAct L g (ghostLaplacianBlock L U χ) := by
  unfold ghostLaplacianBlock
  rw [covDerivBlock_gaugeAct, covDivBlock_gaugeAct]

/-- Exact gauge invariance of the ghost Dirichlet energy `E_{g · U}(Ad_g χ) = E_U(χ)`. -/
theorem ghostEnergy_gaugeAct {N : ℕ} (L : ℕ) (g : GaugeTransform N) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    ghostEnergy L (gaugeAct g U) (siteGaugeAct L g χ) = ghostEnergy L U χ := by
  unfold ghostEnergy
  rw [covDerivBlock_gaugeAct]
  refine Finset.sum_congr rfl fun l _ => frobNormSq_adjointAct (g l.1.site) _

/-! ### Part 2: Exact Adjointness, Symmetry, and Positive-Semidefiniteness -/

/-- Zero-extension of a block site field `χ : blockSites L → M_N(ℂ)` to all of `Site`. -/
def extendSiteField {N : ℕ} (L : ℕ) (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    Site → Matrix (Fin N) (Fin N) ℂ :=
  fun x => if hx : x ∈ blockSites L then χ ⟨x, hx⟩ else 0

lemma extendSiteField_mem {N : ℕ} (L : ℕ) (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ)
    {x : Site} (hx : x ∈ blockSites L) :
    extendSiteField L χ x = χ ⟨x, hx⟩ := by
  simp [extendSiteField, hx]

/-- Exact Frobenius adjoint identity `⟨D_U χ, A⟩_link = ⟨χ, D_U^* A⟩_site` on `B_L`. -/
theorem blockInner_covDerivBlock_eq_siteInner_covDivBlock {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ)
    (A : blockLinks L → Matrix (Fin N) (Fin N) ℂ) :
    blockInner L (covDerivBlock L U χ) A = siteInner L χ (covDivBlock L U A) := by
  set e := extendBlockField L A
  set c := extendSiteField L χ
  -- Express LHS over `l ∈ blockLinks L` split into target-site and base-site terms
  have hc : ∀ x (hx : x ∈ blockSites L), c x = χ ⟨x, hx⟩ :=
    fun x hx => extendSiteField_mem L χ hx
  have he : ∀ l (hl : l ∈ blockLinks L), e l = A ⟨l, hl⟩ :=
    fun l hl => extendBlockField_mem L A hl
  have hlhs :
      blockInner L (covDerivBlock L U χ) A =
        (∑ l ∈ blockLinks L,
          frobInner (c (shiftSite l.site l.dir)) (adjointAct (U l)⁻¹ (e l))) -
        (∑ l ∈ blockLinks L, frobInner (c l.site) (e l)) := by
    unfold blockInner
    have hsplit :
        (∑ l : blockLinks L, frobInner (covDerivBlock L U χ l) (A l)) =
          (∑ l : blockLinks L,
            frobInner (c (shiftSite l.1.site l.1.dir)) (adjointAct (U l.1)⁻¹ (e l.1))) -
          (∑ l : blockLinks L, frobInner (c l.1.site) (e l.1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold covDerivBlock
      rw [frobInner_sub_left, frobInner_adjointAct_left,
        hc _ (mem_blockSites_shift_of_mem_blockLinks l.2),
        hc _ (mem_blockSites_site_of_mem_blockLinks l.2),
        he _ l.2]
    rw [hsplit]
    exact congrArg₂ (· - ·)
      (Finset.sum_coe_sort (blockLinks L)
        (fun l => frobInner (c (shiftSite l.site l.dir)) (adjointAct (U l)⁻¹ (e l))))
      (Finset.sum_coe_sort (blockLinks L) (fun l => frobInner (c l.site) (e l)))
  -- Express RHS over `μ : Fin 4` and `y ∈ blockSites L`
  have hrhs :
      siteInner L χ (covDivBlock L U A) =
        (∑ μ : Fin 4, ∑ y ∈ blockSites L,
          frobInner (c y) (adjointAct (U ⟨unshiftSite y μ, μ⟩)⁻¹ (e ⟨unshiftSite y μ, μ⟩))) -
        (∑ μ : Fin 4, ∑ y ∈ blockSites L, frobInner (c y) (e ⟨y, μ⟩)) := by
    unfold siteInner covDivBlock
    have h1 :
        (∑ y : blockSites L,
          frobInner (χ y) (∑ μ : Fin 4,
            (adjointAct (U ⟨unshiftSite y.1 μ, μ⟩)⁻¹ (e ⟨unshiftSite y.1 μ, μ⟩) - e ⟨y.1, μ⟩))) =
        (∑ y ∈ blockSites L, ∑ μ : Fin 4,
          frobInner (c y) (adjointAct (U ⟨unshiftSite y μ, μ⟩)⁻¹ (e ⟨unshiftSite y μ, μ⟩))) -
        (∑ y ∈ blockSites L, ∑ μ : Fin 4, frobInner (c y) (e ⟨y, μ⟩)) := by
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.sum_coe_sort (blockSites L)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [frobInner_sum_right, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [frobInner_sub_right, hc _ y.2]
    rw [h1, Finset.sum_comm, Finset.sum_comm (s := blockSites L)]
  -- Fiberwise partition of `blockLinks L` by direction `μ : Fin 4`
  have hpart1 :
      (∑ l ∈ blockLinks L,
        frobInner (c (shiftSite l.site l.dir)) (adjointAct (U l)⁻¹ (e l))) =
      ∑ μ : Fin 4, ∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ),
        frobInner (c (shiftSite l.site l.dir)) (adjointAct (U l)⁻¹ (e l)) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun l : Link => l.dir)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _) _).symm
  have hpart2 :
      (∑ l ∈ blockLinks L, frobInner (c l.site) (e l)) =
      ∑ μ : Fin 4, ∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ),
        frobInner (c l.site) (e l) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun l : Link => l.dir)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _) _).symm
  -- Match each direction `μ` for the shifted (incoming) sum
  have hmatch1 : ∀ μ : Fin 4,
      (∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ),
        frobInner (c (shiftSite l.site l.dir)) (adjointAct (U l)⁻¹ (e l))) =
      ∑ y ∈ blockSites L,
        frobInner (c y) (adjointAct (U ⟨unshiftSite y μ, μ⟩)⁻¹ (e ⟨unshiftSite y μ, μ⟩)) := by
    intro μ
    let Sy : Finset Site := (blockSites L).filter fun y => 1 ≤ y μ
    have hsub :
        (∑ y ∈ Sy,
          frobInner (c y) (adjointAct (U ⟨unshiftSite y μ, μ⟩)⁻¹ (e ⟨unshiftSite y μ, μ⟩))) =
        ∑ y ∈ blockSites L,
          frobInner (c y) (adjointAct (U ⟨unshiftSite y μ, μ⟩)⁻¹ (e ⟨unshiftSite y μ, μ⟩)) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
      have hnot1 : ¬(1 ≤ y μ) := fun h1 => hnot (Finset.mem_filter.mpr ⟨hy, h1⟩)
      have hnotL : Link.mk (unshiftSite y μ) μ ∉ blockLinks L := by
        rw [mem_blockLinks_unshift_iff hy]; exact hnot1
      simp [e, extendBlockField_not_mem L A hnotL, adjointAct_zero, frobInner_zero_right]
    rw [← hsub]
    refine Finset.sum_nbij' (fun l => shiftSite l.site μ) (fun y => Link.mk (unshiftSite y μ) μ)
      ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
      have hxB := mem_blockSites_site_of_mem_blockLinks hlB
      have hshB := mem_blockSites_shift_of_mem_blockLinks hlB
      rw [hdir] at hshB
      refine Finset.mem_filter.mpr ⟨hshB, ?_⟩
      have h0 := (mem_blockSites_iff.mp hxB μ).1
      rw [shiftSite_apply_same]; omega
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, h1⟩
      exact Finset.mem_filter.mpr ⟨(mem_blockLinks_unshift_iff hyB).mpr h1, rfl⟩
    · intro l hl
      have hdir := (Finset.mem_filter.mp hl).2
      cases l with
      | mk x d =>
        simp only at hdir; subst hdir
        simp [unshiftSite_shiftSite]
    · intro y _
      exact shiftSite_unshiftSite y μ
    · intro l hl
      have hdir := (Finset.mem_filter.mp hl).2
      cases l with
      | mk x d =>
        simp only at hdir; subst hdir
        simp [unshiftSite_shiftSite]
  -- Match each direction `μ` for the unshifted (outgoing) sum
  have hmatch2 : ∀ μ : Fin 4,
      (∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ), frobInner (c l.site) (e l)) =
      ∑ y ∈ blockSites L, frobInner (c y) (e ⟨y, μ⟩) := by
    intro μ
    let Sx : Finset Site := (blockSites L).filter fun y => y μ < (L : ℤ)
    have hsub :
        (∑ y ∈ Sx, frobInner (c y) (e ⟨y, μ⟩)) =
        ∑ y ∈ blockSites L, frobInner (c y) (e ⟨y, μ⟩) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
      have hnotlt : ¬(y μ < (L : ℤ)) := fun hlt => hnot (Finset.mem_filter.mpr ⟨hy, hlt⟩)
      have hnotL : Link.mk y μ ∉ blockLinks L := by
        rw [mem_blockLinks_iff_lt]; exact fun h => hnotlt h.2
      simp [e, extendBlockField_not_mem L A hnotL, frobInner_zero_right]
    rw [← hsub]
    refine Finset.sum_nbij' (fun l => l.site) (fun y => Link.mk y μ) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
      rcases mem_blockLinks_iff_lt.mp hlB with ⟨hxB, hlt⟩
      rw [hdir] at hlt
      exact Finset.mem_filter.mpr ⟨hxB, hlt⟩
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, hlt⟩
      exact Finset.mem_filter.mpr ⟨mem_blockLinks_iff_lt.mpr ⟨hyB, hlt⟩, rfl⟩
    · intro l hl
      have hdir := (Finset.mem_filter.mp hl).2
      cases l with
      | mk x d => simp only at hdir; subst hdir; rfl
    · intro _ _; rfl
    · intro l hl
      have hdir := (Finset.mem_filter.mp hl).2
      cases l with
      | mk x d => simp only at hdir; subst hdir; rfl
  rw [hlhs, hrhs, hpart1, hpart2]
  congr 1
  · exact Finset.sum_congr rfl fun μ _ => hmatch1 μ
  · exact Finset.sum_congr rfl fun μ _ => hmatch2 μ

/-- Exact bilinear Dirichlet form identity `⟨χ, Δ_U^ghost ψ⟩_site = ⟨D_U χ, D_U ψ⟩_link`. -/
theorem siteInner_ghostLaplacianBlock {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ ψ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    siteInner L χ (ghostLaplacianBlock L U ψ) =
      blockInner L (covDerivBlock L U χ) (covDerivBlock L U ψ) :=
  (blockInner_covDerivBlock_eq_siteInner_covDivBlock L U χ (covDerivBlock L U ψ)).symm

/-- Exact symmetry of the Faddeev–Popov ghost Laplacian `Δ_U^ghost = D_U^* D_U`. -/
theorem ghostLaplacianBlock_symm {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ ψ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    siteInner L χ (ghostLaplacianBlock L U ψ) =
      siteInner L (ghostLaplacianBlock L U χ) ψ := by
  rw [siteInner_ghostLaplacianBlock, siteInner_comm, siteInner_ghostLaplacianBlock]
  unfold blockInner
  exact Finset.sum_congr rfl fun l _ => frobInner_comm _ _

/-- Exact quadratic form identity `⟨χ, Δ_U^ghost χ⟩_site = ∑_l ‖(D_U χ)(l)‖_F²`. -/
theorem siteInner_ghostLaplacianBlock_self {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    siteInner L χ (ghostLaplacianBlock L U χ) = ghostEnergy L U χ := by
  rw [siteInner_ghostLaplacianBlock]
  unfold blockInner ghostEnergy
  exact Finset.sum_congr rfl fun l _ => frobInner_self _

/-- Positive-semidefiniteness `0 ≤ ⟨χ, Δ_U^ghost χ⟩_site`. -/
theorem siteInner_ghostLaplacianBlock_nonneg {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ siteInner L χ (ghostLaplacianBlock L U χ) := by
  rw [siteInner_ghostLaplacianBlock_self]
  exact Finset.sum_nonneg fun _ _ => BalabanSmallField.frobNormSq_nonneg _

/-! ## Section 3: Zero-FFT 1D Neumann Poincaré Inequality & 4D ANOVA Tensorization -/

lemma sum_range_cast_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma double_sum_dist_split (L r : ℕ) (hr : r < L) :
    (∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.Ico (r + 1) (L + 1),
      (((b - a : ℕ) : ℝ))) =
      (((r : ℝ) + 1) * ((L : ℝ) - (r : ℝ)) * ((L : ℝ) + 1)) / 2 := by
  have hcast : ∀ a ∈ Finset.range (r + 1), ∀ b ∈ Finset.Ico (r + 1) (L + 1),
      (((b - a : ℕ) : ℝ)) = (b : ℝ) - (a : ℝ) := by
    intro a ha b hb
    have ha' : a < r + 1 := Finset.mem_range.mp ha
    have hb' : r + 1 ≤ b := (Finset.mem_Ico.mp hb).1
    rw [Nat.cast_sub (by omega)]
  have hrew :
      (∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.Ico (r + 1) (L + 1), (((b - a : ℕ) : ℝ))) =
        ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.Ico (r + 1) (L + 1), ((b : ℝ) - (a : ℝ)) :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hcast a ha b hb
  rw [hrew]
  have hIco_sum :
      ∑ b ∈ Finset.Ico (r + 1) (L + 1), (b : ℝ) =
        (((L : ℝ) + 1) * (L : ℝ) - ((r : ℝ) + 1) * (r : ℝ)) / 2 := by
    have hsplit := Finset.sum_range_add_sum_Ico (f := fun b : ℕ => (b : ℝ)) (m := r + 1) (n := L + 1)
      (by omega)
    rw [sum_range_cast_real (r + 1), sum_range_cast_real (L + 1)] at hsplit
    push_cast at hsplit
    linarith
  have hcard_Ico : ((Finset.Ico (r + 1) (L + 1)).card : ℝ) = (L : ℝ) - (r : ℝ) := by
    rw [Nat.card_Ico]
    have hsub : L + 1 - (r + 1) = L - r := by omega
    rw [hsub, Nat.cast_sub (by omega)]
  have hinner : ∀ a : ℕ,
      ∑ b ∈ Finset.Ico (r + 1) (L + 1), ((b : ℝ) - (a : ℝ)) =
        (((L : ℝ) + 1) * (L : ℝ) - ((r : ℝ) + 1) * (r : ℝ)) / 2 - ((L : ℝ) - (r : ℝ)) * (a : ℝ) := by
    intro a
    rw [Finset.sum_sub_distrib, hIco_sum, Finset.sum_const, nsmul_eq_mul, hcard_Ico]
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_range_cast_real (r + 1)]
  push_cast
  ring

/-- **Sharp Elementary 1D Neumann Poincaré Inequality** on `{0, ..., L}`:
    `(8 / (L + 1)²) * Var(g) ≤ ∑_{r : Fin L} (g(r + 1) - g(r))²` (exact at `L = 1`). -/
theorem poincare_1d_interval (L : ℕ) (g : Fin (L + 1) → ℝ) :
    ((8 : ℝ) / ((L : ℝ) + 1) ^ 2) *
        ((∑ j : Fin (L + 1), (g j) ^ 2) -
          (∑ j : Fin (L + 1), g j) ^ 2 / ((L : ℝ) + 1)) ≤
      ∑ r : Fin L, (g r.succ - g r.castSucc) ^ 2 := by
  have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  set E : ℝ := ∑ r : Fin L, (g r.succ - g r.castSucc) ^ 2
  have hEnn : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Step 1: Pairwise difference identity
  have hpair :
      (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), (g b - g a) ^ 2) =
        2 * ((L : ℝ) + 1) *
          ((∑ j : Fin (L + 1), (g j) ^ 2) - (∑ j : Fin (L + 1), g j) ^ 2 / ((L : ℝ) + 1)) := by
    have hexp : ∀ a b : Fin (L + 1), (g b - g a) ^ 2 = (g b) ^ 2 - 2 * (g b * g a) + (g a) ^ 2 :=
      fun a b => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    push_cast
    field_simp [ne_of_gt hLp]
    ring
  -- Step 2: Symmetry split into ordered pairs `a < b`
  have hsym :
      (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), (g b - g a) ^ 2) =
        2 * ∑ a : Fin (L + 1), ∑ b : Fin (L + 1),
          if a.val < b.val then (g b - g a) ^ 2 else 0 := by
    have hsplit : ∀ a b : Fin (L + 1),
        (g b - g a) ^ 2 =
          (if a.val < b.val then (g b - g a) ^ 2 else 0) +
          (if b.val < a.val then (g b - g a) ^ 2 else 0) := by
      intro a b
      by_cases h1 : a.val < b.val
      · have h2 : ¬(b.val < a.val) := by omega
        simp [h1, h2]
      · by_cases h2 : b.val < a.val
        · simp [h1, h2]
        · have heq : a = b := Fin.ext (by omega)
          subst heq
          simp
    have hswap :
        (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), if b.val < a.val then (g b - g a) ^ 2 else 0) =
          ∑ a : Fin (L + 1), ∑ b : Fin (L + 1), if a.val < b.val then (g b - g a) ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : a.val < b.val
      · simp [h]; ring
      · simp [h]
    calc
      (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), (g b - g a) ^ 2)
          = ∑ a : Fin (L + 1), ∑ b : Fin (L + 1),
              ((if a.val < b.val then (g b - g a) ^ 2 else 0) +
               (if b.val < a.val then (g b - g a) ^ 2 else 0)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit a b
      _ = (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), if a.val < b.val then (g b - g a) ^ 2 else 0) +
          (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), if b.val < a.val then (g b - g a) ^ 2 else 0) := by
            simp only [Finset.sum_add_distrib]
      _ = 2 * ∑ a : Fin (L + 1), ∑ b : Fin (L + 1),
            if a.val < b.val then (g b - g a) ^ 2 else 0 := by
            rw [hswap]; ring
  -- Step 3: Path-telescoping Cauchy–Schwarz on each ordered pair `a < b`
  have hpair_le :
      (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), if a.val < b.val then (g b - g a) ^ 2 else 0) ≤
        ∑ a : Fin (L + 1), ∑ b : Fin (L + 1),
          ∑ r : Fin L,
            if a.val ≤ r.val ∧ r.val < b.val then
              (((b.val - a.val : ℕ) : ℝ)) * (g r.succ - g r.castSucc) ^ 2
            else 0 := by
    let extg : ℕ → ℝ := fun k => if hk : k < L + 1 then g ⟨k, hk⟩ else 0
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    by_cases hab : a.val < b.val
    · simp only [hab, ↓reduceIte]
      let I : Finset (Fin L) := (Finset.univ : Finset (Fin L)).filter fun r => a.val ≤ r.val ∧ r.val < b.val
      have hcard : I.card = b.val - a.val := by
        have hbij : I.card = (Finset.Ico a.val b.val).card := by
          refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
          · intro r hr
            rcases Finset.mem_filter.mp hr with ⟨_, h1, h2⟩
            exact Finset.mem_Ico.mpr ⟨h1, h2⟩
          · intro r₁ _ r₂ _ h
            exact Fin.ext h
          · intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
            refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      have htel : g b - g a = ∑ r ∈ I, (g r.succ - g r.castSucc) := by
        have hrew : (∑ r ∈ I, (g r.succ - g r.castSucc)) =
            ∑ k ∈ Finset.Ico a.val b.val, (extg (k + 1) - extg k) := by
          refine Finset.sum_nbij' (fun r => r.val)
            (fun k => if hk : k < L then ⟨k, hk⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro r hr
            rcases Finset.mem_filter.mp hr with ⟨_, h1, h2⟩
            exact Finset.mem_Ico.mpr ⟨h1, h2⟩
          · intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
            have hkL : k < L := by omega
            simp only [hkL, ↓reduceDIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          · intro r _
            simp only [r.isLt, ↓reduceDIte]
          · intro k hk
            have hkL : k < L := by
              have := (Finset.mem_Ico.mp hk).2
              omega
            simp only [hkL, ↓reduceDIte]
          · intro r _
            have h1 : r.val + 1 < L + 1 := by omega
            have h2 : r.val < L + 1 := by omega
            simp only [extg, h1, h2, ↓reduceDIte]
            rfl
        rw [hrew, sum_Ico_sub_succ extg (le_of_lt hab)]
        simp only [extg, b.isLt, a.isLt, ↓reduceDIte, Fin.eta]
      have hcs := sq_sum_le_card_mul_sum_sq I (fun r => g r.succ - g r.castSucc)
      rw [← htel, hcard, Finset.mul_sum] at hcs
      have hsumI :
          (∑ r ∈ I, (((b.val - a.val : ℕ) : ℝ)) * (g r.succ - g r.castSucc) ^ 2) =
            ∑ r : Fin L,
              if a.val ≤ r.val ∧ r.val < b.val then
                (((b.val - a.val : ℕ) : ℝ)) * (g r.succ - g r.castSucc) ^ 2
              else 0 := by
        simp [I, Finset.sum_filter]
      linarith
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_nonneg fun r _ => ?_
      split_ifs
      · positivity
      · exact le_rfl
  -- Step 4: Swap sums and evaluate the exact edge-multiplicity weight
  have hswap_r :
      (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), ∑ r : Fin L,
        if a.val ≤ r.val ∧ r.val < b.val then
          (((b.val - a.val : ℕ) : ℝ)) * (g r.succ - g r.castSucc) ^ 2
        else 0) =
      ∑ r : Fin L,
        ((((r.val : ℝ) + 1) * ((L : ℝ) - (r.val : ℝ)) * ((L : ℝ) + 1)) / 2) *
          (g r.succ - g r.castSucc) ^ 2 := by
    have hpull :
        (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), ∑ r : Fin L,
          if a.val ≤ r.val ∧ r.val < b.val then
            (((b.val - a.val : ℕ) : ℝ)) * (g r.succ - g r.castSucc) ^ 2
          else 0) =
        ∑ r : Fin L, ∑ a : Fin (L + 1), ∑ b : Fin (L + 1),
          if a.val ≤ r.val ∧ r.val < b.val then
            (((b.val - a.val : ℕ) : ℝ)) * (g r.succ - g r.castSucc) ^ 2
          else 0 := by
      have h1 :
          (∑ a : Fin (L + 1), ∑ b : Fin (L + 1), ∑ r : Fin L,
            if a.val ≤ r.val ∧ r.val < b.val then
              (((b.val - a.val : ℕ) : ℝ)) * (g r.succ - g r.castSucc) ^ 2
            else 0) =
          ∑ a : Fin (L + 1), ∑ r : Fin L, ∑ b : Fin (L + 1),
            if a.val ≤ r.val ∧ r.val < b.val then
              (((b.val - a.val : ℕ) : ℝ)) * (g r.succ - g r.castSucc) ^ 2
            else 0 := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [h1, Finset.sum_comm]
    rw [hpull]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfactor :
        (∑ a : Fin (L + 1), ∑ b : Fin (L + 1),
          if a.val ≤ r.val ∧ r.val < b.val then
            (((b.val - a.val : ℕ) : ℝ)) * (g r.succ - g r.castSucc) ^ 2
          else 0) =
        (∑ a : Fin (L + 1), ∑ b : Fin (L + 1),
          if a.val ≤ r.val ∧ r.val < b.val then (((b.val - a.val : ℕ) : ℝ)) else 0) *
          (g r.succ - g r.castSucc) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [hfactor]
    congr 1
    have houter :
        (∑ a : Fin (L + 1), ∑ b : Fin (L + 1),
          if a.val ≤ r.val ∧ r.val < b.val then (((b.val - a.val : ℕ) : ℝ)) else 0) =
        ∑ a ∈ Finset.range (r.val + 1), ∑ b ∈ Finset.Ico (r.val + 1) (L + 1),
          (((b - a : ℕ) : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun a => ∑ b : Fin (L + 1), if a ≤ r.val ∧ r.val < b.val then (((b.val - a : ℕ) : ℝ)) else 0)
        (L + 1)]
      have hsubA :
          (∑ a ∈ Finset.range (r.val + 1),
            ∑ b : Fin (L + 1), if a ≤ r.val ∧ r.val < b.val then (((b.val - a : ℕ) : ℝ)) else 0) =
          ∑ a ∈ Finset.range (L + 1),
            ∑ b : Fin (L + 1), if a ≤ r.val ∧ r.val < b.val then (((b.val - a : ℕ) : ℝ)) else 0 := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ hnot => ?_
        have hgt : ¬(a ≤ r.val) := by
          simp only [Finset.mem_range] at hnot; omega
        refine Finset.sum_eq_zero fun b _ => by simp [hgt]
      rw [← hsubA]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ r.val := by
        have := Finset.mem_range.mp ha; omega
      rw [Fin.sum_univ_eq_sum_range
        (fun b => if a ≤ r.val ∧ r.val < b then (((b - a : ℕ) : ℝ)) else 0) (L + 1)]
      have hsubB :
          (∑ b ∈ Finset.Ico (r.val + 1) (L + 1),
            if a ≤ r.val ∧ r.val < b then (((b - a : ℕ) : ℝ)) else 0) =
          ∑ b ∈ Finset.range (L + 1),
            if a ≤ r.val ∧ r.val < b then (((b - a : ℕ) : ℝ)) else 0 := by
        refine Finset.sum_subset (fun b hb => Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2)
          fun b hb hnot => ?_
        have hlt := Finset.mem_range.mp hb
        have hle : ¬(r.val < b) := by
          simp only [Finset.mem_Ico] at hnot; omega
        simp [hle]
      rw [← hsubB]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb' : r.val < b := by
        have := (Finset.mem_Ico.mp hb).1; omega
      simp [ha', hb']
    rw [houter, double_sum_dist_split L r.val r.isLt]
  -- Step 5: Bound `(r + 1)(L - r) ≤ (L + 1)² / 4` by AM-GM and divide
  have hwt_bound :
      (∑ r : Fin L,
        ((((r.val : ℝ) + 1) * ((L : ℝ) - (r.val : ℝ)) * ((L : ℝ) + 1)) / 2) *
          (g r.succ - g r.castSucc) ^ 2) ≤
      (((L : ℝ) + 1) ^ 3 / 8) * E := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hamgm : 4 * (((r.val : ℝ) + 1) * ((L : ℝ) - (r.val : ℝ))) ≤ ((L : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (((r.val : ℝ) + 1) - ((L : ℝ) - (r.val : ℝ)))]
    nlinarith [hamgm, hLp]
  have hcomb :
      ((L : ℝ) + 1) *
        ((∑ j : Fin (L + 1), (g j) ^ 2) - (∑ j : Fin (L + 1), g j) ^ 2 / ((L : ℝ) + 1)) ≤
      (((L : ℝ) + 1) ^ 3 / 8) * E := by
    linarith [hpair, hsym, hpair_le, hswap_r, hwt_bound]
  have hmul :
      8 * ((∑ j : Fin (L + 1), (g j) ^ 2) - (∑ j : Fin (L + 1), g j) ^ 2 / ((L : ℝ) + 1)) ≤
        ((L : ℝ) + 1) ^ 2 * E := by
    nlinarith [hcomb, hLp]
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hLp)]
  linarith

/-! ### `d`-Dimensional ANOVA Variance Tensorization on `[0, L]^d` -/

/-- `d`-dimensional free-boundary scalar Dirichlet energy on `Fin d → Fin (L + 1)`. -/
def gridScalarEnergy (d L : ℕ) (f : (Fin d → Fin (L + 1)) → ℝ) : ℝ :=
  ∑ ν : Fin d, ∑ x : Fin d → Fin (L + 1),
    if hx : (x ν).val < L then
      (f (Function.update x ν ⟨(x ν).val + 1, by omega⟩) - f x) ^ 2
    else 0

/-- Coordinate splitting equivalence `Fin (L + 1) × (Fin d → Fin (L + 1)) ≃ (Fin (d + 1) → Fin (L + 1))`. -/
def consEquivGrid (d L : ℕ) :
    Fin (L + 1) × (Fin d → Fin (L + 1)) ≃ (Fin (d + 1) → Fin (L + 1)) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by
    cases p with
    | mk t y =>
      apply Prod.ext
      · simp
      · funext j; simp [Fin.tail]
  right_inv x := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.tail]

@[simp] lemma consEquivGrid_apply (d L : ℕ) (p : Fin (L + 1) × (Fin d → Fin (L + 1))) :
    consEquivGrid d L p = Fin.cons p.1 p.2 := rfl

lemma update_cons_zero {d L : ℕ} (t t' : Fin (L + 1)) (y : Fin d → Fin (L + 1)) :
    Function.update (Fin.cons t y : Fin (d + 1) → Fin (L + 1)) 0 t' =
      (Fin.cons t' y : Fin (d + 1) → Fin (L + 1)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

lemma update_cons_succ {d L : ℕ} (t : Fin (L + 1)) (y : Fin d → Fin (L + 1))
    (ν : Fin d) (v : Fin (L + 1)) :
    Function.update (Fin.cons t y : Fin (d + 1) → Fin (L + 1)) ν.succ v =
      (Fin.cons t (Function.update y ν v) : Fin (d + 1) → Fin (L + 1)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Function.update_of_ne (Fin.succ_ne_zero ν).symm]
  | succ j =>
    by_cases h : j = ν
    · subst h; simp
    · simp [Function.update_of_ne h, Function.update_of_ne (fun h' => h (Fin.succ_injective _ h'))]

lemma sum_step_fin_eq {L : ℕ} (h : Fin (L + 1) → ℝ) :
    (∑ t : Fin (L + 1), if ht : t.val < L then (h ⟨t.val + 1, by omega⟩ - h t) ^ 2 else 0) =
      ∑ r : Fin L, (h r.succ - h r.castSucc) ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬((Fin.last L).val < L) := by simp
  simp only [hlast, ↓reduceDIte, add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : (r.castSucc).val < L := r.isLt
  simp only [hr, ↓reduceDIte]
  rfl

/-- **ANOVA-Tensorized `d`-Dimensional Free-BC Poincaré Inequality** on `[0, L]^d`:
    for all `d L : ℕ` and `f : (Fin d → Fin (L + 1)) → ℝ`,
    `(8 / (L + 1)²) * (∑ x, f(x)² - (∑ x, f(x))² / (L + 1)^d) ≤ gridScalarEnergy d L f`. -/
theorem grid_poincare_var : ∀ (d L : ℕ) (f : (Fin d → Fin (L + 1)) → ℝ),
    ((8 : ℝ) / ((L : ℝ) + 1) ^ 2) *
        ((∑ x : Fin d → Fin (L + 1), (f x) ^ 2) -
          (∑ x : Fin d → Fin (L + 1), f x) ^ 2 / (((L : ℝ) + 1) ^ d)) ≤
      gridScalarEnergy d L f
  | 0, L, f => by
    simp [gridScalarEnergy]
  | d + 1, L, f => by
    have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hLdp : (0 : ℝ) < ((L : ℝ) + 1) ^ d := pow_pos hLp d
    let F : Fin (L + 1) → (Fin d → Fin (L + 1)) → ℝ := fun t y => f (Fin.cons t y)
    let S : Fin (L + 1) → ℝ := fun t => ∑ y : Fin d → Fin (L + 1), F t y
    have hsq_eq : (∑ x : Fin (d + 1) → Fin (L + 1), (f x) ^ 2) =
        ∑ t : Fin (L + 1), ∑ y : Fin d → Fin (L + 1), (F t y) ^ 2 := by
      rw [← Equiv.sum_comp (consEquivGrid d L) (fun x => (f x) ^ 2), Fintype.sum_prod_type]
      simp [F]
    have hsum_eq : (∑ x : Fin (d + 1) → Fin (L + 1), f x) = ∑ t : Fin (L + 1), S t := by
      rw [← Equiv.sum_comp (consEquivGrid d L) f, Fintype.sum_prod_type]
      simp [S, F]
    have henergy_eq : gridScalarEnergy (d + 1) L f =
        (∑ y : Fin d → Fin (L + 1), ∑ r : Fin L, (F r.succ y - F r.castSucc y) ^ 2) +
          ∑ t : Fin (L + 1), gridScalarEnergy d L (F t) := by
      unfold gridScalarEnergy
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [← Equiv.sum_comp (consEquivGrid d L), Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← sum_step_fin_eq (fun t => F t y)]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [consEquivGrid_apply, Fin.cons_zero]
        by_cases ht : t.val < L
        · simp only [ht, ↓reduceDIte, update_cons_zero]; rfl
        · simp only [ht, ↓reduceDIte]
      · calc
          ∑ ν : Fin d, ∑ x : Fin (d + 1) → Fin (L + 1),
              (if hx : (x ν.succ).val < L then
                (f (Function.update x ν.succ ⟨(x ν.succ).val + 1, by omega⟩) - f x) ^ 2
              else 0)
              = ∑ ν : Fin d, ∑ t : Fin (L + 1), ∑ y : Fin d → Fin (L + 1),
                  (if hy : (y ν).val < L then
                    (F t (Function.update y ν ⟨(y ν).val + 1, by omega⟩) - F t y) ^ 2
                  else 0) := by
                refine Finset.sum_congr rfl fun ν _ => ?_
                rw [← Equiv.sum_comp (consEquivGrid d L), Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
                simp only [consEquivGrid_apply, Fin.cons_succ]
                by_cases hy : (y ν).val < L
                · simp only [hy, ↓reduceDIte, update_cons_succ]; rfl
                · simp only [hy, ↓reduceDIte]
          _ = ∑ t : Fin (L + 1), ∑ ν : Fin d, ∑ y : Fin d → Fin (L + 1),
                (if hy : (y ν).val < L then
                  (F t (Function.update y ν ⟨(y ν).val + 1, by omega⟩) - F t y) ^ 2
                else 0) := Finset.sum_comm
    have hanova :
        (∑ t : Fin (L + 1), ∑ y : Fin d → Fin (L + 1), (F t y) ^ 2) -
            (∑ t : Fin (L + 1), S t) ^ 2 / (((L : ℝ) + 1) ^ (d + 1)) =
          (∑ t : Fin (L + 1),
            ((∑ y : Fin d → Fin (L + 1), (F t y) ^ 2) - (S t) ^ 2 / (((L : ℝ) + 1) ^ d))) +
            (((L : ℝ) + 1) ^ d)⁻¹ *
              ((∑ t : Fin (L + 1), (S t) ^ 2) - (∑ t : Fin (L + 1), S t) ^ 2 / ((L : ℝ) + 1)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, pow_succ]
      field_simp [ne_of_gt hLp, ne_of_gt hLdp]
      ring
    have hterm1 :
        ((8 : ℝ) / ((L : ℝ) + 1) ^ 2) *
            (∑ t : Fin (L + 1),
              ((∑ y : Fin d → Fin (L + 1), (F t y) ^ 2) - (S t) ^ 2 / (((L : ℝ) + 1) ^ d))) ≤
          ∑ t : Fin (L + 1), gridScalarEnergy d L (F t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => grid_poincare_var d L (F t)
    have hterm2 :
        ((8 : ℝ) / ((L : ℝ) + 1) ^ 2) *
            ((((L : ℝ) + 1) ^ d)⁻¹ *
              ((∑ t : Fin (L + 1), (S t) ^ 2) - (∑ t : Fin (L + 1), S t) ^ 2 / ((L : ℝ) + 1))) ≤
          ∑ y : Fin d → Fin (L + 1), ∑ r : Fin L, (F r.succ y - F r.castSucc y) ^ 2 := by
      have h1d := poincare_1d_interval L S
      have hcs :
          (∑ r : Fin L, (S r.succ - S r.castSucc) ^ 2) ≤
            (((L : ℝ) + 1) ^ d) *
              ∑ y : Fin d → Fin (L + 1), ∑ r : Fin L, (F r.succ y - F r.castSucc y) ^ 2 := by
        have hpt : ∀ r : Fin L,
            (S r.succ - S r.castSucc) ^ 2 ≤
              (((L : ℝ) + 1) ^ d) *
                ∑ y : Fin d → Fin (L + 1), (F r.succ y - F r.castSucc y) ^ 2 := by
          intro r
          have hsub : S r.succ - S r.castSucc =
              ∑ y : Fin d → Fin (L + 1), (F r.succ y - F r.castSucc y) := by
            simp [S, Finset.sum_sub_distrib]
          rw [hsub]
          have hcard : ((Finset.univ : Finset (Fin d → Fin (L + 1))).card : ℝ) = ((L : ℝ) + 1) ^ d := by
            simp [Fintype.card_fin]
          simpa [hcard] using
            sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin d → Fin (L + 1)))
              (fun y => F r.succ y - F r.castSucc y)
        calc
          ∑ r : Fin L, (S r.succ - S r.castSucc) ^ 2
              ≤ ∑ r : Fin L, (((L : ℝ) + 1) ^ d) *
                  ∑ y : Fin d → Fin (L + 1), (F r.succ y - F r.castSucc y) ^ 2 :=
                Finset.sum_le_sum fun r _ => hpt r
          _ = (((L : ℝ) + 1) ^ d) *
                ∑ y : Fin d → Fin (L + 1), ∑ r : Fin L, (F r.succ y - F r.castSucc y) ^ 2 := by
                rw [← Finset.mul_sum, Finset.sum_comm]
      have hmul :
          (((L : ℝ) + 1) ^ d)⁻¹ * (∑ r : Fin L, (S r.succ - S r.castSucc) ^ 2) ≤
            ∑ y : Fin d → Fin (L + 1), ∑ r : Fin L, (F r.succ y - F r.castSucc y) ^ 2 := by
        calc
          (((L : ℝ) + 1) ^ d)⁻¹ * (∑ r : Fin L, (S r.succ - S r.castSucc) ^ 2)
              ≤ (((L : ℝ) + 1) ^ d)⁻¹ * ((((L : ℝ) + 1) ^ d) *
                  ∑ y : Fin d → Fin (L + 1), ∑ r : Fin L, (F r.succ y - F r.castSucc y) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hLdp.le)
          _ = ∑ y : Fin d → Fin (L + 1), ∑ r : Fin L, (F r.succ y - F r.castSucc y) ^ 2 := by
                rw [inv_mul_cancel_left₀ hLdp.ne']
      calc
        ((8 : ℝ) / ((L : ℝ) + 1) ^ 2) *
            ((((L : ℝ) + 1) ^ d)⁻¹ *
              ((∑ t : Fin (L + 1), (S t) ^ 2) - (∑ t : Fin (L + 1), S t) ^ 2 / ((L : ℝ) + 1)))
            = (((L : ℝ) + 1) ^ d)⁻¹ *
                (((8 : ℝ) / ((L : ℝ) + 1) ^ 2) *
                  ((∑ t : Fin (L + 1), (S t) ^ 2) - (∑ t : Fin (L + 1), S t) ^ 2 / ((L : ℝ) + 1))) := by ring
        _ ≤ (((L : ℝ) + 1) ^ d)⁻¹ * (∑ r : Fin L, (S r.succ - S r.castSucc) ^ 2) :=
              mul_le_mul_of_nonneg_left h1d (inv_nonneg.mpr hLdp.le)
        _ ≤ ∑ y : Fin d → Fin (L + 1), ∑ r : Fin L, (F r.succ y - F r.castSucc y) ^ 2 := hmul
    rw [hsq_eq, hsum_eq, hanova, mul_add, henergy_eq]
    linarith

/-! ### Identification of `Fin 4 → Fin (L + 1)` with `blockSites L` & Flat Mean-Zero Coercivity -/

/-- Canonical bijection between `Fin 4 → Fin (L + 1)` and `blockSites L = [0, L]^4`. -/
def blockSitesEquiv (L : ℕ) : (Fin 4 → Fin (L + 1)) ≃ blockSites L where
  toFun p := ⟨fun μ => ((p μ).val : ℤ), mem_blockSites_iff.mpr fun μ => ⟨by omega, by omega⟩⟩
  invFun x := fun μ =>
    ⟨(x.1 μ).toNat, by
      have h := mem_blockSites_iff.mp x.2 μ
      omega⟩
  left_inv p := by
    funext μ
    apply Fin.ext
    simp
  right_inv x := by
    apply Subtype.ext
    funext μ
    have h := mem_blockSites_iff.mp x.2 μ
    dsimp only
    omega

lemma blockSitesEquiv_update (L : ℕ) (p : Fin 4 → Fin (L + 1)) (ν : Fin 4) (hp : (p ν).val < L) :
    (blockSitesEquiv L (Function.update p ν ⟨(p ν).val + 1, by omega⟩)).1 =
      shiftSite (blockSitesEquiv L p).1 ν := by
  funext α
  by_cases h : α = ν
  · subst h
    simp [blockSitesEquiv, shiftSite_apply_same]
  · simp [blockSitesEquiv, Function.update_of_ne h, shiftSite_apply_ne _ h]

/-- Scalar 4D flat mean-zero Poincaré inequality on `blockSites L`:
    if `∑ x, f x = 0`, then `(8 / (L + 1)²) * ∑ x, f(x)² ≤ ∑ l, (f(x + e_μ) - f(x))²`. -/
theorem flat_meanZero_poincare_scalar (L : ℕ) (f : blockSites L → ℝ)
    (hmean : ∑ x : blockSites L, f x = 0) :
    ((8 : ℝ) / ((L : ℝ) + 1) ^ 2) * (∑ x : blockSites L, (f x) ^ 2) ≤
      ∑ l : blockLinks L,
        (f ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩ -
          f ⟨l.1.site, mem_blockSites_site_of_mem_blockLinks l.2⟩) ^ 2 := by
  let g : (Fin 4 → Fin (L + 1)) → ℝ := fun p => f (blockSitesEquiv L p)
  have hsum_g : ∑ p : Fin 4 → Fin (L + 1), g p = 0 := by
    rw [Equiv.sum_comp (blockSitesEquiv L) f, hmean]
  have hsq_g : (∑ p : Fin 4 → Fin (L + 1), (g p) ^ 2) = ∑ x : blockSites L, (f x) ^ 2 :=
    Equiv.sum_comp (blockSitesEquiv L) (fun x => (f x) ^ 2)
  have henergy_eq :
      gridScalarEnergy 4 L g =
        ∑ l : blockLinks L,
          (f ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩ -
            f ⟨l.1.site, mem_blockSites_site_of_mem_blockLinks l.2⟩) ^ 2 := by
    let df : Link → ℝ := fun l =>
      if hl : l ∈ blockLinks L then
        (f ⟨shiftSite l.site l.dir, mem_blockSites_shift_of_mem_blockLinks hl⟩ -
          f ⟨l.site, mem_blockSites_site_of_mem_blockLinks hl⟩) ^ 2
      else 0
    have hrhs :
        (∑ l : blockLinks L,
          (f ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩ -
            f ⟨l.1.site, mem_blockSites_site_of_mem_blockLinks l.2⟩) ^ 2) =
        ∑ ν : Fin 4, ∑ l ∈ (blockLinks L).filter (fun l => l.dir = ν), df l := by
      have hcoe :
          (∑ l : blockLinks L,
            (f ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩ -
              f ⟨l.1.site, mem_blockSites_site_of_mem_blockLinks l.2⟩) ^ 2) =
          ∑ l ∈ blockLinks L, df l := by
        rw [← Finset.sum_coe_sort (blockLinks L) df]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [df, l.2]
      rw [hcoe]
      exact (Finset.sum_fiberwise_of_maps_to (g := fun l : Link => l.dir)
        (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _) df).symm
    rw [hrhs]
    unfold gridScalarEnergy
    refine Finset.sum_congr rfl fun ν _ => ?_
    let Sν : Finset (Fin 4 → Fin (L + 1)) := Finset.univ.filter fun p => (p ν).val < L
    have hsub :
        (∑ p ∈ Sν,
          if hp : (p ν).val < L then
            (g (Function.update p ν ⟨(p ν).val + 1, by omega⟩) - g p) ^ 2
          else 0) =
        ∑ p : Fin 4 → Fin (L + 1),
          if hp : (p ν).val < L then
            (g (Function.update p ν ⟨(p ν).val + 1, by omega⟩) - g p) ^ 2
          else 0 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
      have hnotlt : ¬((p ν).val < L) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
      simp only [hnotlt, ↓reduceDIte]
    rw [← hsub]
    refine Finset.sum_nbij'
      (fun p => Link.mk (blockSitesEquiv L p).1 ν)
      (fun l => if hl : l.site ∈ blockSites L then (blockSitesEquiv L).symm ⟨l.site, hl⟩ else fun _ => 0)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : (p ν).val < L := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨mem_blockLinks_iff_lt.mpr ⟨(blockSitesEquiv L p).2, ?_⟩, rfl⟩
      change ((p ν).val : ℤ) < (L : ℤ)
      exact_mod_cast hlt
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
      rcases mem_blockLinks_iff_lt.mp hlB with ⟨hxB, hlt⟩
      rw [hdir] at hlt
      simp only [hxB, ↓reduceDIte, Sν, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 := (mem_blockSites_iff.mp hxB ν).1
      change (l.site ν).toNat < L
      omega
    · intro p _
      simp [(blockSitesEquiv L p).2]
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
      have hxB := mem_blockSites_site_of_mem_blockLinks hlB
      simp only [hxB, ↓reduceDIte]
      have heq : (blockSitesEquiv L ((blockSitesEquiv L).symm ⟨l.site, hxB⟩)).1 = l.site :=
        congrArg Subtype.val ((blockSitesEquiv L).apply_symm_apply ⟨l.site, hxB⟩)
      cases l with
      | mk x d =>
        simp only at hdir heq
        subst hdir
        congr 1
    · intro p hp
      have hlt : (p ν).val < L := (Finset.mem_filter.mp hp).2
      have hlB : Link.mk (blockSitesEquiv L p).1 ν ∈ blockLinks L := by
        refine mem_blockLinks_iff_lt.mpr ⟨(blockSitesEquiv L p).2, ?_⟩
        change ((p ν).val : ℤ) < (L : ℤ)
        exact_mod_cast hlt
      simp only [hlt, df, hlB, ↓reduceDIte, g]
      have hsh :
          f (blockSitesEquiv L (Function.update p ν ⟨(p ν).val + 1, by omega⟩)) =
            f ⟨shiftSite (blockSitesEquiv L p).1 ν, mem_blockSites_shift_of_mem_blockLinks hlB⟩ :=
        congrArg f (Subtype.ext (blockSitesEquiv_update L p ν hlt))
      have hbase :
          f (blockSitesEquiv L p) =
            f ⟨(blockSitesEquiv L p).1, mem_blockSites_site_of_mem_blockLinks hlB⟩ :=
        congrArg f (Subtype.ext rfl)
      rw [hsh, hbase]
  have hpoinc := grid_poincare_var 4 L g
  rw [hsum_g, hsq_g, henergy_eq] at hpoinc
  simpa using hpoinc

/-- Matrix-valued 4D flat mean-zero Poincaré inequality on `B_L = [0, L]^4`:
    for every `χ` with `∑ x, χ x = 0`, `(8 / (L + 1)²) * ‖χ‖_site² ≤ E_1(χ)`. -/
theorem flat_meanZero_coercivity {N : ℕ} (L : ℕ)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ)
    (hmean : ∑ x : blockSites L, χ x = 0) :
    ((8 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ ≤
      ghostEnergy L (flatConfig N) χ := by
  let cRe : Fin N → Fin N → blockSites L → ℝ := fun i j x => (χ x i j).re
  let cIm : Fin N → Fin N → blockSites L → ℝ := fun i j x => (χ x i j).im
  have hmeanRe : ∀ i j, ∑ x : blockSites L, cRe i j x = 0 := by
    intro i j
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M i j).re) hmean
    simpa [cRe, Matrix.sum_apply, Complex.re_sum] using h
  have hmeanIm : ∀ i j, ∑ x : blockSites L, cIm i j x = 0 := by
    intro i j
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M i j).im) hmean
    simpa [cIm, Matrix.sum_apply, Complex.im_sum] using h
  have hnorm_decomp :
      siteNormSq L χ =
        ∑ i : Fin N, ∑ j : Fin N,
          ((∑ x : blockSites L, (cRe i j x) ^ 2) + (∑ x : blockSites L, (cIm i j x) ^ 2)) := by
    unfold siteNormSq
    simp_rw [frobNormSq_eq_sum_re_im]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib]
  have henergy_decomp :
      ghostEnergy L (flatConfig N) χ =
        ∑ i : Fin N, ∑ j : Fin N,
          ((∑ l : blockLinks L,
              (cRe i j ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩ -
                cRe i j ⟨l.1.site, mem_blockSites_site_of_mem_blockLinks l.2⟩) ^ 2) +
           (∑ l : blockLinks L,
              (cIm i j ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩ -
                cIm i j ⟨l.1.site, mem_blockSites_site_of_mem_blockLinks l.2⟩) ^ 2)) := by
    unfold ghostEnergy
    rw [covDerivBlock_flat]
    simp_rw [frobNormSq_eq_sum_re_im]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib]
    congr 1
  rw [hnorm_decomp, henergy_decomp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_add]
  exact add_le_add
    (flat_meanZero_poincare_scalar L (cRe i j) (hmeanRe i j))
    (flat_meanZero_poincare_scalar L (cIm i j) (hmeanIm i j))

/-! ## Section 4: Small-Field Perturbation Bound & Scale-Optimal `1^⊥` Coercivity (Part 4a) -/

/-- Exact commutator-norm perturbation bound on a single link:
    `‖(D_U χ)(l) - (D_1 χ)(l)‖_F ≤ 2 * ‖U_l - 1‖_F * ‖χ(x + e_μ)‖_F`. -/
lemma frobNorm_covDeriv_sub_flat_le {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) (l : blockLinks L) :
    BalabanBlockSpin.frobNorm (covDerivBlock L U χ l - covDerivBlock L (flatConfig N) χ l) ≤
      2 * BalabanBlockSpin.frobNorm ((U l.1).1 - (1 : Matrix (Fin N) (Fin N) ℂ)) *
        BalabanBlockSpin.frobNorm
          (χ ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩) := by
  set y : blockSites L := ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩
  set u : SUN N := U l.1
  set E : Matrix (Fin N) (Fin N) ℂ := u.1 - (1 : Matrix (Fin N) (Fin N) ℂ)
  have hdiff :
      covDerivBlock L U χ l - covDerivBlock L (flatConfig N) χ l =
        (E * χ y - χ y * E) * (u⁻¹).1 := by
    unfold covDerivBlock flatConfig adjointAct
    have h1 : ((1 : SUN N)).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
    have h1i : ((1 : SUN N)⁻¹).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by rw [inv_one]; rfl
    rw [h1, h1i, Matrix.one_mul, Matrix.mul_one]
    have hmul : (E * χ y - χ y * E) * (u⁻¹).1 = u.1 * χ y * (u⁻¹).1 - χ y := by
      simp only [E, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, sun_mul_inv_val u]
      abel
    rw [hmul]
    abel
  rw [hdiff, frobNorm_mul_sun _ u⁻¹]
  calc
    BalabanBlockSpin.frobNorm (E * χ y - χ y * E)
        ≤ BalabanBlockSpin.frobNorm (E * χ y) + BalabanBlockSpin.frobNorm (χ y * E) :=
          BalabanBlockSpin.frobNorm_sub_le _ _
    _ ≤ BalabanBlockSpin.frobNorm E * BalabanBlockSpin.frobNorm (χ y) +
        BalabanBlockSpin.frobNorm (χ y) * BalabanBlockSpin.frobNorm E :=
          add_le_add (BalabanBlockSpin.frobNorm_mul_le _ _) (BalabanBlockSpin.frobNorm_mul_le _ _)
    _ = 2 * BalabanBlockSpin.frobNorm E * BalabanBlockSpin.frobNorm (χ y) := by ring

/-- Every site in `B_L` is the target endpoint of at most 4 links in `blockLinks L`. -/
lemma sum_shiftSite_normSq_le_four_mul {N : ℕ} (L : ℕ)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    (∑ l : blockLinks L,
      BalabanSmallField.frobNormSq
        (χ ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩)) ≤
      4 * siteNormSq L χ := by
  let g : Site → ℝ := fun y =>
    if hy : y ∈ blockSites L then BalabanSmallField.frobNormSq (χ ⟨y, hy⟩) else 0
  have hgnn : ∀ y, 0 ≤ g y := by
    intro y
    by_cases hy : y ∈ blockSites L
    · simp [g, hy, BalabanSmallField.frobNormSq_nonneg]
    · simp [g, hy]
  have hcoe :
      (∑ l : blockLinks L,
        BalabanSmallField.frobNormSq
          (χ ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩)) =
      ∑ l ∈ blockLinks L, g (shiftSite l.site l.dir) := by
    rw [← Finset.sum_coe_sort (blockLinks L) (fun l => g (shiftSite l.site l.dir))]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [g, mem_blockSites_shift_of_mem_blockLinks l.2]
  have hpart :
      (∑ l ∈ blockLinks L, g (shiftSite l.site l.dir)) =
      ∑ μ : Fin 4, ∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ), g (shiftSite l.site l.dir) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun l : Link => l.dir)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _) _).symm
  have hdir : ∀ μ : Fin 4,
      (∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ), g (shiftSite l.site l.dir)) ≤
        siteNormSq L χ := by
    intro μ
    let Sy : Finset Site := (blockSites L).filter fun y => 1 ≤ y μ
    have hbij :
        (∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ), g (shiftSite l.site l.dir)) =
        ∑ y ∈ Sy, g y := by
      refine Finset.sum_nbij' (fun l => shiftSite l.site μ) (fun y => Link.mk (unshiftSite y μ) μ)
        ?_ ?_ ?_ ?_ ?_
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlB, hdir⟩
        have hxB := mem_blockSites_site_of_mem_blockLinks hlB
        have hshB := mem_blockSites_shift_of_mem_blockLinks hlB
        rw [hdir] at hshB
        refine Finset.mem_filter.mpr ⟨hshB, ?_⟩
        have h0 := (mem_blockSites_iff.mp hxB μ).1
        rw [shiftSite_apply_same]; omega
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyB, h1⟩
        exact Finset.mem_filter.mpr ⟨(mem_blockLinks_unshift_iff hyB).mpr h1, rfl⟩
      · intro l hl
        have hdir := (Finset.mem_filter.mp hl).2
        cases l with
        | mk x d => simp only at hdir; subst hdir; simp [unshiftSite_shiftSite]
      · intro y _
        exact shiftSite_unshiftSite y μ
      · intro l hl
        have hdir := (Finset.mem_filter.mp hl).2
        cases l with
        | mk x d => simp only at hdir; subst hdir; rfl
    rw [hbij]
    calc
      ∑ y ∈ Sy, g y
          ≤ ∑ y ∈ blockSites L, g y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => hgnn y
      _ = siteNormSq L χ := by
            rw [← Finset.sum_coe_sort (blockSites L) g]
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [g, y.2]
  rw [hcoe, hpart]
  calc
    ∑ μ : Fin 4, ∑ l ∈ (blockLinks L).filter (fun l => l.dir = μ), g (shiftSite l.site l.dir)
        ≤ ∑ _μ : Fin 4, siteNormSq L χ := Finset.sum_le_sum fun μ _ => hdir μ
    _ = 4 * siteNormSq L χ := by simp [Finset.sum_const]

/-- Quadratic perturbation lower bound for `ghostEnergy L U χ` relative to flat `U = 1`:
    if `‖(U l).1 - 1‖_F ≤ δ` on all `l ∈ blockLinks L`, then
    `(1 / 2) * E_1(χ) - 16 * δ² * ‖χ‖_site² ≤ E_U(χ)`. -/
theorem ghostEnergy_perturbation_lower_bound {N : ℕ} (L : ℕ) (U : GaugeConfig N) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hsmall : ∀ l : blockLinks L,
      BalabanBlockSpin.frobNorm ((U l.1).1 - (1 : Matrix (Fin N) (Fin N) ℂ)) ≤ δ)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    (1 / 2 : ℝ) * ghostEnergy L (flatConfig N) χ - 16 * δ ^ 2 * siteNormSq L χ ≤
      ghostEnergy L U χ := by
  have hlink : ∀ l : blockLinks L,
      (1 / 2 : ℝ) * BalabanSmallField.frobNormSq (covDerivBlock L (flatConfig N) χ l) -
        4 * δ ^ 2 * BalabanSmallField.frobNormSq
          (χ ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩) ≤
      BalabanSmallField.frobNormSq (covDerivBlock L U χ l) := by
    intro l
    set A := covDerivBlock L (flatConfig N) χ l
    set B := covDerivBlock L U χ l
    set C := B - A
    have htri : BalabanBlockSpin.frobNorm A ≤
        BalabanBlockSpin.frobNorm B + BalabanBlockSpin.frobNorm C := by
      have hAeq : A = B - C := by simp [C]
      rw [hAeq]
      exact BalabanBlockSpin.frobNorm_sub_le B C
    have hsq1 : BalabanSmallField.frobNormSq A ≤
        2 * BalabanSmallField.frobNormSq B + 2 * BalabanSmallField.frobNormSq C := by
      rw [← BalabanBlockSpin.frobNorm_sq A, ← BalabanBlockSpin.frobNorm_sq B,
        ← BalabanBlockSpin.frobNorm_sq C]
      nlinarith [htri, BalabanBlockSpin.frobNorm_nonneg A, BalabanBlockSpin.frobNorm_nonneg B,
        BalabanBlockSpin.frobNorm_nonneg C,
        sq_nonneg (BalabanBlockSpin.frobNorm B - BalabanBlockSpin.frobNorm C)]
    have hCnorm :
        BalabanBlockSpin.frobNorm C ≤
          2 * δ * BalabanBlockSpin.frobNorm
            (χ ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩) := by
      have h1 := frobNorm_covDeriv_sub_flat_le L U χ l
      have h2 := hsmall l
      have h3 : 2 * BalabanBlockSpin.frobNorm ((U l.1).1 - (1 : Matrix (Fin N) (Fin N) ℂ)) ≤ 2 * δ := by
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right h3 (BalabanBlockSpin.frobNorm_nonneg _))
    have hCsq :
        BalabanSmallField.frobNormSq C ≤
          4 * δ ^ 2 * BalabanSmallField.frobNormSq
            (χ ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩) := by
      set y : blockSites L := ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩
      rw [← BalabanBlockSpin.frobNorm_sq C, ← BalabanBlockSpin.frobNorm_sq (χ y)]
      have hnn : 0 ≤ 2 * δ * BalabanBlockSpin.frobNorm (χ y) :=
        mul_nonneg (by positivity) (BalabanBlockSpin.frobNorm_nonneg (χ y))
      nlinarith [hCnorm, BalabanBlockSpin.frobNorm_nonneg C, hnn]
    linarith
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (blockLinks L))) => hlink l
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hshift := sum_shiftSite_normSq_le_four_mul L χ
  have hmul :
      4 * δ ^ 2 * (∑ l : blockLinks L,
        BalabanSmallField.frobNormSq
          (χ ⟨shiftSite l.1.site l.1.dir, mem_blockSites_shift_of_mem_blockLinks l.2⟩)) ≤
      16 * δ ^ 2 * siteNormSq L χ := by
    have h4nn : 0 ≤ 4 * δ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hshift h4nn]
  unfold ghostEnergy
  linarith

/-- **Part (4a) — Uniform Scale-Optimal Strict Coercivity on Mean-Zero Fields (`1^⊥`)**:
    for all small-field background configurations `‖(U l).1 - 1‖_F ≤ 1 / (4 * (L + 1))`
    on `blockLinks L`, every mean-zero field `∑ x, χ x = 0` obeys
    `(3 / (L + 1)²) * ‖χ‖_site² ≤ ⟨χ, Δ_U^ghost χ⟩_site`. -/
theorem background_ghost_coercivity_meanZero {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (hsmall : ∀ l : blockLinks L,
      BalabanBlockSpin.frobNorm ((U l.1).1 - (1 : Matrix (Fin N) (Fin N) ℂ)) ≤
        (1 : ℝ) / (4 * ((L : ℝ) + 1)))
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ)
    (hmean : ∑ x : blockSites L, χ x = 0) :
    ((3 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ ≤
      siteInner L χ (ghostLaplacianBlock L U χ) := by
  rw [siteInner_ghostLaplacianBlock_self]
  set δ : ℝ := (1 : ℝ) / (4 * ((L : ℝ) + 1))
  have hδnn : 0 ≤ δ := by positivity
  have hpert := ghostEnergy_perturbation_lower_bound L U δ hδnn hsmall χ
  have hflat := flat_meanZero_coercivity L χ hmean
  have h16 : 16 * δ ^ 2 = (1 : ℝ) / ((L : ℝ) + 1) ^ 2 := by
    have hLp : (L : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [δ]
    field_simp [hLp]
    ring
  rw [h16] at hpert
  have hhalf :
      ((4 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ ≤
        (1 / 2 : ℝ) * ghostEnergy L (flatConfig N) χ := by
    have h1 : ((4 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ =
        (1 / 2 : ℝ) * (((8 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hflat (by norm_num)
  have hcomb :
      ((4 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ -
        ((1 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ ≤
      ghostEnergy L U χ := by
    linarith
  have halg :
      ((3 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ =
        ((4 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ -
        ((1 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ := by ring
  linarith

/-! ## Section 5: Non-Abelian Tree Parallel Transport & Pinned-Origin Coercivity (Part 4b) -/

/-- Exact non-abelian parallel transport along the unique path in `axialSpanningTree L`
    from the origin `0` to `x` (axes `3 → 2 → 1 → 0`), setting every tree link to `1 ∈ SU(N)`. -/
def treeParallelTransport {N : ℕ} (U : GaugeConfig N) (x : Site) : SUN N :=
  walkPositive U (mkSite 0 0 0 0) 3 (x 3).toNat *
  walkPositive U (mkSite 0 0 0 (x 3)) 2 (x 2).toNat *
  walkPositive U (mkSite 0 0 (x 2) (x 3)) 1 (x 1).toNat *
  walkPositive U (mkSite 0 (x 1) (x 2) (x 3)) 0 (x 0).toNat

lemma treeParallelTransport_zero {N : ℕ} (U : GaugeConfig N) :
    treeParallelTransport U zeroSite = 1 := by
  simp [treeParallelTransport, zeroSite, walkPositive]

/-- `treeParallelTransport U` sets every link in `axialSpanningTree L` to `1 ∈ SU(N)`. -/
theorem gaugeAct_treeParallelTransport_eq_one_on_tree {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (l : Link) (hl : l ∈ axialSpanningTree L) :
    gaugeAct (treeParallelTransport U) U l = 1 := by
  rcases mem_axialSpanningTree_iff.mp hl with ⟨hlB, htr⟩
  have hxB := mem_blockSites_site_of_mem_blockLinks hlB
  have hc0 : 0 ≤ l.site 0 := (mem_blockSites_iff.mp hxB 0).1
  have hc1 : 0 ≤ l.site 1 := (mem_blockSites_iff.mp hxB 1).1
  have hc2 : 0 ≤ l.site 2 := (mem_blockSites_iff.mp hxB 2).1
  have hc3 : 0 ≤ l.site 3 := (mem_blockSites_iff.mp hxB 3).1
  cases l with
  | mk x μ =>
    simp only at htr hxB hc0 hc1 hc2 hc3
    unfold gaugeAct
    dsimp only
    suffices hstep : treeParallelTransport U (shiftSite x μ) =
        treeParallelTransport U x * U ⟨x, μ⟩ by
      rw [hstep, mul_inv_cancel]
    unfold treeParallelTransport
    rcases fin4_cases μ with rfl | rfl | rfl | rfl
    · -- `μ = 0`
      have hs0 : (shiftSite x 0 0).toNat = (x 0).toNat + 1 := by
        rw [shiftSite_apply_same]; omega
      have hs1 : shiftSite x 0 1 = x 1 := shiftSite_apply_ne x (by decide)
      have hs2 : shiftSite x 0 2 = x 2 := shiftSite_apply_ne x (by decide)
      have hs3 : shiftSite x 0 3 = x 3 := shiftSite_apply_ne x (by decide)
      rw [hs0, hs1, hs2, hs3, walkPositive]
      have hsite : (fun ν => mkSite 0 (x 1) (x 2) (x 3) ν + ((x 0).toNat : ℤ) * unitStep 0 ν) = x := by
        funext ν
        rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp [unitStep, mkSite]
        omega
      rw [hsite]
      simp only [mul_assoc]
    · -- `μ = 1`, `x 0 = 0`
      have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
      have hs0 : shiftSite x 1 0 = 0 := by rw [shiftSite_apply_ne x (by decide), hx0]
      have hs1 : (shiftSite x 1 1).toNat = (x 1).toNat + 1 := by
        rw [shiftSite_apply_same]; omega
      have hs2 : shiftSite x 1 2 = x 2 := shiftSite_apply_ne x (by decide)
      have hs3 : shiftSite x 1 3 = x 3 := shiftSite_apply_ne x (by decide)
      rw [hs0, hx0, hs1, hs2, hs3]
      simp only [Int.toNat_zero, walkPositive, mul_one]
      have hsite : (fun ν => mkSite 0 0 (x 2) (x 3) ν + ((x 1).toNat : ℤ) * unitStep 1 ν) = x := by
        funext ν
        rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp [unitStep, mkSite, hx0]
        omega
      rw [hsite]
      simp only [mul_assoc]
    · -- `μ = 2`, `x 0 = 0 ∧ x 1 = 0`
      have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
      have hx1 : x 1 = 0 := htr 1 (by dsimp only; decide)
      have hs0 : shiftSite x 2 0 = 0 := by rw [shiftSite_apply_ne x (by decide), hx0]
      have hs1 : shiftSite x 2 1 = 0 := by rw [shiftSite_apply_ne x (by decide), hx1]
      have hs2 : (shiftSite x 2 2).toNat = (x 2).toNat + 1 := by
        rw [shiftSite_apply_same]; omega
      have hs3 : shiftSite x 2 3 = x 3 := shiftSite_apply_ne x (by decide)
      rw [hs0, hx0, hs1, hx1, hs2, hs3]
      simp only [Int.toNat_zero, walkPositive, mul_one]
      have hsite : (fun ν => mkSite 0 0 0 (x 3) ν + ((x 2).toNat : ℤ) * unitStep 2 ν) = x := by
        funext ν
        rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp [unitStep, mkSite, hx0, hx1]
        omega
      rw [hsite]
      simp only [mul_assoc]
    · -- `μ = 3`, `x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0`
      have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
      have hx1 : x 1 = 0 := htr 1 (by dsimp only; decide)
      have hx2 : x 2 = 0 := htr 2 (by dsimp only; decide)
      have hs0 : shiftSite x 3 0 = 0 := by rw [shiftSite_apply_ne x (by decide), hx0]
      have hs1 : shiftSite x 3 1 = 0 := by rw [shiftSite_apply_ne x (by decide), hx1]
      have hs2 : shiftSite x 3 2 = 0 := by rw [shiftSite_apply_ne x (by decide), hx2]
      have hs3 : (shiftSite x 3 3).toNat = (x 3).toNat + 1 := by
        rw [shiftSite_apply_same]; omega
      rw [hs0, hx0, hs1, hx1, hs2, hx2, hs3]
      simp only [Int.toNat_zero, walkPositive, mul_one]
      have hsite : (fun ν => mkSite 0 0 0 0 ν + ((x 3).toNat : ℤ) * unitStep 3 ν) = x := by
        funext ν
        rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp [unitStep, mkSite, hx0, hx1, hx2]
        omega
      rw [hsite]

lemma blockSites_eq_rectSites (L : ℕ) :
    blockSites L = rectSites (L + 1) (L + 1) (L + 1) (L + 1) := by
  ext x
  simp only [mem_blockSites_iff, mem_rectSites_iff]
  constructor
  · intro hx
    have c0 := hx 0; have c1 := hx 1; have c2 := hx 2; have c3 := hx 3
    omega
  · rintro ⟨h0, h1, h2, h3⟩ i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> omega

/-- Scalar tree-pinned Poincaré inequality on `B_L = [0, L]^4` using only links in
    `axialSpanningTree L`: if `f(0) = 0`, then
    `∑_{x ∈ B_L} f(x)² ≤ 4 * L² * (L + 1)³ * ∑_{l ∈ T_L} (d₀ f(l))²`. -/
theorem scalar_tree_pinned_poincare (L : ℕ) (f : blockSites L → ℝ)
    (hf0 : f (zeroBlockSite L) = 0) :
    (∑ x : blockSites L, (f x) ^ 2) ≤
      4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 *
        ∑ l ∈ axialSpanningTree L,
          if hl : l ∈ blockLinks L then
            (f ⟨shiftSite l.site l.dir, mem_blockSites_shift_of_mem_blockLinks hl⟩ -
              f ⟨l.site, mem_blockSites_site_of_mem_blockLinks hl⟩) ^ 2
          else 0 := by
  let ef : Site → ℝ := fun x => if hx : x ∈ blockSites L then f ⟨x, hx⟩ else 0
  let df : Link → ℝ := fun l => ef (shiftSite l.site l.dir) - ef l.site
  have hef0 : ef (mkSite 0 0 0 0) = 0 := by
    have hmk : mkSite 0 0 0 0 = zeroSite := by
      funext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rfl
    rw [hmk]
    simp [ef, zeroSite_mem_blockSites L]
    exact hf0
  -- Decompose `∑_{x ∈ B_L} f(x)²` over the 4-fold integer range
  have hlhs_eq :
      (∑ x : blockSites L, (f x) ^ 2) =
        ∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
          ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range (L + 1),
            (ef (mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ))) ^ 2 := by
    have h1 : (∑ x : blockSites L, (f x) ^ 2) = ∑ x ∈ blockSites L, (ef x) ^ 2 := by
      rw [← Finset.sum_coe_sort (blockSites L) (fun x => (ef x) ^ 2)]
      refine Finset.sum_congr rfl fun x _ => by simp [ef, x.2]
    rw [h1, blockSites_eq_rectSites, sum_rectSites]
  -- Pointwise 4-stage tree telescoping inequality
  have hpt : ∀ x0 x1 x2 x3 : ℕ,
      (ef (mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ))) ^ 2 ≤
        4 * (∑ j ∈ Finset.range x0, df ⟨mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 0⟩) ^ 2 +
        4 * (∑ j ∈ Finset.range x1, df ⟨mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ), 1⟩) ^ 2 +
        4 * (∑ j ∈ Finset.range x2, df ⟨mkSite 0 0 (j : ℤ) (x3 : ℤ), 2⟩) ^ 2 +
        4 * (∑ j ∈ Finset.range x3, df ⟨mkSite 0 0 0 (j : ℤ), 3⟩) ^ 2 := by
    intro x0 x1 x2 x3
    have ht0 :
        (∑ j ∈ Finset.range x0, df ⟨mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 0⟩) =
          ef (mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) -
            ef (mkSite 0 (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) := by
      have h := Finset.sum_range_sub (fun j : ℕ => ef (mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ))) x0
      simp only [Nat.cast_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [df, shiftSite_mkSite_0]
    have ht1 :
        (∑ j ∈ Finset.range x1, df ⟨mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ), 1⟩) =
          ef (mkSite 0 (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) -
            ef (mkSite 0 0 (x2 : ℤ) (x3 : ℤ)) := by
      have h := Finset.sum_range_sub (fun j : ℕ => ef (mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ))) x1
      simp only [Nat.cast_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [df, shiftSite_mkSite_1]
    have ht2 :
        (∑ j ∈ Finset.range x2, df ⟨mkSite 0 0 (j : ℤ) (x3 : ℤ), 2⟩) =
          ef (mkSite 0 0 (x2 : ℤ) (x3 : ℤ)) -
            ef (mkSite 0 0 0 (x3 : ℤ)) := by
      have h := Finset.sum_range_sub (fun j : ℕ => ef (mkSite 0 0 (j : ℤ) (x3 : ℤ))) x2
      simp only [Nat.cast_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [df, shiftSite_mkSite_2]
    have ht3 :
        (∑ j ∈ Finset.range x3, df ⟨mkSite 0 0 0 (j : ℤ), 3⟩) =
          ef (mkSite 0 0 0 (x3 : ℤ)) - ef (mkSite 0 0 0 0) := by
      have h := Finset.sum_range_sub (fun j : ℕ => ef (mkSite 0 0 0 (j : ℤ))) x3
      simp only [Nat.cast_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [df, shiftSite_mkSite_3]
    set u0 := ∑ j ∈ Finset.range x0, df ⟨mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 0⟩
    set u1 := ∑ j ∈ Finset.range x1, df ⟨mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ), 1⟩
    set u2 := ∑ j ∈ Finset.range x2, df ⟨mkSite 0 0 (j : ℤ) (x3 : ℤ), 2⟩
    set u3 := ∑ j ∈ Finset.range x3, df ⟨mkSite 0 0 0 (j : ℤ), 3⟩
    have hsum : ef (mkSite (x0 : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ)) = u0 + u1 + u2 + u3 := by
      linarith [ht0, ht1, ht2, ht3, hef0]
    rw [hsum]
    nlinarith [sq_nonneg (u0 - u1), sq_nonneg (u0 - u2), sq_nonneg (u0 - u3),
      sq_nonneg (u1 - u2), sq_nonneg (u1 - u3), sq_nonneg (u2 - u3)]
  -- Define the four disjoint directional tree energies
  let E0 : ℝ := ∑ j ∈ Finset.range L, ∑ x1 ∈ Finset.range (L + 1),
    ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range (L + 1),
      (df ⟨mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 0⟩) ^ 2
  let E1 : ℝ := ∑ j ∈ Finset.range L, ∑ x2 ∈ Finset.range (L + 1),
    ∑ x3 ∈ Finset.range (L + 1),
      (df ⟨mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ), 1⟩) ^ 2
  let E2 : ℝ := ∑ j ∈ Finset.range L, ∑ x3 ∈ Finset.range (L + 1),
      (df ⟨mkSite 0 0 (j : ℤ) (x3 : ℤ), 2⟩) ^ 2
  let E3 : ℝ := ∑ j ∈ Finset.range L,
      (df ⟨mkSite 0 0 0 (j : ℤ), 3⟩) ^ 2
  have hE0_nn : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE3_nn : 0 ≤ E3 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Bound each of the four summed prefix-squared terms
  have hT0 :
      (∑ x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
        ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range (L + 1),
          (∑ j ∈ Finset.range x0, df ⟨mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 0⟩) ^ 2) ≤
      (L : ℝ) ^ 2 * E0 :=
    sum_range_sq_prefix_outer3 L (Finset.range (L + 1)) (Finset.range (L + 1)) (Finset.range (L + 1))
      (fun j x1 x2 x3 => df ⟨mkSite (j : ℤ) (x1 : ℤ) (x2 : ℤ) (x3 : ℤ), 0⟩)
  have hT1 :
      (∑ _x0 ∈ Finset.range (L + 1), ∑ x1 ∈ Finset.range (L + 1),
        ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range (L + 1),
          (∑ j ∈ Finset.range x1, df ⟨mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ), 1⟩) ^ 2) ≤
      (L : ℝ) ^ 2 * ((L : ℝ) + 1) * E1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h := sum_range_sq_prefix_outer2 L (Finset.range (L + 1)) (Finset.range (L + 1))
      (fun j x2 x3 => df ⟨mkSite 0 (j : ℤ) (x2 : ℤ) (x3 : ℤ), 1⟩)
    have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith
  have hT2 :
      (∑ _x0 ∈ Finset.range (L + 1), ∑ _x1 ∈ Finset.range (L + 1),
        ∑ x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range (L + 1),
          (∑ j ∈ Finset.range x2, df ⟨mkSite 0 0 (j : ℤ) (x3 : ℤ), 2⟩) ^ 2) ≤
      (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * E2 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h := sum_range_sq_prefix_outer1 L (Finset.range (L + 1))
      (fun j x3 => df ⟨mkSite 0 0 (j : ℤ) (x3 : ℤ), 2⟩)
    have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith
  have hT3 :
      (∑ _x0 ∈ Finset.range (L + 1), ∑ _x1 ∈ Finset.range (L + 1),
        ∑ _x2 ∈ Finset.range (L + 1), ∑ x3 ∈ Finset.range (L + 1),
          (∑ j ∈ Finset.range x3, df ⟨mkSite 0 0 0 (j : ℤ), 3⟩) ^ 2) ≤
      (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 * E3 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h := sum_range_sq_prefix_le L (fun j => df ⟨mkSite 0 0 0 (j : ℤ), 3⟩)
    have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    calc
      ((L : ℝ) + 1) * (((L : ℝ) + 1) * (((L : ℝ) + 1) *
          ∑ x3 ∈ Finset.range (L + 1), (∑ j ∈ Finset.range x3, df ⟨mkSite 0 0 0 (j : ℤ), 3⟩) ^ 2))
          = ((L : ℝ) + 1) ^ 3 *
              ∑ x3 ∈ Finset.range (L + 1), (∑ j ∈ Finset.range x3, df ⟨mkSite 0 0 0 (j : ℤ), 3⟩) ^ 2 := by ring
      _ ≤ ((L : ℝ) + 1) ^ 3 * ((L : ℝ) ^ 2 * E3) :=
            mul_le_mul_of_nonneg_left h (by positivity)
      _ = (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 * E3 := by ring
  -- Identify `E0 + E1 + E2 + E3` with the exact tree sum `∑ l ∈ axialSpanningTree L, ...`
  have htree_sum :
      (∑ l ∈ axialSpanningTree L,
        if hl : l ∈ blockLinks L then
          (f ⟨shiftSite l.site l.dir, mem_blockSites_shift_of_mem_blockLinks hl⟩ -
            f ⟨l.site, mem_blockSites_site_of_mem_blockLinks hl⟩) ^ 2
        else 0) =
      E0 + E1 + E2 + E3 := by
    have hrew :
        (∑ l ∈ axialSpanningTree L,
          if hl : l ∈ blockLinks L then
            (f ⟨shiftSite l.site l.dir, mem_blockSites_shift_of_mem_blockLinks hl⟩ -
              f ⟨l.site, mem_blockSites_site_of_mem_blockLinks hl⟩) ^ 2
          else 0) =
        ∑ l ∈ axialSpanningTree L, (df l) ^ 2 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlB : l ∈ blockLinks L := (mem_axialSpanningTree_iff.mp hl).1
      simp only [hlB, ↓reduceDIte, df, ef, mem_blockSites_shift_of_mem_blockLinks hlB,
        mem_blockSites_site_of_mem_blockLinks hlB]
    rw [hrew, ← Finset.sum_fiberwise_of_maps_to (g := fun l : Link => l.dir)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _)]
    simp only [Fin.sum_univ_four]
    have hF0 :
        (∑ l ∈ (axialSpanningTree L).filter (fun l => l.dir = 0), (df l) ^ 2) = E0 := by
      let D0 : Finset (((ℕ × ℕ) × ℕ) × ℕ) :=
        ((Finset.range L ×ˢ Finset.range (L + 1)) ×ˢ Finset.range (L + 1)) ×ˢ Finset.range (L + 1)
      have hprod : E0 = ∑ t ∈ D0,
          (df ⟨mkSite (t.1.1.1 : ℤ) (t.1.1.2 : ℤ) (t.1.2 : ℤ) (t.2 : ℤ), 0⟩) ^ 2 := by
        simp only [E0, D0, Finset.sum_product]
      rw [hprod]
      refine Finset.sum_nbij'
        (fun l => ((((l.site 0).toNat, (l.site 1).toNat), (l.site 2).toNat), (l.site 3).toNat))
        (fun t => Link.mk (mkSite (t.1.1.1 : ℤ) (t.1.1.2 : ℤ) (t.1.2 : ℤ) (t.2 : ℤ)) 0)
        ?_ ?_ ?_ ?_ ?_
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        rcases mem_blockLinks_iff_lt.mp (mem_axialSpanningTree_iff.mp hlT).1 with ⟨hxB, hlt⟩
        rw [hdir] at hlt
        have c0 := mem_blockSites_iff.mp hxB 0
        have c1 := mem_blockSites_iff.mp hxB 1
        have c2 := mem_blockSites_iff.mp hxB 2
        have c3 := mem_blockSites_iff.mp hxB 3
        simp only [D0, Finset.mem_product, Finset.mem_range]; omega
      · intro t ht
        simp only [D0, Finset.mem_product, Finset.mem_range] at ht
        refine Finset.mem_filter.mpr ⟨mem_axialSpanningTree_iff.mpr ⟨mem_blockLinks_iff_lt.mpr
          ⟨mem_blockSites_iff.mpr fun i => ?_, by simp; omega⟩, fun α hα => ?_⟩, rfl⟩
        · rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp <;> omega
        · dsimp only at hα; exact absurd hα (Fin.not_lt_zero α)
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        have hxB := mem_blockSites_site_of_mem_blockLinks (mem_axialSpanningTree_iff.mp hlT).1
        have c0 := (mem_blockSites_iff.mp hxB 0).1
        have c1 := (mem_blockSites_iff.mp hxB 1).1
        have c2 := (mem_blockSites_iff.mp hxB 2).1
        have c3 := (mem_blockSites_iff.mp hxB 3).1
        cases l with
        | mk x d =>
          simp only at hdir c0 c1 c2 c3; subst hdir
          congr 1; funext i
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp <;> omega
      · intro t _; simp
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        have hxB := mem_blockSites_site_of_mem_blockLinks (mem_axialSpanningTree_iff.mp hlT).1
        have c0 := (mem_blockSites_iff.mp hxB 0).1
        have c1 := (mem_blockSites_iff.mp hxB 1).1
        have c2 := (mem_blockSites_iff.mp hxB 2).1
        have c3 := (mem_blockSites_iff.mp hxB 3).1
        cases l with
        | mk x d =>
          simp only at hdir c0 c1 c2 c3; subst hdir
          congr 2; congr 1; funext i
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp <;> omega
    have hF1 :
        (∑ l ∈ (axialSpanningTree L).filter (fun l => l.dir = 1), (df l) ^ 2) = E1 := by
      let D1 : Finset ((ℕ × ℕ) × ℕ) :=
        (Finset.range L ×ˢ Finset.range (L + 1)) ×ˢ Finset.range (L + 1)
      have hprod : E1 = ∑ t ∈ D1,
          (df ⟨mkSite 0 (t.1.1 : ℤ) (t.1.2 : ℤ) (t.2 : ℤ), 1⟩) ^ 2 := by
        simp only [E1, D1, Finset.sum_product]
      rw [hprod]
      refine Finset.sum_nbij'
        (fun l => (((l.site 1).toNat, (l.site 2).toNat), (l.site 3).toNat))
        (fun t => Link.mk (mkSite 0 (t.1.1 : ℤ) (t.1.2 : ℤ) (t.2 : ℤ)) 1)
        ?_ ?_ ?_ ?_ ?_
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        rcases mem_blockLinks_iff_lt.mp (mem_axialSpanningTree_iff.mp hlT).1 with ⟨hxB, hlt⟩
        rw [hdir] at hlt
        have c1 := mem_blockSites_iff.mp hxB 1
        have c2 := mem_blockSites_iff.mp hxB 2
        have c3 := mem_blockSites_iff.mp hxB 3
        simp only [D1, Finset.mem_product, Finset.mem_range]; omega
      · intro t ht
        simp only [D1, Finset.mem_product, Finset.mem_range] at ht
        refine Finset.mem_filter.mpr ⟨mem_axialSpanningTree_iff.mpr ⟨mem_blockLinks_iff_lt.mpr
          ⟨mem_blockSites_iff.mpr fun i => ?_, by simp; omega⟩, fun α hα => ?_⟩, rfl⟩
        · rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp <;> omega
        · dsimp only at hα
          rcases fin4_cases α with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hα (by decide)
          · exact absurd hα (by decide)
          · exact absurd hα (by decide)
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        rcases mem_axialSpanningTree_iff.mp hlT with ⟨hlB, htr⟩
        have hxB := mem_blockSites_site_of_mem_blockLinks hlB
        have c1 := (mem_blockSites_iff.mp hxB 1).1
        have c2 := (mem_blockSites_iff.mp hxB 2).1
        have c3 := (mem_blockSites_iff.mp hxB 3).1
        cases l with
        | mk x d =>
          simp only at hdir htr c1 c2 c3; subst hdir
          have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
          congr 1; funext i
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [hx0] <;> omega
      · intro t _; simp
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        rcases mem_axialSpanningTree_iff.mp hlT with ⟨hlB, htr⟩
        have hxB := mem_blockSites_site_of_mem_blockLinks hlB
        have c1 := (mem_blockSites_iff.mp hxB 1).1
        have c2 := (mem_blockSites_iff.mp hxB 2).1
        have c3 := (mem_blockSites_iff.mp hxB 3).1
        cases l with
        | mk x d =>
          simp only at hdir htr c1 c2 c3; subst hdir
          have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
          congr 2; congr 1; funext i
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [hx0] <;> omega
    have hF2 :
        (∑ l ∈ (axialSpanningTree L).filter (fun l => l.dir = 2), (df l) ^ 2) = E2 := by
      let D2 : Finset (ℕ × ℕ) := Finset.range L ×ˢ Finset.range (L + 1)
      have hprod : E2 = ∑ t ∈ D2, (df ⟨mkSite 0 0 (t.1 : ℤ) (t.2 : ℤ), 2⟩) ^ 2 := by
        simp only [E2, D2, Finset.sum_product]
      rw [hprod]
      refine Finset.sum_nbij'
        (fun l => ((l.site 2).toNat, (l.site 3).toNat))
        (fun t => Link.mk (mkSite 0 0 (t.1 : ℤ) (t.2 : ℤ)) 2)
        ?_ ?_ ?_ ?_ ?_
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        rcases mem_blockLinks_iff_lt.mp (mem_axialSpanningTree_iff.mp hlT).1 with ⟨hxB, hlt⟩
        rw [hdir] at hlt
        have c2 := mem_blockSites_iff.mp hxB 2
        have c3 := mem_blockSites_iff.mp hxB 3
        simp only [D2, Finset.mem_product, Finset.mem_range]; omega
      · intro t ht
        simp only [D2, Finset.mem_product, Finset.mem_range] at ht
        refine Finset.mem_filter.mpr ⟨mem_axialSpanningTree_iff.mpr ⟨mem_blockLinks_iff_lt.mpr
          ⟨mem_blockSites_iff.mpr fun i => ?_, by simp; omega⟩, fun α hα => ?_⟩, rfl⟩
        · rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp <;> omega
        · dsimp only at hα
          rcases fin4_cases α with rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · exact absurd hα (by decide)
          · exact absurd hα (by decide)
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        rcases mem_axialSpanningTree_iff.mp hlT with ⟨hlB, htr⟩
        have hxB := mem_blockSites_site_of_mem_blockLinks hlB
        have c2 := (mem_blockSites_iff.mp hxB 2).1
        have c3 := (mem_blockSites_iff.mp hxB 3).1
        cases l with
        | mk x d =>
          simp only at hdir htr c2 c3; subst hdir
          have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
          have hx1 : x 1 = 0 := htr 1 (by dsimp only; decide)
          congr 1; funext i
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [hx0, hx1] <;> omega
      · intro t _; simp
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        rcases mem_axialSpanningTree_iff.mp hlT with ⟨hlB, htr⟩
        have hxB := mem_blockSites_site_of_mem_blockLinks hlB
        have c2 := (mem_blockSites_iff.mp hxB 2).1
        have c3 := (mem_blockSites_iff.mp hxB 3).1
        cases l with
        | mk x d =>
          simp only at hdir htr c2 c3; subst hdir
          have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
          have hx1 : x 1 = 0 := htr 1 (by dsimp only; decide)
          congr 2; congr 1; funext i
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [hx0, hx1] <;> omega
    have hF3 :
        (∑ l ∈ (axialSpanningTree L).filter (fun l => l.dir = 3), (df l) ^ 2) = E3 := by
      refine Finset.sum_nbij'
        (fun l => (l.site 3).toNat)
        (fun j => Link.mk (mkSite 0 0 0 (j : ℤ)) 3)
        ?_ ?_ ?_ ?_ ?_
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        rcases mem_blockLinks_iff_lt.mp (mem_axialSpanningTree_iff.mp hlT).1 with ⟨hxB, hlt⟩
        rw [hdir] at hlt
        have c3 := mem_blockSites_iff.mp hxB 3
        simp only [Finset.mem_range]; omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr ⟨mem_axialSpanningTree_iff.mpr ⟨mem_blockLinks_iff_lt.mpr
          ⟨mem_blockSites_iff.mpr fun i => ?_, by simp; omega⟩, fun α hα => ?_⟩, rfl⟩
        · rcases fin4_cases i with rfl | rfl | rfl | rfl <;> (simp; try omega)
        · dsimp only at hα
          rcases fin4_cases α with rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · rfl
          · exact absurd hα (by decide)
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        rcases mem_axialSpanningTree_iff.mp hlT with ⟨hlB, htr⟩
        have hxB := mem_blockSites_site_of_mem_blockLinks hlB
        have c3 := (mem_blockSites_iff.mp hxB 3).1
        cases l with
        | mk x d =>
          simp only at hdir htr c3; subst hdir
          have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
          have hx1 : x 1 = 0 := htr 1 (by dsimp only; decide)
          have hx2 : x 2 = 0 := htr 2 (by dsimp only; decide)
          congr 1; funext i
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> (simp [hx0, hx1, hx2]; try omega)
      · intro j _; simp
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlT, hdir⟩
        rcases mem_axialSpanningTree_iff.mp hlT with ⟨hlB, htr⟩
        have hxB := mem_blockSites_site_of_mem_blockLinks hlB
        have c3 := (mem_blockSites_iff.mp hxB 3).1
        cases l with
        | mk x d =>
          simp only at hdir htr c3; subst hdir
          have hx0 : x 0 = 0 := htr 0 (by dsimp only; decide)
          have hx1 : x 1 = 0 := htr 1 (by dsimp only; decide)
          have hx2 : x 2 = 0 := htr 2 (by dsimp only; decide)
          congr 2; congr 1; funext i
          rcases fin4_cases i with rfl | rfl | rfl | rfl <;> (simp [hx0, hx1, hx2]; try omega)
    rw [hF0, hF1, hF2, hF3]
  -- Combine all four terms
  have hsum4 :
      (∑ x : blockSites L, (f x) ^ 2) ≤
        4 * ((L : ℝ) ^ 2 * E0) +
        4 * ((L : ℝ) ^ 2 * ((L : ℝ) + 1) * E1) +
        4 * ((L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * E2) +
        4 * ((L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 * E3) := by
    rw [hlhs_eq]
    have hstep := Finset.sum_le_sum fun x0 (_ : x0 ∈ Finset.range (L + 1)) =>
      Finset.sum_le_sum fun x1 (_ : x1 ∈ Finset.range (L + 1)) =>
        Finset.sum_le_sum fun x2 (_ : x2 ∈ Finset.range (L + 1)) =>
          Finset.sum_le_sum fun x3 (_ : x3 ∈ Finset.range (L + 1)) => hpt x0 x1 x2 x3
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
    linarith [hstep, hT0, hT1, hT2, hT3]
  rw [htree_sum]
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith
  have h1le2 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
  have h1le3 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := by nlinarith
  have hL1le3 : (L : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ 3 := by nlinarith
  have hL2le3 : ((L : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 3 := by nlinarith
  have hc0 : (L : ℝ) ^ 2 * E0 ≤ (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 * E0 :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) h1le3) hE0_nn
  have hc1 : (L : ℝ) ^ 2 * ((L : ℝ) + 1) * E1 ≤ (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 * E1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1le3 (sq_nonneg _)) hE1_nn
  have hc2 : (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * E2 ≤ (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 * E2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2le3 (sq_nonneg _)) hE2_nn
  linarith

/-- Matrix-valued flat tree-pinned Poincaré inequality on `B_L`:
    if `ψ(0) = 0`, then `‖ψ‖_site² ≤ 4 L² (L + 1)³ ∑_{l ∈ T_L} ‖(d₀ ψ)(l)‖_F²`. -/
lemma flat_tree_pinned_poincare_matrix {N : ℕ} (L : ℕ)
    (ψ : blockSites L → Matrix (Fin N) (Fin N) ℂ)
    (hψ0 : ψ (zeroBlockSite L) = 0) :
    siteNormSq L ψ ≤
      4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 *
        ∑ l ∈ axialSpanningTree L,
          if hl : l ∈ blockLinks L then
            BalabanSmallField.frobNormSq (d0Block L ψ ⟨l, hl⟩)
          else 0 := by
  let cRe : Fin N → Fin N → blockSites L → ℝ := fun i j x => (ψ x i j).re
  let cIm : Fin N → Fin N → blockSites L → ℝ := fun i j x => (ψ x i j).im
  have h0Re : ∀ i j, cRe i j (zeroBlockSite L) = 0 := fun i j => by simp [cRe, hψ0]
  have h0Im : ∀ i j, cIm i j (zeroBlockSite L) = 0 := fun i j => by simp [cIm, hψ0]
  have hnorm_decomp :
      siteNormSq L ψ =
        ∑ i : Fin N, ∑ j : Fin N,
          ((∑ x : blockSites L, (cRe i j x) ^ 2) + (∑ x : blockSites L, (cIm i j x) ^ 2)) := by
    unfold siteNormSq
    simp_rw [frobNormSq_eq_sum_re_im]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib]
  have htree_decomp :
      (∑ l ∈ axialSpanningTree L,
        if hl : l ∈ blockLinks L then
          BalabanSmallField.frobNormSq (d0Block L ψ ⟨l, hl⟩)
        else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((∑ l ∈ axialSpanningTree L,
            if hl : l ∈ blockLinks L then
              (cRe i j ⟨shiftSite l.site l.dir, mem_blockSites_shift_of_mem_blockLinks hl⟩ -
                cRe i j ⟨l.site, mem_blockSites_site_of_mem_blockLinks hl⟩) ^ 2
            else 0) +
         (∑ l ∈ axialSpanningTree L,
            if hl : l ∈ blockLinks L then
              (cIm i j ⟨shiftSite l.site l.dir, mem_blockSites_shift_of_mem_blockLinks hl⟩ -
                cIm i j ⟨l.site, mem_blockSites_site_of_mem_blockLinks hl⟩) ^ 2
            else 0)) := by
    have hpt : ∀ l ∈ axialSpanningTree L,
        (if hl : l ∈ blockLinks L then BalabanSmallField.frobNormSq (d0Block L ψ ⟨l, hl⟩) else 0) =
        ∑ i : Fin N, ∑ j : Fin N,
          ((if hl : l ∈ blockLinks L then
              (cRe i j ⟨shiftSite l.site l.dir, mem_blockSites_shift_of_mem_blockLinks hl⟩ -
                cRe i j ⟨l.site, mem_blockSites_site_of_mem_blockLinks hl⟩) ^ 2
            else 0) +
           (if hl : l ∈ blockLinks L then
              (cIm i j ⟨shiftSite l.site l.dir, mem_blockSites_shift_of_mem_blockLinks hl⟩ -
                cIm i j ⟨l.site, mem_blockSites_site_of_mem_blockLinks hl⟩) ^ 2
            else 0)) := by
      intro l hl
      have hlB : l ∈ blockLinks L := (mem_axialSpanningTree_iff.mp hl).1
      simp only [hlB, ↓reduceDIte, frobNormSq_eq_sum_re_im]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [d0Block, cRe, cIm]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib]
  rw [hnorm_decomp, htree_decomp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_add]
  exact add_le_add
    (scalar_tree_pinned_poincare L (cRe i j) (h0Re i j))
    (scalar_tree_pinned_poincare L (cIm i j) (h0Im i j))

/-- **Part (4b) — Uniform Strict Coercivity on Pinned-Origin Fields (`χ(0) = 0`)**:
    for EVERY background gauge configuration `U : GaugeConfig N` (and in particular every
    small-field configuration), if `χ(0) = 0`, then
    `(1 / (4 * L² * (L + 1)³)) * ‖χ‖_site² ≤ ⟨χ, Δ_U^ghost χ⟩_site`. -/
theorem background_ghost_coercivity_pinned {N : ℕ} (L : ℕ) (hL : 1 ≤ L) (U : GaugeConfig N)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ)
    (hχ0 : χ (zeroBlockSite L) = 0) :
    ((1 : ℝ) / (4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3)) * siteNormSq L χ ≤
      siteInner L χ (ghostLaplacianBlock L U χ) := by
  rw [siteInner_ghostLaplacianBlock_self]
  let g : GaugeTransform N := treeParallelTransport U
  let U' : GaugeConfig N := gaugeAct g U
  let ψ : blockSites L → Matrix (Fin N) (Fin N) ℂ := siteGaugeAct L g χ
  have hψ0 : ψ (zeroBlockSite L) = 0 := by
    simp [ψ, siteGaugeAct, hχ0, adjointAct_zero]
  have hnorm_eq : siteNormSq L ψ = siteNormSq L χ := siteNormSq_siteGaugeAct L g χ
  have henergy_eq : ghostEnergy L U' ψ = ghostEnergy L U χ := ghostEnergy_gaugeAct L g U χ
  have hpoinc := flat_tree_pinned_poincare_matrix L ψ hψ0
  have htree_le :
      (∑ l ∈ axialSpanningTree L,
        if hl : l ∈ blockLinks L then
          BalabanSmallField.frobNormSq (d0Block L ψ ⟨l, hl⟩)
        else 0) ≤
      ghostEnergy L U' ψ := by
    have hmatch :
        (∑ l ∈ axialSpanningTree L,
          if hl : l ∈ blockLinks L then
            BalabanSmallField.frobNormSq (d0Block L ψ ⟨l, hl⟩)
          else 0) =
        ∑ l ∈ axialSpanningTree L,
          if hl : l ∈ blockLinks L then
            BalabanSmallField.frobNormSq (covDerivBlock L U' ψ ⟨l, hl⟩)
          else 0 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlB : l ∈ blockLinks L := (mem_axialSpanningTree_iff.mp hl).1
      have hU'l : U' l = 1 := gaugeAct_treeParallelTransport_eq_one_on_tree L U l hl
      simp [hlB, covDerivBlock, d0Block, hU'l]
    rw [hmatch]
    have hsub : axialSpanningTree L ⊆ blockLinks L := Finset.filter_subset _ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun l => if hl : l ∈ blockLinks L then
        BalabanSmallField.frobNormSq (covDerivBlock L U' ψ ⟨l, hl⟩) else 0)
      (fun l hl _ => by
        simp only [hl, ↓reduceDIte]
        exact BalabanSmallField.frobNormSq_nonneg _)
    have htot :
        (∑ l ∈ blockLinks L,
          if hl : l ∈ blockLinks L then
            BalabanSmallField.frobNormSq (covDerivBlock L U' ψ ⟨l, hl⟩)
          else 0) =
        ghostEnergy L U' ψ := by
      unfold ghostEnergy
      rw [← Finset.sum_coe_sort (blockLinks L)]
      refine Finset.sum_congr rfl fun l _ => by simp [l.2]
    linarith
  have hmul_le :
      siteNormSq L χ ≤ 4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 * ghostEnergy L U χ := by
    rw [← hnorm_eq, ← henergy_eq]
    exact le_trans hpoinc (mul_le_mul_of_nonneg_left htree_le (by positivity))
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < 4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 := by positivity
  have hinv :
      ((1 : ℝ) / (4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3)) *
        (4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3) = 1 := by
    field_simp [ne_of_gt hden_pos]
  calc
    ((1 : ℝ) / (4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3)) * siteNormSq L χ
        ≤ ((1 : ℝ) / (4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3)) *
            (4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3 * ghostEnergy L U χ) :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)
    _ = (((1 : ℝ) / (4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3)) *
          (4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3)) * ghostEnergy L U χ := by ring
    _ = ghostEnergy L U χ := by rw [hinv, one_mul]

/-! ## Section 6: Exact Kernel Characterization at Flat Background `U = 1` (Part 3) -/

/-- Exact kernel characterization for flat background `U = 1`:
    `Δ_1^ghost χ = 0` if and only if `χ` is constant on `blockSites L`. -/
theorem flat_ghost_kernel_iff_const {N : ℕ} (L : ℕ) (hL : 1 ≤ L)
    (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ) :
    ghostLaplacianBlock L (flatConfig N) χ = 0 ↔
      ∃ C : Matrix (Fin N) (Fin N) ℂ, ∀ x : blockSites L, χ x = C := by
  constructor
  · intro hΔ0
    have hE0 : ghostEnergy L (flatConfig N) χ = 0 := by
      rw [← siteInner_ghostLaplacianBlock_self, hΔ0]
      unfold siteInner
      exact Finset.sum_eq_zero fun x _ => frobInner_zero_right (χ x)
    let C : Matrix (Fin N) (Fin N) ℂ := χ (zeroBlockSite L)
    let ψ : blockSites L → Matrix (Fin N) (Fin N) ℂ := fun x => χ x - C
    have hψ0 : ψ (zeroBlockSite L) = 0 := sub_self C
    have hEψ : ghostEnergy L (flatConfig N) ψ = 0 := by
      have hderiv : covDerivBlock L (flatConfig N) ψ = covDerivBlock L (flatConfig N) χ := by
        funext l
        simp only [covDerivBlock_flat, d0Block, ψ]
        abel
      unfold ghostEnergy
      rw [hderiv]
      exact hE0
    have hcoerc := background_ghost_coercivity_pinned L hL (flatConfig N) ψ hψ0
    rw [siteInner_ghostLaplacianBlock_self, hEψ] at hcoerc
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoeff_pos : (0 : ℝ) < (1 : ℝ) / (4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3) := by positivity
    have hnorm0 : siteNormSq L ψ = 0 := by
      nlinarith [siteNormSq_nonneg L ψ, hcoerc, hcoeff_pos]
    refine ⟨C, fun x => ?_⟩
    have hfx : BalabanSmallField.frobNormSq (ψ x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        BalabanSmallField.frobNormSq_nonneg (ψ y)).mp hnorm0 x (Finset.mem_univ x)
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff (ψ x)).mp hfx)
  · rintro ⟨C, hC⟩
    have hd0 : covDerivBlock L (flatConfig N) χ = 0 := by
      funext l
      simp [covDerivBlock_flat, d0Block, hC]
    unfold ghostLaplacianBlock
    rw [hd0]
    funext y
    unfold covDivBlock
    refine Finset.sum_eq_zero fun μ _ => ?_
    have he0 : ∀ l : Link, extendBlockField L (0 : blockLinks L → Matrix (Fin N) (Fin N) ℂ) l = 0 := by
      intro l
      by_cases hl : l ∈ blockLinks L
      · simp [extendBlockField_mem L _ hl]
      · exact extendBlockField_not_mem L _ hl
    simp [he0, adjointAct_zero]

/-! ## Section 7: Canonical Gap Statement & Main Theorem (`YM-W617`) -/

/-- **Gap YM-W617 — Background-Field Covariant Divergence & Faddeev–Popov Ghost Laplacian Positivity**:
    On the 4D hypercubic block `B_L = blockSites L = [0, L]^4` (`N ≥ 1`, `L ≥ 1`):
    0. `D_U`, `D_U^*`, and `Δ_U^ghost = D_U^* D_U` preserve `su(N)` and agree identically with
       `BalabanLaplacian.d0Block` and `BalabanLaplacian.d0AdjBlock` at flat `U = 1`;
    1. Exact local gauge covariance: `D_{g · U} (Ad_g χ) = Ad_g (D_U χ)`,
       `D_{g · U}^* (Ad_g A) = Ad_g (D_U^* A)`, and `Δ_{g · U}^ghost (Ad_g χ) = Ad_g (Δ_U^ghost χ)`;
    2. Symmetry and positive-semidefiniteness:
       `⟨χ, Δ_U^ghost ψ⟩_site = ⟨Δ_U^ghost χ, ψ⟩_site` and
       `0 ≤ ⟨χ, Δ_U^ghost χ⟩_site = ∑_l ‖(D_U χ)(l)‖_F²`;
    3. Exact kernel characterization at flat `U = 1`: `Δ_1^ghost χ = 0 ↔ ∃ C, ∀ x, χ x = C`;
    4. Uniform strict coercivity:
       - **(4a) Mean-zero fields (`1^⊥`)**: for all small-field background configurations
         `‖(U l).1 - 1‖_F ≤ 1 / (4 * (L + 1))` on `blockLinks L`,
         `(3 / (L + 1)²) * ‖χ‖_site² ≤ ⟨χ, Δ_U^ghost χ⟩_site`;
       - **(4b) Pinned-origin fields (`χ(0) = 0`)**: for every background configuration `U`,
         `(1 / (4 * L² * (L + 1)³)) * ‖χ‖_site² ≤ ⟨χ, Δ_U^ghost χ⟩_site`. -/
def Stmt_BackgroundGhostLaplacianCoercivity : Prop :=
  ∀ (N L : ℕ), 1 ≤ N → 1 ≤ L →
    ((∀ (U : GaugeConfig N) (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ),
        (∀ x, LoopEquations.IsInsuN (χ x)) →
        (∀ l, LoopEquations.IsInsuN (covDerivBlock L U χ l)) ∧
        (∀ x, LoopEquations.IsInsuN (ghostLaplacianBlock L U χ x))) ∧
      (∀ χ : blockSites L → Matrix (Fin N) (Fin N) ℂ,
        covDerivBlock L (flatConfig N) χ = d0Block L χ) ∧
      (∀ A : blockLinks L → Matrix (Fin N) (Fin N) ℂ,
        covDivBlock L (flatConfig N) A = d0AdjBlock L A)) ∧
    (∀ (g : GaugeTransform N) (U : GaugeConfig N),
      (∀ χ : blockSites L → Matrix (Fin N) (Fin N) ℂ,
        covDerivBlock L (gaugeAct g U) (siteGaugeAct L g χ) =
          linkGaugeAct L g (covDerivBlock L U χ)) ∧
      (∀ A : blockLinks L → Matrix (Fin N) (Fin N) ℂ,
        covDivBlock L (gaugeAct g U) (linkGaugeAct L g A) =
          siteGaugeAct L g (covDivBlock L U A)) ∧
      (∀ χ : blockSites L → Matrix (Fin N) (Fin N) ℂ,
        ghostLaplacianBlock L (gaugeAct g U) (siteGaugeAct L g χ) =
          siteGaugeAct L g (ghostLaplacianBlock L U χ))) ∧
    (∀ (U : GaugeConfig N) (χ ψ : blockSites L → Matrix (Fin N) (Fin N) ℂ),
      siteInner L χ (ghostLaplacianBlock L U ψ) =
        siteInner L (ghostLaplacianBlock L U χ) ψ ∧
      0 ≤ siteInner L χ (ghostLaplacianBlock L U χ) ∧
      siteInner L χ (ghostLaplacianBlock L U χ) = ghostEnergy L U χ) ∧
    (∀ χ : blockSites L → Matrix (Fin N) (Fin N) ℂ,
      ghostLaplacianBlock L (flatConfig N) χ = 0 ↔
        ∃ C : Matrix (Fin N) (Fin N) ℂ, ∀ x : blockSites L, χ x = C) ∧
    (∀ U : GaugeConfig N,
      (∀ l : blockLinks L,
        BalabanBlockSpin.frobNorm ((U l.1).1 - (1 : Matrix (Fin N) (Fin N) ℂ)) ≤
          (1 : ℝ) / (4 * ((L : ℝ) + 1))) →
      ∀ χ : blockSites L → Matrix (Fin N) (Fin N) ℂ,
        (∑ x : blockSites L, χ x = 0) →
        ((3 : ℝ) / ((L : ℝ) + 1) ^ 2) * siteNormSq L χ ≤
          siteInner L χ (ghostLaplacianBlock L U χ)) ∧
    (∀ (U : GaugeConfig N) (χ : blockSites L → Matrix (Fin N) (Fin N) ℂ),
      χ (zeroBlockSite L) = 0 →
      ((1 : ℝ) / (4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 3)) * siteNormSq L χ ≤
        siteInner L χ (ghostLaplacianBlock L U χ))

/-- Complete machine-checked proof of `Stmt_BackgroundGhostLaplacianCoercivity` (`YM-W617`). -/
theorem background_ghost_laplacian_coercivity : Stmt_BackgroundGhostLaplacianCoercivity := by
  intro N L _hN hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun U χ hχ => ⟨covDerivBlock_isInsuN L U χ hχ, ghostLaplacianBlock_isInsuN L U χ hχ⟩,
      covDerivBlock_flat L, covDivBlock_flat L⟩
  · intro g U
    exact ⟨covDerivBlock_gaugeAct L g U, covDivBlock_gaugeAct L g U,
      ghostLaplacianBlock_gaugeAct L g U⟩
  · intro U χ ψ
    exact ⟨ghostLaplacianBlock_symm L U χ ψ,
      siteInner_ghostLaplacianBlock_nonneg L U χ,
      siteInner_ghostLaplacianBlock_self L U χ⟩
  · intro χ
    exact flat_ghost_kernel_iff_const L hL χ
  · intro U hsmall χ hmean
    exact background_ghost_coercivity_meanZero L U hsmall χ hmean
  · intro U χ hχ0
    exact background_ghost_coercivity_pinned L hL U χ hχ0

end YangMillsMassGap.Research.BackgroundCovariantLaplacian
