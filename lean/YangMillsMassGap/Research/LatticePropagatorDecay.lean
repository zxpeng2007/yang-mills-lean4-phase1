import YangMillsMassGap.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# 4D Massive Lattice Green Function & Combes–Thomas Exponential Decay (`YM-W621`)

This module formalizes the massive discrete 4D scalar Laplacian `Δ_4D + m² I` (`m > 0`) and
proves sharp, volume-uniform Combes–Thomas exponential decay for its Green function
`G_m = (Δ_4D + m² I)⁻¹` on both:

1. **Finite 4D hypercubic boxes `Λ : SymmetricBox`** (from `YangMillsMassGap.Defs`,
   including every symmetric cube `[-L, L]^4 = cubeBox L hL` for `L ≥ 1`) with free-BC
   nearest-neighbor links `Λ.boxLinks` (vertex degree `≤ 8`), and
2. **Periodic 4D tori `T_L^4 = Fin 4 → Fin L`** (`L ≥ 1`, vertex degree `= 8`).

## Main Results
- **Abstract finite-graph Combes–Thomas engine**:
  - Exact Dirichlet bilinear form `⟨u, Δ v⟩ = ∑_e (u(src e) - u(dst e))(v(src e) - v(dst e))`
    over both `ℝ` and `ℂ`.
  - Symmetric positive-definiteness `(Δ + m² I).PosDef`, exact invertibility, `ℓ²` operator-norm
    bound `‖(Δ + m² I)⁻¹ v‖₂ ≤ m⁻² ‖v‖₂`, discrete maximum principle `0 ≤ G_m(x, y)`, and
    exact total mass `∑_y G_m(x, y) = m⁻²`.
  - Exact exponential-weight conjugation coercivity: for any real exponent `φ : V → ℝ` with
    edge oscillation `|φ(src e) - φ(dst e)| ≤ |α|` on a graph of max degree `≤ D`,
    `Re ⟨v, W_φ (Δ + m² I) W_φ⁻¹ v⟩ ≥ (m² - D (cosh α - 1)) ‖v‖₂²`.
    When `D (cosh α - 1) ≤ m² / 2`, this gives coercivity `≥ (m² / 2) ‖v‖₂²` and exact
    Combes–Thomas off-diagonal decay `|G_m(x, y)| ≤ (2 / m²) exp(-(φ(x) - φ(y)))`.
- **Finite 4D boxes `Λ : SymmetricBox` (including `[-L, L]^4`)**:
  - Conjugated coercivity `≥ (m² / 2) ‖v‖₂²` for both the 4-axis weight
    `w_α(x) = exp(α (x₀ + x₁ + x₂ + x₃))` and every single-axis weight `exp(α x_μ)`
    whenever `8 (cosh α - 1) ≤ m² / 2`.
  - Pointwise Combes–Thomas decay in both `ℓ¹` and `ℓ∞` lattice distances:
    `|G_m(x, y)| ≤ (2 / m²) exp(-α ‖x - y‖₁) ≤ (2 / m²) exp(-α ‖x - y‖_∞)`.
  - Explicit positive rate `α(m) = Real.arsinh (m / 8) > 0` satisfying `8 (cosh α(m) - 1) ≤ m² / 2`,
    and uniform-in-box-size exponentially weighted `ℓ¹` summability:
    `∑_y exp((α(m) / 2) ‖x - y‖₁) |G_m(x, y)| ≤ (2 / m²) ((1 + exp(-α(m)/2)) / (1 - exp(-α(m)/2)))^4`.
- **Periodic 4D tori `T_L^4` (`L ≥ 1`)**:
  - Full parallel theorem using the 1-Lipschitz periodic geodesic distance `torusL1Dist`
    and `torusLInfDist`, yielding volume-uniform pointwise and exponentially weighted `ℓ¹`
    decay at the exact same explicit rate `α(m) = Real.arsinh (m / 8) > 0`.
-/

noncomputable section

open scoped BigOperators Matrix
open YangMillsMassGap

namespace YangMillsMassGap.Research.LatticePropagatorDecay

/-! ## Section 1: Euclidean `ℓ²` Norms and Cauchy–Schwarz Inequalities -/

/-- Squared real `ℓ²` norm `∑ x, (v x)^2` on a finite type `V`. -/
def l2NormSq {V : Type*} [Fintype V] (v : V → ℝ) : ℝ :=
  ∑ x : V, (v x) ^ 2

/-- Real `ℓ²` norm `√(∑ x, (v x)^2)` on a finite type `V`. -/
def l2Norm {V : Type*} [Fintype V] (v : V → ℝ) : ℝ :=
  Real.sqrt (l2NormSq v)

/-- Squared complex `ℓ²` norm `∑ x, ‖v x‖²` on a finite type `V`. -/
def cL2NormSq {V : Type*} [Fintype V] (v : V → ℂ) : ℝ :=
  ∑ x : V, Complex.normSq (v x)

/-- Complex `ℓ²` norm `√(∑ x, ‖v x‖²)` on a finite type `V`. -/
def cL2Norm {V : Type*} [Fintype V] (v : V → ℂ) : ℝ :=
  Real.sqrt (cL2NormSq v)

lemma l2NormSq_nonneg {V : Type*} [Fintype V] (v : V → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Norm_nonneg {V : Type*} [Fintype V] (v : V → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

lemma l2NormSq_pos_of_ne_zero {V : Type*} [Fintype V] {v : V → ℝ} (hv : v ≠ 0) :
    0 < l2NormSq v := by
  have hne : ∃ x : V, v x ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hne with ⟨x₀, hx₀⟩
  refine Finset.sum_pos' (fun x _ => sq_nonneg (v x)) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩

lemma cL2NormSq_nonneg {V : Type*} [Fintype V] (v : V → ℂ) : 0 ≤ cL2NormSq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma cL2Norm_nonneg {V : Type*} [Fintype V] (v : V → ℂ) : 0 ≤ cL2Norm v :=
  Real.sqrt_nonneg _

lemma cL2NormSq_eq_zero_iff {V : Type*} [Fintype V] {v : V → ℂ} :
    cL2NormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext x
    have hx : Complex.normSq (v x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg (v y)).mp h x
        (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.mp hx
  · intro h
    subst h
    simp [cL2NormSq]

lemma real_cauchy_schwarz_sq {V : Type*} [Fintype V] (w u : V → ℝ) :
    (dotProduct w u) ^ 2 ≤ l2NormSq w * l2NormSq u := by
  simpa [dotProduct, l2NormSq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) w u

lemma complex_normSq_sub_real_mul (u w : ℂ) (t : ℝ) :
    Complex.normSq (u - (t : ℂ) * w) =
      Complex.normSq u - 2 * t * (star w * u).re + t ^ 2 * Complex.normSq w := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma complex_cauchy_schwarz_re_sq {V : Type*} [Fintype V] (w u : V → ℂ) :
    ((star w ⬝ᵥ u).re) ^ 2 ≤ cL2NormSq w * cL2NormSq u := by
  by_cases hw : cL2NormSq w = 0
  · have hw0 : w = 0 := cL2NormSq_eq_zero_iff.mp hw
    subst hw0
    simp [cL2NormSq]
  · have hwpos : 0 < cL2NormSq w := lt_of_le_of_ne (cL2NormSq_nonneg w) (Ne.symm hw)
    set t : ℝ := (star w ⬝ᵥ u).re / cL2NormSq w
    have hquad : 0 ≤ ∑ x : V, Complex.normSq (u x - (t : ℂ) * w x) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hexpand :
        ∑ x : V, Complex.normSq (u x - (t : ℂ) * w x) =
          cL2NormSq u - 2 * t * (star w ⬝ᵥ u).re + t ^ 2 * cL2NormSq w := by
      simp_rw [complex_normSq_sub_real_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hre : ∑ x : V, (star (w x) * u x).re = (star w ⬝ᵥ u).re := by
        simp [dotProduct]
      rw [hre]
      rfl
    rw [hexpand] at hquad
    have hmul : 0 ≤ cL2NormSq w * (cL2NormSq u - 2 * t * (star w ⬝ᵥ u).re + t ^ 2 * cL2NormSq w) :=
      mul_nonneg hwpos.le hquad
    have hsimp :
        cL2NormSq w * (cL2NormSq u - 2 * t * (star w ⬝ᵥ u).re + t ^ 2 * cL2NormSq w) =
          cL2NormSq w * cL2NormSq u - ((star w ⬝ᵥ u).re) ^ 2 := by
      dsimp only [t]
      field_simp [hwpos.ne']
      ring
    linarith

lemma ofReal_matrix_mul {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

lemma ofReal_matrix_add {V : Type*} (A B : Matrix V V ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j
  simp

lemma ofReal_matrix_smul {V : Type*} (c : ℝ) (A : Matrix V V ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
  ext i j
  simp

lemma ofReal_matrix_one {V : Type*} [DecidableEq V] :
    (1 : Matrix V V ℝ).map Complex.ofReal = (1 : Matrix V V ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma ofReal_matrix_diagonal {V : Type*} [DecidableEq V] (d : V → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun x => (d x : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-! ## Section 2: Abstract Finite-Graph Scalar Laplacian & Combes–Thomas Engine -/

section GraphCombesThomas

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Single-edge rank-1 Laplacian contribution `(e_a - e_b)(e_a - e_b)^T`. -/
def edgeContrib (a b x y : V) : ℝ :=
  ((if a = x then (1 : ℝ) else 0) - (if b = x then 1 else 0)) *
  ((if a = y then (1 : ℝ) else 0) - (if b = y then 1 else 0))

/-- Discrete scalar graph Laplacian matrix `Δ = ∑_e (e_{src e} - e_{dst e})(e_{src e} - e_{dst e})^T`. -/
def graphLaplacian (src dst : ι → V) : Matrix V V ℝ :=
  fun x y => ∑ e : ι, edgeContrib (src e) (dst e) x y

/-- Massive discrete scalar Laplacian `H_m = Δ + m² I`. -/
def massiveLaplacian (src dst : ι → V) (m : ℝ) : Matrix V V ℝ :=
  graphLaplacian src dst + (m ^ 2) • (1 : Matrix V V ℝ)

/-- Massive lattice Green function matrix `G_m = (Δ + m² I)⁻¹`. -/
def greenMatrix (src dst : ι → V) (m : ℝ) : Matrix V V ℝ :=
  (massiveLaplacian src dst m)⁻¹

/-- Total incidence degree of vertex `x` in the edge family `(src, dst)`. -/
def vertexDegree (src dst : ι → V) (x : V) : ℕ :=
  (Finset.univ.filter fun e : ι => src e = x).card +
  (Finset.univ.filter fun e : ι => dst e = x).card

/-- Diagonal exponential weight matrix `W_φ = diag(exp(φ(x)))`. -/
def expWeightMatrix (φ : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun x => Real.exp (φ x))

/-- Inverse diagonal exponential weight matrix `W_φ⁻¹ = diag(exp(-φ(x)))`. -/
def expWeightInvMatrix (φ : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun x => Real.exp (-φ x))

/-- Combes–Thomas conjugated massive operator `W_φ (Δ + m² I) W_φ⁻¹`. -/
def conjugatedMassiveLaplacian (src dst : ι → V) (m : ℝ) (φ : V → ℝ) : Matrix V V ℝ :=
  expWeightMatrix φ * massiveLaplacian src dst m * expWeightInvMatrix φ

omit [Fintype V] in
lemma graphLaplacian_isSymm (src dst : ι → V) : (graphLaplacian src dst).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, graphLaplacian, edgeContrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

omit [Fintype V] in
lemma graphLaplacian_isHermitian (src dst : ι → V) : (graphLaplacian src dst).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact graphLaplacian_isSymm src dst

omit [Fintype V] in
lemma massiveLaplacian_isSymm (src dst : ι → V) (m : ℝ) :
    (massiveLaplacian src dst m).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, massiveLaplacian, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hL : graphLaplacian src dst y x = graphLaplacian src dst x y :=
    congrFun (congrFun (graphLaplacian_isSymm src dst) x) y
  rw [hL]
  by_cases h : y = x
  · subst h; simp
  · have h' : x ≠ y := Ne.symm h
    simp [h, h']

omit [Fintype V] in
lemma massiveLaplacian_isHermitian (src dst : ι → V) (m : ℝ) :
    (massiveLaplacian src dst m).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact massiveLaplacian_isSymm src dst m

lemma graphLaplacian_mulVec_apply (src dst : ι → V) (v : V → ℝ) (x : V) :
    (graphLaplacian src dst *ᵥ v) x =
      ∑ e : ι, ((if src e = x then v x - v (dst e) else 0) +
                (if dst e = x then v x - v (src e) else 0)) := by
  simp only [Matrix.mulVec, dotProduct, graphLaplacian, edgeContrib]
  trans ∑ y : V, ∑ e : ι,
      (((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0)) *
       ((if src e = y then 1 else 0) - (if dst e = y then 1 else 0))) * v y
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hinner :
      ∑ y : V, (((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0)) *
        ((if src e = y then 1 else 0) - (if dst e = y then 1 else 0))) * v y =
      ((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0)) *
        (v (src e) - v (dst e)) := by
    have hmul :
        ∀ y : V,
          (((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0)) *
            ((if src e = y then 1 else 0) - (if dst e = y then 1 else 0))) * v y =
          ((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0)) *
            ((if src e = y then v y else 0) - (if dst e = y then v y else 0)) := by
      intro y
      split_ifs <;> ring
    simp_rw [hmul, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  rw [hinner]
  by_cases h1 : src e = x <;> by_cases h2 : dst e = x
  · rw [h1, h2]; simp
  · rw [h1]; simp [h2]
  · rw [h2]; simp [h1]
  · simp [h1, h2]

lemma graphLaplacian_mulVec_const (src dst : ι → V) (c : ℝ) :
    graphLaplacian src dst *ᵥ (fun _ => c) = 0 := by
  funext x
  rw [graphLaplacian_mulVec_apply]
  simp

lemma graphLaplacian_bilinear_real (src dst : ι → V) (u v : V → ℝ) :
    dotProduct u (graphLaplacian src dst *ᵥ v) =
      ∑ e : ι, (u (src e) - u (dst e)) * (v (src e) - v (dst e)) := by
  simp only [dotProduct, Matrix.mulVec, graphLaplacian, edgeContrib]
  trans ∑ x : V, ∑ y : V, ∑ e : ι,
      u x * (((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0)) *
             ((if src e = y then 1 else 0) - (if dst e = y then 1 else 0)) * v y)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ e : ι, ∑ x : V, ∑ y : V,
      (u x * ((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0))) *
      (((if src e = y then 1 else 0) - (if dst e = y then 1 else 0)) * v y)
  · rw [Finset.sum_comm]
    trans ∑ x : V, ∑ e : ι, ∑ y : V,
        (u x * ((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0))) *
        (((if src e = y then 1 else 0) - (if dst e = y then 1 else 0)) * v y)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    · rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hy :
      ∀ x : V,
        ∑ y : V,
          (u x * ((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0))) *
          (((if src e = y then 1 else 0) - (if dst e = y then 1 else 0)) * v y) =
        (u x * ((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0))) *
          (v (src e) - v (dst e)) := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    have hsplit :
        ∀ y : V, (((if src e = y then (1 : ℝ) else 0) - (if dst e = y then 1 else 0)) * v y) =
          (if src e = y then v y else 0) - (if dst e = y then v y else 0) := by
      intro y; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    simp
  simp_rw [hy, ← Finset.sum_mul]
  congr 1
  have hx :
      ∀ x : V, (u x * ((if src e = x then (1 : ℝ) else 0) - (if dst e = x then 1 else 0))) =
        (if src e = x then u x else 0) - (if dst e = x then u x else 0) := by
    intro x; split_ifs <;> ring
  simp_rw [hx, Finset.sum_sub_distrib]
  simp

lemma graphLaplacian_quad_nonneg (src dst : ι → V) (v : V → ℝ) :
    0 ≤ dotProduct v (graphLaplacian src dst *ᵥ v) := by
  rw [graphLaplacian_bilinear_real]
  exact Finset.sum_nonneg fun e _ => mul_self_nonneg _

lemma graphLaplacian_bilinear_complex (src dst : ι → V) (u v : V → ℂ) :
    star u ⬝ᵥ ((graphLaplacian src dst).map Complex.ofReal *ᵥ v) =
      ∑ e : ι, star (u (src e) - u (dst e)) * (v (src e) - v (dst e)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, graphLaplacian, edgeContrib]
  trans ∑ x : V, ∑ y : V, ∑ e : ι,
      star (u x) * ((((if src e = x then (1 : ℂ) else 0) - (if dst e = x then 1 else 0)) *
                     ((if src e = y then 1 else 0) - (if dst e = y then 1 else 0))) * v y)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero, Pi.star_apply]
  trans ∑ e : ι, ∑ x : V, ∑ y : V,
      (star (u x) * ((if src e = x then (1 : ℂ) else 0) - (if dst e = x then 1 else 0))) *
      (((if src e = y then 1 else 0) - (if dst e = y then 1 else 0)) * v y)
  · trans ∑ x : V, ∑ e : ι, ∑ y : V,
        (star (u x) * ((if src e = x then (1 : ℂ) else 0) - (if dst e = x then 1 else 0))) *
        (((if src e = y then 1 else 0) - (if dst e = y then 1 else 0)) * v y)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    · rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hy :
      ∀ x : V,
        ∑ y : V,
          (star (u x) * ((if src e = x then (1 : ℂ) else 0) - (if dst e = x then 1 else 0))) *
          (((if src e = y then 1 else 0) - (if dst e = y then 1 else 0)) * v y) =
        (star (u x) * ((if src e = x then (1 : ℂ) else 0) - (if dst e = x then 1 else 0))) *
          (v (src e) - v (dst e)) := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    have hsplit :
        ∀ y : V, (((if src e = y then (1 : ℂ) else 0) - (if dst e = y then 1 else 0)) * v y) =
          (if src e = y then v y else 0) - (if dst e = y then v y else 0) := by
      intro y; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    simp
  simp_rw [hy, ← Finset.sum_mul]
  congr 1
  rw [star_sub]
  have hx :
      ∀ x : V, (star (u x) * ((if src e = x then (1 : ℂ) else 0) - (if dst e = x then 1 else 0))) =
        (if src e = x then star (u x) else 0) - (if dst e = x then star (u x) else 0) := by
    intro x; split_ifs <;> ring
  simp_rw [hx, Finset.sum_sub_distrib]
  simp

lemma massiveLaplacian_coercive_real (src dst : ι → V) {m : ℝ} (v : V → ℝ) :
    m ^ 2 * l2NormSq v ≤ dotProduct v (massiveLaplacian src dst m *ᵥ v) := by
  have h1 :
      dotProduct v (massiveLaplacian src dst m *ᵥ v) =
        dotProduct v (graphLaplacian src dst *ᵥ v) + m ^ 2 * l2NormSq v := by
    rw [massiveLaplacian, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    simp only [dotProduct, l2NormSq]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  linarith [graphLaplacian_quad_nonneg src dst v]

lemma massiveLaplacian_coercive_complex (src dst : ι → V) (m : ℝ) (v : V → ℂ) :
    m ^ 2 * cL2NormSq v ≤
      (star v ⬝ᵥ ((massiveLaplacian src dst m).map Complex.ofReal *ᵥ v)).re := by
  have hmap :
      (massiveLaplacian src dst m).map Complex.ofReal =
        (graphLaplacian src dst).map Complex.ofReal + ((m ^ 2 : ℝ) : ℂ) • (1 : Matrix V V ℂ) := by
    rw [massiveLaplacian, ofReal_matrix_add, ofReal_matrix_smul, ofReal_matrix_one]
  rw [hmap, Matrix.add_mulVec, dotProduct_add, Complex.add_re, graphLaplacian_bilinear_complex]
  have hlap : 0 ≤ (∑ e : ι, star (v (src e) - v (dst e)) * (v (src e) - v (dst e))).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun e _ => ?_
    have hns : (star (v (src e) - v (dst e)) * (v (src e) - v (dst e))).re =
        Complex.normSq (v (src e) - v (dst e)) := by
      simp [Complex.normSq_apply]
      ring
    rw [hns]
    exact Complex.normSq_nonneg _
  have hmass :
      (star v ⬝ᵥ ((((m ^ 2 : ℝ) : ℂ) • (1 : Matrix V V ℂ)) *ᵥ v)).re = m ^ 2 * cL2NormSq v := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      dotProduct, Complex.re_sum, cL2NormSq, Pi.star_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.normSq_apply]
  linarith

lemma massiveLaplacian_posDef (src dst : ι → V) {m : ℝ} (hm : 0 < m) :
    (massiveLaplacian src dst m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (massiveLaplacian_isHermitian src dst m) ?_
  intro v hv
  have hpos : 0 < m ^ 2 * l2NormSq v := mul_pos (sq_pos_of_pos hm) (l2NormSq_pos_of_ne_zero hv)
  simpa only [star_trivial] using lt_of_lt_of_le hpos (massiveLaplacian_coercive_real src dst v)

lemma massiveLaplacian_det_isUnit (src dst : ι → V) {m : ℝ} (hm : 0 < m) :
    IsUnit (massiveLaplacian src dst m).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (massiveLaplacian_posDef src dst hm).isUnit

lemma massiveLaplacian_mul_greenMatrix (src dst : ι → V) {m : ℝ} (hm : 0 < m) :
    massiveLaplacian src dst m * greenMatrix src dst m = 1 :=
  Matrix.mul_nonsing_inv _ (massiveLaplacian_det_isUnit src dst hm)

lemma greenMatrix_mul_massiveLaplacian (src dst : ι → V) {m : ℝ} (hm : 0 < m) :
    greenMatrix src dst m * massiveLaplacian src dst m = 1 :=
  Matrix.nonsing_inv_mul _ (massiveLaplacian_det_isUnit src dst hm)

lemma greenMatrix_posDef (src dst : ι → V) {m : ℝ} (hm : 0 < m) :
    (greenMatrix src dst m).PosDef :=
  (massiveLaplacian_posDef src dst hm).inv

/-- General real `ℓ²` operator-norm bound from a real coercivity estimate `c ‖w‖₂² ≤ ⟨w, A w⟩`. -/
lemma inv_l2Norm_le_of_coercive_real {A K : Matrix V V ℝ} {c : ℝ}
    (hc : 0 < c) (hAK : A * K = 1)
    (hcoerc : ∀ w : V → ℝ, c * l2NormSq w ≤ dotProduct w (A *ᵥ w)) (u : V → ℝ) :
    l2Norm (K *ᵥ u) ≤ c⁻¹ * l2Norm u := by
  set w : V → ℝ := K *ᵥ u
  have hAw : A *ᵥ w = u := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hAK, Matrix.one_mulVec]
  have h1 : c * l2NormSq w ≤ dotProduct w u := by
    have := hcoerc w
    rwa [hAw] at this
  have h2 : c ^ 2 * (l2NormSq w) ^ 2 ≤ l2NormSq w * l2NormSq u := by
    have hnonneg : 0 ≤ c * l2NormSq w := mul_nonneg hc.le (l2NormSq_nonneg w)
    have hsq : (c * l2NormSq w) ^ 2 ≤ (dotProduct w u) ^ 2 := by nlinarith
    calc
      c ^ 2 * (l2NormSq w) ^ 2 = (c * l2NormSq w) ^ 2 := by ring
      _ ≤ (dotProduct w u) ^ 2 := hsq
      _ ≤ l2NormSq w * l2NormSq u := real_cauchy_schwarz_sq w u
  have hsq_bound : l2NormSq w ≤ (c⁻¹) ^ 2 * l2NormSq u := by
    by_cases hw0 : l2NormSq w = 0
    · rw [hw0]
      exact mul_nonneg (sq_nonneg _) (l2NormSq_nonneg u)
    · have hwpos : 0 < l2NormSq w := lt_of_le_of_ne (l2NormSq_nonneg w) (Ne.symm hw0)
      have hcancel : c ^ 2 * l2NormSq w ≤ l2NormSq u := by
        nlinarith
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have := mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr hc2.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc2.ne', one_mul, ← inv_pow] at this
      exact this
  calc
    l2Norm w = Real.sqrt (l2NormSq w) := rfl
    _ ≤ Real.sqrt ((c⁻¹) ^ 2 * l2NormSq u) := Real.sqrt_le_sqrt hsq_bound
    _ = Real.sqrt ((c⁻¹) ^ 2) * Real.sqrt (l2NormSq u) := Real.sqrt_mul (sq_nonneg _) _
    _ = c⁻¹ * l2Norm u := by rw [Real.sqrt_sq (inv_nonneg.mpr hc.le)]; rfl

/-- General complex `ℓ²` operator-norm bound from `c ‖w‖₂² ≤ Re ⟨w, A w⟩`. -/
lemma inv_cL2Norm_le_of_coercive_complex {A K : Matrix V V ℝ} {c : ℝ}
    (hc : 0 < c) (hAK : A * K = 1)
    (hcoerc : ∀ w : V → ℂ, c * cL2NormSq w ≤ (star w ⬝ᵥ (A.map Complex.ofReal *ᵥ w)).re)
    (u : V → ℂ) :
    cL2Norm (K.map Complex.ofReal *ᵥ u) ≤ c⁻¹ * cL2Norm u := by
  set w : V → ℂ := K.map Complex.ofReal *ᵥ u
  have hAK_c : A.map Complex.ofReal * K.map Complex.ofReal = 1 := by
    rw [← ofReal_matrix_mul, hAK, ofReal_matrix_one]
  have hAw : A.map Complex.ofReal *ᵥ w = u := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hAK_c, Matrix.one_mulVec]
  have h1 : c * cL2NormSq w ≤ (star w ⬝ᵥ u).re := by
    have := hcoerc w
    rwa [hAw] at this
  have h2 : c ^ 2 * (cL2NormSq w) ^ 2 ≤ cL2NormSq w * cL2NormSq u := by
    have hnonneg : 0 ≤ c * cL2NormSq w := mul_nonneg hc.le (cL2NormSq_nonneg w)
    have hsq : (c * cL2NormSq w) ^ 2 ≤ ((star w ⬝ᵥ u).re) ^ 2 := by nlinarith
    calc
      c ^ 2 * (cL2NormSq w) ^ 2 = (c * cL2NormSq w) ^ 2 := by ring
      _ ≤ ((star w ⬝ᵥ u).re) ^ 2 := hsq
      _ ≤ cL2NormSq w * cL2NormSq u := complex_cauchy_schwarz_re_sq w u
  have hsq_bound : cL2NormSq w ≤ (c⁻¹) ^ 2 * cL2NormSq u := by
    by_cases hw0 : cL2NormSq w = 0
    · rw [hw0]
      exact mul_nonneg (sq_nonneg _) (cL2NormSq_nonneg u)
    · have hwpos : 0 < cL2NormSq w := lt_of_le_of_ne (cL2NormSq_nonneg w) (Ne.symm hw0)
      have hcancel : c ^ 2 * cL2NormSq w ≤ cL2NormSq u := by nlinarith
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have := mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr hc2.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc2.ne', one_mul, ← inv_pow] at this
      exact this
  calc
    cL2Norm w = Real.sqrt (cL2NormSq w) := rfl
    _ ≤ Real.sqrt ((c⁻¹) ^ 2 * cL2NormSq u) := Real.sqrt_le_sqrt hsq_bound
    _ = Real.sqrt ((c⁻¹) ^ 2) * Real.sqrt (cL2NormSq u) := Real.sqrt_mul (sq_nonneg _) _
    _ = c⁻¹ * cL2Norm u := by rw [Real.sqrt_sq (inv_nonneg.mpr hc.le)]; rfl

/-- Pointwise matrix-entry bound `|K x y| ≤ c⁻¹` from real `ℓ²` operator-norm bound `≤ c⁻¹`. -/
lemma entry_abs_le_of_l2Norm_bound {K : Matrix V V ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hnorm : ∀ u : V → ℝ, l2Norm (K *ᵥ u) ≤ C * l2Norm u) (x y : V) :
    |K x y| ≤ C := by
  set e : V → ℝ := Pi.single y (1 : ℝ)
  have he_sq : l2NormSq e = 1 := by
    simp [l2NormSq, e, Pi.single_apply]
  have he_norm : l2Norm e = 1 := by
    simp [l2Norm, he_sq]
  have hKe : (K *ᵥ e) x = K x y := by
    simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  have hle_sum : (K x y) ^ 2 ≤ l2NormSq (K *ᵥ e) := by
    rw [← hKe]
    exact Finset.single_le_sum (fun z _ => sq_nonneg ((K *ᵥ e) z)) (Finset.mem_univ x)
  have hnorm_e : l2Norm (K *ᵥ e) ≤ C := by
    simpa [he_norm] using hnorm e
  have hle_sqrt : |K x y| ≤ l2Norm (K *ᵥ e) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle_sum
  exact le_trans hle_sqrt hnorm_e

lemma greenMatrix_l2Norm_le (src dst : ι → V) {m : ℝ} (hm : 0 < m) (v : V → ℝ) :
    l2Norm (greenMatrix src dst m *ᵥ v) ≤ m⁻¹ ^ 2 * l2Norm v := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have h := inv_l2Norm_le_of_coercive_real hm2 (massiveLaplacian_mul_greenMatrix src dst hm)
    (massiveLaplacian_coercive_real src dst) v
  simpa [inv_pow] using h

lemma greenMatrix_cL2Norm_le (src dst : ι → V) {m : ℝ} (hm : 0 < m) (v : V → ℂ) :
    cL2Norm ((greenMatrix src dst m).map Complex.ofReal *ᵥ v) ≤ m⁻¹ ^ 2 * cL2Norm v := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have h := inv_cL2Norm_le_of_coercive_complex hm2 (massiveLaplacian_mul_greenMatrix src dst hm)
    (massiveLaplacian_coercive_complex src dst m) v
  simpa [inv_pow] using h

/-- Discrete maximum principle: `0 ≤ G_m(x, y)` for every pair of vertices `x, y`. -/
lemma greenMatrix_nonneg (src dst : ι → V) {m : ℝ} (hm : 0 < m) (x y : V) :
    0 ≤ greenMatrix src dst m x y := by
  set u : V → ℝ := greenMatrix src dst m *ᵥ Pi.single y (1 : ℝ)
  have hu_apply : ∀ z : V, u z = greenMatrix src dst m z y := by
    intro z
    simp [u]
  have hHu : massiveLaplacian src dst m *ᵥ u = Pi.single y (1 : ℝ) := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, massiveLaplacian_mul_greenMatrix src dst hm, Matrix.one_mulVec]
  have hne : (Finset.univ : Finset V).Nonempty := ⟨y, Finset.mem_univ y⟩
  obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_min_image Finset.univ u hne
  have hlap_le : (graphLaplacian src dst *ᵥ u) x₀ ≤ 0 := by
    rw [graphLaplacian_mulVec_apply]
    refine Finset.sum_nonpos fun e _ => ?_
    have h1 : (if src e = x₀ then u x₀ - u (dst e) else 0) ≤ 0 := by
      split_ifs
      · linarith [hx₀_min (dst e) (Finset.mem_univ _)]
      · exact le_rfl
    have h2 : (if dst e = x₀ then u x₀ - u (src e) else 0) ≤ 0 := by
      split_ifs
      · linarith [hx₀_min (src e) (Finset.mem_univ _)]
      · exact le_rfl
    linarith
  have hHu_nonneg : 0 ≤ (massiveLaplacian src dst m *ᵥ u) x₀ := by
    rw [hHu, Pi.single_apply]
    split_ifs <;> norm_num
  have hdecomp :
      (massiveLaplacian src dst m *ᵥ u) x₀ =
        (graphLaplacian src dst *ᵥ u) x₀ + m ^ 2 * u x₀ := by
    simp [massiveLaplacian, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hux₀ : 0 ≤ u x₀ := by
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    nlinarith
  have hux : 0 ≤ u x := le_trans hux₀ (hx₀_min x (Finset.mem_univ x))
  rwa [hu_apply x] at hux

/-- Exact Green function row sum `∑ y, G_m(x, y) = 1 / m²`. -/
lemma greenMatrix_row_sum (src dst : ι → V) {m : ℝ} (hm : 0 < m) (x : V) :
    ∑ y : V, greenMatrix src dst m x y = 1 / m ^ 2 := by
  have hm2 : m ^ 2 ≠ 0 := (sq_pos_of_pos hm).ne'
  have hHconst : massiveLaplacian src dst m *ᵥ (fun _ : V => (1 / m ^ 2 : ℝ)) = fun _ => 1 := by
    funext z
    simp only [massiveLaplacian, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [graphLaplacian_mulVec_const]
    simp [hm2]
  have hGconst : greenMatrix src dst m *ᵥ (fun _ : V => (1 : ℝ)) = fun _ => 1 / m ^ 2 := by
    calc
      greenMatrix src dst m *ᵥ (fun _ : V => (1 : ℝ))
          = greenMatrix src dst m *ᵥ (massiveLaplacian src dst m *ᵥ (fun _ => 1 / m ^ 2)) := by
              rw [hHconst]
      _ = (greenMatrix src dst m * massiveLaplacian src dst m) *ᵥ (fun _ => 1 / m ^ 2) := by
              rw [Matrix.mulVec_mulVec]
      _ = fun _ => 1 / m ^ 2 := by
              rw [greenMatrix_mul_massiveLaplacian src dst hm, Matrix.one_mulVec]
  have hx := congrFun hGconst x
  simpa [Matrix.mulVec, dotProduct] using hx

/-- Double-counting identity relating edge-endpoint sums to vertex degrees. -/
lemma sum_edges_endpoints (src dst : ι → V) (f : V → ℝ) :
    ∑ e : ι, (f (src e) + f (dst e)) = ∑ x : V, (vertexDegree src dst x : ℝ) * f x := by
  rw [Finset.sum_add_distrib]
  have hsrc : ∑ e : ι, f (src e) =
      ∑ x : V, ((Finset.univ.filter fun e : ι => src e = x).card : ℝ) * f x := by
    have h1 : ∑ e : ι, f (src e) =
        ∑ x : V, ∑ e ∈ Finset.univ.filter (fun e : ι => src e = x), f (src e) := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset V)) (g := src) (fun _ _ => Finset.mem_univ _)
        (f := fun e => f (src e))).symm
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : ∑ e ∈ Finset.univ.filter (fun e : ι => src e = x), f (src e) =
        ∑ _e ∈ Finset.univ.filter (fun e : ι => src e = x), f x := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hdst : ∑ e : ι, f (dst e) =
      ∑ x : V, ((Finset.univ.filter fun e : ι => dst e = x).card : ℝ) * f x := by
    have h1 : ∑ e : ι, f (dst e) =
        ∑ x : V, ∑ e ∈ Finset.univ.filter (fun e : ι => dst e = x), f (dst e) := by
      simpa using (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset V)) (g := dst) (fun _ _ => Finset.mem_univ _)
        (f := fun e => f (dst e))).symm
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : ∑ e ∈ Finset.univ.filter (fun e : ι => dst e = x), f (dst e) =
        ∑ _e ∈ Finset.univ.filter (fun e : ι => dst e = x), f x := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsrc, hdst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [vertexDegree, Nat.cast_add]
  ring

lemma expWeightMatrix_mul_inv (φ : V → ℝ) :
    expWeightMatrix φ * expWeightInvMatrix φ = 1 := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [expWeightMatrix, expWeightInvMatrix, ← Real.exp_add]
  · simp [expWeightMatrix, expWeightInvMatrix, h]

lemma expWeightInvMatrix_mul (φ : V → ℝ) :
    expWeightInvMatrix φ * expWeightMatrix φ = 1 := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [expWeightMatrix, expWeightInvMatrix, ← Real.exp_add]
  · simp [expWeightMatrix, expWeightInvMatrix, h]

lemma conjugatedMassiveLaplacian_mul_conjugatedGreen (src dst : ι → V) {m : ℝ} (hm : 0 < m)
    (φ : V → ℝ) :
    conjugatedMassiveLaplacian src dst m φ *
      (expWeightMatrix φ * greenMatrix src dst m * expWeightInvMatrix φ) = 1 := by
  dsimp only [conjugatedMassiveLaplacian]
  calc
    (expWeightMatrix φ * massiveLaplacian src dst m * expWeightInvMatrix φ) *
        (expWeightMatrix φ * greenMatrix src dst m * expWeightInvMatrix φ)
        = expWeightMatrix φ * massiveLaplacian src dst m *
          (expWeightInvMatrix φ * expWeightMatrix φ) * greenMatrix src dst m *
          expWeightInvMatrix φ := by simp [Matrix.mul_assoc]
    _ = expWeightMatrix φ * (massiveLaplacian src dst m * greenMatrix src dst m) *
          expWeightInvMatrix φ := by
          rw [expWeightInvMatrix_mul, Matrix.mul_one]
          simp [Matrix.mul_assoc]
    _ = 1 := by
          rw [massiveLaplacian_mul_greenMatrix src dst hm, Matrix.mul_one, expWeightMatrix_mul_inv]

/-- Single-edge Combes–Thomas identity & lower bound over `ℂ`:
    `Re((e^{a} ū - e^{b} z̄)(e^{-a} u - e^{-b} z)) = ‖u‖² + ‖z‖² - 2 cosh(a - b) Re(ū z)
     ≥ -(cosh(a - b) - 1) (‖u‖² + ‖z‖²)`. -/
lemma combesThomas_edge_re_lower (a b : ℝ) (u z : ℂ) :
    -(Real.cosh (a - b) - 1) * (Complex.normSq u + Complex.normSq z) ≤
      (star ((Real.exp a : ℂ) * u - (Real.exp b : ℂ) * z) *
        ((Real.exp (-a) : ℂ) * u - (Real.exp (-b) : ℂ) * z)).re := by
  have hexpand :
      (star ((Real.exp a : ℂ) * u - (Real.exp b : ℂ) * z) *
        ((Real.exp (-a) : ℂ) * u - (Real.exp (-b) : ℂ) * z)).re =
      Complex.normSq u + Complex.normSq z -
        2 * Real.cosh (a - b) * (u.re * z.re + u.im * z.im) := by
    have h1 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp a * Real.exp (-b) + Real.exp b * Real.exp (-a) = 2 * Real.cosh (a - b) := by
      rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
      have hab : b + -a = -(a - b) := by ring
      have hab' : a + -b = a - b := by ring
      rw [hab, hab']
      ring
    simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    calc
      (u.re * Real.exp a - -u.im * 0 - (z.re * Real.exp b - -z.im * 0)) *
            (Real.exp (-a) * u.re - 0 * u.im - (Real.exp (-b) * z.re - 0 * z.im)) -
          (u.re * 0 + -u.im * Real.exp a - (z.re * 0 + -z.im * Real.exp b)) *
            (Real.exp (-a) * u.im + 0 * u.re - (Real.exp (-b) * z.im + 0 * z.re))
          = (Real.exp a * Real.exp (-a)) * (u.re * u.re + u.im * u.im) +
            (Real.exp b * Real.exp (-b)) * (z.re * z.re + z.im * z.im) -
            (Real.exp a * Real.exp (-b) + Real.exp b * Real.exp (-a)) *
              (u.re * z.re + u.im * z.im) := by ring
      _ = u.re * u.re + u.im * u.im + (z.re * z.re + z.im * z.im) -
            2 * Real.cosh (a - b) * (u.re * z.re + u.im * z.im) := by
          rw [h1, h2, h3]
          ring
  rw [hexpand]
  have hcs : 2 * (u.re * z.re + u.im * z.im) ≤ Complex.normSq u + Complex.normSq z := by
    simp only [Complex.normSq_apply]
    nlinarith [sq_nonneg (u.re - z.re), sq_nonneg (u.im - z.im)]
  have hcosh : 0 ≤ Real.cosh (a - b) := (Real.cosh_pos _).le
  nlinarith

/-- **Abstract Complex Combes–Thomas Coercivity Theorem**:
    On any finite graph of max vertex degree `≤ D`, for any real exponent `φ : V → ℝ` with
    edge oscillation `|φ(src e) - φ(dst e)| ≤ |α|`,
    `Re ⟨v, W_φ (Δ + m² I) W_φ⁻¹ v⟩ ≥ (m² - D (cosh α - 1)) ‖v‖₂²`. -/
theorem combesThomas_conjugated_coercive_complex (src dst : ι → V) (m α : ℝ) (D : ℕ)
    (φ : V → ℝ)
    (hdeg : ∀ x : V, vertexDegree src dst x ≤ D)
    (hlip : ∀ e : ι, |φ (src e) - φ (dst e)| ≤ |α|)
    (v : V → ℂ) :
    (m ^ 2 - (D : ℝ) * (Real.cosh α - 1)) * cL2NormSq v ≤
      (star v ⬝ᵥ ((conjugatedMassiveLaplacian src dst m φ).map Complex.ofReal *ᵥ v)).re := by
  have hdecomp :
      conjugatedMassiveLaplacian src dst m φ =
        expWeightMatrix φ * graphLaplacian src dst * expWeightInvMatrix φ +
          (m ^ 2) • (1 : Matrix V V ℝ) := by
    dsimp only [conjugatedMassiveLaplacian, massiveLaplacian]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      expWeightMatrix_mul_inv]
  rw [hdecomp, ofReal_matrix_add, ofReal_matrix_smul, ofReal_matrix_one, Matrix.add_mulVec,
    dotProduct_add, Complex.add_re]
  have hmass :
      (star v ⬝ᵥ ((((m ^ 2 : ℝ) : ℂ) • (1 : Matrix V V ℂ)) *ᵥ v)).re = m ^ 2 * cL2NormSq v := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      dotProduct, Complex.re_sum, cL2NormSq, Pi.star_apply]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.normSq_apply]
  set wPos : V → ℂ := fun x => (Real.exp (φ x) : ℂ) * v x
  set wNeg : V → ℂ := fun x => (Real.exp (-φ x) : ℂ) * v x
  have hconj :
      star v ⬝ᵥ ((expWeightMatrix φ * graphLaplacian src dst * expWeightInvMatrix φ).map
          Complex.ofReal *ᵥ v) =
        star wPos ⬝ᵥ ((graphLaplacian src dst).map Complex.ofReal *ᵥ wNeg) := by
    rw [ofReal_matrix_mul, ofReal_matrix_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hNeg : (expWeightInvMatrix φ).map Complex.ofReal *ᵥ v = wNeg := by
      funext x
      simp [expWeightInvMatrix, Matrix.mulVec_diagonal, wNeg]
    rw [hNeg]
    set z : V → ℂ := (graphLaplacian src dst).map Complex.ofReal *ᵥ wNeg
    have hPos : (expWeightMatrix φ).map Complex.ofReal *ᵥ z =
        fun x => (Real.exp (φ x) : ℂ) * z x := by
      funext x
      simp [expWeightMatrix, Matrix.mulVec_diagonal]
    rw [hPos]
    simp only [dotProduct, wPos, Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hmass, hconj, graphLaplacian_bilinear_complex, Complex.re_sum]
  have hedge_sum :
      -((D : ℝ) * (Real.cosh α - 1)) * cL2NormSq v ≤
        ∑ e : ι, (star (wPos (src e) - wPos (dst e)) * (wNeg (src e) - wNeg (dst e))).re := by
    have h1 :
        ∑ e : ι, (-(Real.cosh α - 1) *
            (Complex.normSq (v (src e)) + Complex.normSq (v (dst e)))) ≤
          ∑ e : ι, (star (wPos (src e) - wPos (dst e)) * (wNeg (src e) - wNeg (dst e))).re := by
      refine Finset.sum_le_sum fun e _ => ?_
      have hcosh_le : Real.cosh (φ (src e) - φ (dst e)) ≤ Real.cosh α :=
        Real.cosh_le_cosh.mpr (hlip e)
      have hns_nonneg : 0 ≤ Complex.normSq (v (src e)) + Complex.normSq (v (dst e)) :=
        add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
      have hstep1 :
          -(Real.cosh α - 1) * (Complex.normSq (v (src e)) + Complex.normSq (v (dst e))) ≤
            -(Real.cosh (φ (src e) - φ (dst e)) - 1) *
              (Complex.normSq (v (src e)) + Complex.normSq (v (dst e))) := by
        nlinarith
      exact le_trans hstep1
        (combesThomas_edge_re_lower (φ (src e)) (φ (dst e)) (v (src e)) (v (dst e)))
    have h2 :
        ∑ e : ι, (-(Real.cosh α - 1) *
            (Complex.normSq (v (src e)) + Complex.normSq (v (dst e)))) =
          -(Real.cosh α - 1) * ∑ x : V, (vertexDegree src dst x : ℝ) * Complex.normSq (v x) := by
      rw [← Finset.mul_sum, sum_edges_endpoints src dst (fun x => Complex.normSq (v x))]
    have h3 :
        ∑ x : V, (vertexDegree src dst x : ℝ) * Complex.normSq (v x) ≤
          (D : ℝ) * cL2NormSq v := by
      rw [cL2NormSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hd : (vertexDegree src dst x : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdeg x
      exact mul_le_mul_of_nonneg_right hd (Complex.normSq_nonneg _)
    have hcosh_nonneg : 0 ≤ Real.cosh α - 1 := sub_nonneg.mpr (Real.one_le_cosh α)
    nlinarith
  linarith

/-- Real specialization of Combes–Thomas conjugated coercivity. -/
lemma combesThomas_conjugated_coercive_real (src dst : ι → V) (m α : ℝ) (D : ℕ)
    (φ : V → ℝ)
    (hdeg : ∀ x : V, vertexDegree src dst x ≤ D)
    (hlip : ∀ e : ι, |φ (src e) - φ (dst e)| ≤ |α|)
    (v : V → ℝ) :
    (m ^ 2 - (D : ℝ) * (Real.cosh α - 1)) * l2NormSq v ≤
      dotProduct v (conjugatedMassiveLaplacian src dst m φ *ᵥ v) := by
  set vc : V → ℂ := fun x => (v x : ℂ)
  have h := combesThomas_conjugated_coercive_complex src dst m α D φ hdeg hlip vc
  have hnorm : cL2NormSq vc = l2NormSq v := by
    simp only [cL2NormSq, l2NormSq, vc]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Complex.normSq_apply]
    ring
  have hquad :
      (star vc ⬝ᵥ ((conjugatedMassiveLaplacian src dst m φ).map Complex.ofReal *ᵥ vc)).re =
        dotProduct v (conjugatedMassiveLaplacian src dst m φ *ᵥ v) := by
    have hmul :
        (conjugatedMassiveLaplacian src dst m φ).map Complex.ofReal *ᵥ vc =
          fun x => ((conjugatedMassiveLaplacian src dst m φ *ᵥ v) x : ℂ) := by
      funext x
      simp [Matrix.mulVec, dotProduct, vc]
    rw [hmul]
    simp [dotProduct, vc]
  rwa [hnorm, hquad] at h

/-- **Abstract Combes–Thomas Pointwise Green-Function Decay**:
    Whenever `D (cosh α - 1) ≤ m² / 2` and `|φ(src e) - φ(dst e)| ≤ |α|` on all edges,
    `|G_m(x, y)| ≤ (2 / m²) exp(-(φ(x) - φ(y)))`. -/
theorem combesThomas_green_entry_bound (src dst : ι → V) {m α : ℝ} {D : ℕ}
    (hm : 0 < m) (φ : V → ℝ)
    (hdeg : ∀ x : V, vertexDegree src dst x ≤ D)
    (hlip : ∀ e : ι, |φ (src e) - φ (dst e)| ≤ |α|)
    (hcond : (D : ℝ) * (Real.cosh α - 1) ≤ m ^ 2 / 2) (x y : V) :
    |greenMatrix src dst m x y| ≤ (2 / m ^ 2) * Real.exp (-(φ x - φ y)) := by
  set K : Matrix V V ℝ := expWeightMatrix φ * greenMatrix src dst m * expWeightInvMatrix φ
  have hAK : conjugatedMassiveLaplacian src dst m φ * K = 1 :=
    conjugatedMassiveLaplacian_mul_conjugatedGreen src dst hm φ
  have hcoerc : ∀ w : V → ℝ,
      (m ^ 2 / 2) * l2NormSq w ≤ dotProduct w (conjugatedMassiveLaplacian src dst m φ *ᵥ w) := by
    intro w
    have h1 := combesThomas_conjugated_coercive_real src dst m α D φ hdeg hlip w
    have h2 : m ^ 2 / 2 ≤ m ^ 2 - (D : ℝ) * (Real.cosh α - 1) := by linarith
    have h3 : (m ^ 2 / 2) * l2NormSq w ≤ (m ^ 2 - (D : ℝ) * (Real.cosh α - 1)) * l2NormSq w :=
      mul_le_mul_of_nonneg_right h2 (l2NormSq_nonneg w)
    exact le_trans h3 h1
  have hcpos : 0 < m ^ 2 / 2 := by positivity
  have hnorm : ∀ u : V → ℝ, l2Norm (K *ᵥ u) ≤ (m ^ 2 / 2)⁻¹ * l2Norm u :=
    inv_l2Norm_le_of_coercive_real hcpos hAK hcoerc
  have hentry : |K x y| ≤ (m ^ 2 / 2)⁻¹ :=
    entry_abs_le_of_l2Norm_bound (inv_nonneg.mpr hcpos.le) hnorm x y
  have hKxy : K x y = Real.exp (φ x - φ y) * greenMatrix src dst m x y := by
    dsimp only [K, expWeightMatrix, expWeightInvMatrix]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [mul_right_comm, ← Real.exp_add, sub_eq_add_neg]
  rw [hKxy, abs_mul, abs_of_pos (Real.exp_pos _)] at hentry
  have hinv_eq : (m ^ 2 / 2)⁻¹ = 2 / m ^ 2 := by field_simp
  rw [hinv_eq] at hentry
  have hexp_neg : 0 < Real.exp (-(φ x - φ y)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hentry hexp_neg.le
  calc
    |greenMatrix src dst m x y|
        = Real.exp (φ x - φ y) * |greenMatrix src dst m x y| * Real.exp (-(φ x - φ y)) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ (2 / m ^ 2) * Real.exp (-(φ x - φ y)) := hmul

end GraphCombesThomas

/-! ## Section 3: Explicit Rate `α(m) = Real.arsinh (m / 8)` & 1D Geometric Series Bounds -/

/-- Explicit Combes–Thomas exponential decay rate `α(m) = arsinh(m / 8)`. -/
def combesThomasRate (m : ℝ) : ℝ :=
  Real.arsinh (m / 8)

lemma combesThomasRate_pos {m : ℝ} (hm : 0 < m) : 0 < combesThomasRate m := by
  dsimp only [combesThomasRate]
  rw [← Real.sinh_lt_sinh, Real.sinh_zero, Real.sinh_arsinh]
  linarith

lemma combesThomasRate_nonneg {m : ℝ} (hm : 0 < m) : 0 ≤ combesThomasRate m :=
  (combesThomasRate_pos hm).le

lemma cosh_sub_one_le_half_sinh_sq (x : ℝ) :
    Real.cosh x - 1 ≤ (Real.sinh x) ^ 2 / 2 := by
  have h1 : Real.cosh x ^ 2 - 1 = Real.sinh x ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have h2 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  nlinarith

lemma eight_cosh_combesThomasRate_sub_one_le {m : ℝ} (_hm : 0 < m) :
    8 * (Real.cosh (combesThomasRate m) - 1) ≤ m ^ 2 / 2 := by
  have h := cosh_sub_one_le_half_sinh_sq (combesThomasRate m)
  dsimp only [combesThomasRate] at h ⊢
  rw [Real.sinh_arsinh] at h
  have hsq : (m / 8) ^ 2 / 2 = m ^ 2 / 128 := by ring
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  linarith

lemma geom_sum_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k ≤ 1 / (1 - q) := by
  have h1 : (1 - q) * ∑ k ∈ Finset.range n, q ^ k = 1 - q ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  rw [le_div_iff₀ (sub_pos.mpr hq1), mul_comm]
  linarith

/-- Uniform 1D exponential sum bound over any finite subset `s : Finset ℤ`. -/
lemma sum_exp_neg_abs_int_le {γ : ℝ} (hγ : 0 < γ) (s : Finset ℤ) (x₀ : ℤ) :
    ∑ k ∈ s, Real.exp (-γ * (|x₀ - k| : ℝ)) ≤
      (1 + Real.exp (-γ)) / (1 - Real.exp (-γ)) := by
  set q : ℝ := Real.exp (-γ)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  set sGe : Finset ℤ := s.filter (fun k => x₀ ≤ k)
  set sLt : Finset ℤ := s.filter (fun k => ¬ x₀ ≤ k)
  have hsplit :
      ∑ k ∈ s, Real.exp (-γ * (|x₀ - k| : ℝ)) =
        (∑ k ∈ sGe, Real.exp (-γ * (|x₀ - k| : ℝ))) +
        (∑ k ∈ sLt, Real.exp (-γ * (|x₀ - k| : ℝ))) := by
    simpa [sGe, sLt] using
      (Finset.sum_filter_add_sum_filter_not s (fun k => x₀ ≤ k)
        (fun k => Real.exp (-γ * (|x₀ - k| : ℝ)))).symm
  rw [hsplit]
  have hGe_le : ∑ k ∈ sGe, Real.exp (-γ * (|x₀ - k| : ℝ)) ≤ 1 / (1 - q) := by
    set f : ℤ → ℕ := fun k => (k - x₀).toNat
    have hval : ∀ k ∈ sGe, Real.exp (-γ * (|x₀ - k| : ℝ)) = q ^ (f k) := by
      intro k hk
      have hle : x₀ ≤ k := (Finset.mem_filter.mp hk).2
      have habs : (|x₀ - k| : ℝ) = (f k : ℝ) := by
        have h1 : |x₀ - k| = k - x₀ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        have h2 : ((k - x₀).toNat : ℤ) = k - x₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
        exact_mod_cast h1.trans h2.symm
      rw [habs, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl hval]
    have hinj : Set.InjOn f sGe := by
      intro a ha b hb hab
      have ha' : x₀ ≤ a := (Finset.mem_filter.mp ha).2
      have hb' : x₀ ≤ b := (Finset.mem_filter.mp hb).2
      have ha'' : ((a - x₀).toNat : ℤ) = a - x₀ := Int.toNat_of_nonneg (sub_nonneg.mpr ha')
      have hb'' : ((b - x₀).toNat : ℤ) = b - x₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hb')
      have : (f a : ℤ) = (f b : ℤ) := by exact_mod_cast hab
      dsimp only [f] at this
      linarith
    rw [← Finset.sum_image (f := fun n : ℕ => q ^ n) hinj]
    set M : ℕ := (sGe.image f).sup id + 1
    have hsub : sGe.image f ⊆ Finset.range M := by
      intro n hn
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _)
      (geom_sum_range_le hq0 hq1 M)
  have hLt_le : ∑ k ∈ sLt, Real.exp (-γ * (|x₀ - k| : ℝ)) ≤ q / (1 - q) := by
    set g : ℤ → ℕ := fun k => (x₀ - k - 1).toNat
    have hval : ∀ k ∈ sLt, Real.exp (-γ * (|x₀ - k| : ℝ)) = q * q ^ (g k) := by
      intro k hk
      have hlt : k < x₀ := not_le.mp (Finset.mem_filter.mp hk).2
      have habs : (|x₀ - k| : ℝ) = (g k : ℝ) + 1 := by
        have h1 : |x₀ - k| = x₀ - k := abs_of_nonneg (by omega)
        have h2 : ((x₀ - k - 1).toNat : ℤ) = x₀ - k - 1 := Int.toNat_of_nonneg (by omega)
        have h3 : (|x₀ - k| : ℤ) = (g k : ℤ) + 1 := by dsimp only [g]; omega
        exact_mod_cast h3
      rw [habs, ← Real.exp_nat_mul]
      dsimp only [q]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
    have hinj : Set.InjOn g sLt := by
      intro a ha b hb hab
      have ha' : a < x₀ := not_le.mp (Finset.mem_filter.mp ha).2
      have hb' : b < x₀ := not_le.mp (Finset.mem_filter.mp hb).2
      have ha'' : ((x₀ - a - 1).toNat : ℤ) = x₀ - a - 1 := Int.toNat_of_nonneg (by omega)
      have hb'' : ((x₀ - b - 1).toNat : ℤ) = x₀ - b - 1 := Int.toNat_of_nonneg (by omega)
      have : (g a : ℤ) = (g b : ℤ) := by exact_mod_cast hab
      dsimp only [g] at this
      linarith
    rw [← Finset.sum_image (f := fun n : ℕ => q ^ n) hinj]
    set M : ℕ := (sLt.image g).sup id + 1
    have hsub : sLt.image g ⊆ Finset.range M := by
      intro n hn
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    have hsum_le : ∑ n ∈ sLt.image g, q ^ n ≤ 1 / (1 - q) :=
      le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _)
        (geom_sum_range_le hq0 hq1 M)
    calc
      q * ∑ n ∈ sLt.image g, q ^ n ≤ q * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hsum_le hq0
      _ = q / (1 - q) := by ring
  have hsum_eq : 1 / (1 - q) + q / (1 - q) = (1 + q) / (1 - q) := by ring
  linarith

/-! ## Section 4: Finite 4D Boxes `Λ : SymmetricBox` (Including `[-L, L]^4`) -/

/-- Symmetric 4D cube `[-L, L]^4` as a `SymmetricBox` from `YangMillsMassGap.Defs`. -/
def cubeBox (L : ℕ) (hL : 1 ≤ L) : SymmetricBox :=
  ⟨L, L, hL, hL⟩

/-- Subtype of sites inside a finite 4D box `Λ : SymmetricBox`. -/
abbrev BoxSite (Λ : SymmetricBox) := { x : Site // x ∈ Λ.boxSites }

/-- Subtype of oriented nearest-neighbor links inside `Λ : SymmetricBox`. -/
abbrev BoxLink (Λ : SymmetricBox) := { l : Link // l ∈ Λ.boxLinks }

lemma boxLink_site_mem (Λ : SymmetricBox) {l : Link} (hl : l ∈ Λ.boxLinks) :
    l.site ∈ Λ.boxSites := by
  have h1 := (Finset.mem_filter.mp hl).1
  rcases Finset.mem_image.mp h1 with ⟨⟨x, μ⟩, hmem, heq⟩
  have hx : x ∈ Λ.boxSites := (Finset.mem_product.mp hmem).1
  cases heq
  exact hx

lemma boxLink_shiftSite_mem (Λ : SymmetricBox) {l : Link} (hl : l ∈ Λ.boxLinks) :
    shiftSite l.site l.dir ∈ Λ.boxSites :=
  (Finset.mem_filter.mp hl).2

/-- Source vertex `x` of an oriented box link `(x, μ)`. -/
def boxLinkSrc (Λ : SymmetricBox) (e : BoxLink Λ) : BoxSite Λ :=
  ⟨e.1.site, boxLink_site_mem Λ e.2⟩

/-- Target vertex `x + e_μ` of an oriented box link `(x, μ)`. -/
def boxLinkDst (Λ : SymmetricBox) (e : BoxLink Λ) : BoxSite Λ :=
  ⟨shiftSite e.1.site e.1.dir, boxLink_shiftSite_mem Λ e.2⟩

lemma shiftSite_injective_site (μ : Fin 4) : Function.Injective (fun x : Site => shiftSite x μ) := by
  intro x y h
  funext ν
  have hν := congrFun h ν
  simp only [shiftSite] at hν
  linarith

/-- Every site in a 4D `SymmetricBox` has graph degree at most `8`. -/
lemma box_vertexDegree_le_eight (Λ : SymmetricBox) (x : BoxSite Λ) :
    vertexDegree (boxLinkSrc Λ) (boxLinkDst Λ) x ≤ 8 := by
  unfold vertexDegree
  have hsrc : (Finset.univ.filter fun e : BoxLink Λ => boxLinkSrc Λ e = x).card ≤ 4 := by
    have hinj :
        Set.InjOn (fun e : BoxLink Λ => e.1.dir)
          (Finset.univ.filter fun e : BoxLink Λ => boxLinkSrc Λ e = x) := by
      intro e₁ he₁ e₂ he₂ hdir
      have hs₁ : e₁.1.site = x.1 := congrArg Subtype.val (Finset.mem_filter.mp he₁).2
      have hs₂ : e₂.1.site = x.1 := congrArg Subtype.val (Finset.mem_filter.mp he₂).2
      apply Subtype.ext
      cases h1 : e₁.1 with
      | mk s₁ d₁ =>
        cases h2 : e₂.1 with
        | mk s₂ d₂ =>
          simp only [h1, h2] at hs₁ hs₂ hdir
          subst hdir
          rw [hs₁, ← hs₂]
    have hcard := Finset.card_le_card_of_injOn (fun e : BoxLink Λ => e.1.dir)
      (fun _ _ => Finset.mem_univ _) hinj
    simpa using hcard
  have hdst : (Finset.univ.filter fun e : BoxLink Λ => boxLinkDst Λ e = x).card ≤ 4 := by
    have hinj :
        Set.InjOn (fun e : BoxLink Λ => e.1.dir)
          (Finset.univ.filter fun e : BoxLink Λ => boxLinkDst Λ e = x) := by
      intro e₁ he₁ e₂ he₂ hdir
      have hd₁ : shiftSite e₁.1.site e₁.1.dir = x.1 :=
        congrArg Subtype.val (Finset.mem_filter.mp he₁).2
      have hd₂ : shiftSite e₂.1.site e₂.1.dir = x.1 :=
        congrArg Subtype.val (Finset.mem_filter.mp he₂).2
      apply Subtype.ext
      cases h1 : e₁.1 with
      | mk s₁ d₁ =>
        cases h2 : e₂.1 with
        | mk s₂ d₂ =>
          simp only [h1, h2] at hd₁ hd₂ hdir
          subst hdir
          have hs : s₁ = s₂ := shiftSite_injective_site d₁ (hd₁.trans hd₂.symm)
          rw [hs]
    have hcard := Finset.card_le_card_of_injOn (fun e : BoxLink Λ => e.1.dir)
      (fun _ _ => Finset.mem_univ _) hinj
    simpa using hcard
  omega

/-- Discrete 4D scalar Laplacian `Δ_4D` on `Λ.boxSites`. -/
def boxLaplacian (Λ : SymmetricBox) : Matrix (BoxSite Λ) (BoxSite Λ) ℝ :=
  graphLaplacian (boxLinkSrc Λ) (boxLinkDst Λ)

/-- Massive discrete 4D scalar Laplacian `Δ_4D + m² I` on `Λ.boxSites`. -/
def boxMassiveLaplacian (Λ : SymmetricBox) (m : ℝ) : Matrix (BoxSite Λ) (BoxSite Λ) ℝ :=
  massiveLaplacian (boxLinkSrc Λ) (boxLinkDst Λ) m

/-- Massive 4D lattice Green function `(Δ_4D + m² I)⁻¹` on `Λ.boxSites`. -/
def boxGreenMatrix (Λ : SymmetricBox) (m : ℝ) : Matrix (BoxSite Λ) (BoxSite Λ) ℝ :=
  greenMatrix (boxLinkSrc Λ) (boxLinkDst Λ) m

/-- Lattice `ℓ¹` distance `‖x - y‖₁ = ∑_{μ=0}^3 |x_μ - y_μ|` on `ℤ⁴`. -/
def siteL1Dist (x y : Site) : ℝ :=
  ∑ μ : Fin 4, (|x μ - y μ| : ℝ)

/-- Lattice `ℓ∞` distance `‖x - y‖_∞ = max_{μ ∈ Fin 4} |x_μ - y_μ|` on `ℤ⁴`. -/
def siteLInfDist (x y : Site) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun μ : Fin 4 => (|x μ - y μ| : ℝ))

lemma siteLInfDist_le_siteL1Dist (x y : Site) : siteLInfDist x y ≤ siteL1Dist x y := by
  unfold siteLInfDist siteL1Dist
  refine Finset.sup'_le _ _ fun μ _ => ?_
  exact Finset.single_le_sum (f := fun ν : Fin 4 => (|x ν - y ν| : ℝ))
    (fun ν _ => by positivity) (Finset.mem_univ μ)

/-- 4-axis sum exponential weight exponent `α (x₀ + x₁ + x₂ + x₃)` on `BoxSite Λ`. -/
def boxSumWeightExp (Λ : SymmetricBox) (α : ℝ) : BoxSite Λ → ℝ :=
  fun x => α * ∑ μ : Fin 4, (x.1 μ : ℝ)

/-- Single-axis exponential weight exponent `α x_μ` on `BoxSite Λ`. -/
def boxAxisWeightExp (Λ : SymmetricBox) (μ : Fin 4) (α : ℝ) : BoxSite Λ → ℝ :=
  fun x => α * (x.1 μ : ℝ)

/-- Signed 4-axis linear exponential weight exponent `α ∑_μ s_μ x_μ` on `BoxSite Λ`. -/
def boxSignedWeightExp (Λ : SymmetricBox) (s : Fin 4 → ℝ) (α : ℝ) : BoxSite Λ → ℝ :=
  fun x => α * ∑ μ : Fin 4, s μ * (x.1 μ : ℝ)

lemma boxSignedWeightExp_edge_diff (Λ : SymmetricBox) (s : Fin 4 → ℝ) (α : ℝ) (e : BoxLink Λ) :
    boxSignedWeightExp Λ s α (boxLinkSrc Λ e) - boxSignedWeightExp Λ s α (boxLinkDst Λ e) =
      -(α * s e.1.dir) := by
  dsimp only [boxSignedWeightExp, boxLinkSrc, boxLinkDst]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm :
      ∀ μ : Fin 4,
        s μ * (e.1.site μ : ℝ) - s μ * (shiftSite e.1.site e.1.dir μ : ℝ) =
          if μ = e.1.dir then -s e.1.dir else 0 := by
    intro μ
    by_cases h : μ = e.1.dir
    · subst h
      simp [shiftSite, unitStep]
      ring
    · simp [shiftSite, unitStep, h]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

lemma boxSignedWeightExp_lip (Λ : SymmetricBox) {s : Fin 4 → ℝ} (hs : ∀ μ, |s μ| ≤ 1)
    (α : ℝ) (e : BoxLink Λ) :
    |boxSignedWeightExp Λ s α (boxLinkSrc Λ e) - boxSignedWeightExp Λ s α (boxLinkDst Λ e)| ≤
      |α| := by
  rw [boxSignedWeightExp_edge_diff, abs_neg, abs_mul]
  calc
    |α| * |s e.1.dir| ≤ |α| * 1 := mul_le_mul_of_nonneg_left (hs e.1.dir) (abs_nonneg α)
    _ = |α| := mul_one _

lemma boxSumWeightExp_lip (Λ : SymmetricBox) (α : ℝ) (e : BoxLink Λ) :
    |boxSumWeightExp Λ α (boxLinkSrc Λ e) - boxSumWeightExp Λ α (boxLinkDst Λ e)| ≤ |α| := by
  have heq : boxSumWeightExp Λ α = boxSignedWeightExp Λ (fun _ => 1) α := by
    funext x; simp [boxSumWeightExp, boxSignedWeightExp]
  rw [heq]
  exact boxSignedWeightExp_lip Λ (fun _ => by norm_num) α e

lemma boxAxisWeightExp_lip (Λ : SymmetricBox) (μ : Fin 4) (α : ℝ) (e : BoxLink Λ) :
    |boxAxisWeightExp Λ μ α (boxLinkSrc Λ e) - boxAxisWeightExp Λ μ α (boxLinkDst Λ e)| ≤ |α| := by
  have heq : boxAxisWeightExp Λ μ α = boxSignedWeightExp Λ (fun ν => if ν = μ then 1 else 0) α := by
    funext x
    simp [boxAxisWeightExp, boxSignedWeightExp]
  rw [heq]
  refine boxSignedWeightExp_lip Λ (fun ν => ?_) α e
  split_ifs <;> norm_num

/-- Conjugated coercivity on any 4D box for the 4-axis weight `exp(α (x₀ + x₁ + x₂ + x₃))`. -/
theorem box_sumWeight_coercive (Λ : SymmetricBox) {m α : ℝ}
    (hcond : 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2) (v : BoxSite Λ → ℂ) :
    (m ^ 2 / 2) * cL2NormSq v ≤
      (star v ⬝ᵥ
        ((conjugatedMassiveLaplacian (boxLinkSrc Λ) (boxLinkDst Λ) m
          (boxSumWeightExp Λ α)).map Complex.ofReal *ᵥ v)).re := by
  have h1 := combesThomas_conjugated_coercive_complex (boxLinkSrc Λ) (boxLinkDst Λ) m α 8
    (boxSumWeightExp Λ α) (box_vertexDegree_le_eight Λ) (boxSumWeightExp_lip Λ α) v
  have h2 : m ^ 2 / 2 ≤ m ^ 2 - (8 : ℝ) * (Real.cosh α - 1) := by linarith
  have h3 : (m ^ 2 / 2) * cL2NormSq v ≤ (m ^ 2 - (8 : ℝ) * (Real.cosh α - 1)) * cL2NormSq v :=
    mul_le_mul_of_nonneg_right h2 (cL2NormSq_nonneg v)
  exact le_trans h3 (by simpa using h1)

/-- Conjugated coercivity on any 4D box for any single-axis weight `exp(α x_μ)`. -/
theorem box_axisWeight_coercive (Λ : SymmetricBox) (μ : Fin 4) {m α : ℝ}
    (hcond : 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2) (v : BoxSite Λ → ℂ) :
    (m ^ 2 / 2) * cL2NormSq v ≤
      (star v ⬝ᵥ
        ((conjugatedMassiveLaplacian (boxLinkSrc Λ) (boxLinkDst Λ) m
          (boxAxisWeightExp Λ μ α)).map Complex.ofReal *ᵥ v)).re := by
  have h1 := combesThomas_conjugated_coercive_complex (boxLinkSrc Λ) (boxLinkDst Λ) m α 8
    (boxAxisWeightExp Λ μ α) (box_vertexDegree_le_eight Λ) (boxAxisWeightExp_lip Λ μ α) v
  have h2 : m ^ 2 / 2 ≤ m ^ 2 - (8 : ℝ) * (Real.cosh α - 1) := by linarith
  have h3 : (m ^ 2 / 2) * cL2NormSq v ≤ (m ^ 2 - (8 : ℝ) * (Real.cosh α - 1)) * cL2NormSq v :=
    mul_le_mul_of_nonneg_right h2 (cL2NormSq_nonneg v)
  exact le_trans h3 (by simpa using h1)

/-- Pointwise Combes–Thomas `ℓ¹` decay on any 4D `SymmetricBox`. -/
theorem box_greenMatrix_l1_decay (Λ : SymmetricBox) {m α : ℝ}
    (hm : 0 < m) (hcond : 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2)
    (x y : BoxSite Λ) :
    |boxGreenMatrix Λ m x y| ≤ (2 / m ^ 2) * Real.exp (-α * siteL1Dist x.1 y.1) := by
  set s : Fin 4 → ℝ := fun μ => if y.1 μ ≤ x.1 μ then 1 else -1
  have hs : ∀ μ, |s μ| ≤ 1 := by
    intro μ; dsimp only [s]; split_ifs <;> norm_num
  have hdiff :
      boxSignedWeightExp Λ s α x - boxSignedWeightExp Λ s α y = α * siteL1Dist x.1 y.1 := by
    simp only [boxSignedWeightExp, siteL1Dist, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    dsimp only [s]
    split_ifs with h
    · have habs : (|x.1 μ - y.1 μ| : ℝ) = (x.1 μ : ℝ) - (y.1 μ : ℝ) := by
        have : |x.1 μ - y.1 μ| = x.1 μ - y.1 μ := abs_of_nonneg (sub_nonneg.mpr h)
        exact_mod_cast this
      rw [habs]; ring
    · have hlt : x.1 μ < y.1 μ := not_le.mp h
      have habs : (|x.1 μ - y.1 μ| : ℝ) = (y.1 μ : ℝ) - (x.1 μ : ℝ) := by
        have : |x.1 μ - y.1 μ| = y.1 μ - x.1 μ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
        exact_mod_cast this
      rw [habs]; ring
  have hbound := combesThomas_green_entry_bound (boxLinkSrc Λ) (boxLinkDst Λ) hm
    (boxSignedWeightExp Λ s α) (box_vertexDegree_le_eight Λ) (boxSignedWeightExp_lip Λ hs α)
    (by simpa using hcond) x y
  rw [hdiff, ← neg_mul] at hbound
  exact hbound

/-- Pointwise Combes–Thomas `ℓ∞` decay on any 4D `SymmetricBox`. -/
theorem box_greenMatrix_lInf_decay (Λ : SymmetricBox) {m α : ℝ}
    (hm : 0 < m) (hα : 0 ≤ α) (hcond : 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2)
    (x y : BoxSite Λ) :
    |boxGreenMatrix Λ m x y| ≤ (2 / m ^ 2) * Real.exp (-α * siteLInfDist x.1 y.1) := by
  have h1 := box_greenMatrix_l1_decay Λ hm hcond x y
  have hdist : siteLInfDist x.1 y.1 ≤ siteL1Dist x.1 y.1 := siteLInfDist_le_siteL1Dist x.1 y.1
  have hexp : Real.exp (-α * siteL1Dist x.1 y.1) ≤ Real.exp (-α * siteLInfDist x.1 y.1) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcoeff : 0 ≤ 2 / m ^ 2 := by positivity
  exact le_trans h1 (mul_le_mul_of_nonneg_left hexp hcoeff)

/-- Uniform-in-box-size 4D exponential sum bound over `Λ.boxSites`. -/
lemma box_sum_exp_neg_l1_le (Λ : SymmetricBox) {γ : ℝ} (hγ : 0 < γ) (x : BoxSite Λ) :
    ∑ y : BoxSite Λ, Real.exp (-γ * siteL1Dist x.1 y.1) ≤
      ((1 + Real.exp (-γ)) / (1 - Real.exp (-γ))) ^ 4 := by
  set I : Fin 4 → Finset ℤ := fun μ =>
    if μ = 0 then Finset.Icc (-(Λ.Lt : ℤ)) (Λ.Lt : ℤ)
    else Finset.Icc (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ)
  have hsum_eq :
      ∑ y : BoxSite Λ, Real.exp (-γ * siteL1Dist x.1 y.1) =
        ∑ y ∈ Λ.boxSites, Real.exp (-γ * siteL1Dist x.1 y) := by
    simpa using (Finset.sum_coe_sort Λ.boxSites fun y => Real.exp (-γ * siteL1Dist x.1 y))
  rw [hsum_eq]
  have hprod_term :
      ∀ y : Site, Real.exp (-γ * siteL1Dist x.1 y) =
        ∏ μ : Fin 4, Real.exp (-γ * (|x.1 μ - y μ| : ℝ)) := by
    intro y
    simp only [siteL1Dist, Finset.mul_sum, Real.exp_sum]
  simp_rw [hprod_term]
  change ∑ y ∈ Fintype.piFinset I, ∏ μ : Fin 4, Real.exp (-γ * (|x.1 μ - y μ| : ℝ)) ≤ _
  rw [← Finset.prod_univ_sum I (fun μ k => Real.exp (-γ * (|x.1 μ - k| : ℝ)))]
  have hfactor : ∀ μ : Fin 4,
      ∑ k ∈ I μ, Real.exp (-γ * (|x.1 μ - k| : ℝ)) ≤
        (1 + Real.exp (-γ)) / (1 - Real.exp (-γ)) :=
    fun μ => sum_exp_neg_abs_int_le hγ (I μ) (x.1 μ)
  calc
    ∏ μ : Fin 4, ∑ k ∈ I μ, Real.exp (-γ * (|x.1 μ - k| : ℝ))
        ≤ ∏ _μ : Fin 4, ((1 + Real.exp (-γ)) / (1 - Real.exp (-γ))) := by
          refine Finset.prod_le_prod₀ (fun μ _ => ?_) (fun μ _ => hfactor μ)
          exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    _ = ((1 + Real.exp (-γ)) / (1 - Real.exp (-γ))) ^ 4 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Uniform-in-box-size exponentially weighted `ℓ¹` Combes–Thomas decay bound on `Λ : SymmetricBox`. -/
theorem box_greenMatrix_weighted_l1_sum (Λ : SymmetricBox) {m : ℝ} (hm : 0 < m)
    (x : BoxSite Λ) :
    ∑ y : BoxSite Λ,
        Real.exp ((combesThomasRate m / 2) * siteL1Dist x.1 y.1) * |boxGreenMatrix Λ m x y| ≤
      (2 / m ^ 2) *
        ((1 + Real.exp (-(combesThomasRate m / 2))) /
         (1 - Real.exp (-(combesThomasRate m / 2)))) ^ 4 := by
  set α : ℝ := combesThomasRate m
  have hα_pos : 0 < α := combesThomasRate_pos hm
  have hcond : 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2 := eight_cosh_combesThomasRate_sub_one_le hm
  have hterm :
      ∀ y : BoxSite Λ,
        Real.exp ((α / 2) * siteL1Dist x.1 y.1) * |boxGreenMatrix Λ m x y| ≤
          (2 / m ^ 2) * Real.exp (-(α / 2) * siteL1Dist x.1 y.1) := by
    intro y
    have hpt := box_greenMatrix_l1_decay Λ hm hcond x y
    calc
      Real.exp ((α / 2) * siteL1Dist x.1 y.1) * |boxGreenMatrix Λ m x y|
          ≤ Real.exp ((α / 2) * siteL1Dist x.1 y.1) *
              ((2 / m ^ 2) * Real.exp (-α * siteL1Dist x.1 y.1)) :=
            mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
      _ = (2 / m ^ 2) *
            (Real.exp ((α / 2) * siteL1Dist x.1 y.1) * Real.exp (-α * siteL1Dist x.1 y.1)) := by
            ring
      _ = (2 / m ^ 2) * Real.exp (-(α / 2) * siteL1Dist x.1 y.1) := by
            rw [← Real.exp_add]
            congr 2
            ring
  calc
    ∑ y : BoxSite Λ, Real.exp ((α / 2) * siteL1Dist x.1 y.1) * |boxGreenMatrix Λ m x y|
        ≤ ∑ y : BoxSite Λ, (2 / m ^ 2) * Real.exp (-(α / 2) * siteL1Dist x.1 y.1) :=
          Finset.sum_le_sum fun y _ => hterm y
    _ = (2 / m ^ 2) * ∑ y : BoxSite Λ, Real.exp (-(α / 2) * siteL1Dist x.1 y.1) := by
          rw [← Finset.mul_sum]
    _ ≤ (2 / m ^ 2) * ((1 + Real.exp (-(α / 2))) / (1 - Real.exp (-(α / 2)))) ^ 4 :=
          mul_le_mul_of_nonneg_left (box_sum_exp_neg_l1_le Λ (half_pos hα_pos) x) (by positivity)

/-! ## Section 5: Periodic 4D Torus `T_L^4 = Fin 4 → Fin L` (`L ≥ 1`) -/

/-- Site of the periodic 4D hypercubic torus `T_L^4 = (ℤ / Lℤ)^4`. -/
abbrev TorusSite (L : ℕ) := Fin 4 → Fin L

/-- Oriented nearest-neighbor link `(x, μ)` on `T_L^4`. -/
abbrev TorusLink (L : ℕ) := TorusSite L × Fin 4

/-- Modular addition `j ↦ (j + k) mod L` on `Fin L`. -/
def finModAdd {L : ℕ} (j : Fin L) (k : ℕ) : Fin L :=
  ⟨(j.val + k) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

/-- Periodic forward step `j ↦ (j + 1) mod L` on `Fin L`. -/
def finStepFwd {L : ℕ} (j : Fin L) : Fin L :=
  finModAdd j 1

/-- Periodic backward step `j ↦ (j + (L - 1)) mod L` on `Fin L`. -/
def finStepBwd {L : ℕ} (j : Fin L) : Fin L :=
  finModAdd j (L - 1)

lemma finStepBwd_finStepFwd {L : ℕ} (j : Fin L) : finStepBwd (finStepFwd j) = j := by
  apply Fin.ext
  simp only [finStepBwd, finStepFwd, finModAdd]
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.mod_add_mod, Nat.add_assoc]
  have h1 : 1 + (L - 1) = L := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

lemma finStepFwd_injective {L : ℕ} : Function.Injective (@finStepFwd L) :=
  Function.LeftInverse.injective finStepBwd_finStepFwd

/-- Periodic forward shift `x ↦ x + e_μ (mod L)` on `T_L^4`. -/
def torusStepFwd {L : ℕ} (x : TorusSite L) (μ : Fin 4) : TorusSite L :=
  fun ν => if ν = μ then finStepFwd (x ν) else x ν

lemma torusStepFwd_injective {L : ℕ} (μ : Fin 4) :
    Function.Injective (fun x : TorusSite L => torusStepFwd x μ) := by
  intro x y h
  funext ν
  have hν := congrFun h ν
  by_cases hμ : ν = μ
  · subst hμ
    simp only [torusStepFwd, ↓reduceIte] at hν
    exact finStepFwd_injective hν
  · simpa only [torusStepFwd, hμ, ↓reduceIte] using hν

/-- Source vertex of a periodic torus link `(x, μ)`. -/
def torusLinkSrc (L : ℕ) (e : TorusLink L) : TorusSite L := e.1

/-- Target vertex `x + e_μ (mod L)` of a periodic torus link `(x, μ)`. -/
def torusLinkDst (L : ℕ) (e : TorusLink L) : TorusSite L := torusStepFwd e.1 e.2

/-- Every site on `T_L^4` has vertex degree at most `8` (in fact identically `8`). -/
lemma torus_vertexDegree_le_eight (L : ℕ) (x : TorusSite L) :
    vertexDegree (torusLinkSrc L) (torusLinkDst L) x ≤ 8 := by
  unfold vertexDegree
  have hsrc : (Finset.univ.filter fun e : TorusLink L => torusLinkSrc L e = x).card ≤ 4 := by
    have hinj :
        Set.InjOn (fun e : TorusLink L => e.2)
          (Finset.univ.filter fun e : TorusLink L => torusLinkSrc L e = x) := by
      intro e₁ he₁ e₂ he₂ hdir
      have hs₁ : e₁.1 = x := (Finset.mem_filter.mp he₁).2
      have hs₂ : e₂.1 = x := (Finset.mem_filter.mp he₂).2
      exact Prod.ext (hs₁.trans hs₂.symm) hdir
    simpa using Finset.card_le_card_of_injOn (fun e : TorusLink L => e.2)
      (fun _ _ => Finset.mem_univ _) hinj
  have hdst : (Finset.univ.filter fun e : TorusLink L => torusLinkDst L e = x).card ≤ 4 := by
    have hinj :
        Set.InjOn (fun e : TorusLink L => e.2)
          (Finset.univ.filter fun e : TorusLink L => torusLinkDst L e = x) := by
      intro e₁ he₁ e₂ he₂ hdir
      have hd₁ : torusStepFwd e₁.1 e₁.2 = x := (Finset.mem_filter.mp he₁).2
      have hd₂ : torusStepFwd e₂.1 e₂.2 = x := (Finset.mem_filter.mp he₂).2
      dsimp only at hdir
      rw [← hdir] at hd₂
      exact Prod.ext (torusStepFwd_injective e₁.2 (hd₁.trans hd₂.symm)) hdir
    simpa using Finset.card_le_card_of_injOn (fun e : TorusLink L => e.2)
      (fun _ _ => Finset.mem_univ _) hinj
  omega

/-- Discrete 4D scalar Laplacian `Δ_{T_L^4}` on the periodic torus `T_L^4`. -/
def torusLaplacian (L : ℕ) : Matrix (TorusSite L) (TorusSite L) ℝ :=
  graphLaplacian (torusLinkSrc L) (torusLinkDst L)

/-- Massive discrete 4D scalar Laplacian `Δ_{T_L^4} + m² I` on `T_L^4`. -/
def torusMassiveLaplacian (L : ℕ) (m : ℝ) : Matrix (TorusSite L) (TorusSite L) ℝ :=
  massiveLaplacian (torusLinkSrc L) (torusLinkDst L) m

/-- Massive periodic-torus Green function `(Δ_{T_L^4} + m² I)⁻¹` on `T_L^4`. -/
def torusGreenMatrix (L : ℕ) (m : ℝ) : Matrix (TorusSite L) (TorusSite L) ℝ :=
  greenMatrix (torusLinkSrc L) (torusLinkDst L) m

/-- 1D geodesic (Lee) distance on the periodic cycle `ℤ / Lℤ`. -/
def finTorusDist {L : ℕ} (a b : Fin L) : ℕ :=
  let r := if a.val ≤ b.val then b.val - a.val else a.val - b.val
  min r (L - r)

lemma finTorusDist_self {L : ℕ} (a : Fin L) : finTorusDist a a = 0 := by
  simp [finTorusDist]

lemma finTorusDist_stepFwd_lip {L : ℕ} (a b : Fin L) :
    |(finTorusDist a b : ℝ) - (finTorusDist (finStepFwd a) b : ℝ)| ≤ 1 := by
  have ha : a.val < L := a.isLt
  have hb : b.val < L := b.isLt
  suffices h : |(finTorusDist a b : ℤ) - (finTorusDist (finStepFwd a) b : ℤ)| ≤ 1 by
    exact_mod_cast h
  by_cases hwrap : a.val + 1 < L
  · have hval : (finStepFwd a).val = a.val + 1 := Nat.mod_eq_of_lt hwrap
    simp only [finTorusDist, hval, abs_le, min_def]
    split_ifs <;> omega
  · have hlast : a.val + 1 = L := by omega
    have hval : (finStepFwd a).val = 0 := by
      simp [finStepFwd, finModAdd, hlast]
    simp only [finTorusDist, hval, abs_le, min_def]
    split_ifs <;> omega

/-- Periodic 4D `ℓ¹` geodesic distance on `T_L^4`. -/
def torusL1Dist {L : ℕ} (x y : TorusSite L) : ℝ :=
  ∑ μ : Fin 4, (finTorusDist (x μ) (y μ) : ℝ)

/-- Periodic 4D `ℓ∞` geodesic distance on `T_L^4`. -/
def torusLInfDist {L : ℕ} (x y : TorusSite L) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun μ : Fin 4 => (finTorusDist (x μ) (y μ) : ℝ))

lemma torusL1Dist_self {L : ℕ} (y : TorusSite L) : torusL1Dist y y = 0 := by
  simp [torusL1Dist, finTorusDist_self]

lemma torusLInfDist_le_torusL1Dist {L : ℕ} (x y : TorusSite L) :
    torusLInfDist x y ≤ torusL1Dist x y := by
  unfold torusLInfDist torusL1Dist
  refine Finset.sup'_le _ _ fun μ _ => ?_
  exact Finset.single_le_sum (f := fun ν : Fin 4 => (finTorusDist (x ν) (y ν) : ℝ))
    (fun ν _ => Nat.cast_nonneg _) (Finset.mem_univ μ)

/-- 1-Lipschitz Combes–Thomas exponential weight exponent `z ↦ α ‖z - y‖_{1, T_L^4}` on `T_L^4`. -/
def torusDistWeightExp {L : ℕ} (y : TorusSite L) (α : ℝ) : TorusSite L → ℝ :=
  fun z => α * torusL1Dist z y

lemma torusDistWeightExp_lip {L : ℕ} (y : TorusSite L) (α : ℝ) (e : TorusLink L) :
    |torusDistWeightExp y α (torusLinkSrc L e) - torusDistWeightExp y α (torusLinkDst L e)| ≤
      |α| := by
  simp only [torusDistWeightExp, torusLinkSrc, torusLinkDst, ← mul_sub, torusL1Dist,
    ← Finset.sum_sub_distrib]
  have hterm :
      ∀ μ : Fin 4,
        (finTorusDist (e.1 μ) (y μ) : ℝ) - (finTorusDist (torusStepFwd e.1 e.2 μ) (y μ) : ℝ) =
          if μ = e.2 then
            (finTorusDist (e.1 e.2) (y e.2) : ℝ) - (finTorusDist (finStepFwd (e.1 e.2)) (y e.2) : ℝ)
          else 0 := by
    intro μ
    by_cases h : μ = e.2
    · subst h; simp [torusStepFwd]
    · simp [torusStepFwd, h]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, abs_mul]
  calc
    |α| * |(finTorusDist (e.1 e.2) (y e.2) : ℝ) - (finTorusDist (finStepFwd (e.1 e.2)) (y e.2) : ℝ)|
        ≤ |α| * 1 := mul_le_mul_of_nonneg_left (finTorusDist_stepFwd_lip _ _) (abs_nonneg α)
    _ = |α| := mul_one _

/-- Conjugated coercivity on `T_L^4` for the 1-Lipschitz periodic distance weight. -/
theorem torus_distWeight_coercive (L : ℕ) (y : TorusSite L) {m α : ℝ}
    (hcond : 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2) (v : TorusSite L → ℂ) :
    (m ^ 2 / 2) * cL2NormSq v ≤
      (star v ⬝ᵥ
        ((conjugatedMassiveLaplacian (torusLinkSrc L) (torusLinkDst L) m
          (torusDistWeightExp y α)).map Complex.ofReal *ᵥ v)).re := by
  have h1 := combesThomas_conjugated_coercive_complex (torusLinkSrc L) (torusLinkDst L) m α 8
    (torusDistWeightExp y α) (torus_vertexDegree_le_eight L) (torusDistWeightExp_lip y α) v
  have h2 : m ^ 2 / 2 ≤ m ^ 2 - (8 : ℝ) * (Real.cosh α - 1) := by linarith
  have h3 : (m ^ 2 / 2) * cL2NormSq v ≤ (m ^ 2 - (8 : ℝ) * (Real.cosh α - 1)) * cL2NormSq v :=
    mul_le_mul_of_nonneg_right h2 (cL2NormSq_nonneg v)
  exact le_trans h3 (by simpa using h1)

/-- Pointwise Combes–Thomas `ℓ¹` decay on the periodic torus `T_L^4`. -/
theorem torus_greenMatrix_l1_decay (L : ℕ) {m α : ℝ}
    (hm : 0 < m) (hcond : 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2)
    (x y : TorusSite L) :
    |torusGreenMatrix L m x y| ≤ (2 / m ^ 2) * Real.exp (-α * torusL1Dist x y) := by
  have h := combesThomas_green_entry_bound (torusLinkSrc L) (torusLinkDst L) hm
    (torusDistWeightExp y α) (torus_vertexDegree_le_eight L) (torusDistWeightExp_lip y α)
    (by simpa using hcond) x y
  simpa [torusGreenMatrix, torusDistWeightExp, torusL1Dist_self, neg_mul] using h

/-- Pointwise Combes–Thomas `ℓ∞` decay on the periodic torus `T_L^4`. -/
theorem torus_greenMatrix_lInf_decay (L : ℕ) {m α : ℝ}
    (hm : 0 < m) (hα : 0 ≤ α) (hcond : 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2)
    (x y : TorusSite L) :
    |torusGreenMatrix L m x y| ≤ (2 / m ^ 2) * Real.exp (-α * torusLInfDist x y) := by
  have h1 := torus_greenMatrix_l1_decay L hm hcond x y
  have hdist := torusLInfDist_le_torusL1Dist x y
  have hexp : Real.exp (-α * torusL1Dist x y) ≤ Real.exp (-α * torusLInfDist x y) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  exact le_trans h1 (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Modular translation bijection `d ↦ a + d (mod L)` on `Fin L`. -/
def finModAddEquiv {L : ℕ} (a : Fin L) : Fin L ≃ Fin L where
  toFun d := finModAdd a d.val
  invFun b := ⟨(b.val + (L - a.val)) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩
  left_inv d := by
    apply Fin.ext
    dsimp only [finModAdd]
    have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    have ha : a.val < L := a.isLt
    have hd : d.val < L := d.isLt
    rw [Nat.mod_add_mod]
    have hEq : a.val + d.val + (L - a.val) = d.val + L := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  right_inv b := by
    apply Fin.ext
    dsimp only [finModAdd]
    have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    have ha : a.val < L := a.isLt
    have hb : b.val < L := b.isLt
    rw [Nat.add_mod_mod]
    have hEq : a.val + (b.val + (L - a.val)) = b.val + L := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

lemma finTorusDist_finModAdd {L : ℕ} (a d : Fin L) :
    finTorusDist a (finModAdd a d.val) = min d.val (L - d.val) := by
  have ha : a.val < L := a.isLt
  have hd : d.val < L := d.isLt
  by_cases hlt : a.val + d.val < L
  · have hval : (finModAdd a d.val).val = a.val + d.val := Nat.mod_eq_of_lt hlt
    simp only [finTorusDist, hval]
    split_ifs <;> omega
  · have hval : (finModAdd a d.val).val = a.val + d.val - L := by
      dsimp only [finModAdd]
      have h1 : a.val + d.val = (a.val + d.val - L) + L := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [finTorusDist, hval]
    split_ifs <;> omega

/-- Uniform 1D exponential sum bound on the periodic cycle `Fin L`. -/
lemma sum_exp_neg_finTorusDist_le {L : ℕ} {γ : ℝ} (hγ : 0 < γ) (a : Fin L) :
    ∑ b : Fin L, Real.exp (-γ * (finTorusDist a b : ℝ)) ≤
      (1 + Real.exp (-γ)) / (1 - Real.exp (-γ)) := by
  set q : ℝ := Real.exp (-γ)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  have hreindex :
      ∑ b : Fin L, Real.exp (-γ * (finTorusDist a b : ℝ)) =
        ∑ d : Fin L, Real.exp (-γ * (min d.val (L - d.val) : ℝ)) := by
    rw [← Equiv.sum_comp (finModAddEquiv a)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [finModAddEquiv, Equiv.coe_fn_mk, finTorusDist_finModAdd, Nat.cast_min,
      Nat.cast_sub (le_of_lt d.isLt)]
  rw [hreindex]
  set S₁ : Finset (Fin L) := Finset.univ.filter (fun d : Fin L => d.val ≤ L - d.val)
  set S₂ : Finset (Fin L) := Finset.univ.filter (fun d : Fin L => ¬ d.val ≤ L - d.val)
  have hsplit :
      ∑ d : Fin L, Real.exp (-γ * (min d.val (L - d.val) : ℝ)) =
        (∑ d ∈ S₁, Real.exp (-γ * (min d.val (L - d.val) : ℝ))) +
        (∑ d ∈ S₂, Real.exp (-γ * (min d.val (L - d.val) : ℝ))) := by
    simpa [S₁, S₂] using
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin L))
        (fun d : Fin L => d.val ≤ L - d.val)
        (fun d : Fin L => Real.exp (-γ * (min d.val (L - d.val) : ℝ)))).symm
  rw [hsplit]
  have hS₁ : ∑ d ∈ S₁, Real.exp (-γ * (min d.val (L - d.val) : ℝ)) ≤ 1 / (1 - q) := by
    have hval : ∀ d ∈ S₁, Real.exp (-γ * (min d.val (L - d.val) : ℝ)) = q ^ d.val := by
      intro d hd
      have hle : d.val ≤ L - d.val := (Finset.mem_filter.mp hd).2
      have hmin : min (d.val : ℝ) ((L - d.val : ℕ) : ℝ) = (d.val : ℝ) := by
        exact min_eq_left (by exact_mod_cast hle)
      have hmin' : (min (d.val : ℝ) ((L : ℝ) - (d.val : ℝ))) = (d.val : ℝ) := by
        have hcast : ((L - d.val : ℕ) : ℝ) = (L : ℝ) - (d.val : ℝ) :=
          Nat.cast_sub (le_of_lt d.isLt)
        rwa [← hcast]
      rw [hmin', ← Real.exp_nat_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl hval]
    have hinj : Set.InjOn (fun d : Fin L => d.val) S₁ := fun _ _ _ _ h => Fin.ext h
    rw [← Finset.sum_image (f := fun n : ℕ => q ^ n) hinj]
    have hsub : S₁.image (fun d : Fin L => d.val) ⊆ Finset.range L := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨d, _, rfl⟩
      exact Finset.mem_range.mpr d.isLt
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _)
      (geom_sum_range_le hq0 hq1 L)
  have hS₂ : ∑ d ∈ S₂, Real.exp (-γ * (min d.val (L - d.val) : ℝ)) ≤ q / (1 - q) := by
    set g : Fin L → ℕ := fun d => L - d.val - 1
    have hval : ∀ d ∈ S₂, Real.exp (-γ * (min d.val (L - d.val) : ℝ)) = q * q ^ (g d) := by
      intro d hd
      have hlt : L - d.val < d.val := not_le.mp (Finset.mem_filter.mp hd).2
      have hcast : ((L - d.val : ℕ) : ℝ) = (L : ℝ) - (d.val : ℝ) :=
        Nat.cast_sub (le_of_lt d.isLt)
      have hmin : min (d.val : ℝ) ((L : ℝ) - (d.val : ℝ)) = (g d : ℝ) + 1 := by
        rw [← hcast, min_eq_right (by exact_mod_cast hlt.le)]
        have hpos : 1 ≤ L - d.val := by omega
        have hnat : L - d.val = g d + 1 := by dsimp only [g]; omega
        exact_mod_cast hnat
      rw [hmin, ← Real.exp_nat_mul]
      dsimp only [q]
      rw [← Real.exp_add]
      congr 1; ring
    rw [Finset.sum_congr rfl hval, ← Finset.mul_sum]
    have hinj : Set.InjOn g S₂ := by
      intro d₁ _ d₂ _ h
      apply Fin.ext
      dsimp only [g] at h
      have h1 := d₁.isLt
      have h2 := d₂.isLt
      omega
    rw [← Finset.sum_image (f := fun n : ℕ => q ^ n) hinj]
    have hsub : S₂.image g ⊆ Finset.range L := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨d, _, rfl⟩
      rw [Finset.mem_range]
      dsimp only [g]
      have hd := d.isLt
      omega
    have hsum_le : ∑ n ∈ S₂.image g, q ^ n ≤ 1 / (1 - q) :=
      le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _)
        (geom_sum_range_le hq0 hq1 L)
    calc
      q * ∑ n ∈ S₂.image g, q ^ n ≤ q * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hsum_le hq0
      _ = q / (1 - q) := by ring
  have hsum_eq : 1 / (1 - q) + q / (1 - q) = (1 + q) / (1 - q) := by ring
  linarith

/-- Uniform-in-`L` 4D exponential sum bound over `T_L^4`. -/
lemma torus_sum_exp_neg_l1_le (L : ℕ) {γ : ℝ} (hγ : 0 < γ) (x : TorusSite L) :
    ∑ y : TorusSite L, Real.exp (-γ * torusL1Dist x y) ≤
      ((1 + Real.exp (-γ)) / (1 - Real.exp (-γ))) ^ 4 := by
  have hprod_term :
      ∀ y : TorusSite L, Real.exp (-γ * torusL1Dist x y) =
        ∏ μ : Fin 4, Real.exp (-γ * (finTorusDist (x μ) (y μ) : ℝ)) := by
    intro y
    simp only [torusL1Dist, Finset.mul_sum, Real.exp_sum]
  simp_rw [hprod_term]
  have hfact :
      ∑ y : TorusSite L, ∏ μ : Fin 4, Real.exp (-γ * (finTorusDist (x μ) (y μ) : ℝ)) =
        ∏ μ : Fin 4, ∑ b : Fin L, Real.exp (-γ * (finTorusDist (x μ) b : ℝ)) := by
    simpa using (Fintype.prod_sum
      (fun μ : Fin 4 => fun b : Fin L => Real.exp (-γ * (finTorusDist (x μ) b : ℝ)))).symm
  rw [hfact]
  calc
    ∏ μ : Fin 4, ∑ b : Fin L, Real.exp (-γ * (finTorusDist (x μ) b : ℝ))
        ≤ ∏ _μ : Fin 4, ((1 + Real.exp (-γ)) / (1 - Real.exp (-γ))) := by
          refine Finset.prod_le_prod₀ (fun μ _ => ?_) (fun μ _ => sum_exp_neg_finTorusDist_le hγ (x μ))
          exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    _ = ((1 + Real.exp (-γ)) / (1 - Real.exp (-γ))) ^ 4 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Uniform-in-`L` exponentially weighted `ℓ¹` Combes–Thomas decay bound on `T_L^4`. -/
theorem torus_greenMatrix_weighted_l1_sum (L : ℕ) {m : ℝ} (hm : 0 < m) (x : TorusSite L) :
    ∑ y : TorusSite L,
        Real.exp ((combesThomasRate m / 2) * torusL1Dist x y) * |torusGreenMatrix L m x y| ≤
      (2 / m ^ 2) *
        ((1 + Real.exp (-(combesThomasRate m / 2))) /
         (1 - Real.exp (-(combesThomasRate m / 2)))) ^ 4 := by
  set α : ℝ := combesThomasRate m
  have hα_pos : 0 < α := combesThomasRate_pos hm
  have hcond : 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2 := eight_cosh_combesThomasRate_sub_one_le hm
  have hterm :
      ∀ y : TorusSite L,
        Real.exp ((α / 2) * torusL1Dist x y) * |torusGreenMatrix L m x y| ≤
          (2 / m ^ 2) * Real.exp (-(α / 2) * torusL1Dist x y) := by
    intro y
    have hpt := torus_greenMatrix_l1_decay L hm hcond x y
    calc
      Real.exp ((α / 2) * torusL1Dist x y) * |torusGreenMatrix L m x y|
          ≤ Real.exp ((α / 2) * torusL1Dist x y) *
              ((2 / m ^ 2) * Real.exp (-α * torusL1Dist x y)) :=
            mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
      _ = (2 / m ^ 2) *
            (Real.exp ((α / 2) * torusL1Dist x y) * Real.exp (-α * torusL1Dist x y)) := by
            ring
      _ = (2 / m ^ 2) * Real.exp (-(α / 2) * torusL1Dist x y) := by
            rw [← Real.exp_add]
            congr 2
            ring
  calc
    ∑ y : TorusSite L, Real.exp ((α / 2) * torusL1Dist x y) * |torusGreenMatrix L m x y|
        ≤ ∑ y : TorusSite L, (2 / m ^ 2) * Real.exp (-(α / 2) * torusL1Dist x y) :=
          Finset.sum_le_sum fun y _ => hterm y
    _ = (2 / m ^ 2) * ∑ y : TorusSite L, Real.exp (-(α / 2) * torusL1Dist x y) := by
          rw [← Finset.mul_sum]
    _ ≤ (2 / m ^ 2) * ((1 + Real.exp (-(α / 2))) / (1 - Real.exp (-(α / 2)))) ^ 4 :=
          mul_le_mul_of_nonneg_left (torus_sum_exp_neg_l1_le L (half_pos hα_pos) x) (by positivity)

/-! ## Section 6: Canonical Gap Statement `Stmt_CombesThomasLatticePropagatorDecay` -/

/-- **Gap YM-W621 — 4D Massive Lattice Green Function & Combes–Thomas Exponential Decay**:
    For the discrete 4D scalar Laplacian `Δ_4D` (vertex degree `≤ 8`) and every mass `m > 0`,
    uniformly across every finite 4D box `Λ : SymmetricBox` (including every cube `[-L, L]^4`)
    and every periodic 4D torus `T_L^4` (`L ≥ 1`):
    1. `Δ_4D + m² I` is symmetric positive-definite and invertible with Green function
       `G_m = (Δ_4D + m² I)⁻¹` satisfying `‖G_m v‖₂ ≤ m⁻² ‖v‖₂` (over both `ℝ` and `ℂ`),
       entrywise positivity `0 ≤ G_m(x, y)`, and exact total mass `∑_y G_m(x, y) = 1 / m²`.
    2. For every exponential weight `w_α(x) = exp(α (x₀ + x₁ + x₂ + x₃))` or single-axis
       weight `exp(α x_μ)` (and periodic geodesic distance weight on `T_L^4`) with
       `8 (cosh α - 1) ≤ m² / 2`, the conjugated operator `W_α (Δ_4D + m² I) W_α⁻¹`
       obeys `Re ⟨v, W_α (Δ_4D + m² I) W_α⁻¹ v⟩ ≥ (m² / 2) ‖v‖₂²`, yielding exact pointwise
       Combes–Thomas decay `|G_m(x, y)| ≤ (2 / m²) exp(-α ‖x - y‖₁) ≤ (2 / m²) exp(-α ‖x - y‖_∞)`.
    3. At the explicit mass-dependent rate `α(m) = Real.arsinh (m / 8) > 0`,
       `8 (cosh α(m) - 1) ≤ m² / 2`, and `G_m` satisfies uniform-in-volume pointwise `ℓ¹`/`ℓ∞`
       decay and exponentially weighted `ℓ¹` summability on both boxes and periodic tori. -/
def Stmt_CombesThomasLatticePropagatorDecay : Prop :=
  (∀ (m : ℝ), 0 < m →
    0 < combesThomasRate m ∧
    8 * (Real.cosh (combesThomasRate m) - 1) ≤ m ^ 2 / 2) ∧
  (∀ (Λ : SymmetricBox) (m : ℝ), 0 < m →
    (boxMassiveLaplacian Λ m).PosDef ∧
    boxMassiveLaplacian Λ m * boxGreenMatrix Λ m = 1 ∧
    boxGreenMatrix Λ m * boxMassiveLaplacian Λ m = 1 ∧
    (∀ v : BoxSite Λ → ℝ, l2Norm (boxGreenMatrix Λ m *ᵥ v) ≤ m⁻¹ ^ 2 * l2Norm v) ∧
    (∀ v : BoxSite Λ → ℂ,
      cL2Norm ((boxGreenMatrix Λ m).map Complex.ofReal *ᵥ v) ≤ m⁻¹ ^ 2 * cL2Norm v) ∧
    (∀ x y : BoxSite Λ, 0 ≤ boxGreenMatrix Λ m x y) ∧
    (∀ x : BoxSite Λ, ∑ y : BoxSite Λ, boxGreenMatrix Λ m x y = 1 / m ^ 2) ∧
    (∀ α : ℝ, 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2 →
      (∀ v : BoxSite Λ → ℂ,
        (m ^ 2 / 2) * cL2NormSq v ≤
          (star v ⬝ᵥ
            ((conjugatedMassiveLaplacian (boxLinkSrc Λ) (boxLinkDst Λ) m
              (boxSumWeightExp Λ α)).map Complex.ofReal *ᵥ v)).re) ∧
      (∀ (μ : Fin 4) (v : BoxSite Λ → ℂ),
        (m ^ 2 / 2) * cL2NormSq v ≤
          (star v ⬝ᵥ
            ((conjugatedMassiveLaplacian (boxLinkSrc Λ) (boxLinkDst Λ) m
              (boxAxisWeightExp Λ μ α)).map Complex.ofReal *ᵥ v)).re) ∧
      (∀ x y : BoxSite Λ,
        |boxGreenMatrix Λ m x y| ≤ (2 / m ^ 2) * Real.exp (-α * siteL1Dist x.1 y.1)) ∧
      (0 ≤ α → ∀ x y : BoxSite Λ,
        |boxGreenMatrix Λ m x y| ≤ (2 / m ^ 2) * Real.exp (-α * siteLInfDist x.1 y.1))) ∧
    (∀ x y : BoxSite Λ,
      |boxGreenMatrix Λ m x y| ≤
        (2 / m ^ 2) * Real.exp (-combesThomasRate m * siteL1Dist x.1 y.1) ∧
      |boxGreenMatrix Λ m x y| ≤
        (2 / m ^ 2) * Real.exp (-combesThomasRate m * siteLInfDist x.1 y.1)) ∧
    (∀ x : BoxSite Λ,
      ∑ y : BoxSite Λ,
        Real.exp ((combesThomasRate m / 2) * siteL1Dist x.1 y.1) * |boxGreenMatrix Λ m x y| ≤
      (2 / m ^ 2) *
        ((1 + Real.exp (-(combesThomasRate m / 2))) /
         (1 - Real.exp (-(combesThomasRate m / 2)))) ^ 4)) ∧
  (∀ (L : ℕ) (m : ℝ), 1 ≤ L → 0 < m →
    (torusMassiveLaplacian L m).PosDef ∧
    torusMassiveLaplacian L m * torusGreenMatrix L m = 1 ∧
    torusGreenMatrix L m * torusMassiveLaplacian L m = 1 ∧
    (∀ v : TorusSite L → ℝ, l2Norm (torusGreenMatrix L m *ᵥ v) ≤ m⁻¹ ^ 2 * l2Norm v) ∧
    (∀ v : TorusSite L → ℂ,
      cL2Norm ((torusGreenMatrix L m).map Complex.ofReal *ᵥ v) ≤ m⁻¹ ^ 2 * cL2Norm v) ∧
    (∀ x y : TorusSite L, 0 ≤ torusGreenMatrix L m x y) ∧
    (∀ x : TorusSite L, ∑ y : TorusSite L, torusGreenMatrix L m x y = 1 / m ^ 2) ∧
    (∀ α : ℝ, 8 * (Real.cosh α - 1) ≤ m ^ 2 / 2 →
      (∀ (y : TorusSite L) (v : TorusSite L → ℂ),
        (m ^ 2 / 2) * cL2NormSq v ≤
          (star v ⬝ᵥ
            ((conjugatedMassiveLaplacian (torusLinkSrc L) (torusLinkDst L) m
              (torusDistWeightExp y α)).map Complex.ofReal *ᵥ v)).re) ∧
      (∀ x y : TorusSite L,
        |torusGreenMatrix L m x y| ≤ (2 / m ^ 2) * Real.exp (-α * torusL1Dist x y)) ∧
      (0 ≤ α → ∀ x y : TorusSite L,
        |torusGreenMatrix L m x y| ≤ (2 / m ^ 2) * Real.exp (-α * torusLInfDist x y))) ∧
    (∀ x y : TorusSite L,
      |torusGreenMatrix L m x y| ≤
        (2 / m ^ 2) * Real.exp (-combesThomasRate m * torusL1Dist x y) ∧
      |torusGreenMatrix L m x y| ≤
        (2 / m ^ 2) * Real.exp (-combesThomasRate m * torusLInfDist x y)) ∧
    (∀ x : TorusSite L,
      ∑ y : TorusSite L,
        Real.exp ((combesThomasRate m / 2) * torusL1Dist x y) * |torusGreenMatrix L m x y| ≤
      (2 / m ^ 2) *
        ((1 + Real.exp (-(combesThomasRate m / 2))) /
         (1 - Real.exp (-(combesThomasRate m / 2)))) ^ 4))

/-- Master theorem proving `Stmt_CombesThomasLatticePropagatorDecay`. -/
theorem combesThomasLatticePropagatorDecay : Stmt_CombesThomasLatticePropagatorDecay := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    exact ⟨combesThomasRate_pos hm, eight_cosh_combesThomasRate_sub_one_le hm⟩
  · intro Λ m hm
    have hα_nonneg : 0 ≤ combesThomasRate m := combesThomasRate_nonneg hm
    have hα_cond : 8 * (Real.cosh (combesThomasRate m) - 1) ≤ m ^ 2 / 2 :=
      eight_cosh_combesThomasRate_sub_one_le hm
    refine ⟨massiveLaplacian_posDef _ _ hm,
            massiveLaplacian_mul_greenMatrix _ _ hm,
            greenMatrix_mul_massiveLaplacian _ _ hm,
            greenMatrix_l2Norm_le _ _ hm,
            greenMatrix_cL2Norm_le _ _ hm,
            greenMatrix_nonneg _ _ hm,
            greenMatrix_row_sum _ _ hm,
            ?_, ?_, ?_⟩
    · intro α hcond
      exact ⟨box_sumWeight_coercive Λ hcond,
             fun μ => box_axisWeight_coercive Λ μ hcond,
             box_greenMatrix_l1_decay Λ hm hcond,
             fun hα => box_greenMatrix_lInf_decay Λ hm hα hcond⟩
    · intro x y
      exact ⟨box_greenMatrix_l1_decay Λ hm hα_cond x y,
             box_greenMatrix_lInf_decay Λ hm hα_nonneg hα_cond x y⟩
    · exact box_greenMatrix_weighted_l1_sum Λ hm
  · intro L m _hL hm
    have hα_nonneg : 0 ≤ combesThomasRate m := combesThomasRate_nonneg hm
    have hα_cond : 8 * (Real.cosh (combesThomasRate m) - 1) ≤ m ^ 2 / 2 :=
      eight_cosh_combesThomasRate_sub_one_le hm
    refine ⟨massiveLaplacian_posDef _ _ hm,
            massiveLaplacian_mul_greenMatrix _ _ hm,
            greenMatrix_mul_massiveLaplacian _ _ hm,
            greenMatrix_l2Norm_le _ _ hm,
            greenMatrix_cL2Norm_le _ _ hm,
            greenMatrix_nonneg _ _ hm,
            greenMatrix_row_sum _ _ hm,
            ?_, ?_, ?_⟩
    · intro α hcond
      exact ⟨fun y => torus_distWeight_coercive L y hcond,
             torus_greenMatrix_l1_decay L hm hcond,
             fun hα => torus_greenMatrix_lInf_decay L hm hα hcond⟩
    · intro x y
      exact ⟨torus_greenMatrix_l1_decay L hm hα_cond x y,
             torus_greenMatrix_lInf_decay L hm hα_nonneg hα_cond x y⟩
    · exact torus_greenMatrix_weighted_l1_sum L hm

end YangMillsMassGap.Research.LatticePropagatorDecay
