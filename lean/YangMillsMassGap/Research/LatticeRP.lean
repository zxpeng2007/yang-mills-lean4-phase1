import YangMillsMassGap.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Osterwalder–Schrader Lattice Reflection Positivity & Chessboard Estimates

This module formalizes the foundational analytic engine of **Osterwalder–Seiler (1978)**
lattice reflection positivity for 4D Euclidean `SU(N)` Yang–Mills gauge theory:

1. **Factorized reflection-symmetric kernels** on `X × X` (`U_-` vs. `U_+` across the
   `t = 0` hyperplane):
   `K(x, y) = ∑ α ∈ s, (c α : ℂ) * star (A α x) * A α y` with `c α ≥ 0`.
2. **Schur / Hadamard product, power, and truncated exponential closure**:
   the pointwise product of factorized kernels is again factorized with non-negative weights,
   so every finite Taylor truncation `∑_{n=0}^M (1 / n!) K(x, y)^n` of the Boltzmann weight
   `exp(K(x, y))` across `t = 0` — in particular for `SU(N)` Wilson plaquettes
   `K(U_-, U_+) = (β / N) Re Tr(U_-⁻¹ U_+)` — is a factorized reflection-positive kernel.
3. **Measure-theoretic Fubini Reflection Positivity (`Stmt_FactorizedReflectionPositivity`)**:
   for any `SFinite` measure `μ` on `X`, real half-lattice Boltzmann weight `w : X → ℝ`,
   and integrable observables, the product-space OS inner product
   `∫_{X × X} w(x) w(y) star(F(x)) F(y) K(x, y) ∂(μ.prod μ)`
   factorizes into `∑ α ∈ s, c α * |∫ w(y) F(y) A α y ∂μ|²`, which is strictly real
   and non-negative.
4. **OS Cauchy–Schwarz / 2-Step Chessboard Estimate (`Stmt_OSChessboardCauchySchwarz`)**:
   for any reflection-positive sesquilinear pairing `B(F, G) = ⟨Θ F, G⟩_OS`,
   `‖B F G‖ ^ 2 ≤ (B F F).re * (B G G).re`, together with the square-root chessboard bound
   and linearity of the OS null space `{F | (B F F).re = 0}`.
-/

noncomputable section

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace YangMillsMassGap.Research.LatticeRP

/-! ## 1. Factorized Reflection-Symmetric Kernels on `X × X` -/

/-- A factorized reflection-symmetric interaction kernel across the `t = 0` reflection plane:
    `K(x, y) = ∑ α ∈ s, (c α : ℂ) * star (A α x) * A α y`. -/
def factorizedKernel {X ι : Type*} (s : Finset ι) (c : ι → ℝ) (A : ι → X → ℂ) (x y : X) : ℂ :=
  ∑ α ∈ s, (c α : ℂ) * star (A α x) * A α y

/-- Bundled reflection-positive factorized kernel on `X × X` with non-negative weights `c α ≥ 0`.
    Represents couplings across the `t = 0` hyperplane between time-reflected negative-time
    configurations `x = θ(U_-)` and positive-time configurations `y = U_+`. -/
structure FactorizedKernel (X ι : Type*) where
  indexSet : Finset ι
  weights : ι → ℝ
  weights_nonneg : ∀ α ∈ indexSet, 0 ≤ weights α
  basis : ι → X → ℂ

/-- Evaluate a bundled `FactorizedKernel` at `(x, y) ∈ X × X`. -/
def FactorizedKernel.eval {X ι : Type*} (K : FactorizedKernel X ι) (x y : X) : ℂ :=
  factorizedKernel K.indexSet K.weights K.basis x y

/-- Complex-conjugate (Hermitian) symmetry of any factorized kernel with real weights. -/
theorem factorizedKernel_conj_symm {X ι : Type*} (s : Finset ι) (c : ι → ℝ) (A : ι → X → ℂ)
    (x y : X) :
    star (factorizedKernel s c A x y) = factorizedKernel s c A y x := by
  simp only [factorizedKernel, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
    starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-- On the reflection-symmetric diagonal `x = y`, a factorized kernel with non-negative weights
    is strictly real and non-negative. -/
theorem factorizedKernel_diag_nonneg {X ι : Type*} (s : Finset ι) (c : ι → ℝ) (A : ι → X → ℂ)
    (hc : ∀ α ∈ s, 0 ≤ c α) (x : X) :
    0 ≤ (factorizedKernel s c A x x).re ∧ (factorizedKernel s c A x x).im = 0 := by
  simp only [factorizedKernel, Complex.re_sum, Complex.im_sum]
  constructor
  · refine Finset.sum_nonneg fun α hα => ?_
    have hre : ((c α : ℂ) * star (A α x) * A α x).re =
        c α * ((A α x).re ^ 2 + (A α x).im ^ 2) := by
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hre]
    exact mul_nonneg (hc α hα) (by positivity)
  · refine Finset.sum_eq_zero fun α _ => ?_
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

/-- **Schur / Hadamard Product Formula**: the pointwise product of two factorized kernels
    is again a factorized kernel over the product index set `s₁ ×ˢ s₂`. -/
theorem factorizedKernel_mul {X ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (c₁ : ι₁ → ℝ) (A₁ : ι₁ → X → ℂ)
    (s₂ : Finset ι₂) (c₂ : ι₂ → ℝ) (A₂ : ι₂ → X → ℂ) (x y : X) :
    factorizedKernel s₁ c₁ A₁ x y * factorizedKernel s₂ c₂ A₂ x y =
      factorizedKernel (s₁ ×ˢ s₂) (fun p => c₁ p.1 * c₂ p.2) (fun p z => A₁ p.1 z * A₂ p.2 z)
        x y := by
  dsimp only [factorizedKernel]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  simp only [Complex.ofReal_mul, star_mul]
  ring

/-- Bundled Schur (pointwise) product of two reflection-positive factorized kernels. -/
def FactorizedKernel.schurMul {X ι₁ ι₂ : Type*}
    (K₁ : FactorizedKernel X ι₁) (K₂ : FactorizedKernel X ι₂) :
    FactorizedKernel X (ι₁ × ι₂) where
  indexSet := K₁.indexSet ×ˢ K₂.indexSet
  weights := fun p => K₁.weights p.1 * K₂.weights p.2
  weights_nonneg := fun p hp => by
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact mul_nonneg (K₁.weights_nonneg p.1 h1) (K₂.weights_nonneg p.2 h2)
  basis := fun p z => K₁.basis p.1 z * K₂.basis p.2 z

@[simp]
theorem FactorizedKernel.schurMul_eval {X ι₁ ι₂ : Type*}
    (K₁ : FactorizedKernel X ι₁) (K₂ : FactorizedKernel X ι₂) (x y : X) :
    (K₁.schurMul K₂).eval x y = K₁.eval x y * K₂.eval x y :=
  (factorizedKernel_mul K₁.indexSet K₁.weights K₁.basis K₂.indexSet K₂.weights K₂.basis x y).symm

/-- Non-negative scalar multiple of a factorized kernel. -/
def FactorizedKernel.smul {X ι : Type*} (a : ℝ) (ha : 0 ≤ a) (K : FactorizedKernel X ι) :
    FactorizedKernel X ι where
  indexSet := K.indexSet
  weights := fun α => a * K.weights α
  weights_nonneg := fun α hα => mul_nonneg ha (K.weights_nonneg α hα)
  basis := K.basis

@[simp]
theorem FactorizedKernel.smul_eval {X ι : Type*} (a : ℝ) (ha : 0 ≤ a)
    (K : FactorizedKernel X ι) (x y : X) :
    (K.smul a ha).eval x y = (a : ℂ) * K.eval x y := by
  simp only [FactorizedKernel.eval, FactorizedKernel.smul, factorizedKernel, Finset.mul_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-- Conical sum of two factorized kernels (disjoint union of index sets `ι₁ ⊕ ι₂`). -/
def FactorizedKernel.add {X ι₁ ι₂ : Type*}
    (K₁ : FactorizedKernel X ι₁) (K₂ : FactorizedKernel X ι₂) :
    FactorizedKernel X (ι₁ ⊕ ι₂) where
  indexSet := K₁.indexSet.disjSum K₂.indexSet
  weights := Sum.elim K₁.weights K₂.weights
  weights_nonneg := fun α hα => by
    rcases Finset.mem_disjSum.mp hα with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact K₁.weights_nonneg a ha
    · exact K₂.weights_nonneg b hb
  basis := Sum.elim K₁.basis K₂.basis

@[simp]
theorem FactorizedKernel.add_eval {X ι₁ ι₂ : Type*}
    (K₁ : FactorizedKernel X ι₁) (K₂ : FactorizedKernel X ι₂) (x y : X) :
    (K₁.add K₂).eval x y = K₁.eval x y + K₂.eval x y := by
  simp [FactorizedKernel.eval, FactorizedKernel.add, factorizedKernel, Finset.sum_disjSum]

/-- Constant unit kernel `K(x, y) = 1`. -/
def FactorizedKernel.one (X : Type*) : FactorizedKernel X PUnit where
  indexSet := {PUnit.unit}
  weights := fun _ => 1
  weights_nonneg := fun _ _ => zero_le_one
  basis := fun _ _ => 1

@[simp]
theorem FactorizedKernel.one_eval (X : Type*) (x y : X) :
    (FactorizedKernel.one X).eval x y = 1 := by
  simp [FactorizedKernel.eval, FactorizedKernel.one, factorizedKernel]

/-- `n`-th pointwise power of a factorized kernel, indexed by `Fin n → ι`. -/
def FactorizedKernel.pow {X ι : Type*} [DecidableEq ι] (K : FactorizedKernel X ι) (n : ℕ) :
    FactorizedKernel X (Fin n → ι) where
  indexSet := Fintype.piFinset (fun _ : Fin n => K.indexSet)
  weights := fun f => ∏ i : Fin n, K.weights (f i)
  weights_nonneg := fun f hf => by
    refine Finset.prod_nonneg fun i _ => K.weights_nonneg (f i) ?_
    exact (Fintype.mem_piFinset.mp hf) i
  basis := fun f z => ∏ i : Fin n, K.basis (f i) z

@[simp]
theorem FactorizedKernel.pow_eval {X ι : Type*} [DecidableEq ι]
    (K : FactorizedKernel X ι) (n : ℕ) (x y : X) :
    (K.pow n).eval x y = (K.eval x y) ^ n := by
  simp only [FactorizedKernel.eval, FactorizedKernel.pow, factorizedKernel]
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib]

/-- **Osterwalder–Seiler Truncated Exponential Kernel**:
    the `M`-th Taylor truncation `∑_{n=0}^M (1 / n!) K(x, y)^n` of `exp(K(x, y))`
    is an exact factorized reflection-positive kernel with non-negative weights. -/
def FactorizedKernel.expTrunc {X ι : Type*} [DecidableEq ι]
    (K : FactorizedKernel X ι) (M : ℕ) :
    FactorizedKernel X ((n : Fin (M + 1)) × (Fin n.1 → ι)) where
  indexSet := Finset.univ.sigma (fun n : Fin (M + 1) => (K.pow n.1).indexSet)
  weights := fun p => ((p.1.1.factorial : ℝ)⁻¹) * (K.pow p.1.1).weights p.2
  weights_nonneg := fun p hp => by
    rcases Finset.mem_sigma.mp hp with ⟨_, h2⟩
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    exact (K.pow p.1.1).weights_nonneg p.2 h2
  basis := fun p z => (K.pow p.1.1).basis p.2 z

theorem FactorizedKernel.expTrunc_eval {X ι : Type*} [DecidableEq ι]
    (K : FactorizedKernel X ι) (M : ℕ) (x y : X) :
    (K.expTrunc M).eval x y =
      ∑ n ∈ Finset.range (M + 1), (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (K.eval x y) ^ n := by
  dsimp only [FactorizedKernel.eval, FactorizedKernel.expTrunc, factorizedKernel]
  rw [Finset.sum_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun n => ∑ f ∈ (K.pow n).indexSet,
    (((n.factorial : ℝ)⁻¹ * (K.pow n).weights f : ℝ) : ℂ) *
      star ((K.pow n).basis f x) * (K.pow n).basis f y)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpow : (∑ α ∈ K.indexSet, (K.weights α : ℂ) * star (K.basis α x) * K.basis α y) ^ n =
      ∑ f ∈ (K.pow n).indexSet,
        ((K.pow n).weights f : ℂ) * star ((K.pow n).basis f x) * (K.pow n).basis f y :=
    (K.pow_eval n x y).symm
  rw [hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Complex.ofReal_mul]
  ring

/-! ## 2. Exact `SU(N)` Wilson Plaquette Crossing Kernel Across `t = 0` -/

/-- For `U ∈ SU(N)`, the group inverse matrix equals its conjugate transpose `star U.1`. -/
lemma sun_inv_val_eq_star {N : ℕ} (U : SUN N) : (U⁻¹).1 = star U.1 := by
  have hL : star U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have hR : U.1 * (U⁻¹).1 = 1 := by
    have hmul : (U * U⁻¹).1 = (1 : SUN N).1 := congrArg Subtype.val (mul_inv_cancel U)
    exact hmul
  calc
    (U⁻¹).1 = (1 : Matrix (Fin N) (Fin N) ℂ) * (U⁻¹).1 := by rw [one_mul]
    _ = (star U.1 * U.1) * (U⁻¹).1 := by rw [hL]
    _ = star U.1 * (U.1 * (U⁻¹).1) := by rw [Matrix.mul_assoc]
    _ = star U.1 * 1 := by rw [hR]
    _ = star U.1 := by rw [mul_one]

/-- The fundamental `SU(N)` link-crossing kernel `Tr(U_-⁻¹ U_+)` is an exact factorized kernel
    indexed by matrix entries `(j, i) ∈ Fin N × Fin N` with unit weights `c = 1`. -/
def sunTraceKernel (N : ℕ) : FactorizedKernel (SUN N) (Fin N × Fin N) where
  indexSet := Finset.univ
  weights := fun _ => 1
  weights_nonneg := fun _ _ => zero_le_one
  basis := fun p U => U.1 p.1 p.2

theorem sunTraceKernel_eval {N : ℕ} (U_minus U_plus : SUN N) :
    (sunTraceKernel N).eval U_minus U_plus = Matrix.trace ((U_minus⁻¹).1 * U_plus.1) := by
  rw [sun_inv_val_eq_star]
  simp only [FactorizedKernel.eval, sunTraceKernel, factorizedKernel, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.star_apply, Complex.ofReal_one, one_mul]
  rw [Fintype.sum_prod_type_right]

/-- Conjugate `SU(N)` link-crossing kernel `conj(Tr(U_-⁻¹ U_+))` as a factorized kernel. -/
def sunConjTraceKernel (N : ℕ) : FactorizedKernel (SUN N) (Fin N × Fin N) where
  indexSet := Finset.univ
  weights := fun _ => 1
  weights_nonneg := fun _ _ => zero_le_one
  basis := fun p U => star (U.1 p.1 p.2)

theorem sunConjTraceKernel_eval {N : ℕ} (U_minus U_plus : SUN N) :
    (sunConjTraceKernel N).eval U_minus U_plus = star (Matrix.trace ((U_minus⁻¹).1 * U_plus.1)) := by
  rw [← sunTraceKernel_eval U_minus U_plus]
  simp only [FactorizedKernel.eval, sunConjTraceKernel, sunTraceKernel, factorizedKernel,
    star_sum, star_mul, Complex.ofReal_one, one_mul, star_star]
  refine Finset.sum_congr rfl fun p _ => by ring

/-- The Wilson plaquette crossing exponent `((β / N) Re Tr(U_-⁻¹ U_+))` for `β ≥ 0`
    is an exact factorized reflection-positive kernel on `SU(N) × SU(N)`. -/
def sunWilsonPlaquetteKernel (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    FactorizedKernel (SUN N) ((Fin N × Fin N) ⊕ (Fin N × Fin N)) :=
  ((sunTraceKernel N).add (sunConjTraceKernel N)).smul
    (β / (2 * (N : ℝ))) (div_nonneg hβ (by positivity))

theorem sunWilsonPlaquetteKernel_eval {N : ℕ} (β : ℝ) (hβ : 0 ≤ β) (U_minus U_plus : SUN N) :
    (sunWilsonPlaquetteKernel N β hβ).eval U_minus U_plus =
      (((β / (N : ℝ)) * (Matrix.trace ((U_minus⁻¹).1 * U_plus.1)).re : ℝ) : ℂ) := by
  unfold sunWilsonPlaquetteKernel
  rw [FactorizedKernel.smul_eval, FactorizedKernel.add_eval, sunTraceKernel_eval,
    sunConjTraceKernel_eval, Complex.star_def, Complex.add_conj]
  push_cast
  ring

/-! ## 3. Measure-Theoretic Fubini Factorized Reflection Positivity (`YM-P01`) -/

/-- **Gap YM-P01 — Osterwalder–Seiler Factorized Lattice Reflection Positivity**:
    For any `SFinite` measure `μ` on the half-lattice configuration space `X`, non-negative
    coupling weights `c_α ≥ 0` (`α ∈ s`), real half-lattice Boltzmann weight `w : X → ℝ`,
    half-lattice observable `F : X → ℂ`, and boundary observables `A : ι → X → ℂ` satisfying
    `Integrable (fun x => w x • (F x * A α x)) μ` for all `α ∈ s`, the product-space OS
    expectation integral across the `t = 0` hyperplane:
      `I = ∫ p : X × X, w(p.1) w(p.2) star(F(p.1)) F(p.2) K(p.1, p.2) ∂(μ.prod μ)`
    (1) factorizes via Fubini's theorem into
        `∑ α ∈ s, (c α : ℂ) * (∫ x, w(x) star(F(x)) star(A α x) ∂μ) * (∫ y, w(y) F(y) A α y ∂μ)`,
    (2) has non-negative real part `0 ≤ I.re`, and
    (3) has vanishing imaginary part `I.im = 0`. -/
def Stmt_FactorizedReflectionPositivity : Prop :=
  ∀ (X ι : Type) [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (s : Finset ι) (c : ι → ℝ) (w : X → ℝ) (F : X → ℂ) (A : ι → X → ℂ),
    (∀ α ∈ s, 0 ≤ c α) →
    (∀ α ∈ s, Integrable (fun x => w x • (F x * A α x)) μ) →
    let I : ℂ :=
      ∫ p : X × X,
        (w p.1 : ℂ) * (w p.2 : ℂ) * star (F p.1) * F p.2 * factorizedKernel s c A p.1 p.2
          ∂(μ.prod μ)
    I = (∑ α ∈ s, (c α : ℂ) *
          (∫ x, (w x : ℂ) * star (F x) * star (A α x) ∂μ) *
          (∫ y, (w y : ℂ) * F y * A α y ∂μ)) ∧
    0 ≤ I.re ∧ I.im = 0

/-- Helper: `star` preserves Bochner integrability of `ℂ`-valued functions. -/
lemma integrable_star_complex {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : Integrable f μ) : Integrable (fun x => star (f x)) μ := by
  have h := (Complex.conjCLE.toContinuousLinearMap).integrable_comp hf
  simpa [Complex.star_def, Function.comp_def] using h

/-- Helper: Bochner integral commutes with `star` on `ℂ`. -/
lemma integral_star_complex {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    ∫ x, star (f x) ∂μ = star (∫ x, f x ∂μ) := by
  simpa [Complex.star_def] using (integral_conj (μ := μ) (f := f))

/-- Exact Fubini factorization identity for the OS product-space integral with a factorized
    interaction kernel `K(x, y) = ∑ α ∈ s, c_α star(A_α(x)) A_α(y)`. -/
theorem factorized_os_integral_eq_sum {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (s : Finset ι) (c : ι → ℝ) (w : X → ℝ) (F : X → ℂ) (A : ι → X → ℂ)
    (h_int : ∀ α ∈ s, Integrable (fun x => w x • (F x * A α x)) μ) :
    (∫ p : X × X,
      (w p.1 : ℂ) * (w p.2 : ℂ) * star (F p.1) * F p.2 * factorizedKernel s c A p.1 p.2
        ∂(μ.prod μ)) =
    ∑ α ∈ s, (c α : ℂ) *
      (∫ x, (w x : ℂ) * star (F x) * star (A α x) ∂μ) *
      (∫ y, (w y : ℂ) * F y * A α y ∂μ) := by
  let g : ι → X → ℂ := fun α x => (w x : ℂ) * F x * A α x
  have hg_int : ∀ α ∈ s, Integrable (g α) μ := by
    intro α hα
    convert h_int α hα using 1
    ext x
    simp [g, Complex.real_smul, mul_assoc]
  have hstar_g : ∀ α x, star (g α x) = (w x : ℂ) * star (F x) * star (A α x) := by
    intro α x
    simp only [g, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hrew :
      (fun p : X × X =>
        (w p.1 : ℂ) * (w p.2 : ℂ) * star (F p.1) * F p.2 * factorizedKernel s c A p.1 p.2) =
      (fun p : X × X => ∑ α ∈ s, (c α : ℂ) * (star (g α p.1) * g α p.2)) := by
    ext p
    simp only [factorizedKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hstar_g α p.1]
    simp only [g]
    ring
  rw [hrew, integral_finsetSum s]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_const_mul, integral_prod_mul (f := fun x => star (g α x)) (g := g α), mul_assoc]
    simp_rw [hstar_g]
    rfl
  · intro α hα
    have h1 : Integrable (fun x => star (g α x)) μ := integrable_star_complex (hg_int α hα)
    exact (h1.mul_prod (hg_int α hα)).const_mul (c α : ℂ)

/-- Explicit sum-of-squared-norms identity and reality of the OS product-space inner product. -/
theorem factorized_os_integral_re_im {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (s : Finset ι) (c : ι → ℝ) (w : X → ℝ) (F : X → ℂ) (A : ι → X → ℂ)
    (h_int : ∀ α ∈ s, Integrable (fun x => w x • (F x * A α x)) μ) :
    (∫ p : X × X,
      (w p.1 : ℂ) * (w p.2 : ℂ) * star (F p.1) * F p.2 * factorizedKernel s c A p.1 p.2
        ∂(μ.prod μ)).re =
      ∑ α ∈ s, c α * ‖∫ y, (w y : ℂ) * F y * A α y ∂μ‖ ^ 2 ∧
    (∫ p : X × X,
      (w p.1 : ℂ) * (w p.2 : ℂ) * star (F p.1) * F p.2 * factorizedKernel s c A p.1 p.2
        ∂(μ.prod μ)).im = 0 := by
  rw [factorized_os_integral_eq_sum μ s c w F A h_int]
  have hconj_int : ∀ α,
      (∫ x, (w x : ℂ) * star (F x) * star (A α x) ∂μ) =
        star (∫ y, (w y : ℂ) * F y * A α y ∂μ) := by
    intro α
    rw [← integral_star_complex]
    congr 1
    ext x
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hconj_int]
  simp only [Complex.re_sum, Complex.im_sum]
  constructor
  · refine Finset.sum_congr rfl fun α _ => ?_
    set z : ℂ := ∫ y, (w y : ℂ) * F y * A α y ∂μ
    have hmul : (c α : ℂ) * star z * z = ((c α * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hmul, Complex.ofReal_re]
  · refine Finset.sum_eq_zero fun α _ => ?_
    set z : ℂ := ∫ y, (w y : ℂ) * F y * A α y ∂μ
    have hmul : (c α : ℂ) * star z * z = ((c α * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hmul, Complex.ofReal_im]

/-- Bundled Osterwalder–Seiler reflection positivity for any `FactorizedKernel X ι`. -/
theorem FactorizedKernel.os_reflection_positivity {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (K : FactorizedKernel X ι)
    (w : X → ℝ) (F : X → ℂ)
    (h_int : ∀ α ∈ K.indexSet, Integrable (fun x => w x • (F x * K.basis α x)) μ) :
    let I : ℂ :=
      ∫ p : X × X,
        (w p.1 : ℂ) * (w p.2 : ℂ) * star (F p.1) * F p.2 * K.eval p.1 p.2 ∂(μ.prod μ)
    0 ≤ I.re ∧ I.im = 0 := by
  dsimp only [FactorizedKernel.eval]
  obtain ⟨hre, him⟩ := factorized_os_integral_re_im μ K.indexSet K.weights w F K.basis h_int
  refine ⟨?_, him⟩
  rw [hre]
  exact Finset.sum_nonneg fun α hα => mul_nonneg (K.weights_nonneg α hα) (sq_nonneg _)

/-- **Direct Application to 4D `SU(N)` Wilson Lattice Gauge Theory**:
    Every finite Taylor truncation `∑_{n=0}^M (1 / n!) ((β / N) Re Tr(U_-⁻¹ U_+))^n`
    of the Boltzmann weight across a `t = 0` crossing plaquette is reflection-positive
    for any `SFinite` measure `μ` on `SU(N)` (in particular, normalized Haar measure). -/
theorem sunPlaquette_expTrunc_reflection_positive {N : ℕ} [MeasurableSpace (SUN N)]
    (μ : Measure (SUN N)) [SFinite μ] (β : ℝ) (hβ : 0 ≤ β) (M : ℕ)
    (w : SUN N → ℝ) (F : SUN N → ℂ)
    (h_int : ∀ α ∈ ((sunWilsonPlaquetteKernel N β hβ).expTrunc M).indexSet,
      Integrable (fun U => w U • (F U * ((sunWilsonPlaquetteKernel N β hβ).expTrunc M).basis α U))
        μ) :
    let I : ℂ :=
      ∫ p : SUN N × SUN N,
        (w p.1 : ℂ) * (w p.2 : ℂ) * star (F p.1) * F p.2 *
          (∑ n ∈ Finset.range (M + 1),
            (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
              (((β / (N : ℝ)) * (Matrix.trace ((p.1⁻¹).1 * p.2.1)).re : ℝ) : ℂ) ^ n)
        ∂(μ.prod μ)
    0 ≤ I.re ∧ I.im = 0 := by
  have hK := ((sunWilsonPlaquetteKernel N β hβ).expTrunc M).os_reflection_positivity μ w F h_int
  have hEq :
      (∫ p : SUN N × SUN N,
        (w p.1 : ℂ) * (w p.2 : ℂ) * star (F p.1) * F p.2 *
          (∑ n ∈ Finset.range (M + 1),
            (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
              (((β / (N : ℝ)) * (Matrix.trace ((p.1⁻¹).1 * p.2.1)).re : ℝ) : ℂ) ^ n)
        ∂(μ.prod μ)) =
      (∫ p : SUN N × SUN N,
        (w p.1 : ℂ) * (w p.2 : ℂ) * star (F p.1) * F p.2 *
          ((sunWilsonPlaquetteKernel N β hβ).expTrunc M).eval p.1 p.2
        ∂(μ.prod μ)) := by
    congr 1
    ext p
    rw [FactorizedKernel.expTrunc_eval, sunWilsonPlaquetteKernel_eval]
  dsimp only
  rw [hEq]
  exact hK

/-! ## 4. OS Reflection-Positive Forms & Cauchy–Schwarz / Chessboard Estimate (`YM-P02`) -/

/-- An Osterwalder–Schrader reflection-positive sesquilinear pairing
    `B(F, G) = ⟨Θ F, G⟩_OS` on complex-valued half-lattice observables `X → ℂ`. -/
structure ReflectionPositiveForm (X : Type*) where
  B : (X → ℂ) → (X → ℂ) → ℂ
  add_left : ∀ F G H, B (F + G) H = B F H + B G H
  smul_left : ∀ (a : ℂ) F G, B (a • F) G = star a * B F G
  smul_right : ∀ (a : ℂ) F G, B F (a • G) = a * B F G
  conj_symm : ∀ F G, star (B F G) = B G F
  os_pos : ∀ F, 0 ≤ (B F F).re ∧ (B F F).im = 0

/-- **Gap YM-P02 — OS Reflection-Positive Cauchy–Schwarz & 2-Step Chessboard Estimate**:
    For any reflection-positive sesquilinear pairing `B : (X → ℂ) → (X → ℂ) → ℂ`
    on half-lattice observables, every pair `F, G : X → ℂ` obeys the 2-step chessboard bound
      `‖B F G‖ ^ 2 ≤ (B F F).re * (B G G).re`. -/
def Stmt_OSChessboardCauchySchwarz : Prop :=
  ∀ (X : Type) (B : (X → ℂ) → (X → ℂ) → ℂ),
    (∀ F G H, B (F + G) H = B F H + B G H) →
    (∀ (a : ℂ) F G, B (a • F) G = star a * B F G) →
    (∀ (a : ℂ) F G, B F (a • G) = a * B F G) →
    (∀ F G, star (B F G) = B G F) →
    (∀ F, 0 ≤ (B F F).re ∧ (B F F).im = 0) →
    ∀ F G : X → ℂ, ‖B F G‖ ^ 2 ≤ (B F F).re * (B G G).re

/-- Right-additivity derived from left-additivity and Hermitian conjugate symmetry. -/
lemma ReflectionPositiveForm.add_right {X : Type*} (R : ReflectionPositiveForm X)
    (F G H : X → ℂ) : R.B F (G + H) = R.B F G + R.B F H := by
  have h := congrArg star (R.add_left G H F)
  simpa only [star_add, R.conj_symm] using h

/-- **OS Cauchy–Schwarz / 2-Step Chessboard Estimate** for any `ReflectionPositiveForm X`. -/
theorem ReflectionPositiveForm.cauchy_schwarz {X : Type*} (R : ReflectionPositiveForm X)
    (F G : X → ℂ) :
    ‖R.B F G‖ ^ 2 ≤ (R.B F F).re * (R.B G G).re := by
  set α : ℝ := (R.B F F).re
  set γ : ℝ := (R.B G G).re
  set z : ℂ := R.B F G
  set β : ℝ := ‖z‖ ^ 2
  have hα : 0 ≤ α := (R.os_pos F).1
  have hγ : 0 ≤ γ := (R.os_pos G).1
  have hFF : R.B F F = (α : ℂ) := Complex.ext rfl (R.os_pos F).2
  have hGG : R.B G G = (γ : ℂ) := Complex.ext rfl (R.os_pos G).2
  have hGF : R.B G F = star z := (R.conj_symm F G).symm
  have hquad : ∀ t : ℝ, 0 ≤ α * (t * t) + (-2 * β) * t + (β * γ) := by
    intro t
    let H : X → ℂ := (t : ℂ) • F + (-star z) • G
    have hpos : 0 ≤ (R.B H H).re := (R.os_pos H).1
    have hexpand : R.B H H =
        (t : ℂ) * (t : ℂ) * (α : ℂ) +
        (t : ℂ) * (-star z) * z +
        star (-star z) * (t : ℂ) * star z +
        star (-star z) * (-star z) * (γ : ℂ) := by
      simp only [H, R.add_left, R.add_right, R.smul_left, R.smul_right, hFF, hGG, hGF,
        Complex.star_def, Complex.conj_ofReal]
      ring
    have hz_norm : star z * z = (β : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      simp [β]
    have hz_norm' : z * star z = (β : ℂ) := by
      rw [mul_comm, hz_norm]
    have hval : R.B H H = ((α * (t * t) + (-2 * β) * t + β * γ : ℝ) : ℂ) := by
      rw [hexpand]
      have h1 : (t : ℂ) * (-star z) * z = -((t : ℂ) * (β : ℂ)) := by
        rw [mul_neg, neg_mul, mul_assoc, hz_norm]
      have h2 : star (-star z) * (t : ℂ) * star z = -((t : ℂ) * (β : ℂ)) := by
        rw [star_neg, star_star]
        calc
          -z * (t : ℂ) * star z = -((t : ℂ) * (z * star z)) := by ring
          _ = -((t : ℂ) * (β : ℂ)) := by rw [hz_norm']
      have h3 : star (-star z) * (-star z) * (γ : ℂ) = (β : ℂ) * (γ : ℂ) := by
        rw [star_neg, star_star, neg_mul_neg, hz_norm']
      rw [h1, h2, h3]
      push_cast
      ring
    rw [hval, Complex.ofReal_re] at hpos
    exact hpos
  by_cases hβ : β = 0
  · rw [hβ]
    exact mul_nonneg hα hγ
  · have hβ_pos : 0 < β := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hβ)
    have hdisc : discrim α (-2 * β) (β * γ) ≤ 0 := discrim_le_zero hquad
    simp only [discrim] at hdisc
    nlinarith

/-- Square-root form of the 2-step OS Chessboard Estimate:
    `‖R.B F G‖ ≤ √(R.B F F).re * √(R.B G G).re`. -/
theorem ReflectionPositiveForm.chessboard_sqrt {X : Type*} (R : ReflectionPositiveForm X)
    (F G : X → ℂ) :
    ‖R.B F G‖ ≤ Real.sqrt (R.B F F).re * Real.sqrt (R.B G G).re := by
  have hcs := R.cauchy_schwarz F G
  have h1 : 0 ≤ (R.B F F).re := (R.os_pos F).1
  have h2 : 0 ≤ (R.B G G).re := (R.os_pos G).1
  rw [← Real.sqrt_mul h1]
  exact Real.le_sqrt_of_sq_le hcs

/-- **OS Null-Space Orthogonality**: if an observable `F` has zero OS norm `(B F F).re = 0`,
    then `B F G = 0` and `B G F = 0` for every observable `G`. -/
theorem ReflectionPositiveForm.eq_zero_of_norm_zero {X : Type*} (R : ReflectionPositiveForm X)
    {F : X → ℂ} (hF : (R.B F F).re = 0) (G : X → ℂ) :
    R.B F G = 0 ∧ R.B G F = 0 := by
  have hcs := R.cauchy_schwarz F G
  rw [hF, zero_mul] at hcs
  have hnorm : ‖R.B F G‖ = 0 := by nlinarith [norm_nonneg (R.B F G)]
  have hFG : R.B F G = 0 := norm_eq_zero.mp hnorm
  refine ⟨hFG, ?_⟩
  rw [← R.conj_symm, hFG, star_zero]

/-- **OS Null-Space Subspace Closure** (basis for the Osterwalder–Schrader quotient
    `H_OS = Completion(A_+ / N)`): the OS null space `{F | (B F F).re = 0}` is closed
    under addition and complex scalar multiplication. -/
theorem ReflectionPositiveForm.null_space_add {X : Type*} (R : ReflectionPositiveForm X)
    {F G : X → ℂ} (hF : (R.B F F).re = 0) (hG : (R.B G G).re = 0) :
    (R.B (F + G) (F + G)).re = 0 := by
  have hFG := (R.eq_zero_of_norm_zero hF G).1
  have hGF := (R.eq_zero_of_norm_zero hF G).2
  have hFF : R.B F F = 0 := Complex.ext hF (R.os_pos F).2
  have hGG : R.B G G = 0 := Complex.ext hG (R.os_pos G).2
  simp [R.add_left, R.add_right, hFF, hGG, hFG, hGF]

theorem ReflectionPositiveForm.null_space_smul {X : Type*} (R : ReflectionPositiveForm X)
    (a : ℂ) {F : X → ℂ} (hF : (R.B F F).re = 0) :
    (R.B (a • F) (a • F)).re = 0 := by
  have hFF : R.B F F = 0 := Complex.ext hF (R.os_pos F).2
  simp [R.smul_left, R.smul_right, hFF]

/-! ## 5. Concrete Realization: Factorized Kernel Form on Finite Configuration Sets -/

/-- Any `FactorizedKernel X ι` and real half-lattice Boltzmann weight `w : X → ℝ` induce a
    canonical `ReflectionPositiveForm X` on any finite configuration space `Ω : Finset X`. -/
def FactorizedKernel.toFiniteReflectionPositiveForm {X ι : Type*}
    (K : FactorizedKernel X ι) (Ω : Finset X) (w : X → ℝ) :
    ReflectionPositiveForm X where
  B := fun F G =>
    ∑ x ∈ Ω, ∑ y ∈ Ω, (w x : ℂ) * (w y : ℂ) * star (F x) * G y * K.eval x y
  add_left := fun F G H => by
    simp only [Pi.add_apply, star_add, mul_add, add_mul, Finset.sum_add_distrib]
  smul_left := fun a F G => by
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  smul_right := fun a F G => by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  conj_symm := fun F G => by
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hK := factorizedKernel_conj_symm K.indexSet K.weights K.basis y x
    simp only [FactorizedKernel.eval, Complex.star_def] at hK ⊢
    rw [hK]
    ring
  os_pos := fun F => by
    have hfact :
        (∑ x ∈ Ω, ∑ y ∈ Ω, (w x : ℂ) * (w y : ℂ) * star (F x) * F y * K.eval x y) =
        ∑ α ∈ K.indexSet, (K.weights α : ℂ) *
          star (∑ x ∈ Ω, (w x : ℂ) * F x * K.basis α x) *
          (∑ y ∈ Ω, (w y : ℂ) * F y * K.basis α y) := by
      simp only [FactorizedKernel.eval, factorizedKernel, Finset.mul_sum, Finset.sum_mul,
        star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
      trans ∑ x ∈ Ω, ∑ α ∈ K.indexSet, ∑ y ∈ Ω,
          (w x : ℂ) * (w y : ℂ) * (starRingEnd ℂ) (F x) * F y *
            ((K.weights α : ℂ) * (starRingEnd ℂ) (K.basis α x) * K.basis α y)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        ring
    rw [hfact]
    simp only [Complex.re_sum, Complex.im_sum]
    constructor
    · refine Finset.sum_nonneg fun α hα => ?_
      set z : ℂ := ∑ y ∈ Ω, (w y : ℂ) * F y * K.basis α y
      have hmul : (K.weights α : ℂ) * star z * z = ((K.weights α * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hmul, Complex.ofReal_re]
      exact mul_nonneg (K.weights_nonneg α hα) (sq_nonneg _)
    · refine Finset.sum_eq_zero fun α _ => ?_
      set z : ℂ := ∑ y ∈ Ω, (w y : ℂ) * F y * K.basis α y
      have hmul : (K.weights α : ℂ) * star z * z = ((K.weights α * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hmul, Complex.ofReal_im]

end YangMillsMassGap.Research.LatticeRP
