import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LatticeAnimals
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.LatticeSchwingerDyson
import YangMillsMassGap.Research.MultiLinkLoopEq
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.WilsonHessianBakryEmery
import YangMillsMassGap.Research.SUNHaarPoincareTensor
import YangMillsMassGap.Research.DobrushinUniqueness
import YangMillsMassGap.Research.ZegarlinskiDobrushinLSI
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Ostrowski–Reich Gauss–Seidel Identity & Zero-Loss Otto–Reznikoff LSI Tensorization (`YM-W810`)

This module establishes the completely PDE-free, zero-loss Otto–Reznikoff Logarithmic Sobolev
Inequality tensorization engine for 4D `SU(N)` Wilson lattice gauge theory (`N ≥ 2`) on every
finite time-reflection-symmetric box `Λ : SymmetricBox`:

1. **Exact Ostrowski–Reich Gauss–Seidel Matrix Identity**:
   For any symmetric nonnegative zero-diagonal matrix `C : Matrix (Fin M) (Fin M) ℝ` with row
   sums bounded by `γ < 1`, decomposing `C = L + U` into strictly lower-triangular `L` and
   strictly upper-triangular `U` (`Uᵀ = L`), setting `A = I - C`, `A⁻¹ = ∑' r, C^r ≥ 0`,
   `(I - L)⁻¹ = ∑_{r < M} L^r ≥ 0`, and `P = U (I - L)⁻¹`, proves the exact bilinear and
   quadratic identities
   `⟨x, A⁻¹ y⟩ - ⟨P x, A⁻¹ P y⟩ = ⟨z_x, z_y⟩` (`(I - L) z_x = x`, `(I - L) z_y = y`),
   the Schur upper bound `⟨x, A⁻¹ x⟩ ≤ (1 - γ)⁻¹ ‖x‖₂²`, and the exact coordinate-wise
   Gauss–Seidel upper-envelope invariant `w^{(k)}_k = z_k`, `w^{(M)} = P x`.
2. **Single-Link Conditional Wilson Measure, Entropy Decomposition & Single-Link Holley–Stroock**:
   Constructs `singleLinkCondMeasure N β Λ i U` matching `DobrushinUniqueness.singleLinkKernel`,
   proves `boxWilsonMeasure` invariance and the exact entropy chain rule
   `Ent_μ(h) = E_μ[Ent_{μ_i}(h)] + Ent_μ(Π_i h)`, and establishes bidirectional single-link
   Holley–Stroock perturbation with sharp 6-plaquette factor `exp(-12 β)`.
3. **Single-Link Herbst Concentration & 4-Line Donsker–Varadhan Covariance Bound**:
   Derives single-link Herbst sub-Gaussian MGF bounds for any probability measure on `SUN N`
   satisfying LSI(`ρ₁`) and combines with Donsker–Varadhan to prove
   `|Cov_{μ_i}(ψ, f²)| ≤ (2 κ / ρ₁) √(Π_i(f²)) √(Π_i(Γ_i(f)))` whenever `Γ_i(ψ) ≤ κ²`.
4. **Exact 4D Cross-Hessian Row Sum `≤ 9 β / N` & Single-Step Gradient Contraction**:
   Polarizes `WilsonHessianBakryEmery.wilsonActionHessian` across distinct links `i ≠ j`,
   applies `plaquette_eq_of_two_shared_links` and `abs_re_trace_mul_mul_sun_le` to prove
   `Γ_i(D_{j, X_j} H_i) ≤ (β / (2 N))²` on the `18` link neighbors (row sum `≤ 9 β / N`),
   and proves the exact `L²(μ)` vector update
   `x_j(√(Π_i(f²))) ≤ (1 - δ_{ij}) x_j(f) + (κ_{ij} / ρ₁) x_i(f)`.
5. **Zero-Loss Otto–Reznikoff Tensorization (`ρ_eff = ρ₁ - 9 β / N`) — Zero Product-Box PDEs**:
   Telescopes over full Glauber sweeps using the Ostrowski–Reich quadratic identity, kills the
   tail via reverse single-link Holley–Stroock + finite-box Holley–Stroock, and proves
   `SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) (ρ₁ - 9 β / N)` (plus volume-uniform Poincaré
   and Herbst MGF/Chernoff concentration) whenever `HasUniformSingleLinkCondLSI N β Λ ρ₁` holds
   with `9 β / N < ρ₁`, together with the immediate Tier-1 upgrade from `SatisfiesSingleLinkLSI`.
-/

noncomputable section

open scoped BigOperators ENNReal Matrix
open MeasureTheory Filter Topology YangMillsMassGap

namespace YangMillsMassGap.Research.OstrowskiReichOttoReznikoffLSI

open ChatterjeeRecursion BakryEmerySUN MultiLinkLoopEq LatticeAnimals
open YangMillsMassGap.Research.SUNHaarPoincareTensor
open YangMillsMassGap.Research.ZegarlinskiDobrushinLSI
open YangMillsMassGap.Research.DobrushinUniqueness

/-! ## 1. Exact Ostrowski–Reich Gauss–Seidel Matrix Theory -/

/-- Standard Euclidean dot product on `Fin M → ℝ`. -/
def dotVec {M : ℕ} (x y : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, x i * y i

lemma dotVec_add_left {M : ℕ} (x₁ x₂ y : Fin M → ℝ) :
    dotVec (x₁ + x₂) y = dotVec x₁ y + dotVec x₂ y := by
  unfold dotVec
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotVec_sub_left {M : ℕ} (x₁ x₂ y : Fin M → ℝ) :
    dotVec (x₁ - x₂) y = dotVec x₁ y - dotVec x₂ y := by
  unfold dotVec
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dotVec_add_right {M : ℕ} (x y₁ y₂ : Fin M → ℝ) :
    dotVec x (y₁ + y₂) = dotVec x y₁ + dotVec x y₂ := by
  unfold dotVec
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dotVec_sub_right {M : ℕ} (x y₁ y₂ : Fin M → ℝ) :
    dotVec x (y₁ - y₂) = dotVec x y₁ - dotVec x y₂ := by
  unfold dotVec
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dotVec_self_eq_sum_sq {M : ℕ} (x : Fin M → ℝ) :
    dotVec x x = ∑ i : Fin M, (x i) ^ 2 := by
  unfold dotVec
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

/-- Adjoint identity for real matrix-vector multiplication: `⟨B x, y⟩ = ⟨x, Bᵀ y⟩`. -/
lemma dotVec_mulVec_left {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (x y : Fin M → ℝ) :
    dotVec (B *ᵥ x) y = dotVec x (Bᵀ *ᵥ y) := by
  unfold dotVec
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Strictly lower-triangular part `L` of a matrix `C`: `L i j = C i j` if `j < i`, else `0`. -/
def strictlyLower {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j => if j < i then C i j else 0

/-- Strictly upper-triangular part `U` of a matrix `C`: `U i j = C i j` if `i < j`, else `0`. -/
def strictlyUpper {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j => if i < j then C i j else 0

lemma strictlyLower_add_strictlyUpper {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ}
    (hdiag : ∀ i, C i i = 0) :
    strictlyLower C + strictlyUpper C = C := by
  ext i j
  simp only [Matrix.add_apply, strictlyLower, strictlyUpper, Matrix.of_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hnot : ¬ j < i := not_lt.mpr hlt.le
    simp [hlt, hnot]
  · simp [hdiag i]
  · have hnot : ¬ i < j := not_lt.mpr hgt.le
    simp [hgt, hnot]

lemma strictlyUpper_transpose_eq_strictlyLower {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ}
    (hsymm : Cᵀ = C) :
    (strictlyUpper C)ᵀ = strictlyLower C := by
  ext i j
  simp only [Matrix.transpose_apply, strictlyUpper, strictlyLower, Matrix.of_apply]
  have hji : C j i = C i j := by
    have := congrFun (congrFun hsymm i) j
    simpa [Matrix.transpose_apply] using this
  rw [hji]

lemma strictlyLower_nonneg {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ}
    (hnn : ∀ i j, 0 ≤ C i j) (i j : Fin M) :
    0 ≤ strictlyLower C i j := by
  simp only [strictlyLower, Matrix.of_apply]
  split_ifs
  · exact hnn i j
  · exact le_rfl

lemma strictlyUpper_nonneg {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ}
    (hnn : ∀ i j, 0 ≤ C i j) (i j : Fin M) :
    0 ≤ strictlyUpper C i j := by
  simp only [strictlyUpper, Matrix.of_apply]
  split_ifs
  · exact hnn i j
  · exact le_rfl

/-- Nilpotency band invariant for powers of a strictly lower-triangular matrix:
    `(L ^ r) i j = 0` whenever `(i : ℕ) < (j : ℕ) + r`. -/
lemma strictlyLower_pow_eq_zero_of_lt {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) :
    ∀ (r : ℕ) (i j : Fin M), (i : ℕ) < (j : ℕ) + r → (strictlyLower C ^ r) i j = 0
  | 0, i, j, hlt => by
      have hne : i ≠ j := fun h => by subst h; omega
      simp [Matrix.one_apply, hne]
  | r + 1, i, j, hlt => by
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k < i
      · have hkj : (k : ℕ) < (j : ℕ) + r := by
          have hki' : (k : ℕ) < (i : ℕ) := hki
          omega
        rw [strictlyLower_pow_eq_zero_of_lt C r k j hkj, mul_zero]
      · simp [strictlyLower, hki]

lemma strictlyLower_pow_eq_zero {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) :
    strictlyLower C ^ M = 0 := by
  ext i j
  exact strictlyLower_pow_eq_zero_of_lt C M i j (by omega)

/-- Exact finite-sum inverse `(I - L)⁻¹ = ∑_{r < M} L^r` of a strictly lower-triangular matrix. -/
def strictLowerInv {M : ℕ} (L : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  ∑ r ∈ Finset.range M, L ^ r

lemma matrix_pow_nonneg {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} (hnn : ∀ i j, 0 ≤ B i j) :
    ∀ (r : ℕ) (i j : Fin M), 0 ≤ (B ^ r) i j
  | 0, i, j => by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | r + 1, i, j => by
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hnn i k) (matrix_pow_nonneg hnn r k j)

lemma strictLowerInv_nonneg {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ}
    (hnn : ∀ i j, 0 ≤ C i j) (i j : Fin M) :
    0 ≤ strictLowerInv (strictlyLower C) i j := by
  unfold strictLowerInv
  rw [Matrix.sum_apply]
  exact Finset.sum_nonneg fun r _ => matrix_pow_nonneg (strictlyLower_nonneg hnn) r i j

lemma sum_range_pow_sub_pow_succ {α : Type*} [Ring α] (x : α) (n : ℕ) :
    ∑ r ∈ Finset.range n, (x ^ r - x ^ (r + 1)) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      abel

lemma one_sub_mul_strictLowerInv {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) :
    (1 - strictlyLower C) * strictLowerInv (strictlyLower C) = 1 := by
  set L := strictlyLower C
  unfold strictLowerInv
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hshift : ∑ r ∈ Finset.range M, L * L ^ r = ∑ r ∈ Finset.range M, L ^ (r + 1) :=
    Finset.sum_congr rfl fun r _ => (pow_succ' L r).symm
  rw [hshift, ← Finset.sum_sub_distrib, sum_range_pow_sub_pow_succ L M,
    strictlyLower_pow_eq_zero C, sub_zero]

lemma strictLowerInv_mul_one_sub {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) :
    strictLowerInv (strictlyLower C) * (1 - strictlyLower C) = 1 := by
  set L := strictlyLower C
  unfold strictLowerInv
  rw [mul_sub, mul_one, Finset.sum_mul]
  have hshift : ∑ r ∈ Finset.range M, L ^ r * L = ∑ r ∈ Finset.range M, L ^ (r + 1) :=
    Finset.sum_congr rfl fun r _ => (pow_succ L r).symm
  rw [hshift, ← Finset.sum_sub_distrib, sum_range_pow_sub_pow_succ L M,
    strictlyLower_pow_eq_zero C, sub_zero]

lemma matrix_pow_transpose {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} (hsymm : Cᵀ = C) :
    ∀ r : ℕ, (C ^ r)ᵀ = C ^ r
  | 0 => by simp
  | r + 1 => by
      rw [pow_succ', Matrix.transpose_mul, matrix_pow_transpose hsymm r, hsymm, ← pow_succ,
        pow_succ']

lemma matrix_pow_row_sum_le {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}
    (hγ_nn : 0 ≤ γ) (hnn : ∀ i j, 0 ≤ C i j) (hrow : ∀ i, ∑ j : Fin M, C i j ≤ γ) :
    ∀ (r : ℕ) (i : Fin M), ∑ j : Fin M, (C ^ r) i j ≤ γ ^ r
  | 0, i => by
      simp [Matrix.one_apply]
  | r + 1, i => by
      calc ∑ j : Fin M, (C ^ (r + 1)) i j
          = ∑ j : Fin M, ∑ k : Fin M, C i k * (C ^ r) k j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [pow_succ', Matrix.mul_apply]
        _ = ∑ k : Fin M, C i k * ∑ j : Fin M, (C ^ r) k j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ k : Fin M, C i k * γ ^ r :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (matrix_pow_row_sum_le hγ_nn hnn hrow r k) (hnn i k)
        _ = (∑ k : Fin M, C i k) * γ ^ r := (Finset.sum_mul _ _ _).symm
        _ ≤ γ * γ ^ r := mul_le_mul_of_nonneg_right (hrow i) (pow_nonneg hγ_nn r)
        _ = γ ^ (r + 1) := (pow_succ' γ r).symm

lemma matrix_pow_entry_le {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}
    (hγ_nn : 0 ≤ γ) (hnn : ∀ i j, 0 ≤ C i j) (hrow : ∀ i, ∑ j : Fin M, C i j ≤ γ)
    (r : ℕ) (i j : Fin M) :
    (C ^ r) i j ≤ γ ^ r :=
  (Finset.single_le_sum (f := fun k => (C ^ r) i k)
    (fun k _ => matrix_pow_nonneg hnn r i k) (Finset.mem_univ j)).trans
    (matrix_pow_row_sum_le hγ_nn hnn hrow r i)

lemma summable_matrix_pow_entry {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}
    (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hnn : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j : Fin M, C i j ≤ γ) (i j : Fin M) :
    Summable (fun r : ℕ => (C ^ r) i j) :=
  Summable.of_nonneg_of_le (fun r => matrix_pow_nonneg hnn r i j)
    (fun r => matrix_pow_entry_le hγ_nn hnn hrow r i j)
    (summable_geometric_of_lt_one hγ_nn hγ_lt)

/-- Entrywise Neumann series inverse `A⁻¹ = ∑' r, C^r` of `A = I - C`. -/
def neumannInv {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j => ∑' r : ℕ, (C ^ r) i j

lemma neumannInv_nonneg {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ}
    (hnn : ∀ i j, 0 ≤ C i j) (i j : Fin M) :
    0 ≤ neumannInv C i j := by
  unfold neumannInv
  exact tsum_nonneg fun r => matrix_pow_nonneg hnn r i j

lemma neumannInv_transpose {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} (hsymm : Cᵀ = C) :
    (neumannInv C)ᵀ = neumannInv C := by
  ext i j
  simp only [Matrix.transpose_apply, neumannInv, Matrix.of_apply]
  refine tsum_congr fun r => ?_
  have := congrFun (congrFun (matrix_pow_transpose hsymm r) i) j
  simpa [Matrix.transpose_apply] using this

lemma one_sub_mul_neumannInv {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}
    (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hnn : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j : Fin M, C i j ≤ γ) :
    (1 - C) * neumannInv C = 1 := by
  ext i j
  rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply]
  have hsum : ∀ k : Fin M, Summable (fun r : ℕ => C i k * (C ^ r) k j) := fun k =>
    (summable_matrix_pow_entry hγ_nn hγ_lt hnn hrow k j).mul_left (C i k)
  have hmul_eq : ∑ k : Fin M, C i k * neumannInv C k j =
      ∑' r : ℕ, (C ^ (r + 1)) i j := by
    calc ∑ k : Fin M, C i k * neumannInv C k j
        = ∑ k : Fin M, ∑' r : ℕ, C i k * (C ^ r) k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact (Summable.tsum_mul_left (C i k)
              (summable_matrix_pow_entry hγ_nn hγ_lt hnn hrow k j)).symm
      _ = ∑' r : ℕ, ∑ k : Fin M, C i k * (C ^ r) k j :=
            (Summable.tsum_finsetSum fun k _ => hsum k).symm
      _ = ∑' r : ℕ, (C ^ (r + 1)) i j := by
            refine tsum_congr fun r => ?_
            rw [pow_succ', Matrix.mul_apply]
  rw [hmul_eq]
  have hsplit := (summable_matrix_pow_entry hγ_nn hγ_lt hnn hrow i j).tsum_eq_zero_add
  have hA : neumannInv C i j = ∑' r : ℕ, (C ^ r) i j := rfl
  rw [hA, hsplit, pow_zero]
  ring

lemma neumannInv_mul_one_sub {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}
    (hsymm : Cᵀ = C) (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hnn : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j : Fin M, C i j ≤ γ) :
    neumannInv C * (1 - C) = 1 := by
  have h := congrArg Matrix.transpose (one_sub_mul_neumannInv hγ_nn hγ_lt hnn hrow)
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hsymm,
    neumannInv_transpose hsymm] at h
  exact h

/-- Row-sum bound on `A⁻¹`: `∑ j, (neumannInv C) i j ≤ (1 - γ)⁻¹`. -/
lemma neumannInv_row_sum_le {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}
    (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hnn : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j : Fin M, C i j ≤ γ) (i : Fin M) :
    ∑ j : Fin M, neumannInv C i j ≤ (1 - γ)⁻¹ := by
  have hsum_j : ∀ j : Fin M, Summable (fun r : ℕ => (C ^ r) i j) :=
    fun j => summable_matrix_pow_entry hγ_nn hγ_lt hnn hrow i j
  have hsum_row : Summable (fun r : ℕ => ∑ j : Fin M, (C ^ r) i j) :=
    Summable.of_nonneg_of_le
      (fun r => Finset.sum_nonneg fun j _ => matrix_pow_nonneg hnn r i j)
      (fun r => matrix_pow_row_sum_le hγ_nn hnn hrow r i)
      (summable_geometric_of_lt_one hγ_nn hγ_lt)
  calc ∑ j : Fin M, neumannInv C i j
      = ∑' r : ℕ, ∑ j : Fin M, (C ^ r) i j :=
          (Summable.tsum_finsetSum fun j _ => hsum_j j).symm
    _ ≤ ∑' r : ℕ, γ ^ r :=
          Summable.tsum_le_tsum (fun r => matrix_pow_row_sum_le hγ_nn hnn hrow r i)
            hsum_row (summable_geometric_of_lt_one hγ_nn hγ_lt)
    _ = (1 - γ)⁻¹ := tsum_geometric_of_lt_one hγ_nn hγ_lt

/-- **Schur Quadratic Upper Bound**: `⟨x, A⁻¹ x⟩ ≤ (1 - γ)⁻¹ ∑ i, (x i)²`. -/
theorem dotVec_neumannInv_le {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}
    (hsymm : Cᵀ = C) (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hnn : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j : Fin M, C i j ≤ γ) (x : Fin M → ℝ) :
    dotVec x (neumannInv C *ᵥ x) ≤ (1 - γ)⁻¹ * ∑ i : Fin M, (x i) ^ 2 := by
  set Ainv := neumannInv C
  have hA_nn : ∀ i j, 0 ≤ Ainv i j := neumannInv_nonneg hnn
  have hA_symm : ∀ i j, Ainv i j = Ainv j i := fun i j => by
    have := congrFun (congrFun (neumannInv_transpose hsymm) j) i
    simpa [Matrix.transpose_apply] using this
  have hrowA : ∀ i, ∑ j : Fin M, Ainv i j ≤ (1 - γ)⁻¹ :=
    neumannInv_row_sum_le hγ_nn hγ_lt hnn hrow
  have hdot : dotVec x (Ainv *ᵥ x) = ∑ i : Fin M, ∑ j : Fin M, Ainv i j * (x i * x j) := by
    unfold dotVec
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdot]
  have ham : ∑ i : Fin M, ∑ j : Fin M, Ainv i j * (x i * x j) ≤
      ∑ i : Fin M, ∑ j : Fin M, Ainv i j * (((x i) ^ 2 + (x j) ^ 2) / 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hA_nn i j)
    nlinarith [sq_nonneg (x i - x j)]
  have hsplit :
      ∑ i : Fin M, ∑ j : Fin M, Ainv i j * (((x i) ^ 2 + (x j) ^ 2) / 2) =
        ∑ i : Fin M, (x i) ^ 2 * (∑ j : Fin M, Ainv i j) := by
    have h1 : ∀ i j : Fin M, Ainv i j * (((x i) ^ 2 + (x j) ^ 2) / 2) =
        (1 / 2 : ℝ) * (Ainv i j * (x i) ^ 2) + (1 / 2 : ℝ) * (Ainv i j * (x j) ^ 2) :=
      fun i j => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap : ∑ i : Fin M, ∑ j : Fin M, Ainv i j * (x j) ^ 2 =
        ∑ i : Fin M, ∑ j : Fin M, Ainv i j * (x i) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hA_symm i j]
    rw [hswap]
    have hcomb : (1 / 2 : ℝ) * (∑ i : Fin M, ∑ j : Fin M, Ainv i j * (x i) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin M, ∑ j : Fin M, Ainv i j * (x i) ^ 2) =
        ∑ i : Fin M, ∑ j : Fin M, Ainv i j * (x i) ^ 2 := by ring
    rw [hcomb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  calc ∑ i : Fin M, ∑ j : Fin M, Ainv i j * (x i * x j)
      ≤ ∑ i : Fin M, (x i) ^ 2 * (∑ j : Fin M, Ainv i j) := hsplit ▸ ham
    _ ≤ ∑ i : Fin M, (x i) ^ 2 * (1 - γ)⁻¹ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrowA i) (sq_nonneg _)
    _ = (1 - γ)⁻¹ * ∑ i : Fin M, (x i) ^ 2 := by rw [← Finset.sum_mul, mul_comm]

/-- **Exact Bilinear Ostrowski–Reich Gauss–Seidel Identity**:
    For symmetric nonnegative zero-diagonal `C` with row sums `≤ γ < 1`,
    `L = strictlyLower C`, `U = strictlyUpper C`, `A⁻¹ = neumannInv C`,
    `invSubL = strictLowerInv L`, and `P = U * invSubL`:
    `⟨x, A⁻¹ y⟩ - ⟨P x, A⁻¹ P y⟩ = ⟨(I - L)⁻¹ x, (I - L)⁻¹ y⟩`. -/
theorem ostrowski_reich_bilinear {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}
    (hsymm : Cᵀ = C) (hdiag : ∀ i, C i i = 0)
    (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hnn : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j : Fin M, C i j ≤ γ) (x y : Fin M → ℝ) :
    let L := strictlyLower C
    let U := strictlyUpper C
    let Ainv := neumannInv C
    let invSubL := strictLowerInv L
    let P := U * invSubL
    dotVec x (Ainv *ᵥ y) - dotVec (P *ᵥ x) (Ainv *ᵥ (P *ᵥ y)) =
      dotVec (invSubL *ᵥ x) (invSubL *ᵥ y) := by
  intro L U Ainv invSubL P
  set zx := invSubL *ᵥ x
  set zy := invSubL *ᵥ y
  set A := (1 : Matrix (Fin M) (Fin M) ℝ) - C
  have hLU : L + U = C := strictlyLower_add_strictlyUpper hdiag
  have hUt : Uᵀ = L := strictlyUpper_transpose_eq_strictlyLower hsymm
  have hAt : Aᵀ = A := by
    simp only [A, Matrix.transpose_sub, Matrix.transpose_one, hsymm]
  have hAAinv : A * Ainv = 1 := one_sub_mul_neumannInv hγ_nn hγ_lt hnn hrow
  have hAinvA : Ainv * A = 1 := neumannInv_mul_one_sub hsymm hγ_nn hγ_lt hnn hrow
  have h1L : (1 - L) * invSubL = 1 := one_sub_mul_strictLowerInv C
  have hx : (1 - L) *ᵥ zx = x := by
    dsimp only [zx]; rw [Matrix.mulVec_mulVec, h1L, Matrix.one_mulVec]
  have hy : (1 - L) *ᵥ zy = y := by
    dsimp only [zy]; rw [Matrix.mulVec_mulVec, h1L, Matrix.one_mulVec]
  have hPx : P *ᵥ x = U *ᵥ zx := by
    dsimp only [P, zx]; rw [Matrix.mulVec_mulVec]
  have hPy : P *ᵥ y = U *ᵥ zy := by
    dsimp only [P, zy]; rw [Matrix.mulVec_mulVec]
  have h1L_eq : (1 : Matrix (Fin M) (Fin M) ℝ) - L = A + U := by
    dsimp only [A]; rw [← hLU]; abel
  have hA_eq : (1 : Matrix (Fin M) (Fin M) ℝ) - L - U = A := by
    dsimp only [A]; rw [← hLU]; abel
  have hx_split : x = A *ᵥ zx + U *ᵥ zx := by
    rw [← hx, h1L_eq, Matrix.add_mulVec]
  have h1 : dotVec (A *ᵥ zx) (Ainv *ᵥ y) = dotVec zx ((1 - L) *ᵥ zy) := by
    rw [dotVec_mulVec_left, hAt, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec, hy]
  have h2 : dotVec (U *ᵥ zx) (Ainv *ᵥ y) - dotVec (U *ᵥ zx) (Ainv *ᵥ (U *ᵥ zy)) =
      dotVec (U *ᵥ zx) zy := by
    rw [← dotVec_sub_right, ← Matrix.mulVec_sub, ← hy, ← Matrix.sub_mulVec, hA_eq,
      show Ainv *ᵥ (A *ᵥ zy) = zy by rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]]
  have h3 : dotVec zx ((1 - L) *ᵥ zy) = dotVec zx zy - dotVec zx (L *ᵥ zy) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotVec_sub_right]
  have h4 : dotVec (U *ᵥ zx) zy = dotVec zx (L *ᵥ zy) := by
    rw [dotVec_mulVec_left, hUt]
  rw [hPx, hPy]
  conv_lhs => rw [hx_split, dotVec_add_left]
  linarith [h1, h2, h3, h4]

/-- **Exact Quadratic Ostrowski–Reich Gauss–Seidel Identity**:
    `⟨x, A⁻¹ x⟩ - ⟨P x, A⁻¹ P x⟩ = ‖(I - L)⁻¹ x‖₂²`. -/
theorem ostrowski_reich_quadratic {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}
    (hsymm : Cᵀ = C) (hdiag : ∀ i, C i i = 0)
    (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hnn : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j : Fin M, C i j ≤ γ) (x : Fin M → ℝ) :
    let L := strictlyLower C
    let U := strictlyUpper C
    let Ainv := neumannInv C
    let invSubL := strictLowerInv L
    let P := U * invSubL
    dotVec x (Ainv *ᵥ x) - dotVec (P *ᵥ x) (Ainv *ᵥ (P *ᵥ x)) =
      ∑ i : Fin M, ((invSubL *ᵥ x) i) ^ 2 := by
  dsimp only
  rw [ostrowski_reich_bilinear hsymm hdiag hγ_nn hγ_lt hnn hrow x x, dotVec_self_eq_sum_sq]

/-- Bound `‖(I - L) z‖₂² ≤ 4 ‖z‖₂²` when `L = strictlyLower C` has symmetric row sums `≤ γ < 1`. -/
lemma norm_sq_one_sub_L_mulVec_le {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {γ : ℝ}
    (hsymm : Cᵀ = C) (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1) (hnn : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j : Fin M, C i j ≤ γ) (z : Fin M → ℝ) :
    ∑ i : Fin M, (((1 - strictlyLower C) *ᵥ z) i) ^ 2 ≤ 4 * ∑ i : Fin M, (z i) ^ 2 := by
  set L := strictlyLower C
  have hL_nn : ∀ i j, 0 ≤ L i j := strictlyLower_nonneg hnn
  have hL_le : ∀ i j, L i j ≤ C i j := fun i j => by
    simp only [L, strictlyLower, Matrix.of_apply]
    split_ifs
    · exact le_rfl
    · exact hnn i j
  have hL_row : ∀ i, ∑ j : Fin M, L i j ≤ γ := fun i =>
    (Finset.sum_le_sum fun j _ => hL_le i j).trans (hrow i)
  have hL_col : ∀ j, ∑ i : Fin M, L i j ≤ γ := fun j => by
    calc ∑ i : Fin M, L i j ≤ ∑ i : Fin M, C i j := Finset.sum_le_sum fun i _ => hL_le i j
      _ = ∑ i : Fin M, C j i := Finset.sum_congr rfl fun i _ => by
            have := congrFun (congrFun hsymm j) i
            simpa [Matrix.transpose_apply] using this
      _ ≤ γ := hrow j
  have hLz_sq : ∑ i : Fin M, ((L *ᵥ z) i) ^ 2 ≤ γ ^ 2 * ∑ j : Fin M, (z j) ^ 2 := by
    have hpt : ∀ i : Fin M, ((L *ᵥ z) i) ^ 2 ≤ γ * ∑ j : Fin M, L i j * (z j) ^ 2 := by
      intro i
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
        (fun j => Real.sqrt (L i j)) (fun j => Real.sqrt (L i j) * z j)
      have h1 : ∑ j : Fin M, Real.sqrt (L i j) * (Real.sqrt (L i j) * z j) = (L *ᵥ z) i := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hL_nn i j)]
      have h2 : ∑ j : Fin M, (Real.sqrt (L i j)) ^ 2 = ∑ j : Fin M, L i j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hL_nn i j)
      have h3 : ∑ j : Fin M, (Real.sqrt (L i j) * z j) ^ 2 = ∑ j : Fin M, L i j * (z j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hL_nn i j)]
      rw [h1, h2, h3] at hcs
      have hsum_nn : 0 ≤ ∑ j : Fin M, L i j * (z j) ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hL_nn i j) (sq_nonneg _)
      exact hcs.trans (mul_le_mul_of_nonneg_right (hL_row i) hsum_nn)
    calc ∑ i : Fin M, ((L *ᵥ z) i) ^ 2
        ≤ ∑ i : Fin M, γ * ∑ j : Fin M, L i j * (z j) ^ 2 := Finset.sum_le_sum fun i _ => hpt i
      _ = γ * ∑ i : Fin M, ∑ j : Fin M, L i j * (z j) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = γ * ∑ j : Fin M, (∑ i : Fin M, L i j) * (z j) ^ 2 := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ ≤ γ * ∑ j : Fin M, γ * (z j) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hL_col j) (sq_nonneg _))
              hγ_nn
      _ = γ ^ 2 * ∑ j : Fin M, (z j) ^ 2 := by rw [← Finset.mul_sum]; ring
  have htri : ∑ i : Fin M, (((1 - L) *ᵥ z) i) ^ 2 ≤
      2 * ∑ i : Fin M, (z i) ^ 2 + 2 * ∑ i : Fin M, ((L *ᵥ z) i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    nlinarith [sq_nonneg (z i + (L *ᵥ z) i)]
  have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
  have hznn : 0 ≤ ∑ i : Fin M, (z i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- Single-coordinate linear Gauss–Seidel upper-envelope operator `T_k`. -/
def gaussSeidelStep {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) (k : Fin M)
    (w : Fin M → ℝ) : Fin M → ℝ :=
  fun a => if a = k then 0 else w a + C a k * w k

/-- Prefix of `k` Gauss–Seidel coordinate steps `T_{k-1} ∘ ... ∘ T_0`. -/
def gaussSeidelPrefix {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) (x : Fin M → ℝ) :
    (k : ℕ) → Fin M → ℝ
  | 0 => x
  | k + 1 =>
      if hk : k < M then gaussSeidelStep C ⟨k, hk⟩ (gaussSeidelPrefix C x k)
      else gaussSeidelPrefix C x k

/-- Exact Gauss–Seidel sweep invariant:
    for `z = (I - L)⁻¹ x` and every `0 ≤ k ≤ M`,
    - if `a < k`: `w^(k) a = ∑_{a < b < k} C a b * z b`,
    - if `k ≤ a`: `w^(k) a = x a + ∑_{b < k} C a b * z b`. -/
lemma gaussSeidelPrefix_invariant {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) (x : Fin M → ℝ) :
    let z := strictLowerInv (strictlyLower C) *ᵥ x
    ∀ (k : ℕ), k ≤ M → ∀ (a : Fin M),
      gaussSeidelPrefix C x k a =
        if (a : ℕ) < k then
          ∑ b : Fin M, if (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < k then C a b * z b else 0
        else
          x a + ∑ b : Fin M, if (b : ℕ) < k then C a b * z b else 0 := by
  intro z k hk
  have hz_eq : ∀ i : Fin M, z i = x i + ∑ b : Fin M, if (b : ℕ) < (i : ℕ) then C i b * z b else 0 := by
    intro i
    have h1L : (1 - strictlyLower C) *ᵥ z = x := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, one_sub_mul_strictLowerInv C, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1L
    have hi := congrFun h1L i
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, strictlyLower, Matrix.of_apply] at hi
    have hsum : ∑ b : Fin M, (if b < i then C i b else 0) * z b =
        ∑ b : Fin M, if (b : ℕ) < (i : ℕ) then C i b * z b else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      change (if (b : ℕ) < (i : ℕ) then C i b else 0) * z b = _
      split_ifs <;> ring
    linarith [hi, hsum]
  induction k with
  | zero =>
      intro a
      simp [gaussSeidelPrefix]
  | succ k ih =>
      have hk_lt : k < M := by omega
      have hih := ih (by omega)
      let k' : Fin M := ⟨k, hk_lt⟩
      have hwk : gaussSeidelPrefix C x k k' = z k' := by
        rw [hih k']
        have hnot : ¬ (k' : ℕ) < k := by simp [k']
        simp only [hnot, ↓reduceIte]
        exact (hz_eq k').symm
      intro a
      change (if h : k < M then gaussSeidelStep C ⟨k, h⟩ (gaussSeidelPrefix C x k)
        else gaussSeidelPrefix C x k) a = _
      simp only [hk_lt, ↓reduceDIte, gaussSeidelStep]
      by_cases hak : a = k'
      · subst hak
        simp only [k', ↓reduceIte, lt_add_iff_pos_right, zero_lt_one]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with h
        · omega
        · rfl
      · have hne_k : a ≠ ⟨k, hk_lt⟩ := hak
        simp only [hne_k, ↓reduceIte]
        rw [hih a, hwk]
        have hane : (a : ℕ) ≠ k := fun h => hak (Fin.ext h)
        by_cases hlt : (a : ℕ) < k
        · have hlt1 : (a : ℕ) < k + 1 := by omega
          simp only [hlt, hlt1, ↓reduceIte]
          have hadd : C a k' * z k' =
              ∑ b : Fin M, if b = k' then C a b * z b else 0 := by simp
          rw [hadd, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hbk : b = k'
          · subst hbk
            have hc1 : ¬ (k' : ℕ) < k := by simp [k']
            have hc2 : (a : ℕ) < (k' : ℕ) ∧ (k' : ℕ) < k + 1 := by simp [k', hlt]
            simp only [hc1, hc2, and_false, and_true, ↓reduceIte, zero_add]
          · have hbne : (b : ℕ) ≠ k := fun h => hbk (Fin.ext h)
            have hiff : ((a : ℕ) < (b : ℕ) ∧ (b : ℕ) < k) ↔
                ((a : ℕ) < (b : ℕ) ∧ (b : ℕ) < k + 1) := by omega
            simp only [hbk, ↓reduceIte, add_zero, hiff]
        · have hnot1 : ¬ (a : ℕ) < k + 1 := by omega
          simp only [hlt, hnot1, ↓reduceIte, add_assoc]
          congr 1
          have hadd : C a k' * z k' =
              ∑ b : Fin M, if b = k' then C a b * z b else 0 := by simp
          rw [hadd, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hbk : b = k'
          · subst hbk
            have hc1 : ¬ (k' : ℕ) < k := by simp [k']
            have hc2 : (k' : ℕ) < k + 1 := by simp [k']
            simp [hc1, hc2]
          · have hbne : (b : ℕ) ≠ k := fun h => hbk (Fin.ext h)
            have hiff : (b : ℕ) < k ↔ (b : ℕ) < k + 1 := by omega
            simp [hbk, hiff]

lemma gaussSeidelPrefix_diag_eq {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) (x : Fin M → ℝ)
    (k : Fin M) :
    gaussSeidelPrefix C x k.1 k = (strictLowerInv (strictlyLower C) *ᵥ x) k := by
  have hinv := gaussSeidelPrefix_invariant C x k.1 k.2.le k
  have hnot : ¬ (k : ℕ) < k.1 := lt_irrefl _
  simp only [hnot, ↓reduceIte] at hinv
  rw [hinv]
  set z := strictLowerInv (strictlyLower C) *ᵥ x
  have h1L : (1 - strictlyLower C) *ᵥ z = x := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, one_sub_mul_strictLowerInv C, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1L
  have hi := congrFun h1L k
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, strictlyLower, Matrix.of_apply] at hi
  have hsum : ∑ b : Fin M, (if b < k then C k b else 0) * z b =
      ∑ b : Fin M, if (b : ℕ) < k.1 then C k b * z b else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    change (if (b : ℕ) < (k : ℕ) then C k b else 0) * z b = _
    split_ifs <;> ring
  linarith [hi, hsum]

lemma gaussSeidelPrefix_end_eq {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) (x : Fin M → ℝ) :
    gaussSeidelPrefix C x M = (strictlyUpper C * strictLowerInv (strictlyLower C)) *ᵥ x := by
  ext a
  rw [gaussSeidelPrefix_invariant C x M le_rfl a, ← Matrix.mulVec_mulVec]
  simp only [a.2, ↓reduceIte]
  set z := strictLowerInv (strictlyLower C) *ᵥ x
  simp only [Matrix.mulVec, dotProduct, strictlyUpper, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · have h1 : (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < M := ⟨hab, b.2⟩
    simp only [h1, hab, and_true, ↓reduceIte]
  · have h1 : ¬ ((a : ℕ) < (b : ℕ) ∧ (b : ℕ) < M) := fun h => hab h.1
    simp only [h1, hab, ↓reduceIte, zero_mul]

/-! ## 2. Single-Link Conditional Wilson Measure, Entropy Decomposition & Holley–Stroock -/

/-- Every continuous real function on compact `SUN N` is integrable for any finite measure `μ`. -/
lemma integrable_of_cont_sun {N : ℕ} {μ : Measure (SUN N)} [IsFiniteMeasure μ]
    {f : SUN N → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Normalized single-link conditional density `Z_i(U_{-i})⁻¹ w_i(U, u)` on `SUN N`. -/
def singleLinkCondDensity (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) (u : SUN N) : ℝ :=
  (singleLinkZ β Λ i U)⁻¹ * singleLinkWeight β Λ i U u

/-- Single-link conditional Wilson probability measure `μ_i(· | U_{-i})` on `SUN N`. -/
def singleLinkCondMeasure (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) : Measure (SUN N) :=
  (SUNHaar.sunHaarMeasure N).withDensity fun u =>
    ENNReal.ofReal (singleLinkCondDensity N β Λ i U u)

lemma continuous_singleLinkCondDensity (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) :
    Continuous (singleLinkCondDensity N β Λ i U) :=
  continuous_const.mul (continuous_singleLinkWeight_snd β Λ i U)

lemma singleLinkCondDensity_pos (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) (u : SUN N) :
    0 < singleLinkCondDensity N β Λ i U u :=
  mul_pos (inv_pos.mpr (singleLinkZ_pos β Λ i U)) (singleLinkWeight_pos β Λ i U u)

lemma integral_singleLinkCondDensity_eq_one (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) :
    ∫ u : SUN N, singleLinkCondDensity N β Λ i U u ∂(SUNHaar.sunHaarMeasure N) = 1 := by
  unfold singleLinkCondDensity
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (singleLinkZ_pos β Λ i U).ne'

instance instIsProbabilityMeasure_singleLinkCondMeasure (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (i : Λ.boxLinks) (U : FiniteBoxConfig N Λ) :
    IsProbabilityMeasure (singleLinkCondMeasure N β Λ i U) where
  measure_univ := by
    unfold singleLinkCondMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (BakryEmerySUN.integrable_of_continuous_sun (continuous_singleLinkCondDensity N β Λ i U))
        (Eventually.of_forall fun u => (singleLinkCondDensity_pos N β Λ i U u).le),
      integral_singleLinkCondDensity_eq_one, ENNReal.ofReal_one]

/-- Exact Radon–Nikodym integral identity for `singleLinkCondMeasure`. -/
theorem integral_singleLinkCondMeasure_eq_density (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (i : Λ.boxLinks) (U : FiniteBoxConfig N Λ) (φ : SUN N → ℝ) :
    ∫ u : SUN N, φ u ∂(singleLinkCondMeasure N β Λ i U) =
      ∫ u : SUN N, singleLinkCondDensity N β Λ i U u * φ u ∂(SUNHaar.sunHaarMeasure N) := by
  unfold singleLinkCondMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun u => ENNReal.ofReal (singleLinkCondDensity N β Λ i U u))
    (ENNReal.continuous_ofReal.comp (continuous_singleLinkCondDensity N β Λ i U)).measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (singleLinkCondDensity_pos N β Λ i U u).le, smul_eq_mul]

/-- Exact agreement between `singleLinkCondMeasure` expectation and `DobrushinUniqueness.singleLinkKernel`. -/
theorem integral_singleLinkCondMeasure_eq_kernel (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (i : Λ.boxLinks) (U : FiniteBoxConfig N Λ) (f : FiniteBoxConfig N Λ → ℝ) :
    ∫ u : SUN N, f (Function.update U i u) ∂(singleLinkCondMeasure N β Λ i U) =
      singleLinkKernel β Λ i f U := by
  rw [integral_singleLinkCondMeasure_eq_density]
  unfold singleLinkCondDensity singleLinkKernel
  have hrew : (fun u : SUN N => (singleLinkZ β Λ i U)⁻¹ * singleLinkWeight β Λ i U u *
      f (Function.update U i u)) =
      fun u => (singleLinkZ β Λ i U)⁻¹ * (singleLinkWeight β Λ i U u * f (Function.update U i u)) :=
    funext fun _ => mul_assoc _ _ _
  rw [hrew, integral_const_mul]

/-- Relative entropy functional `Ent_μ(h) = ∫ h log h dμ - (∫ h dμ) log(∫ h dμ)` on `SUN N`. -/
def sunMeasureEntropy (N : ℕ) (μ : Measure (SUN N)) (h : SUN N → ℝ) : ℝ :=
  (∫ u : SUN N, h u * Real.log (h u) ∂μ) -
    (∫ u : SUN N, h u ∂μ) * Real.log (∫ u : SUN N, h u ∂μ)

/-- Uniform single-link conditional Log-Sobolev Inequality with constant `ρ₁ > 0` across all
    links `i : Λ.boxLinks` and frozen exterior configurations `U : FiniteBoxConfig N Λ`. -/
def HasUniformSingleLinkCondLSI (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (ρ₁ : ℝ) : Prop :=
  ∀ (i : Λ.boxLinks) (U : FiniteBoxConfig N Λ) (f : SUN N → ℝ), IsSUNC1 N f →
    let μi := singleLinkCondMeasure N β Λ i U
    sunMeasureEntropy N μi (fun u => (f u) ^ 2) ≤
      (2 / ρ₁) * ∫ u : SUN N, sunGammaIntrinsic N f u ∂μi

/-- Invariance of `boxWilsonMeasure N β Λ` under `singleLinkKernel β Λ i`. -/
theorem integral_boxWilsonMeasure_singleLinkKernel (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (i : Λ.boxLinks) {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) :
    ∫ U : FiniteBoxConfig N Λ, singleLinkKernel β Λ i f U ∂(boxWilsonMeasure N β Λ) =
      ∫ U : FiniteBoxConfig N Λ, f U ∂(boxWilsonMeasure N β Λ) := by
  rw [integral_boxWilsonMeasure_eq, integral_boxWilsonMeasure_eq]
  congr 1
  exact integral_plaqSetWeight_mul_singleLinkKernel β Λ Λ.boxPlaquettes i rfl hf

/-- **Exact Single-Link Conditional Entropy Decomposition** under `boxWilsonMeasure N β Λ`:
    `Ent_μ(h) = E_μ[Ent_{μ_i}(h(update · i ·))] + Ent_μ(Π_i h)` for every continuous `h`. -/
theorem boxEntropy_eq_singleLinkCond_add_kernel (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (i : Λ.boxLinks) {h : FiniteBoxConfig N Λ → ℝ} (hh : Continuous h) :
    let μ := boxWilsonMeasure N β Λ
    boxEntropy N Λ μ h =
      (∫ U : FiniteBoxConfig N Λ,
        sunMeasureEntropy N (singleLinkCondMeasure N β Λ i U) (fun u => h (Function.update U i u)) ∂μ) +
      boxEntropy N Λ μ (singleLinkKernel β Λ i h) := by
  intro μ
  have hhlog : Continuous (fun U : FiniteBoxConfig N Λ => h U * Real.log (h U)) :=
    Real.continuous_mul_log.comp hh
  have hKh : Continuous (singleLinkKernel β Λ i h) := continuous_singleLinkKernel β Λ i hh
  have hKlog : Continuous (singleLinkKernel β Λ i (fun U => h U * Real.log (h U))) :=
    continuous_singleLinkKernel β Λ i hhlog
  have hcond_eq : ∀ U : FiniteBoxConfig N Λ,
      sunMeasureEntropy N (singleLinkCondMeasure N β Λ i U) (fun u => h (Function.update U i u)) =
        singleLinkKernel β Λ i (fun V => h V * Real.log (h V)) U -
          singleLinkKernel β Λ i h U * Real.log (singleLinkKernel β Λ i h U) := by
    intro U
    unfold sunMeasureEntropy
    rw [integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => h V * Real.log (h V)),
      integral_singleLinkCondMeasure_eq_kernel N β Λ i U h]
  simp_rw [hcond_eq]
  have hKlog_int : Integrable (fun U => singleLinkKernel β Λ i (fun V => h V * Real.log (h V)) U) μ :=
    integrable_of_continuous_prod (μ := μ) hKlog
  have hKh_log_int : Integrable
      (fun U => singleLinkKernel β Λ i h U * Real.log (singleLinkKernel β Λ i h U)) μ :=
    integrable_of_continuous_prod (μ := μ) (Real.continuous_mul_log.comp hKh)
  rw [integral_sub hKlog_int hKh_log_int,
    integral_boxWilsonMeasure_singleLinkKernel N β Λ i hhlog]
  unfold boxEntropy
  rw [integral_boxWilsonMeasure_singleLinkKernel N β Λ i hh]
  ring

/-- Every link touches at most `6` box plaquettes in 4D. -/
lemma card_boxPlaquettes_touching_le_six (Λ : SymmetricBox) (i : Λ.boxLinks) :
    (Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p)).card ≤ 6 := by
  have hsub : Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p) ⊆
      linkCoplaquettes i.1 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact (mem_linkCoplaquettes i.1 p).mpr
      ⟨((mem_boxPlaquettes_iff Λ p).mp hp.1).1, hp.2⟩
  calc (Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p)).card
      ≤ (linkCoplaquettes i.1).card := Finset.card_le_card hsub
    _ = 6 := linkCoplaquettes_card i.1

/-- Sharp pointwise bounds `exp(-12 β) ≤ singleLinkWeight β Λ i U u ≤ 1` for `1 ≤ N, 0 ≤ β`. -/
lemma singleLinkWeight_bounds {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : SymmetricBox) (i : Λ.boxLinks) (U : FiniteBoxConfig N Λ) (u : SUN N) :
    Real.exp (-12 * β) ≤ singleLinkWeight β Λ i U u ∧ singleLinkWeight β Λ i U u ≤ 1 := by
  set P_i := Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p)
  have hsum_nn : 0 ≤ ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p :=
    Finset.sum_nonneg fun p _ => (wilsonPlaquetteDensity_bounds hN _ p).1
  have hsum_le : ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p ≤ 12 := by
    calc ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p
        ≤ ∑ _p ∈ P_i, (2 : ℝ) :=
          Finset.sum_le_sum fun p _ => (wilsonPlaquetteDensity_bounds hN _ p).2
      _ = 2 * (P_i.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ 2 * 6 := mul_le_mul_of_nonneg_left (by exact_mod_cast card_boxPlaquettes_touching_le_six Λ i) (by norm_num)
      _ = 12 := by norm_num
  unfold singleLinkWeight plaqSetWeight wilsonAction
  refine ⟨Real.exp_le_exp.mpr (by nlinarith), ?_⟩
  calc Real.exp (-(β * ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p))
      ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

/-- Helper: `sunMeasureEntropy` variational upper bound for strictly positive continuous `h` on `SUN N`. -/
lemma sunMeasureEntropy_le_variational {N : ℕ} (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    {h : SUN N → ℝ} (hh_cont : Continuous h) (hh_pos : ∀ u, 0 < h u) {c : ℝ} (hc : 0 < c) :
    sunMeasureEntropy N μ h ≤ ∫ u, (h u * Real.log (h u / c) - h u + c) ∂μ := by
  have hh_int : Integrable h μ := integrable_of_cont_sun hh_cont
  have hlog_cont : Continuous (fun u => Real.log (h u)) :=
    Continuous.log hh_cont fun u => (hh_pos u).ne'
  have hhlog_int : Integrable (fun u => h u * Real.log (h u)) μ :=
    integrable_of_cont_sun (hh_cont.mul hlog_cont)
  have hA_pos : 0 < ∫ u, h u ∂μ := by
    obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), Set.mem_univ _⟩ hh_cont.continuousOn
    have hle : ∫ _u : SUN N, h u₀ ∂μ ≤ ∫ u, h u ∂μ :=
      integral_mono (integrable_const _) hh_int fun u => hmin (Set.mem_univ u)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hh_pos u₀) hle
  have hpt : (fun u => h u * Real.log (h u / c) - h u + c) =
      fun u => (h u * Real.log (h u) - (Real.log c + 1) * h u) + c := by
    funext u; rw [Real.log_div (hh_pos u).ne' hc.ne']; ring
  have hsub_int : Integrable (fun u => h u * Real.log (h u) - (Real.log c + 1) * h u) μ :=
    hhlog_int.sub (hh_int.const_mul (Real.log c + 1))
  rw [hpt, integral_add hsub_int (integrable_const c),
    integral_sub hhlog_int (hh_int.const_mul (Real.log c + 1)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  unfold sunMeasureEntropy
  have hineq := mul_log_div_sub_add_nonneg hA_pos hc
  rw [Real.log_div hA_pos.ne' hc.ne'] at hineq
  linarith

lemma sunMeasureEntropy_eq_variational_at_mean {N : ℕ} (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    {h : SUN N → ℝ} (hh_cont : Continuous h) (hh_pos : ∀ u, 0 < h u) :
    sunMeasureEntropy N μ h =
      ∫ u, (h u * Real.log (h u / ∫ v, h v ∂μ) - h u + ∫ v, h v ∂μ) ∂μ := by
  set A := ∫ v, h v ∂μ
  have hh_int : Integrable h μ := integrable_of_cont_sun hh_cont
  have hlog_cont : Continuous (fun u => Real.log (h u)) :=
    Continuous.log hh_cont fun u => (hh_pos u).ne'
  have hhlog_int : Integrable (fun u => h u * Real.log (h u)) μ :=
    integrable_of_cont_sun (hh_cont.mul hlog_cont)
  have hA_pos : 0 < A := by
    obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), Set.mem_univ _⟩ hh_cont.continuousOn
    have hle : ∫ _u : SUN N, h u₀ ∂μ ≤ A :=
      integral_mono (integrable_const _) hh_int fun u => hmin (Set.mem_univ u)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hh_pos u₀) hle
  have hpt : (fun u => h u * Real.log (h u / A) - h u + A) =
      fun u => (h u * Real.log (h u) - (Real.log A + 1) * h u) + A := by
    funext u; rw [Real.log_div (hh_pos u).ne' hA_pos.ne']; ring
  have hsub_int : Integrable (fun u => h u * Real.log (h u) - (Real.log A + 1) * h u) μ :=
    hhlog_int.sub (hh_int.const_mul (Real.log A + 1))
  rw [hpt, integral_add hsub_int (integrable_const A),
    integral_sub hhlog_int (hh_int.const_mul (Real.log A + 1)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  unfold sunMeasureEntropy
  ring

lemma sunMeasureEntropy_nonneg {N : ℕ} (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    {h : SUN N → ℝ} (hh_cont : Continuous h) (hh_pos : ∀ u, 0 < h u) :
    0 ≤ sunMeasureEntropy N μ h := by
  rw [sunMeasureEntropy_eq_variational_at_mean μ hh_cont hh_pos]
  have hA_pos : 0 < ∫ v, h v ∂μ := by
    obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), Set.mem_univ _⟩ hh_cont.continuousOn
    have hle : ∫ _u : SUN N, h u₀ ∂μ ≤ ∫ v, h v ∂μ :=
      integral_mono (integrable_const _) (integrable_of_cont_sun hh_cont)
        fun u => hmin (Set.mem_univ u)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hh_pos u₀) hle
  exact integral_nonneg fun u => mul_log_div_sub_add_nonneg (hh_pos u) hA_pos

/-- Chain rule for `IsSUNC1` under a `C¹` scalar map `φ : ℝ → ℝ`. -/
lemma isSUNC1_comp_contDiff {N : ℕ} {f : SUN N → ℝ} (hf : IsSUNC1 N f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IsSUNC1 N (fun u => φ (f u)) ∧
    (∀ a u, sunDeriv N a (fun v => φ (f v)) u = deriv φ (f u) * sunDeriv N a f u) ∧
    (∀ u, sunGammaIntrinsic N (fun v => φ (f v)) u =
      (deriv φ (f u)) ^ 2 * sunGammaIntrinsic N f u) := by
  have hchain : ∀ a u,
      HasDerivAt
        (fun t : ℝ => φ (f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * u)))
        (deriv φ (f u) * sunDeriv N a f u) 0 := by
    intro a u
    have h0 : LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * u = u := by
      simp [MultiLinkLoopEq.expSU_zero]
    have hφd : HasDerivAt φ (deriv φ (f u))
        (f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * u)) := by
      rw [h0]
      exact (hφ.differentiable one_ne_zero (f u)).hasDerivAt
    exact HasDerivAt.comp (0 : ℝ) hφd ((hf.2 a).2 u)
  have hder : ∀ a u, sunDeriv N a (fun v => φ (f v)) u = deriv φ (f u) * sunDeriv N a f u :=
    fun a u => (hchain a u).deriv
  refine ⟨⟨hφ.continuous.comp hf.1, fun a => ⟨?_, fun u => by rw [hder a u]; exact hchain a u⟩⟩,
    hder, fun u => ?_⟩
  · have heq : sunDeriv N a (fun v => φ (f v)) = fun u => deriv φ (f u) * sunDeriv N a f u :=
      funext (hder a)
    rw [heq]
    exact ((hφ.continuous_deriv le_rfl).comp hf.1).mul (hf.2 a).1
  · unfold sunGammaIntrinsic
    simp_rw [hder, mul_pow, ← Finset.mul_sum]

/-- Smooth positive regularization `f_ε = √(f² + ε²)` on `SUN N` preserves `IsSUNC1` and
    never increases `sunGammaIntrinsic`. -/
lemma isSUNC1_sqrt_sq_add_sq {N : ℕ} {f : SUN N → ℝ} (hf : IsSUNC1 N f) {ε : ℝ} (hε : 0 < ε) :
    IsSUNC1 N (fun u => Real.sqrt ((f u) ^ 2 + ε ^ 2)) ∧
    (∀ u, sunGammaIntrinsic N (fun v => Real.sqrt ((f v) ^ 2 + ε ^ 2)) u ≤
      sunGammaIntrinsic N f u) := by
  let φ : ℝ → ℝ := fun x => Real.sqrt (x ^ 2 + ε ^ 2)
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + ε ^ 2 :=
    fun x => add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hε)
  have hφ : ContDiff ℝ 1 φ :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun x => (hpos x).ne'
  have hcomp := isSUNC1_comp_contDiff hf hφ
  refine ⟨hcomp.1, fun u => ?_⟩
  rw [hcomp.2.2 u]
  have hd : HasDerivAt φ (f u / Real.sqrt ((f u) ^ 2 + ε ^ 2)) (f u) := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * f u) (f u) := by
      simpa using (hasDerivAt_pow 2 (f u))
    have h1 : HasDerivAt φ ((2 * f u) / (2 * Real.sqrt ((f u) ^ 2 + ε ^ 2))) (f u) :=
      (hsq.add_const (ε ^ 2)).sqrt (hpos (f u)).ne'
    have hne : Real.sqrt ((f u) ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos (f u))).ne'
    have heq : (2 * f u) / (2 * Real.sqrt ((f u) ^ 2 + ε ^ 2)) =
        f u / Real.sqrt ((f u) ^ 2 + ε ^ 2) := by
      field_simp [hne]
    rwa [heq] at h1
  rw [hd.deriv, div_pow, Real.sq_sqrt (hpos (f u)).le]
  have hle : (f u) ^ 2 / ((f u) ^ 2 + ε ^ 2) ≤ 1 :=
    (div_le_one (hpos (f u))).mpr (by linarith [sq_pos_of_pos hε])
  have hgam_nn : 0 ≤ sunGammaIntrinsic N f u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

lemma sunMeasureEntropy_tendsto_add_sq {N : ℕ} (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    {f : SUN N → ℝ} (hf : Continuous f) :
    Filter.Tendsto
      (fun ε : ℝ => sunMeasureEntropy N μ (fun u => (f u) ^ 2 + ε ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (sunMeasureEntropy N μ (fun u => (f u) ^ 2))) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (SUN N))) :=
    isCompact_Icc.prod isCompact_univ
  have hcont_f : Continuous (fun p : ℝ × SUN N => (f p.2) ^ 2 + p.1 ^ 2) :=
    ((hf.comp continuous_snd).pow 2).add (continuous_fst.pow 2)
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn
    (Real.continuous_mul_log.comp hcont_f).continuousOn
  obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn hcont_f.continuousOn
  have h1 : ContinuousOn
      (fun ε : ℝ => ∫ u, ((f u) ^ 2 + ε ^ 2) * Real.log ((f u) ^ 2 + ε ^ 2) ∂μ)
      (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_of_dominated (bound := fun _ => M1)
      (fun ε _ => (Real.continuous_mul_log.comp ((hf.pow 2).add continuous_const)).aestronglyMeasurable)
      (fun ε hε => ae_of_all _ fun u => hM1 (ε, u) ⟨hε, Set.mem_univ u⟩)
      (integrable_const M1)
      (ae_of_all _ fun u =>
        (Real.continuous_mul_log.comp (continuous_const.add (continuous_id.pow 2))).continuousOn)
  have h2 : ContinuousOn (fun ε : ℝ => ∫ u, ((f u) ^ 2 + ε ^ 2) ∂μ) (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_of_dominated (bound := fun _ => M2)
      (fun ε _ => ((hf.pow 2).add continuous_const).aestronglyMeasurable)
      (fun ε hε => ae_of_all _ fun u => hM2 (ε, u) ⟨hε, Set.mem_univ u⟩)
      (integrable_const M2)
      (ae_of_all _ fun u => (continuous_const.add (continuous_id.pow 2)).continuousOn)
  have hEnt_cont : ContinuousOn
      (fun ε : ℝ => sunMeasureEntropy N μ (fun u => (f u) ^ 2 + ε ^ 2)) (Set.Icc (0 : ℝ) 1) :=
    h1.sub (Real.continuous_mul_log.comp_continuousOn h2)
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)) ?_
    intro ε ⟨hε1, hε2⟩
    exact ⟨hε1.le, hε2.le⟩
  have ht := (hEnt_cont 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hnhds
  change Filter.Tendsto (fun ε : ℝ => sunMeasureEntropy N μ (fun u => (f u) ^ 2 + ε ^ 2))
    (𝓝[>] (0 : ℝ)) (𝓝 (sunMeasureEntropy N μ (fun u => (f u) ^ 2 + (0 : ℝ) ^ 2))) at ht
  simpa only [zero_pow two_ne_zero, add_zero] using ht

/-- **Single-Link Holley–Stroock Bounded-Perturbation Theorem on `SUN N`** (covers all `IsSUNC1`
    functions via `√(f² + ε²)` regularization). Used in BOTH directions:
    - forward: `SatisfiesSingleLinkLSI N ρ₀ → HasUniformSingleLinkCondLSI N β Λ (ρ₀ e^{-12β})`,
    - reverse: `HasUniformSingleLinkCondLSI N β Λ ρ₁ → SatisfiesSingleLinkLSI N (ρ₁ e^{-12β})`. -/
theorem singleLink_holley_stroock_lsi {N : ℕ}
    (μ ν : Measure (SUN N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w : SUN N → ℝ) (hw_cont : Continuous w)
    {c_min c_max ρ₀ : ℝ} (hc_min : 0 < c_min) (hc_max : 0 < c_max) (hρ₀ : 0 < ρ₀)
    (hw_lo : ∀ u, c_min ≤ w u) (hw_hi : ∀ u, w u ≤ c_max)
    (hν_eq : ∀ φ : SUN N → ℝ, Continuous φ → ∫ u, φ u ∂ν = ∫ u, w u * φ u ∂μ)
    (hLSI : ∀ f : SUN N → ℝ, IsSUNC1 N f →
      sunMeasureEntropy N μ (fun u => (f u) ^ 2) ≤
        (2 / ρ₀) * ∫ u, sunGammaIntrinsic N f u ∂μ) :
    ∀ f : SUN N → ℝ, IsSUNC1 N f →
      sunMeasureEntropy N ν (fun u => (f u) ^ 2) ≤
        (2 / ((c_min / c_max) * ρ₀)) * ∫ u, sunGammaIntrinsic N f u ∂ν := by
  intro f hf
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      sunMeasureEntropy N ν (fun u => (f u) ^ 2 + ε ^ 2) ≤
        (2 / ((c_min / c_max) * ρ₀)) * ∫ u, sunGammaIntrinsic N f u ∂ν := by
    intro ε hε
    obtain ⟨hfε_C1, hfε_gam⟩ := isSUNC1_sqrt_sq_add_sq hf hε
    have hh_cont : Continuous (fun u => (f u) ^ 2 + ε ^ 2) := (hf.1.pow 2).add continuous_const
    have hh_pos : ∀ u, 0 < (f u) ^ 2 + ε ^ 2 :=
      fun u => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
    -- Holley–Stroock entropy comparison `Ent_ν(h) ≤ c_max * Ent_μ(h)`.
    set c := ∫ v, ((f v) ^ 2 + ε ^ 2) ∂μ
    have hc_pos : 0 < c := by
      obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), Set.mem_univ _⟩ hh_cont.continuousOn
      have hle : ∫ _u : SUN N, ((f u₀) ^ 2 + ε ^ 2) ∂μ ≤ c :=
        integral_mono (integrable_const _) (integrable_of_cont_sun hh_cont)
          fun u => hmin (Set.mem_univ u)
      rw [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (hh_pos u₀) hle
    let φ : SUN N → ℝ := fun u => ((f u) ^ 2 + ε ^ 2) * Real.log (((f u) ^ 2 + ε ^ 2) / c) -
      ((f u) ^ 2 + ε ^ 2) + c
    have hφ_cont : Continuous φ :=
      ((hh_cont.mul ((hh_cont.div_const c).log fun u => (div_pos (hh_pos u) hc_pos).ne')).sub
        hh_cont).add continuous_const
    have hφ_nn : ∀ u, 0 ≤ φ u := fun u => mul_log_div_sub_add_nonneg (hh_pos u) hc_pos
    have hhs : sunMeasureEntropy N ν (fun u => (f u) ^ 2 + ε ^ 2) ≤
        c_max * sunMeasureEntropy N μ (fun u => (f u) ^ 2 + ε ^ 2) := by
      calc sunMeasureEntropy N ν (fun u => (f u) ^ 2 + ε ^ 2)
          ≤ ∫ u, φ u ∂ν := sunMeasureEntropy_le_variational ν hh_cont hh_pos hc_pos
        _ = ∫ u, w u * φ u ∂μ := hν_eq φ hφ_cont
        _ ≤ ∫ u, c_max * φ u ∂μ :=
            integral_mono (integrable_of_cont_sun (hw_cont.mul hφ_cont))
              (integrable_of_cont_sun (continuous_const.mul hφ_cont))
              fun u => mul_le_mul_of_nonneg_right (hw_hi u) (hφ_nn u)
        _ = c_max * ∫ u, φ u ∂μ := integral_const_mul _ _
        _ = c_max * sunMeasureEntropy N μ (fun u => (f u) ^ 2 + ε ^ 2) := by
            rw [sunMeasureEntropy_eq_variational_at_mean μ hh_cont hh_pos]
    have hlsi := hLSI (fun u => Real.sqrt ((f u) ^ 2 + ε ^ 2)) hfε_C1
    have hsq : (fun u => (Real.sqrt ((f u) ^ 2 + ε ^ 2)) ^ 2) = fun u => (f u) ^ 2 + ε ^ 2 :=
      funext fun u => Real.sq_sqrt (hh_pos u).le
    rw [hsq] at hlsi
    have hgam_cont : Continuous (sunGammaIntrinsic N f) :=
      continuous_finsetSum _ fun a _ => (hf.2 a).1.pow 2
    have hgamε_cont : Continuous (sunGammaIntrinsic N (fun u => Real.sqrt ((f u) ^ 2 + ε ^ 2))) :=
      continuous_finsetSum _ fun a _ => (hfε_C1.2 a).1.pow 2
    have hdir_le : ∫ u, sunGammaIntrinsic N (fun v => Real.sqrt ((f v) ^ 2 + ε ^ 2)) u ∂μ ≤
        c_min⁻¹ * ∫ u, sunGammaIntrinsic N f u ∂ν := by
      rw [hν_eq _ hgam_cont, ← integral_const_mul]
      refine integral_mono (integrable_of_cont_sun hgamε_cont)
        (integrable_of_cont_sun (continuous_const.mul (hw_cont.mul hgam_cont)))
        fun u => ?_
      have h1 : (1 : ℝ) ≤ c_min⁻¹ * w u := by
        have hm := mul_le_mul_of_nonneg_left (hw_lo u) (inv_nonneg.mpr hc_min.le)
        rwa [inv_mul_cancel₀ hc_min.ne'] at hm
      have hgnn : 0 ≤ sunGammaIntrinsic N f u := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc sunGammaIntrinsic N (fun v => Real.sqrt ((f v) ^ 2 + ε ^ 2)) u
          ≤ sunGammaIntrinsic N f u := hfε_gam u
        _ = 1 * sunGammaIntrinsic N f u := (one_mul _).symm
        _ ≤ (c_min⁻¹ * w u) * sunGammaIntrinsic N f u := mul_le_mul_of_nonneg_right h1 hgnn
        _ = c_min⁻¹ * (w u * sunGammaIntrinsic N f u) := by ring
    calc sunMeasureEntropy N ν (fun u => (f u) ^ 2 + ε ^ 2)
        ≤ c_max * sunMeasureEntropy N μ (fun u => (f u) ^ 2 + ε ^ 2) := hhs
      _ ≤ c_max * ((2 / ρ₀) * ∫ u, sunGammaIntrinsic N (fun v => Real.sqrt ((f v) ^ 2 + ε ^ 2)) u ∂μ) :=
          mul_le_mul_of_nonneg_left hlsi hc_max.le
      _ ≤ c_max * ((2 / ρ₀) * (c_min⁻¹ * ∫ u, sunGammaIntrinsic N f u ∂ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir_le (by positivity)) hc_max.le
      _ = (2 / ((c_min / c_max) * ρ₀)) * ∫ u, sunGammaIntrinsic N f u ∂ν := by
          field_simp [hc_min.ne', hc_max.ne', hρ₀.ne']
  exact le_of_tendsto (sunMeasureEntropy_tendsto_add_sq ν hf.1)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => hε_bound ε hε)

/-- Forward single-link Holley–Stroock: single-link Haar LSI `ρ₀` implies uniform single-link
    conditional Wilson LSI `ρ₀ * exp(-12 β)` across all links and exterior configurations. -/
theorem hasUniformSingleLinkCondLSI_of_haar {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox)
    {β ρ₀ : ℝ} (hβ : 0 ≤ β) (hρ₀ : 0 < ρ₀) (h1 : SatisfiesSingleLinkLSI N ρ₀) :
    HasUniformSingleLinkCondLSI N β Λ (ρ₀ * Real.exp (-12 * β)) := by
  intro i U
  set Z := singleLinkZ β Λ i U
  have hZpos : 0 < Z := singleLinkZ_pos β Λ i U
  have hc_min : 0 < Z⁻¹ * Real.exp (-12 * β) := mul_pos (inv_pos.mpr hZpos) (Real.exp_pos _)
  have hc_max : 0 < Z⁻¹ := inv_pos.mpr hZpos
  have hhs := singleLink_holley_stroock_lsi (SUNHaar.sunHaarMeasure N)
    (singleLinkCondMeasure N β Λ i U) (singleLinkCondDensity N β Λ i U)
    (continuous_singleLinkCondDensity N β Λ i U) hc_min hc_max hρ₀
    (fun u => mul_le_mul_of_nonneg_left (singleLinkWeight_bounds hN hβ Λ i U u).1
      (inv_nonneg.mpr hZpos.le))
    (fun u => by
      unfold singleLinkCondDensity
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (singleLinkWeight_bounds hN hβ Λ i U u).2 (inv_nonneg.mpr hZpos.le))
    (fun φ _ => integral_singleLinkCondMeasure_eq_density N β Λ i U φ)
    h1
  have hratio : (Z⁻¹ * Real.exp (-12 * β) / Z⁻¹) * ρ₀ = ρ₀ * Real.exp (-12 * β) := by
    field_simp [hZpos.ne']
  rw [hratio] at hhs
  exact hhs

/-- Every `SymmetricBox` contains the origin temporal link `⟨0, 0⟩`. -/
lemma origin_link_mem_boxLinks (Λ : SymmetricBox) :
    (⟨fun _ => (0 : ℤ), (0 : Fin 4)⟩ : Link) ∈ Λ.boxLinks := by
  rw [mem_boxLinks_iff, mem_boxSites_iff, mem_boxSites_iff]
  have hLs : (1 : ℤ) ≤ (Λ.Ls : ℤ) := by exact_mod_cast Λ.hLs
  have hLt : (1 : ℤ) ≤ (Λ.Lt : ℤ) := by exact_mod_cast Λ.hLt
  refine ⟨fun ν => ?_, fun ν => ?_⟩
  · dsimp only [boxBound]; split_ifs <;> omega
  · dsimp only [boxBound, shiftSite, unitStep]; split_ifs <;> omega

/-- Reverse single-link Holley–Stroock: uniform single-link conditional LSI `ρ₁` automatically
    implies single-link Haar LSI `ρ₁ * exp(-12 β)` (and hence finite-box Holley–Stroock LSI
    for tail elimination, with zero external single-link Haar LSI assumption!). -/
theorem satisfiesSingleLinkLSI_of_condLSI {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox)
    {β ρ₁ : ℝ} (hβ : 0 ≤ β) (hρ₁ : 0 < ρ₁) (hcond : HasUniformSingleLinkCondLSI N β Λ ρ₁) :
    SatisfiesSingleLinkLSI N (ρ₁ * Real.exp (-12 * β)) := by
  let i₀ : Λ.boxLinks := ⟨⟨fun _ => 0, 0⟩, origin_link_mem_boxLinks Λ⟩
  let U₀ : FiniteBoxConfig N Λ := fun _ => 1
  set Z := singleLinkZ β Λ i₀ U₀
  have hZpos : 0 < Z := singleLinkZ_pos β Λ i₀ U₀
  let wInv : SUN N → ℝ := fun u => Z * (singleLinkWeight β Λ i₀ U₀ u)⁻¹
  have hw_cont : Continuous wInv :=
    continuous_const.mul ((continuous_singleLinkWeight_snd β Λ i₀ U₀).inv₀
      fun u => (singleLinkWeight_pos β Λ i₀ U₀ u).ne')
  have hc_min : 0 < Z := hZpos
  have hc_max : 0 < Z * Real.exp (12 * β) := mul_pos hZpos (Real.exp_pos _)
  have hw_lo : ∀ u, Z ≤ wInv u := fun u => by
    have hle1 : singleLinkWeight β Λ i₀ U₀ u ≤ 1 := (singleLinkWeight_bounds hN hβ Λ i₀ U₀ u).2
    have h1 : (1 : ℝ) ≤ (singleLinkWeight β Λ i₀ U₀ u)⁻¹ := by
      rw [one_le_inv₀ (singleLinkWeight_pos β Λ i₀ U₀ u)]; exact hle1
    simpa [wInv] using mul_le_mul_of_nonneg_left h1 hZpos.le
  have hw_hi : ∀ u, wInv u ≤ Z * Real.exp (12 * β) := fun u => by
    have hge : Real.exp (-12 * β) ≤ singleLinkWeight β Λ i₀ U₀ u :=
      (singleLinkWeight_bounds hN hβ Λ i₀ U₀ u).1
    have hinv : (singleLinkWeight β Λ i₀ U₀ u)⁻¹ ≤ Real.exp (12 * β) := by
      calc (singleLinkWeight β Λ i₀ U₀ u)⁻¹
          ≤ (Real.exp (-12 * β))⁻¹ := inv_anti₀ (Real.exp_pos _) hge
        _ = Real.exp (12 * β) := by rw [← Real.exp_neg]; ring_nf
    exact mul_le_mul_of_nonneg_left hinv hZpos.le
  have hν_eq : ∀ φ : SUN N → ℝ, Continuous φ →
      ∫ u, φ u ∂(SUNHaar.sunHaarMeasure N) =
        ∫ u, wInv u * φ u ∂(singleLinkCondMeasure N β Λ i₀ U₀) := by
    intro φ _
    rw [integral_singleLinkCondMeasure_eq_density]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [singleLinkCondDensity, wInv, Z]
    have hZ_ne : singleLinkZ β Λ i₀ U₀ ≠ 0 := hZpos.ne'
    have hw_ne : singleLinkWeight β Λ i₀ U₀ u ≠ 0 := (singleLinkWeight_pos β Λ i₀ U₀ u).ne'
    field_simp [hZ_ne, hw_ne]
  have hhs := singleLink_holley_stroock_lsi (singleLinkCondMeasure N β Λ i₀ U₀)
    (SUNHaar.sunHaarMeasure N) wInv hw_cont hc_min hc_max hρ₁ hw_lo hw_hi hν_eq (hcond i₀ U₀)
  have hratio : (Z / (Z * Real.exp (12 * β))) * ρ₁ = ρ₁ * Real.exp (-12 * β) := by
    have he : (Real.exp (12 * β))⁻¹ = Real.exp (-12 * β) := by
      rw [← Real.exp_neg]; ring_nf
    calc (Z / (Z * Real.exp (12 * β))) * ρ₁
        = ρ₁ * (Real.exp (12 * β))⁻¹ := by field_simp [hZpos.ne', (Real.exp_pos _).ne']
      _ = ρ₁ * Real.exp (-12 * β) := by rw [he]
  rw [hratio] at hhs
  exact hhs

/-- Finite-box Holley–Stroock LSI derived directly from `HasUniformSingleLinkCondLSI` (used to
    eliminate the tail entropy `Ent_μ(f^{(n)}²)` without any external Haar LSI hypothesis). -/
lemma finiteBox_lsi_of_condLSI {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox)
    {β ρ₁ : ℝ} (hβ : 0 ≤ β) (hρ₁ : 0 < ρ₁) (hcond : HasUniformSingleLinkCondLSI N β Λ ρ₁) :
    ∃ ρ_HS : ℝ, 0 < ρ_HS ∧ SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) ρ_HS := by
  have h1 := satisfiesSingleLinkLSI_of_condLSI hN Λ hβ hρ₁ hcond
  have hρ0 : 0 < ρ₁ * Real.exp (-12 * β) := mul_pos hρ₁ (Real.exp_pos _)
  have hbox := wilson_holley_stroock_boxLSI hN Λ hβ hρ0 (boxHaar_lsi_tensorize Λ hρ0 h1)
  exact ⟨ρ₁ * Real.exp (-12 * β) * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)),
    mul_pos hρ0 (Real.exp_pos _), hbox⟩

/-! ## 3. Single-Link Herbst Concentration & 4-Line Donsker–Varadhan Covariance Bound -/

/-- Single-link Herbst sub-Gaussian MGF bound for `lam > 0` under any probability measure `μ` on
    `SUN N` satisfying single-link LSI with constant `ρ > 0`. -/
lemma sun_herbst_subgaussian_pos {N : ℕ} (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    {ρ L : ℝ} (hρ : 0 < ρ)
    (hLSI : ∀ f : SUN N → ℝ, IsSUNC1 N f →
      sunMeasureEntropy N μ (fun u => (f u) ^ 2) ≤ (2 / ρ) * ∫ u, sunGammaIntrinsic N f u ∂μ)
    {ψ : SUN N → ℝ} (hψ : IsSUNC1 N ψ) (hLip : ∀ u, sunGammaIntrinsic N ψ u ≤ L ^ 2)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ u, Real.exp (lam * (ψ u - ∫ v, ψ v ∂μ)) ∂μ ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ)) := by
  set m : ℝ := ∫ v, ψ v ∂μ
  let ψ₀ : SUN N → ℝ := fun u => ψ u - m
  have hsub_cd : ContDiff ℝ 1 (fun x : ℝ => x - m) := contDiff_id.sub contDiff_const
  have hψ₀_C1 : IsSUNC1 N ψ₀ := (isSUNC1_comp_contDiff hψ hsub_cd).1
  have hψ₀_gam : ∀ u, sunGammaIntrinsic N ψ₀ u ≤ L ^ 2 := by
    intro u
    have hcomp := isSUNC1_comp_contDiff hψ hsub_cd
    have hder : deriv (fun x : ℝ => x - m) (ψ u) = 1 := ((hasDerivAt_id (ψ u)).sub_const m).deriv
    have heq := hcomp.2.2 u
    rw [hder, one_pow, one_mul] at heq
    rw [heq]
    exact hLip u
  have hψ₀_mean : ∫ u, ψ₀ u ∂μ = 0 := by
    have hψ_int : Integrable ψ μ := integrable_of_cont_sun hψ.1
    change ∫ u, (ψ u - m) ∂μ = 0
    rw [integral_sub hψ_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hψ₀_C1.1.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (Set.mem_univ _))
  have hψ₀_abs : ∀ u, |ψ₀ u| ≤ M := fun u => by simpa [Real.norm_eq_abs] using hM u (Set.mem_univ u)
  let Z : ℝ → ℝ := fun t => ∫ u, Real.exp (t * ψ₀ u) ∂μ
  let Z' : ℝ → ℝ := fun t => ∫ u, ψ₀ u * Real.exp (t * ψ₀ u) ∂μ
  have hZ_pos : ∀ t : ℝ, 0 < Z t := by
    intro t
    have hlo : ∀ u, Real.exp (-(|t| * M)) ≤ Real.exp (t * ψ₀ u) := fun u => by
      refine Real.exp_le_exp.mpr ?_
      have h1 : -(t * ψ₀ u) ≤ |t * ψ₀ u| := neg_le_abs _
      rw [abs_mul] at h1
      have h2 : |t| * |ψ₀ u| ≤ |t| * M := mul_le_mul_of_nonneg_left (hψ₀_abs u) (abs_nonneg t)
      linarith
    have hcont : Continuous (fun u => Real.exp (t * ψ₀ u)) :=
      Real.continuous_exp.comp (continuous_const.mul hψ₀_C1.1)
    have hle : ∫ _u : SUN N, Real.exp (-(|t| * M)) ∂μ ≤ Z t :=
      integral_mono (integrable_const _) (integrable_of_cont_sun hcont) hlo
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hZ_zero : Z 0 = 1 := by simp [Z]
  have hZ'_zero : Z' 0 = 0 := by simpa [Z'] using hψ₀_mean
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (Z' t) t := by
    intro t
    let B : ℝ := M * Real.exp ((|t| + 1) * M)
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun s u => Real.exp (s * ψ₀ u))
      (F' := fun s u => ψ₀ u * Real.exp (s * ψ₀ u))
      (x₀ := t) (bound := fun _ => B) (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s =>
        (Real.continuous_exp.comp (continuous_const.mul hψ₀_C1.1)).aestronglyMeasurable)
      (integrable_of_cont_sun
        (Real.continuous_exp.comp (continuous_const.mul hψ₀_C1.1)))
      ((hψ₀_C1.1.mul (Real.continuous_exp.comp (continuous_const.mul hψ₀_C1.1))).aestronglyMeasurable)
      (ae_of_all _ fun u s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hs_le : |s| ≤ |t| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          linarith [abs_sub_abs_le_abs_sub s t]
        have hexp : Real.exp (s * ψ₀ u) ≤ Real.exp ((|t| + 1) * M) := by
          refine Real.exp_le_exp.mpr ?_
          calc s * ψ₀ u ≤ |s * ψ₀ u| := le_abs_self _
            _ = |s| * |ψ₀ u| := abs_mul _ _
            _ ≤ (|t| + 1) * M := mul_le_mul hs_le (hψ₀_abs u) (abs_nonneg _) (by positivity)
        exact mul_le_mul (hψ₀_abs u) hexp (Real.exp_pos _).le hM_nn)
      (integrable_const B)
      (ae_of_all _ fun u s _ => by
        have h1 : HasDerivAt (fun r : ℝ => r * ψ₀ u) (ψ₀ u) s := by
          simpa using (hasDerivAt_id s).mul_const (ψ₀ u)
        simpa [mul_comm] using h1.exp)
    exact key.2
  have hLSI_ineq : ∀ t : ℝ, t * Z' t - Z t * Real.log (Z t) ≤ (t ^ 2 * L ^ 2 / (2 * ρ)) * Z t := by
    intro t
    let φ : ℝ → ℝ := fun x => Real.exp ((t / 2) * x)
    have hφ : ContDiff ℝ 1 φ := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hcomp := isSUNC1_comp_contDiff hψ₀_C1 hφ
    let g : SUN N → ℝ := fun u => φ (ψ₀ u)
    have hlsi := hLSI g hcomp.1
    have hgsq : ∀ u, (g u) ^ 2 = Real.exp (t * ψ₀ u) := fun u => by
      simp only [g, φ, sq, ← Real.exp_add]; congr 1; ring
    have hent : sunMeasureEntropy N μ (fun u => (g u) ^ 2) = t * Z' t - Z t * Real.log (Z t) := by
      unfold sunMeasureEntropy
      simp_rw [hgsq, Real.log_exp]
      congr 1
      have hre : (fun u => Real.exp (t * ψ₀ u) * (t * ψ₀ u)) =
          fun u => t * (ψ₀ u * Real.exp (t * ψ₀ u)) := by funext u; ring
      rw [hre, integral_const_mul]
    have hφ_deriv : ∀ x : ℝ, deriv φ x = (t / 2) * φ x := fun x => by
      have h1 : HasDerivAt (fun r : ℝ => (t / 2) * r) (t / 2) x := by
        simpa using (hasDerivAt_id x).const_mul (t / 2)
      exact (by simpa [φ, mul_comm] using h1.exp : HasDerivAt φ ((t / 2) * φ x) x).deriv
    have hgam_le : ∀ u, sunGammaIntrinsic N g u ≤ (t ^ 2 * L ^ 2 / 4) * Real.exp (t * ψ₀ u) := by
      intro u
      rw [hcomp.2.2 u, hφ_deriv (ψ₀ u)]
      have hsq : ((t / 2) * φ (ψ₀ u)) ^ 2 = (t ^ 2 / 4) * Real.exp (t * ψ₀ u) := by
        have h := hgsq u; dsimp only [g] at h
        calc ((t / 2) * φ (ψ₀ u)) ^ 2 = (t ^ 2 / 4) * (φ (ψ₀ u)) ^ 2 := by ring
          _ = (t ^ 2 / 4) * Real.exp (t * ψ₀ u) := by rw [h]
      rw [hsq]
      calc (t ^ 2 / 4) * Real.exp (t * ψ₀ u) * sunGammaIntrinsic N ψ₀ u
          ≤ (t ^ 2 / 4) * Real.exp (t * ψ₀ u) * L ^ 2 :=
            mul_le_mul_of_nonneg_left (hψ₀_gam u) (by positivity)
        _ = (t ^ 2 * L ^ 2 / 4) * Real.exp (t * ψ₀ u) := by ring
    have hgam_cont : Continuous (sunGammaIntrinsic N g) :=
      continuous_finsetSum _ fun a _ => (hcomp.1.2 a).1.pow 2
    have hrhs_cont : Continuous (fun u => (t ^ 2 * L ^ 2 / 4) * Real.exp (t * ψ₀ u)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hψ₀_C1.1))
    have hint_le : ∫ u, sunGammaIntrinsic N g u ∂μ ≤ (t ^ 2 * L ^ 2 / 4) * Z t := by
      calc ∫ u, sunGammaIntrinsic N g u ∂μ
          ≤ ∫ u, (t ^ 2 * L ^ 2 / 4) * Real.exp (t * ψ₀ u) ∂μ :=
            integral_mono (integrable_of_cont_sun hgam_cont)
              (integrable_of_cont_sun hrhs_cont) hgam_le
        _ = (t ^ 2 * L ^ 2 / 4) * Z t := integral_const_mul _ _
    rw [hent] at hlsi
    calc t * Z' t - Z t * Real.log (Z t)
        ≤ (2 / ρ) * ∫ u, sunGammaIntrinsic N g u ∂μ := hlsi
      _ ≤ (2 / ρ) * ((t ^ 2 * L ^ 2 / 4) * Z t) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (t ^ 2 * L ^ 2 / (2 * ρ)) * Z t := by field_simp; ring
  let H : ℝ → ℝ := fun t => if t = 0 then 0 else Real.log (Z t) / t
  let χ : ℝ → ℝ := fun t => H t - (L ^ 2 / (2 * ρ)) * t
  have hlogZ_deriv0 : HasDerivAt (fun t => Real.log (Z t)) 0 0 := by
    simpa [hZ'_zero, hZ_zero] using (hZ_deriv 0).log (hZ_pos 0).ne'
  have hH_cont0 : ContinuousAt H 0 := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hlogZ_deriv0
    have hslope' : Tendsto (fun t : ℝ => Real.log (Z t) / t) (𝓝[≠] 0) (𝓝 0) :=
      hslope.congr fun t => by simp [hZ_zero, Real.log_one, div_eq_inv_mul]
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope' ε hε
    refine ⟨δ, hδ, fun t ht => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0; simpa [H] using hε
    · simpa [H, ht0] using hball ht0 ht
  have hH_deriv_pos : ∀ t : ℝ, 0 < t →
      HasDerivAt H ((t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2) t := by
    intro t ht
    have hdiv_d : HasDerivAt (fun s => Real.log (Z s) / s)
        (((Z' t / Z t) * t - Real.log (Z t) * 1) / t ^ 2) t :=
      ((hZ_deriv t).log (hZ_pos t).ne').div (hasDerivAt_id t) ht.ne'
    have hdiv_d' : HasDerivAt (fun s => Real.log (Z s) / s)
        ((t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2) t := by
      rwa [show ((Z' t / Z t) * t - Real.log (Z t) * 1) / t ^ 2 =
        (t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2 by ring] at hdiv_d
    exact hdiv_d'.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) => ite_eq_right hs.ne')
  have hχ_contOn : ContinuousOn χ (Set.Icc 0 lam) := by
    intro t ht
    have hHt : ContinuousAt H t := by
      by_cases ht0 : t = 0
      · subst ht0; exact hH_cont0
      · exact (hH_deriv_pos t (lt_of_le_of_ne ht.1 (Ne.symm ht0))).continuousAt
    exact (hHt.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hχ_deriv : ∀ t ∈ interior (Set.Icc 0 lam),
      HasDerivWithinAt χ ((t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2 - L ^ 2 / (2 * ρ))
        (interior (Set.Icc 0 lam)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hd2 : HasDerivAt (fun s => (L ^ 2 / (2 * ρ)) * s) (L ^ 2 / (2 * ρ)) t := by
      simpa using (hasDerivAt_id t).const_mul (L ^ 2 / (2 * ρ))
    exact ((hH_deriv_pos t ht.1).sub hd2).hasDerivWithinAt
  have hχ_nonpos : ∀ t ∈ interior (Set.Icc 0 lam),
      (t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2 - L ^ 2 / (2 * ρ) ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have hZt_pos : 0 < Z t := hZ_pos t
    have hden_pos : 0 < t ^ 2 * Z t := mul_pos (sq_pos_of_pos ht.1) hZt_pos
    have hdiv := (div_le_iff₀ hden_pos).mpr (by
      calc t * Z' t - Z t * Real.log (Z t)
          ≤ (t ^ 2 * L ^ 2 / (2 * ρ)) * Z t := hLSI_ineq t
        _ = (L ^ 2 / (2 * ρ)) * (t ^ 2 * Z t) := by ring)
    have hrew : (t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2 =
        (t * Z' t - Z t * Real.log (Z t)) / (t ^ 2 * Z t) := by
      field_simp [hZt_pos.ne', ht.1.ne']
    rw [hrew]
    linarith
  have hle0 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 lam)
    hχ_contOn hχ_deriv hχ_nonpos ⟨le_rfl, hlam.le⟩ ⟨hlam.le, le_rfl⟩ hlam.le
  have hχ0 : χ 0 = 0 := by simp [χ, H]
  have hχlam : χ lam = Real.log (Z lam) / lam - (L ^ 2 / (2 * ρ)) * lam := by
    simp [χ, H, hlam.ne']
  rw [hχ0, hχlam] at hle0
  have hlog_le : Real.log (Z lam) ≤ lam ^ 2 * L ^ 2 / (2 * ρ) := by
    have h2 := (div_le_iff₀ hlam).mp (by linarith : Real.log (Z lam) / lam ≤ (L ^ 2 / (2 * ρ)) * lam)
    linarith [show (L ^ 2 / (2 * ρ)) * lam * lam = lam ^ 2 * L ^ 2 / (2 * ρ) by ring]
  calc Z lam = Real.exp (Real.log (Z lam)) := (Real.exp_log (hZ_pos lam)).symm
    _ ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ)) := Real.exp_le_exp.mpr hlog_le

/-- **4-Line Donsker–Varadhan + Single-Link Herbst Covariance Bound**:
    For any probability measure `μ` on `SUN N` obeying LSI(`ρ₁`), any strictly positive `f ∈ IsSUNC1`,
    and any `ψ ∈ IsSUNC1` with `sunGammaIntrinsic N ψ ≤ κ²` (`0 ≤ κ`):
    `|∫ (ψ - E_μ[ψ]) f² dμ| ≤ (2 κ / ρ₁) * √(∫ f² dμ) * √(∫ sunGammaIntrinsic N f dμ)`. -/
theorem abs_sun_cov_le_donsker_varadhan {N : ℕ} (μ : Measure (SUN N)) [IsProbabilityMeasure μ]
    {ρ₁ κ : ℝ} (hρ₁ : 0 < ρ₁) (hκ : 0 ≤ κ)
    (hLSI : ∀ g : SUN N → ℝ, IsSUNC1 N g →
      sunMeasureEntropy N μ (fun u => (g u) ^ 2) ≤ (2 / ρ₁) * ∫ u, sunGammaIntrinsic N g u ∂μ)
    {f ψ : SUN N → ℝ} (hf : IsSUNC1 N f) (hf_pos : ∀ u, 0 < f u)
    (hψ : IsSUNC1 N ψ) (hψ_lip : ∀ u, sunGammaIntrinsic N ψ u ≤ κ ^ 2) :
    |∫ u, (ψ u - ∫ v, ψ v ∂μ) * (f u) ^ 2 ∂μ| ≤
      (2 * κ / ρ₁) * Real.sqrt (∫ u, (f u) ^ 2 ∂μ) *
        Real.sqrt (∫ u, sunGammaIntrinsic N f u ∂μ) := by
  have hone_sided : ∀ (φ : SUN N → ℝ), IsSUNC1 N φ → (∀ u, sunGammaIntrinsic N φ u ≤ κ ^ 2) →
      ∫ u, (φ u - ∫ v, φ v ∂μ) * (f u) ^ 2 ∂μ ≤
        (2 * κ / ρ₁) * Real.sqrt (∫ u, (f u) ^ 2 ∂μ) *
          Real.sqrt (∫ u, sunGammaIntrinsic N f u ∂μ) := by
    intro φ hφ hφ_lip
    set A : ℝ := ∫ u, (f u) ^ 2 ∂μ
    set D : ℝ := ∫ u, sunGammaIntrinsic N f u ∂μ
    have hA_pos : 0 < A := by
      obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), Set.mem_univ _⟩
        (hf.1.pow 2).continuousOn
      have hle : ∫ _u : SUN N, (f u₀) ^ 2 ∂μ ≤ A :=
        integral_mono (integrable_const _) (integrable_of_cont_sun (hf.1.pow 2))
          fun u => hmin (Set.mem_univ u)
      rw [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (sq_pos_of_pos (hf_pos u₀)) hle
    have hD_nn : 0 ≤ D := integral_nonneg fun u => Finset.sum_nonneg fun _ _ => sq_nonneg _
    let r : SUN N → ℝ := fun u => (f u) ^ 2 / A
    have hr_cont : Continuous r := (hf.1.pow 2).div_const A
    have hr_pos : ∀ u, 0 < r u := fun u => div_pos (sq_pos_of_pos (hf_pos u)) hA_pos
    have hr_int : ∫ u, r u ∂μ = 1 := by
      simp only [r, integral_div]
      exact div_self hA_pos.ne'
    set E : ℝ := ∫ u, r u * Real.log (r u) ∂μ
    have hE_eq : E = sunMeasureEntropy N μ r := by
      unfold sunMeasureEntropy; rw [hr_int, Real.log_one, mul_zero, sub_zero]
    have hE_nn : 0 ≤ E := hE_eq ▸ sunMeasureEntropy_nonneg μ hr_cont hr_pos
    have hE_scale : E = sunMeasureEntropy N μ (fun u => (f u) ^ 2) / A := by
      have hpt : (fun u => r u * Real.log (r u)) =
          fun u => ((f u) ^ 2 * Real.log ((f u) ^ 2) - Real.log A * (f u) ^ 2) / A := by
        funext u
        simp only [r]
        rw [Real.log_div (sq_pos_of_pos (hf_pos u)).ne' hA_pos.ne']
        ring
      have hf2log_int : Integrable (fun u => (f u) ^ 2 * Real.log ((f u) ^ 2)) μ :=
        integrable_of_cont_sun (Real.continuous_mul_log.comp (hf.1.pow 2))
      have hf2_mul_int : Integrable (fun u => Real.log A * (f u) ^ 2) μ :=
        (integrable_of_cont_sun (hf.1.pow 2)).const_mul (Real.log A)
      dsimp only [E]
      rw [hpt, integral_div, integral_sub hf2log_int hf2_mul_int, integral_const_mul]
      unfold sunMeasureEntropy
      ring
    have hE_le : E ≤ (2 / (ρ₁ * A)) * D := by
      rw [hE_scale]
      calc sunMeasureEntropy N μ (fun u => (f u) ^ 2) / A
          ≤ ((2 / ρ₁) * D) / A := div_le_div_of_nonneg_right (hLSI f hf) hA_pos.le
        _ = (2 / (ρ₁ * A)) * D := by ring
    let φ₀ : SUN N → ℝ := fun u => φ u - ∫ v, φ v ∂μ
    have hφ₀_cont : Continuous φ₀ := hφ.1.sub continuous_const
    -- 4-line Donsker–Varadhan + Herbst: `∀ lam > 0, ∫ r φ₀ ≤ E / lam + lam κ² / (2 ρ₁)`.
    have hDV : ∀ lam : ℝ, 0 < lam →
        ∫ u, r u * φ₀ u ∂μ ≤ E / lam + lam * κ ^ 2 / (2 * ρ₁) := by
      intro lam hlam
      set Z := ∫ u, Real.exp (lam * φ₀ u) ∂μ
      have hZ_pos : 0 < Z := by
        have hcont : Continuous (fun u => Real.exp (lam * φ₀ u)) :=
          Real.continuous_exp.comp (continuous_const.mul hφ₀_cont)
        obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), Set.mem_univ _⟩ hcont.continuousOn
        have hle : ∫ _u : SUN N, Real.exp (lam * φ₀ u₀) ∂μ ≤ Z :=
          integral_mono (integrable_const _) (integrable_of_cont_sun hcont)
            fun u => hmin (Set.mem_univ u)
        rw [integral_const, probReal_univ, one_smul] at hle
        exact lt_of_lt_of_le (Real.exp_pos _) hle
      let q : SUN N → ℝ := fun u => Real.exp (lam * φ₀ u) / Z
      have hq_pos : ∀ u, 0 < q u := fun u => div_pos (Real.exp_pos _) hZ_pos
      have hq_int : ∫ u, q u ∂μ = 1 := by
        simp only [q, integral_div]
        exact div_self hZ_pos.ne'
      have hpt_nn : ∀ u, 0 ≤ r u * Real.log (r u) - lam * (r u * φ₀ u) +
          Real.log Z * r u - r u + q u := fun u => by
        have h0 := mul_log_div_sub_add_nonneg (hr_pos u) (hq_pos u)
        have hlog : Real.log (r u / q u) = Real.log (r u) - lam * φ₀ u + Real.log Z := by
          dsimp only [q]
          rw [Real.log_div (hr_pos u).ne' (hq_pos u).ne',
            Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
          ring
        rw [hlog] at h0
        linarith
      have h1 : Integrable (fun u => r u * Real.log (r u)) μ :=
        integrable_of_cont_sun (Real.continuous_mul_log.comp hr_cont)
      have h2 : Integrable (fun u => lam * (r u * φ₀ u)) μ :=
        (integrable_of_cont_sun (hr_cont.mul hφ₀_cont)).const_mul lam
      have h3 : Integrable (fun u => Real.log Z * r u) μ :=
        (integrable_of_cont_sun hr_cont).const_mul (Real.log Z)
      have h4 : Integrable r μ := integrable_of_cont_sun hr_cont
      have h5 : Integrable q μ :=
        integrable_of_cont_sun
          ((Real.continuous_exp.comp (continuous_const.mul hφ₀_cont)).div_const Z)
      have h12 : Integrable (fun u => r u * Real.log (r u) - lam * (r u * φ₀ u)) μ := h1.sub h2
      have h123 : Integrable (fun u => (r u * Real.log (r u) - lam * (r u * φ₀ u)) +
          Real.log Z * r u) μ := h12.add h3
      have h1234 : Integrable (fun u => ((r u * Real.log (r u) - lam * (r u * φ₀ u)) +
          Real.log Z * r u) - r u) μ := h123.sub h4
      have hint_nn : 0 ≤ ∫ u, ((((r u * Real.log (r u) - lam * (r u * φ₀ u)) +
          Real.log Z * r u) - r u) + q u) ∂μ := integral_nonneg hpt_nn
      rw [integral_add h1234 h5, integral_sub h123 h4, integral_add h12 h3, integral_sub h1 h2,
        integral_const_mul, integral_const_mul, hr_int, hq_int] at hint_nn
      have hherbst := sun_herbst_subgaussian_pos μ hρ₁ hLSI hφ hφ_lip hlam
      have hlogZ : Real.log Z ≤ lam ^ 2 * κ ^ 2 / (2 * ρ₁) := by
        calc Real.log Z ≤ Real.log (Real.exp (lam ^ 2 * κ ^ 2 / (2 * ρ₁))) :=
              Real.log_le_log hZ_pos hherbst
          _ = lam ^ 2 * κ ^ 2 / (2 * ρ₁) := Real.log_exp _
      have hlam_bound : lam * ∫ u, r u * φ₀ u ∂μ ≤ E + lam ^ 2 * κ ^ 2 / (2 * ρ₁) := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hlam_bound hlam.le
      rw [mul_div_cancel_left₀ _ hlam.ne'] at hdiv
      calc ∫ u, r u * φ₀ u ∂μ ≤ (E + lam ^ 2 * κ ^ 2 / (2 * ρ₁)) / lam := hdiv
        _ = E / lam + lam * κ ^ 2 / (2 * ρ₁) := by field_simp [hlam.ne', hρ₁.ne']
    -- Optimize `lam > 0` to obtain `∫ r φ₀ ≤ κ * √(2 E / ρ₁)`.
    have hopt : ∫ u, r u * φ₀ u ∂μ ≤ κ * Real.sqrt (2 * E / ρ₁) := by
      rcases eq_or_lt_of_le hκ with hκ0 | hκ_pos
      · rw [← hκ0, zero_mul]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlam_pos : 0 < (E + 1) / ε := div_pos (by linarith) hε
        have h1 := hDV ((E + 1) / ε) hlam_pos
        rw [← hκ0] at h1
        simp only [zero_pow two_ne_zero, mul_zero, zero_div, add_zero] at h1
        have h2 : E / ((E + 1) / ε) ≤ ε := by
          rw [div_div_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < E + 1)]
          nlinarith
        linarith
      · rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
        · rw [← hE0]; simp only [mul_zero, zero_div, Real.sqrt_zero, mul_zero]
          refine le_of_forall_pos_le_add fun ε hε => ?_
          have hlam_pos : 0 < ε * ρ₁ / κ ^ 2 := by positivity
          have h1 := hDV (ε * ρ₁ / κ ^ 2) hlam_pos
          rw [← hE0, zero_div, zero_add] at h1
          have h2 : (ε * ρ₁ / κ ^ 2) * κ ^ 2 / (2 * ρ₁) = ε / 2 := by
            field_simp [hρ₁.ne', hκ_pos.ne']
          linarith
        · set lam : ℝ := Real.sqrt (2 * ρ₁ * E) / κ
          have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr (by positivity)) hκ_pos
          have h1 := hDV lam hlam_pos
          have hsqrt_div : Real.sqrt (2 * E / ρ₁) = Real.sqrt (2 * ρ₁ * E) / ρ₁ := by
            have heq : 2 * E / ρ₁ = (2 * ρ₁ * E) / ρ₁ ^ 2 := by field_simp [hρ₁.ne']
            rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hρ₁.le]
          have hcalc : E / lam + lam * κ ^ 2 / (2 * ρ₁) = κ * Real.sqrt (2 * E / ρ₁) := by
            rw [hsqrt_div]
            dsimp only [lam]
            have hs_ne : Real.sqrt (2 * ρ₁ * E) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hterm1 : E / (Real.sqrt (2 * ρ₁ * E) / κ) =
                (κ * Real.sqrt (2 * ρ₁ * E)) / (2 * ρ₁) := by
              rw [div_div_eq_mul_div, div_eq_div_iff hs_ne (by positivity)]
              have hsq : Real.sqrt (2 * ρ₁ * E) * Real.sqrt (2 * ρ₁ * E) = 2 * ρ₁ * E :=
                Real.mul_self_sqrt (by positivity)
              calc E * κ * (2 * ρ₁) = κ * (2 * ρ₁ * E) := by ring
                _ = κ * (Real.sqrt (2 * ρ₁ * E) * Real.sqrt (2 * ρ₁ * E)) := by rw [hsq]
                _ = κ * Real.sqrt (2 * ρ₁ * E) * Real.sqrt (2 * ρ₁ * E) := by ring
            have hterm2 : (Real.sqrt (2 * ρ₁ * E) / κ) * κ ^ 2 / (2 * ρ₁) =
                (κ * Real.sqrt (2 * ρ₁ * E)) / (2 * ρ₁) := by
              field_simp [hκ_pos.ne', hρ₁.ne']
            rw [hterm1, hterm2]
            ring
          linarith
    have hsqrt_bound : κ * Real.sqrt (2 * E / ρ₁) ≤ (2 * κ / ρ₁) * (Real.sqrt D / Real.sqrt A) := by
      have h1 : 2 * E / ρ₁ ≤ 4 * D / (ρ₁ ^ 2 * A) := by
        calc 2 * E / ρ₁ ≤ 2 * ((2 / (ρ₁ * A)) * D) / ρ₁ :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le (by norm_num)) hρ₁.le
          _ = 4 * D / (ρ₁ ^ 2 * A) := by field_simp [hρ₁.ne', hA_pos.ne']; ring
      have h2 : Real.sqrt (2 * E / ρ₁) ≤ Real.sqrt (4 * D / (ρ₁ ^ 2 * A)) :=
        Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (4 * D / (ρ₁ ^ 2 * A)) = (2 / ρ₁) * (Real.sqrt D / Real.sqrt A) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          Real.sqrt_mul (sq_nonneg ρ₁), Real.sqrt_sq hρ₁.le,
          show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      calc κ * Real.sqrt (2 * E / ρ₁)
          ≤ κ * ((2 / ρ₁) * (Real.sqrt D / Real.sqrt A)) :=
            mul_le_mul_of_nonneg_left (h3 ▸ h2) hκ
        _ = (2 * κ / ρ₁) * (Real.sqrt D / Real.sqrt A) := by ring
    have hA_mul : ∫ u, φ₀ u * (f u) ^ 2 ∂μ = A * ∫ u, r u * φ₀ u ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [r]
      field_simp [hA_pos.ne']
    rw [show (∫ u, (φ u - ∫ v, φ v ∂μ) * (f u) ^ 2 ∂μ) = ∫ u, φ₀ u * (f u) ^ 2 ∂μ from rfl, hA_mul]
    calc A * ∫ u, r u * φ₀ u ∂μ
        ≤ A * ((2 * κ / ρ₁) * (Real.sqrt D / Real.sqrt A)) :=
          mul_le_mul_of_nonneg_left (hopt.trans hsqrt_bound) hA_pos.le
      _ = (2 * κ / ρ₁) * Real.sqrt A * Real.sqrt D := by
          have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
          have hsA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          field_simp [hsA_ne]
          rw [hsA]; ring
  refine abs_le.mpr ⟨?_, hone_sided ψ hψ hψ_lip⟩
  have hneg_comp := isSUNC1_comp_contDiff hψ contDiff_neg
  have hneg_lip : ∀ u, sunGammaIntrinsic N (fun v => -ψ v) u ≤ κ ^ 2 := fun u => by
    rw [hneg_comp.2.2 u]; simp [hψ_lip u]
  have hneg := hone_sided (fun v => -ψ v) hneg_comp.1 hneg_lip
  have hmean_neg : ∫ v, -ψ v ∂μ = -∫ v, ψ v ∂μ := integral_neg ψ
  have heq : ∫ u, (-ψ u - ∫ v, -ψ v ∂μ) * (f u) ^ 2 ∂μ =
      -(∫ u, (ψ u - ∫ v, ψ v ∂μ) * (f u) ^ 2 ∂μ) := by
    rw [← integral_neg (fun u => (ψ u - ∫ v, ψ v ∂μ) * (f u) ^ 2)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hmean_neg]
    ring
  rw [heq] at hneg
  linarith

/-! ## 4. Exact 4D Cross-Hessian Bound & Single-Step Gradient Contraction -/

/-- Single-link local Hamiltonian `H_i(U) = β ∑_{p ∈ Λ_P, i ∈ ∂p} s_p(U)`. -/
def singleLinkHamiltonian {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  wilsonAction β (Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p))
    (extendBoxConfig U)

/-- Smooth ambient extension of the Wilson action restricted to an arbitrary plaquette set `P`. -/
def plaqSetActionAmb {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette)
    (V : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N) : ℝ :=
  β * ∑ p ∈ P,
    (1 - ((1 : ℝ) / (N : ℝ)) *
      (∑ k : Fin N,
        WilsonHessianBakryEmery.matMulAmb
          (WilsonHessianBakryEmery.matMulAmb
            (WilsonHessianBakryEmery.matMulAmb
              (WilsonHessianBakryEmery.extendBoxMat V ⟨p.site, p.dir1⟩)
              (WilsonHessianBakryEmery.extendBoxMat V ⟨shiftSite p.site p.dir1, p.dir2⟩))
            (WilsonHessianBakryEmery.matStarAmb
              (WilsonHessianBakryEmery.extendBoxMat V ⟨shiftSite p.site p.dir2, p.dir1⟩)))
          (WilsonHessianBakryEmery.matStarAmb
            (WilsonHessianBakryEmery.extendBoxMat V ⟨p.site, p.dir2⟩)) k k).re)

/-- Smooth ambient extension of `singleLinkHamiltonian β Λ i`. -/
def singleLinkHamiltonianAmb {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (V : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N) : ℝ :=
  plaqSetActionAmb β Λ (Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p)) V

lemma contDiff_plaqSetActionAmb {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette)
    (n : WithTop ℕ∞) :
    ContDiff ℝ n (plaqSetActionAmb (N := N) β Λ P) := by
  unfold plaqSetActionAmb
  refine contDiff_const.mul (ContDiff.sum fun p _ => ?_)
  refine contDiff_const.sub (contDiff_const.mul ?_)
  refine Complex.reCLM.contDiff.comp (ContDiff.sum fun k _ => ?_)
  have h1 := WilsonHessianBakryEmery.contDiff_extendBoxMat (N := N) (Λ := Λ) ⟨p.site, p.dir1⟩ n
  have h2 := WilsonHessianBakryEmery.contDiff_extendBoxMat (N := N) (Λ := Λ)
    ⟨shiftSite p.site p.dir1, p.dir2⟩ n
  have h3 := WilsonHessianBakryEmery.contDiff_matStarAmb
    (WilsonHessianBakryEmery.contDiff_extendBoxMat (N := N) (Λ := Λ)
      ⟨shiftSite p.site p.dir2, p.dir1⟩ n)
  have h4 := WilsonHessianBakryEmery.contDiff_matStarAmb
    (WilsonHessianBakryEmery.contDiff_extendBoxMat (N := N) (Λ := Λ) ⟨p.site, p.dir2⟩ n)
  have hm := WilsonHessianBakryEmery.contDiff_matMulAmb
    (WilsonHessianBakryEmery.contDiff_matMulAmb
      (WilsonHessianBakryEmery.contDiff_matMulAmb h1 h2) h3) h4
  exact (contDiff_apply ℝ _ k).comp ((contDiff_apply ℝ _ k).comp hm)

lemma contDiff_singleLinkHamiltonianAmb {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (n : WithTop ℕ∞) :
    ContDiff ℝ n (singleLinkHamiltonianAmb (N := N) β Λ i) :=
  contDiff_plaqSetActionAmb β Λ _ n

lemma plaqSetActionAmb_boxMatrixVal {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {P : Finset Plaquette} (hP : P ⊆ Λ.boxPlaquettes) (U : FiniteBoxConfig N Λ) :
    plaqSetActionAmb β Λ P (WilsonHessianBakryEmery.boxMatrixVal U) =
      wilsonAction β P (extendBoxConfig U) := by
  unfold plaqSetActionAmb wilsonAction wilsonPlaquetteDensity
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
  have ⟨hl1, hl2, hl3, hl4⟩ := WilsonHessianBakryEmery.boxPlaquettes_links_mem_boxLinks (hP hp)
  refine congrArg (fun r : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) * r) ?_
  unfold plaquetteHolonomy WilsonHessianBakryEmery.extendBoxMat extendBoxConfig
    WilsonHessianBakryEmery.boxMatrixVal
  simp only [hl1, hl2, hl3, hl4, ↓reduceDIte]
  rfl

lemma singleLinkHamiltonianAmb_boxMatrixVal {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) :
    singleLinkHamiltonianAmb β Λ i (WilsonHessianBakryEmery.boxMatrixVal U) =
      singleLinkHamiltonian β Λ i U :=
  plaqSetActionAmb_boxMatrixVal β Λ (Finset.filter_subset _ _) U

/-- A plaquette not containing link `i` has identically zero ambient `D_{i, a}` derivative. -/
lemma boxLeftDerivAmb_plaqSetActionAmb_disjoint {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (i : Λ.boxLinks) (a : GellMannIndex N)
    (V : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N) :
    WilsonHessianBakryEmery.boxLeftDerivAmb i a
      (plaqSetActionAmb β Λ (Λ.boxPlaquettes.filter (fun p => i.1 ∉ plaquetteBoundaryLinks p))) V = 0 := by
  set P_out := Λ.boxPlaquettes.filter (fun p => i.1 ∉ plaquetteBoundaryLinks p)
  have hconst : ∀ W : Fin N → Fin N → ℂ,
      plaqSetActionAmb β Λ P_out (WilsonHessianBakryEmery.embedLink V i W) =
        plaqSetActionAmb β Λ P_out V := by
    intro W
    unfold plaqSetActionAmb
    refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
    have hi_not : i.1 ∉ plaquetteBoundaryLinks p := (Finset.mem_filter.mp hp).2
    have hext : ∀ l ∈ plaquetteBoundaryLinks p,
        WilsonHessianBakryEmery.extendBoxMat (WilsonHessianBakryEmery.embedLink V i W) l =
          WilsonHessianBakryEmery.extendBoxMat V l := by
      intro l hl
      unfold WilsonHessianBakryEmery.extendBoxMat WilsonHessianBakryEmery.embedLink
      by_cases hlb : l ∈ Λ.boxLinks
      · simp only [hlb, ↓reduceDIte]
        have hne : (⟨l, hlb⟩ : Λ.boxLinks) ≠ i := fun h => hi_not (congrArg Subtype.val h ▸ hl)
        exact Function.update_of_ne hne W V
      · simp only [hlb, ↓reduceDIte]
        rfl
    have h1 := hext ⟨p.site, p.dir1⟩ (by simp [plaquetteBoundaryLinks])
    have h2 := hext ⟨shiftSite p.site p.dir1, p.dir2⟩ (by simp [plaquetteBoundaryLinks])
    have h3 := hext ⟨shiftSite p.site p.dir2, p.dir1⟩ (by simp [plaquetteBoundaryLinks])
    have h4 := hext ⟨p.site, p.dir2⟩ (by simp [plaquetteBoundaryLinks])
    rw [h1, h2, h3, h4]
  have hld := WilsonHessianBakryEmery.leftDerivMat_comp_embedLink i (gellMann N a)
    (contDiff_plaqSetActionAmb β Λ P_out 1) V (V i)
  have hupd : WilsonHessianBakryEmery.embedLink V i (V i) = V := Function.update_eq_self i V
  rw [hupd] at hld
  change WilsonHessianBakryEmery.boxLeftDerivMatAmb i (gellMann N a)
      (plaqSetActionAmb β Λ P_out) V = 0
  rw [← hld]
  unfold BakryEmerySUN.leftDerivMat
  have hfun : (fun Z => plaqSetActionAmb β Λ P_out (WilsonHessianBakryEmery.embedLink V i Z)) =
      fun _ => plaqSetActionAmb β Λ P_out V := funext hconst
  rw [hfun, fderiv_const_apply]
  rfl

/-- For `i ≠ j`, the mixed second derivative `D_{i, a} D_{j, b} H_i` equals `D_{i, a} D_{j, b} S_W`. -/
lemma boxLeftDerivAmb_singleLinkHamiltonianAmb_cross {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {i j : Λ.boxLinks} (hne : i ≠ j) (a b : GellMannIndex N)
    (V : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N) :
    WilsonHessianBakryEmery.boxLeftDerivAmb i a
      (WilsonHessianBakryEmery.boxLeftDerivAmb j b (singleLinkHamiltonianAmb β Λ i)) V =
    WilsonHessianBakryEmery.boxLeftDerivAmb i a
      (WilsonHessianBakryEmery.boxLeftDerivAmb j b (WilsonHessianBakryEmery.wilsonActionAmb β Λ)) V := by
  set P_in := Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p)
  set P_out := Λ.boxPlaquettes.filter (fun p => i.1 ∉ plaquetteBoundaryLinks p)
  have hsplit : WilsonHessianBakryEmery.wilsonActionAmb (N := N) β Λ =
      fun W => singleLinkHamiltonianAmb β Λ i W + plaqSetActionAmb β Λ P_out W := by
    funext W
    unfold WilsonHessianBakryEmery.wilsonActionAmb singleLinkHamiltonianAmb plaqSetActionAmb
    rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
  have hPin2 : ContDiff ℝ 2 (singleLinkHamiltonianAmb (N := N) β Λ i) :=
    contDiff_singleLinkHamiltonianAmb β Λ i 2
  have hPout2 : ContDiff ℝ 2 (plaqSetActionAmb (N := N) β Λ P_out) :=
    contDiff_plaqSetActionAmb β Λ P_out 2
  have hDjb : WilsonHessianBakryEmery.boxLeftDerivAmb j b (WilsonHessianBakryEmery.wilsonActionAmb β Λ) =
      fun W => WilsonHessianBakryEmery.boxLeftDerivAmb j b (singleLinkHamiltonianAmb β Λ i) W +
        WilsonHessianBakryEmery.boxLeftDerivAmb j b (plaqSetActionAmb β Λ P_out) W := by
    funext W
    rw [hsplit]
    exact WilsonHessianBakryEmery.boxLeftDerivMatAmb_add j (gellMann N b)
      (hPin2.of_le (by norm_num)) (hPout2.of_le (by norm_num)) W
  rw [hDjb]
  have hadd := WilsonHessianBakryEmery.boxLeftDerivMatAmb_add i (gellMann N a)
    (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb j b hPin2 (by norm_num))
    (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb j b hPout2 (by norm_num)) V
  change _ = WilsonHessianBakryEmery.boxLeftDerivMatAmb i (gellMann N a) _ V
  rw [hadd]
  have hzero : WilsonHessianBakryEmery.boxLeftDerivAmb i a
      (WilsonHessianBakryEmery.boxLeftDerivAmb j b (plaqSetActionAmb β Λ P_out)) V = 0 := by
    rw [WilsonHessianBakryEmery.boxLeftDerivAmb_comm_ne hne a b hPout2 V]
    have hfun : WilsonHessianBakryEmery.boxLeftDerivAmb i a (plaqSetActionAmb β Λ P_out) =
        fun _ => (0 : ℝ) := funext fun W => boxLeftDerivAmb_plaqSetActionAmb_disjoint β Λ i a W
    rw [hfun]
    unfold WilsonHessianBakryEmery.boxLeftDerivAmb WilsonHessianBakryEmery.boxLeftDerivMatAmb
    rw [fderiv_const_apply]; rfl
  change WilsonHessianBakryEmery.boxLeftDerivAmb i a _ V =
    WilsonHessianBakryEmery.boxLeftDerivAmb i a _ V +
      WilsonHessianBakryEmery.boxLeftDerivAmb i a _ V
  rw [hzero, add_zero]

/-- Exact 4D off-diagonal cross-Hessian interaction entry `κ_{l, l'} = (β / (2 N)) · 1_{l' ∈ linkNeighbors l}`. -/
def crossHessianBound (N : ℕ) (β : ℝ) (l l' : Link) : ℝ :=
  if l' ∈ linkNeighbors l then β / (2 * (N : ℝ)) else 0

lemma crossHessianBound_symm (N : ℕ) (β : ℝ) (l l' : Link) :
    crossHessianBound N β l l' = crossHessianBound N β l' l := by
  unfold crossHessianBound
  simp only [mem_linkNeighbors_symm]

lemma crossHessianBound_nonneg (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (l l' : Link) :
    0 ≤ crossHessianBound N β l l' := by
  unfold crossHessianBound
  split_ifs
  · positivity
  · exact le_rfl

lemma crossHessianBound_self (N : ℕ) (β : ℝ) (l : Link) :
    crossHessianBound N β l l = 0 := by
  unfold crossHessianBound
  have hnot : l ∉ linkNeighbors l := fun h => ((mem_linkNeighbors l l).mp h).1 rfl
  simp [hnot]

/-- **Exact 4D Cross-Hessian Row Sum `≤ 9 β / N`**:
    every link has at most `18` plaquette-sharing neighbors inside `Λ.boxLinks`, each with
    coupling `≤ β / (2 N)`. -/
theorem sum_crossHessianBound_le {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) (i : Λ.boxLinks) :
    ∑ j : Λ.boxLinks, crossHessianBound N β i.1 j.1 ≤ 9 * β / (N : ℝ) := by
  set S : Finset Λ.boxLinks := Finset.univ.filter (fun j : Λ.boxLinks => j.1 ∈ linkNeighbors i.1)
  have hsum_eq : ∑ j : Λ.boxLinks, crossHessianBound N β i.1 j.1 =
      ∑ _j ∈ S, (β / (2 * (N : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Λ.boxLinks => j.1 ∈ linkNeighbors i.1)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Λ.boxLinks => j.1 ∉ linkNeighbors i.1),
        crossHessianBound N β i.1 j.1 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot : j.1 ∉ linkNeighbors i.1 := (Finset.mem_filter.mp hj).2
        simp [crossHessianBound, hnot]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => by
      have hmem : j.1 ∈ linkNeighbors i.1 := (Finset.mem_filter.mp hj).2
      simp [crossHessianBound, hmem]
  have hcard : S.card ≤ 18 := by
    have hinj : (S.image Subtype.val).card = S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    have hsub : S.image Subtype.val ⊆ linkNeighbors i.1 := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    calc S.card = (S.image Subtype.val).card := hinj.symm
      _ ≤ (linkNeighbors i.1).card := Finset.card_le_card hsub
      _ = 18 := linkNeighbors_card i.1
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
  calc (S.card : ℝ) * (β / (2 * (N : ℝ)))
      ≤ (18 : ℝ) * (β / (2 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 9 * β / (N : ℝ) := by ring

/-- Helper: polarization of `plaqHessKernel` for two tangent vectors supported on distinct links `i ≠ j`. -/
lemma plaqHessKernel_polarize_two_links {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) {i j : Λ.boxLinks} (hne : i ≠ j)
    (Xi Xj : Matrix (Fin N) (Fin N) ℂ)
    (hXi : LoopEquations.IsInsuN Xi) (hXj : LoopEquations.IsInsuN Xj)
    (p : Plaquette) :
    let Xboth : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ :=
      fun l => (if l = i then Xi else 0) + (if l = j then Xj else 0)
    let X1 : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun l => if l = i then Xi else 0
    let X2 : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun l => if l = j then Xj else 0
    |(Matrix.trace ((WilsonHessianBakryEmery.plaqHessKernel U Xboth p -
        WilsonHessianBakryEmery.plaqHessKernel U X1 p -
        WilsonHessianBakryEmery.plaqHessKernel U X2 p) *
      (plaquetteHolonomy (extendBoxConfig U) p).1)).re| ≤
      if i.1 ∈ plaquetteBoundaryLinks p ∧ j.1 ∈ plaquetteBoundaryLinks p then
        Real.sqrt (WilsonHessianBakryEmery.g1NormSq Xi) *
          Real.sqrt (WilsonHessianBakryEmery.g1NormSq Xj)
      else 0 := by
  intro Xboth X1 X2
  -- First show `plaqPT_k` is additive in `X` and vanishes if link `k` is not in the support.
  have hadd1 : WilsonHessianBakryEmery.plaqPT1 U Xboth p =
      WilsonHessianBakryEmery.plaqPT1 U X1 p + WilsonHessianBakryEmery.plaqPT1 U X2 p := by
    unfold WilsonHessianBakryEmery.plaqPT1 WilsonHessianBakryEmery.extendBoxVec
    split_ifs <;> simp [Xboth, X1, X2]
  have hadd2 : WilsonHessianBakryEmery.plaqPT2 U Xboth p =
      WilsonHessianBakryEmery.plaqPT2 U X1 p + WilsonHessianBakryEmery.plaqPT2 U X2 p := by
    unfold WilsonHessianBakryEmery.plaqPT2 WilsonHessianBakryEmery.extendBoxVec
    split_ifs <;> simp [Xboth, X1, X2, Matrix.mul_add, Matrix.add_mul]
  have hadd3 : WilsonHessianBakryEmery.plaqPT3 U Xboth p =
      WilsonHessianBakryEmery.plaqPT3 U X1 p + WilsonHessianBakryEmery.plaqPT3 U X2 p := by
    unfold WilsonHessianBakryEmery.plaqPT3 WilsonHessianBakryEmery.extendBoxVec
    split_ifs <;> simp [Xboth, X1, X2, Matrix.mul_add, Matrix.add_mul]
    abel
  have hadd4 : WilsonHessianBakryEmery.plaqPT4 U Xboth p =
      WilsonHessianBakryEmery.plaqPT4 U X1 p + WilsonHessianBakryEmery.plaqPT4 U X2 p := by
    unfold WilsonHessianBakryEmery.plaqPT4 WilsonHessianBakryEmery.extendBoxVec
    split_ifs <;> simp [Xboth, X1, X2, Matrix.mul_add, Matrix.add_mul]
    abel
  set A1 := WilsonHessianBakryEmery.plaqPT1 U X1 p
  set A2 := WilsonHessianBakryEmery.plaqPT2 U X1 p
  set A3 := WilsonHessianBakryEmery.plaqPT3 U X1 p
  set A4 := WilsonHessianBakryEmery.plaqPT4 U X1 p
  set B1 := WilsonHessianBakryEmery.plaqPT1 U X2 p
  set B2 := WilsonHessianBakryEmery.plaqPT2 U X2 p
  set B3 := WilsonHessianBakryEmery.plaqPT3 U X2 p
  set B4 := WilsonHessianBakryEmery.plaqPT4 U X2 p
  have hX1_su : ∀ l, LoopEquations.IsInsuN (X1 l) := fun l => by
    dsimp only [X1]; split_ifs
    · exact hXi
    · exact WilsonHessianBakryEmery.isInsuN_zero
  have hX2_su : ∀ l, LoopEquations.IsInsuN (X2 l) := fun l => by
    dsimp only [X2]; split_ifs
    · exact hXj
    · exact WilsonHessianBakryEmery.isInsuN_zero
  have hA1_su := WilsonHessianBakryEmery.plaqPT1_isInsuN U hX1_su p
  have hA2_su := WilsonHessianBakryEmery.plaqPT2_isInsuN U hX1_su p
  have hA3_su := WilsonHessianBakryEmery.plaqPT3_isInsuN U hX1_su p
  have hA4_su := WilsonHessianBakryEmery.plaqPT4_isInsuN U hX1_su p
  have hB1_su := WilsonHessianBakryEmery.plaqPT1_isInsuN U hX2_su p
  have hB2_su := WilsonHessianBakryEmery.plaqPT2_isInsuN U hX2_su p
  have hB3_su := WilsonHessianBakryEmery.plaqPT3_isInsuN U hX2_su p
  have hB4_su := WilsonHessianBakryEmery.plaqPT4_isInsuN U hX2_su p
  let l1 : Link := ⟨p.site, p.dir1⟩
  let l2 : Link := ⟨shiftSite p.site p.dir1, p.dir2⟩
  let l3 : Link := ⟨shiftSite p.site p.dir2, p.dir1⟩
  let l4 : Link := ⟨p.site, p.dir2⟩
  have hdist := plaquette_links_distinct p
  -- Check when `A_k = 0` or `B_k = 0` based on whether `l_k = i.1` or `l_k = j.1`.
  have hzero_ext : ∀ (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (l₀ : Λ.boxLinks)
      (hsupp : ∀ l, l ≠ l₀ → X l = 0) (l : Link), l ≠ l₀.1 →
      WilsonHessianBakryEmery.extendBoxVec X l = 0 := by
    intro X l₀ hsupp l hne_l
    unfold WilsonHessianBakryEmery.extendBoxVec
    split_ifs with hmem
    · exact hsupp ⟨l, hmem⟩ (fun h => hne_l (congrArg Subtype.val h))
    · rfl
  have hA_zero : (l1 ≠ i.1 → A1 = 0) ∧ (l2 ≠ i.1 → A2 = 0) ∧ (l3 ≠ i.1 → A3 = 0) ∧ (l4 ≠ i.1 → A4 = 0) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact hzero_ext X1 i (fun l hl => by simp [X1, hl]) l1 h
    · dsimp only [A2, WilsonHessianBakryEmery.plaqPT2]
      rw [hzero_ext X1 i (fun l hl => by simp [X1, hl]) l2 h]; simp
    · dsimp only [A3, WilsonHessianBakryEmery.plaqPT3]
      rw [hzero_ext X1 i (fun l hl => by simp [X1, hl]) l3 h]; simp
    · dsimp only [A4, WilsonHessianBakryEmery.plaqPT4]
      rw [hzero_ext X1 i (fun l hl => by simp [X1, hl]) l4 h]; simp
  have hB_zero : (l1 ≠ j.1 → B1 = 0) ∧ (l2 ≠ j.1 → B2 = 0) ∧ (l3 ≠ j.1 → B3 = 0) ∧ (l4 ≠ j.1 → B4 = 0) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact hzero_ext X2 j (fun l hl => by simp [X2, hl]) l1 h
    · dsimp only [B2, WilsonHessianBakryEmery.plaqPT2]
      rw [hzero_ext X2 j (fun l hl => by simp [X2, hl]) l2 h]; simp
    · dsimp only [B3, WilsonHessianBakryEmery.plaqPT3]
      rw [hzero_ext X2 j (fun l hl => by simp [X2, hl]) l3 h]; simp
    · dsimp only [B4, WilsonHessianBakryEmery.plaqPT4]
      rw [hzero_ext X2 j (fun l hl => by simp [X2, hl]) l4 h]; simp
  -- At every slot `k`, at least one of `A_k, B_k` is `0` because `i.1 ≠ j.1`.
  have hne_val : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
  have hdisj1 : A1 = 0 ∨ B1 = 0 := by
    by_cases h : l1 = i.1
    · right; exact hB_zero.1 (by rw [h]; exact hne_val)
    · left; exact hA_zero.1 h
  have hdisj2 : A2 = 0 ∨ B2 = 0 := by
    by_cases h : l2 = i.1
    · right; exact hB_zero.2.1 (by rw [h]; exact hne_val)
    · left; exact hA_zero.2.1 h
  have hdisj3 : A3 = 0 ∨ B3 = 0 := by
    by_cases h : l3 = i.1
    · right; exact hB_zero.2.2.1 (by rw [h]; exact hne_val)
    · left; exact hA_zero.2.2.1 h
  have hdisj4 : A4 = 0 ∨ B4 = 0 := by
    by_cases h : l4 = i.1
    · right; exact hB_zero.2.2.2 (by rw [h]; exact hne_val)
    · left; exact hA_zero.2.2.2 h
  have hsq_cancel : ∀ (P Q : Matrix (Fin N) (Fin N) ℂ), (P = 0 ∨ Q = 0) →
      (P + Q) * (P + Q) - P * P - Q * Q = 0 := by
    rintro P Q (rfl | rfl) <;> simp
  -- Exact cross-kernel expansion: all diagonal terms vanish, leaving `2 • (cross pairs)`.
  have hker_eq :
      WilsonHessianBakryEmery.plaqHessKernel U Xboth p -
        WilsonHessianBakryEmery.plaqHessKernel U X1 p -
        WilsonHessianBakryEmery.plaqHessKernel U X2 p =
      (2 : ℂ) • (A1 * B2 + B1 * A2 + A1 * B3 + B1 * A3 + A1 * B4 + B1 * A4 +
        A2 * B3 + B2 * A3 + A2 * B4 + B2 * A4 + A3 * B4 + B3 * A4) := by
    unfold WilsonHessianBakryEmery.plaqHessKernel
    dsimp only
    rw [hadd1, hadd2, hadd3, hadd4]
    have hs1 := hsq_cancel A1 B1 hdisj1
    have hs2 := hsq_cancel A2 B2 hdisj2
    have hs3 := hsq_cancel A3 B3 hdisj3
    have hs4 := hsq_cancel A4 B4 hdisj4
    have hexp_mul : ∀ (P1 Q1 P2 Q2 : Matrix (Fin N) (Fin N) ℂ),
        (P1 + Q1) * (P2 + Q2) = P1 * P2 + Q1 * Q2 + P1 * Q2 + Q1 * P2 := fun P1 Q1 P2 Q2 => by
      simp only [Matrix.add_mul, Matrix.mul_add]; abel
    rw [hexp_mul A1 B1 A2 B2, hexp_mul A1 B1 A3 B3, hexp_mul A1 B1 A4 B4,
      hexp_mul A2 B2 A3 B3, hexp_mul A2 B2 A4 B4, hexp_mul A3 B3 A4 B4]
    have hdiag1 : (A1 + B1) * (A1 + B1) = A1 * A1 + B1 * B1 := by
      rcases hdisj1 with h | h <;> simp [h]
    have hdiag2 : (A2 + B2) * (A2 + B2) = A2 * A2 + B2 * B2 := by
      rcases hdisj2 with h | h <;> simp [h]
    have hdiag3 : (A3 + B3) * (A3 + B3) = A3 * A3 + B3 * B3 := by
      rcases hdisj3 with h | h <;> simp [h]
    have hdiag4 : (A4 + B4) * (A4 + B4) = A4 * A4 + B4 * B4 := by
      rcases hdisj4 with h | h <;> simp [h]
    rw [hdiag1, hdiag2, hdiag3, hdiag4]
    simp only [smul_add]
    abel
  rw [hker_eq]
  -- Helper to bound `|Re Tr((2 • (P * Q)) * Up)| ≤ √(g1 P) √(g1 Q)`.
  have hpair_bound : ∀ {P Q : Matrix (Fin N) (Fin N) ℂ},
      LoopEquations.IsInsuN P → LoopEquations.IsInsuN Q →
      WilsonHessianBakryEmery.g1NormSq P ≤ WilsonHessianBakryEmery.g1NormSq Xi →
      WilsonHessianBakryEmery.g1NormSq Q ≤ WilsonHessianBakryEmery.g1NormSq Xj →
      |(Matrix.trace (((2 : ℂ) • (P * Q)) * (plaquetteHolonomy (extendBoxConfig U) p).1)).re| ≤
        Real.sqrt (WilsonHessianBakryEmery.g1NormSq Xi) *
          Real.sqrt (WilsonHessianBakryEmery.g1NormSq Xj) := by
    intro P Q hP hQ hP_le hQ_le
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h2 : ((2 : ℂ) * Matrix.trace (P * Q * (plaquetteHolonomy (extendBoxConfig U) p).1)).re =
        2 * (Matrix.trace (P * Q * (plaquetteHolonomy (extendBoxConfig U) p).1)).re := by
      have hc : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [hc, Complex.re_ofReal_mul]
    rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb := WilsonHessianBakryEmery.abs_re_trace_mul_mul_sun_le hP hQ
      (plaquetteHolonomy (extendBoxConfig U) p)
    have hmul : Real.sqrt (WilsonHessianBakryEmery.g1NormSq P) *
        Real.sqrt (WilsonHessianBakryEmery.g1NormSq Q) ≤
        Real.sqrt (WilsonHessianBakryEmery.g1NormSq Xi) *
          Real.sqrt (WilsonHessianBakryEmery.g1NormSq Xj) :=
      mul_le_mul (Real.sqrt_le_sqrt hP_le) (Real.sqrt_le_sqrt hQ_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hpair_bound_swap : ∀ {P Q : Matrix (Fin N) (Fin N) ℂ},
      LoopEquations.IsInsuN P → LoopEquations.IsInsuN Q →
      WilsonHessianBakryEmery.g1NormSq P ≤ WilsonHessianBakryEmery.g1NormSq Xj →
      WilsonHessianBakryEmery.g1NormSq Q ≤ WilsonHessianBakryEmery.g1NormSq Xi →
      |(Matrix.trace (((2 : ℂ) • (P * Q)) * (plaquetteHolonomy (extendBoxConfig U) p).1)).re| ≤
        Real.sqrt (WilsonHessianBakryEmery.g1NormSq Xi) *
          Real.sqrt (WilsonHessianBakryEmery.g1NormSq Xj) := by
    intro P Q hP hQ hP_le hQ_le
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h2 : ((2 : ℂ) * Matrix.trace (P * Q * (plaquetteHolonomy (extendBoxConfig U) p).1)).re =
        2 * (Matrix.trace (P * Q * (plaquetteHolonomy (extendBoxConfig U) p).1)).re := by
      have hc : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [hc, Complex.re_ofReal_mul]
    rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb := WilsonHessianBakryEmery.abs_re_trace_mul_mul_sun_le hP hQ
      (plaquetteHolonomy (extendBoxConfig U) p)
    have hmul : Real.sqrt (WilsonHessianBakryEmery.g1NormSq P) *
        Real.sqrt (WilsonHessianBakryEmery.g1NormSq Q) ≤
        Real.sqrt (WilsonHessianBakryEmery.g1NormSq Xj) *
          Real.sqrt (WilsonHessianBakryEmery.g1NormSq Xi) :=
      mul_le_mul (Real.sqrt_le_sqrt hP_le) (Real.sqrt_le_sqrt hQ_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hg1_ext : ∀ (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (X0 : Matrix (Fin N) (Fin N) ℂ)
      (hX0 : LoopEquations.IsInsuN X0) (l₀ : Λ.boxLinks)
      (hX : ∀ l, X l = if l = l₀ then X0 else 0) (l : Link),
      WilsonHessianBakryEmery.g1NormSq (WilsonHessianBakryEmery.extendBoxVec X l) ≤
        WilsonHessianBakryEmery.g1NormSq X0 := by
    intro X X0 hX0 l₀ hX l
    unfold WilsonHessianBakryEmery.extendBoxVec
    split_ifs with hmem
    · rw [hX ⟨l, hmem⟩]
      split_ifs
      · exact le_rfl
      · rw [WilsonHessianBakryEmery.g1NormSq_zero]
        exact WilsonHessianBakryEmery.g1NormSq_nonneg_of_isInsuN hX0
    · rw [WilsonHessianBakryEmery.g1NormSq_zero]
      exact WilsonHessianBakryEmery.g1NormSq_nonneg_of_isInsuN hX0
  have hA1_le : WilsonHessianBakryEmery.g1NormSq A1 ≤ WilsonHessianBakryEmery.g1NormSq Xi := by
    rw [WilsonHessianBakryEmery.g1NormSq_plaqPT1 U hX1_su p]
    exact hg1_ext X1 Xi hXi i (fun _ => rfl) l1
  have hA2_le : WilsonHessianBakryEmery.g1NormSq A2 ≤ WilsonHessianBakryEmery.g1NormSq Xi := by
    rw [WilsonHessianBakryEmery.g1NormSq_plaqPT2 U hX1_su p]
    exact hg1_ext X1 Xi hXi i (fun _ => rfl) l2
  have hA3_le : WilsonHessianBakryEmery.g1NormSq A3 ≤ WilsonHessianBakryEmery.g1NormSq Xi := by
    rw [WilsonHessianBakryEmery.g1NormSq_plaqPT3 U hX1_su p]
    exact hg1_ext X1 Xi hXi i (fun _ => rfl) l3
  have hA4_le : WilsonHessianBakryEmery.g1NormSq A4 ≤ WilsonHessianBakryEmery.g1NormSq Xi := by
    rw [WilsonHessianBakryEmery.g1NormSq_plaqPT4 U hX1_su p]
    exact hg1_ext X1 Xi hXi i (fun _ => rfl) l4
  have hB1_le : WilsonHessianBakryEmery.g1NormSq B1 ≤ WilsonHessianBakryEmery.g1NormSq Xj := by
    rw [WilsonHessianBakryEmery.g1NormSq_plaqPT1 U hX2_su p]
    exact hg1_ext X2 Xj hXj j (fun _ => rfl) l1
  have hB2_le : WilsonHessianBakryEmery.g1NormSq B2 ≤ WilsonHessianBakryEmery.g1NormSq Xj := by
    rw [WilsonHessianBakryEmery.g1NormSq_plaqPT2 U hX2_su p]
    exact hg1_ext X2 Xj hXj j (fun _ => rfl) l2
  have hB3_le : WilsonHessianBakryEmery.g1NormSq B3 ≤ WilsonHessianBakryEmery.g1NormSq Xj := by
    rw [WilsonHessianBakryEmery.g1NormSq_plaqPT3 U hX2_su p]
    exact hg1_ext X2 Xj hXj j (fun _ => rfl) l3
  have hB4_le : WilsonHessianBakryEmery.g1NormSq B4 ≤ WilsonHessianBakryEmery.g1NormSq Xj := by
    rw [WilsonHessianBakryEmery.g1NormSq_plaqPT4 U hX2_su p]
    exact hg1_ext X2 Xj hXj j (fun _ => rfl) l4
  split_ifs with hboth
  · rcases hboth with ⟨hi_mem, hj_mem⟩
    unfold plaquetteBoundaryLinks at hi_mem hj_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
    rcases hi_mem with hi1 | hi2 | hi3 | hi4 <;> rcases hj_mem with hj1 | hj2 | hj3 | hj4
    · exact (hne_val (hi1.trans hj1.symm)).elim
    · rw [hA_zero.2.1 (by rw [hi1]; exact hdist.1.symm), hA_zero.2.2.1 (by rw [hi1]; exact hdist.2.1.symm),
        hA_zero.2.2.2 (by rw [hi1]; exact hdist.2.2.1.symm),
        hB_zero.1 (by rw [hj2]; exact hdist.1), hB_zero.2.2.1 (by rw [hj2]; exact hdist.2.2.2.1.symm),
        hB_zero.2.2.2 (by rw [hj2]; exact hdist.2.2.2.2.1.symm)]
      simpa using hpair_bound hA1_su hB2_su hA1_le hB2_le
    · rw [hA_zero.2.1 (by rw [hi1]; exact hdist.1.symm), hA_zero.2.2.1 (by rw [hi1]; exact hdist.2.1.symm),
        hA_zero.2.2.2 (by rw [hi1]; exact hdist.2.2.1.symm),
        hB_zero.1 (by rw [hj3]; exact hdist.2.1), hB_zero.2.1 (by rw [hj3]; exact hdist.2.2.2.1),
        hB_zero.2.2.2 (by rw [hj3]; exact hdist.2.2.2.2.2.symm)]
      simpa using hpair_bound hA1_su hB3_su hA1_le hB3_le
    · rw [hA_zero.2.1 (by rw [hi1]; exact hdist.1.symm), hA_zero.2.2.1 (by rw [hi1]; exact hdist.2.1.symm),
        hA_zero.2.2.2 (by rw [hi1]; exact hdist.2.2.1.symm),
        hB_zero.1 (by rw [hj4]; exact hdist.2.2.1), hB_zero.2.1 (by rw [hj4]; exact hdist.2.2.2.2.1),
        hB_zero.2.2.1 (by rw [hj4]; exact hdist.2.2.2.2.2)]
      simpa using hpair_bound hA1_su hB4_su hA1_le hB4_le
    · rw [hA_zero.1 (by rw [hi2]; exact hdist.1), hA_zero.2.2.1 (by rw [hi2]; exact hdist.2.2.2.1.symm),
        hA_zero.2.2.2 (by rw [hi2]; exact hdist.2.2.2.2.1.symm),
        hB_zero.2.1 (by rw [hj1]; exact hdist.1.symm), hB_zero.2.2.1 (by rw [hj1]; exact hdist.2.1.symm),
        hB_zero.2.2.2 (by rw [hj1]; exact hdist.2.2.1.symm)]
      simpa using hpair_bound_swap hB1_su hA2_su hB1_le hA2_le
    · exact (hne_val (hi2.trans hj2.symm)).elim
    · rw [hA_zero.1 (by rw [hi2]; exact hdist.1), hA_zero.2.2.1 (by rw [hi2]; exact hdist.2.2.2.1.symm),
        hA_zero.2.2.2 (by rw [hi2]; exact hdist.2.2.2.2.1.symm),
        hB_zero.1 (by rw [hj3]; exact hdist.2.1), hB_zero.2.1 (by rw [hj3]; exact hdist.2.2.2.1),
        hB_zero.2.2.2 (by rw [hj3]; exact hdist.2.2.2.2.2.symm)]
      simpa using hpair_bound hA2_su hB3_su hA2_le hB3_le
    · rw [hA_zero.1 (by rw [hi2]; exact hdist.1), hA_zero.2.2.1 (by rw [hi2]; exact hdist.2.2.2.1.symm),
        hA_zero.2.2.2 (by rw [hi2]; exact hdist.2.2.2.2.1.symm),
        hB_zero.1 (by rw [hj4]; exact hdist.2.2.1), hB_zero.2.1 (by rw [hj4]; exact hdist.2.2.2.2.1),
        hB_zero.2.2.1 (by rw [hj4]; exact hdist.2.2.2.2.2)]
      simpa using hpair_bound hA2_su hB4_su hA2_le hB4_le
    · rw [hA_zero.1 (by rw [hi3]; exact hdist.2.1), hA_zero.2.1 (by rw [hi3]; exact hdist.2.2.2.1),
        hA_zero.2.2.2 (by rw [hi3]; exact hdist.2.2.2.2.2.symm),
        hB_zero.2.1 (by rw [hj1]; exact hdist.1.symm), hB_zero.2.2.1 (by rw [hj1]; exact hdist.2.1.symm),
        hB_zero.2.2.2 (by rw [hj1]; exact hdist.2.2.1.symm)]
      simpa using hpair_bound_swap hB1_su hA3_su hB1_le hA3_le
    · rw [hA_zero.1 (by rw [hi3]; exact hdist.2.1), hA_zero.2.1 (by rw [hi3]; exact hdist.2.2.2.1),
        hA_zero.2.2.2 (by rw [hi3]; exact hdist.2.2.2.2.2.symm),
        hB_zero.1 (by rw [hj2]; exact hdist.1), hB_zero.2.2.1 (by rw [hj2]; exact hdist.2.2.2.1.symm),
        hB_zero.2.2.2 (by rw [hj2]; exact hdist.2.2.2.2.1.symm)]
      simpa using hpair_bound_swap hB2_su hA3_su hB2_le hA3_le
    · exact (hne_val (hi3.trans hj3.symm)).elim
    · rw [hA_zero.1 (by rw [hi3]; exact hdist.2.1), hA_zero.2.1 (by rw [hi3]; exact hdist.2.2.2.1),
        hA_zero.2.2.2 (by rw [hi3]; exact hdist.2.2.2.2.2.symm),
        hB_zero.1 (by rw [hj4]; exact hdist.2.2.1), hB_zero.2.1 (by rw [hj4]; exact hdist.2.2.2.2.1),
        hB_zero.2.2.1 (by rw [hj4]; exact hdist.2.2.2.2.2)]
      simpa using hpair_bound hA3_su hB4_su hA3_le hB4_le
    · rw [hA_zero.1 (by rw [hi4]; exact hdist.2.2.1), hA_zero.2.1 (by rw [hi4]; exact hdist.2.2.2.2.1),
        hA_zero.2.2.1 (by rw [hi4]; exact hdist.2.2.2.2.2),
        hB_zero.2.1 (by rw [hj1]; exact hdist.1.symm), hB_zero.2.2.1 (by rw [hj1]; exact hdist.2.1.symm),
        hB_zero.2.2.2 (by rw [hj1]; exact hdist.2.2.1.symm)]
      simpa using hpair_bound_swap hB1_su hA4_su hB1_le hA4_le
    · rw [hA_zero.1 (by rw [hi4]; exact hdist.2.2.1), hA_zero.2.1 (by rw [hi4]; exact hdist.2.2.2.2.1),
        hA_zero.2.2.1 (by rw [hi4]; exact hdist.2.2.2.2.2),
        hB_zero.1 (by rw [hj2]; exact hdist.1), hB_zero.2.2.1 (by rw [hj2]; exact hdist.2.2.2.1.symm),
        hB_zero.2.2.2 (by rw [hj2]; exact hdist.2.2.2.2.1.symm)]
      simpa using hpair_bound_swap hB2_su hA4_su hB2_le hA4_le
    · rw [hA_zero.1 (by rw [hi4]; exact hdist.2.2.1), hA_zero.2.1 (by rw [hi4]; exact hdist.2.2.2.2.1),
        hA_zero.2.2.1 (by rw [hi4]; exact hdist.2.2.2.2.2),
        hB_zero.1 (by rw [hj3]; exact hdist.2.1), hB_zero.2.1 (by rw [hj3]; exact hdist.2.2.2.1),
        hB_zero.2.2.2 (by rw [hj3]; exact hdist.2.2.2.2.2.symm)]
      simpa using hpair_bound_swap hB3_su hA4_su hB3_le hA4_le
    · exact (hne_val (hi4.trans hj4.symm)).elim
  · rw [not_and_or] at hboth
    rcases hboth with hi_not | hj_not
    · have h1 : l1 ≠ i.1 := fun h => hi_not (by rw [← h]; simp [plaquetteBoundaryLinks, l1])
      have h2 : l2 ≠ i.1 := fun h => hi_not (by rw [← h]; simp [plaquetteBoundaryLinks, l2])
      have h3 : l3 ≠ i.1 := fun h => hi_not (by rw [← h]; simp [plaquetteBoundaryLinks, l3])
      have h4 : l4 ≠ i.1 := fun h => hi_not (by rw [← h]; simp [plaquetteBoundaryLinks, l4])
      rw [hA_zero.1 h1, hA_zero.2.1 h2, hA_zero.2.2.1 h3, hA_zero.2.2.2 h4]
      simp
    · have h1 : l1 ≠ j.1 := fun h => hj_not (by rw [← h]; simp [plaquetteBoundaryLinks, l1])
      have h2 : l2 ≠ j.1 := fun h => hj_not (by rw [← h]; simp [plaquetteBoundaryLinks, l2])
      have h3 : l3 ≠ j.1 := fun h => hj_not (by rw [← h]; simp [plaquetteBoundaryLinks, l3])
      have h4 : l4 ≠ j.1 := fun h => hj_not (by rw [← h]; simp [plaquetteBoundaryLinks, l4])
      rw [hB_zero.1 h1, hB_zero.2.1 h2, hB_zero.2.2.1 h3, hB_zero.2.2.2 h4]
      simp

/-- **Exact 4D Off-Diagonal Cross-Hessian Bound**:
    for `i ≠ j` and Gell-Mann tangent coefficients `d, c : GellMannIndex N → ℝ`:
    `|∑_{a, b} d a * c b * D_{i, a} D_{j, b} S_W(U)| ≤ crossHessianBound N β i.1 j.1 * √(∑ d²) * √(∑ c²)`. -/
theorem abs_wilsonAction_cross_hessian_le {N : ℕ} (β : ℝ) (hβ : 0 ≤ β)
    (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) {i j : Λ.boxLinks} (hne : i ≠ j)
    (d c : GellMannIndex N → ℝ) :
    |∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
      d a * c b *
        WilsonHessianBakryEmery.boxLeftDerivAmb i a
          (WilsonHessianBakryEmery.boxLeftDerivAmb j b
            (WilsonHessianBakryEmery.wilsonActionAmb β Λ))
          (WilsonHessianBakryEmery.boxMatrixVal U)| ≤
      crossHessianBound N β i.1 j.1 *
        Real.sqrt (∑ a : GellMannIndex N, (d a) ^ 2) *
        Real.sqrt (∑ b : GellMannIndex N, (c b) ^ 2) := by
  let Xi : Matrix (Fin N) (Fin N) ℂ := ∑ a : GellMannIndex N, d a • gellMann N a
  let Xj : Matrix (Fin N) (Fin N) ℂ := ∑ b : GellMannIndex N, c b • gellMann N b
  have hXi : LoopEquations.IsInsuN Xi :=
    WilsonHessianBakryEmery.isInsuN_sum_real_smul Finset.univ d (gellMann N)
      fun a _ => gellMann_isInsuN N a
  have hXj : LoopEquations.IsInsuN Xj :=
    WilsonHessianBakryEmery.isInsuN_sum_real_smul Finset.univ c (gellMann N)
      fun b _ => gellMann_isInsuN N b
  let c1 : Λ.boxLinks → GellMannIndex N → ℝ := fun l a => if l = i then d a else 0
  let c2 : Λ.boxLinks → GellMannIndex N → ℝ := fun l a => if l = j then c a else 0
  let cboth : Λ.boxLinks → GellMannIndex N → ℝ := fun l a => c1 l a + c2 l a
  let X1 : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun l => if l = i then Xi else 0
  let X2 : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun l => if l = j then Xj else 0
  let Xboth : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun l => X1 l + X2 l
  have hX1_eq : (fun l => ∑ a : GellMannIndex N, c1 l a • gellMann N a) = X1 := by
    funext l; dsimp only [c1, X1, Xi]; split_ifs <;> simp
  have hX2_eq : (fun l => ∑ a : GellMannIndex N, c2 l a • gellMann N a) = X2 := by
    funext l; dsimp only [c2, X2, Xj]; split_ifs <;> simp
  have hXboth_eq : (fun l => ∑ a : GellMannIndex N, cboth l a • gellMann N a) = Xboth := by
    funext l
    simp only [cboth, add_smul, Finset.sum_add_distrib]
    exact congrArg₂ HAdd.hAdd (congrFun hX1_eq l) (congrFun hX2_eq l)
  -- Polarization on the bilinear Gell-Mann side.
  have hS2 : ContDiff ℝ 2 (WilsonHessianBakryEmery.wilsonActionAmb (N := N) β Λ) :=
    WilsonHessianBakryEmery.contDiff_wilsonActionAmb β Λ 2
  have hpol_lhs :
      WilsonHessianBakryEmery.wilsonActionHessian β Λ U Xboth -
        WilsonHessianBakryEmery.wilsonActionHessian β Λ U X1 -
        WilsonHessianBakryEmery.wilsonActionHessian β Λ U X2 =
      2 * ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        d a * c b *
          WilsonHessianBakryEmery.boxLeftDerivAmb i a
            (WilsonHessianBakryEmery.boxLeftDerivAmb j b
              (WilsonHessianBakryEmery.wilsonActionAmb β Λ))
            (WilsonHessianBakryEmery.boxMatrixVal U) := by
    rw [← hXboth_eq, ← hX1_eq, ← hX2_eq,
      WilsonHessianBakryEmery.wilsonActionHessian_eq_amb_bilinear,
      WilsonHessianBakryEmery.wilsonActionHessian_eq_amb_bilinear,
      WilsonHessianBakryEmery.wilsonActionHessian_eq_amb_bilinear]
    have hsplit : ∀ l a k b,
        cboth l a * cboth k b - c1 l a * c1 k b - c2 l a * c2 k b =
          c1 l a * c2 k b + c2 l a * c1 k b := fun l a k b => by dsimp only [cboth]; ring
    simp_rw [← Finset.sum_sub_distrib, ← sub_mul, hsplit, add_mul, Finset.sum_add_distrib]
    have hterm1 :
        ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          c1 l a * c2 k b *
            WilsonHessianBakryEmery.boxLeftDerivAmb l a
              (WilsonHessianBakryEmery.boxLeftDerivAmb k b
                (WilsonHessianBakryEmery.wilsonActionAmb β Λ))
              (WilsonHessianBakryEmery.boxMatrixVal U) =
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          d a * c b *
            WilsonHessianBakryEmery.boxLeftDerivAmb i a
              (WilsonHessianBakryEmery.boxLeftDerivAmb j b
                (WilsonHessianBakryEmery.wilsonActionAmb β Λ))
              (WilsonHessianBakryEmery.boxMatrixVal U) := by
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun b _ => by simp [c1, c2]
        · intro k _ hkj; exact Finset.sum_eq_zero fun b _ => by simp [c2, hkj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro l _ hli
        exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun b _ => by simp [c1, hli]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hterm2 :
        ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          c2 l a * c1 k b *
            WilsonHessianBakryEmery.boxLeftDerivAmb l a
              (WilsonHessianBakryEmery.boxLeftDerivAmb k b
                (WilsonHessianBakryEmery.wilsonActionAmb β Λ))
              (WilsonHessianBakryEmery.boxMatrixVal U) =
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          d a * c b *
            WilsonHessianBakryEmery.boxLeftDerivAmb i a
              (WilsonHessianBakryEmery.boxLeftDerivAmb j b
                (WilsonHessianBakryEmery.wilsonActionAmb β Λ))
              (WilsonHessianBakryEmery.boxMatrixVal U) := by
      rw [Finset.sum_eq_single j]
      · trans (∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
            c2 j a * c1 i b *
              WilsonHessianBakryEmery.boxLeftDerivAmb j a
                (WilsonHessianBakryEmery.boxLeftDerivAmb i b
                  (WilsonHessianBakryEmery.wilsonActionAmb β Λ))
                (WilsonHessianBakryEmery.boxMatrixVal U))
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_eq_single i
            (fun k _ hki => Finset.sum_eq_zero fun b _ => by simp [c1, hki])
            (fun hi => (hi (Finset.mem_univ i)).elim)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [c1, c2, ↓reduceIte]
          rw [WilsonHessianBakryEmery.boxLeftDerivAmb_comm_ne hne.symm b a hS2]
          ring
      · intro l _ hlj
        exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun b _ => by simp [c2, hlj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hterm1, hterm2]; ring
  -- Polarization on the plaquette-sum side: at most one plaquette contains both `i` and `j`.
  have hpol_rhs :
      |WilsonHessianBakryEmery.wilsonActionHessian β Λ U Xboth -
        WilsonHessianBakryEmery.wilsonActionHessian β Λ U X1 -
        WilsonHessianBakryEmery.wilsonActionHessian β Λ U X2| ≤
      2 * (crossHessianBound N β i.1 j.1 *
        Real.sqrt (∑ a : GellMannIndex N, (d a) ^ 2) *
        Real.sqrt (∑ b : GellMannIndex N, (c b) ^ 2)) := by
    rw [WilsonHessianBakryEmery.wilsonActionHessian_eq_sum_plaq,
      WilsonHessianBakryEmery.wilsonActionHessian_eq_sum_plaq,
      WilsonHessianBakryEmery.wilsonActionHessian_eq_sum_plaq]
    have hcomb :
        β * ∑ p ∈ Λ.boxPlaquettes,
            (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (WilsonHessianBakryEmery.plaqHessKernel U Xboth p *
              (plaquetteHolonomy (extendBoxConfig U) p).1)).re) -
        β * ∑ p ∈ Λ.boxPlaquettes,
            (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (WilsonHessianBakryEmery.plaqHessKernel U X1 p *
              (plaquetteHolonomy (extendBoxConfig U) p).1)).re) -
        β * ∑ p ∈ Λ.boxPlaquettes,
            (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (WilsonHessianBakryEmery.plaqHessKernel U X2 p *
              (plaquetteHolonomy (extendBoxConfig U) p).1)).re) =
        -(β / (N : ℝ)) * ∑ p ∈ Λ.boxPlaquettes,
          (Matrix.trace ((WilsonHessianBakryEmery.plaqHessKernel U Xboth p -
              WilsonHessianBakryEmery.plaqHessKernel U X1 p -
              WilsonHessianBakryEmery.plaqHessKernel U X2 p) *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re := by
      simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub, Matrix.sub_mul,
        Matrix.trace_sub, Complex.sub_re]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hcomb, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β / (N : ℝ))]
    have hgXi : WilsonHessianBakryEmery.g1NormSq Xi = ∑ a : GellMannIndex N, (d a) ^ 2 :=
      WilsonHessianBakryEmery.g1NormSq_sum_gellMann d
    have hgXj : WilsonHessianBakryEmery.g1NormSq Xj = ∑ b : GellMannIndex N, (c b) ^ 2 :=
      WilsonHessianBakryEmery.g1NormSq_sum_gellMann c
    set S_ij : Finset Plaquette :=
      Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p ∧ j.1 ∈ plaquetteBoundaryLinks p)
    have hsum_le :
        |∑ p ∈ Λ.boxPlaquettes,
          (Matrix.trace ((WilsonHessianBakryEmery.plaqHessKernel U Xboth p -
              WilsonHessianBakryEmery.plaqHessKernel U X1 p -
              WilsonHessianBakryEmery.plaqHessKernel U X2 p) *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re| ≤
        (S_ij.card : ℝ) *
          (Real.sqrt (∑ a : GellMannIndex N, (d a) ^ 2) *
            Real.sqrt (∑ b : GellMannIndex N, (c b) ^ 2)) := by
      calc |∑ p ∈ Λ.boxPlaquettes, _|
          ≤ ∑ p ∈ Λ.boxPlaquettes, |(Matrix.trace ((WilsonHessianBakryEmery.plaqHessKernel U Xboth p -
              WilsonHessianBakryEmery.plaqHessKernel U X1 p -
              WilsonHessianBakryEmery.plaqHessKernel U X2 p) *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ Λ.boxPlaquettes,
              if i.1 ∈ plaquetteBoundaryLinks p ∧ j.1 ∈ plaquetteBoundaryLinks p then
                Real.sqrt (∑ a : GellMannIndex N, (d a) ^ 2) *
                  Real.sqrt (∑ b : GellMannIndex N, (c b) ^ 2)
              else 0 := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hp := plaqHessKernel_polarize_two_links U hne Xi Xj hXi hXj p
            rwa [hgXi, hgXj] at hp
        _ = (S_ij.card : ℝ) *
              (Real.sqrt (∑ a : GellMannIndex N, (d a) ^ 2) *
                Real.sqrt (∑ b : GellMannIndex N, (c b) ^ 2)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (S_ij.card : ℝ) ≤ if j.1 ∈ linkNeighbors i.1 then 1 else 0 := by
      by_cases hnbr : j.1 ∈ linkNeighbors i.1
      · simp only [hnbr, ↓reduceIte]
        have hle1 : S_ij.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
          rw [Finset.mem_filter] at hp hq
          exact plaquette_eq_of_two_shared_links p q
            ((mem_boxPlaquettes_iff Λ p).mp hp.1).1
            ((mem_boxPlaquettes_iff Λ q).mp hq.1).1
            i.1 j.1 (fun h => hne (Subtype.ext h))
            hp.2.1 hp.2.2 hq.2.1 hq.2.2
        exact_mod_cast hle1
      · simp only [hnbr, ↓reduceIte]
        have hempty : S_ij = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
          rw [Finset.mem_filter] at hp
          exact hnbr ((mem_linkNeighbors i.1 j.1).mpr
            ⟨fun h => hne (Subtype.ext h.symm), p,
              ((mem_boxPlaquettes_iff Λ p).mp hp.1).1, hp.2.1, hp.2.2⟩)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
    calc (β / (N : ℝ)) * |∑ p ∈ Λ.boxPlaquettes, _|
        ≤ (β / (N : ℝ)) * ((S_ij.card : ℝ) *
            (Real.sqrt (∑ a : GellMannIndex N, (d a) ^ 2) *
              Real.sqrt (∑ b : GellMannIndex N, (c b) ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (β / (N : ℝ)) * ((if j.1 ∈ linkNeighbors i.1 then (1 : ℝ) else 0) *
            (Real.sqrt (∑ a : GellMannIndex N, (d a) ^ 2) *
              Real.sqrt (∑ b : GellMannIndex N, (c b) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (by positivity)
      _ = 2 * (crossHessianBound N β i.1 j.1 *
            Real.sqrt (∑ a : GellMannIndex N, (d a) ^ 2) *
            Real.sqrt (∑ b : GellMannIndex N, (c b) ^ 2)) := by
          unfold crossHessianBound
          split_ifs <;> ring
  rw [hpol_lhs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hpol_rhs
  linarith

/-- For `i ≠ j` and any unit Gell-Mann vector `c` (`∑ b, (c b)² = 1`), the single-link cross-derivative
    `ψ(u) = ∑ b, c b * D_{j, b} H_i(update U i u)` is `IsSUNC1` with `Γ_{SU(N)}(ψ)(u) ≤ κ_{ij}²`. -/
theorem sunGammaIntrinsic_crossDeriv_singleLinkHamiltonian_le {N : ℕ} (β : ℝ) (hβ : 0 ≤ β)
    (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) {i j : Λ.boxLinks} (hne : i ≠ j)
    (c : GellMannIndex N → ℝ) (hc : ∑ b : GellMannIndex N, (c b) ^ 2 = 1) :
    let ψ : SUN N → ℝ := fun u =>
      ∑ b : GellMannIndex N, c b *
        WilsonHessianBakryEmery.boxLeftDerivAmb j b (singleLinkHamiltonianAmb β Λ i)
          (WilsonHessianBakryEmery.boxMatrixVal (Function.update U i u))
    IsSUNC1 N ψ ∧ ∀ u : SUN N, sunGammaIntrinsic N ψ u ≤ (crossHessianBound N β i.1 j.1) ^ 2 := by
  intro ψ
  have hHi3 : ContDiff ℝ 3 (singleLinkHamiltonianAmb (N := N) β Λ i) :=
    contDiff_singleLinkHamiltonianAmb β Λ i 3
  let F_amb : WilsonHessianBakryEmery.BoxMatSpace Λ.boxLinks N → ℝ := fun V =>
    ∑ b : GellMannIndex N, c b *
      WilsonHessianBakryEmery.boxLeftDerivAmb j b (singleLinkHamiltonianAmb β Λ i) V
  have hF_amb2 : ContDiff ℝ 2 F_amb :=
    ContDiff.sum fun b _ => contDiff_const.mul
      (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb j b hHi3 (by norm_num))
  have hF_amb1 : ContDiff ℝ 1 F_amb := hF_amb2.of_le (by norm_num)
  have hBoxC1 : IsBoxC1 N Λ (fun V => F_amb (WilsonHessianBakryEmery.boxMatrixVal V)) :=
    isBoxC1_of_amb hF_amb1 (fun _ => rfl)
  have hder_eq : ∀ (a : GellMannIndex N) (u : SUN N),
      HasDerivAt
        (fun t : ℝ => ψ (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * u))
        (WilsonHessianBakryEmery.boxLeftDerivAmb i a F_amb
          (WilsonHessianBakryEmery.boxMatrixVal (Function.update U i u))) 0 := by
    intro a u
    have hd := WilsonHessianBakryEmery.hasDerivAt_perturbLink_of_amb i a hF_amb1
      (fun _ => rfl) (Function.update U i u)
    have hfun : (fun t : ℝ => F_amb (WilsonHessianBakryEmery.boxMatrixVal
        (perturbLink (Function.update U i u) i
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))) =
        fun t : ℝ => ψ (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * u) := by
      funext t
      dsimp only [ψ, perturbLink]
      rw [Function.update_self, Function.update_idem]
    rw [hfun] at hd
    exact hd
  have hsunDeriv : ∀ (a : GellMannIndex N) (u : SUN N),
      sunDeriv N a ψ u =
        ∑ b : GellMannIndex N, c b *
          WilsonHessianBakryEmery.boxLeftDerivAmb i a
            (WilsonHessianBakryEmery.boxLeftDerivAmb j b (WilsonHessianBakryEmery.wilsonActionAmb β Λ))
            (WilsonHessianBakryEmery.boxMatrixVal (Function.update U i u)) := by
    intro a u
    unfold sunDeriv
    rw [(hder_eq a u).deriv]
    dsimp only [F_amb]
    change WilsonHessianBakryEmery.boxLeftDerivMatAmb i (gellMann N a)
      (fun V => ∑ b : GellMannIndex N, c b *
        WilsonHessianBakryEmery.boxLeftDerivAmb j b (singleLinkHamiltonianAmb β Λ i) V) _ = _
    rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_sum Finset.univ i (gellMann N a)
      (fun b V => c b * WilsonHessianBakryEmery.boxLeftDerivAmb j b (singleLinkHamiltonianAmb β Λ i) V)
      (fun b _ => contDiff_const.mul
        (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb j b hHi3 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_const_mul i (gellMann N a) (c b)
      (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb j b hHi3 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3))]
    congr 1
    exact boxLeftDerivAmb_singleLinkHamiltonianAmb_cross β Λ hne a b _
  have hψ_C1 : IsSUNC1 N ψ := by
    have hupd_cont : Continuous (fun u : SUN N => Function.update U i u) :=
      (continuous_update_pair i).comp (continuous_const.prodMk continuous_id)
    refine ⟨(hBoxC1.1.comp hupd_cont), fun a => ⟨?_, fun u => by
      have hd := hder_eq a u; rwa [← hd.deriv] at hd⟩⟩
    have hcont_amb : Continuous (WilsonHessianBakryEmery.boxLeftDerivAmb i a F_amb) :=
      (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb i a hF_amb2 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuous
    have heq : sunDeriv N a ψ = fun u => WilsonHessianBakryEmery.boxLeftDerivAmb i a F_amb
        (WilsonHessianBakryEmery.boxMatrixVal (Function.update U i u)) :=
      funext fun u => (hder_eq a u).deriv
    rw [heq]
    exact hcont_amb.comp (WilsonHessianBakryEmery.continuous_boxMatrixVal.comp hupd_cont)
  refine ⟨hψ_C1, fun u => ?_⟩
  set s2 : ℝ := sunGammaIntrinsic N ψ u
  have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hs0 : s2 = 0
  · rw [hs0]; exact sq_nonneg _
  · have hs_pos : 0 < Real.sqrt s2 := Real.sqrt_pos.mpr (lt_of_le_of_ne hs2_nn (Ne.symm hs0))
    let d : GellMannIndex N → ℝ := fun a => sunDeriv N a ψ u / Real.sqrt s2
    have hd_norm : ∑ a : GellMannIndex N, (d a) ^ 2 = 1 := by
      simp only [d, div_pow, ← Finset.sum_div, Real.sq_sqrt hs2_nn]
      exact div_self hs0
    have hdot : ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        d a * c b *
          WilsonHessianBakryEmery.boxLeftDerivAmb i a
            (WilsonHessianBakryEmery.boxLeftDerivAmb j b (WilsonHessianBakryEmery.wilsonActionAmb β Λ))
            (WilsonHessianBakryEmery.boxMatrixVal (Function.update U i u)) = Real.sqrt s2 := by
      have h1 : ∀ a : GellMannIndex N,
          ∑ b : GellMannIndex N, d a * c b *
            WilsonHessianBakryEmery.boxLeftDerivAmb i a
              (WilsonHessianBakryEmery.boxLeftDerivAmb j b (WilsonHessianBakryEmery.wilsonActionAmb β Λ))
              (WilsonHessianBakryEmery.boxMatrixVal (Function.update U i u)) =
          d a * sunDeriv N a ψ u := fun a => by
        rw [hsunDeriv a u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [h1]
      have h2 : ∑ a : GellMannIndex N, d a * sunDeriv N a ψ u = s2 / Real.sqrt s2 := by
        simp only [d, div_mul_eq_mul_div, ← Finset.sum_div, ← sq]; rfl
      rw [h2, div_eq_iff hs_pos.ne', Real.mul_self_sqrt hs2_nn]
    have hcross := abs_wilsonAction_cross_hessian_le β hβ Λ (Function.update U i u) hne d c
    rw [hdot, hd_norm, hc, Real.sqrt_one, mul_one, mul_one, abs_of_pos hs_pos] at hcross
    have hsq := pow_le_pow_left₀ hs_pos.le hcross 2
    rwa [Real.sq_sqrt hs2_nn] at hsq

/-- Single-link carré du champ `Γ_l(f)(U) = ∑_a (D_{l, a} f(U))²`. -/
def linkGamma (N : ℕ) (Λ : SymmetricBox) (l : Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  ∑ a : GellMannIndex N, (boxDeriv N Λ l a f U) ^ 2

/-- Single-link `L²(μ_{Λ,β})` gradient norm `x_l(f) = √(∫ Γ_l(f) dμ_{Λ,β})`. -/
def linkGradL2 (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (l : Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) : ℝ :=
  Real.sqrt (∫ U, linkGamma N Λ l f U ∂(boxWilsonMeasure N β Λ))

lemma linkGamma_nonneg (N : ℕ) (Λ : SymmetricBox) (l : Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) :
    0 ≤ linkGamma N Λ l f U :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_linkGamma {N : ℕ} {Λ : SymmetricBox} (l : Λ.boxLinks)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : IsBoxC1 N Λ f) :
    Continuous (linkGamma N Λ l f) :=
  continuous_finsetSum _ fun a _ => (hf.2 l a).1.pow 2

lemma linkGradL2_nonneg (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (l : Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) :
    0 ≤ linkGradL2 N β Λ l f :=
  Real.sqrt_nonneg _

lemma sq_linkGradL2 (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (l : Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) :
    (linkGradL2 N β Λ l f) ^ 2 = ∫ U, linkGamma N Λ l f U ∂(boxWilsonMeasure N β Λ) :=
  Real.sq_sqrt (integral_nonneg fun U => linkGamma_nonneg N Λ l f U)

lemma sum_sq_linkGradL2 (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : IsBoxC1 N Λ f) :
    ∑ l : Λ.boxLinks, (linkGradL2 N β Λ l f) ^ 2 =
      ∫ U, boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ) := by
  simp_rw [sq_linkGradL2]
  rw [← integral_finsetSum _ fun l _ =>
    integrable_of_continuous_prod (μ := boxWilsonMeasure N β Λ) (continuous_linkGamma l hf)]
  rfl

/-- Exact single-link slice derivative equality:
    `sunDeriv N a (u ↦ f (update U i u)) u = boxDeriv N Λ i a f (update U i u)`. -/
lemma sunDeriv_update_self {N : ℕ} {Λ : SymmetricBox} (i : Λ.boxLinks) (a : GellMannIndex N)
    (f : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) (u : SUN N) :
    sunDeriv N a (fun v => f (Function.update U i v)) u =
      boxDeriv N Λ i a f (Function.update U i u) := by
  unfold sunDeriv boxDeriv prodDeriv
  congr 1; funext t; dsimp only; congr 1
  rw [Function.update_self, Function.update_idem]

lemma isSUNC1_slice {N : ℕ} {Λ : SymmetricBox} (i : Λ.boxLinks)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : IsBoxC1 N Λ f) (U : FiniteBoxConfig N Λ) :
    IsSUNC1 N (fun u => f (Function.update U i u)) := by
  have hupd_cont : Continuous (fun u : SUN N => Function.update U i u) :=
    (continuous_update_pair i).comp (continuous_const.prodMk continuous_id)
  refine ⟨hf.1.comp hupd_cont, fun a => ⟨?_, fun u => ?_⟩⟩
  · exact ((hf.2 i a).1.comp hupd_cont).congr fun u => (sunDeriv_update_self i a f U u).symm
  · rw [sunDeriv_update_self i a f U u]
    have hd := (hf.2 i a).2 (Function.update U i u)
    have hfun : (fun t : ℝ => f (Function.update (Function.update U i u) i
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t *
          Function.update U i u i))) =
        fun t : ℝ => f (Function.update U i
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * u)) := by
      funext t; congr 1; rw [Function.update_self, Function.update_idem]
    rwa [hfun] at hd

lemma sunGammaIntrinsic_slice {N : ℕ} {Λ : SymmetricBox} (i : Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) (u : SUN N) :
    sunGammaIntrinsic N (fun v => f (Function.update U i v)) u =
      linkGamma N Λ i f (Function.update U i u) := by
  unfold sunGammaIntrinsic linkGamma
  exact Finset.sum_congr rfl fun a _ => by rw [sunDeriv_update_self]

/-- **Core Single-Step Regularity & Exact Gradient Contraction**:
    For strictly positive `f ∈ IsBoxC1` and `g := √(Π_i(f²))`:
    1. `g` is strictly positive and `IsBoxC1 N Λ g`;
    2. `linkGradL2 i g = 0`;
    3. For every `j ≠ i`, assuming `singleLinkCondMeasure N β Λ i U` obeys LSI(`ρ₁`) for all `U`:
       `linkGradL2 j g ≤ linkGradL2 j f + (crossHessianBound N β i.1 j.1 / ρ₁) * linkGradL2 i f`. -/
theorem singleLinkKernel_sqrt_step {N : ℕ} {Λ : SymmetricBox} {β ρ₁ : ℝ}
    (hβ : 0 ≤ β) (hρ₁ : 0 < ρ₁) (i : Λ.boxLinks)
    (hcond_i : ∀ (U : FiniteBoxConfig N Λ) (φ : SUN N → ℝ), IsSUNC1 N φ →
      sunMeasureEntropy N (singleLinkCondMeasure N β Λ i U) (fun u => (φ u) ^ 2) ≤
        (2 / ρ₁) * ∫ u, sunGammaIntrinsic N φ u ∂(singleLinkCondMeasure N β Λ i U))
    {f : FiniteBoxConfig N Λ → ℝ} (hf : IsBoxC1 N Λ f) (hf_pos : ∀ U, 0 < f U) :
    let g : FiniteBoxConfig N Λ → ℝ := fun U =>
      Real.sqrt (singleLinkKernel β Λ i (fun V => (f V) ^ 2) U)
    (∀ U, 0 < g U) ∧ IsBoxC1 N Λ g ∧
    linkGradL2 N β Λ i g = 0 ∧
    ∀ j : Λ.boxLinks, j ≠ i →
      linkGradL2 N β Λ j g ≤
        linkGradL2 N β Λ j f + (crossHessianBound N β i.1 j.1 / ρ₁) * linkGradL2 N β Λ i f := by
  intro g
  let H : FiniteBoxConfig N Λ → ℝ := singleLinkKernel β Λ i (fun V => (f V) ^ 2)
  have hH_cont : Continuous H := continuous_singleLinkKernel β Λ i (hf.1.pow 2)
  have hH_pos : ∀ U : FiniteBoxConfig N Λ, 0 < H U := by
    intro U
    dsimp only [H]
    rw [← integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => (f V) ^ 2)]
    have hcont : Continuous (fun u : SUN N => (f (Function.update U i u)) ^ 2) :=
      ((hf.1.comp ((continuous_update_pair i).comp (continuous_const.prodMk continuous_id))).pow 2)
    obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), Set.mem_univ _⟩ hcont.continuousOn
    have hle : ∫ _u : SUN N, (f (Function.update U i u₀)) ^ 2 ∂(singleLinkCondMeasure N β Λ i U) ≤
        ∫ u : SUN N, (f (Function.update U i u)) ^ 2 ∂(singleLinkCondMeasure N β Λ i U) :=
      integral_mono (integrable_const _) (integrable_of_cont_sun hcont)
        fun u => hmin (Set.mem_univ u)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (sq_pos_of_pos (hf_pos _)) hle
  have hg_pos : ∀ U, 0 < g U := fun U => Real.sqrt_pos.mpr (hH_pos U)
  have hg_cont : Continuous g := Real.continuous_sqrt.comp hH_cont
  -- `IsBoxC1` of `singleLinkHamiltonian β Λ i`.
  have hHi1 : ContDiff ℝ 1 (singleLinkHamiltonianAmb (N := N) β Λ i) :=
    contDiff_singleLinkHamiltonianAmb β Λ i 1
  have hHi_C1 : IsBoxC1 N Λ (singleLinkHamiltonian β Λ i) :=
    isBoxC1_of_amb hHi1 (fun U => (singleLinkHamiltonianAmb_boxMatrixVal β Λ i U).symm)
  -- Helper: exact derivative of `g` along link `j ≠ i`, generator `a`.
  have hder_ne : ∀ (j : Λ.boxLinks) (hne : j ≠ i) (a : GellMannIndex N) (U : FiniteBoxConfig N Λ),
      let μi := singleLinkCondMeasure N β Λ i U
      let dH : FiniteBoxConfig N Λ → ℝ := boxDeriv N Λ j a (singleLinkHamiltonian β Λ i)
      HasDerivAt
        (fun t : ℝ => g (Function.update U j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U j)))
        ((∫ u, f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u) ∂μi) / g U -
          (∫ u, (dH (Function.update U i u) - ∫ v, dH (Function.update U i v) ∂μi) *
            (f (Function.update U i u)) ^ 2 ∂μi) / (2 * g U)) 0 := by
    intro j hne a U μi dH
    let path : ℝ → SUN N → FiniteBoxConfig N Λ := fun s u =>
      Function.update (Function.update U i u) j
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s *
          Function.update U i u j)
    have hpath_eq : ∀ (s : ℝ) (u : SUN N),
        Function.update (Function.update U j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) i u =
        path s u := by
      intro s u
      dsimp only [path]
      rw [Function.update_of_ne hne, Function.update_comm hne]
    have hpath_cont : Continuous (fun p : ℝ × SUN N => path p.1 p.2) := by
      refine continuous_pi fun k => ?_
      by_cases hkj : k = j
      · subst hkj
        simp only [path, Function.update_self, Function.update_of_ne hne]
        exact ((LatticeSchwingerDyson.continuous_expSU (gellMann N a) (gellMann_isInsuN N a)).comp
          continuous_fst).mul continuous_const
      · by_cases hki : k = i
        · subst hki; simp only [path, Function.update_of_ne hkj, Function.update_self]; exact continuous_snd
        · simp only [path, Function.update_of_ne hkj, Function.update_of_ne hki]; exact continuous_const
    have hw_eq : ∀ (s : ℝ) (u : SUN N),
        singleLinkWeight β Λ i (Function.update U j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) u =
        Real.exp (-singleLinkHamiltonian β Λ i (path s u)) := by
      intro s u
      unfold singleLinkWeight plaqSetWeight singleLinkHamiltonian
      rw [hpath_eq s u]
    have hpath0 : ∀ u : SUN N, path 0 u = Function.update U i u := fun u => by
      dsimp only [path]
      funext k; by_cases hkj : k = j
      · subst hkj; simp [MultiLinkLoopEq.expSU_zero]
      · simp [hkj]
    have hw_deriv : ∀ (u : SUN N) (s : ℝ),
        HasDerivAt (fun r : ℝ => Real.exp (-singleLinkHamiltonian β Λ i (path r u)))
          (-Real.exp (-singleLinkHamiltonian β Λ i (path s u)) * dH (path s u)) s := by
      intro u s
      have hd : HasDerivAt (fun r : ℝ => Real.exp (-singleLinkHamiltonian β Λ i (path r u)))
          (Real.exp (-singleLinkHamiltonian β Λ i (path s u)) * -dH (path s u)) s :=
        (hasDerivAt_prod_at_any_time hHi_C1 j a (Function.update U i u) s).neg.exp
      rwa [show Real.exp (-singleLinkHamiltonian β Λ i (path s u)) * -dH (path s u) =
        -Real.exp (-singleLinkHamiltonian β Λ i (path s u)) * dH (path s u) by ring] at hd
    have hf2_deriv : ∀ (u : SUN N) (s : ℝ),
        HasDerivAt (fun r : ℝ => (f (path r u)) ^ 2)
          (2 * f (path s u) * boxDeriv N Λ j a f (path s u)) s := by
      intro u s
      have hd := (hasDerivAt_prod_at_any_time hf j a (Function.update U i u) s).fun_pow 2
      simpa [pow_one, boxDeriv] using hd
    have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (SUN N))) :=
      isCompact_Icc.prod isCompact_univ
    -- Differentiate denominator `Z(s)`.
    have hZd_cont : Continuous (fun p : ℝ × SUN N =>
        -Real.exp (-singleLinkHamiltonian β Λ i (path p.1 p.2)) * dH (path p.1 p.2)) :=
      (Real.continuous_exp.comp (hHi_C1.1.comp hpath_cont).neg).neg.mul ((hHi_C1.2 j a).1.comp hpath_cont)
    obtain ⟨MZ, hMZ⟩ := hcomp.exists_bound_of_continuousOn hZd_cont.continuousOn
    have hZ_deriv : HasDerivAt
        (fun s : ℝ => singleLinkZ β Λ i (Function.update U j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)))
        (-∫ u, singleLinkWeight β Λ i U u * dH (Function.update U i u) ∂(SUNHaar.sunHaarMeasure N)) 0 := by
      have hfun : (fun s : ℝ => singleLinkZ β Λ i (Function.update U j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j))) =
          fun s : ℝ => ∫ u, Real.exp (-singleLinkHamiltonian β Λ i (path s u)) ∂(SUNHaar.sunHaarMeasure N) :=
        funext fun s => by unfold singleLinkZ; exact integral_congr_ae (Eventually.of_forall fun u => hw_eq s u)
      rw [hfun]
      have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := SUNHaar.sunHaarMeasure N)
        (F := fun s u => Real.exp (-singleLinkHamiltonian β Λ i (path s u)))
        (F' := fun s u => -Real.exp (-singleLinkHamiltonian β Λ i (path s u)) * dH (path s u))
        (x₀ := 0) (bound := fun _ => MZ) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 one_pos)
        (Eventually.of_forall fun s =>
          (Real.continuous_exp.comp
            (hHi_C1.1.comp (hpath_cont.comp (continuous_const.prodMk continuous_id))).neg).aestronglyMeasurable)
        (BakryEmerySUN.integrable_of_continuous_sun
          (Real.continuous_exp.comp
            (hHi_C1.1.comp (hpath_cont.comp (continuous_const.prodMk continuous_id))).neg))
        ((hZd_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun u s hs => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
          exact hMZ (s, u) ⟨⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩, Set.mem_univ u⟩)
        (integrable_const MZ)
        (ae_of_all _ fun u s _ => hw_deriv u s)
      have heq0 : ∫ u, -Real.exp (-singleLinkHamiltonian β Λ i (path 0 u)) * dH (path 0 u)
            ∂(SUNHaar.sunHaarMeasure N) =
          -∫ u, singleLinkWeight β Λ i U u * dH (Function.update U i u) ∂(SUNHaar.sunHaarMeasure N) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [hpath0 u]; unfold singleLinkWeight plaqSetWeight singleLinkHamiltonian; ring
      rw [← heq0]
      exact key.2
    -- Differentiate numerator `N(s)`.
    let N' : ℝ → SUN N → ℝ := fun s u =>
      Real.exp (-singleLinkHamiltonian β Λ i (path s u)) *
        (2 * f (path s u) * boxDeriv N Λ j a f (path s u) - dH (path s u) * (f (path s u)) ^ 2)
    have hN'_cont : Continuous (fun p : ℝ × SUN N => N' p.1 p.2) :=
      (Real.continuous_exp.comp (hHi_C1.1.comp hpath_cont).neg).mul
        (((continuous_const.mul (hf.1.comp hpath_cont)).mul ((hf.2 j a).1.comp hpath_cont)).sub
          (((hHi_C1.2 j a).1.comp hpath_cont).mul ((hf.1.comp hpath_cont).pow 2)))
    obtain ⟨MN, hMN⟩ := hcomp.exists_bound_of_continuousOn hN'_cont.continuousOn
    have hN_deriv : HasDerivAt
        (fun s : ℝ => ∫ u, singleLinkWeight β Λ i (Function.update U j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) u *
          (f (Function.update (Function.update U j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) i u)) ^ 2
          ∂(SUNHaar.sunHaarMeasure N))
        (∫ u, singleLinkWeight β Λ i U u *
          (2 * f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u) -
            dH (Function.update U i u) * (f (Function.update U i u)) ^ 2)
          ∂(SUNHaar.sunHaarMeasure N)) 0 := by
      have hfun : (fun s : ℝ => ∫ u, singleLinkWeight β Λ i (Function.update U j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) u *
          (f (Function.update (Function.update U j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) i u)) ^ 2
          ∂(SUNHaar.sunHaarMeasure N)) =
          fun s : ℝ => ∫ u, Real.exp (-singleLinkHamiltonian β Λ i (path s u)) * (f (path s u)) ^ 2
            ∂(SUNHaar.sunHaarMeasure N) :=
        funext fun s => integral_congr_ae (Eventually.of_forall fun u => by
          dsimp only; rw [hw_eq s u, hpath_eq s u])
      rw [hfun]
      have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := SUNHaar.sunHaarMeasure N)
        (F := fun s u => Real.exp (-singleLinkHamiltonian β Λ i (path s u)) * (f (path s u)) ^ 2)
        (F' := N')
        (x₀ := 0) (bound := fun _ => MN) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 one_pos)
        (Eventually.of_forall fun s =>
          ((Real.continuous_exp.comp
            (hHi_C1.1.comp (hpath_cont.comp (continuous_const.prodMk continuous_id))).neg).mul
            ((hf.1.comp (hpath_cont.comp (continuous_const.prodMk continuous_id))).pow 2)).aestronglyMeasurable)
        (BakryEmerySUN.integrable_of_continuous_sun
          ((Real.continuous_exp.comp
            (hHi_C1.1.comp (hpath_cont.comp (continuous_const.prodMk continuous_id))).neg).mul
            ((hf.1.comp (hpath_cont.comp (continuous_const.prodMk continuous_id))).pow 2)))
        ((hN'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun u s hs => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
          exact hMN (s, u) ⟨⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩, Set.mem_univ u⟩)
        (integrable_const MN)
        (ae_of_all _ fun u s _ => by
          have hd := (hw_deriv u s).fun_mul (hf2_deriv u s)
          convert hd using 1
          dsimp only [N']; ring)
      have heq0 : ∫ u, N' 0 u ∂(SUNHaar.sunHaarMeasure N) =
          ∫ u, singleLinkWeight β Λ i U u *
            (2 * f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u) -
              dH (Function.update U i u) * (f (Function.update U i u)) ^ 2)
            ∂(SUNHaar.sunHaarMeasure N) := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only [N']; rw [hpath0 u]; rfl
      rw [← heq0]
      exact key.2
    -- Combine via quotient rule for `H = N / Z` and chain rule for `g = √H`.
    have h0U : Function.update U j
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U j) = U := by
      funext k; by_cases hkj : k = j
      · subst hkj; simp [MultiLinkLoopEq.expSU_zero]
      · simp [hkj]
    have hZ0_pos : 0 < singleLinkZ β Λ i U := singleLinkZ_pos β Λ i U
    have hZ0_ne : singleLinkZ β Λ i (Function.update U j
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U j)) ≠ 0 := by
      rw [h0U]; exact hZ0_pos.ne'
    have hH_fun : (fun s : ℝ => H (Function.update U j
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j))) =
        fun s : ℝ =>
          (∫ u, singleLinkWeight β Λ i (Function.update U j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) u *
            (f (Function.update (Function.update U j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) i u)) ^ 2
            ∂(SUNHaar.sunHaarMeasure N)) /
          singleLinkZ β Λ i (Function.update U j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) := by
      funext s; unfold H singleLinkKernel; rw [div_eq_inv_mul]
    have hH_d : HasDerivAt
        (fun s : ℝ =>
          (∫ u, singleLinkWeight β Λ i (Function.update U j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) u *
            (f (Function.update (Function.update U j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)) i u)) ^ 2
            ∂(SUNHaar.sunHaarMeasure N)) /
          singleLinkZ β Λ i (Function.update U j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U j)))
        (((∫ u, singleLinkWeight β Λ i U u *
            (2 * f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u) -
              dH (Function.update U i u) * (f (Function.update U i u)) ^ 2)
            ∂(SUNHaar.sunHaarMeasure N)) *
          singleLinkZ β Λ i (Function.update U j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U j)) -
          (∫ u, singleLinkWeight β Λ i (Function.update U j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U j)) u *
            (f (Function.update (Function.update U j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U j)) i u)) ^ 2
            ∂(SUNHaar.sunHaarMeasure N)) *
          (-∫ u, singleLinkWeight β Λ i U u * dH (Function.update U i u) ∂(SUNHaar.sunHaarMeasure N))) /
          (singleLinkZ β Λ i (Function.update U j
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U j))) ^ 2) 0 :=
      hN_deriv.div hZ_deriv hZ0_ne
    rw [← hH_fun, h0U] at hH_d
    have hg_d := hH_d.sqrt (by rw [h0U]; exact (hH_pos U).ne')
    rw [h0U] at hg_d
    -- Identify the quotient derivative with the covariance formula under `μi`.
    have hupd_cont : Continuous (fun u : SUN N => Function.update U i u) :=
      (continuous_update_pair i).comp (continuous_const.prodMk continuous_id)
    have hK_fd : ∫ u, f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u) ∂μi =
        (singleLinkZ β Λ i U)⁻¹ * ∫ u, singleLinkWeight β Λ i U u *
          (f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u)) ∂(SUNHaar.sunHaarMeasure N) :=
      integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => f V * boxDeriv N Λ j a f V)
    have hK_dHf2 : ∫ u, dH (Function.update U i u) * (f (Function.update U i u)) ^ 2 ∂μi =
        (singleLinkZ β Λ i U)⁻¹ * ∫ u, singleLinkWeight β Λ i U u *
          (dH (Function.update U i u) * (f (Function.update U i u)) ^ 2) ∂(SUNHaar.sunHaarMeasure N) :=
      integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => dH V * (f V) ^ 2)
    have hK_dH : ∫ u, dH (Function.update U i u) ∂μi =
        (singleLinkZ β Λ i U)⁻¹ * ∫ u, singleLinkWeight β Λ i U u *
          dH (Function.update U i u) ∂(SUNHaar.sunHaarMeasure N) :=
      integral_singleLinkCondMeasure_eq_kernel N β Λ i U dH
    have hK_f2 : ∫ u, (f (Function.update U i u)) ^ 2 ∂μi =
        (singleLinkZ β Λ i U)⁻¹ * ∫ u, singleLinkWeight β Λ i U u *
          (f (Function.update U i u)) ^ 2 ∂(SUNHaar.sunHaarMeasure N) :=
      integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => (f V) ^ 2)
    have hcov_expand :
        ∫ u, (dH (Function.update U i u) - ∫ v, dH (Function.update U i v) ∂μi) *
          (f (Function.update U i u)) ^ 2 ∂μi =
        (∫ u, dH (Function.update U i u) * (f (Function.update U i u)) ^ 2 ∂μi) -
          (∫ v, dH (Function.update U i v) ∂μi) * (∫ u, (f (Function.update U i u)) ^ 2 ∂μi) := by
      have hpt : (fun u => (dH (Function.update U i u) - ∫ v, dH (Function.update U i v) ∂μi) *
          (f (Function.update U i u)) ^ 2) =
          fun u => dH (Function.update U i u) * (f (Function.update U i u)) ^ 2 -
            (∫ v, dH (Function.update U i v) ∂μi) * (f (Function.update U i u)) ^ 2 :=
        funext fun u => by ring
      have hint1 : Integrable (fun u => dH (Function.update U i u) * (f (Function.update U i u)) ^ 2) μi :=
        integrable_of_cont_sun (((hHi_C1.2 j a).1.comp hupd_cont).mul ((hf.1.comp hupd_cont).pow 2))
      have hint2 : Integrable
          (fun u => (∫ v, dH (Function.update U i v) ∂μi) * (f (Function.update U i u)) ^ 2) μi :=
        (integrable_of_cont_sun ((hf.1.comp hupd_cont).pow 2)).const_mul _
      rw [hpt, integral_sub hint1 hint2, integral_const_mul]
    have hN'_split :
        ∫ u, singleLinkWeight β Λ i U u *
          (2 * f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u) -
            dH (Function.update U i u) * (f (Function.update U i u)) ^ 2) ∂(SUNHaar.sunHaarMeasure N) =
        2 * ∫ u, singleLinkWeight β Λ i U u *
          (f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u)) ∂(SUNHaar.sunHaarMeasure N) -
        ∫ u, singleLinkWeight β Λ i U u *
          (dH (Function.update U i u) * (f (Function.update U i u)) ^ 2) ∂(SUNHaar.sunHaarMeasure N) := by
      have hpt : (fun u => singleLinkWeight β Λ i U u *
          (2 * f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u) -
            dH (Function.update U i u) * (f (Function.update U i u)) ^ 2)) =
          fun u => 2 * (singleLinkWeight β Λ i U u *
            (f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u))) -
            singleLinkWeight β Λ i U u * (dH (Function.update U i u) * (f (Function.update U i u)) ^ 2) :=
        funext fun u => by ring
      have hint1 : Integrable (fun u => 2 * (singleLinkWeight β Λ i U u *
          (f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u))))
          (SUNHaar.sunHaarMeasure N) :=
        (BakryEmerySUN.integrable_of_continuous_sun
          ((continuous_singleLinkWeight_snd β Λ i U).mul
            ((hf.1.comp hupd_cont).mul ((hf.2 j a).1.comp hupd_cont)))).const_mul 2
      have hint2 : Integrable (fun u => singleLinkWeight β Λ i U u *
          (dH (Function.update U i u) * (f (Function.update U i u)) ^ 2))
          (SUNHaar.sunHaarMeasure N) :=
        BakryEmerySUN.integrable_of_continuous_sun
          ((continuous_singleLinkWeight_snd β Λ i U).mul
            (((hHi_C1.2 j a).1.comp hupd_cont).mul ((hf.1.comp hupd_cont).pow 2)))
      rw [hpt, integral_sub hint1 hint2, integral_const_mul]
    convert hg_d using 1
    rw [hcov_expand, hK_fd, hK_dHf2, hK_dH, hK_f2, hN'_split]
    have hg_ne : g U ≠ 0 := (hg_pos U).ne'
    change _ = _ / (2 * g U)
    field_simp [hZ0_pos.ne', hg_ne]
    ring
  -- Exact derivative at `j = i` is `0`.
  have hder_self : ∀ (a : GellMannIndex N) (U : FiniteBoxConfig N Λ),
      HasDerivAt
        (fun t : ℝ => g (Function.update U i
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U i)))
        0 0 := by
    intro a U
    have hfun : (fun t : ℝ => g (Function.update U i
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U i))) =
        fun _ => g U := funext fun t => by
      dsimp only [g]; rw [singleLinkKernel_update_self]
    rw [hfun]
    exact hasDerivAt_const 0 (g U)
  -- Establish `IsBoxC1 N Λ g`.
  have hg_C1 : IsBoxC1 N Λ g := by
    refine ⟨hg_cont, fun j a => ?_⟩
    by_cases hji : j = i
    · subst hji
      have h0 : boxDeriv N Λ j a g = fun _ => 0 := funext fun U => (hder_self a U).deriv
      exact ⟨by rw [h0]; exact continuous_const, fun U => by rw [h0]; exact hder_self a U⟩
    · have hder_eq : boxDeriv N Λ j a g = fun U =>
          (singleLinkKernel β Λ i (fun V => f V * boxDeriv N Λ j a f V) U) / g U -
            (singleLinkKernel β Λ i (fun V => boxDeriv N Λ j a (singleLinkHamiltonian β Λ i) V * (f V) ^ 2) U -
              singleLinkKernel β Λ i (boxDeriv N Λ j a (singleLinkHamiltonian β Λ i)) U *
                singleLinkKernel β Λ i (fun V => (f V) ^ 2) U) / (2 * g U) := by
        funext U
        have hdg : boxDeriv N Λ j a g U = _ := (hder_ne j hji a U).deriv
        rw [hdg]
        have hupd_cont : Continuous (fun u : SUN N => Function.update U i u) :=
          (continuous_update_pair i).comp (continuous_const.prodMk continuous_id)
        let μi := singleLinkCondMeasure N β Λ i U
        let dH := boxDeriv N Λ j a (singleLinkHamiltonian β Λ i)
        have hcov : ∫ u, (dH (Function.update U i u) - ∫ v, dH (Function.update U i v) ∂μi) *
            (f (Function.update U i u)) ^ 2 ∂μi =
            singleLinkKernel β Λ i (fun V => dH V * (f V) ^ 2) U -
              singleLinkKernel β Λ i dH U * singleLinkKernel β Λ i (fun V => (f V) ^ 2) U := by
          have hpt : (fun u => (dH (Function.update U i u) - ∫ v, dH (Function.update U i v) ∂μi) *
              (f (Function.update U i u)) ^ 2) =
              fun u => dH (Function.update U i u) * (f (Function.update U i u)) ^ 2 -
                (∫ v, dH (Function.update U i v) ∂μi) * (f (Function.update U i u)) ^ 2 :=
            funext fun u => by ring
          have hint1 : Integrable (fun u => dH (Function.update U i u) * (f (Function.update U i u)) ^ 2) μi :=
            integrable_of_cont_sun (((hHi_C1.2 j a).1.comp hupd_cont).mul ((hf.1.comp hupd_cont).pow 2))
          have hint2 : Integrable
              (fun u => (∫ v, dH (Function.update U i v) ∂μi) * (f (Function.update U i u)) ^ 2) μi :=
            (integrable_of_cont_sun ((hf.1.comp hupd_cont).pow 2)).const_mul _
          rw [hpt, integral_sub hint1 hint2, integral_const_mul,
            integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => dH V * (f V) ^ 2),
            integral_singleLinkCondMeasure_eq_kernel N β Λ i U dH,
            integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => (f V) ^ 2)]
        rw [integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => f V * boxDeriv N Λ j a f V), hcov]
      refine ⟨?_, fun U => by
        have hd := hder_ne j hji a U
        dsimp only at hd
        unfold boxDeriv prodDeriv
        rw [hd.deriv]
        exact hd⟩
      rw [hder_eq]
      exact ((continuous_singleLinkKernel β Λ i (hf.1.mul (hf.2 j a).1)).div hg_cont
        fun U => (hg_pos U).ne').sub
        (((continuous_singleLinkKernel β Λ i ((hHi_C1.2 j a).1.mul (hf.1.pow 2))).sub
          ((continuous_singleLinkKernel β Λ i (hHi_C1.2 j a).1).mul hH_cont)).div
          (continuous_const.mul hg_cont) fun U => mul_ne_zero two_ne_zero (hg_pos U).ne')
  -- `linkGradL2 i g = 0`.
  have hself : linkGradL2 N β Λ i g = 0 := by
    unfold linkGradL2 linkGamma
    have h0 : ∀ U, ∑ a : GellMannIndex N, (boxDeriv N Λ i a g U) ^ 2 = 0 := fun U =>
      Finset.sum_eq_zero fun a _ => by
        unfold boxDeriv prodDeriv
        rw [(hder_self a U).deriv]; simp
    simp_rw [h0, integral_zero, Real.sqrt_zero]
  refine ⟨hg_pos, hg_C1, hself, ?_⟩
  -- Off-diagonal bound for `j ≠ i`.
  intro j hne
  set κ : ℝ := crossHessianBound N β i.1 j.1
  have hκ_nn : 0 ≤ κ := crossHessianBound_nonneg N hβ i.1 j.1
  -- Pointwise `ℓ²` gradient bound: `√(Γ_j(g)(U)) ≤ √(Π_i(Γ_j(f))(U)) + (κ / ρ₁) √(Π_i(Γ_i(f))(U))`.
  have hpt_grad : ∀ U : FiniteBoxConfig N Λ,
      Real.sqrt (linkGamma N Λ j g U) ≤
        Real.sqrt (singleLinkKernel β Λ i (linkGamma N Λ j f) U) +
          (κ / ρ₁) * Real.sqrt (singleLinkKernel β Λ i (linkGamma N Λ i f) U) := by
    intro U
    let μi := singleLinkCondMeasure N β Λ i U
    let uVec : GellMannIndex N → ℝ := fun a =>
      (∫ u, f (Function.update U i u) * boxDeriv N Λ j a f (Function.update U i u) ∂μi) / g U
    let vVec : GellMannIndex N → ℝ := fun a =>
      (∫ u, (boxDeriv N Λ j a (singleLinkHamiltonian β Λ i) (Function.update U i u) -
          ∫ v, boxDeriv N Λ j a (singleLinkHamiltonian β Λ i) (Function.update U i v) ∂μi) *
          (f (Function.update U i u)) ^ 2 ∂μi) / (2 * g U)
    have hDg_eq : ∀ a : GellMannIndex N, boxDeriv N Λ j a g U = uVec a - vVec a :=
      fun a => (hder_ne j hne a U).deriv
    -- Finite Minkowski inequality: `√(∑ (u_a - v_a)²) ≤ √(∑ u_a²) + √(∑ v_a²)`.
    have hmink : Real.sqrt (linkGamma N Λ j g U) ≤
        Real.sqrt (∑ a : GellMannIndex N, (uVec a) ^ 2) +
          Real.sqrt (∑ a : GellMannIndex N, (vVec a) ^ 2) := by
      have hsu_nn : 0 ≤ ∑ a : GellMannIndex N, (uVec a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsv_nn : 0 ≤ ∑ a : GellMannIndex N, (vVec a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (GellMannIndex N)) uVec vVec
      have hdot_le : |∑ a : GellMannIndex N, uVec a * vVec a| ≤
          Real.sqrt (∑ a : GellMannIndex N, (uVec a) ^ 2) *
            Real.sqrt (∑ a : GellMannIndex N, (vVec a) ^ 2) := by
        rw [← Real.sqrt_mul hsu_nn]
        exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hcs)
      have hsq_le : linkGamma N Λ j g U ≤
          (Real.sqrt (∑ a : GellMannIndex N, (uVec a) ^ 2) +
            Real.sqrt (∑ a : GellMannIndex N, (vVec a) ^ 2)) ^ 2 := by
        have hexp : linkGamma N Λ j g U =
            (∑ a : GellMannIndex N, (uVec a) ^ 2) - 2 * (∑ a : GellMannIndex N, uVec a * vVec a) +
              (∑ a : GellMannIndex N, (vVec a) ^ 2) := by
          unfold linkGamma
          have hpt : ∀ a : GellMannIndex N, (boxDeriv N Λ j a g U) ^ 2 =
              (uVec a) ^ 2 - 2 * (uVec a * vVec a) + (vVec a) ^ 2 := fun a => by
            rw [hDg_eq a]; ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hexp, add_sq, Real.sq_sqrt hsu_nn, Real.sq_sqrt hsv_nn]
        linarith [(abs_le.mp hdot_le).1]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
    -- Term I: `∑ u_a² ≤ Π_i(Γ_j(f))(U)`.
    have hupd_cont : Continuous (fun u : SUN N => Function.update U i u) :=
      (continuous_update_pair i).comp (continuous_const.prodMk continuous_id)
    have htermI : ∑ a : GellMannIndex N, (uVec a) ^ 2 ≤
        singleLinkKernel β Λ i (linkGamma N Λ j f) U := by
      rw [← integral_singleLinkCondMeasure_eq_kernel N β Λ i U (linkGamma N Λ j f)]
      have hint_a : ∀ a : GellMannIndex N,
          Integrable (fun u : SUN N => (boxDeriv N Λ j a f (Function.update U i u)) ^ 2) μi :=
        fun a => integrable_of_cont_sun (((hf.2 j a).1.comp hupd_cont).pow 2)
      unfold linkGamma
      rw [integral_finsetSum _ fun a _ => hint_a a]
      refine Finset.sum_le_sum fun a _ => ?_
      dsimp only [uVec]
      rw [div_pow, show (g U) ^ 2 = ∫ u, (f (Function.update U i u)) ^ 2 ∂μi by
        dsimp only [g, H, μi]
        rw [Real.sq_sqrt (hH_pos U).le, integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => (f V) ^ 2)]]
      have hcs := sq_integral_mul_le_mul_integral_sq (μ := μi)
        (f := fun u => f (Function.update U i u))
        (g := fun u => boxDeriv N Λ j a f (Function.update U i u))
        (integrable_of_cont_sun ((hf.1.comp hupd_cont).pow 2))
        (integrable_of_cont_sun ((hf.1.comp hupd_cont).mul ((hf.2 j a).1.comp hupd_cont)))
        (hint_a a)
      have hA_pos : 0 < ∫ u, (f (Function.update U i u)) ^ 2 ∂μi := by
        dsimp only [μi]
        rw [integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => (f V) ^ 2)]; exact hH_pos U
      exact (div_le_iff₀ hA_pos).mpr (by rw [mul_comm]; exact hcs)
    -- Term II: `√(∑ v_a²) ≤ (κ / ρ₁) √(Π_i(Γ_i(f))(U))`.
    have htermII : Real.sqrt (∑ a : GellMannIndex N, (vVec a) ^ 2) ≤
        (κ / ρ₁) * Real.sqrt (singleLinkKernel β Λ i (linkGamma N Λ i f) U) := by
      set sv2 : ℝ := ∑ a : GellMannIndex N, (vVec a) ^ 2
      have hsv2_nn : 0 ≤ sv2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      by_cases hsv0 : sv2 = 0
      · rw [hsv0, Real.sqrt_zero]; positivity
      · have hsv_pos : 0 < Real.sqrt sv2 := Real.sqrt_pos.mpr (lt_of_le_of_ne hsv2_nn (Ne.symm hsv0))
        let c : GellMannIndex N → ℝ := fun a => vVec a / Real.sqrt sv2
        have hc_norm : ∑ a : GellMannIndex N, (c a) ^ 2 = 1 := by
          simp only [c, div_pow, ← Finset.sum_div, Real.sq_sqrt hsv2_nn]
          exact div_self hsv0
        let ψ : SUN N → ℝ := fun u =>
          ∑ a : GellMannIndex N, c a *
            WilsonHessianBakryEmery.boxLeftDerivAmb j a (singleLinkHamiltonianAmb β Λ i)
              (WilsonHessianBakryEmery.boxMatrixVal (Function.update U i u))
        have hψ_eq : ∀ u : SUN N, ψ u =
            ∑ a : GellMannIndex N, c a *
              boxDeriv N Λ j a (singleLinkHamiltonian β Λ i) (Function.update U i u) := fun u =>
          Finset.sum_congr rfl fun a _ => by
            congr 1
            exact (WilsonHessianBakryEmery.boxDeriv_eq_amb j a hHi1
              (fun V => (singleLinkHamiltonianAmb_boxMatrixVal β Λ i V).symm)
              (Function.update U i u)).symm
        obtain ⟨hψ_C1, hψ_lip⟩ :=
          sunGammaIntrinsic_crossDeriv_singleLinkHamiltonian_le β hβ Λ U hne.symm c hc_norm
        have hψ_lip' : ∀ u, sunGammaIntrinsic N ψ u ≤ κ ^ 2 := fun u => by
          simpa only [κ] using hψ_lip u
        -- Express `√sv2` as `(∫ (ψ - E ψ) f² dμi) / (2 g U)`.
        have hsv_eq : Real.sqrt sv2 =
            (∫ u, (ψ u - ∫ v, ψ v ∂μi) * (f (Function.update U i u)) ^ 2 ∂μi) / (2 * g U) := by
          have hsum_v : ∑ a : GellMannIndex N, c a * vVec a = Real.sqrt sv2 := by
            have h1 : ∑ a : GellMannIndex N, c a * vVec a = sv2 / Real.sqrt sv2 := by
              simp only [c, div_mul_eq_mul_div, ← Finset.sum_div, ← sq]; rfl
            rw [h1, div_eq_iff hsv_pos.ne', Real.mul_self_sqrt hsv2_nn]
          rw [← hsum_v]
          have hmean_ψ : ∫ v, ψ v ∂μi =
              ∑ a : GellMannIndex N, c a *
                ∫ v, boxDeriv N Λ j a (singleLinkHamiltonian β Λ i) (Function.update U i v) ∂μi := by
            simp_rw [hψ_eq]
            have hint_ψ : ∀ a : GellMannIndex N,
                Integrable (fun v => c a * boxDeriv N Λ j a (singleLinkHamiltonian β Λ i) (Function.update U i v)) μi :=
              fun a => (integrable_of_cont_sun ((hHi_C1.2 j a).1.comp hupd_cont)).const_mul (c a)
            rw [integral_finsetSum _ fun a _ => hint_ψ a]
            exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
          have hpt_cov : ∀ u : SUN N,
              (ψ u - ∫ v, ψ v ∂μi) * (f (Function.update U i u)) ^ 2 =
              ∑ a : GellMannIndex N, c a *
                ((boxDeriv N Λ j a (singleLinkHamiltonian β Λ i) (Function.update U i u) -
                  ∫ v, boxDeriv N Λ j a (singleLinkHamiltonian β Λ i) (Function.update U i v) ∂μi) *
                  (f (Function.update U i u)) ^ 2) := fun u => by
            rw [hψ_eq u, hmean_ψ, ← Finset.sum_sub_distrib, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
          simp_rw [hpt_cov]
          have hint_cov : ∀ a : GellMannIndex N,
              Integrable (fun u => c a *
                ((boxDeriv N Λ j a (singleLinkHamiltonian β Λ i) (Function.update U i u) -
                  ∫ v, boxDeriv N Λ j a (singleLinkHamiltonian β Λ i) (Function.update U i v) ∂μi) *
                  (f (Function.update U i u)) ^ 2)) μi :=
            fun a => (integrable_of_cont_sun
              ((((hHi_C1.2 j a).1.comp hupd_cont).sub continuous_const).mul
                ((hf.1.comp hupd_cont).pow 2))).const_mul (c a)
          rw [integral_finsetSum _ fun a _ => hint_cov a, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_const_mul]
          dsimp only [vVec]
          ring
        have hdv := abs_sun_cov_le_donsker_varadhan μi hρ₁ hκ_nn (hcond_i U)
          (isSUNC1_slice i hf U) (fun u => hf_pos (Function.update U i u)) hψ_C1 hψ_lip'
        have hA_eq : Real.sqrt (∫ u, (f (Function.update U i u)) ^ 2 ∂μi) = g U := by
          dsimp only [g, H, μi]
          rw [integral_singleLinkCondMeasure_eq_kernel N β Λ i U (fun V => (f V) ^ 2)]
        have hD_eq : ∫ u, sunGammaIntrinsic N (fun v => f (Function.update U i v)) u ∂μi =
            singleLinkKernel β Λ i (linkGamma N Λ i f) U := by
          simp_rw [sunGammaIntrinsic_slice]
          exact integral_singleLinkCondMeasure_eq_kernel N β Λ i U (linkGamma N Λ i f)
        rw [hA_eq, hD_eq] at hdv
        rw [hsv_eq]
        calc (∫ u, (ψ u - ∫ v, ψ v ∂μi) * (f (Function.update U i u)) ^ 2 ∂μi) / (2 * g U)
            ≤ |∫ u, (ψ u - ∫ v, ψ v ∂μi) * (f (Function.update U i u)) ^ 2 ∂μi| / (2 * g U) :=
              div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ ((2 * κ / ρ₁) * g U * Real.sqrt (singleLinkKernel β Λ i (linkGamma N Λ i f) U)) /
                (2 * g U) := div_le_div_of_nonneg_right hdv (by positivity)
          _ = (κ / ρ₁) * Real.sqrt (singleLinkKernel β Λ i (linkGamma N Λ i f) U) := by
              field_simp [(hg_pos U).ne', hρ₁.ne']
    exact hmink.trans (add_le_add (Real.sqrt_le_sqrt htermI) htermII)
  -- Take `L²(μ)`-norms using Cauchy–Schwarz and `μ`-invariance of `singleLinkKernel`.
  let μ := boxWilsonMeasure N β Λ
  let Afun : FiniteBoxConfig N Λ → ℝ := fun U =>
    Real.sqrt (singleLinkKernel β Λ i (linkGamma N Λ j f) U)
  let Bfun : FiniteBoxConfig N Λ → ℝ := fun U =>
    Real.sqrt (singleLinkKernel β Λ i (linkGamma N Λ i f) U)
  have hKj_nn : ∀ U, 0 ≤ singleLinkKernel β Λ i (linkGamma N Λ j f) U := fun U => by
    rw [← integral_singleLinkCondMeasure_eq_kernel]
    exact integral_nonneg fun u => linkGamma_nonneg N Λ j f _
  have hKi_nn : ∀ U, 0 ≤ singleLinkKernel β Λ i (linkGamma N Λ i f) U := fun U => by
    rw [← integral_singleLinkCondMeasure_eq_kernel]
    exact integral_nonneg fun u => linkGamma_nonneg N Λ i f _
  have hA_cont : Continuous Afun :=
    Real.continuous_sqrt.comp (continuous_singleLinkKernel β Λ i (continuous_linkGamma j hf))
  have hB_cont : Continuous Bfun :=
    Real.continuous_sqrt.comp (continuous_singleLinkKernel β Λ i (continuous_linkGamma i hf))
  have hA2_int : ∫ U, (Afun U) ^ 2 ∂μ = (linkGradL2 N β Λ j f) ^ 2 := by
    simp_rw [Afun, Real.sq_sqrt (hKj_nn _)]
    rw [integral_boxWilsonMeasure_singleLinkKernel N β Λ i (continuous_linkGamma j hf), sq_linkGradL2]
  have hB2_int : ∫ U, (Bfun U) ^ 2 ∂μ = (linkGradL2 N β Λ i f) ^ 2 := by
    simp_rw [Bfun, Real.sq_sqrt (hKi_nn _)]
    rw [integral_boxWilsonMeasure_singleLinkKernel N β Λ i (continuous_linkGamma i hf), sq_linkGradL2]
  have hcs_AB : ∫ U, Afun U * Bfun U ∂μ ≤ linkGradL2 N β Λ j f * linkGradL2 N β Λ i f := by
    have hcs := sq_integral_mul_le_mul_integral_sq (μ := μ)
      (integrable_of_continuous_prod (hA_cont.pow 2))
      (integrable_of_continuous_prod (hA_cont.mul hB_cont))
      (integrable_of_continuous_prod (hB_cont.pow 2))
    rw [hA2_int, hB2_int] at hcs
    have hnn : 0 ≤ linkGradL2 N β Λ j f * linkGradL2 N β Λ i f :=
      mul_nonneg (linkGradL2_nonneg _ _ _ _ _) (linkGradL2_nonneg _ _ _ _ _)
    nlinarith [sq_nonneg ((∫ U, Afun U * Bfun U ∂μ) - linkGradL2 N β Λ j f * linkGradL2 N β Λ i f)]
  have hsq_bound : ∫ U, linkGamma N Λ j g U ∂μ ≤
      (linkGradL2 N β Λ j f + (κ / ρ₁) * linkGradL2 N β Λ i f) ^ 2 := by
    have hpt_sq : ∀ U, linkGamma N Λ j g U ≤ (Afun U + (κ / ρ₁) * Bfun U) ^ 2 := fun U => by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hpt_grad U) 2
      rwa [Real.sq_sqrt (linkGamma_nonneg N Λ j g U)] at h
    have hexp : (fun U => (Afun U + (κ / ρ₁) * Bfun U) ^ 2) =
        fun U => ((Afun U) ^ 2 + (2 * (κ / ρ₁)) * (Afun U * Bfun U)) +
          (κ / ρ₁) ^ 2 * (Bfun U) ^ 2 := funext fun U => by ring
    have h1 : Integrable (fun U => (Afun U) ^ 2) μ := integrable_of_continuous_prod (hA_cont.pow 2)
    have h2 : Integrable (fun U => (2 * (κ / ρ₁)) * (Afun U * Bfun U)) μ :=
      (integrable_of_continuous_prod (hA_cont.mul hB_cont)).const_mul _
    have h3 : Integrable (fun U => (κ / ρ₁) ^ 2 * (Bfun U) ^ 2) μ :=
      (integrable_of_continuous_prod (hB_cont.pow 2)).const_mul _
    have h12 : Integrable (fun U => (Afun U) ^ 2 + (2 * (κ / ρ₁)) * (Afun U * Bfun U)) μ := h1.add h2
    calc ∫ U, linkGamma N Λ j g U ∂μ
        ≤ ∫ U, (Afun U + (κ / ρ₁) * Bfun U) ^ 2 ∂μ :=
          integral_mono (integrable_of_continuous_prod (continuous_linkGamma j hg_C1))
            (integrable_of_continuous_prod ((hA_cont.add (continuous_const.mul hB_cont)).pow 2))
            hpt_sq
      _ = (∫ U, (Afun U) ^ 2 ∂μ) + (2 * (κ / ρ₁)) * (∫ U, Afun U * Bfun U ∂μ) +
            (κ / ρ₁) ^ 2 * (∫ U, (Bfun U) ^ 2 ∂μ) := by
          rw [hexp, integral_add h12 h3, integral_add h1 h2,
            integral_const_mul, integral_const_mul]
      _ ≤ (linkGradL2 N β Λ j f) ^ 2 + (2 * (κ / ρ₁)) * (linkGradL2 N β Λ j f * linkGradL2 N β Λ i f) +
            (κ / ρ₁) ^ 2 * (linkGradL2 N β Λ i f) ^ 2 := by
          rw [hA2_int, hB2_int]
          have h2nn : 0 ≤ 2 * (κ / ρ₁) := by positivity
          nlinarith
      _ = (linkGradL2 N β Λ j f + (κ / ρ₁) * linkGradL2 N β Λ i f) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (linkGradL2_nonneg _ _ _ _ _)
      (mul_nonneg (div_nonneg hκ_nn hρ₁.le) (linkGradL2_nonneg _ _ _ _ _)), hsq_bound⟩

/-! ## 5. Zero-Loss Otto–Reznikoff Tensorization via Ostrowski–Reich Sweeps -/

/-- Prefix of a Gauss–Seidel sweep through the first `k` links under an enumeration `e : Fin M ≃ Λ.boxLinks`. -/
def sweepPrefix {N M : ℕ} (β : ℝ) (Λ : SymmetricBox) (e : Fin M ≃ Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) : ℕ → (FiniteBoxConfig N Λ → ℝ)
  | 0 => f
  | k + 1 =>
      if hk : k < M then
        fun U => Real.sqrt (singleLinkKernel β Λ (e ⟨k, hk⟩)
          (fun V => (sweepPrefix β Λ e f k V) ^ 2) U)
      else sweepPrefix β Λ e f k

/-- One complete Gauss–Seidel sweep `sweep(f) = sweepPrefix f M`. -/
def fullSweep {N M : ℕ} (β : ℝ) (Λ : SymmetricBox) (e : Fin M ≃ Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) : FiniteBoxConfig N Λ → ℝ :=
  sweepPrefix β Λ e f M

/-- Single-sweep entropy dissipation and Ostrowski–Reich gradient envelope contraction. -/
lemma fullSweep_entropy_and_grad {N M : ℕ} {Λ : SymmetricBox} {β ρ₁ : ℝ}
    (hβ : 0 ≤ β) (hρ₁ : 0 < ρ₁) (e : Fin M ≃ Λ.boxLinks)
    (hcond : HasUniformSingleLinkCondLSI N β Λ ρ₁)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : IsBoxC1 N Λ f) (hf_pos : ∀ U, 0 < f U) :
    let C : Matrix (Fin M) (Fin M) ℝ :=
      Matrix.of fun a b => crossHessianBound N β (e a).1 (e b).1 / ρ₁
    let x : Fin M → ℝ := fun a => linkGradL2 N β Λ (e a) f
    let z : Fin M → ℝ := strictLowerInv (strictlyLower C) *ᵥ x
    let P : Matrix (Fin M) (Fin M) ℝ := strictlyUpper C * strictLowerInv (strictlyLower C)
    let g := fullSweep β Λ e f
    (∀ U, 0 < g U) ∧ IsBoxC1 N Λ g ∧
    (∀ a : Fin M, linkGradL2 N β Λ (e a) g ≤ (P *ᵥ x) a) ∧
    boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (f U) ^ 2) -
      boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (g U) ^ 2) ≤
      (2 / ρ₁) * ∑ a : Fin M, (z a) ^ 2 := by
  intro C x z P g
  have hC_nn : ∀ a b, 0 ≤ C a b := fun a b =>
    div_nonneg (crossHessianBound_nonneg N hβ _ _) hρ₁.le
  have hC_symm : ∀ a b, C a b = C b a := fun a b => by
    simp only [C, Matrix.of_apply, crossHessianBound_symm]
  let μ := boxWilsonMeasure N β Λ
  -- Inductive invariant for `k ≤ M`.
  have hpref : ∀ k : ℕ, k ≤ M →
      let fk := sweepPrefix β Λ e f k
      (∀ U, 0 < fk U) ∧ IsBoxC1 N Λ fk ∧
      (∀ a : Fin M, linkGradL2 N β Λ (e a) fk ≤ gaussSeidelPrefix C x k a) ∧
      boxEntropy N Λ μ (fun U => (f U) ^ 2) - boxEntropy N Λ μ (fun U => (fk U) ^ 2) ≤
        (2 / ρ₁) * ∑ a : Fin M, if (a : ℕ) < k then (z a) ^ 2 else 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨hf_pos, hf, fun a => le_rfl, ?_⟩
        simp [sweepPrefix]
    | succ k ih =>
        intro hk
        have hk_lt : k < M := by omega
        obtain ⟨hfk_pos, hfk_C1, hfk_grad, hfk_ent⟩ := ih (by omega)
        let k' : Fin M := ⟨k, hk_lt⟩
        have hstep := singleLinkKernel_sqrt_step hβ hρ₁ (e k') (hcond (e k')) hfk_C1 hfk_pos
        have hfk1_eq : sweepPrefix β Λ e f (k + 1) =
            fun U => Real.sqrt (singleLinkKernel β Λ (e k') (fun V => (sweepPrefix β Λ e f k V) ^ 2) U) := by
          simp [sweepPrefix, hk_lt, k']
        rw [hfk1_eq]
        refine ⟨hstep.1, hstep.2.1, ?_, ?_⟩
        · -- Coordinate-wise gradient upper envelope.
          intro a
          change linkGradL2 N β Λ (e a) _ ≤
            (if h : k < M then gaussSeidelStep C ⟨k, h⟩ (gaussSeidelPrefix C x k)
              else gaussSeidelPrefix C x k) a
          simp only [hk_lt, ↓reduceDIte, gaussSeidelStep]
          by_cases hak : a = k'
          · subst hak
            simp only [k', ↓reduceIte]
            exact hstep.2.2.1.le
          · have hne_k : a ≠ ⟨k, hk_lt⟩ := hak
            simp only [hne_k, ↓reduceIte]
            have hne : e a ≠ e k' := fun h => hak (e.injective h)
            have hgr := hstep.2.2.2 (e a) hne
            have hCa : crossHessianBound N β (e k').1 (e a).1 / ρ₁ = C a k' := by
              rw [hC_symm a k']; rfl
            rw [hCa] at hgr
            exact hgr.trans (add_le_add (hfk_grad a)
              (mul_le_mul_of_nonneg_left (hfk_grad k') (hC_nn a k')))
        · -- Entropy drop at link `e k'`.
          have hsq : (fun U => (Real.sqrt (singleLinkKernel β Λ (e k')
              (fun V => (sweepPrefix β Λ e f k V) ^ 2) U)) ^ 2) =
              singleLinkKernel β Λ (e k') (fun V => (sweepPrefix β Λ e f k V) ^ 2) := by
            funext U
            have hpos : 0 < singleLinkKernel β Λ (e k') (fun V => (sweepPrefix β Λ e f k V) ^ 2) U := by
              have hs := hstep.1 U
              dsimp only at hs
              by_contra hle
              push Not at hle
              rw [Real.sqrt_eq_zero_of_nonpos hle] at hs
              exact lt_irrefl 0 hs
            exact Real.sq_sqrt hpos.le
          rw [hsq]
          have hdecomp := boxEntropy_eq_singleLinkCond_add_kernel N β Λ (e k')
            (h := fun V => (sweepPrefix β Λ e f k V) ^ 2) (hfk_C1.1.pow 2)
          have hcond_le :
              ∫ U, sunMeasureEntropy N (singleLinkCondMeasure N β Λ (e k') U)
                  (fun u => (sweepPrefix β Λ e f k (Function.update U (e k') u)) ^ 2) ∂μ ≤
                (2 / ρ₁) * (linkGradL2 N β Λ (e k') (sweepPrefix β Λ e f k)) ^ 2 := by
            have hpt : ∀ U, sunMeasureEntropy N (singleLinkCondMeasure N β Λ (e k') U)
                  (fun u => (sweepPrefix β Λ e f k (Function.update U (e k') u)) ^ 2) ≤
                (2 / ρ₁) * singleLinkKernel β Λ (e k') (linkGamma N Λ (e k') (sweepPrefix β Λ e f k)) U := by
              intro U
              have hlsi := hcond (e k') U (fun u => sweepPrefix β Λ e f k (Function.update U (e k') u))
                (isSUNC1_slice (e k') hfk_C1 U)
              refine hlsi.trans_eq ?_
              congr 1
              simp_rw [sunGammaIntrinsic_slice]
              exact integral_singleLinkCondMeasure_eq_kernel N β Λ (e k') U _
            have hEnt_cont : Continuous (fun U : FiniteBoxConfig N Λ =>
                sunMeasureEntropy N (singleLinkCondMeasure N β Λ (e k') U)
                  (fun u => (sweepPrefix β Λ e f k (Function.update U (e k') u)) ^ 2)) := by
              have heq : (fun U => sunMeasureEntropy N (singleLinkCondMeasure N β Λ (e k') U)
                    (fun u => (sweepPrefix β Λ e f k (Function.update U (e k') u)) ^ 2)) =
                  fun U => singleLinkKernel β Λ (e k') (fun V => (sweepPrefix β Λ e f k V) ^ 2 *
                      Real.log ((sweepPrefix β Λ e f k V) ^ 2)) U -
                    singleLinkKernel β Λ (e k') (fun V => (sweepPrefix β Λ e f k V) ^ 2) U *
                      Real.log (singleLinkKernel β Λ (e k') (fun V => (sweepPrefix β Λ e f k V) ^ 2) U) := by
                funext U; unfold sunMeasureEntropy
                rw [integral_singleLinkCondMeasure_eq_kernel N β Λ (e k') U
                    (fun V => (sweepPrefix β Λ e f k V) ^ 2 * Real.log ((sweepPrefix β Λ e f k V) ^ 2)),
                  integral_singleLinkCondMeasure_eq_kernel N β Λ (e k') U
                    (fun V => (sweepPrefix β Λ e f k V) ^ 2)]
              rw [heq]
              exact (continuous_singleLinkKernel β Λ (e k')
                (Real.continuous_mul_log.comp (hfk_C1.1.pow 2))).sub
                (Real.continuous_mul_log.comp (continuous_singleLinkKernel β Λ (e k') (hfk_C1.1.pow 2)))
            calc ∫ U, sunMeasureEntropy N (singleLinkCondMeasure N β Λ (e k') U)
                    (fun u => (sweepPrefix β Λ e f k (Function.update U (e k') u)) ^ 2) ∂μ
                ≤ ∫ U, (2 / ρ₁) * singleLinkKernel β Λ (e k')
                    (linkGamma N Λ (e k') (sweepPrefix β Λ e f k)) U ∂μ :=
                  integral_mono (integrable_of_continuous_prod hEnt_cont)
                    (integrable_of_continuous_prod
                      (continuous_const.mul (continuous_singleLinkKernel β Λ (e k')
                        (continuous_linkGamma (e k') hfk_C1))))
                    hpt
              _ = (2 / ρ₁) * ∫ U, singleLinkKernel β Λ (e k')
                    (linkGamma N Λ (e k') (sweepPrefix β Λ e f k)) U ∂μ := integral_const_mul _ _
              _ = (2 / ρ₁) * (linkGradL2 N β Λ (e k') (sweepPrefix β Λ e f k)) ^ 2 := by
                  rw [integral_boxWilsonMeasure_singleLinkKernel N β Λ (e k')
                    (continuous_linkGamma (e k') hfk_C1), sq_linkGradL2]
          have hzk : linkGradL2 N β Λ (e k') (sweepPrefix β Λ e f k) ≤ z k' := by
            have h1 := hfk_grad k'
            rwa [gaussSeidelPrefix_diag_eq C x k'] at h1
          have hzk_sq : (linkGradL2 N β Λ (e k') (sweepPrefix β Λ e f k)) ^ 2 ≤ (z k') ^ 2 :=
            pow_le_pow_left₀ (linkGradL2_nonneg _ _ _ _ _) hzk 2
          have hsum_step :
              (∑ a : Fin M, if (a : ℕ) < k then (z a) ^ 2 else 0) + (z k') ^ 2 =
                ∑ a : Fin M, if (a : ℕ) < k + 1 then (z a) ^ 2 else 0 := by
            have hadd : (z k') ^ 2 = ∑ a : Fin M, if a = k' then (z a) ^ 2 else 0 := by simp
            rw [hadd, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hak : a = k'
            · subst hak; simp [k']
            · have hane : (a : ℕ) ≠ k := fun h => hak (Fin.ext h)
              have hiff : (a : ℕ) < k ↔ (a : ℕ) < k + 1 := by omega
              simp [hak, hiff]
          have hdrop : boxEntropy N Λ μ (fun U => (sweepPrefix β Λ e f k U) ^ 2) -
              boxEntropy N Λ μ (singleLinkKernel β Λ (e k') (fun V => (sweepPrefix β Λ e f k V) ^ 2)) ≤
              (2 / ρ₁) * (z k') ^ 2 := by
            have hle := hcond_le.trans (mul_le_mul_of_nonneg_left hzk_sq (by positivity))
            linarith [hdecomp]
          rw [← hsum_step, mul_add]
          linarith [hfk_ent, hdrop]
  obtain ⟨hg_pos, hg_C1, hg_grad, hg_ent⟩ := hpref M le_rfl
  refine ⟨hg_pos, hg_C1, ?_, ?_⟩
  · intro a
    have h := hg_grad a
    rwa [gaussSeidelPrefix_end_eq C x] at h
  · refine hg_ent.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun a _ => by simp [a.2]

/-- Normalized cross-Hessian coupling matrix `C_{ab} = κ_{e(a), e(b)} / ρ₁`. -/
def couplingMatrix (N : ℕ) {M : ℕ} (β ρ₁ : ℝ) (Λ : SymmetricBox) (e : Fin M ≃ Λ.boxLinks) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b => crossHessianBound N β (e a).1 (e b).1 / ρ₁

/-- Vector of link-wise `L²(μ)` gradient norms indexed by `Fin M`. -/
def gradVec {N M : ℕ} (β : ℝ) (Λ : SymmetricBox) (e : Fin M ≃ Λ.boxLinks)
    (g : FiniteBoxConfig N Λ → ℝ) : Fin M → ℝ :=
  fun a => linkGradL2 N β Λ (e a) g

/-- Iterated full Gauss–Seidel sweep `f^{(n)} = fullSweep^[n] f`. -/
def iteratedSweep {N M : ℕ} (β : ℝ) (Λ : SymmetricBox) (e : Fin M ≃ Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) : ℕ → (FiniteBoxConfig N Λ → ℝ)
  | 0 => f
  | n + 1 => fullSweep β Λ e (iteratedSweep β Λ e f n)

lemma quadForm_nonneg_of_nonneg {M : ℕ} {Ainv : Matrix (Fin M) (Fin M) ℝ}
    (hAinv_nn : ∀ a b, 0 ≤ Ainv a b) {x : Fin M → ℝ} (hx_nn : ∀ a, 0 ≤ x a) :
    0 ≤ dotVec x (Ainv *ᵥ x) :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg (hx_nn a) (Finset.sum_nonneg (s := Finset.univ) fun b _ => mul_nonneg (hAinv_nn a b) (hx_nn b))

lemma quadForm_mono_of_nonneg {M : ℕ} {Ainv : Matrix (Fin M) (Fin M) ℝ}
    (hAinv_nn : ∀ a b, 0 ≤ Ainv a b) {x y : Fin M → ℝ}
    (hx_nn : ∀ a, 0 ≤ x a) (hle : ∀ a, x a ≤ y a) :
    dotVec x (Ainv *ᵥ x) ≤ dotVec y (Ainv *ᵥ y) := by
  unfold dotVec
  refine Finset.sum_le_sum fun a _ => ?_
  have hy_nn : 0 ≤ y a := (hx_nn a).trans (hle a)
  have hrow_le : (Ainv *ᵥ x) a ≤ (Ainv *ᵥ y) a :=
    Finset.sum_le_sum (s := Finset.univ) fun b _ => mul_le_mul_of_nonneg_left (hle b) (hAinv_nn a b)
  have hrow_nn : 0 ≤ (Ainv *ᵥ x) a :=
    Finset.sum_nonneg (s := Finset.univ) fun b _ => mul_nonneg (hAinv_nn a b) (hx_nn b)
  exact mul_le_mul (hle a) hrow_le hrow_nn hy_nn

/-- Telescoping Ostrowski–Reich energy & entropy inequality across `n` full Glauber sweeps. -/
lemma iteratedSweep_energy_telescope {N M : ℕ} {Λ : SymmetricBox} {β ρ₁ γ : ℝ}
    (hβ : 0 ≤ β) (hρ₁ : 0 < ρ₁) (hγ_nn : 0 ≤ γ) (hγ_lt : γ < 1)
    (e : Fin M ≃ Λ.boxLinks) (hcond : HasUniformSingleLinkCondLSI N β Λ ρ₁)
    (hC_row : ∀ a : Fin M, ∑ b : Fin M, couplingMatrix N β ρ₁ Λ e a b ≤ γ)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : IsBoxC1 N Λ f) (hf_pos : ∀ U, 0 < f U) :
    ∀ n : ℕ,
      let C := couplingMatrix N β ρ₁ Λ e
      let Ainv := neumannInv C
      let invSubL := strictLowerInv (strictlyLower C)
      let fn := iteratedSweep β Λ e f
      (∀ U, 0 < fn n U) ∧ IsBoxC1 N Λ (fn n) ∧
      boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (f U) ^ 2) -
        boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (fn n U) ^ 2) ≤
        (2 / ρ₁) * (dotVec (gradVec β Λ e f) (Ainv *ᵥ gradVec β Λ e f) -
          dotVec (gradVec β Λ e (fn n)) (Ainv *ᵥ gradVec β Λ e (fn n))) ∧
      ∑ r ∈ Finset.range n, ∑ a : Fin M, ((invSubL *ᵥ gradVec β Λ e (fn r)) a) ^ 2 ≤
        dotVec (gradVec β Λ e f) (Ainv *ᵥ gradVec β Λ e f) -
          dotVec (gradVec β Λ e (fn n)) (Ainv *ᵥ gradVec β Λ e (fn n)) := by
  have hC_symm : (couplingMatrix N β ρ₁ Λ e)ᵀ = couplingMatrix N β ρ₁ Λ e := by
    ext a b; simp [couplingMatrix, crossHessianBound_symm]
  have hC_diag : ∀ a, couplingMatrix N β ρ₁ Λ e a a = 0 := fun a => by
    simp [couplingMatrix, crossHessianBound_self]
  have hC_nn : ∀ a b, 0 ≤ couplingMatrix N β ρ₁ Λ e a b := fun a b =>
    div_nonneg (crossHessianBound_nonneg N hβ _ _) hρ₁.le
  have hAinv_nn : ∀ a b, 0 ≤ neumannInv (couplingMatrix N β ρ₁ Λ e) a b :=
    neumannInv_nonneg hC_nn
  intro n
  induction n with
  | zero =>
      refine ⟨hf_pos, hf, ?_, ?_⟩
      · simp [iteratedSweep]
      · simp [iteratedSweep]
  | succ n ih =>
      obtain ⟨hfn_pos, hfn_C1, hfn_ent, hfn_sum⟩ := ih
      obtain ⟨hnext_pos, hnext_C1, hnext_grad, hnext_ent⟩ :=
        fullSweep_entropy_and_grad hβ hρ₁ e hcond hfn_C1 hfn_pos
      have hQ_mono :
          dotVec (gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))
            (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f (n + 1))) ≤
          dotVec ((strictlyUpper (couplingMatrix N β ρ₁ Λ e) *
              strictLowerInv (strictlyLower (couplingMatrix N β ρ₁ Λ e))) *ᵥ
              gradVec β Λ e (iteratedSweep β Λ e f n))
            (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ
              ((strictlyUpper (couplingMatrix N β ρ₁ Λ e) *
                strictLowerInv (strictlyLower (couplingMatrix N β ρ₁ Λ e))) *ᵥ
                gradVec β Λ e (iteratedSweep β Λ e f n))) :=
        quadForm_mono_of_nonneg hAinv_nn (fun a => linkGradL2_nonneg _ _ _ _ _) hnext_grad
      have hOR := ostrowski_reich_quadratic hC_symm hC_diag hγ_nn hγ_lt hC_nn hC_row
        (gradVec β Λ e (iteratedSweep β Λ e f n))
      have hz_le :
          ∑ a : Fin M, ((strictLowerInv (strictlyLower (couplingMatrix N β ρ₁ Λ e)) *ᵥ
              gradVec β Λ e (iteratedSweep β Λ e f n)) a) ^ 2 ≤
          dotVec (gradVec β Λ e (iteratedSweep β Λ e f n))
            (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f n)) -
          dotVec (gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))
            (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f (n + 1))) := by
        rw [← hOR]
        exact sub_le_sub_left hQ_mono _
      refine ⟨hnext_pos, hnext_C1, ?_, ?_⟩
      · have hstep_ent :
            boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (iteratedSweep β Λ e f n U) ^ 2) -
            boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (iteratedSweep β Λ e f (n + 1) U) ^ 2) ≤
            (2 / ρ₁) * (dotVec (gradVec β Λ e (iteratedSweep β Λ e f n))
              (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f n)) -
              dotVec (gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))
              (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))) :=
          hnext_ent.trans (mul_le_mul_of_nonneg_left hz_le (by positivity))
        calc boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (f U) ^ 2) -
              boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (iteratedSweep β Λ e f (n + 1) U) ^ 2)
            = (boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (f U) ^ 2) -
                boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (iteratedSweep β Λ e f n U) ^ 2)) +
              (boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (iteratedSweep β Λ e f n U) ^ 2) -
                boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (iteratedSweep β Λ e f (n + 1) U) ^ 2)) :=
              (sub_add_sub_cancel _ _ _).symm
          _ ≤ (2 / ρ₁) * (dotVec (gradVec β Λ e f)
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e f) -
                dotVec (gradVec β Λ e (iteratedSweep β Λ e f n))
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f n))) +
              (2 / ρ₁) * (dotVec (gradVec β Λ e (iteratedSweep β Λ e f n))
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f n)) -
                dotVec (gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))) :=
              add_le_add hfn_ent hstep_ent
          _ = (2 / ρ₁) * (dotVec (gradVec β Λ e f)
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e f) -
                dotVec (gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))) := by
              rw [← mul_add, sub_add_sub_cancel]
      · rw [Finset.sum_range_succ]
        calc (∑ r ∈ Finset.range n, ∑ a : Fin M,
                ((strictLowerInv (strictlyLower (couplingMatrix N β ρ₁ Λ e)) *ᵥ
                  gradVec β Λ e (iteratedSweep β Λ e f r)) a) ^ 2) +
              ∑ a : Fin M,
                ((strictLowerInv (strictlyLower (couplingMatrix N β ρ₁ Λ e)) *ᵥ
                  gradVec β Λ e (iteratedSweep β Λ e f n)) a) ^ 2
            ≤ (dotVec (gradVec β Λ e f)
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e f) -
                dotVec (gradVec β Λ e (iteratedSweep β Λ e f n))
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f n))) +
              (dotVec (gradVec β Λ e (iteratedSweep β Λ e f n))
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f n)) -
                dotVec (gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))) :=
              add_le_add hfn_sum hz_le
          _ = dotVec (gradVec β Λ e f)
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e f) -
              dotVec (gradVec β Λ e (iteratedSweep β Λ e f (n + 1)))
                (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f (n + 1))) :=
              sub_add_sub_cancel _ _ _

/-- **Zero-Loss Otto–Reznikoff LSI Tensorization for Strictly Positive `IsBoxC1` Observables**:
    if `HasUniformSingleLinkCondLSI N β Λ ρ₁` holds with `9 β / N < ρ₁`, then
    `boxEntropy N Λ (boxWilsonMeasure N β Λ) (f²) ≤ (2 / (ρ₁ - 9 β / N)) ∫ boxGamma f dμ`
    — ZERO product-box PDEs! -/
theorem otto_reznikoff_wilson_boxLSI_pos {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {β ρ₁ : ℝ} (hβ : 0 ≤ β) (hρ₁_gt : 9 * β / (N : ℝ) < ρ₁)
    (hcond : HasUniformSingleLinkCondLSI N β Λ ρ₁)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : IsBoxC1 N Λ f) (hf_pos : ∀ U, 0 < f U) :
    boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (f U) ^ 2) ≤
      (2 / (ρ₁ - 9 * β / (N : ℝ))) *
        ∫ U, boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_lt (by positivity) hρ₁_gt
  set γ : ℝ := (9 * β / (N : ℝ)) / ρ₁
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_lt : γ < 1 := (div_lt_one hρ₁_pos).mpr hρ₁_gt
  set M : ℕ := Fintype.card Λ.boxLinks
  let e : Fin M ≃ Λ.boxLinks := (Fintype.equivFin Λ.boxLinks).symm
  have hC_symm : (couplingMatrix N β ρ₁ Λ e)ᵀ = couplingMatrix N β ρ₁ Λ e := by
    ext a b; simp [couplingMatrix, crossHessianBound_symm]
  have hC_nn : ∀ a b, 0 ≤ couplingMatrix N β ρ₁ Λ e a b := fun a b =>
    div_nonneg (crossHessianBound_nonneg N hβ _ _) hρ₁_pos.le
  have hC_row : ∀ a, ∑ b : Fin M, couplingMatrix N β ρ₁ Λ e a b ≤ γ := fun a => by
    simp only [couplingMatrix, Matrix.of_apply, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hρ₁_pos.le
    rw [Fintype.sum_equiv e _ (fun j => crossHessianBound N β (e a).1 j.1) (fun _ => rfl)]
    exact sum_crossHessianBound_le hβ Λ (e a)
  have hAinv_nn : ∀ a b, 0 ≤ neumannInv (couplingMatrix N β ρ₁ Λ e) a b :=
    neumannInv_nonneg hC_nn
  have hfn_props := iteratedSweep_energy_telescope hβ hρ₁_pos hγ_nn hγ_lt e hcond hC_row hf hf_pos
  -- Finite-box Holley–Stroock LSI constant `ρ_HS > 0` for tail elimination.
  obtain ⟨ρ_HS, hρHS_pos, hHS_boxLSI⟩ := finiteBox_lsi_of_condLSI (by omega) Λ hβ hρ₁_pos hcond
  -- Schur upper bound `(2 / ρ₁) * Q0 ≤ (2 / (ρ₁ - 9 β / N)) ∫ boxGamma f dμ`.
  set Q0 : ℝ := dotVec (gradVec β Λ e f)
    (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e f)
  have hQ0_nn : 0 ≤ Q0 :=
    quadForm_nonneg_of_nonneg hAinv_nn fun a => linkGradL2_nonneg _ _ _ _ _
  have hQ0_le : Q0 ≤ (1 - γ)⁻¹ * ∫ U, boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ) := by
    have hschur := dotVec_neumannInv_le hC_symm hγ_nn hγ_lt hC_nn hC_row (gradVec β Λ e f)
    have hsum_eq : ∑ a : Fin M, (gradVec β Λ e f a) ^ 2 =
        ∫ U, boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ) := by
      rw [← sum_sq_linkGradL2 N β Λ hf]
      exact Fintype.sum_equiv e (fun a => (gradVec β Λ e f a) ^ 2)
        (fun l => (linkGradL2 N β Λ l f) ^ 2) (fun _ => rfl)
    rwa [hsum_eq] at hschur
  have hconst_eq : (2 / ρ₁) * (1 - γ)⁻¹ = 2 / (ρ₁ - 9 * β / (N : ℝ)) := by
    have hdiff_ne : ρ₁ - 9 * β / (N : ℝ) ≠ 0 := (sub_pos.mpr hρ₁_gt).ne'
    dsimp only [γ]
    field_simp [hρ₁_pos.ne', hdiff_ne]
  have hmain_Q0 : (2 / ρ₁) * Q0 ≤
      (2 / (ρ₁ - 9 * β / (N : ℝ))) * ∫ U, boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ) := by
    calc (2 / ρ₁) * Q0
        ≤ (2 / ρ₁) * ((1 - γ)⁻¹ * ∫ U, boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ)) :=
          mul_le_mul_of_nonneg_left hQ0_le (by positivity)
      _ = ((2 / ρ₁) * (1 - γ)⁻¹) * ∫ U, boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ) := by ring
      _ = (2 / (ρ₁ - 9 * β / (N : ℝ))) * ∫ U, boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ) := by
          rw [hconst_eq]
  -- Pigeonhole tail elimination: for every `δ > 0`, pick `R ≥ 1` with `8 Q0 / (ρ_HS * R) ≤ δ`.
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨R, hR_gt⟩ := exists_nat_gt (8 * Q0 / (ρ_HS * δ) + 1)
  have hR_ge1 : 1 ≤ R := by
    have hdiv_nn : 0 ≤ 8 * Q0 / (ρ_HS * δ) := by positivity
    have hpos1 : (1 : ℝ) < (R : ℝ) := by linarith only [hdiv_nn, hR_gt]
    exact_mod_cast hpos1.le
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  obtain ⟨_, _, _, hsum_R⟩ := hfn_props R
  have hQR_nn : 0 ≤ dotVec (gradVec β Λ e (iteratedSweep β Λ e f R))
      (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f R)) :=
    quadForm_nonneg_of_nonneg hAinv_nn fun a => linkGradL2_nonneg _ _ _ _ _
  have hsum_le_Q0 :
      ∑ r ∈ Finset.range R, ∑ a : Fin M,
        ((strictLowerInv (strictlyLower (couplingMatrix N β ρ₁ Λ e)) *ᵥ
          gradVec β Λ e (iteratedSweep β Λ e f r)) a) ^ 2 ≤ Q0 :=
    hsum_R.trans (sub_le_self Q0 hQR_nn)
  -- Pick `n < R` with `‖z^{(n)}‖₂² ≤ Q0 / R`.
  have hex_n : ∃ n ∈ Finset.range R,
      ∑ a : Fin M, ((strictLowerInv (strictlyLower (couplingMatrix N β ρ₁ Λ e)) *ᵥ
        gradVec β Λ e (iteratedSweep β Λ e f n)) a) ^ 2 ≤ Q0 / (R : ℝ) := by
    by_contra hall
    push Not at hall
    have hstrict := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
    have hcancel : (R : ℝ) * (Q0 / (R : ℝ)) = Q0 := mul_div_cancel₀ Q0 hR_pos.ne'
    linarith
  obtain ⟨n, _, hn_le⟩ := hex_n
  obtain ⟨_, hfn_C1, hfn_ent, _⟩ := hfn_props n
  have hQn_nn : 0 ≤ dotVec (gradVec β Λ e (iteratedSweep β Λ e f n))
      (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f n)) :=
    quadForm_nonneg_of_nonneg hAinv_nn fun a => linkGradL2_nonneg _ _ _ _ _
  -- Bound `∫ boxGamma (fn n) dμ = ‖(I - L) z^{(n)}‖₂² ≤ 4 ‖z^{(n)}‖₂² ≤ 4 Q0 / R`.
  have hxn_eq : gradVec β Λ e (iteratedSweep β Λ e f n) =
      (1 - strictlyLower (couplingMatrix N β ρ₁ Λ e)) *ᵥ
        (strictLowerInv (strictlyLower (couplingMatrix N β ρ₁ Λ e)) *ᵥ
          gradVec β Λ e (iteratedSweep β Λ e f n)) := by
    rw [Matrix.mulVec_mulVec, one_sub_mul_strictLowerInv, Matrix.one_mulVec]
  have hgam_n : ∫ U, boxGamma N Λ (iteratedSweep β Λ e f n) U ∂(boxWilsonMeasure N β Λ) ≤
      4 * (Q0 / (R : ℝ)) := by
    have hsum_gam : ∫ U, boxGamma N Λ (iteratedSweep β Λ e f n) U ∂(boxWilsonMeasure N β Λ) =
        ∑ a : Fin M, (gradVec β Λ e (iteratedSweep β Λ e f n) a) ^ 2 := by
      rw [← sum_sq_linkGradL2 N β Λ hfn_C1]
      exact (Fintype.sum_equiv e (fun a => (gradVec β Λ e (iteratedSweep β Λ e f n) a) ^ 2)
        (fun l => (linkGradL2 N β Λ l (iteratedSweep β Λ e f n)) ^ 2) (fun _ => rfl)).symm
    rw [hsum_gam, hxn_eq]
    exact (norm_sq_one_sub_L_mulVec_le hC_symm hγ_nn hγ_lt hC_nn hC_row _).trans
      (mul_le_mul_of_nonneg_left hn_le (by norm_num))
  -- Apply finite-box Holley–Stroock LSI to `fn n`.
  have htail : boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (iteratedSweep β Λ e f n U) ^ 2) ≤ δ := by
    have hhs := hHS_boxLSI (iteratedSweep β Λ e f n) hfn_C1
    have h8 : (2 / ρ_HS) * (4 * (Q0 / (R : ℝ))) ≤ δ := by
      have h1 : 8 * Q0 / (ρ_HS * δ) < (R : ℝ) := by linarith only [hR_gt]
      have h2 := (div_lt_iff₀ (mul_pos hρHS_pos hδ)).mp h1
      have hrew : (2 / ρ_HS) * (4 * (Q0 / (R : ℝ))) = (8 * Q0) / (ρ_HS * (R : ℝ)) := by
        field_simp [hρHS_pos.ne', hR_pos.ne']; ring
      rw [hrew, div_le_iff₀ (mul_pos hρHS_pos hR_pos)]
      rw [show δ * (ρ_HS * (R : ℝ)) = (R : ℝ) * (ρ_HS * δ) by ring]
      exact h2.le
    exact hhs.trans ((mul_le_mul_of_nonneg_left hgam_n (by positivity)).trans h8)
  have hQ_drop : (2 / ρ₁) * (Q0 - dotVec (gradVec β Λ e (iteratedSweep β Λ e f n))
      (neumannInv (couplingMatrix N β ρ₁ Λ e) *ᵥ gradVec β Λ e (iteratedSweep β Λ e f n))) ≤
      (2 / ρ₁) * Q0 :=
    mul_le_mul_of_nonneg_left (sub_le_self Q0 hQn_nn) (by positivity)
  have hdrop_tot : boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (f U) ^ 2) -
      boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (iteratedSweep β Λ e f n U) ^ 2) ≤
      (2 / (ρ₁ - 9 * β / (N : ℝ))) * ∫ U, boxGamma N Λ f U ∂(boxWilsonMeasure N β Λ) :=
    hfn_ent.trans (hQ_drop.trans hmain_Q0)
  have hsplit := sub_add_cancel
    (boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (f U) ^ 2))
    (boxEntropy N Λ (boxWilsonMeasure N β Λ) (fun U => (iteratedSweep β Λ e f n U) ^ 2))
  rw [← hsplit]
  exact add_le_add hdrop_tot htail

/-- **Zero-Loss Otto–Reznikoff LSI Tensorization for ALL `IsBoxC1` Observables (Zero Product-Box PDEs)**:
    for every `N ≥ 2`, `Λ : SymmetricBox`, `0 ≤ β`, and `ρ₁ > 9 β / N`, if every single-link
    conditional measure satisfies LSI(`ρ₁`), then `boxWilsonMeasure N β Λ` satisfies
    `SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) (ρ₁ - 9 β / N)`. -/
theorem otto_reznikoff_wilson_boxLSI {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {β ρ₁ : ℝ} (hβ : 0 ≤ β) (hρ₁_gt : 9 * β / (N : ℝ) < ρ₁)
    (hcond : HasUniformSingleLinkCondLSI N β Λ ρ₁) :
    SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) (ρ₁ - 9 * β / (N : ℝ)) := by
  intro g hg
  let μ := boxWilsonMeasure N β Λ
  have hρ_eff_pos : 0 < ρ₁ - 9 * β / (N : ℝ) := sub_pos.mpr hρ₁_gt
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      boxEntropy N Λ μ (fun U => (g U) ^ 2 + ε ^ 2) ≤
        (2 / (ρ₁ - 9 * β / (N : ℝ))) * ∫ U, boxGamma N Λ g U ∂μ := by
    intro ε hε
    obtain ⟨hgε_C1, hgε_gam⟩ := isProdC1_sqrt_sq_add_sq hg hε
    have hpos_ε : ∀ U, 0 < Real.sqrt ((g U) ^ 2 + ε ^ 2) :=
      fun U => Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
    have hlsi := otto_reznikoff_wilson_boxLSI_pos hN Λ hβ hρ₁_gt hcond hgε_C1 hpos_ε
    have hsq : (fun U => (Real.sqrt ((g U) ^ 2 + ε ^ 2)) ^ 2) = fun U => (g U) ^ 2 + ε ^ 2 :=
      funext fun U => Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hsq] at hlsi
    refine hlsi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact integral_mono
      (integrable_of_continuous_prod (μ := μ)
        (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => (hgε_C1.2 l a).1.pow 2))
      (integrable_of_continuous_prod (μ := μ)
        (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => (hg.2 l a).1.pow 2))
      hgε_gam
  exact le_of_tendsto (prodEntropy_tendsto_add_sq μ hg.1)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => hε_bound ε hε)

/-- **Tier-1 Instant Upgrade**: any single-link `SU(N)` Haar LSI `SatisfiesSingleLinkLSI N ρ₀`
    with `9 β / N < ρ₀ * exp(-12 β)` yields volume-uniform 4D Wilson LSI with constant
    `ρ₀ * exp(-12 β) - 9 β / N`. -/
theorem otto_reznikoff_wilson_boxLSI_of_haar {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {β ρ₀ : ℝ} (hβ : 0 ≤ β) (hρ₀_gt : 9 * β / (N : ℝ) < ρ₀ * Real.exp (-12 * β))
    (h1 : SatisfiesSingleLinkLSI N ρ₀) :
    HasUniformSingleLinkCondLSI N β Λ (ρ₀ * Real.exp (-12 * β)) ∧
    SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) (ρ₀ * Real.exp (-12 * β) - 9 * β / (N : ℝ)) := by
  have hρ₀_pos : 0 < ρ₀ := by
    have hpos : 0 < ρ₀ * Real.exp (-12 * β) := lt_of_le_of_lt (by positivity) hρ₀_gt
    exact pos_of_mul_pos_left hpos (Real.exp_pos _).le
  have hcond := hasUniformSingleLinkCondLSI_of_haar (by omega) Λ hβ hρ₀_pos h1
  exact ⟨hcond, otto_reznikoff_wilson_boxLSI hN Λ hβ hρ₀_gt hcond⟩

/-! ## 6. Canonical Gap Statement and Master Proof (`YM-W810`) -/

/-- **Gap YM-W810 (`Stmt_OstrowskiReichOttoReznikoffTensorLSI`)**:
    1. **Exact Ostrowski–Reich Gauss–Seidel Matrix Identity**:
       for every `M : ℕ`, symmetric nonnegative zero-diagonal `C : Matrix (Fin M) (Fin M) ℝ`
       with row sums `≤ γ < 1`, proves exact Neumann inverse `A⁻¹ ≥ 0`, exact finite-sum lower
       inverse `(I - L)⁻¹`, exact bilinear & quadratic Ostrowski–Reich identities
       `⟨x, A⁻¹ y⟩ - ⟨P x, A⁻¹ P y⟩ = ⟨(I - L)⁻¹ x, (I - L)⁻¹ y⟩`, and Schur upper bound
       `⟨x, A⁻¹ x⟩ ≤ (1 - γ)⁻¹ ‖x‖₂²`;
    2. **Exact 4D Cross-Hessian Bound & Row Sum `≤ 9 β / N`**:
       proves `Γ_{SU(N)}(D_{j, X_j} H_i) ≤ (β / (2 N))² · 1_{j ∈ linkNeighbors i}` for every
       unit `X_j ∈ su(N)` and `∑_{j ∈ E_Λ} κ_{ij} ≤ 9 β / N`;
    3. **Zero-Loss Otto–Reznikoff LSI Tensorization (Zero Product-Box PDEs)**:
       whenever `HasUniformSingleLinkCondLSI N β Λ ρ₁` holds with `9 β / N < ρ₁`, proves
       `SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) (ρ₁ - 9 β / N)` together with volume-uniform
       Poincaré gap and Herbst MGF / two-sided Chernoff tail concentration for all `IsBoxC1`
       observables;
    4. **Single-Link Holley–Stroock Instant Upgrade**:
       whenever `SatisfiesSingleLinkLSI N ρ₀` holds with `9 β / N < ρ₀ * exp(-12 β)`, upgrades
       directly to `HasUniformSingleLinkCondLSI N β Λ (ρ₀ * exp(-12 β))` and volume-uniform
       `SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) (ρ₀ * exp(-12 β) - 9 β / N)`. -/
def Stmt_OstrowskiReichOttoReznikoffTensorLSI : Prop :=
  (∀ (M : ℕ) (C : Matrix (Fin M) (Fin M) ℝ) (γ : ℝ),
    Cᵀ = C → (∀ i, C i i = 0) → (∀ i j, 0 ≤ C i j) → 0 ≤ γ → γ < 1 →
    (∀ i, ∑ j : Fin M, C i j ≤ γ) →
    let L := strictlyLower C
    let U := strictlyUpper C
    let Ainv := neumannInv C
    let invSubL := strictLowerInv L
    let P := U * invSubL
    ((1 - C) * Ainv = 1 ∧ Ainv * (1 - C) = 1 ∧ (∀ i j, 0 ≤ Ainv i j)) ∧
    ((1 - L) * invSubL = 1 ∧ invSubL * (1 - L) = 1) ∧
    (∀ x y : Fin M → ℝ,
      dotVec x (Ainv *ᵥ y) - dotVec (P *ᵥ x) (Ainv *ᵥ (P *ᵥ y)) =
        dotVec (invSubL *ᵥ x) (invSubL *ᵥ y)) ∧
    (∀ x : Fin M → ℝ,
      dotVec x (Ainv *ᵥ x) - dotVec (P *ᵥ x) (Ainv *ᵥ (P *ᵥ x)) =
        ∑ i : Fin M, ((invSubL *ᵥ x) i) ^ 2) ∧
    (∀ x : Fin M → ℝ, dotVec x (Ainv *ᵥ x) ≤ (1 - γ)⁻¹ * ∑ i : Fin M, (x i) ^ 2)) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β →
    ∀ (i : Λ.boxLinks),
      (∑ j : Λ.boxLinks, crossHessianBound N β i.1 j.1 ≤ 9 * β / (N : ℝ)) ∧
      (∀ (j : Λ.boxLinks), i ≠ j → ∀ (U : FiniteBoxConfig N Λ) (c : GellMannIndex N → ℝ),
        (∑ b : GellMannIndex N, (c b) ^ 2 = 1) →
        ∀ u : SUN N,
          sunGammaIntrinsic N
            (fun v => ∑ b : GellMannIndex N, c b *
              WilsonHessianBakryEmery.boxLeftDerivAmb j b (singleLinkHamiltonianAmb β Λ i)
                (WilsonHessianBakryEmery.boxMatrixVal (Function.update U i v))) u ≤
            (crossHessianBound N β i.1 j.1) ^ 2)) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β ρ₁ : ℝ), 0 ≤ β → 9 * β / (N : ℝ) < ρ₁ →
    HasUniformSingleLinkCondLSI N β Λ ρ₁ →
    let ρ_eff : ℝ := ρ₁ - 9 * β / (N : ℝ)
    SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) ρ_eff ∧
    (∀ F : FiniteBoxConfig N Λ → ℝ, IsBoxC1 N Λ F →
      boxWilsonVar N β Λ F ≤
        ρ_eff⁻¹ * ∫ U, boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ)) ∧
    (∀ (L : ℝ), 0 < L → ∀ (F : FiniteBoxConfig N Λ → ℝ), IsBoxC1 N Λ F →
      (∀ U, boxGamma N Λ F U ≤ L ^ 2) →
      (∀ lam : ℝ,
        ∫ U, Real.exp (lam * (F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)))
          ∂(boxWilsonMeasure N β Λ) ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ_eff))) ∧
      (∀ r : ℝ, 0 ≤ r →
        (boxWilsonMeasure N β Λ).real
          {U : FiniteBoxConfig N Λ | r ≤ |F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)|} ≤
          2 * Real.exp (-(ρ_eff * r ^ 2) / (2 * L ^ 2))))) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β ρ₀ : ℝ), 0 ≤ β →
    9 * β / (N : ℝ) < ρ₀ * Real.exp (-12 * β) →
    SatisfiesSingleLinkLSI N ρ₀ →
    HasUniformSingleLinkCondLSI N β Λ (ρ₀ * Real.exp (-12 * β)) ∧
    SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) (ρ₀ * Real.exp (-12 * β) - 9 * β / (N : ℝ)))

theorem ostrowski_reich_otto_reznikoff_tensor_lsi :
    Stmt_OstrowskiReichOttoReznikoffTensorLSI := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M C γ hsymm hdiag hnn hγ_nn hγ_lt hrow
    exact ⟨⟨one_sub_mul_neumannInv hγ_nn hγ_lt hnn hrow,
        neumannInv_mul_one_sub hsymm hγ_nn hγ_lt hnn hrow,
        neumannInv_nonneg hnn⟩,
      ⟨one_sub_mul_strictLowerInv C, strictLowerInv_mul_one_sub C⟩,
      fun x y => ostrowski_reich_bilinear hsymm hdiag hγ_nn hγ_lt hnn hrow x y,
      fun x => ostrowski_reich_quadratic hsymm hdiag hγ_nn hγ_lt hnn hrow x,
      fun x => dotVec_neumannInv_le hsymm hγ_nn hγ_lt hnn hrow x⟩
  · intro N hN Λ β hβ i
    refine ⟨sum_crossHessianBound_le hβ Λ i, fun j hne U c hc u =>
      (sunGammaIntrinsic_crossDeriv_singleLinkHamiltonian_le β hβ Λ U hne c hc).2 u⟩
  · intro N hN Λ β ρ₁ hβ hρ₁_gt hcond
    have hLSI := otto_reznikoff_wilson_boxLSI hN Λ hβ hρ₁_gt hcond
    have hρ_eff_pos : 0 < ρ₁ - 9 * β / (N : ℝ) := sub_pos.mpr hρ₁_gt
    exact ⟨hLSI,
      fun F hF => poincare_of_satisfiesBoxLSI (boxWilsonMeasure N β Λ) hρ_eff_pos hLSI hF,
      fun L hL F hF hLip =>
        ⟨fun lam => (wilson_herbst_mgf Λ β hρ_eff_pos hL.le hLSI hF hLip lam).1,
         fun r hr => wilson_herbst_tail_two_sided Λ β hρ_eff_pos hL hr hLSI hF hLip⟩⟩
  · intro N hN Λ β ρ₀ hβ hρ₀_gt h1
    exact otto_reznikoff_wilson_boxLSI_of_haar hN Λ hβ hρ₀_gt h1

end YangMillsMassGap.Research.OstrowskiReichOttoReznikoffLSI
