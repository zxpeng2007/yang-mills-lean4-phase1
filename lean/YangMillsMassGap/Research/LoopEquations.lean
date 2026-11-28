import YangMillsMassGap.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Research Module: Lie Algebra `su(N)`, Exact `SU(2)` Pauli Fierz Completeness, and Quadratic Casimirs

Algebraic engine for the lattice Makeenko–Migdal / Chatterjee Schwinger–Dyson
loop equations in 4D `SU(N)` lattice gauge theory:

1. **Lie algebra `su(N)`**: anti-Hermitian (`X† = -X`), traceless (`Tr(X) = 0`) matrices,
   closed under the commutator Lie bracket `[X, Y] = X Y - Y X`.
2. **Explicit `su(2)` generators**: `T_a = -(i/2) σ_a` (`a = 1, 2, 3`), normalized to
   `Tr(T_a T_b) = -(1/2) δ_{ab}` and satisfying `[T₁, T₂] = T₃` (cyclically).
3. **Exact `su(2)` Fierz / Completeness Identity**:
   `∑_a (T_a)_{ij} (T_a)_{kl} = -(1/2) (δ_{il} δ_{jk} - (1/2) δ_{ij} δ_{kl})`,
   which yields the Makeenko–Migdal loop-splitting and loop-merging trace identities.
4. **Quadratic Casimir invariant**:
   `C_F(N) = (N² - 1) / (2 N)`, with exact `SU(2)` Casimir operator eigenvalue
   `T₁² + T₂² + T₃² = -(3/4) I = -C_F(2) I` and uniform lower bound `3/4 ≤ C_F(N)` for `N ≥ 2`.
-/

noncomputable section

open scoped BigOperators

namespace YangMillsMassGap.Research.LoopEquations

/-! ## 1. Lie Algebra `su(N)` and Explicit `su(2)` Generators -/

/-- Membership in the compact simple Lie algebra `su(N)`:
    anti-Hermitian (`star X = -X`, i.e. `X† = -X`) and traceless (`Tr(X) = 0`). -/
def IsInsuN {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  star X = -X ∧ Matrix.trace X = 0

/-- Anti-Hermitian `su(2)` generator `T₁ = -(i/2) σ₁`, normalized so `Tr(T₁²) = -1/2`. -/
def T₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I / 2; -Complex.I / 2, 0]

/-- Anti-Hermitian `su(2)` generator `T₂ = -(i/2) σ₂`, normalized so `Tr(T₂²) = -1/2`. -/
def T₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1 / 2; 1 / 2, 0]

/-- Anti-Hermitian `su(2)` generator `T₃ = -(i/2) σ₃`, normalized so `Tr(T₃²) = -1/2`. -/
def T₃ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I / 2, 0; 0, Complex.I / 2]

/-- Fundamental quadratic Casimir invariant `C_F(N) = (N² - 1) / (2 N)` for `SU(N)`. -/
def quadraticCasimir (N : ℕ) : ℝ :=
  ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))

/-! ## 2. Canonical Gap Specifications (`YM-L01`, `YM-L02`) -/

/-- **Gap YM-L01**: Lie bracket closure of `su(N)` and the exact `SU(2)` Pauli Fierz
    completeness identity powering Makeenko–Migdal loop splitting. -/
def Stmt_suNClosureAndFierz : Prop :=
  (∀ (N : ℕ) (X Y : Matrix (Fin N) (Fin N) ℂ),
    IsInsuN X → IsInsuN Y → IsInsuN (X * Y - Y * X)) ∧
  (∀ (i j k l : Fin 2),
    T₁ i j * T₁ k l + T₂ i j * T₂ k l + T₃ i j * T₃ k l =
      -(1 / 2 : ℂ) *
        ((if i = l ∧ j = k then (1 : ℂ) else 0) -
          (1 / 2 : ℂ) * (if i = j ∧ k = l then (1 : ℂ) else 0)))

/-- **Gap YM-L02**: Exact `SU(2)` quadratic Casimir operator identity
    `T₁² + T₂² + T₃² = -(3/4) I` (matching `C_F(2) = 3/4`) and uniform positivity
    `0 < C_F(N)` with `3/4 ≤ C_F(N)` for all `N ≥ 2`. -/
def Stmt_CasimirEigenvalueAndPositivity : Prop :=
  (T₁ * T₁ + T₂ * T₂ + T₃ * T₃ =
      (-(3 / 4 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    quadraticCasimir 2 = 3 / 4) ∧
  (∀ (N : ℕ), 2 ≤ N → 0 < quadraticCasimir N ∧ (3 / 4 : ℝ) ≤ quadraticCasimir N)

/-! ## 3. Structural Verification of the `su(2)` Basis & Makeenko–Migdal Identities -/

lemma T₁_mem_su2 : IsInsuN T₁ := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T₁, Matrix.star_apply] <;> ring
  · simp [T₁, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

lemma T₂_mem_su2 : IsInsuN T₂ := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T₂, Matrix.star_apply] <;> ring
  · simp [T₂, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

lemma T₃_mem_su2 : IsInsuN T₃ := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T₃, Matrix.star_apply] <;> ring
  · simp [T₃, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    ring

/-- Cyclic `su(2)` Lie bracket `[T₁, T₂] = T₃`. -/
lemma comm_T₁_T₂ : T₁ * T₂ - T₂ * T₁ = T₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T₁, T₂, T₃] <;> ring

/-- Cyclic `su(2)` Lie bracket `[T₂, T₃] = T₁`. -/
lemma comm_T₂_T₃ : T₂ * T₃ - T₃ * T₂ = T₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T₁, T₂, T₃] <;> ring

/-- Cyclic `su(2)` Lie bracket `[T₃, T₁] = T₂`. -/
lemma comm_T₃_T₁ : T₃ * T₁ - T₁ * T₃ = T₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T₁, T₂, T₃] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Killing-form normalization `Tr(T₁²) = -1/2`, `Tr(T₂²) = -1/2`, `Tr(T₃²) = -1/2`
    and pairwise orthogonality `Tr(T_a T_b) = 0` for `a ≠ b`. -/
lemma su2_trace_orthonormality :
    Matrix.trace (T₁ * T₁) = -(1 / 2 : ℂ) ∧
    Matrix.trace (T₂ * T₂) = -(1 / 2 : ℂ) ∧
    Matrix.trace (T₃ * T₃) = -(1 / 2 : ℂ) ∧
    Matrix.trace (T₁ * T₂) = 0 ∧
    Matrix.trace (T₂ * T₃) = 0 ∧
    Matrix.trace (T₃ * T₁) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [T₁, T₂, T₃, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Makeenko–Migdal single-loop splitting trace identity for `SU(2)`:
    `∑_a Tr(T_a A T_a B) = -(1/2) (Tr(A) Tr(B) - (1/2) Tr(A B))`. -/
theorem su2_makeenko_migdal_split (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (T₁ * A * T₁ * B) +
      Matrix.trace (T₂ * A * T₂ * B) +
      Matrix.trace (T₃ * A * T₃ * B) =
    -(1 / 2 : ℂ) * (Matrix.trace A * Matrix.trace B - (1 / 2 : ℂ) * Matrix.trace (A * B)) := by
  simp only [T₁, T₂, T₃, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val']
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Makeenko–Migdal two-loop merging trace identity for `SU(2)`:
    `∑_a Tr(T_a A) Tr(T_a B) = -(1/2) (Tr(A B) - (1/2) Tr(A) Tr(B))`. -/
theorem su2_makeenko_migdal_merge (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (T₁ * A) * Matrix.trace (T₁ * B) +
      Matrix.trace (T₂ * A) * Matrix.trace (T₂ * B) +
      Matrix.trace (T₃ * A) * Matrix.trace (T₃ * B) =
    -(1 / 2 : ℂ) * (Matrix.trace (A * B) - (1 / 2 : ℂ) * (Matrix.trace A * Matrix.trace B)) := by
  simp only [T₁, T₂, T₃, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val']
  ring_nf
  simp only [Complex.I_sq]
  ring

end YangMillsMassGap.Research.LoopEquations
