import YangMillsMassGap.Defs
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.AbelianObstruction
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.SUNMultiLinkMM
import YangMillsMassGap.Research.BalabanSmallField
import YangMillsMassGap.Research.LatticeSchwingerDyson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# YangMillsMassGap.Research.NonAbelianSelfInteraction

Exact non-Abelian plaquette self-interaction, adjoint Casimir, Killing form,
Milnor Ricci curvature, and one-loop beta-function separation between `SU(N)`
(`N ≥ 2`) and compact `U(1)` (`YM-W611`, implementing Targets 2 & 3 of `P06.md`).

1. **Killing Form, Milnor Ricci Curvature, Adjoint Casimir & Beta Separation**:
   - Using the generalized Gell-Mann basis `ChatterjeeRecursion.gellMann N`,
     the quadratic Casimir `ChatterjeeRecursion.gellMann_casimir`, and the
     Fierz sandwich `SUNMultiLinkMM.gellMann_sandwich`, we prove for all `N ≥ 2`
     and `X, Y ∈ su(N)`:
     * `adCasimir X = -N • X` (`C_A(SU(N)) = N`),
     * `killingForm X Y = 2 N Tr(X Y)`,
     * `milnorRicci X Y = (N / 2) * frobMetric X Y`, with `0 < frobMetric X X ≤ milnorRicci X X`
       for nonzero `X ∈ su(N)`,
     * `betaCoeff0Alg N = Defs.betaCoeff0 N ≥ 11 / (12 π²)`.
   - For `u(1)` (`N = 1`, `X† = -X`), the Lie bracket, adjoint Casimir, Killing
     form (both on `GellMannIndex 1` and on the unit `u(1)` basis vector `i • 1`),
     Milnor Ricci form, and `betaCoeff0Alg 0` all vanish identically, explicitly
     contrasting with `Defs.betaCoeff0 1 ≠ 0`.

2. **Exact Non-Abelian Plaquette Self-Interaction vs `U(1)` Abelian Collapse**:
   - For `U(1)`, all `1 × 1` matrices commute, so
     `exp(X₁) exp(X₂) exp(-X₃) exp(-X₄) = exp(X₁ + X₂ - X₃ - X₄)`:
     Abelian flatness (`F_lin = 0`) forces `s_p = 0`, and `s_p(-X) = s_p(X)` is
     strictly even (zero cubic 3-gluon self-interaction).
   - For every `N ≥ 2`, embedding an explicit `su(2)` triple `(A, B, C)` inside
     `su(N)` and proving the closed-form matrix exponential
     `exp(t • M) = (1 - P) + cos(t) P + sin(t) M`, we obtain exact non-Abelian
     4-gluon and 3-gluon plaquette densities:
     * Abelian-flat (`F_lin = 0`) quartic 4-gluon self-interaction:
       `expDens (t • A) (t • B) (t • A) (t • B) = (4 / N) sin⁴(t)`;
     * Cubic 3-gluon sign asymmetry:
       `expDens (t • A) (t • B) (t • C) 0 = (2 / N)(1 - cos³(t) - sin³(t))`,
       `expDens (-(t • A)) (-(t • B)) (-(t • C)) 0 - expDens (t • A) (t • B) (t • C) 0 = (4 / N) sin³(t)`.
   - Both families are realized directly by concrete 4D lattice gauge
     configurations under `Defs.wilsonPlaquetteDensity` and
     `AbelianObstruction.u1PlaquetteDensity` on every `p : Plaquette`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap YangMillsMassGap.Research.LoopEquations
  YangMillsMassGap.Research.ChatterjeeRecursion
  YangMillsMassGap.Research.SUNMultiLinkMM
  YangMillsMassGap.Research.AbelianObstruction

namespace YangMillsMassGap.Research.NonAbelianSelfInteraction

/-! ## 1. Lie-Algebraic Operators, Adjoint Casimir, Killing Form & Milnor Ricci -/

/-- Matrix Lie bracket `[A, B] = A B - B A`. -/
def lieBracket {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  A * B - B * A

/-- Adjoint quadratic Casimir operator `∑_a [T_a, [T_a, X]]` on `M_N(ℂ)`. -/
def adCasimir {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ a : GellMannIndex N,
    lieBracket (gellMann N a) (lieBracket (gellMann N a) X)

/-- Killing form `B(X, Y) = ∑_a (-2) Tr(T_a [X, [Y, T_a]])` in the `-2 Tr`-orthonormal
    generalized Gell-Mann basis of `su(N)`. -/
def killingForm {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∑ a : GellMannIndex N,
    (-2 : ℂ) * Matrix.trace
      (gellMann N a * lieBracket X (lieBracket Y (gellMann N a)))

/-- Bi-invariant Frobenius metric `g(X, Y) = -Re Tr(X Y)` on anti-Hermitian matrices. -/
def frobMetric {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  -(Matrix.trace (X * Y)).re

/-- Milnor bi-invariant Ricci curvature form `Ric(X, Y) = -(1/4) Re B(X, Y)`. -/
def milnorRicci {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  -(1 / 4 : ℝ) * (killingForm X Y).re

/-- Lie-algebraic one-loop beta coefficient `b₀^{alg}(C_A) = 11 C_A / (24 π²)`. -/
def betaCoeff0Alg (CA : ℝ) : ℝ :=
  (11 * CA) / (24 * Real.pi ^ 2)

/-- Unit anti-Hermitian generator `i • 1` of the 1D Lie algebra `u(1)`. -/
def u1Gen : Matrix (Fin 1) (Fin 1) ℂ :=
  Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)

lemma lieBracket_double_expand {N : ℕ} (T X : Matrix (Fin N) (Fin N) ℂ) :
    lieBracket T (lieBracket T X) =
      (T * T) * X - (2 : ℂ) • (T * X * T) + X * (T * T) := by
  unfold lieBracket
  ext i j
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact `su(N)` adjoint Casimir eigenvalue: `∑_a [T_a, [T_a, X]] = -N • X`. -/
theorem adCasimir_suN {N : ℕ} (hN : 1 ≤ N) (X : Matrix (Fin N) (Fin N) ℂ) (hX : IsInsuN X) :
    adCasimir X = -((N : ℂ)) • X := by
  unfold adCasimir
  simp_rw [lieBracket_double_expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.smul_sum, gellMann_casimir hN, gellMann_sandwich X, hX.2]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, zero_smul, zero_sub,
    smul_eq_mul]
  unfold LoopEquations.quadraticCasimir
  push_cast
  field_simp [hN0]
  ring

lemma trace_killing_term {N : ℕ} (T X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (T * lieBracket X (lieBracket Y T)) =
      Matrix.trace ((T * T) * (X * Y + Y * X)) - (2 : ℂ) * Matrix.trace ((T * X * T) * Y) := by
  have hexp : T * lieBracket X (lieBracket Y T) =
      (T * X * Y * T + T * T * Y * X) - (T * X * T * Y + T * Y * T * X) := by
    unfold lieBracket
    ext i j
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.add_apply,
      Matrix.sub_apply]
    ring
  rw [hexp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add]
  have h1 : Matrix.trace (T * X * Y * T) = Matrix.trace ((T * T) * (X * Y)) := by
    rw [Matrix.trace_mul_comm (T * X * Y) T]
    simp only [Matrix.mul_assoc]
  have h2 : Matrix.trace (T * T * Y * X) = Matrix.trace ((T * T) * (Y * X)) := by
    simp only [Matrix.mul_assoc]
  have h3 : Matrix.trace (T * Y * T * X) = Matrix.trace ((T * X * T) * Y) := by
    calc Matrix.trace (T * Y * T * X)
        = Matrix.trace ((T * Y) * (T * X)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((T * X) * (T * Y)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((T * X * T) * Y) := by simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, Matrix.mul_add, Matrix.trace_add]
  ring

/-- Exact `su(N)` Killing form identity: `B(X, Y) = 2 N Tr(X Y)`. -/
theorem killingForm_suN {N : ℕ} (hN : 1 ≤ N) (X Y : Matrix (Fin N) (Fin N) ℂ) (hX : IsInsuN X) :
    killingForm X Y = (2 * (N : ℂ)) * Matrix.trace (X * Y) := by
  unfold killingForm
  simp_rw [trace_killing_term]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Matrix.trace_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.sum_mul,
    gellMann_casimir hN, gellMann_sandwich X, hX.2]
  simp only [Matrix.smul_mul, Matrix.one_mul, zero_smul, zero_sub, Matrix.neg_mul,
    Matrix.trace_smul, Matrix.trace_neg, Matrix.trace_add, smul_eq_mul]
  rw [Matrix.trace_mul_comm Y X]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold LoopEquations.quadraticCasimir
  push_cast
  field_simp [hN0]
  ring

/-- Exact Milnor Ricci identity on `su(N)`: `Ric(X, Y) = (N / 2) g(X, Y)`. -/
theorem milnorRicci_suN {N : ℕ} (hN : 1 ≤ N) (X Y : Matrix (Fin N) (Fin N) ℂ) (hX : IsInsuN X) :
    milnorRicci X Y = ((N : ℝ) / 2) * frobMetric X Y := by
  unfold milnorRicci frobMetric
  rw [killingForm_suN hN X Y hX]
  have hcast : (2 * (N : ℂ)) = (((2 * (N : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul]
  ring

/-- On anti-Hermitian matrices, `frobMetric X X = ‖X‖_F²`. -/
theorem frobMetric_self_eq_frobNormSq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hstar : star X = -X) :
    frobMetric X X = BalabanSmallField.frobNormSq X := by
  rw [BalabanSmallField.frobNormSq_eq_re_trace_mul_star, hstar, Matrix.mul_neg,
    Matrix.trace_neg, Complex.neg_re]
  rfl

/-- Strict positivity of `frobMetric X X` on nonzero anti-Hermitian matrices. -/
theorem frobMetric_self_pos {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hstar : star X = -X) (hne : X ≠ 0) :
    0 < frobMetric X X := by
  rw [frobMetric_self_eq_frobNormSq X hstar]
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin N, X i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext i j
    exact h i j
  have hpos : 0 < ‖X i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hij)
  have hrow : ‖X i j‖ ^ 2 ≤ ∑ c : Fin N, ‖X i c‖ ^ 2 :=
    Finset.single_le_sum (f := fun c : Fin N => ‖X i c‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hall : (∑ c : Fin N, ‖X i c‖ ^ 2) ≤ BalabanSmallField.frobNormSq X :=
    Finset.single_le_sum (f := fun r : Fin N => ∑ c : Fin N, ‖X r c‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

/-- Uniform lower bound `g(X, X) ≤ Ric(X, X)` for all `N ≥ 2` and `X ∈ su(N)`. -/
theorem frobMetric_le_milnorRicci {N : ℕ} (hN : 2 ≤ N) (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : IsInsuN X) :
    frobMetric X X ≤ milnorRicci X X := by
  rw [milnorRicci_suN (by omega) X X hX]
  have hnn : 0 ≤ frobMetric X X := by
    rw [frobMetric_self_eq_frobNormSq X hX.1]
    exact BalabanSmallField.frobNormSq_nonneg X
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

theorem betaCoeff0Alg_eq_betaCoeff0 (N : ℕ) :
    betaCoeff0Alg (N : ℝ) = betaCoeff0 N := rfl

theorem betaCoeff0Alg_ge_of_ge_two {N : ℕ} (hN : 2 ≤ N) :
    11 / (12 * Real.pi ^ 2) ≤ betaCoeff0Alg (N : ℝ) := by
  unfold betaCoeff0Alg
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem betaCoeff0Alg_zero : betaCoeff0Alg 0 = 0 := by
  simp [betaCoeff0Alg]

theorem betaCoeff0_one_ne_zero : betaCoeff0 1 ≠ 0 := by
  unfold betaCoeff0
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ne_of_gt (by positivity)

lemma lieBracket_fin_one (X Y : Matrix (Fin 1) (Fin 1) ℂ) : lieBracket X Y = 0 :=
  su1_abelian X Y

lemma adCasimir_fin_one (X : Matrix (Fin 1) (Fin 1) ℂ) : adCasimir X = 0 := by
  unfold adCasimir
  exact Finset.sum_eq_zero fun a _ => by simp [lieBracket_fin_one]

lemma killingForm_fin_one (X Y : Matrix (Fin 1) (Fin 1) ℂ) : killingForm X Y = 0 := by
  unfold killingForm
  exact Finset.sum_eq_zero fun a _ => by simp [lieBracket_fin_one]

lemma milnorRicci_fin_one (X Y : Matrix (Fin 1) (Fin 1) ℂ) : milnorRicci X Y = 0 := by
  simp [milnorRicci, killingForm_fin_one]

lemma u1Gen_antiHermitian : star u1Gen = -u1Gen := by
  ext i j
  fin_cases i; fin_cases j
  simp [u1Gen, Matrix.star_apply]

lemma frobMetric_u1Gen : frobMetric u1Gen u1Gen = 1 := by
  unfold frobMetric u1Gen
  simp

lemma u1Gen_killing_trace_zero (X Y : Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix.trace (u1Gen * lieBracket X (lieBracket Y u1Gen)) = 0 := by
  simp [lieBracket_fin_one]

/-! ## 2. Exact Four-Link Exponential Plaquette & `U(1)` Abelian Collapse -/

/-- Four-link exponential plaquette holonomy `exp(X₁) exp(X₂) exp(-X₃) exp(-X₄)`. -/
def expPlaq {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp X₁ * NormedSpace.exp X₂ * NormedSpace.exp (-X₃) * NormedSpace.exp (-X₄)

/-- Wilson plaquette density `1 - (1/N) Re Tr(exp(X₁) exp(X₂) exp(-X₃) exp(-X₄))`. -/
def expDens {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (expPlaq X₁ X₂ X₃ X₄)).re

lemma commute_fin_one (A B : Matrix (Fin 1) (Fin 1) ℂ) : Commute A B :=
  sub_eq_zero.mp (su1_abelian A B)

/-- Exact abelian factorization of the `1 × 1` exponential plaquette. -/
theorem expPlaq_fin_one (X₁ X₂ X₃ X₄ : Matrix (Fin 1) (Fin 1) ℂ) :
    expPlaq X₁ X₂ X₃ X₄ = NormedSpace.exp (X₁ + X₂ - X₃ - X₄) := by
  unfold expPlaq
  rw [← Matrix.exp_add_of_commute _ _ (commute_fin_one _ _)]
  rw [← Matrix.exp_add_of_commute _ _ (commute_fin_one _ _)]
  rw [← Matrix.exp_add_of_commute _ _ (commute_fin_one _ _)]
  congr 1

/-- In `U(1)`, Abelian flatness `X₁ + X₂ - X₃ - X₄ = 0` forces `expDens = 0`. -/
theorem expDens_fin_one_eq_zero_of_flat (X₁ X₂ X₃ X₄ : Matrix (Fin 1) (Fin 1) ℂ)
    (hflat : X₁ + X₂ - X₃ - X₄ = 0) :
    expDens X₁ X₂ X₃ X₄ = 0 := by
  unfold expDens
  rw [expPlaq_fin_one, hflat, NormedSpace.exp_zero, Matrix.trace_fin_one]
  simp

/-- In `U(1)`, the Wilson plaquette density is strictly even in `(X₁, X₂, X₃, X₄)`. -/
theorem expDens_fin_one_even (X₁ X₂ X₃ X₄ : Matrix (Fin 1) (Fin 1) ℂ)
    (h₁ : star X₁ = -X₁) (h₂ : star X₂ = -X₂) (h₃ : star X₃ = -X₃) (h₄ : star X₄ = -X₄) :
    expDens (-X₁) (-X₂) (-X₃) (-X₄) = expDens X₁ X₂ X₃ X₄ := by
  set F : Matrix (Fin 1) (Fin 1) ℂ := X₁ + X₂ - X₃ - X₄
  have hFneg : (-X₁) + (-X₂) - (-X₃) - (-X₄) = -F := by
    simp only [F]; abel
  have hFstar : Matrix.conjTranspose F = -F := by
    change star F = -F
    simp only [F, star_sub, star_add, h₁, h₂, h₃, h₄]
    abel
  unfold expDens
  rw [expPlaq_fin_one, expPlaq_fin_one, hFneg, ← hFstar, Matrix.exp_conjTranspose,
    Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-! ## 3. Closed-Form `SU(2) ↪ SU(N)` Exponential & Non-Abelian Self-Interaction -/

lemma real_smul_eq_coe_smul {N : ℕ} (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

/-- Closed-form matrix exponential on any `su(2)`-type block where `M P = M` and `M² = -P`:
    `exp(t • M) = (1 - P) + cos(t) • P + sin(t) • M`. -/
theorem exp_smul_of_sq_eq_neg_proj {N : ℕ} (P M : Matrix (Fin N) (Fin N) ℂ)
    (hMP : M * P = M) (hM2 : M * M = -P) (t : ℝ) :
    NormedSpace.exp (t • M) =
      (1 - P) + (Real.cos t : ℂ) • P + (Real.sin t : ℂ) • M := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  let R : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun s => (1 - P) + Real.cos s • P + Real.sin s • M
  let g : ℝ → Matrix (Fin N) (Fin N) ℂ :=
    fun s => NormedSpace.exp (s • (-M)) * R s
  have hR_deriv : ∀ s : ℝ, HasDerivAt R (M * R s) s := by
    intro s
    have h1 : HasDerivAt (fun _ : ℝ => (1 - P : Matrix (Fin N) (Fin N) ℂ)) 0 s :=
      hasDerivAt_const s (1 - P)
    have h2 : HasDerivAt (fun u : ℝ => Real.cos u • P) ((-Real.sin s) • P) s :=
      (Real.hasDerivAt_cos s).smul_const P
    have h3 : HasDerivAt (fun u : ℝ => Real.sin u • M) (Real.cos s • M) s :=
      (Real.hasDerivAt_sin s).smul_const M
    have hsum : HasDerivAt R ((0 + (-Real.sin s) • P) + Real.cos s • M) s :=
      (h1.add h2).add h3
    have hMR : (0 + (-Real.sin s) • P) + Real.cos s • M = M * R s := by
      simp only [R, zero_add, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hMP, sub_self,
        mul_smul_comm, hM2, smul_neg, neg_smul]
      abel
    rw [hMR] at hsum
    exact hsum
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have he : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (-M)))
        (NormedSpace.exp (s • (-M)) * (-M)) s :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (-M) s
    have hprod := he.mul (hR_deriv s)
    have hzero : NormedSpace.exp (s • (-M)) * (-M) * R s +
        NormedSpace.exp (s • (-M)) * (M * R s) = 0 := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
    rw [hzero] at hprod
    exact hprod
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 1 := by
    simp [g, R, Real.cos_zero, Real.sin_zero]
  have hgt : NormedSpace.exp (t • (-M)) * R t = 1 := hg_const.trans hg0
  have hcomm : Commute (t • M) (t • (-M)) := by
    rw [smul_neg]
    exact (Commute.refl (t • M)).neg_right
  have hinv : NormedSpace.exp (t • M) * NormedSpace.exp (t • (-M)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  have hEq : NormedSpace.exp (t • M) = R t := by
    calc NormedSpace.exp (t • M)
        = NormedSpace.exp (t • M) * 1 := (Matrix.mul_one _).symm
      _ = NormedSpace.exp (t • M) * (NormedSpace.exp (t • (-M)) * R t) := by rw [hgt]
      _ = (NormedSpace.exp (t • M) * NormedSpace.exp (t • (-M))) * R t :=
            (Matrix.mul_assoc _ _ _).symm
      _ = 1 * R t := by rw [hinv]
      _ = R t := Matrix.one_mul _
  rw [hEq]
  simp only [R, real_smul_eq_coe_smul]

/-- Rank-2 diagonal projector `E_{aa} + E_{bb}` onto the embedded 2D color block `{a, b}`. -/
def blockProj {N : ℕ} (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c => if r = a ∧ c = a then 1 else if r = b ∧ c = b then 1 else 0

/-- Diagonal `su(2)` Cartan generator `i (E_{aa} - E_{bb})` on the color block `{a, b}`. -/
def blockZ {N : ℕ} (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c =>
    if r = a ∧ c = a then Complex.I else if r = b ∧ c = b then -Complex.I else 0

lemma sum_eq_add_pair {N : ℕ} {a b : Fin N} (hab : a ≠ b) (f : Fin N → ℂ)
    (hf : ∀ k : Fin N, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : Fin N, f k = f a + f b :=
  Fintype.sum_eq_add a b hab fun k hk => hf k hk.1 hk.2

lemma blockZ_mem {N : ℕ} {a b : Fin N} (hab : a ≠ b) : IsInsuN (blockZ a b) := by
  constructor
  · ext r c
    simp only [blockZ, Matrix.star_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases h1 : c = a <;> by_cases h2 : r = a <;> by_cases h3 : c = b <;>
      by_cases h4 : r = b <;> simp_all
  · simp only [Matrix.trace, Matrix.diag]
    rw [sum_eq_add_pair hab _ (fun k hka hkb => by simp [blockZ, hka, hkb])]
    simp [blockZ, Ne.symm hab]

lemma trace_blockProj {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    Matrix.trace (blockProj a b) = 2 := by
  simp only [Matrix.trace, Matrix.diag]
  rw [sum_eq_add_pair hab _ (fun k hka hkb => by simp [blockProj, hka, hkb])]
  simp [blockProj, Ne.symm hab]
  ring

lemma blockZ_ne_zero {N : ℕ} {a b : Fin N} (_hab : a ≠ b) : blockZ a b ≠ 0 := by
  intro h
  have ha := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) h
  simp [blockZ] at ha

lemma blockProj_mul_self {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    blockProj a b * blockProj a b = blockProj a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [blockProj, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [blockProj]

lemma genX_mul_blockProj {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    genX a b * blockProj a b = genX a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [genX, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genX, blockProj]

lemma blockProj_mul_genX {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    blockProj a b * genX a b = genX a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [blockProj, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genX, blockProj]

lemma genY_mul_blockProj {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    genY a b * blockProj a b = genY a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [genY, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genY, blockProj]

lemma blockProj_mul_genY {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    blockProj a b * genY a b = genY a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [blockProj, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genY, blockProj]

lemma blockZ_mul_blockProj {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    blockZ a b * blockProj a b = blockZ a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [blockZ, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [blockZ, blockProj]

lemma blockProj_mul_blockZ {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    blockProj a b * blockZ a b = blockZ a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [blockProj, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [blockZ, blockProj]

lemma genX_mul_self {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    genX a b * genX a b = -blockProj a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [genX, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genX, blockProj]

lemma genY_mul_self {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    genY a b * genY a b = -blockProj a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [genY, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genY, blockProj]

lemma blockZ_mul_self {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    blockZ a b * blockZ a b = -blockProj a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [blockZ, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [blockZ, blockProj]

lemma genX_mul_genY {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    genX a b * genY a b = blockZ a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [genX, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genX, genY, blockZ]

lemma genY_mul_genX {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    genY a b * genX a b = -blockZ a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [genY, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genX, genY, blockZ]

lemma genX_mul_blockZ {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    genX a b * blockZ a b = -genY a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [genX, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genX, genY, blockZ]

lemma blockZ_mul_genX {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    blockZ a b * genX a b = genY a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [blockZ, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genX, genY, blockZ]

lemma genY_mul_blockZ {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    genY a b * blockZ a b = genX a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [genY, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genX, genY, blockZ]

lemma blockZ_mul_genY {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    blockZ a b * genY a b = -genX a b := by
  have hba : b ≠ a := Ne.symm hab
  ext r c
  rw [Matrix.mul_apply, sum_eq_add_pair hab _ (fun k hka hkb => by simp [blockZ, hka, hkb])]
  by_cases hr1 : r = a <;> by_cases hr2 : r = b <;> by_cases hc1 : c = a <;>
    by_cases hc2 : c = b <;> simp_all [genX, genY, blockZ]

lemma genX_genY_commutator {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    genX a b * genY a b - genY a b * genX a b = (2 : ℂ) • blockZ a b := by
  rw [genX_mul_genY hab, genY_mul_genX hab, sub_neg_eq_add, two_smul]

/-- Element of the embedded 5D algebra `ℂ (1 - P) ⊕ ℂ P ⊕ ℂ A ⊕ ℂ B ⊕ ℂ C`. -/
def su2Elem {N : ℕ} (a b : Fin N) (q p x y z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  q • (1 - blockProj a b) + p • blockProj a b +
    x • genX a b + y • genY a b + z • blockZ a b

/-- Exact quaternion-plus-orthogonal-complement multiplication law for `su2Elem`. -/
lemma su2Elem_mul {N : ℕ} {a b : Fin N} (hab : a ≠ b)
    (q₁ p₁ x₁ y₁ z₁ q₂ p₂ x₂ y₂ z₂ : ℂ) :
    su2Elem a b q₁ p₁ x₁ y₁ z₁ * su2Elem a b q₂ p₂ x₂ y₂ z₂ =
      su2Elem a b
        (q₁ * q₂)
        (p₁ * p₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂)
        (p₁ * x₂ + x₁ * p₂ + y₁ * z₂ - z₁ * y₂)
        (p₁ * y₂ + y₁ * p₂ + z₁ * x₂ - x₁ * z₂)
        (p₁ * z₂ + z₁ * p₂ + x₁ * y₂ - y₁ * x₂) := by
  set P := blockProj a b
  set Q := (1 : Matrix (Fin N) (Fin N) ℂ) - P
  set A := genX a b
  set B := genY a b
  set C := blockZ a b
  have hPP : P * P = P := blockProj_mul_self hab
  have hQQ : Q * Q = Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hPP, sub_self,
      sub_zero]
  have hQP : Q * P = 0 := by simp only [Q, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hPQ : P * Q = 0 := by simp only [Q, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hAP : A * P = A := genX_mul_blockProj hab
  have hPA : P * A = A := blockProj_mul_genX hab
  have hBP : B * P = B := genY_mul_blockProj hab
  have hPB : P * B = B := blockProj_mul_genY hab
  have hCP : C * P = C := blockZ_mul_blockProj hab
  have hPC : P * C = C := blockProj_mul_blockZ hab
  have hQA : Q * A = 0 := by simp only [Q, Matrix.sub_mul, Matrix.one_mul, hPA, sub_self]
  have hAQ : A * Q = 0 := by simp only [Q, Matrix.mul_sub, Matrix.mul_one, hAP, sub_self]
  have hQB : Q * B = 0 := by simp only [Q, Matrix.sub_mul, Matrix.one_mul, hPB, sub_self]
  have hBQ : B * Q = 0 := by simp only [Q, Matrix.mul_sub, Matrix.mul_one, hBP, sub_self]
  have hQC : Q * C = 0 := by simp only [Q, Matrix.sub_mul, Matrix.one_mul, hPC, sub_self]
  have hCQ : C * Q = 0 := by simp only [Q, Matrix.mul_sub, Matrix.mul_one, hCP, sub_self]
  have hAA : A * A = -P := genX_mul_self hab
  have hBB : B * B = -P := genY_mul_self hab
  have hCC : C * C = -P := blockZ_mul_self hab
  have hAB : A * B = C := genX_mul_genY hab
  have hBA : B * A = -C := genY_mul_genX hab
  have hAC : A * C = -B := genX_mul_blockZ hab
  have hCA : C * A = B := blockZ_mul_genX hab
  have hBC : B * C = A := genY_mul_blockZ hab
  have hCB : C * B = -A := blockZ_mul_genY hab
  change (q₁ • Q + p₁ • P + x₁ • A + y₁ • B + z₁ • C) *
      (q₂ • Q + p₂ • P + x₂ • A + y₂ • B + z₂ • C) =
    (q₁ * q₂) • Q + (p₁ * p₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) • P +
      (p₁ * x₂ + x₁ * p₂ + y₁ * z₂ - z₁ * y₂) • A +
      (p₁ * y₂ + y₁ * p₂ + z₁ * x₂ - x₁ * z₂) • B +
      (p₁ * z₂ + z₁ * p₂ + x₁ * y₂ - y₁ * x₂) • C
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_smul_comm,
    hQQ, hQP, hPQ, hPP, hQA, hAQ, hQB, hBQ, hQC, hCQ,
    hPA, hAP, hPB, hBP, hPC, hCP,
    hAA, hBB, hCC, hAB, hBA, hAC, hCA, hBC, hCB,
    smul_zero, smul_neg]
  ext r c
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

lemma trace_su2Elem {N : ℕ} {a b : Fin N} (hab : a ≠ b) (q p x y z : ℂ) :
    Matrix.trace (su2Elem a b q p x y z) = q * ((N : ℂ) - 2) + p * 2 := by
  unfold su2Elem
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, trace_blockProj hab, (genX_mem hab).2, (genY_mem hab).2,
    (blockZ_mem hab).2, smul_eq_mul]
  ring

lemma exp_smul_genX {N : ℕ} {a b : Fin N} (hab : a ≠ b) (t : ℝ) :
    NormedSpace.exp (t • genX a b) = su2Elem a b 1 (Real.cos t : ℂ) (Real.sin t : ℂ) 0 0 := by
  rw [exp_smul_of_sq_eq_neg_proj (blockProj a b) (genX a b)
    (genX_mul_blockProj hab) (genX_mul_self hab) t]
  simp [su2Elem]

lemma exp_smul_genY {N : ℕ} {a b : Fin N} (hab : a ≠ b) (t : ℝ) :
    NormedSpace.exp (t • genY a b) = su2Elem a b 1 (Real.cos t : ℂ) 0 (Real.sin t : ℂ) 0 := by
  rw [exp_smul_of_sq_eq_neg_proj (blockProj a b) (genY a b)
    (genY_mul_blockProj hab) (genY_mul_self hab) t]
  simp [su2Elem]

lemma exp_smul_blockZ {N : ℕ} {a b : Fin N} (hab : a ≠ b) (t : ℝ) :
    NormedSpace.exp (t • blockZ a b) = su2Elem a b 1 (Real.cos t : ℂ) 0 0 (Real.sin t : ℂ) := by
  rw [exp_smul_of_sq_eq_neg_proj (blockProj a b) (blockZ a b)
    (blockZ_mul_blockProj hab) (blockZ_mul_self hab) t]
  simp [su2Elem]

/-- Exact quartic 4-gluon self-interaction density on an Abelian-flat plaquette:
    `s_p(t A, t B, t A, t B) = (4 / N) sin⁴(t)`. -/
theorem expDens_quartic_exact {N : ℕ} (hN : 2 ≤ N) {a b : Fin N} (hab : a ≠ b) (t : ℝ) :
    expDens (t • genX a b) (t • genY a b) (t • genX a b) (t • genY a b) =
      (4 / (N : ℝ)) * (Real.sin t) ^ 4 := by
  unfold expDens expPlaq
  rw [← neg_smul, ← neg_smul, exp_smul_genX hab t, exp_smul_genY hab t,
    exp_smul_genX hab (-t), exp_smul_genY hab (-t)]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  rw [su2Elem_mul hab, su2Elem_mul hab, su2Elem_mul hab, trace_su2Elem hab]
  set c : ℝ := Real.cos t
  set s : ℝ := Real.sin t
  have hval : (1 * 1 * 1 * 1 * ((N : ℂ) - 2) +
      ((((c : ℂ) * c - s * 0 - 0 * s - 0 * 0) * c -
        ((c : ℂ) * 0 + s * c + 0 * 0 - 0 * s) * (-s) -
        ((c : ℂ) * s + 0 * c + 0 * 0 - s * 0) * 0 -
        ((c : ℂ) * 0 + 0 * c + s * s - 0 * 0) * 0) * c -
      (((c : ℂ) * c - s * 0 - 0 * s - 0 * 0) * (-s) +
        ((c : ℂ) * 0 + s * c + 0 * 0 - 0 * s) * c +
        ((c : ℂ) * s + 0 * c + 0 * 0 - s * 0) * 0 -
        ((c : ℂ) * 0 + 0 * c + s * s - 0 * 0) * 0) * 0 -
      (((c : ℂ) * c - s * 0 - 0 * s - 0 * 0) * 0 +
        ((c : ℂ) * s + 0 * c + 0 * 0 - s * 0) * c +
        ((c : ℂ) * 0 + 0 * c + s * s - 0 * 0) * (-s) -
        ((c : ℂ) * 0 + s * c + 0 * 0 - 0 * s) * 0) * (-s) -
      (((c : ℂ) * c - s * 0 - 0 * s - 0 * 0) * 0 +
        ((c : ℂ) * 0 + 0 * c + s * s - 0 * 0) * c +
        ((c : ℂ) * 0 + s * c + 0 * 0 - 0 * s) * 0 -
        ((c : ℂ) * s + 0 * c + 0 * 0 - s * 0) * (-s)) * 0) * 2) =
      (((N : ℝ) - 4 * s ^ 4 : ℝ) : ℂ) := by
    have hsc : c ^ 2 + s ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq t
      linarith
    have hsq : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hsc]; norm_num
    have hreal : (N : ℝ) - 2 + 2 * (c ^ 4 + 2 * c ^ 2 * s ^ 2 - s ^ 4) =
        (N : ℝ) - 4 * s ^ 4 := by linarith
    rw [← hreal]
    push_cast
    ring
  rw [hval, Complex.ofReal_re]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp [hN0]
  ring

/-- Exact cubic 3-gluon plaquette density:
    `s_p(t A, t B, t C, 0) = (2 / N) (1 - cos³(t) - sin³(t))`. -/
theorem expDens_cubic_exact {N : ℕ} (hN : 2 ≤ N) {a b : Fin N} (hab : a ≠ b) (t : ℝ) :
    expDens (t • genX a b) (t • genY a b) (t • blockZ a b) 0 =
      (2 / (N : ℝ)) * (1 - (Real.cos t) ^ 3 - (Real.sin t) ^ 3) := by
  unfold expDens expPlaq
  rw [neg_zero, NormedSpace.exp_zero, Matrix.mul_one, ← neg_smul,
    exp_smul_genX hab t, exp_smul_genY hab t, exp_smul_blockZ hab (-t)]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  rw [su2Elem_mul hab, su2Elem_mul hab, trace_su2Elem hab]
  set c : ℝ := Real.cos t
  set s : ℝ := Real.sin t
  have hval : (1 * 1 * 1 * ((N : ℂ) - 2) +
      (((c : ℂ) * c - s * 0 - 0 * s - 0 * 0) * c -
        ((c : ℂ) * 0 + s * c + 0 * 0 - 0 * s) * 0 -
        ((c : ℂ) * s + 0 * c + 0 * 0 - s * 0) * 0 -
        ((c : ℂ) * 0 + 0 * c + s * s - 0 * 0) * (-s)) * 2) =
      (((N : ℝ) - 2 * (1 - c ^ 3 - s ^ 3) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hval, Complex.ofReal_re]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp [hN0]
  ring

/-- Exact cubic 3-gluon odd sign asymmetry:
    `s_p(-t A, -t B, -t C, 0) - s_p(t A, t B, t C, 0) = (4 / N) sin³(t)`. -/
theorem expDens_cubic_asymmetry {N : ℕ} (hN : 2 ≤ N) {a b : Fin N} (hab : a ≠ b) (t : ℝ) :
    expDens (-(t • genX a b)) (-(t • genY a b)) (-(t • blockZ a b)) 0 -
      expDens (t • genX a b) (t • genY a b) (t • blockZ a b) 0 =
      (4 / (N : ℝ)) * (Real.sin t) ^ 3 := by
  rw [← neg_smul, ← neg_smul, ← neg_smul,
    expDens_cubic_exact hN hab (-t), expDens_cubic_exact hN hab t,
    Real.cos_neg, Real.sin_neg]
  ring

/-! ## 4. Direct Realization on 4D Lattice Plaquette Configurations (`Defs.wilsonPlaquetteDensity`) -/

lemma plaquette_links_pairwise_ne (p : Plaquette) :
    let l₁ : Link := ⟨p.site, p.dir1⟩
    let l₂ : Link := ⟨shiftSite p.site p.dir1, p.dir2⟩
    let l₃ : Link := ⟨shiftSite p.site p.dir2, p.dir1⟩
    let l₄ : Link := ⟨p.site, p.dir2⟩
    l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧ l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ := by
  intro l₁ l₂ l₃ l₄
  have hdir : p.dir1 ≠ p.dir2 := p.h_ne
  have h12 : l₁ ≠ l₂ := fun h => hdir (congrArg Link.dir h)
  have h14 : l₁ ≠ l₄ := fun h => hdir (congrArg Link.dir h)
  have h23 : l₂ ≠ l₃ := fun h => hdir (congrArg Link.dir h).symm
  have h34 : l₃ ≠ l₄ := fun h => hdir (congrArg Link.dir h)
  have h13 : l₁ ≠ l₃ := by
    intro h
    have hs := congrFun (congrArg Link.site h) p.dir2
    simp only [l₁, l₃, shiftSite, unitStep, ite_true] at hs
    omega
  have h24 : l₂ ≠ l₄ := by
    intro h
    have hs := congrFun (congrArg Link.site h) p.dir1
    simp only [l₂, l₄, shiftSite, unitStep, ite_true] at hs
    omega
  exact ⟨h12, h13, h14, h23, h24, h34⟩

/-- Gauge configuration assigning `(g₁, g₂, g₃, g₄)` to the four links of plaquette `p`
    and `1` to all other links on `ℤ⁴`. -/
def plaquetteConfig {G : Type*} [One G] (p : Plaquette) (g₁ g₂ g₃ g₄ : G) : Link → G :=
  fun l =>
    if l = ⟨p.site, p.dir1⟩ then g₁
    else if l = ⟨shiftSite p.site p.dir1, p.dir2⟩ then g₂
    else if l = ⟨shiftSite p.site p.dir2, p.dir1⟩ then g₃
    else if l = ⟨p.site, p.dir2⟩ then g₄
    else 1

lemma plaquetteHolonomy_plaquetteConfig {N : ℕ} (p : Plaquette) (g₁ g₂ g₃ g₄ : SUN N) :
    plaquetteHolonomy (plaquetteConfig p g₁ g₂ g₃ g₄) p = g₁ * g₂ * g₃⁻¹ * g₄⁻¹ := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_pairwise_ne p
  unfold plaquetteHolonomy plaquetteConfig
  simp [h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]

lemma u1PlaquetteHolonomy_plaquetteConfig (p : Plaquette) (g₁ g₂ g₃ g₄ : U1) :
    u1PlaquetteHolonomy (plaquetteConfig p g₁ g₂ g₃ g₄) p = g₁ * g₂ * g₃⁻¹ * g₄⁻¹ := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_pairwise_ne p
  unfold u1PlaquetteHolonomy plaquetteConfig
  simp [h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]

lemma isInsuN_smul {N : ℕ} (t : ℝ) {X : Matrix (Fin N) (Fin N) ℂ} (hX : IsInsuN X) :
    IsInsuN (t • X) := by
  refine ⟨?_, ?_⟩
  · rw [star_smul, star_trivial, hX.1, smul_neg]
  · rw [Matrix.trace_smul, hX.2, smul_zero]

lemma isInsuN_neg {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (hX : IsInsuN X) :
    IsInsuN (-X) := by
  refine ⟨?_, ?_⟩
  · rw [star_neg, hX.1]
  · rw [Matrix.trace_neg, hX.2, neg_zero]

lemma isInsuN_zero {N : ℕ} : IsInsuN (0 : Matrix (Fin N) (Fin N) ℂ) := by
  simp [IsInsuN]

lemma expSU_one_inv_val {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : IsInsuN X) :
    ((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1 = NormedSpace.exp (-X) := by
  have hmul : ((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1 *
      (LatticeSchwingerDyson.expSU X hX 1).1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel (LatticeSchwingerDyson.expSU X hX 1))
  rw [LatticeSchwingerDyson.expSU_val, one_smul] at hmul
  calc ((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1
      = ((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1 * 1 := (Matrix.mul_one _).symm
    _ = ((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1 *
          (NormedSpace.exp X * NormedSpace.exp (-X)) := by
        rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl X).neg_right), add_neg_cancel,
          NormedSpace.exp_zero]
    _ = (((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1 * NormedSpace.exp X) *
          NormedSpace.exp (-X) := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * NormedSpace.exp (-X) := by rw [hmul]
    _ = NormedSpace.exp (-X) := Matrix.one_mul _

/-- Realize any four `su(N)` link generators as a genuine 4D `GaugeConfig N`
    whose `Defs.wilsonPlaquetteDensity` equals `expDens X₁ X₂ X₃ X₄`. -/
theorem exists_gaugeConfig_wilsonPlaquetteDensity {N : ℕ} (p : Plaquette)
    (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ)
    (h₁ : IsInsuN X₁) (h₂ : IsInsuN X₂) (h₃ : IsInsuN X₃) (h₄ : IsInsuN X₄) :
    ∃ U : GaugeConfig N, wilsonPlaquetteDensity U p = expDens X₁ X₂ X₃ X₄ := by
  refine ⟨plaquetteConfig p
    (LatticeSchwingerDyson.expSU X₁ h₁ 1)
    (LatticeSchwingerDyson.expSU X₂ h₂ 1)
    (LatticeSchwingerDyson.expSU X₃ h₃ 1)
    (LatticeSchwingerDyson.expSU X₄ h₄ 1), ?_⟩
  unfold wilsonPlaquetteDensity expDens expPlaq
  rw [plaquetteHolonomy_plaquetteConfig]
  change 1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace
    ((LatticeSchwingerDyson.expSU X₁ h₁ 1).1 *
     (LatticeSchwingerDyson.expSU X₂ h₂ 1).1 *
     ((LatticeSchwingerDyson.expSU X₃ h₃ 1)⁻¹).1 *
     ((LatticeSchwingerDyson.expSU X₄ h₄ 1)⁻¹).1)).re = _
  rw [LatticeSchwingerDyson.expSU_val, LatticeSchwingerDyson.expSU_val,
    one_smul, one_smul, expSU_one_inv_val, expSU_one_inv_val]

/-- Exponential map `u(1) → U(1)` for anti-Hermitian `1 × 1` matrices. -/
def expU1 (X : Matrix (Fin 1) (Fin 1) ℂ) (hX : star X = -X) : U1 :=
  ⟨NormedSpace.exp X, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star (NormedSpace.exp X) = NormedSpace.exp (-X) := by
      have hct : Matrix.conjTranspose X = -X := hX
      rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hct]
    rw [hstar, ← Matrix.exp_add_of_commute _ _ ((Commute.refl X).neg_right),
      add_neg_cancel, NormedSpace.exp_zero]⟩

lemma expU1_inv_val (X : Matrix (Fin 1) (Fin 1) ℂ) (hX : star X = -X) :
    ((expU1 X hX)⁻¹).1 = NormedSpace.exp (-X) := by
  have hmul : ((expU1 X hX)⁻¹).1 * (expU1 X hX).1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel (expU1 X hX))
  change ((expU1 X hX)⁻¹).1 * NormedSpace.exp X = 1 at hmul
  calc ((expU1 X hX)⁻¹).1
      = ((expU1 X hX)⁻¹).1 * 1 := (Matrix.mul_one _).symm
    _ = ((expU1 X hX)⁻¹).1 * (NormedSpace.exp X * NormedSpace.exp (-X)) := by
        rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl X).neg_right), add_neg_cancel,
          NormedSpace.exp_zero]
    _ = (((expU1 X hX)⁻¹).1 * NormedSpace.exp X) * NormedSpace.exp (-X) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = 1 * NormedSpace.exp (-X) := by rw [hmul]
    _ = NormedSpace.exp (-X) := Matrix.one_mul _

/-- Realize any four `u(1)` link generators as a genuine 4D `U1Config`
    whose `u1PlaquetteDensity` equals `expDens X₁ X₂ X₃ X₄`. -/
theorem exists_u1Config_u1PlaquetteDensity (p : Plaquette)
    (X₁ X₂ X₃ X₄ : Matrix (Fin 1) (Fin 1) ℂ)
    (h₁ : star X₁ = -X₁) (h₂ : star X₂ = -X₂) (h₃ : star X₃ = -X₃) (h₄ : star X₄ = -X₄) :
    ∃ U : U1Config, u1PlaquetteDensity U p = expDens X₁ X₂ X₃ X₄ := by
  refine ⟨plaquetteConfig p (expU1 X₁ h₁) (expU1 X₂ h₂) (expU1 X₃ h₃) (expU1 X₄ h₄), ?_⟩
  unfold u1PlaquetteDensity expDens expPlaq
  rw [u1PlaquetteHolonomy_plaquetteConfig]
  change 1 - (Matrix.trace
    ((expU1 X₁ h₁).1 * (expU1 X₂ h₂).1 * ((expU1 X₃ h₃)⁻¹).1 * ((expU1 X₄ h₄)⁻¹).1)).re = _
  rw [expU1_inv_val, expU1_inv_val]
  simp [expU1]

/-! ## 5. Canonical Statements & Main Proofs (`YM-W611`) -/

/-- **Target 2 of `P06.md`**: Exact `su(N)` adjoint Casimir `C_A = N`, Killing form
    `B(X, Y) = 2 N Tr(X Y)`, Milnor Ricci curvature `Ric = (N/2) g > 0`, and one-loop
    beta-coefficient separation from Abelian `u(1)`. -/
def Stmt_KillingRicciAdjointCasimirAndBetaSeparation : Prop :=
  let bracket {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) := A * B - B * A
  let adCas {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :=
    ∑ a : ChatterjeeRecursion.GellMannIndex N,
      bracket (ChatterjeeRecursion.gellMann N a)
        (bracket (ChatterjeeRecursion.gellMann N a) X)
  let killing {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :=
    ∑ a : ChatterjeeRecursion.GellMannIndex N,
      (-2 : ℂ) * Matrix.trace
        (ChatterjeeRecursion.gellMann N a *
          bracket X (bracket Y (ChatterjeeRecursion.gellMann N a)))
  let frob {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
    -(Matrix.trace (X * Y)).re
  let ricci {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
    -(1 / 4 : ℝ) * (killing X Y).re
  let b0Alg (CA : ℝ) : ℝ := (11 * CA) / (24 * Real.pi ^ 2)
  -- (a) Exact `su(N)` adjoint Casimir `C_A = N`, Killing form `2N Tr(XY)`, and `Ric = (N/2) g > 0`
  (∀ (N : ℕ), 2 ≤ N →
    (∀ X Y : Matrix (Fin N) (Fin N) ℂ, IsInsuN X → IsInsuN Y →
      adCas X = -((N : ℂ)) • X ∧
      killing X Y = (2 * (N : ℂ)) * Matrix.trace (X * Y) ∧
      ricci X Y = ((N : ℝ) / 2) * frob X Y) ∧
    (∀ X : Matrix (Fin N) (Fin N) ℂ, IsInsuN X → X ≠ 0 →
      0 < frob X X ∧ frob X X ≤ ricci X X) ∧
    b0Alg (N : ℝ) = betaCoeff0 N ∧
    11 / (12 * Real.pi ^ 2) ≤ b0Alg (N : ℝ)) ∧
  -- (b) Exact `u(1)` vanishing of commutator, adjoint Casimir, Killing form, Ricci, and `b₀^{alg}`
  ((∀ X Y : Matrix (Fin 1) (Fin 1) ℂ, star X = -X → star Y = -Y →
      bracket X Y = 0 ∧
      adCas X = 0 ∧
      killing X Y = 0 ∧
      ricci X Y = 0 ∧
      Matrix.trace (u1Gen * bracket X (bracket Y u1Gen)) = 0) ∧
    (star u1Gen = -u1Gen ∧ frob u1Gen u1Gen = 1) ∧
    b0Alg 0 = 0 ∧
    betaCoeff0 1 ≠ 0)

/-- **Target 3 of `P06.md`**: Exact non-Abelian cubic/quartic plaquette self-interaction
    in `SU(N)` (`N ≥ 2`) versus exact Abelian linearity and evenness in `U(1)`,
    realized directly under `Defs.wilsonPlaquetteDensity` and
    `AbelianObstruction.u1PlaquetteDensity`. -/
def Stmt_NonAbelianPlaquetteSelfInteraction : Prop :=
  let expP {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
    NormedSpace.exp X₁ * NormedSpace.exp X₂ * NormedSpace.exp (-X₃) * NormedSpace.exp (-X₄)
  let expD {N : ℕ} (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
    1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (expP X₁ X₂ X₃ X₄)).re
  -- (a) `U(1)` Abelian collapse: `F_lin = 0` implies `s_p = 0`, `s_p` is strictly even,
  --     and realized on every plaquette by `u1PlaquetteDensity`
  (∀ X₁ X₂ X₃ X₄ : Matrix (Fin 1) (Fin 1) ℂ,
    star X₁ = -X₁ → star X₂ = -X₂ → star X₃ = -X₃ → star X₄ = -X₄ →
      (X₁ + X₂ - X₃ - X₄ = 0 → expD X₁ X₂ X₃ X₄ = 0) ∧
      expD (-X₁) (-X₂) (-X₃) (-X₄) = expD X₁ X₂ X₃ X₄ ∧
      (∀ p : Plaquette, ∃ U : U1Config, u1PlaquetteDensity U p = expD X₁ X₂ X₃ X₄)) ∧
  -- (b) `SU(N)` (`N ≥ 2`): non-vanishing commutator, Abelian-flat quartic 4-gluon density
  --     `(4/N) sin⁴ t`, cubic 3-gluon sign asymmetry `(4/N) sin³ t`, strict positivity at `t = π/2`,
  --     and direct realization on every plaquette by `Defs.wilsonPlaquetteDensity`
  (∀ (N : ℕ), 2 ≤ N →
    ∃ A B C : Matrix (Fin N) (Fin N) ℂ,
      IsInsuN A ∧ IsInsuN B ∧ IsInsuN C ∧
      A * B - B * A = (2 : ℂ) • C ∧ C ≠ 0 ∧
      (∀ t : ℝ,
        (t • A) + (t • B) - (t • A) - (t • B) = 0 ∧
        expD (t • A) (t • B) (t • A) (t • B) = (4 / (N : ℝ)) * (Real.sin t) ^ 4 ∧
        expD (t • A) (t • B) (t • C) 0 =
          (2 / (N : ℝ)) * (1 - (Real.cos t) ^ 3 - (Real.sin t) ^ 3) ∧
        expD (-(t • A)) (-(t • B)) (-(t • C)) 0 - expD (t • A) (t • B) (t • C) 0 =
          (4 / (N : ℝ)) * (Real.sin t) ^ 3 ∧
        (∀ p : Plaquette,
          ∃ U_q U_c U_cn : GaugeConfig N,
            wilsonPlaquetteDensity U_q p = (4 / (N : ℝ)) * (Real.sin t) ^ 4 ∧
            wilsonPlaquetteDensity U_c p =
              (2 / (N : ℝ)) * (1 - (Real.cos t) ^ 3 - (Real.sin t) ^ 3) ∧
            wilsonPlaquetteDensity U_cn p - wilsonPlaquetteDensity U_c p =
              (4 / (N : ℝ)) * (Real.sin t) ^ 3)) ∧
      0 < expD ((Real.pi / 2) • A) ((Real.pi / 2) • B) ((Real.pi / 2) • A) ((Real.pi / 2) • B) ∧
      0 < expD (-((Real.pi / 2) • A)) (-((Real.pi / 2) • B)) (-((Real.pi / 2) • C)) 0 -
            expD ((Real.pi / 2) • A) ((Real.pi / 2) • B) ((Real.pi / 2) • C) 0)

/-- **Gap YM-W611**: Combined non-Abelian plaquette self-interaction, adjoint Casimir,
    Killing/Ricci curvature, and one-loop beta-function separation theorem. -/
def Stmt_NonAbelianPlaquetteSelfInteractionAndSeparation : Prop :=
  Stmt_KillingRicciAdjointCasimirAndBetaSeparation ∧
  Stmt_NonAbelianPlaquetteSelfInteraction

theorem killing_ricci_adjoint_casimir_and_beta_separation :
    Stmt_KillingRicciAdjointCasimirAndBetaSeparation := by
  refine ⟨?_, ?_⟩
  · intro N hN
    refine ⟨?_, ?_, betaCoeff0Alg_eq_betaCoeff0 N, betaCoeff0Alg_ge_of_ge_two hN⟩
    · intro X Y hX _
      exact ⟨adCasimir_suN (by omega) X hX,
        killingForm_suN (by omega) X Y hX,
        milnorRicci_suN (by omega) X Y hX⟩
    · intro X hX hne
      exact ⟨frobMetric_self_pos X hX.1 hne, frobMetric_le_milnorRicci hN X hX⟩
  · refine ⟨?_, ⟨u1Gen_antiHermitian, frobMetric_u1Gen⟩,
      betaCoeff0Alg_zero, betaCoeff0_one_ne_zero⟩
    intro X Y _ _
    exact ⟨lieBracket_fin_one X Y, adCasimir_fin_one X, killingForm_fin_one X Y,
      milnorRicci_fin_one X Y, u1Gen_killing_trace_zero X Y⟩

theorem nonabelian_plaquette_self_interaction :
    Stmt_NonAbelianPlaquetteSelfInteraction := by
  refine ⟨?_, ?_⟩
  · intro X₁ X₂ X₃ X₄ h₁ h₂ h₃ h₄
    exact ⟨expDens_fin_one_eq_zero_of_flat X₁ X₂ X₃ X₄,
      expDens_fin_one_even X₁ X₂ X₃ X₄ h₁ h₂ h₃ h₄,
      fun p => exists_u1Config_u1PlaquetteDensity p X₁ X₂ X₃ X₄ h₁ h₂ h₃ h₄⟩
  · intro N hN
    let a : Fin N := ⟨0, by omega⟩
    let b : Fin N := ⟨1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have := congrArg Fin.val h
      simp [a, b] at this
    have hA : IsInsuN (genX a b) := genX_mem hab
    have hB : IsInsuN (genY a b) := genY_mem hab
    have hC : IsInsuN (blockZ a b) := blockZ_mem hab
    refine ⟨genX a b, genY a b, blockZ a b, hA, hB, hC,
      genX_genY_commutator hab, blockZ_ne_zero hab, ?_, ?_, ?_⟩
    · intro t
      refine ⟨by abel, expDens_quartic_exact hN hab t, expDens_cubic_exact hN hab t,
        expDens_cubic_asymmetry hN hab t, fun p => ?_⟩
      obtain ⟨U_q, hUq⟩ := exists_gaugeConfig_wilsonPlaquetteDensity p
        (t • genX a b) (t • genY a b) (t • genX a b) (t • genY a b)
        (isInsuN_smul t hA) (isInsuN_smul t hB) (isInsuN_smul t hA) (isInsuN_smul t hB)
      obtain ⟨U_c, hUc⟩ := exists_gaugeConfig_wilsonPlaquetteDensity p
        (t • genX a b) (t • genY a b) (t • blockZ a b) 0
        (isInsuN_smul t hA) (isInsuN_smul t hB) (isInsuN_smul t hC) isInsuN_zero
      obtain ⟨U_cn, hUcn⟩ := exists_gaugeConfig_wilsonPlaquetteDensity p
        (-(t • genX a b)) (-(t • genY a b)) (-(t • blockZ a b)) 0
        (isInsuN_neg (isInsuN_smul t hA)) (isInsuN_neg (isInsuN_smul t hB))
        (isInsuN_neg (isInsuN_smul t hC)) isInsuN_zero
      refine ⟨U_q, U_c, U_cn, ?_, ?_, ?_⟩
      · rw [hUq, expDens_quartic_exact hN hab t]
      · rw [hUc, expDens_cubic_exact hN hab t]
      · rw [hUcn, hUc, expDens_cubic_asymmetry hN hab t]
    · change 0 < expDens ((Real.pi / 2) • genX a b) ((Real.pi / 2) • genY a b)
        ((Real.pi / 2) • genX a b) ((Real.pi / 2) • genY a b)
      rw [expDens_quartic_exact hN hab (Real.pi / 2), Real.sin_pi_div_two]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      positivity
    · change 0 < expDens (-((Real.pi / 2) • genX a b)) (-((Real.pi / 2) • genY a b))
        (-((Real.pi / 2) • blockZ a b)) 0 -
        expDens ((Real.pi / 2) • genX a b) ((Real.pi / 2) • genY a b)
          ((Real.pi / 2) • blockZ a b) 0
      rw [expDens_cubic_asymmetry hN hab (Real.pi / 2), Real.sin_pi_div_two]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      positivity

/-- Master proof of `YM-W611`. -/
theorem nonabelian_plaquette_self_interaction_and_separation :
    Stmt_NonAbelianPlaquetteSelfInteractionAndSeparation :=
  ⟨killing_ricci_adjoint_casimir_and_beta_separation,
    nonabelian_plaquette_self_interaction⟩

end YangMillsMassGap.Research.NonAbelianSelfInteraction
