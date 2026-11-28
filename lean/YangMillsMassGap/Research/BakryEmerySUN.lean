import YangMillsMassGap.Defs
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.SUNMultiLinkMM
import YangMillsMassGap.Research.AbelianObstruction
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Algebra.Order.Chebyshev

/-!
# Exact `SU(N)` Killing Form, Positive Ricci Curvature, Algebraic Bochner `Γ₂` & Lichnerowicz Bound (`YM-W506`)

Using the explicit generalized Gell-Mann basis `ChatterjeeRecursion.gellMann` normalized by
`g₁(X, Y) = -2 Tr(XY)` (`Tr(T_a T_b) = -(1/2) δ_{ab}`):

1. **Totally antisymmetric structure constants & exact Killing form**:
   `f_{abc} = Re(-2 Tr(T_c [T_a, T_b]))` obeys `[T_a, T_b] = ∑_c f_{abc} T_c`, total
   antisymmetry, and the exact Killing form contraction
   `∑_a ∑_b f_{abc} f_{abd} = N δ_{cd}` (giving `Ric_{g₁} = (N / 4) g₁`, in contrast to
   abelian `su(1)` where `[X, Y] = 0`).
2. **Purely algebraic Bochner–Bakry–Émery `CD(N/4, N² - 1)` identity**:
   For every `C³` ambient function `F : (Fin N → Fin N → ℂ) → ℝ`, defining left-invariant
   derivatives `D_a F(U) = DF(U)[T_a U]`, `L F = ∑_a D_a² F`, `Γ(F) = ∑_a (D_a F)²`,
   `Hess_{ab} F = (1/2)(D_a D_b + D_b D_a) F`, and `Γ₂(F) = (1/2) L(Γ(F)) - Γ(F, LF)`,
   Schwarz symmetry gives `[D_a, D_b] F = -∑_c f_{abc} D_c F` and `[L, D_b] F = 0`, yielding
   `Γ₂(F) = ‖Hess F‖_F² + (N/4) Γ(F) ≥ (1 / (N² - 1)) (LF)² + (N/4) Γ(F)`.
3. **Exact Haar Lichnerowicz inequality**:
   Integrating against `SUNHaar.sunHaarMeasure N` via `LatticeSchwingerDyson.integral_fderiv_left_eq_zero`
   yields `∫ Γ₂(F) = ∫ (LF)²` and
   `(N (N² - 1) / (4 (N² - 2))) * ∫ Γ(F) ≤ ∫ (LF)²`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory YangMillsMassGap

namespace YangMillsMassGap.Research.BakryEmerySUN

open ChatterjeeRecursion SUNMultiLinkMM

/-! ## 1. Lie Algebra `su(N)` Closure, Real Trace Pairing, and Structure Constants -/

/-- The Lie algebra `su(N)` is closed under the matrix commutator `[X, Y] = X Y - Y X`. -/
theorem comm_isInsuN {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (X * Y - Y * X) := by
  constructor
  · rw [star_sub, star_mul, star_mul, hX.1, hY.1]
    simp only [neg_mul, mul_neg, neg_neg]
    abel
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

/-- For `X, Y ∈ su(N)`, `Tr(X Y)` is real: `(Re Tr(X Y) : ℂ) = Tr(X Y)`. -/
lemma trace_mul_eq_re_of_isInsuN {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    ((Matrix.trace (X * Y)).re : ℂ) = Matrix.trace (X * Y) := by
  have hstar : star (Matrix.trace (X * Y)) = Matrix.trace (X * Y) := by
    rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, hX.1, hY.1,
      neg_mul, mul_neg, neg_neg, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp hstar

/-- Real structure constants `f_{abc} := Re(-2 Tr(T_c [T_a, T_b]))` of `su(N)` in the
    generalized Gell-Mann basis `gellMann N`. -/
def structureConst (N : ℕ) (a b c : GellMannIndex N) : ℝ :=
  (-2 * Matrix.trace (gellMann N c *
    (gellMann N a * gellMann N b - gellMann N b * gellMann N a))).re

/-- The complex coercion of `structureConst N a b c` equals `-2 Tr(T_c [T_a, T_b])` exactly. -/
lemma ofReal_structureConst (N : ℕ) (a b c : GellMannIndex N) :
    ((structureConst N a b c : ℝ) : ℂ) =
      -2 * Matrix.trace (gellMann N c *
        (gellMann N a * gellMann N b - gellMann N b * gellMann N a)) := by
  unfold structureConst
  have hcomm := comm_isInsuN (gellMann_isInsuN N a) (gellMann_isInsuN N b)
  have hre := trace_mul_eq_re_of_isInsuN (gellMann_isInsuN N c) hcomm
  have hmul : (-2 * Matrix.trace (gellMann N c *
      (gellMann N a * gellMann N b - gellMann N b * gellMann N a))).re =
      -2 * (Matrix.trace (gellMann N c *
        (gellMann N a * gellMann N b - gellMann N b * gellMann N a))).re := by
    have h2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.re_ofReal_mul]
  rw [hmul, Complex.ofReal_mul, hre]
  norm_num

/-- Real scalar multiplication on complex matrices agrees with complex scalar multiplication
    by the coerced real number. -/
lemma real_smul_eq_ofReal_smul {N : ℕ} (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    r • M = ((r : ℝ) : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

/-- Lie bracket expansion `[T_a, T_b] = ∑_c f_{abc} • T_c` in the Gell-Mann basis. -/
theorem gellMann_comm_eq_sum (N : ℕ) (a b : GellMannIndex N) :
    gellMann N a * gellMann N b - gellMann N b * gellMann N a =
      ∑ c : GellMannIndex N, structureConst N a b c • gellMann N c := by
  have hcomm := comm_isInsuN (gellMann_isInsuN N a) (gellMann_isInsuN N b)
  have hcomp := gellMann_complete (gellMann N a * gellMann N b - gellMann N b * gellMann N a) hcomm
  rw [hcomp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [real_smul_eq_ofReal_smul, ofReal_structureConst]

/-- Antisymmetry in the first two indices: `f_{bac} = -f_{abc}`. -/
lemma structureConst_antisymm_left (N : ℕ) (a b c : GellMannIndex N) :
    structureConst N b a c = -structureConst N a b c := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, ofReal_structureConst, ofReal_structureConst]
  have hsub : gellMann N b * gellMann N a - gellMann N a * gellMann N b =
      -(gellMann N a * gellMann N b - gellMann N b * gellMann N a) := by abel
  rw [hsub, Matrix.mul_neg, Matrix.trace_neg]
  ring

/-- Cyclic symmetry of the structure constants: `f_{bca} = f_{abc}`. -/
lemma structureConst_cyclic (N : ℕ) (a b c : GellMannIndex N) :
    structureConst N b c a = structureConst N a b c := by
  apply Complex.ofReal_injective
  rw [ofReal_structureConst, ofReal_structureConst]
  congr 1
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have h1 : Matrix.trace (gellMann N a * (gellMann N b * gellMann N c)) =
      Matrix.trace (gellMann N c * (gellMann N a * gellMann N b)) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (gellMann N a * gellMann N b) (gellMann N c)]
  have h2 : Matrix.trace (gellMann N a * (gellMann N c * gellMann N b)) =
      Matrix.trace (gellMann N c * (gellMann N b * gellMann N a)) := by
    rw [Matrix.trace_mul_comm (gellMann N a) (gellMann N c * gellMann N b), Matrix.mul_assoc]
  rw [h1, h2]

/-- Antisymmetry under swapping the first and third indices: `f_{cba} = -f_{abc}`. -/
lemma structureConst_swap_outer (N : ℕ) (a b c : GellMannIndex N) :
    structureConst N c b a = -structureConst N a b c := by
  rw [structureConst_antisymm_left, structureConst_cyclic]

/-- Alternative trace form: `(f_{abc} : ℂ) = -2 Tr([T_c, T_a] T_b)`. -/
lemma ofReal_structureConst_comm_left (N : ℕ) (a b c : GellMannIndex N) :
    ((structureConst N a b c : ℝ) : ℂ) =
      -2 * Matrix.trace ((gellMann N c * gellMann N a - gellMann N a * gellMann N c) *
        gellMann N b) := by
  rw [ofReal_structureConst]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have h2 : Matrix.trace (gellMann N c * (gellMann N b * gellMann N a)) =
      Matrix.trace (gellMann N a * gellMann N c * gellMann N b) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (gellMann N c * gellMann N b) (gellMann N a),
      ← Matrix.mul_assoc]
  rw [h2]

/-! ## 2. Exact Killing Form and Positive Ricci Curvature of `SU(N)` -/

/-- Complex-valued Killing form contraction: `∑_{a,b} f_{abc} f_{abd} = N δ_{cd}` for `N ≥ 1`. -/
lemma sum_structureConst_mul_complex {N : ℕ} (hN : 1 ≤ N) (c d : GellMannIndex N) :
    ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
      ((structureConst N a b c : ℝ) : ℂ) * ((structureConst N a b d : ℝ) : ℂ) =
        if c = d then (N : ℂ) else 0 := by
  have hinner : ∀ a : GellMannIndex N,
      ∑ b : GellMannIndex N,
        ((structureConst N a b c : ℝ) : ℂ) * ((structureConst N a b d : ℝ) : ℂ) =
      -2 * Matrix.trace
        ((gellMann N c * gellMann N a - gellMann N a * gellMann N c) *
          (gellMann N d * gellMann N a - gellMann N a * gellMann N d)) := by
    intro a
    simp_rw [ofReal_structureConst_comm_left]
    have h4 : ∀ b : GellMannIndex N,
        (-2 * Matrix.trace ((gellMann N c * gellMann N a - gellMann N a * gellMann N c) *
            gellMann N b)) *
        (-2 * Matrix.trace ((gellMann N d * gellMann N a - gellMann N a * gellMann N d) *
            gellMann N b)) =
        4 * (Matrix.trace ((gellMann N c * gellMann N a - gellMann N a * gellMann N c) *
            gellMann N b) *
          Matrix.trace ((gellMann N d * gellMann N a - gellMann N a * gellMann N d) *
            gellMann N b)) := fun b => by ring
    simp_rw [h4, ← Finset.mul_sum, gellMann_fierz_trace]
    have htr1 : Matrix.trace (gellMann N c * gellMann N a - gellMann N a * gellMann N c) = 0 :=
      (comm_isInsuN (gellMann_isInsuN N c) (gellMann_isInsuN N a)).2
    have htr2 : Matrix.trace (gellMann N d * gellMann N a - gellMann N a * gellMann N d) = 0 :=
      (comm_isInsuN (gellMann_isInsuN N d) (gellMann_isInsuN N a)).2
    rw [htr1, htr2]
    ring
  simp_rw [hinner, ← Finset.mul_sum]
  have hexpand : ∀ a : GellMannIndex N,
      Matrix.trace ((gellMann N c * gellMann N a - gellMann N a * gellMann N c) *
          (gellMann N d * gellMann N a - gellMann N a * gellMann N d)) =
      Matrix.trace (gellMann N c * (gellMann N a * gellMann N d * gellMann N a)) -
        Matrix.trace (gellMann N c * (gellMann N a * gellMann N a) * gellMann N d) -
        Matrix.trace ((gellMann N a * gellMann N a) * (gellMann N c * gellMann N d)) +
        Matrix.trace ((gellMann N a * gellMann N c * gellMann N a) * gellMann N d) := by
    intro a
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    have h3 : Matrix.trace (gellMann N a * gellMann N c * (gellMann N d * gellMann N a)) =
        Matrix.trace ((gellMann N a * gellMann N a) * (gellMann N c * gellMann N d)) := by
      calc Matrix.trace (gellMann N a * gellMann N c * (gellMann N d * gellMann N a))
          = Matrix.trace ((gellMann N a * (gellMann N c * gellMann N d)) * gellMann N a) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (gellMann N a * (gellMann N a * (gellMann N c * gellMann N d))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((gellMann N a * gellMann N a) * (gellMann N c * gellMann N d)) := by
              simp only [Matrix.mul_assoc]
    rw [h3]
    simp only [Matrix.mul_assoc]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ a : GellMannIndex N,
      Matrix.trace (gellMann N c * (gellMann N a * gellMann N d * gellMann N a)) =
      (1 / (2 * (N : ℂ))) * Matrix.trace (gellMann N c * gellMann N d) := by
    rw [← Matrix.trace_sum, ← Finset.mul_sum, gellMann_sandwich, (gellMann_isInsuN N d).2]
    simp only [zero_smul, zero_sub, smul_neg, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    ring
  have hs4 : ∑ a : GellMannIndex N,
      Matrix.trace ((gellMann N a * gellMann N c * gellMann N a) * gellMann N d) =
      (1 / (2 * (N : ℂ))) * Matrix.trace (gellMann N c * gellMann N d) := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, gellMann_sandwich, (gellMann_isInsuN N c).2]
    simp only [zero_smul, zero_sub, smul_neg, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    ring
  have hs2 : ∑ a : GellMannIndex N,
      Matrix.trace (gellMann N c * (gellMann N a * gellMann N a) * gellMann N d) =
      -((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (gellMann N c * gellMann N d) := by
    have hlin : ∑ a : GellMannIndex N,
        Matrix.trace (gellMann N c * (gellMann N a * gellMann N a) * gellMann N d) =
        Matrix.trace (gellMann N c * (∑ a : GellMannIndex N, gellMann N a * gellMann N a) *
          gellMann N d) := by
      rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    rw [hlin, gellMann_casimir hN]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have hs3 : ∑ a : GellMannIndex N,
      Matrix.trace ((gellMann N a * gellMann N a) * (gellMann N c * gellMann N d)) =
      -((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (gellMann N c * gellMann N d) := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, gellMann_casimir hN]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hs1, hs2, hs3, hs4, trace_gellMann]
  unfold LoopEquations.quadraticCasimir
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  push_cast
  split_ifs
  · field_simp
    ring
  · ring

/-- **Exact Killing form of `SU(N)`** in the Gell-Mann `g₁`-orthonormal basis:
    `∑_{a,b} f_{abc} f_{abd} = N δ_{cd}`, yielding `Ric_{g₁} = (N / 4) g₁`. -/
theorem killingForm_gellMann {N : ℕ} (hN : 1 ≤ N) (c d : GellMannIndex N) :
    ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
      structureConst N a b c * structureConst N a b d =
        if c = d then (N : ℝ) else 0 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [apply_ite Complex.ofReal, Complex.ofReal_natCast, Complex.ofReal_zero] using
    sum_structureConst_mul_complex hN c d

/-! ## 3. Left-Invariant Differential Operators on `SU(N)` (Zero Manifold Theory) -/

/-- Continuous `ℝ`-linear map `V ↦ X * V` on the ambient matrix space `Fin N → Fin N → ℂ`. -/
def leftMulCLM {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    (Fin N → Fin N → ℂ) →L[ℝ] (Fin N → Fin N → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V i j => ∑ k : Fin N, X i k * V k j
      map_add' := fun V W => by
        funext i j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c V => by
        funext i j
        simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }

@[simp] lemma leftMulCLM_apply {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N → Fin N → ℂ) (i j : Fin N) :
    leftMulCLM X V i j = ∑ k : Fin N, X i k * V k j := rfl

lemma leftMulCLM_eq_matrix_mul {N : ℕ} (X M : Matrix (Fin N) (Fin N) ℂ) :
    leftMulCLM X M = (X * M : Matrix (Fin N) (Fin N) ℂ) := by
  funext i j
  rfl

lemma leftMulCLM_comp_apply {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N → Fin N → ℂ) :
    leftMulCLM Y (leftMulCLM X V) = leftMulCLM (Y * X) V := by
  funext i j
  simp only [leftMulCLM_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring

lemma leftMulCLM_sub_apply {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N → Fin N → ℂ) :
    leftMulCLM (X - Y) V = leftMulCLM X V - leftMulCLM Y V := by
  funext i j
  simp only [leftMulCLM_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma leftMulCLM_smul_apply {N : ℕ} (r : ℝ) (X : Matrix (Fin N) (Fin N) ℂ)
    (V : Fin N → Fin N → ℂ) :
    leftMulCLM (r • X) V = r • leftMulCLM X V := by
  funext i j
  simp only [leftMulCLM_apply, Matrix.smul_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma leftMulCLM_sum_apply {N : ℕ} {ι : Type*} (s : Finset ι)
    (X : ι → Matrix (Fin N) (Fin N) ℂ) (V : Fin N → Fin N → ℂ) :
    leftMulCLM (∑ i ∈ s, X i) V = ∑ i ∈ s, leftMulCLM (X i) V := by
  funext i j
  simp only [leftMulCLM_apply, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Ambient left-invariant directional derivative `D_X F(V) := DF(V)[X V]`. -/
def leftDerivMat {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (F : (Fin N → Fin N → ℂ) → ℝ) (V : Fin N → Fin N → ℂ) : ℝ :=
  fderiv ℝ F V (leftMulCLM X V)

/-- Ambient left-invariant Gell-Mann derivative `D_a F(V) := DF(V)[T_a V]`. -/
def leftDerivSUN (N : ℕ) (a : GellMannIndex N)
    (F : (Fin N → Fin N → ℂ) → ℝ) (V : Fin N → Fin N → ℂ) : ℝ :=
  leftDerivMat (gellMann N a) F V

/-- Ambient `SU(N)` Casimir Laplacian `L F(V) = ∑_a D_a (D_a F)(V)`. -/
def laplacianAmbient (N : ℕ) (F : (Fin N → Fin N → ℂ) → ℝ) (V : Fin N → Fin N → ℂ) : ℝ :=
  ∑ a : GellMannIndex N, leftDerivSUN N a (leftDerivSUN N a F) V

/-- Ambient bilinear carré du champ `Γ(F, G)(V) = ∑_a (D_a F)(V) (D_a G)(V)`. -/
def gammaAmbient (N : ℕ) (F G : (Fin N → Fin N → ℂ) → ℝ) (V : Fin N → Fin N → ℂ) : ℝ :=
  ∑ a : GellMannIndex N, leftDerivSUN N a F V * leftDerivSUN N a G V

/-- Symmetric Riemannian Hessian entry `Hess_{ab} F(V) = (1/2) (D_a D_b F + D_b D_a F)(V)`
    in the Gell-Mann `g₁`-orthonormal frame. -/
def hessEntryAmbient (N : ℕ) (F : (Fin N → Fin N → ℂ) → ℝ)
    (a b : GellMannIndex N) (V : Fin N → Fin N → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (leftDerivSUN N a (leftDerivSUN N b F) V +
    leftDerivSUN N b (leftDerivSUN N a F) V)

/-- Squared Frobenius norm of the `g₁`-Hessian: `‖Hess F‖_F² = ∑_{a,b} (Hess_{ab} F)²`. -/
def hessFrobSqAmbient (N : ℕ) (F : (Fin N → Fin N → ℂ) → ℝ) (V : Fin N → Fin N → ℂ) : ℝ :=
  ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, (hessEntryAmbient N F a b V) ^ 2

/-- Ambient iterated carré du champ `Γ₂(F, F) = (1/2) L(Γ(F, F)) - Γ(F, L F)`. -/
def gamma2Ambient (N : ℕ) (F : (Fin N → Fin N → ℂ) → ℝ) (V : Fin N → Fin N → ℂ) : ℝ :=
  (1 / 2 : ℝ) * laplacianAmbient N (fun W => gammaAmbient N F F W) V -
    gammaAmbient N F (laplacianAmbient N F) V

/-- `SU(N)` Casimir Laplacian `L F(U) = ∑_a D_a² F(U)` evaluated at `U ∈ SU(N)`. -/
def laplacianSUN (N : ℕ) (F : (Fin N → Fin N → ℂ) → ℝ) (U : SUN N) : ℝ :=
  laplacianAmbient N F U.1

/-- `SU(N)` carré du champ `Γ(F, F)(U) = ∑_a (D_a F(U))²` evaluated at `U ∈ SU(N)`. -/
def gammaSUN (N : ℕ) (F : (Fin N → Fin N → ℂ) → ℝ) (U : SUN N) : ℝ :=
  gammaAmbient N F F U.1

/-- Squared Frobenius norm of the Riemannian Hessian `‖Hess_{g₁} F(U)‖_F²` at `U ∈ SU(N)`. -/
def hessFrobSqSUN (N : ℕ) (F : (Fin N → Fin N → ℂ) → ℝ) (U : SUN N) : ℝ :=
  hessFrobSqAmbient N F U.1

/-- Bakry–Émery iterated carré du champ `Γ₂(F, F)(U)` evaluated at `U ∈ SU(N)`. -/
def gamma2SUN (N : ℕ) (F : (Fin N → Fin N → ℂ) → ℝ) (U : SUN N) : ℝ :=
  gamma2Ambient N F U.1

/-! ### Smoothness and Calculus Rules for `leftDerivMat` -/

lemma contDiff_leftDerivMat {N : ℕ} {m n : WithTop ℕ∞} (X : Matrix (Fin N) (Fin N) ℂ)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ n F) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (leftDerivMat X F) :=
  (hF.fderiv_right hmn).clm_apply (leftMulCLM X).contDiff

lemma contDiff_leftDerivSUN {N : ℕ} {m n : WithTop ℕ∞} (a : GellMannIndex N)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ n F) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (leftDerivSUN N a F) :=
  contDiff_leftDerivMat (gellMann N a) hF hmn

lemma contDiff_laplacianAmbient {N : ℕ} {m n : WithTop ℕ∞}
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ n F) (hmn : m + 2 ≤ n) :
    ContDiff ℝ m (laplacianAmbient N F) := by
  unfold laplacianAmbient
  refine ContDiff.sum fun a _ => ?_
  have h1 : ContDiff ℝ (m + 1) (leftDerivSUN N a F) := by
    refine contDiff_leftDerivSUN a hF ?_
    have hassoc : m + 1 + 1 = m + 2 := by rw [add_assoc]; rfl
    rw [hassoc]
    exact hmn
  exact contDiff_leftDerivSUN a h1 le_rfl

lemma contDiff_gammaAmbient {N : ℕ} {m n : WithTop ℕ∞}
    {F G : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G)
    (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (gammaAmbient N F G) := by
  unfold gammaAmbient
  refine ContDiff.sum fun a _ => ?_
  exact (contDiff_leftDerivSUN a hF hmn).mul (contDiff_leftDerivSUN a hG hmn)

lemma leftDerivMat_add {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    {F G : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (V : Fin N → Fin N → ℂ) :
    leftDerivMat X (fun W => F W + G W) V = leftDerivMat X F V + leftDerivMat X G V := by
  unfold leftDerivMat
  have hd := ((hF.differentiable one_ne_zero V).hasFDerivAt.add
    (hG.differentiable one_ne_zero V).hasFDerivAt).fderiv
  change fderiv ℝ (F + G) V (leftMulCLM X V) = _
  rw [hd]
  rfl

lemma leftDerivMat_sub {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    {F G : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (V : Fin N → Fin N → ℂ) :
    leftDerivMat X (fun W => F W - G W) V = leftDerivMat X F V - leftDerivMat X G V := by
  unfold leftDerivMat
  have hd := ((hF.differentiable one_ne_zero V).hasFDerivAt.sub
    (hG.differentiable one_ne_zero V).hasFDerivAt).fderiv
  change fderiv ℝ (F - G) V (leftMulCLM X V) = _
  rw [hd]
  rfl

lemma leftDerivMat_neg {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 1 F) (V : Fin N → Fin N → ℂ) :
    leftDerivMat X (fun W => -F W) V = -leftDerivMat X F V := by
  unfold leftDerivMat
  have hd := (hF.differentiable one_ne_zero V).hasFDerivAt.neg.fderiv
  change fderiv ℝ (-F) V (leftMulCLM X V) = _
  rw [hd]
  rfl

lemma leftDerivMat_const_mul {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (c : ℝ)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 1 F) (V : Fin N → Fin N → ℂ) :
    leftDerivMat X (fun W => c * F W) V = c * leftDerivMat X F V := by
  unfold leftDerivMat
  have hd := ((hF.differentiable one_ne_zero V).hasFDerivAt.const_mul c).fderiv
  rw [hd]
  rfl

lemma leftDerivMat_sum {N : ℕ} {ι : Type*} (s : Finset ι) (X : Matrix (Fin N) (Fin N) ℂ)
    (F : ι → (Fin N → Fin N → ℂ) → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i))
    (V : Fin N → Fin N → ℂ) :
    leftDerivMat X (fun W => ∑ i ∈ s, F i W) V = ∑ i ∈ s, leftDerivMat X (F i) V := by
  unfold leftDerivMat
  have hdiff : HasFDerivAt (∑ i ∈ s, F i) (∑ i ∈ s, fderiv ℝ (F i) V) V :=
    HasFDerivAt.sum fun i hi => ((hF i hi).differentiable one_ne_zero V).hasFDerivAt
  have hfun : (fun W => ∑ i ∈ s, F i W) = ∑ i ∈ s, F i := by
    funext W
    simp [Finset.sum_apply]
  rw [hfun, hdiff.fderiv, sum_apply]

lemma leftDerivMat_mul {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    {F G : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (V : Fin N → Fin N → ℂ) :
    leftDerivMat X (fun W => F W * G W) V =
      leftDerivMat X F V * G V + F V * leftDerivMat X G V := by
  unfold leftDerivMat
  have hd := ((hF.differentiable one_ne_zero V).hasFDerivAt.mul
    (hG.differentiable one_ne_zero V).hasFDerivAt).fderiv
  change fderiv ℝ (F * G) V (leftMulCLM X V) = _
  rw [hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma leftDerivMat_sq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    {G : (Fin N → Fin N → ℂ) → ℝ} (hG : ContDiff ℝ 1 G) (V : Fin N → Fin N → ℂ) :
    leftDerivMat X (fun W => (G W) ^ 2) V = 2 * G V * leftDerivMat X G V := by
  have heq : (fun W => (G W) ^ 2) = fun W => G W * G W := funext fun W => sq (G W)
  rw [heq, leftDerivMat_mul X hG hG V]
  ring

lemma leftDerivMat_sq_twice {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    {G : (Fin N → Fin N → ℂ) → ℝ} (hG : ContDiff ℝ 2 G) (V : Fin N → Fin N → ℂ) :
    leftDerivMat X (leftDerivMat X (fun W => (G W) ^ 2)) V =
      2 * (leftDerivMat X G V) ^ 2 + 2 * G V * leftDerivMat X (leftDerivMat X G) V := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hDG1 : ContDiff ℝ 1 (leftDerivMat X G) := contDiff_leftDerivMat X hG (by norm_num)
  have heq : leftDerivMat X (fun W => (G W) ^ 2) = fun W => 2 * (G W * leftDerivMat X G W) := by
    funext W
    rw [leftDerivMat_sq X hG1 W]
    ring
  rw [heq, leftDerivMat_const_mul X 2 (hG1.mul hDG1) V, leftDerivMat_mul X hG1 hDG1 V]
  ring

/-! ## 4. Algebraic Commutators `[D_a, D_b]`, `[L, D_b] = 0`, and Bochner `CD(N/4, N² - 1)` -/

/-- Exact second-order formula `D_X (D_Y F)(V) = D²F(V)[XV, YV] + DF(V)[YX V]`. -/
lemma leftDerivMat_comp {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 2 F) (V : Fin N → Fin N → ℂ) :
    leftDerivMat X (leftDerivMat Y F) V =
      fderiv ℝ (fderiv ℝ F) V (leftMulCLM X V) (leftMulCLM Y V) +
        leftDerivMat (Y * X) F V := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hderiv : HasFDerivAt (leftDerivMat Y F)
      ((fderiv ℝ F V).comp (leftMulCLM Y) +
        (fderiv ℝ (fderiv ℝ F) V).flip (leftMulCLM Y V)) V :=
    (hf1.differentiable one_ne_zero V).hasFDerivAt.clm_apply (leftMulCLM Y).hasFDerivAt
  change fderiv ℝ (leftDerivMat Y F) V (leftMulCLM X V) = _
  rw [hderiv.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, leftMulCLM_comp_apply]
  unfold leftDerivMat
  ring

/-- Commutator identity `[D_X, D_Y] F = - D_{[X, Y]} F` by Schwarz symmetry of `D²F`. -/
theorem leftDerivMat_comm {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 2 F) (V : Fin N → Fin N → ℂ) :
    leftDerivMat X (leftDerivMat Y F) V - leftDerivMat Y (leftDerivMat X F) V =
      -leftDerivMat (X * Y - Y * X) F V := by
  rw [leftDerivMat_comp X Y hF V, leftDerivMat_comp Y X hF V]
  have hsymm : fderiv ℝ (fderiv ℝ F) V (leftMulCLM X V) (leftMulCLM Y V) =
      fderiv ℝ (fderiv ℝ F) V (leftMulCLM Y V) (leftMulCLM X V) :=
    (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq (leftMulCLM X V) (leftMulCLM Y V)
  rw [hsymm]
  unfold leftDerivMat
  rw [leftMulCLM_sub_apply, map_sub]
  ring

/-- Gell-Mann commutator identity `[D_a, D_b] F = -∑_c f_{abc} D_c F`. -/
theorem leftDerivSUN_comm {N : ℕ} (a b : GellMannIndex N)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 2 F) (V : Fin N → Fin N → ℂ) :
    leftDerivSUN N a (leftDerivSUN N b F) V - leftDerivSUN N b (leftDerivSUN N a F) V =
      -∑ c : GellMannIndex N, structureConst N a b c * leftDerivSUN N c F V := by
  unfold leftDerivSUN
  rw [leftDerivMat_comm (gellMann N a) (gellMann N b) hF V, gellMann_comm_eq_sum]
  unfold leftDerivMat
  rw [leftMulCLM_sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [leftMulCLM_smul_apply, map_smul, smul_eq_mul]

/-- The bi-invariant Casimir Laplacian commutes with every left-invariant derivative:
    `L (D_b F) = D_b (L F)`. -/
theorem laplacianAmbient_comm_leftDerivSUN {N : ℕ} (b : GellMannIndex N)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 3 F) (V : Fin N → Fin N → ℂ) :
    laplacianAmbient N (leftDerivSUN N b F) V =
      leftDerivSUN N b (laplacianAmbient N F) V := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hDa2 : ∀ a : GellMannIndex N, ContDiff ℝ 2 (leftDerivSUN N a F) := fun a =>
    contDiff_leftDerivSUN a hF (by norm_num)
  have hDaa1 : ∀ a : GellMannIndex N,
      ContDiff ℝ 1 (leftDerivSUN N a (leftDerivSUN N a F)) := fun a =>
    contDiff_leftDerivSUN a (hDa2 a) (by norm_num)
  have hdiff : laplacianAmbient N (leftDerivSUN N b F) V -
      leftDerivSUN N b (laplacianAmbient N F) V =
      -∑ a : GellMannIndex N, ∑ c : GellMannIndex N,
        structureConst N a b c *
          (leftDerivSUN N a (leftDerivSUN N c F) V +
            leftDerivSUN N c (leftDerivSUN N a F) V) := by
    unfold laplacianAmbient
    rw [leftDerivSUN, leftDerivMat_sum Finset.univ (gellMann N b)
      (fun a => leftDerivSUN N a (leftDerivSUN N a F)) (fun a _ => hDaa1 a) V]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : leftDerivSUN N a (leftDerivSUN N b (leftDerivSUN N a F)) V -
        leftDerivSUN N b (leftDerivSUN N a (leftDerivSUN N a F)) V =
        -∑ c : GellMannIndex N,
          structureConst N a b c * leftDerivSUN N c (leftDerivSUN N a F) V :=
      leftDerivSUN_comm a b (hDa2 a) V
    have hfun : (fun W => leftDerivSUN N a (leftDerivSUN N b F) W -
        leftDerivSUN N b (leftDerivSUN N a F) W) =
        fun W => -∑ c : GellMannIndex N, structureConst N a b c * leftDerivSUN N c F W :=
      funext fun W => leftDerivSUN_comm a b hF2 W
    have hDab1 : ContDiff ℝ 1 (leftDerivSUN N a (leftDerivSUN N b F)) :=
      contDiff_leftDerivSUN a (hDa2 b) (by norm_num)
    have hDba1 : ContDiff ℝ 1 (leftDerivSUN N b (leftDerivSUN N a F)) :=
      contDiff_leftDerivSUN b (hDa2 a) (by norm_num)
    have hsum1 : ContDiff ℝ 1
        (fun W => ∑ c : GellMannIndex N, structureConst N a b c * leftDerivSUN N c F W) :=
      ContDiff.sum fun c _ => contDiff_const.mul ((hDa2 c).of_le (by norm_num))
    have h2 : leftDerivSUN N a (leftDerivSUN N a (leftDerivSUN N b F)) V -
        leftDerivSUN N a (leftDerivSUN N b (leftDerivSUN N a F)) V =
        -∑ c : GellMannIndex N,
          structureConst N a b c * leftDerivSUN N a (leftDerivSUN N c F) V := by
      have hlhs := leftDerivMat_sub (gellMann N a) hDab1 hDba1 V
      have hrhs : leftDerivMat (gellMann N a)
          (fun W => -∑ c : GellMannIndex N, structureConst N a b c * leftDerivSUN N c F W) V =
          -∑ c : GellMannIndex N,
            structureConst N a b c * leftDerivSUN N a (leftDerivSUN N c F) V := by
        rw [leftDerivMat_neg (gellMann N a) hsum1 V,
          leftDerivMat_sum Finset.univ (gellMann N a)
            (fun c W => structureConst N a b c * leftDerivSUN N c F W)
            (fun c _ => contDiff_const.mul ((hDa2 c).of_le (by norm_num))) V]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        exact leftDerivMat_const_mul (gellMann N a) (structureConst N a b c)
          ((hDa2 c).of_le (by norm_num)) V
      calc leftDerivSUN N a (leftDerivSUN N a (leftDerivSUN N b F)) V -
            leftDerivSUN N a (leftDerivSUN N b (leftDerivSUN N a F)) V
          = leftDerivMat (gellMann N a) (fun W => leftDerivSUN N a (leftDerivSUN N b F) W -
              leftDerivSUN N b (leftDerivSUN N a F) W) V := hlhs.symm
        _ = leftDerivMat (gellMann N a)
              (fun W => -∑ c : GellMannIndex N, structureConst N a b c * leftDerivSUN N c F W) V := by
              rw [hfun]
        _ = _ := hrhs
    have hadd : leftDerivSUN N a (leftDerivSUN N a (leftDerivSUN N b F)) V -
        leftDerivSUN N b (leftDerivSUN N a (leftDerivSUN N a F)) V =
        (leftDerivSUN N a (leftDerivSUN N a (leftDerivSUN N b F)) V -
          leftDerivSUN N a (leftDerivSUN N b (leftDerivSUN N a F)) V) +
        (leftDerivSUN N a (leftDerivSUN N b (leftDerivSUN N a F)) V -
          leftDerivSUN N b (leftDerivSUN N a (leftDerivSUN N a F)) V) := by ring
    change leftDerivSUN N a (leftDerivSUN N a (leftDerivSUN N b F)) V -
        leftDerivSUN N b (leftDerivSUN N a (leftDerivSUN N a F)) V = _
    rw [hadd, h1, h2]
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  set S : ℝ := ∑ a : GellMannIndex N, ∑ c : GellMannIndex N,
      structureConst N a b c *
        (leftDerivSUN N a (leftDerivSUN N c F) V +
          leftDerivSUN N c (leftDerivSUN N a F) V)
  have hS : S = -S := by
    calc S = ∑ c : GellMannIndex N, ∑ a : GellMannIndex N,
            structureConst N a b c *
              (leftDerivSUN N a (leftDerivSUN N c F) V +
                leftDerivSUN N c (leftDerivSUN N a F) V) := Finset.sum_comm
      _ = ∑ a : GellMannIndex N, ∑ c : GellMannIndex N,
            structureConst N c b a *
              (leftDerivSUN N c (leftDerivSUN N a F) V +
                leftDerivSUN N a (leftDerivSUN N c F) V) := rfl
      _ = ∑ a : GellMannIndex N, ∑ c : GellMannIndex N,
            -(structureConst N a b c *
              (leftDerivSUN N a (leftDerivSUN N c F) V +
                leftDerivSUN N c (leftDerivSUN N a F) V)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
            rw [structureConst_swap_outer]
            ring
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  have hS0 : S = 0 := by linarith
  linarith

/-- Intermediate identity `Γ₂(F, F) = ∑_{a,b} (D_a D_b F)²` obtained from `[L, D_b] F = 0`. -/
lemma gamma2Ambient_eq_sum_sq {N : ℕ} {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 3 F)
    (V : Fin N → Fin N → ℂ) :
    gamma2Ambient N F V =
      ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        (leftDerivSUN N a (leftDerivSUN N b F) V) ^ 2 := by
  have hDb2 : ∀ b : GellMannIndex N, ContDiff ℝ 2 (leftDerivSUN N b F) := fun b =>
    contDiff_leftDerivSUN b hF (by norm_num)
  have hsq2 : ∀ b : GellMannIndex N, ContDiff ℝ 2 (fun W => (leftDerivSUN N b F W) ^ 2) := fun b =>
    (hDb2 b).pow 2
  have hsq1 : ∀ b : GellMannIndex N, ContDiff ℝ 1 (fun W => (leftDerivSUN N b F W) ^ 2) := fun b =>
    (hsq2 b).of_le (by norm_num)
  have hDsq1 : ∀ a b : GellMannIndex N,
      ContDiff ℝ 1 (leftDerivSUN N a (fun W => (leftDerivSUN N b F W) ^ 2)) := fun a b =>
    contDiff_leftDerivSUN a (hsq2 b) (by norm_num)
  have hlap : laplacianAmbient N (fun W => gammaAmbient N F F W) V =
      2 * (∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
            (leftDerivSUN N a (leftDerivSUN N b F) V) ^ 2) +
        2 * gammaAmbient N F (laplacianAmbient N F) V := by
    have hgamma_sq : (fun W => gammaAmbient N F F W) =
        fun W => ∑ b : GellMannIndex N, (leftDerivSUN N b F W) ^ 2 := by
      funext W
      unfold gammaAmbient
      refine Finset.sum_congr rfl fun b _ => (sq _).symm
    rw [hgamma_sq]
    unfold laplacianAmbient
    have hstep : ∀ a : GellMannIndex N,
        leftDerivSUN N a (leftDerivSUN N a (fun W => ∑ b : GellMannIndex N,
          (leftDerivSUN N b F W) ^ 2)) V =
        ∑ b : GellMannIndex N,
          (2 * (leftDerivSUN N a (leftDerivSUN N b F) V) ^ 2 +
            2 * leftDerivSUN N b F V *
              leftDerivSUN N a (leftDerivSUN N a (leftDerivSUN N b F)) V) := by
      intro a
      have hfirst : leftDerivSUN N a (fun W => ∑ b : GellMannIndex N,
          (leftDerivSUN N b F W) ^ 2) =
          fun W => ∑ b : GellMannIndex N,
            leftDerivSUN N a (fun Z => (leftDerivSUN N b F Z) ^ 2) W :=
        funext fun W => leftDerivMat_sum Finset.univ (gellMann N a)
          (fun b Z => (leftDerivSUN N b F Z) ^ 2) (fun b _ => hsq1 b) W
      rw [hfirst]
      rw [leftDerivSUN, leftDerivMat_sum Finset.univ (gellMann N a)
        (fun b => leftDerivSUN N a (fun Z => (leftDerivSUN N b F Z) ^ 2))
        (fun b _ => hDsq1 a b) V]
      refine Finset.sum_congr rfl fun b _ => leftDerivMat_sq_twice (gellMann N a) (hDb2 b) V
    simp_rw [hstep, Finset.sum_add_distrib]
    have h1 : ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        2 * (leftDerivSUN N a (leftDerivSUN N b F) V) ^ 2 =
        2 * ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          (leftDerivSUN N a (leftDerivSUN N b F) V) ^ 2 := by
      simp_rw [← Finset.mul_sum]
    have h2 : ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        2 * leftDerivSUN N b F V *
          leftDerivSUN N a (leftDerivSUN N a (leftDerivSUN N b F)) V =
        2 * gammaAmbient N F (laplacianAmbient N F) V := by
      rw [Finset.sum_comm]
      unfold gammaAmbient
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum, mul_assoc]
      congr 2
      exact laplacianAmbient_comm_leftDerivSUN b hF V
    rw [h1, h2]
    rfl
  unfold gamma2Ambient
  rw [hlap]
  ring

/-- **Exact Bochner–Bakry–Émery identity on `SU(N)`**:
    `Γ₂(F, F) = ‖Hess_{g₁} F‖_F² + (N / 4) Γ(F, F)`. -/
theorem gamma2Ambient_bochner {N : ℕ} (hN : 1 ≤ N) {F : (Fin N → Fin N → ℂ) → ℝ}
    (hF : ContDiff ℝ 3 F) (V : Fin N → Fin N → ℂ) :
    gamma2Ambient N F V =
      hessFrobSqAmbient N F V + ((N : ℝ) / 4) * gammaAmbient N F F V := by
  rw [gamma2Ambient_eq_sum_sq hF V]
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  let M : GellMannIndex N → GellMannIndex N → ℝ := fun a b =>
    leftDerivSUN N a (leftDerivSUN N b F) V
  let S : GellMannIndex N → GellMannIndex N → ℝ := fun a b =>
    hessEntryAmbient N F a b V
  let A : GellMannIndex N → GellMannIndex N → ℝ := fun a b =>
    (1 / 2 : ℝ) * (M a b - M b a)
  have hsplit : ∀ a b, (M a b) ^ 2 = (S a b) ^ 2 + 2 * (S a b * A a b) + (A a b) ^ 2 := by
    intro a b
    have hMSA : M a b = S a b + A a b := by
      simp only [M, S, A, hessEntryAmbient]
      ring
    rw [hMSA]
    ring
  change ∑ a, ∑ b, (M a b) ^ 2 = _
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hcross : ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, 2 * (S a b * A a b) = 0 := by
    set C : ℝ := ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, 2 * (S a b * A a b)
    have hC : C = -C := by
      calc C = ∑ b : GellMannIndex N, ∑ a : GellMannIndex N, 2 * (S a b * A a b) :=
              Finset.sum_comm
        _ = ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, 2 * (S b a * A b a) := rfl
        _ = ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, -(2 * (S a b * A a b)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              have hSsym : S b a = S a b := by simp only [S, hessEntryAmbient]; ring
              have hAanti : A b a = -A a b := by simp only [A]; ring
              rw [hSsym, hAanti]
              ring
        _ = -C := by simp only [Finset.sum_neg_distrib, C]
    linarith
  have hanti : ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, (A a b) ^ 2 =
      ((N : ℝ) / 4) * gammaAmbient N F F V := by
    have hA_eq : ∀ a b : GellMannIndex N,
        (A a b) ^ 2 =
          (1 / 4 : ℝ) * ∑ c : GellMannIndex N, ∑ d : GellMannIndex N,
            (structureConst N a b c * structureConst N a b d) *
              (leftDerivSUN N c F V * leftDerivSUN N d F V) := by
      intro a b
      have hA : A a b = -(1 / 2 : ℝ) * ∑ c : GellMannIndex N,
          structureConst N a b c * leftDerivSUN N c F V := by
        simp only [A, M, leftDerivSUN_comm a b hF2 V]
        ring
      rw [hA]
      have hsq : (-(1 / 2 : ℝ) * ∑ c : GellMannIndex N,
            structureConst N a b c * leftDerivSUN N c F V) ^ 2 =
          (1 / 4 : ℝ) * ((∑ c : GellMannIndex N,
              structureConst N a b c * leftDerivSUN N c F V) *
            (∑ d : GellMannIndex N,
              structureConst N a b d * leftDerivSUN N d F V)) := by ring
      rw [hsq]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    simp_rw [hA_eq, ← Finset.mul_sum]
    have hswap :
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          ∑ c : GellMannIndex N, ∑ d : GellMannIndex N,
            (structureConst N a b c * structureConst N a b d) *
              (leftDerivSUN N c F V * leftDerivSUN N d F V) =
        ∑ c : GellMannIndex N, ∑ d : GellMannIndex N,
          (∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              structureConst N a b c * structureConst N a b d) *
            (leftDerivSUN N c F V * leftDerivSUN N d F V) := by
      calc ∑ a, ∑ b, ∑ c, ∑ d,
              (structureConst N a b c * structureConst N a b d) *
                (leftDerivSUN N c F V * leftDerivSUN N d F V)
          = ∑ a, ∑ c, ∑ b, ∑ d,
              (structureConst N a b c * structureConst N a b d) *
                (leftDerivSUN N c F V * leftDerivSUN N d F V) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ b, ∑ d,
              (structureConst N a b c * structureConst N a b d) *
                (leftDerivSUN N c F V * leftDerivSUN N d F V) := Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ d, ∑ b,
              (structureConst N a b c * structureConst N a b d) *
                (leftDerivSUN N c F V * leftDerivSUN N d F V) := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c, ∑ d, ∑ a, ∑ b,
              (structureConst N a b c * structureConst N a b d) *
                (leftDerivSUN N c F V * leftDerivSUN N d F V) := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
              simp_rw [← Finset.sum_mul]
    rw [hswap]
    simp_rw [killingForm_gellMann hN]
    unfold gammaAmbient
    have hdelta : ∑ c : GellMannIndex N, ∑ d : GellMannIndex N,
        (if c = d then (N : ℝ) else 0) * (leftDerivSUN N c F V * leftDerivSUN N d F V) =
        (N : ℝ) * ∑ c : GellMannIndex N, leftDerivSUN N c F V * leftDerivSUN N c F V := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [ite_mul, zero_mul]
    rw [hdelta]
    ring
  rw [hcross, add_zero, hanti]
  rfl

/-- Cauchy–Schwarz dimension bound `‖Hess F‖_F² ≥ (1 / (N² - 1)) (L F)²`. -/
theorem hessFrobSqAmbient_ge_laplacian_sq {N : ℕ} (hN : 2 ≤ N)
    (F : (Fin N → Fin N → ℂ) → ℝ) (V : Fin N → Fin N → ℂ) :
    ((1 : ℝ) / ((N : ℝ) ^ 2 - 1)) * (laplacianAmbient N F V) ^ 2 ≤
      hessFrobSqAmbient N F V := by
  have hdiag : ∀ a : GellMannIndex N,
      hessEntryAmbient N F a a V = leftDerivSUN N a (leftDerivSUN N a F) V := by
    intro a
    unfold hessEntryAmbient
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (GellMannIndex N)))
    (f := fun a => leftDerivSUN N a (leftDerivSUN N a F) V)
  have hcard_nat : (Finset.univ : Finset (GellMannIndex N)).card = N ^ 2 - 1 := by
    rw [Finset.card_univ, card_gellMannIndex]
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hcard : ((Finset.univ : Finset (GellMannIndex N)).card : ℝ) = (N : ℝ) ^ 2 - 1 := by
    rw [hcard_nat, Nat.cast_sub hN2]
    norm_cast
  have hpos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hdiag_le : ∑ a : GellMannIndex N, (leftDerivSUN N a (leftDerivSUN N a F) V) ^ 2 ≤
      hessFrobSqAmbient N F V := by
    unfold hessFrobSqAmbient
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← hdiag a]
    exact Finset.single_le_sum (fun b _ => sq_nonneg (hessEntryAmbient N F a b V))
      (Finset.mem_univ a)
  rw [hcard] at hcs
  have hlap_le : (laplacianAmbient N F V) ^ 2 ≤ ((N : ℝ) ^ 2 - 1) * hessFrobSqAmbient N F V := by
    unfold laplacianAmbient
    exact hcs.trans (mul_le_mul_of_nonneg_left hdiag_le hpos.le)
  have hdiv := (div_le_iff₀ hpos).mpr (by linarith : (laplacianAmbient N F V) ^ 2 ≤
      hessFrobSqAmbient N F V * ((N : ℝ) ^ 2 - 1))
  calc ((1 : ℝ) / ((N : ℝ) ^ 2 - 1)) * (laplacianAmbient N F V) ^ 2
      = (laplacianAmbient N F V) ^ 2 / ((N : ℝ) ^ 2 - 1) := by ring
    _ ≤ hessFrobSqAmbient N F V := hdiv

/-- Pointwise Bochner equality and Bakry–Émery `CD(N/4, N² - 1)` inequality on `SU(N)`. -/
theorem gamma2SUN_bochner_and_cd {N : ℕ} (hN : 2 ≤ N)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 3 F) (U : SUN N) :
    gamma2SUN N F U = hessFrobSqSUN N F U + ((N : ℝ) / 4) * gammaSUN N F U ∧
    ((1 : ℝ) / ((N : ℝ) ^ 2 - 1)) * (laplacianSUN N F U) ^ 2 +
      ((N : ℝ) / 4) * gammaSUN N F U ≤ gamma2SUN N F U := by
  have hboch : gamma2SUN N F U =
      hessFrobSqSUN N F U + ((N : ℝ) / 4) * gammaSUN N F U :=
    gamma2Ambient_bochner (by omega) hF U.1
  have hle : ((1 : ℝ) / ((N : ℝ) ^ 2 - 1)) * (laplacianSUN N F U) ^ 2 ≤
      hessFrobSqSUN N F U :=
    hessFrobSqAmbient_ge_laplacian_sq hN F U.1
  refine ⟨hboch, ?_⟩
  rw [hboch]
  linarith

/-! ## 5. Haar Integration by Parts and Exact Lichnerowicz Inequality -/

/-- Restricting a continuous ambient function to `SUN N` is continuous. -/
lemma continuous_comp_sun {N : ℕ} {f : (Fin N → Fin N → ℂ) → ℝ} (hf : Continuous f) :
    Continuous (fun U : SUN N => f U.1) := by
  have hval : Continuous (fun U : SUN N => (U.1 : Fin N → Fin N → ℂ)) :=
    continuous_subtype_val
  exact hf.comp hval

/-- Real-valued Haar integration by parts on `SU(N)` for `X ∈ su(N)`, derived directly
    from `LatticeSchwingerDyson.integral_fderiv_left_eq_zero`. -/
theorem integral_leftDerivMat_eq_zero {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : LoopEquations.IsInsuN X) {G : (Fin N → Fin N → ℂ) → ℝ} (hG : ContDiff ℝ 1 G) :
    ∫ U : SUN N, leftDerivMat X G U.1 ∂(SUNHaar.sunHaarMeasure N) = 0 := by
  let GC : (Fin N → Fin N → ℂ) → ℂ := fun V => (G V : ℂ)
  have hGC : ContDiff ℝ 1 GC := Complex.ofRealCLM.contDiff.comp hG
  have hfderiv : ∀ V W : Fin N → Fin N → ℂ,
      fderiv ℝ GC V W = (fderiv ℝ G V W : ℂ) := by
    intro V W
    have hd : HasFDerivAt GC (Complex.ofRealCLM.comp (fderiv ℝ G V)) V :=
      Complex.ofRealCLM.hasFDerivAt.comp V (hG.differentiable one_ne_zero V).hasFDerivAt
    rw [hd.fderiv]
    rfl
  let f : SUN N → ℝ := fun U => leftDerivMat X G U.1
  have hzero := LatticeSchwingerDyson.integral_fderiv_left_eq_zero X hX GC hGC
  have hpt : ∀ U : SUN N, fderiv ℝ GC U.1 (X * U.1) = (f U : ℂ) := by
    intro U
    change fderiv ℝ GC U.1 (X * U.1) = (fderiv ℝ G U.1 (leftMulCLM X U.1) : ℂ)
    rw [leftMulCLM_eq_matrix_mul]
    exact hfderiv U.1 (X * U.1)
  have hzero' : ∫ U : SUN N, (f U : ℂ) ∂(SUNHaar.sunHaarMeasure N) = 0 := by
    simpa only [hpt] using hzero
  have hf_cont : Continuous (fun U : SUN N => (f U : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_comp_sun (contDiff_leftDerivMat X hG
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous)
  have hf_int : Integrable (fun U : SUN N => (f U : ℂ)) (SUNHaar.sunHaarMeasure N) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : ∫ U : SUN N, ((f U : ℂ)).re ∂(SUNHaar.sunHaarMeasure N) =
      (∫ U : SUN N, (f U : ℂ) ∂(SUNHaar.sunHaarMeasure N)).re :=
    integral_re hf_int
  rw [hzero', Complex.zero_re] at hre
  simpa only [Complex.ofReal_re, f] using hre

/-- Every continuous real function on the compact group `SUN N` is Haar-integrable. -/
lemma integrable_of_continuous_sun {N : ℕ} {f : SUN N → ℝ} (hf : Continuous f) :
    Integrable f (SUNHaar.sunHaarMeasure N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Haar integral of the `SU(N)` Casimir Laplacian of any `C²` function vanishes. -/
theorem integral_laplacianAmbient_eq_zero {N : ℕ} {H : (Fin N → Fin N → ℂ) → ℝ}
    (hH : ContDiff ℝ 2 H) :
    ∫ U : SUN N, laplacianAmbient N H U.1 ∂(SUNHaar.sunHaarMeasure N) = 0 := by
  unfold laplacianAmbient
  have hint : ∀ a : GellMannIndex N,
      Integrable (fun U : SUN N => leftDerivSUN N a (leftDerivSUN N a H) U.1)
        (SUNHaar.sunHaarMeasure N) := fun a =>
    integrable_of_continuous_sun
      (continuous_comp_sun
        (contDiff_leftDerivSUN a (contDiff_leftDerivSUN a hH (by norm_num))
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous)
  rw [integral_finsetSum _ fun a _ => hint a]
  exact Finset.sum_eq_zero fun a _ =>
    integral_leftDerivMat_eq_zero (gellMann N a) (gellMann_isInsuN N a)
      (contDiff_leftDerivSUN a hH (by norm_num))

/-- Skew-symmetry of `D_a` on `L²(sunHaarMeasure N)`:
    `∫ (D_a G) H = - ∫ G (D_a H)`. -/
theorem integral_leftDerivSUN_mul {N : ℕ} (a : GellMannIndex N)
    {G H : (Fin N → Fin N → ℂ) → ℝ} (hG : ContDiff ℝ 1 G) (hH : ContDiff ℝ 1 H) :
    ∫ U : SUN N, leftDerivSUN N a G U.1 * H U.1 ∂(SUNHaar.sunHaarMeasure N) =
      -∫ U : SUN N, G U.1 * leftDerivSUN N a H U.1 ∂(SUNHaar.sunHaarMeasure N) := by
  have hzero := integral_leftDerivMat_eq_zero (gellMann N a) (gellMann_isInsuN N a) (hG.mul hH)
  have hpt : ∀ U : SUN N,
      leftDerivMat (gellMann N a) (fun W => G W * H W) U.1 =
        leftDerivSUN N a G U.1 * H U.1 + G U.1 * leftDerivSUN N a H U.1 := fun U =>
    leftDerivMat_mul (gellMann N a) hG hH U.1
  simp_rw [hpt] at hzero
  have hint1 : Integrable (fun U : SUN N => leftDerivSUN N a G U.1 * H U.1)
      (SUNHaar.sunHaarMeasure N) :=
    integrable_of_continuous_sun
      ((continuous_comp_sun
        (contDiff_leftDerivSUN a hG (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).mul
        (continuous_comp_sun hH.continuous))
  have hint2 : Integrable (fun U : SUN N => G U.1 * leftDerivSUN N a H U.1)
      (SUNHaar.sunHaarMeasure N) :=
    integrable_of_continuous_sun
      ((continuous_comp_sun hG.continuous).mul
        (continuous_comp_sun
          (contDiff_leftDerivSUN a hH (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous))
  rw [integral_add hint1 hint2] at hzero
  linarith

/-- Integrated Bochner identity: `∫ Γ₂(F, F) dμ_Haar = ∫ (L F)² dμ_Haar`. -/
theorem integral_gamma2SUN_eq_integral_laplacian_sq {N : ℕ}
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 3 F) :
    ∫ U : SUN N, gamma2SUN N F U ∂(SUNHaar.sunHaarMeasure N) =
      ∫ U : SUN N, (laplacianSUN N F U) ^ 2 ∂(SUNHaar.sunHaarMeasure N) := by
  have hGam2 : ContDiff ℝ 2 (fun W => gammaAmbient N F F W) :=
    contDiff_gammaAmbient hF hF (by norm_num)
  have hLap1 : ContDiff ℝ 1 (laplacianAmbient N F) :=
    contDiff_laplacianAmbient hF (by norm_num)
  have hDa1 : ∀ a : GellMannIndex N, ContDiff ℝ 1 (leftDerivSUN N a F) := fun a =>
    (contDiff_leftDerivSUN a hF (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).of_le (by norm_num)
  have hDa2 : ∀ a : GellMannIndex N, ContDiff ℝ 2 (leftDerivSUN N a F) := fun a =>
    contDiff_leftDerivSUN a hF (by norm_num)
  have hDaa0 : ∀ a : GellMannIndex N,
      Continuous (fun U : SUN N => leftDerivSUN N a (leftDerivSUN N a F) U.1) := fun a =>
    continuous_comp_sun
      (contDiff_leftDerivSUN a (hDa2 a) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
  have hLap0 : Continuous (fun U : SUN N => laplacianAmbient N F U.1) :=
    continuous_comp_sun hLap1.continuous
  have hTerm1_int : Integrable
      (fun U : SUN N => (1 / 2 : ℝ) * laplacianAmbient N (fun W => gammaAmbient N F F W) U.1)
      (SUNHaar.sunHaarMeasure N) :=
    integrable_of_continuous_sun
      (continuous_const.mul
        (continuous_comp_sun
          (contDiff_laplacianAmbient hGam2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous))
  have hTerm2_int : Integrable
      (fun U : SUN N => gammaAmbient N F (laplacianAmbient N F) U.1)
      (SUNHaar.sunHaarMeasure N) := by
    unfold gammaAmbient
    refine integrable_finsetSum _ fun a _ => integrable_of_continuous_sun ?_
    exact (continuous_comp_sun (hDa1 a).continuous).mul
      (continuous_comp_sun
        (contDiff_leftDerivSUN a hLap1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous)
  have hpart1 : ∫ U : SUN N,
      (1 / 2 : ℝ) * laplacianAmbient N (fun W => gammaAmbient N F F W) U.1
      ∂(SUNHaar.sunHaarMeasure N) = 0 := by
    rw [integral_const_mul, integral_laplacianAmbient_eq_zero hGam2, mul_zero]
  have hpart2 : ∫ U : SUN N, gammaAmbient N F (laplacianAmbient N F) U.1
      ∂(SUNHaar.sunHaarMeasure N) =
      -∫ U : SUN N, (laplacianSUN N F U) ^ 2 ∂(SUNHaar.sunHaarMeasure N) := by
    unfold gammaAmbient
    have hint_a : ∀ a : GellMannIndex N,
        Integrable (fun U : SUN N =>
          leftDerivSUN N a F U.1 * leftDerivSUN N a (laplacianAmbient N F) U.1)
          (SUNHaar.sunHaarMeasure N) := fun a =>
      integrable_of_continuous_sun
        ((continuous_comp_sun (hDa1 a).continuous).mul
          (continuous_comp_sun
            (contDiff_leftDerivSUN a hLap1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous))
    rw [integral_finsetSum _ fun a _ => hint_a a]
    have hflip : ∀ a : GellMannIndex N,
        ∫ U : SUN N, leftDerivSUN N a F U.1 * leftDerivSUN N a (laplacianAmbient N F) U.1
          ∂(SUNHaar.sunHaarMeasure N) =
        -∫ U : SUN N, leftDerivSUN N a (leftDerivSUN N a F) U.1 * laplacianAmbient N F U.1
          ∂(SUNHaar.sunHaarMeasure N) := by
      intro a
      have h := integral_leftDerivSUN_mul a (hDa1 a) hLap1
      linarith
    simp_rw [hflip, Finset.sum_neg_distrib]
    congr 1
    have hint_b : ∀ a : GellMannIndex N,
        Integrable (fun U : SUN N =>
          leftDerivSUN N a (leftDerivSUN N a F) U.1 * laplacianAmbient N F U.1)
          (SUNHaar.sunHaarMeasure N) := fun a =>
      integrable_of_continuous_sun ((hDaa0 a).mul hLap0)
    rw [← integral_finsetSum _ fun a _ => hint_b a]
    congr 1
    funext U
    rw [← Finset.sum_mul]
    change laplacianAmbient N F U.1 * laplacianAmbient N F U.1 = (laplacianAmbient N F U.1) ^ 2
    ring
  change ∫ U : SUN N,
      ((1 / 2 : ℝ) * laplacianAmbient N (fun W => gammaAmbient N F F W) U.1 -
        gammaAmbient N F (laplacianAmbient N F) U.1)
      ∂(SUNHaar.sunHaarMeasure N) = _
  rw [integral_sub hTerm1_int hTerm2_int, hpart1, hpart2]
  ring

/-- **Exact Lichnerowicz inequality on `SU(N)`**:
    `(N (N² - 1) / (4 (N² - 2))) * ∫ Γ(F) dμ_Haar ≤ ∫ (L F)² dμ_Haar`
    for all `N ≥ 2` and `F ∈ C³`. -/
theorem lichnerowicz_ineq {N : ℕ} (hN : 2 ≤ N)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 3 F) :
    ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / (4 * ((N : ℝ) ^ 2 - 2))) *
      ∫ U : SUN N, gammaSUN N F U ∂(SUNHaar.sunHaarMeasure N) ≤
    ∫ U : SUN N, (laplacianSUN N F U) ^ 2 ∂(SUNHaar.sunHaarMeasure N) := by
  have hGam2 : ContDiff ℝ 2 (fun W => gammaAmbient N F F W) :=
    contDiff_gammaAmbient hF hF (by norm_num)
  have hLap1 : ContDiff ℝ 1 (laplacianAmbient N F) :=
    contDiff_laplacianAmbient hF (by norm_num)
  have hGam_int : Integrable (gammaSUN N F) (SUNHaar.sunHaarMeasure N) :=
    integrable_of_continuous_sun (continuous_comp_sun hGam2.continuous)
  have hLapSq_int : Integrable (fun U : SUN N => (laplacianSUN N F U) ^ 2)
      (SUNHaar.sunHaarMeasure N) :=
    integrable_of_continuous_sun ((continuous_comp_sun hLap1.continuous).pow 2)
  have hGam2_int : Integrable (gamma2SUN N F) (SUNHaar.sunHaarMeasure N) := by
    have hboch_fn : gamma2SUN N F =
        fun U => hessFrobSqSUN N F U + ((N : ℝ) / 4) * gammaSUN N F U :=
      funext fun U => (gamma2SUN_bochner_and_cd hN hF U).1
    rw [hboch_fn]
    have hHess_cont : Continuous (hessFrobSqSUN N F) := by
      unfold hessFrobSqSUN hessFrobSqAmbient hessEntryAmbient
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
      have h1 : Continuous (fun U : SUN N => leftDerivSUN N a (leftDerivSUN N b F) U.1) :=
        continuous_comp_sun
          (contDiff_leftDerivSUN a (contDiff_leftDerivSUN b hF (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3))
            (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
      have h2 : Continuous (fun U : SUN N => leftDerivSUN N b (leftDerivSUN N a F) U.1) :=
        continuous_comp_sun
          (contDiff_leftDerivSUN b (contDiff_leftDerivSUN a hF (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3))
            (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
      exact (continuous_const.mul (h1.add h2)).pow 2
    exact (integrable_of_continuous_sun hHess_cont).add (hGam_int.const_mul _)
  have hmono :
      ∫ U : SUN N,
        (((1 : ℝ) / ((N : ℝ) ^ 2 - 1)) * (laplacianSUN N F U) ^ 2 +
          ((N : ℝ) / 4) * gammaSUN N F U) ∂(SUNHaar.sunHaarMeasure N) ≤
      ∫ U : SUN N, gamma2SUN N F U ∂(SUNHaar.sunHaarMeasure N) :=
    integral_mono ((hLapSq_int.const_mul _).add (hGam_int.const_mul _)) hGam2_int
      fun U => (gamma2SUN_bochner_and_cd hN hF U).2
  rw [integral_add (hLapSq_int.const_mul _) (hGam_int.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_gamma2SUN_eq_integral_laplacian_sq hF] at hmono
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hden1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hden2 : (0 : ℝ) < (N : ℝ) ^ 2 - 2 := by nlinarith
  have hcoeff_pos : (0 : ℝ) < ((N : ℝ) ^ 2 - 1) / ((N : ℝ) ^ 2 - 2) := div_pos hden1 hden2
  set I_gam := ∫ U : SUN N, gammaSUN N F U ∂(SUNHaar.sunHaarMeasure N)
  set I_lap := ∫ U : SUN N, (laplacianSUN N F U) ^ 2 ∂(SUNHaar.sunHaarMeasure N)
  have hstep : ((N : ℝ) / 4) * I_gam ≤ (((N : ℝ) ^ 2 - 2) / ((N : ℝ) ^ 2 - 1)) * I_lap := by
    have hsub : (1 - (1 : ℝ) / ((N : ℝ) ^ 2 - 1)) = ((N : ℝ) ^ 2 - 2) / ((N : ℝ) ^ 2 - 1) := by
      field_simp
      ring
    linarith [show (((N : ℝ) ^ 2 - 2) / ((N : ℝ) ^ 2 - 1)) * I_lap =
        I_lap - ((1 : ℝ) / ((N : ℝ) ^ 2 - 1)) * I_lap by rw [← hsub]; ring]
  have hmul := mul_le_mul_of_nonneg_left hstep hcoeff_pos.le
  have hlhs : (((N : ℝ) ^ 2 - 1) / ((N : ℝ) ^ 2 - 2)) * (((N : ℝ) / 4) * I_gam) =
      ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / (4 * ((N : ℝ) ^ 2 - 2))) * I_gam := by
    field_simp
  have hrhs : (((N : ℝ) ^ 2 - 1) / ((N : ℝ) ^ 2 - 2)) *
      ((((N : ℝ) ^ 2 - 2) / ((N : ℝ) ^ 2 - 1)) * I_lap) = I_lap := by
    field_simp
  rw [hlhs, hrhs] at hmul
  exact hmul

/-! ## 6. Canonical Gap Statement and Proof (`YM-W506`) -/

/-- **Gap YM-W506**: Exact `SU(N)` Killing form (`Ric_{g₁} = (N / 4) g₁` vs abelian `su(1)`),
    purely algebraic Bochner–Bakry–Émery `CD(N/4, N² - 1)` identity and inequality, and
    Haar-integrated Lichnerowicz inequality on `SU(N)` for all `N ≥ 2`. -/
def Stmt_SUNRicciAndBochnerGamma2 : Prop :=
  (∀ (N : ℕ), 2 ≤ N →
    (∀ c d : ChatterjeeRecursion.GellMannIndex N,
      ∑ a, ∑ b, structureConst N a b c * structureConst N a b d =
        if c = d then (N : ℝ) else 0) ∧
    (∀ (F : (Fin N → Fin N → ℂ) → ℝ), ContDiff ℝ 3 F →
      (∀ U : SUN N,
        gamma2SUN N F U = hessFrobSqSUN N F U + ((N : ℝ) / 4) * gammaSUN N F U ∧
        ((1 : ℝ) / ((N : ℝ) ^ 2 - 1)) * (laplacianSUN N F U) ^ 2 +
          ((N : ℝ) / 4) * gammaSUN N F U ≤ gamma2SUN N F U) ∧
      ((N : ℝ) * ((N : ℝ) ^ 2 - 1) / (4 * ((N : ℝ) ^ 2 - 2))) *
        ∫ U : SUN N, gammaSUN N F U ∂(SUNHaar.sunHaarMeasure N) ≤
      ∫ U : SUN N, (laplacianSUN N F U) ^ 2 ∂(SUNHaar.sunHaarMeasure N))) ∧
  (∀ X Y : Matrix (Fin 1) (Fin 1) ℂ, LoopEquations.IsInsuN X → LoopEquations.IsInsuN Y →
    X * Y - Y * X = 0)

theorem sun_ricci_and_bochner_gamma2 : Stmt_SUNRicciAndBochnerGamma2 := by
  refine ⟨fun N hN => ⟨fun c d => killingForm_gellMann (by omega) c d,
    fun F hF => ⟨fun U => gamma2SUN_bochner_and_cd hN hF U, lichnerowicz_ineq hN hF⟩⟩,
    fun X Y _ _ => AbelianObstruction.su1_abelian X Y⟩

end YangMillsMassGap.Research.BakryEmerySUN
