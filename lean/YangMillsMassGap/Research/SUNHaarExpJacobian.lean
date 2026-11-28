import YangMillsMassGap.Defs
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.BalabanSmallField
import YangMillsMassGap.Research.BalabanBlockSpin
import YangMillsMassGap.Research.AbelianObstruction
import YangMillsMassGap.Research.LatticeSchwingerDyson
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Curved `SU(N)` Exponential-Map Haar Jacobian & Small-Field Expansion (`YM-W616`)

This module formalizes the curved `SU(N)` exponential-map differential and Jacobian
`J(X) = det((1 - exp(-ad X)) / ad X)` on the Lie algebra `su(N)` using the explicit
generalized Gell-Mann basis `ChatterjeeRecursion.gellMann` and the exact Killing form
from `BakryEmerySUN` (`YM-W506`):

1. **Adjoint representation & exact Killing form**:
   - Real Gell-Mann coordinates `gellMannCoord N X a = Re(-2 Tr(T_a X))` satisfy the
     Parseval identity `∑_a (gellMannCoord N X a)² = 2 ‖X‖_F²`.
   - The real `(N² - 1) × (N² - 1)` matrix `adMatrix N X` representing `ad_X(Y) = [X, Y]`
     is skew-symmetric, traceless, and obeys the exact Killing form identity
     `Tr(adMatrix N X * adMatrix N Y) = 2 N Re Tr(X Y) = -2 N Re Tr(X† Y)` and
     `‖adMatrix N X‖_F² = 2 N ‖X‖_F²`.
   - Spectral diagonalization of `i X` yields the sharp `N`-independent commutator bound
     `‖[X, Y]‖_F ≤ √2 ‖X‖_F ‖Y‖_F`.
2. **Exact series convergence, functional identity, & Duhamel differential**:
   - The series `dExpMatrix N X = ∑' k, ((k + 1)!)⁻¹ • (-adMatrix N X)^k` and operator
     `dExpOp X Y = ∑' k, ((-1)^k / (k + 1)!) • (ad_X)^k(Y)` converge absolutely for all `X, Y`,
     satisfy `adMatrix N X * dExpMatrix N X = 1 - exp(-adMatrix N X)`, and realize the exact
     Duhamel derivative `d/dt|_{t=0} exp(X + t Y) = exp(X) * dExpOp X Y`.
3. **Small-field contraction, injectivity-ball positivity, & exact quadratic expansion**:
   - On the concrete small-field ball `‖X‖_F ≤ δ₀(N) := 1 / √(2 N)`,
     `‖dExpMatrix N X - I‖_F ≤ (3/4) √(2 N) ‖X‖_F ≤ 3/4 < 1`.
   - Unitary diagonalization of the Hermitian matrix `i · adMatrix N X` gives the exact
     eigenvalue product formula `det(dExpMatrix N X) = ∏_a sinc(μ_a / 2)` with `∑ μ_a = 0`,
     `∑ μ_a² = 2 N ‖X‖_F²`, and `|μ_a| ≤ √2 ‖X‖_F`, proving strict positivity
     `0 < det(dExpMatrix N X)` on the sharp injectivity ball `‖X‖_F < √2 π`.
   - On `‖X‖_F ≤ 1`, elementary Taylor bounds on `sinc` and `exp` prove
     `0 ≤ det(dExpMatrix N X) - (1 - (N / 12) ‖X‖_F²) ≤ (N² / 144) ‖X‖_F⁴ ≤ (N² / 144) ‖X‖_F³`,
     and strict curvature contraction `det(dExpMatrix N X) < 1` for every nonzero small `X ∈ su(N)`.
4. **Flat `U(1)` contrast**:
   - On the 1D abelian Lie algebra `u(1) = {X ∈ M₁(ℂ) | X† = -X}`, `ad X = 0`,
     `dExp_X = I`, and `det(dExp_X) = 1` identically.
-/

noncomputable section

open scoped BigOperators Matrix

namespace YangMillsMassGap.Research.SUNHaarExpJacobian

open YangMillsMassGap ChatterjeeRecursion BakryEmerySUN BalabanSmallField BalabanBlockSpin
  Filter Topology MeasureTheory

/-! ## Section 1: Real Frobenius Norm on Real Square Matrices -/

/-- Squared Frobenius norm `∑_{i,j} (M_{ij})²` on real square matrices. -/
def realFrobNormSq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, (M i j) ^ 2

/-- Frobenius norm `√(∑_{i,j} (M_{ij})²)` on real square matrices. -/
def realFrobNorm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (realFrobNormSq M)

lemma realFrobNormSq_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    0 ≤ realFrobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma realFrobNorm_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    0 ≤ realFrobNorm M :=
  Real.sqrt_nonneg _

lemma realFrobNorm_sq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    realFrobNorm M ^ 2 = realFrobNormSq M :=
  Real.sq_sqrt (realFrobNormSq_nonneg M)

lemma realFrobNorm_zero {ι : Type*} [Fintype ι] :
    realFrobNorm (0 : Matrix ι ι ℝ) = 0 := by
  simp [realFrobNorm, realFrobNormSq]

lemma realFrobNorm_neg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    realFrobNorm (-M) = realFrobNorm M := by
  unfold realFrobNorm realFrobNormSq
  simp

lemma realFrobNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (M : Matrix ι ι ℝ) :
    realFrobNorm (c • M) = |c| * realFrobNorm M := by
  unfold realFrobNorm realFrobNormSq
  have hsq : ∑ i : ι, ∑ j : ι, ((c • M) i j) ^ 2 =
      c ^ 2 * ∑ i : ι, ∑ j : ι, (M i j) ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma abs_entry_le_realFrobNorm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (i j : ι) :
    |M i j| ≤ realFrobNorm M := by
  have h1 : (M i j) ^ 2 ≤ realFrobNormSq M := by
    unfold realFrobNormSq
    have hrow : (M i j) ^ 2 ≤ ∑ j' : ι, (M i j') ^ 2 :=
      Finset.single_le_sum (fun j' _ => sq_nonneg (M i j')) (Finset.mem_univ j)
    have htot : (∑ j' : ι, (M i j') ^ 2) ≤ ∑ i' : ι, ∑ j' : ι, (M i' j') ^ 2 :=
      Finset.single_le_sum
        (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (M i' j')) (Finset.mem_univ i)
    exact le_trans hrow htot
  have h2 : |M i j| ^ 2 ≤ realFrobNorm M ^ 2 := by
    rw [sq_abs, realFrobNorm_sq]
    exact h1
  nlinarith [abs_nonneg (M i j), realFrobNorm_nonneg M]

lemma realFrobNorm_add_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    realFrobNorm (A + B) ≤ realFrobNorm A + realFrobNorm B := by
  have hcs_sq : (∑ p : ι × ι, |A p.1 p.2| * |B p.1 p.2|) ^ 2 ≤
      (∑ p : ι × ι, |A p.1 p.2| ^ 2) * (∑ p : ι × ι, |B p.1 p.2| ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (ι × ι)))
      (f := fun p : ι × ι => |A p.1 p.2|) (g := fun p : ι × ι => |B p.1 p.2|)
  have hA : (∑ p : ι × ι, |A p.1 p.2| ^ 2) = realFrobNormSq A := by
    simp_rw [sq_abs]
    exact Fintype.sum_prod_type (fun p : ι × ι => (A p.1 p.2) ^ 2)
  have hB : (∑ p : ι × ι, |B p.1 p.2| ^ 2) = realFrobNormSq B := by
    simp_rw [sq_abs]
    exact Fintype.sum_prod_type (fun p : ι × ι => (B p.1 p.2) ^ 2)
  rw [hA, hB, ← realFrobNorm_sq A, ← realFrobNorm_sq B, ← mul_pow] at hcs_sq
  have hcs : ∑ p : ι × ι, |A p.1 p.2| * |B p.1 p.2| ≤ realFrobNorm A * realFrobNorm B := by
    have hnn1 : 0 ≤ ∑ p : ι × ι, |A p.1 p.2| * |B p.1 p.2| :=
      Finset.sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hnn2 : 0 ≤ realFrobNorm A * realFrobNorm B :=
      mul_nonneg (realFrobNorm_nonneg A) (realFrobNorm_nonneg B)
    nlinarith
  have hsq : realFrobNorm (A + B) ^ 2 ≤ (realFrobNorm A + realFrobNorm B) ^ 2 := by
    rw [realFrobNorm_sq]
    have h1 : realFrobNormSq (A + B) ≤ ∑ i : ι, ∑ j : ι, (|A i j| + |B i j|) ^ 2 := by
      unfold realFrobNormSq
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have htri : |A i j + B i j| ≤ |A i j| + |B i j| := abs_add_le _ _
      have := pow_le_pow_left₀ (abs_nonneg _) htri 2
      simpa [sq_abs] using this
    have h2 : ∑ i : ι, ∑ j : ι, (|A i j| + |B i j|) ^ 2 =
        realFrobNormSq A + 2 * (∑ p : ι × ι, |A p.1 p.2| * |B p.1 p.2|) + realFrobNormSq B := by
      rw [Fintype.sum_prod_type]
      unfold realFrobNormSq
      have hexp : ∀ i : ι, ∑ j : ι, (|A i j| + |B i j|) ^ 2 =
          (∑ j : ι, (A i j) ^ 2) + 2 * (∑ j : ι, |A i j| * |B i j|) +
          (∑ j : ι, (B i j) ^ 2) := by
        intro i
        simp only [add_sq, sq_abs, Finset.sum_add_distrib, Finset.mul_sum]
        have hm : ∀ j : ι, 2 * |A i j| * |B i j| = 2 * (|A i j| * |B i j|) := fun _ => by ring
        simp only [hm]
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← realFrobNorm_sq A, ← realFrobNorm_sq B] at h2
    linarith
  nlinarith [realFrobNorm_nonneg (A + B), realFrobNorm_nonneg A, realFrobNorm_nonneg B]

lemma realFrobNorm_sum_le {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → Matrix ι ι ℝ) :
    realFrobNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, realFrobNorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realFrobNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [realFrobNorm_add_le (f a) (∑ k ∈ s, f k)]

lemma realFrobNorm_mul_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    realFrobNorm (A * B) ≤ realFrobNorm A * realFrobNorm B := by
  have hsq : realFrobNormSq (A * B) ≤ realFrobNormSq A * realFrobNormSq B := by
    unfold realFrobNormSq
    have hentry : ∀ i j : ι,
        ((A * B) i j) ^ 2 ≤ (∑ k : ι, (A i k) ^ 2) * (∑ k : ι, (B k j) ^ 2) := by
      intro i j
      rw [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
    calc ∑ i : ι, ∑ j : ι, ((A * B) i j) ^ 2
        ≤ ∑ i : ι, ∑ j : ι, (∑ k : ι, (A i k) ^ 2) * (∑ k : ι, (B k j) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = (∑ i : ι, ∑ k : ι, (A i k) ^ 2) * (∑ j : ι, ∑ k : ι, (B k j) ^ 2) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : ι, ∑ k : ι, (A i k) ^ 2) * (∑ k : ι, ∑ j : ι, (B k j) ^ 2) := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k => (B k j) ^ 2)]
  rw [← realFrobNorm_sq (A * B), ← realFrobNorm_sq A, ← realFrobNorm_sq B, ← mul_pow] at hsq
  nlinarith [realFrobNorm_nonneg (A * B), mul_nonneg (realFrobNorm_nonneg A) (realFrobNorm_nonneg B)]

lemma realFrobNorm_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ∀ k : ℕ, 1 ≤ k → realFrobNorm (A ^ k) ≤ realFrobNorm A ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ, pow_succ]
    calc realFrobNorm (A ^ (k + 1) * A)
        ≤ realFrobNorm (A ^ (k + 1)) * realFrobNorm A := realFrobNorm_mul_le _ _
      _ ≤ realFrobNorm A ^ (k + 1) * realFrobNorm A :=
          mul_le_mul_of_nonneg_right (realFrobNorm_pow_le A (k + 1) (Nat.succ_pos k))
            (realFrobNorm_nonneg A)

lemma continuous_realFrobNorm {ι : Type*} [Fintype ι] :
    Continuous (realFrobNorm (ι := ι)) := by
  unfold realFrobNorm realFrobNormSq
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => ?_
  have hentry : Continuous (fun M : Matrix ι ι ℝ => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact hentry.pow 2

/-! ## Section 2: Gell-Mann Coordinates, `adMatrix`, and Exact Killing Form -/

/-- Real coordinate of `X` along the generalized Gell-Mann generator `T_a = gellMann N a`,
    normalized by the `g₁`-inner product `g₁(Y, Z) = -2 Re Tr(Y Z)`. -/
def gellMannCoord (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) (a : GellMannIndex N) : ℝ :=
  (-2 * Matrix.trace (gellMann N a * X)).re

/-- Matrix commutator adjoint operator `ad_X(Y) = [X, Y] = X Y - Y X`. -/
def adOp {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  X * Y - Y * X

/-- Iterated adjoint operator `(ad_X)^k(Y)`. -/
def adIter {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    ℕ → Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ
  | 0, Y => Y
  | k + 1, Y => adOp X (adIter X k Y)

/-- Real `(N² - 1) × (N² - 1)` matrix of `ad_X` in the orthonormal Gell-Mann basis `gellMann N`:
    entry `(c, b)` is the `c`-th coordinate of `[X, T_b]`. -/
def adMatrix (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (GellMannIndex N) (GellMannIndex N) ℝ :=
  Matrix.of fun c b => gellMannCoord N (adOp X (gellMann N b)) c

lemma ofReal_gellMannCoord {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (a : GellMannIndex N) :
    ((gellMannCoord N X a : ℝ) : ℂ) = -2 * Matrix.trace (gellMann N a * X) := by
  unfold gellMannCoord
  have hre := trace_mul_eq_re_of_isInsuN (gellMann_isInsuN N a) hX
  have hmul : (-2 * Matrix.trace (gellMann N a * X)).re =
      -2 * (Matrix.trace (gellMann N a * X)).re := by
    have h2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.re_ofReal_mul]
  rw [hmul, Complex.ofReal_mul, hre]
  norm_num

lemma eq_sum_gellMannCoord {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    X = ∑ a : GellMannIndex N, gellMannCoord N X a • gellMann N a := by
  conv_lhs => rw [gellMann_complete X hX]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_smul_eq_ofReal_smul, ofReal_gellMannCoord hX a]

lemma isInsuN_sum_real_smul_gellMann (N : ℕ) (v : GellMannIndex N → ℝ) :
    LoopEquations.IsInsuN (∑ a : GellMannIndex N, v a • gellMann N a) := by
  constructor
  · rw [star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_smul_eq_ofReal_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
      (gellMann_isInsuN N a).1, smul_neg]
  · rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [real_smul_eq_ofReal_smul, Matrix.trace_smul, (gellMann_isInsuN N a).2, smul_zero]

lemma gellMannCoord_sum_real_smul (N : ℕ) (v : GellMannIndex N → ℝ) (c : GellMannIndex N) :
    gellMannCoord N (∑ a : GellMannIndex N, v a • gellMann N a) c = v c := by
  apply Complex.ofReal_injective
  rw [ofReal_gellMannCoord (isInsuN_sum_real_smul_gellMann N v) c]
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  have hterm : ∀ a : GellMannIndex N,
      -2 * Matrix.trace (gellMann N c * (v a • gellMann N a)) =
        if c = a then (v a : ℂ) else 0 := by
    intro a
    rw [real_smul_eq_ofReal_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_gellMann]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

/-- Exact Gell-Mann Parseval pairing:
    `∑_a x_a y_a = -2 Re Tr(X Y) = 2 Re Tr(X Y†)` for `X, Y ∈ su(N)`. -/
lemma sum_gellMannCoord_mul {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    ∑ a : GellMannIndex N, gellMannCoord N X a * gellMannCoord N Y a =
      -2 * (Matrix.trace (X * Y)).re := by
  apply Complex.ofReal_injective
  have htr : Matrix.trace (X * Y) =
      -(1 / 2 : ℂ) * ∑ a : GellMannIndex N,
        ((gellMannCoord N X a : ℝ) : ℂ) * ((gellMannCoord N Y a : ℝ) : ℂ) := by
    conv_lhs => rw [eq_sum_gellMannCoord hX, eq_sum_gellMannCoord hY]
    rw [Finset.sum_mul, Matrix.trace_sum]
    have h1 : ∀ a : GellMannIndex N,
        Matrix.trace ((gellMannCoord N X a • gellMann N a) *
            ∑ b : GellMannIndex N, gellMannCoord N Y b • gellMann N b) =
          -(1 / 2 : ℂ) * (((gellMannCoord N X a : ℝ) : ℂ) * ((gellMannCoord N Y a : ℝ) : ℂ)) := by
      intro a
      rw [Finset.mul_sum, Matrix.trace_sum]
      have h2 : ∀ b : GellMannIndex N,
          Matrix.trace ((gellMannCoord N X a • gellMann N a) *
              (gellMannCoord N Y b • gellMann N b)) =
            if a = b then
              -(1 / 2 : ℂ) * (((gellMannCoord N X a : ℝ) : ℂ) * ((gellMannCoord N Y b : ℝ) : ℂ))
            else 0 := by
        intro b
        rw [real_smul_eq_ofReal_smul, real_smul_eq_ofReal_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, trace_gellMann]
        split_ifs <;> ring
      simp_rw [h2]
      simp
    simp_rw [h1, ← Finset.mul_sum]
  have hre := trace_mul_eq_re_of_isInsuN hX hY
  push_cast
  rw [hre, htr]
  ring

/-- Exact Gell-Mann norm identity: `∑_a (gellMannCoord N X a)² = 2 ‖X‖_F²`. -/
lemma sum_gellMannCoord_sq {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    ∑ a : GellMannIndex N, (gellMannCoord N X a) ^ 2 = 2 * frobNormSq X := by
  have h1 := sum_gellMannCoord_mul hX hX
  have hsq : ∑ a : GellMannIndex N, (gellMannCoord N X a) ^ 2 =
      ∑ a : GellMannIndex N, gellMannCoord N X a * gellMannCoord N X a :=
    Finset.sum_congr rfl fun a _ => sq _
  rw [hsq, h1, frobNormSq_eq_re_trace_mul_star, hX.1, Matrix.mul_neg, Matrix.trace_neg,
    Complex.neg_re]
  ring

/-- Expansion of `adMatrix N X` in terms of `BakryEmerySUN.structureConst`. -/
lemma adMatrix_eq_sum_structureConst {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (c b : GellMannIndex N) :
    adMatrix N X c b =
      ∑ a : GellMannIndex N, gellMannCoord N X a * structureConst N a b c := by
  apply Complex.ofReal_injective
  have hcomm : LoopEquations.IsInsuN (adOp X (gellMann N b)) :=
    comm_isInsuN hX (gellMann_isInsuN N b)
  change ((gellMannCoord N (adOp X (gellMann N b)) c : ℝ) : ℂ) = _
  rw [ofReal_gellMannCoord hcomm c]
  conv_lhs => unfold adOp; rw [eq_sum_gellMannCoord hX]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Matrix.trace_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ofReal_structureConst, real_smul_eq_ofReal_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Skew-symmetry of the adjoint matrix `(adMatrix N X)ᵀ = -adMatrix N X` for `X ∈ su(N)`. -/
theorem adMatrix_transpose {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    (adMatrix N X)ᵀ = -(adMatrix N X) := by
  ext c b
  rw [Matrix.transpose_apply, Matrix.neg_apply,
    adMatrix_eq_sum_structureConst hX b c, adMatrix_eq_sum_structureConst hX c b,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hanti : structureConst N a c b = -structureConst N a b c := by
    rw [← structureConst_cyclic, structureConst_antisymm_left, structureConst_cyclic]
  rw [hanti]
  ring

/-- Every diagonal entry of `adMatrix N X` vanishes, hence `Tr(adMatrix N X) = 0`. -/
theorem trace_adMatrix {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    Matrix.trace (adMatrix N X) = 0 := by
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_eq_zero fun c _ => ?_
  have hsk := congrFun (congrFun (adMatrix_transpose hX) c) c
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
  linarith

/-- Action of `adOp X` in Gell-Mann coordinates equals matrix-vector multiplication by `adMatrix N X`. -/
theorem gellMannCoord_adOp {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    gellMannCoord N (adOp X Y) = (adMatrix N X).mulVec (gellMannCoord N Y) := by
  funext c
  apply Complex.ofReal_injective
  have hcomm : LoopEquations.IsInsuN (adOp X Y) := comm_isInsuN hX hY
  rw [ofReal_gellMannCoord hcomm c]
  conv_lhs => unfold adOp; rw [eq_sum_gellMannCoord hY]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Matrix.trace_sum, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcb : ((adMatrix N X c b : ℝ) : ℂ) =
      -2 * Matrix.trace (gellMann N c * (X * gellMann N b - gellMann N b * X)) :=
    ofReal_gellMannCoord (comm_isInsuN hX (gellMann_isInsuN N b)) c
  rw [hcb, real_smul_eq_ofReal_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

lemma adIter_isInsuN {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    ∀ k : ℕ, LoopEquations.IsInsuN (adIter X k Y)
  | 0 => hY
  | k + 1 => comm_isInsuN hX (adIter_isInsuN hX hY k)

lemma gellMannCoord_adIter {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    ∀ k : ℕ, gellMannCoord N (adIter X k Y) =
      (adMatrix N X ^ k).mulVec (gellMannCoord N Y)
  | 0 => by simp [adIter]
  | k + 1 => by
    change gellMannCoord N (adOp X (adIter X k Y)) = _
    rw [gellMannCoord_adOp hX (adIter_isInsuN hX hY k), gellMannCoord_adIter hX hY k,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- **Exact Killing Form Identity for `SU(N)`**:
    `Tr(ad_X ad_Y) = 2 N Re Tr(X Y)` for all `N ≥ 1` and `X, Y ∈ su(N)`. -/
theorem trace_adMatrix_mul {N : ℕ} (hN : 1 ≤ N) {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    Matrix.trace (adMatrix N X * adMatrix N Y) =
      2 * (N : ℝ) * (Matrix.trace (X * Y)).re := by
  have htr : Matrix.trace (adMatrix N X * adMatrix N Y) =
      -∑ c : GellMannIndex N, ∑ b : GellMannIndex N, adMatrix N X c b * adMatrix N Y c b := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    have hsk := congrFun (congrFun (adMatrix_transpose hY) c) b
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
    rw [hsk]
    ring
  rw [htr]
  have hexp : ∑ c : GellMannIndex N, ∑ b : GellMannIndex N,
        adMatrix N X c b * adMatrix N Y c b =
      (N : ℝ) * ∑ a : GellMannIndex N, gellMannCoord N X a * gellMannCoord N Y a := by
    simp_rw [adMatrix_eq_sum_structureConst hX, adMatrix_eq_sum_structureConst hY]
    have hmul : ∀ c b : GellMannIndex N,
        (∑ a : GellMannIndex N, gellMannCoord N X a * structureConst N a b c) *
        (∑ a' : GellMannIndex N, gellMannCoord N Y a' * structureConst N a' b c) =
        ∑ a : GellMannIndex N, ∑ a' : GellMannIndex N,
          (gellMannCoord N X a * gellMannCoord N Y a') *
            (structureConst N b c a * structureConst N b c a') := by
      intro c b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← structureConst_cyclic N a b c, ← structureConst_cyclic N a' b c]
      ring
    simp_rw [hmul]
    have hswap :
        ∑ c : GellMannIndex N, ∑ b : GellMannIndex N,
          ∑ a : GellMannIndex N, ∑ a' : GellMannIndex N,
            (gellMannCoord N X a * gellMannCoord N Y a') *
              (structureConst N b c a * structureConst N b c a') =
        ∑ a : GellMannIndex N, ∑ a' : GellMannIndex N,
          (gellMannCoord N X a * gellMannCoord N Y a') *
            (∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
              structureConst N b c a * structureConst N b c a') := by
      calc ∑ c, ∑ b, ∑ a, ∑ a',
              (gellMannCoord N X a * gellMannCoord N Y a') *
                (structureConst N b c a * structureConst N b c a')
          = ∑ c, ∑ a, ∑ b, ∑ a',
              (gellMannCoord N X a * gellMannCoord N Y a') *
                (structureConst N b c a * structureConst N b c a') :=
              Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ a, ∑ c, ∑ b, ∑ a',
              (gellMannCoord N X a * gellMannCoord N Y a') *
                (structureConst N b c a * structureConst N b c a') := Finset.sum_comm
        _ = ∑ a, ∑ c, ∑ a', ∑ b,
              (gellMannCoord N X a * gellMannCoord N Y a') *
                (structureConst N b c a * structureConst N b c a') :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ a, ∑ a', ∑ c, ∑ b,
              (gellMannCoord N X a * gellMannCoord N Y a') *
                (structureConst N b c a * structureConst N b c a') :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a, ∑ a', ∑ b, ∑ c,
              (gellMannCoord N X a * gellMannCoord N Y a') *
                (structureConst N b c a * structureConst N b c a') :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
              simp_rw [← Finset.mul_sum]
    rw [hswap]
    simp_rw [killingForm_gellMann hN]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_ite, mul_zero]
    ring
  rw [hexp, sum_gellMannCoord_mul hX hY]
  ring

theorem trace_adMatrix_mul_star {N : ℕ} (hN : 1 ≤ N) {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    Matrix.trace (adMatrix N X * adMatrix N Y) =
      -2 * (N : ℝ) * (Matrix.trace (X * star Y)).re := by
  rw [trace_adMatrix_mul hN hX hY, hY.1, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  ring

theorem trace_adMatrix_sq {N : ℕ} (hN : 1 ≤ N) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    Matrix.trace (adMatrix N X * adMatrix N X) = -2 * (N : ℝ) * frobNormSq X := by
  rw [trace_adMatrix_mul_star hN hX hX, frobNormSq_eq_re_trace_mul_star]

theorem realFrobNormSq_adMatrix {N : ℕ} (hN : 1 ≤ N) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    realFrobNormSq (adMatrix N X) = 2 * (N : ℝ) * frobNormSq X := by
  have htr : Matrix.trace (adMatrix N X * adMatrix N X) = -realFrobNormSq (adMatrix N X) := by
    unfold realFrobNormSq Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    have hsk := congrFun (congrFun (adMatrix_transpose hX) c) b
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
    rw [hsk]
    ring
  linarith [trace_adMatrix_sq hN hX]

theorem realFrobNorm_adMatrix {N : ℕ} (hN : 1 ≤ N) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    realFrobNorm (adMatrix N X) = Real.sqrt (2 * (N : ℝ)) * frobNorm X := by
  unfold realFrobNorm frobNorm
  rw [realFrobNormSq_adMatrix hN hX, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]

/-! ## Section 3: Sharp `N`-Independent Commutator Bound `‖[X, Y]‖_F ≤ √2 ‖X‖_F ‖Y‖_F` -/

lemma frobNormSq_conj_unitary {N : ℕ} (V : Matrix.unitaryGroup (Fin N) ℂ)
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (star (V : Matrix (Fin N) (Fin N) ℂ) * Y * (V : Matrix (Fin N) (Fin N) ℂ)) =
      frobNormSq Y := by
  have hV1 : (V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem V.2
  have hV2 : star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem V.2
  rw [frobNormSq_eq_re_trace_mul_star, frobNormSq_eq_re_trace_mul_star]
  congr 1
  rw [star_mul, star_mul, star_star]
  calc Matrix.trace ((star (V : Matrix (Fin N) (Fin N) ℂ) * Y * (V : Matrix (Fin N) (Fin N) ℂ)) *
        (star (V : Matrix (Fin N) (Fin N) ℂ) * (star Y * (V : Matrix (Fin N) (Fin N) ℂ))))
      = Matrix.trace (star (V : Matrix (Fin N) (Fin N) ℂ) * Y *
          ((V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ)) *
          star Y * (V : Matrix (Fin N) (Fin N) ℂ)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((star (V : Matrix (Fin N) (Fin N) ℂ) * (Y * star Y)) *
          (V : Matrix (Fin N) (Fin N) ℂ)) := by
          rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((V : Matrix (Fin N) (Fin N) ℂ) *
          (star (V : Matrix (Fin N) (Fin N) ℂ) * (Y * star Y))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ)) *
          (Y * star Y)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Y * star Y) := by rw [hV1, Matrix.one_mul]

/-- Sharp `N`-independent Hilbert–Schmidt commutator bound for `X ∈ su(N)`:
    `‖[X, Y]‖_F² ≤ 2 ‖X‖_F² ‖Y‖_F²`. -/
theorem frobNormSq_adOp_le {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (adOp X Y) ≤ 2 * frobNormSq X * frobNormSq Y := by
  set H : Matrix (Fin N) (Fin N) ℂ := Complex.I • X with hHdef
  have hH : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hHdef, Matrix.conjTranspose_smul]
    have hXs : Matrix.conjTranspose X = -X := hX.1
    rw [hXs]
    simp [smul_neg]
  set V := hH.eigenvectorUnitary
  set ev : Fin N → ℝ := hH.eigenvalues
  set lam : Fin N → ℂ := RCLike.ofReal ∘ ev
  have hspec : H = (V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal lam *
      star (V : Matrix (Fin N) (Fin N) ℂ) := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hVu : star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem V.2
  have hVu' : (V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem V.2
  have hfrobX : frobNormSq X = ∑ k : Fin N, (ev k) ^ 2 := by
    rw [frobNormSq_eq_re_trace_mul_star]
    have hXstar : X * star X = H * H := by
      rw [hX.1, hHdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
      simp
    have hHH : H * H = (V : Matrix (Fin N) (Fin N) ℂ) *
        (Matrix.diagonal lam * Matrix.diagonal lam) * star (V : Matrix (Fin N) (Fin N) ℂ) := by
      calc H * H
          = ((V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal lam *
              star (V : Matrix (Fin N) (Fin N) ℂ)) *
            ((V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal lam *
              star (V : Matrix (Fin N) (Fin N) ℂ)) := by rw [← hspec]
        _ = (V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal lam *
              (star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)) *
              Matrix.diagonal lam * star (V : Matrix (Fin N) (Fin N) ℂ) := by
                simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr : Matrix.trace (H * H) = Matrix.trace (Matrix.diagonal lam * Matrix.diagonal lam) := by
      rw [hHH, Matrix.trace_mul_cycle, hVu, Matrix.one_mul]
    rw [hXstar, htr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [lam, sq]
  have hXeq : X = (V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal ((-Complex.I) • lam) *
      star (V : Matrix (Fin N) (Fin N) ℂ) := by
    have h1 : X = (-Complex.I) • H := by rw [hHdef, smul_smul]; simp
    rw [h1, hspec, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  set Yt : Matrix (Fin N) (Fin N) ℂ :=
    star (V : Matrix (Fin N) (Fin N) ℂ) * Y * (V : Matrix (Fin N) (Fin N) ℂ)
  have hYt_norm : frobNormSq Yt = frobNormSq Y := frobNormSq_conj_unitary V Y
  have hconj_ad :
      star (V : Matrix (Fin N) (Fin N) ℂ) * adOp X Y * (V : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal ((-Complex.I) • lam) * Yt - Yt * Matrix.diagonal ((-Complex.I) • lam) := by
    unfold adOp
    rw [Matrix.mul_sub, Matrix.sub_mul, hXeq]
    have h1 : star (V : Matrix (Fin N) (Fin N) ℂ) *
        ((V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal ((-Complex.I) • lam) *
          star (V : Matrix (Fin N) (Fin N) ℂ) * Y) * (V : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.diagonal ((-Complex.I) • lam) * Yt := by
      simp only [Yt, ← Matrix.mul_assoc, hVu, Matrix.one_mul]
    have h2 : star (V : Matrix (Fin N) (Fin N) ℂ) *
        (Y * ((V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal ((-Complex.I) • lam) *
          star (V : Matrix (Fin N) (Fin N) ℂ))) * (V : Matrix (Fin N) (Fin N) ℂ) =
        Yt * Matrix.diagonal ((-Complex.I) • lam) := by
      calc star (V : Matrix (Fin N) (Fin N) ℂ) *
            (Y * ((V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal ((-Complex.I) • lam) *
              star (V : Matrix (Fin N) (Fin N) ℂ))) * (V : Matrix (Fin N) (Fin N) ℂ)
          = (star (V : Matrix (Fin N) (Fin N) ℂ) * Y * (V : Matrix (Fin N) (Fin N) ℂ)) *
              Matrix.diagonal ((-Complex.I) • lam) *
              (star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)) := by
              simp only [Matrix.mul_assoc]
        _ = Yt * Matrix.diagonal ((-Complex.I) • lam) := by rw [hVu, Matrix.mul_one]
    rw [h1, h2]
  rw [← frobNormSq_conj_unitary V (adOp X Y), hconj_ad, ← hYt_norm]
  unfold frobNormSq
  have hdiff_le : ∀ j k : Fin N, (ev j - ev k) ^ 2 ≤ 2 * frobNormSq X := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp [frobNormSq_nonneg]
    · have hpair : (ev j) ^ 2 + (ev k) ^ 2 ≤ frobNormSq X := by
        rw [hfrobX]
        have hsub : ({j, k} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => sq_nonneg (ev m)
        rwa [Finset.sum_pair hjk] at hsum
      nlinarith [sq_nonneg (ev j + ev k)]
  calc ∑ j : Fin N, ∑ k : Fin N,
          ‖(Matrix.diagonal ((-Complex.I) • lam) * Yt -
            Yt * Matrix.diagonal ((-Complex.I) • lam)) j k‖ ^ 2
      = ∑ j : Fin N, ∑ k : Fin N, (ev j - ev k) ^ 2 * ‖Yt j k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Pi.smul_apply, smul_eq_mul, lam, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        have hfac : (-Complex.I * (ev j : ℂ)) * Yt j k - Yt j k * (-Complex.I * (ev k : ℂ)) =
            (-Complex.I) * ((ev j - ev k : ℝ) : ℂ) * Yt j k := by
          push_cast; ring
        rw [hfac, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    _ ≤ ∑ j : Fin N, ∑ k : Fin N, (2 * frobNormSq X) * ‖Yt j k‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_right (hdiff_le j k) (sq_nonneg _)
    _ = 2 * frobNormSq X * ∑ j : Fin N, ∑ k : Fin N, ‖Yt j k‖ ^ 2 := by
        simp only [← Finset.mul_sum]

lemma frobNorm_adOp_le {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (adOp X Y) ≤ Real.sqrt 2 * frobNorm X * frobNorm Y := by
  have hsq : frobNorm (adOp X Y) ^ 2 ≤ (Real.sqrt 2 * frobNorm X * frobNorm Y) ^ 2 := by
    rw [frobNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      frobNorm_sq, frobNorm_sq]
    exact frobNormSq_adOp_le hX Y
  nlinarith [frobNorm_nonneg (adOp X Y),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (frobNorm_nonneg X)) (frobNorm_nonneg Y)]

lemma frobNorm_adIter_le {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (Y : Matrix (Fin N) (Fin N) ℂ) :
    ∀ k : ℕ, frobNorm (adIter X k Y) ≤ (Real.sqrt 2 * frobNorm X) ^ k * frobNorm Y
  | 0 => by simp [adIter]
  | k + 1 => by
    change frobNorm (adOp X (adIter X k Y)) ≤ _
    calc frobNorm (adOp X (adIter X k Y))
        ≤ Real.sqrt 2 * frobNorm X * frobNorm (adIter X k Y) := frobNorm_adOp_le hX _
      _ ≤ Real.sqrt 2 * frobNorm X * ((Real.sqrt 2 * frobNorm X) ^ k * frobNorm Y) :=
          mul_le_mul_of_nonneg_left (frobNorm_adIter_le hX Y k)
            (mul_nonneg (Real.sqrt_nonneg 2) (frobNorm_nonneg X))
      _ = (Real.sqrt 2 * frobNorm X) ^ (k + 1) * frobNorm Y := by rw [pow_succ']; ring

lemma sum_sq_mulVec_adMatrix_le {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (v : GellMannIndex N → ℝ) :
    ∑ c : GellMannIndex N, ((adMatrix N X).mulVec v c) ^ 2 ≤
      2 * frobNormSq X * ∑ b : GellMannIndex N, (v b) ^ 2 := by
  let Y : Matrix (Fin N) (Fin N) ℂ := ∑ b : GellMannIndex N, v b • gellMann N b
  have hY : LoopEquations.IsInsuN Y := isInsuN_sum_real_smul_gellMann N v
  have hcoord : gellMannCoord N Y = v := funext (gellMannCoord_sum_real_smul N v)
  have hnormY : ∑ b : GellMannIndex N, (v b) ^ 2 = 2 * frobNormSq Y := by
    rw [← hcoord]; exact sum_gellMannCoord_sq hY
  have had : gellMannCoord N (adOp X Y) = (adMatrix N X).mulVec v := by
    rw [gellMannCoord_adOp hX hY, hcoord]
  have hnormAd : ∑ c : GellMannIndex N, ((adMatrix N X).mulVec v c) ^ 2 =
      2 * frobNormSq (adOp X Y) := by
    rw [← had]; exact sum_gellMannCoord_sq (comm_isInsuN hX hY)
  rw [hnormAd, hnormY]
  have := frobNormSq_adOp_le hX Y
  linarith

/-- Complexification of `adMatrix N X`. -/
def adMatrixC (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (GellMannIndex N) (GellMannIndex N) ℂ :=
  (adMatrix N X).map Complex.ofReal

lemma sum_normSq_mulVec_adMatrixC_le {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (v : GellMannIndex N → ℂ) :
    ∑ c : GellMannIndex N, ‖(adMatrixC N X).mulVec v c‖ ^ 2 ≤
      2 * frobNormSq X * ∑ b : GellMannIndex N, ‖v b‖ ^ 2 := by
  let u : GellMannIndex N → ℝ := fun b => (v b).re
  let w : GellMannIndex N → ℝ := fun b => (v b).im
  have hre : ∀ c : GellMannIndex N,
      ((adMatrixC N X).mulVec v c).re = (adMatrix N X).mulVec u c := by
    intro c
    simp only [adMatrixC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum,
      Complex.re_ofReal_mul, u]
  have him : ∀ c : GellMannIndex N,
      ((adMatrixC N X).mulVec v c).im = (adMatrix N X).mulVec w c := by
    intro c
    simp only [adMatrixC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum,
      Complex.im_ofReal_mul, w]
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp_rw [hnorm, hre, him, Finset.sum_add_distrib]
  have hu := sum_sq_mulVec_adMatrix_le hX u
  have hw := sum_sq_mulVec_adMatrix_le hX w
  linarith

/-! ## Section 4: `dExpMatrix` and `dExpOp` Series Convergence, Functional Equation, and Contraction -/

/-- `k`-th term of the exponential-differential power series `((k + 1)!)⁻¹ (-ad_X)^k` on
    Gell-Mann coordinate space. -/
def dExpTerm (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    Matrix (GellMannIndex N) (GellMannIndex N) ℝ :=
  (((k + 1).factorial : ℝ)⁻¹) • (-(adMatrix N X)) ^ k

/-- Linear operator matrix `dExp_X = ∑_{k=0}^∞ ((k + 1)!)⁻¹ (-ad_X)^k` in the Gell-Mann basis. -/
def dExpMatrix (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (GellMannIndex N) (GellMannIndex N) ℝ :=
  ∑' k : ℕ, dExpTerm N X k

/-- `k`-th term of `dExp_X(Y)` on `M_N(ℂ)`. -/
def dExpOpTerm {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) : ℝ) • adIter X k Y

/-- Linear operator `dExp_X(Y) = ∑_{k=0}^∞ ((-1)^k / (k + 1)!) (ad_X)^k(Y)` on `M_N(ℂ)`. -/
def dExpOp {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑' k : ℕ, dExpOpTerm X Y k

lemma summable_expSeries_realMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • A ^ n) := by
  refine (Pi.summable (f := fun n : ℕ => fun i j : ι =>
    (((n.factorial : ℝ)⁻¹) • A ^ n) i j)).mpr fun i => ?_
  refine (Pi.summable (f := fun n : ℕ => fun j : ι =>
    (((n.factorial : ℝ)⁻¹) • A ^ n) i j)).mpr fun j => ?_
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded
    (g := fun k : ℕ => realFrobNorm A ^ (k + 1) / ((k + 1).factorial : ℝ))
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (realFrobNorm A))) ?_
  intro k
  rw [Real.norm_eq_abs]
  calc |((((k + 1).factorial : ℝ)⁻¹) • A ^ (k + 1)) i j|
      ≤ realFrobNorm ((((k + 1).factorial : ℝ)⁻¹) • A ^ (k + 1)) :=
        abs_entry_le_realFrobNorm _ i j
    _ = |(((k + 1).factorial : ℝ)⁻¹)| * realFrobNorm (A ^ (k + 1)) := realFrobNorm_smul _ _
    _ = (((k + 1).factorial : ℝ)⁻¹) * realFrobNorm (A ^ (k + 1)) := by
        rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    _ ≤ (((k + 1).factorial : ℝ)⁻¹) * realFrobNorm A ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (realFrobNorm_pow_le A (k + 1) (Nat.succ_pos k))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = realFrobNorm A ^ (k + 1) / ((k + 1).factorial : ℝ) := by rw [div_eq_inv_mul]

lemma tendsto_truncSum_exp_realMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, ((n.factorial : ℝ)⁻¹) • A ^ n)
      atTop (nhds (NormedSpace.exp A)) := by
  have hexp : NormedSpace.exp A = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • A ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix ι ι ℝ)) A
  rw [hexp]
  exact (summable_expSeries_realMatrix A).hasSum.tendsto_sum_nat

/-- Exact convergence of the matrix power series `dExpTerm N X` for every `X`. -/
theorem summable_dExpTerm (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    Summable (dExpTerm N X) := by
  set A := -(adMatrix N X)
  refine (Pi.summable (f := fun k : ℕ => fun i j : GellMannIndex N =>
    dExpTerm N X k i j)).mpr fun i => ?_
  refine (Pi.summable (f := fun k : ℕ => fun j : GellMannIndex N =>
    dExpTerm N X k i j)).mpr fun j => ?_
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded
    (g := fun k : ℕ => realFrobNorm A ^ (k + 1) / ((k + 1).factorial : ℝ))
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (realFrobNorm A))) ?_
  intro k
  rw [Real.norm_eq_abs]
  have hfac_le : ((k + 1).factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : k + 1 ≤ k + 2)
  have hinv_le : (((k + 2).factorial : ℝ)⁻¹) ≤ (((k + 1).factorial : ℝ)⁻¹) :=
    inv_anti₀ (by positivity) hfac_le
  calc |dExpTerm N X (k + 1) i j|
      ≤ realFrobNorm (dExpTerm N X (k + 1)) := abs_entry_le_realFrobNorm _ i j
    _ = |(((k + 2).factorial : ℝ)⁻¹)| * realFrobNorm (A ^ (k + 1)) := by
        unfold dExpTerm; exact realFrobNorm_smul _ _
    _ = (((k + 2).factorial : ℝ)⁻¹) * realFrobNorm (A ^ (k + 1)) := by
        rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    _ ≤ (((k + 1).factorial : ℝ)⁻¹) * realFrobNorm A ^ (k + 1) :=
        mul_le_mul hinv_le (realFrobNorm_pow_le A (k + 1) (Nat.succ_pos k))
          (realFrobNorm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = realFrobNorm A ^ (k + 1) / ((k + 1).factorial : ℝ) := by rw [div_eq_inv_mul]

lemma tendsto_truncSum_dExpMatrix (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, dExpTerm N X k)
      atTop (nhds (dExpMatrix N X)) :=
  (summable_dExpTerm N X).hasSum.tendsto_sum_nat

/-- Exact convergence of the operator series `dExpOpTerm X Y` for arbitrary matrices `X, Y`. -/
theorem summable_dExpOpTerm {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Summable (dExpOpTerm X Y) := by
  have hstep : ∀ k : ℕ, frobNorm (adIter X k Y) ≤ (2 * frobNorm X) ^ k * frobNorm Y := by
    intro k
    induction k with
    | zero => simp [adIter]
    | succ k ih =>
      change frobNorm (X * adIter X k Y - adIter X k Y * X) ≤ _
      have htri := frobNorm_sub_le (X * adIter X k Y) (adIter X k Y * X)
      have hm1 := frobNorm_mul_le X (adIter X k Y)
      have hm2 := frobNorm_mul_le (adIter X k Y) X
      have h2x : 0 ≤ 2 * frobNorm X := mul_nonneg (by norm_num) (frobNorm_nonneg X)
      have hle : frobNorm (X * adIter X k Y - adIter X k Y * X) ≤
          2 * frobNorm X * frobNorm (adIter X k Y) := by linarith
      calc frobNorm (X * adIter X k Y - adIter X k Y * X)
          ≤ 2 * frobNorm X * frobNorm (adIter X k Y) := hle
        _ ≤ 2 * frobNorm X * ((2 * frobNorm X) ^ k * frobNorm Y) :=
            mul_le_mul_of_nonneg_left ih h2x
        _ = (2 * frobNorm X) ^ (k + 1) * frobNorm Y := by rw [pow_succ']; ring
  refine (Pi.summable (f := fun k : ℕ => fun i j : Fin N =>
    dExpOpTerm X Y k i j)).mpr fun i => ?_
  refine (Pi.summable (f := fun k : ℕ => fun j : Fin N =>
    dExpOpTerm X Y k i j)).mpr fun j => ?_
  refine Summable.of_norm_bounded
    (g := fun k : ℕ => frobNorm Y * ((2 * frobNorm X) ^ k / (k.factorial : ℝ)))
    ((Real.summable_pow_div_factorial (2 * frobNorm X)).mul_left (frobNorm Y)) ?_
  intro k
  have hfac_le : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hinv_le : (((k + 1).factorial : ℝ)⁻¹) ≤ ((k.factorial : ℝ)⁻¹) :=
    inv_anti₀ (by positivity) hfac_le
  have hcoef : ‖((((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) : ℝ) : ℂ)‖ =
      ((k + 1).factorial : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg _), one_div]
  calc ‖dExpOpTerm X Y k i j‖
      ≤ frobNorm (dExpOpTerm X Y k) := entry_norm_le_frobNorm _ i j
    _ = ‖((((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) : ℝ) : ℂ)‖ * frobNorm (adIter X k Y) := by
        unfold dExpOpTerm
        rw [real_smul_eq_ofReal_smul, frobNorm_smul]
    _ = ((k + 1).factorial : ℝ)⁻¹ * frobNorm (adIter X k Y) := by rw [hcoef]
    _ ≤ (k.factorial : ℝ)⁻¹ * ((2 * frobNorm X) ^ k * frobNorm Y) :=
        mul_le_mul hinv_le (hstep k) (frobNorm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = frobNorm Y * ((2 * frobNorm X) ^ k / (k.factorial : ℝ)) := by ring

lemma dExpOp_isInsuN {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    LoopEquations.IsInsuN (dExpOp X Y) := by
  have htend : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, dExpOpTerm X Y k)
      atTop (nhds (dExpOp X Y)) := (summable_dExpOpTerm X Y).hasSum.tendsto_sum_nat
  have hmem : ∀ M : ℕ, LoopEquations.IsInsuN (∑ k ∈ Finset.range M, dExpOpTerm X Y k) := by
    intro M
    constructor
    · rw [star_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold dExpOpTerm
      rw [real_smul_eq_ofReal_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
        (adIter_isInsuN hX hY k).1, smul_neg]
    · rw [Matrix.trace_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold dExpOpTerm
      rw [real_smul_eq_ofReal_smul, Matrix.trace_smul, (adIter_isInsuN hX hY k).2, smul_zero]
  constructor
  · have hstar : Tendsto (fun M : ℕ => star (∑ k ∈ Finset.range M, dExpOpTerm X Y k))
        atTop (nhds (star (dExpOp X Y))) := continuous_star.continuousAt.tendsto.comp htend
    have hneg : Tendsto (fun M : ℕ => -(∑ k ∈ Finset.range M, dExpOpTerm X Y k))
        atTop (nhds (-(dExpOp X Y))) := continuous_neg.continuousAt.tendsto.comp htend
    have heq : (fun M : ℕ => star (∑ k ∈ Finset.range M, dExpOpTerm X Y k)) =
        fun M : ℕ => -(∑ k ∈ Finset.range M, dExpOpTerm X Y k) :=
      funext fun M => (hmem M).1
    rw [heq] at hstar
    exact tendsto_nhds_unique hstar hneg
  · have htr : Tendsto (fun M : ℕ => Matrix.trace (∑ k ∈ Finset.range M, dExpOpTerm X Y k))
        atTop (nhds (Matrix.trace (dExpOp X Y))) := by
      have hcont : Continuous (Matrix.trace : Matrix (Fin N) (Fin N) ℂ → ℂ) :=
        continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact hcont.continuousAt.tendsto.comp htend
    have hzero : (fun M : ℕ => Matrix.trace (∑ k ∈ Finset.range M, dExpOpTerm X Y k)) =
        fun _ => (0 : ℂ) := funext fun M => (hmem M).2
    rw [hzero] at htr
    exact tendsto_nhds_unique htr tendsto_const_nhds

/-- `dExpMatrix N X` is the exact Gell-Mann coordinate matrix of `dExpOp X` on `su(N)`. -/
theorem gellMannCoord_dExpOp {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hY : LoopEquations.IsInsuN Y) :
    gellMannCoord N (dExpOp X Y) = (dExpMatrix N X).mulVec (gellMannCoord N Y) := by
  funext c
  have htendOp : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, dExpOpTerm X Y k)
      atTop (nhds (dExpOp X Y)) := (summable_dExpOpTerm X Y).hasSum.tendsto_sum_nat
  have htendMat : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, dExpTerm N X k)
      atTop (nhds (dExpMatrix N X)) := tendsto_truncSum_dExpMatrix N X
  have hcontCoord : Continuous (fun Z : Matrix (Fin N) (Fin N) ℂ => gellMannCoord N Z c) := by
    unfold gellMannCoord
    have htr : Continuous (fun Z : Matrix (Fin N) (Fin N) ℂ => Matrix.trace (gellMann N c * Z)) :=
      (continuous_finsetSum Finset.univ fun i _ =>
        (continuous_apply i).comp (continuous_apply i)).comp (continuous_const.mul continuous_id)
    exact Complex.continuous_re.comp (continuous_const.mul htr)
  have hcontMulVec : Continuous (fun M : Matrix (GellMannIndex N) (GellMannIndex N) ℝ =>
      M.mulVec (gellMannCoord N Y) c) := by
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun b _ => ?_
    have hent : Continuous (fun M : Matrix (GellMannIndex N) (GellMannIndex N) ℝ => M c b) :=
      (continuous_apply b).comp (continuous_apply c)
    exact hent.mul continuous_const
  have hL : Tendsto (fun M : ℕ => gellMannCoord N (∑ k ∈ Finset.range M, dExpOpTerm X Y k) c)
      atTop (nhds (gellMannCoord N (dExpOp X Y) c)) :=
    hcontCoord.continuousAt.tendsto.comp htendOp
  have hR : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range M, dExpTerm N X k).mulVec
      (gellMannCoord N Y) c) atTop (nhds ((dExpMatrix N X).mulVec (gellMannCoord N Y) c)) :=
    hcontMulVec.continuousAt.tendsto.comp htendMat
  have heq : ∀ M : ℕ,
      gellMannCoord N (∑ k ∈ Finset.range M, dExpOpTerm X Y k) c =
        (∑ k ∈ Finset.range M, dExpTerm N X k).mulVec (gellMannCoord N Y) c := by
    intro M
    unfold gellMannCoord
    rw [Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum, Complex.re_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold dExpOpTerm dExpTerm
    have h1 : (-2 * Matrix.trace (gellMann N c *
        ((((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) : ℝ) • adIter X k Y))).re =
        ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * gellMannCoord N (adIter X k Y) c := by
      rw [real_smul_eq_ofReal_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hcomm : -2 * ((((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) : ℝ) *
          Matrix.trace (gellMann N c * adIter X k Y)) =
          ((((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) : ℝ) : ℂ) *
            (-2 * Matrix.trace (gellMann N c * adIter X k Y)) := by ring
      rw [hcomm, Complex.re_ofReal_mul]
      rfl
    rw [h1, gellMannCoord_adIter hX hY k]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hneg_pow : (-(adMatrix N X)) ^ k = (-1 : ℝ) ^ k • (adMatrix N X) ^ k := by
      rw [← neg_one_smul ℝ (adMatrix N X), smul_pow]
    rw [hneg_pow]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, gellMannCoord]
    ring
  rw [funext heq] at hL
  exact tendsto_nhds_unique hL hR

/-- **Exact Functional Identity (`(1 - exp(-ad X)) / ad X`) — Left Form**:
    `adMatrix N X * dExpMatrix N X = 1 - exp(-adMatrix N X)`. -/
theorem adMatrix_mul_dExpMatrix (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    adMatrix N X * dExpMatrix N X = 1 - NormedSpace.exp (-(adMatrix N X)) := by
  set A := -(adMatrix N X)
  have hL : Tendsto (fun M : ℕ => A * ∑ k ∈ Finset.range M, dExpTerm N X k)
      atTop (nhds (A * dExpMatrix N X)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp (tendsto_truncSum_dExpMatrix N X)
  have hR : Tendsto (fun M : ℕ =>
      (∑ n ∈ Finset.range (M + 1), ((n.factorial : ℝ)⁻¹) • A ^ n) - 1)
      atTop (nhds (NormedSpace.exp A - 1)) := by
    have h1 := (tendsto_truncSum_exp_realMatrix A).comp (tendsto_add_atTop_nat 1)
    exact h1.sub tendsto_const_nhds
  have heq : ∀ M : ℕ, A * ∑ k ∈ Finset.range M, dExpTerm N X k =
      (∑ n ∈ Finset.range (M + 1), ((n.factorial : ℝ)⁻¹) • A ^ n) - 1 := by
    intro M
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold dExpTerm
    rw [Matrix.mul_smul, ← pow_succ']
  rw [funext heq] at hL
  have hneg := tendsto_nhds_unique hL hR
  have hA : A = -(adMatrix N X) := rfl
  rw [hA, Matrix.neg_mul] at hneg
  calc adMatrix N X * dExpMatrix N X
      = -(-(adMatrix N X * dExpMatrix N X)) := (neg_neg _).symm
    _ = -(NormedSpace.exp (-(adMatrix N X)) - 1) := by rw [hneg]
    _ = 1 - NormedSpace.exp (-(adMatrix N X)) := by abel

/-- **Exact Functional Identity (`(1 - exp(-ad X)) / ad X`) — Right Form**:
    `dExpMatrix N X * adMatrix N X = 1 - exp(-adMatrix N X)`. -/
theorem dExpMatrix_mul_adMatrix (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    dExpMatrix N X * adMatrix N X = 1 - NormedSpace.exp (-(adMatrix N X)) := by
  set A := -(adMatrix N X)
  have hL : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range M, dExpTerm N X k) * A)
      atTop (nhds (dExpMatrix N X * A)) :=
    (continuous_id.mul continuous_const).continuousAt.tendsto.comp (tendsto_truncSum_dExpMatrix N X)
  have hR : Tendsto (fun M : ℕ =>
      (∑ n ∈ Finset.range (M + 1), ((n.factorial : ℝ)⁻¹) • A ^ n) - 1)
      atTop (nhds (NormedSpace.exp A - 1)) := by
    have h1 := (tendsto_truncSum_exp_realMatrix A).comp (tendsto_add_atTop_nat 1)
    exact h1.sub tendsto_const_nhds
  have heq : ∀ M : ℕ, (∑ k ∈ Finset.range M, dExpTerm N X k) * A =
      (∑ n ∈ Finset.range (M + 1), ((n.factorial : ℝ)⁻¹) • A ^ n) - 1 := by
    intro M
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold dExpTerm
    rw [Matrix.smul_mul, ← pow_succ]
  rw [funext heq] at hL
  have hneg := tendsto_nhds_unique hL hR
  have hA : A = -(adMatrix N X) := rfl
  rw [hA, Matrix.mul_neg] at hneg
  calc dExpMatrix N X * adMatrix N X
      = -(-(dExpMatrix N X * adMatrix N X)) := (neg_neg _).symm
    _ = -(NormedSpace.exp (-(adMatrix N X)) - 1) := by rw [hneg]
    _ = 1 - NormedSpace.exp (-(adMatrix N X)) := by abel

/-! ### Small-Field Contraction `‖dExp_X - I‖ < 1` -/

lemma factorial_add_two_ge_two_mul_three_pow (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 3).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
    have h3 : 3 ≤ k + 3 := by omega
    calc 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul h3 ih
      _ = (k + 3).factorial := hstep.symm

lemma geom_third_sum_le (m : ℕ) : ∑ k ∈ Finset.range m, ((1 / 3 : ℝ) ^ k) ≤ 3 / 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ m := by positivity
  have hrew : ((1 / 3 : ℝ) ^ m - 1) / (1 / 3 - 1) = (3 / 2 : ℝ) - (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ m := by
    ring
  linarith

/-- Concrete small-field contraction bound in Frobenius norm:
    for `‖X‖_F ≤ 1 / √(2 N)`, `‖dExpMatrix N X - 1‖_F ≤ (3/4) √(2 N) ‖X‖_F ≤ 3/4 < 1`. -/
theorem realFrobNorm_dExpMatrix_sub_one_le {N : ℕ} (hN : 1 ≤ N)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : LoopEquations.IsInsuN X)
    (hsmall : frobNorm X ≤ 1 / Real.sqrt (2 * (N : ℝ))) :
    realFrobNorm (dExpMatrix N X - 1) ≤
      (3 / 4 : ℝ) * Real.sqrt (2 * (N : ℝ)) * frobNorm X ∧
    realFrobNorm (dExpMatrix N X - 1) < 1 := by
  set A := -(adMatrix N X)
  have hr_eq : realFrobNorm A = Real.sqrt (2 * (N : ℝ)) * frobNorm X := by
    rw [realFrobNorm_neg, realFrobNorm_adMatrix hN hX]
  have h2Npos : (0 : ℝ) < Real.sqrt (2 * (N : ℝ)) := by
    apply Real.sqrt_pos.mpr
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hr_le1 : realFrobNorm A ≤ 1 := by
    rw [hr_eq]
    calc Real.sqrt (2 * (N : ℝ)) * frobNorm X
        ≤ Real.sqrt (2 * (N : ℝ)) * (1 / Real.sqrt (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hsmall h2Npos.le
      _ = 1 := by field_simp [ne_of_gt h2Npos]
  have hbound : realFrobNorm (dExpMatrix N X - 1) ≤ (3 / 4 : ℝ) * realFrobNorm A := by
    set S : ℕ → Matrix (GellMannIndex N) (GellMannIndex N) ℝ :=
      fun M => ∑ k ∈ Finset.range M, dExpTerm N X k
    have htend : Tendsto (fun M => realFrobNorm (S M - 1)) atTop
        (nhds (realFrobNorm (dExpMatrix N X - 1))) :=
      continuous_realFrobNorm.continuousAt.tendsto.comp
        ((tendsto_truncSum_dExpMatrix N X).sub tendsto_const_nhds)
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨1, fun M hM => ?_⟩)
    have hsplit : S M - 1 = ∑ k ∈ Finset.Ico 1 M, dExpTerm N X k := by
      have hdecomp := Finset.sum_range_add_sum_Ico (f := dExpTerm N X) hM
      rw [Finset.sum_range_one] at hdecomp
      have h0 : dExpTerm N X 0 = 1 := by
        unfold dExpTerm
        simp
      rw [h0] at hdecomp
      dsimp only [S]
      rw [← hdecomp]
      abel
    rw [hsplit]
    have h1 : realFrobNorm (∑ k ∈ Finset.Ico 1 M, dExpTerm N X k) ≤
        ∑ k ∈ Finset.Ico 1 M, (((k + 1).factorial : ℝ)⁻¹) * realFrobNorm A ^ k := by
      refine le_trans (realFrobNorm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      unfold dExpTerm
      rw [realFrobNorm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (realFrobNorm_pow_le A k hk1)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    have h2 : ∑ k ∈ Finset.Ico 1 M, (((k + 1).factorial : ℝ)⁻¹) * realFrobNorm A ^ k =
        ∑ j ∈ Finset.range (M - 1), (((j + 2).factorial : ℝ)⁻¹) * realFrobNorm A ^ (j + 1) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hja : 1 + j = j + 1 := add_comm 1 j
      rw [hja]
    have h3 : ∑ j ∈ Finset.range (M - 1), (((j + 2).factorial : ℝ)⁻¹) * realFrobNorm A ^ (j + 1) ≤
        realFrobNorm A * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range (M - 1), (1 / 3 : ℝ) ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hpow : realFrobNorm A ^ (j + 1) ≤ realFrobNorm A := by
        rw [pow_succ']
        have hj : realFrobNorm A ^ j ≤ 1 := pow_le_one₀ (realFrobNorm_nonneg A) hr_le1
        nlinarith [realFrobNorm_nonneg A]
      have hfac : (2 * 3 ^ j : ℝ) ≤ ((j + 2).factorial : ℝ) := by
        exact_mod_cast factorial_add_two_ge_two_mul_three_pow j
      have hinv : (((j + 2).factorial : ℝ)⁻¹) ≤ (2 * 3 ^ j : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) hfac
      have hinv' : (2 * 3 ^ j : ℝ)⁻¹ = (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ j := by
        rw [mul_inv, one_div_pow, one_div, one_div]
      calc (((j + 2).factorial : ℝ)⁻¹) * realFrobNorm A ^ (j + 1)
          ≤ (((j + 2).factorial : ℝ)⁻¹) * realFrobNorm A :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ (2 * 3 ^ j : ℝ)⁻¹ * realFrobNorm A :=
            mul_le_mul_of_nonneg_right hinv (realFrobNorm_nonneg A)
        _ = realFrobNorm A * ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ j) := by rw [hinv']; ring
    have h4 := geom_third_sum_le (M - 1)
    have hr0 := realFrobNorm_nonneg A
    nlinarith
  rw [hr_eq] at hbound hr_le1
  exact ⟨by linarith, by linarith⟩

/-! ## Section 5: Exact Spectral Determinant Formula `det(dExp_X) = ∏_a sinc(μ_a / 2)` -/

/-- Unnormalized cardinal sine function `sinc t = sin t / t` (`sinc 0 = 1`). -/
def sinc (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin t / t

lemma sinc_zero : sinc 0 = 1 := by simp [sinc]

lemma sinc_neg (t : ℝ) : sinc (-t) = sinc t := by
  unfold sinc
  by_cases h : t = 0
  · subst h; simp
  · have hneg : -t ≠ 0 := neg_ne_zero.mpr h
    simp [h, hneg, Real.sin_neg]

lemma sinc_pos_of_abs_lt_pi {t : ℝ} (ht : |t| < Real.pi) : 0 < sinc t := by
  unfold sinc
  by_cases h0 : t = 0
  · simp [h0]
  · simp only [h0, ite_false]
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hpos : 0 < -t := neg_pos.mpr hlt
      have hltpi : -t < Real.pi := by rwa [abs_of_neg hlt] at ht
      have hsin : 0 < Real.sin (-t) := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
      rw [Real.sin_neg] at hsin
      exact div_pos_of_neg_of_neg (by linarith) hlt
    · have hltpi : t < Real.pi := by rwa [abs_of_pos hgt] at ht
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hgt hltpi) hgt

lemma tsum_I_mul_div_factorial_succ (μ : ℝ) :
    ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) * (Complex.I * (μ : ℂ)) ^ k =
      Complex.exp (Complex.I * ((μ / 2 : ℝ) : ℂ)) * ((sinc (μ / 2) : ℝ) : ℂ) := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, sinc_zero,
      Complex.ofReal_one, mul_one]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      rw [zero_pow hk, mul_zero]
  · set z : ℂ := Complex.I * (μ : ℂ)
    have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hμ)
    have hsum_exp : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * z ^ n) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ‖z‖ ^ n / (n.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖z‖) fun n => ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, div_eq_inv_mul]
    have hsum_k : Summable (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) * z ^ k) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => ‖z‖ ^ k / (k.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖z‖) fun k => ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, div_eq_inv_mul]
      have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hfac) (pow_nonneg (norm_nonneg _) k)
    have hexp_eq : Complex.exp z = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * z ^ n := by
      rw [Complex.exp_eq_exp_ℂ]
      have h := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := ℂ)) z
      simpa only [smul_eq_mul] using h
    have hshift : Complex.exp z - 1 = z * ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) * z ^ k := by
      rw [hexp_eq, hsum_exp.tsum_eq_zero_add]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, add_sub_cancel_left]
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [pow_succ']
      ring
    have hw_ne : μ / 2 ≠ 0 := by
      intro h; apply hμ; linarith
    have hrhs : z * (Complex.exp (Complex.I * ((μ / 2 : ℝ) : ℂ)) * ((sinc (μ / 2) : ℝ) : ℂ)) =
        Complex.exp z - 1 := by
      unfold sinc
      simp only [hw_ne, ite_false]
      rw [Complex.ofReal_div (Real.sin (μ / 2)) (μ / 2)]
      set w : ℂ := ((μ / 2 : ℝ) : ℂ)
      have hw0 : w ≠ 0 := Complex.ofReal_ne_zero.mpr hw_ne
      have hz_eq : z = 2 * Complex.I * w := by
        simp only [z, w, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
      have hsin : 2 * Complex.I * ((Real.sin (μ / 2) : ℝ) : ℂ) =
          Complex.exp (Complex.I * w) - Complex.exp (-(Complex.I * w)) := by
        have h1 := Complex.exp_mul_I w
        have h2 := Complex.exp_mul_I (-w)
        have hm1 : w * Complex.I = Complex.I * w := mul_comm _ _
        have hm2 : (-w) * Complex.I = -(Complex.I * w) := by ring
        rw [hm1] at h1
        rw [hm2, Complex.cos_neg, Complex.sin_neg] at h2
        rw [Complex.ofReal_sin]
        change 2 * Complex.I * Complex.sin w = _
        rw [h1, h2]
        ring
      have h2w : Complex.I * w + Complex.I * w = z := by rw [hz_eq]; ring
      calc z * (Complex.exp (Complex.I * w) * (((Real.sin (μ / 2) : ℝ) : ℂ) / w))
          = Complex.exp (Complex.I * w) * (2 * Complex.I * ((Real.sin (μ / 2) : ℝ) : ℂ) * (w * w⁻¹)) := by
            rw [hz_eq, div_eq_mul_inv]; ring
        _ = Complex.exp (Complex.I * w) * (2 * Complex.I * ((Real.sin (μ / 2) : ℝ) : ℂ)) := by
            rw [mul_inv_cancel₀ hw0, mul_one]
        _ = Complex.exp (Complex.I * w) *
              (Complex.exp (Complex.I * w) - Complex.exp (-(Complex.I * w))) := by rw [hsin]
        _ = Complex.exp (Complex.I * w) * Complex.exp (Complex.I * w) -
              Complex.exp (Complex.I * w) * Complex.exp (-(Complex.I * w)) := by ring
        _ = Complex.exp (Complex.I * w + Complex.I * w) -
              Complex.exp (Complex.I * w + -(Complex.I * w)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
        _ = Complex.exp z - 1 := by rw [h2w, add_neg_cancel, Complex.exp_zero]
    exact mul_left_cancel₀ hz (by rw [← hshift, hrhs])

lemma summable_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun k : ℕ => ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma matrix_tsum_apply {ι R : Type*} [AddCommMonoid R] [TopologicalSpace R] [T2Space R]
    {F : ℕ → Matrix ι ι R} (hF : Summable F) (i j : ι) :
    (∑' k : ℕ, F k) i j = ∑' k : ℕ, F k i j := by
  have hcont : Continuous (fun M : Matrix ι ι R => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have h1 : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range M, F k) i j) atTop
      (nhds ((∑' k : ℕ, F k) i j)) :=
    hcont.continuousAt.tendsto.comp hF.hasSum.tendsto_sum_nat
  have hsumij : Summable (fun k : ℕ => F k i j) :=
    (Pi.summable.mp ((Pi.summable.mp hF) i)) j
  have h2 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, F k i j) atTop
      (nhds (∑' k : ℕ, F k i j)) := hsumij.hasSum.tendsto_sum_nat
  have heq : (fun M : ℕ => (∑ k ∈ Finset.range M, F k) i j) =
      fun M : ℕ => ∑ k ∈ Finset.range M, F k i j := funext fun M => by simp [Matrix.sum_apply]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma matrix_mul_tsum_left {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {F : ℕ → Matrix ι ι ℂ}
    (hF : Summable F) :
    A * (∑' k : ℕ, F k) = ∑' k : ℕ, (A * F k) := by
  have h1 : Tendsto (fun M : ℕ => A * ∑ k ∈ Finset.range M, F k) atTop
      (nhds (A * ∑' k : ℕ, F k)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp hF.hasSum.tendsto_sum_nat
  have hsum : Summable (fun k : ℕ => A * F k) := by
    refine (Pi.summable (f := fun k => fun i j => (A * F k) i j)).mpr fun i => ?_
    refine (Pi.summable (f := fun k => fun j => (A * F k) i j)).mpr fun j => ?_
    simp only [Matrix.mul_apply]
    exact summable_finset_sum_complex Finset.univ (fun m k => A i m * F k m j) fun m _ =>
      ((Pi.summable.mp ((Pi.summable.mp hF) m)) j).mul_left (A i m)
  have h2 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, A * F k) atTop
      (nhds (∑' k : ℕ, A * F k)) := hsum.hasSum.tendsto_sum_nat
  simp_rw [Finset.mul_sum] at h1
  exact tendsto_nhds_unique h1 h2

lemma matrix_tsum_mul_right {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {F : ℕ → Matrix ι ι ℂ}
    (hF : Summable F) :
    (∑' k : ℕ, F k) * A = ∑' k : ℕ, (F k * A) := by
  have h1 : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range M, F k) * A) atTop
      (nhds ((∑' k : ℕ, F k) * A)) :=
    (continuous_id.mul continuous_const).continuousAt.tendsto.comp hF.hasSum.tendsto_sum_nat
  have hsum : Summable (fun k : ℕ => F k * A) := by
    refine (Pi.summable (f := fun k => fun i j => (F k * A) i j)).mpr fun i => ?_
    refine (Pi.summable (f := fun k => fun j => (F k * A) i j)).mpr fun j => ?_
    simp only [Matrix.mul_apply]
    exact summable_finset_sum_complex Finset.univ (fun m k => F k i m * A m j) fun m _ =>
      ((Pi.summable.mp ((Pi.summable.mp hF) i)) m).mul_right (A m j)
  have h2 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, F k * A) atTop
      (nhds (∑' k : ℕ, F k * A)) := hsum.hasSum.tendsto_sum_nat
  simp_rw [Finset.sum_mul] at h1
  exact tendsto_nhds_unique h1 h2

lemma matrix_diagonal_tsum {ι : Type*} [DecidableEq ι] (f : ℕ → ι → ℂ)
    (hf : ∀ a : ι, Summable (fun k => f k a)) :
    Matrix.diagonal (fun a => ∑' k : ℕ, f k a) = ∑' k : ℕ, Matrix.diagonal (f k) := by
  have hsum : Summable (fun k : ℕ => Matrix.diagonal (f k)) := by
    refine (Pi.summable (f := fun k => fun i j => Matrix.diagonal (f k) i j)).mpr fun i => ?_
    refine (Pi.summable (f := fun k => fun j => Matrix.diagonal (f k) i j)).mpr fun j => ?_
    by_cases hij : i = j
    · subst hij; simpa using hf i
    · simp [hij]
  ext i j
  rw [matrix_tsum_apply hsum i j]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

lemma matrix_map_ofReal_tsum {ι : Type*} [Fintype ι] {F : ℕ → Matrix ι ι ℝ}
    (hF : Summable F) :
    (∑' k : ℕ, F k).map Complex.ofReal = ∑' k : ℕ, (F k).map Complex.ofReal := by
  have hsumC : Summable (fun k : ℕ => (F k).map Complex.ofReal) := by
    refine (Pi.summable (f := fun k => fun i j => (F k).map Complex.ofReal i j)).mpr fun i => ?_
    refine (Pi.summable (f := fun k => fun j => (F k).map Complex.ofReal i j)).mpr fun j => ?_
    exact (((Pi.summable.mp ((Pi.summable.mp hF) i)) j).hasSum.map
      Complex.ofRealCLM.toAddMonoidHom Complex.ofRealCLM.continuous).summable
  ext i j
  rw [Matrix.map_apply, matrix_tsum_apply hF i j, matrix_tsum_apply hsumC i j]
  change Complex.ofRealCLM (∑' k : ℕ, F k i j) = ∑' k : ℕ, Complex.ofRealCLM (F k i j)
  exact Complex.ofRealCLM.map_tsum ((Pi.summable.mp ((Pi.summable.mp hF) i)) j)

lemma matrix_conj_diag_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix.unitaryGroup ι ℂ) (d : ι → ℂ) :
    ∀ k : ℕ, ((V : Matrix ι ι ℂ) * Matrix.diagonal d * (V : Matrix ι ι ℂ)⁻¹) ^ k =
      (V : Matrix ι ι ℂ) * Matrix.diagonal (fun a => d a ^ k) * (V : Matrix ι ι ℂ)⁻¹ := by
  have hVu : star (V : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem V.2
  have hVinv : star (V : Matrix ι ι ℂ) = (V : Matrix ι ι ℂ)⁻¹ :=
    (Matrix.inv_eq_left_inv hVu).symm
  intro k
  induction k with
  | zero =>
    simp only [pow_zero]
    have hdiag1 : Matrix.diagonal (fun _ : ι => (1 : ℂ)) = 1 := Matrix.diagonal_one
    rw [hdiag1, Matrix.mul_one, ← hVinv, Unitary.mul_star_self_of_mem V.2]
  | succ k ih =>
    rw [pow_succ, ih]
    calc ((V : Matrix ι ι ℂ) * Matrix.diagonal (fun a => d a ^ k) * (V : Matrix ι ι ℂ)⁻¹) *
          ((V : Matrix ι ι ℂ) * Matrix.diagonal d * (V : Matrix ι ι ℂ)⁻¹)
        = (V : Matrix ι ι ℂ) * Matrix.diagonal (fun a => d a ^ k) *
            ((V : Matrix ι ι ℂ)⁻¹ * (V : Matrix ι ι ℂ)) *
            Matrix.diagonal d * (V : Matrix ι ι ℂ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (V : Matrix ι ι ℂ) * (Matrix.diagonal (fun a => d a ^ k) * Matrix.diagonal d) *
            (V : Matrix ι ι ℂ)⁻¹ := by
            rw [← hVinv, hVu, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]

/-- **Spectral Representation of `det(dExpMatrix N X)`**:
    For every `N ≥ 1` and `X ∈ su(N)`, there exist real eigenvalues `μ : GellMannIndex N → ℝ`
    (of the Hermitian matrix `i · adMatrix N X`) such that:
    1. `∑_a μ_a = 0`,
    2. `∑_a μ_a² = 2 N ‖X‖_F²`,
    3. `∀ a, |μ_a| ≤ √2 ‖X‖_F`, and
    4. `det(dExpMatrix N X) = ∏_a sinc(μ_a / 2)`. -/
theorem spectral_det_dExpMatrix {N : ℕ} (hN : 1 ≤ N) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    ∃ μ : GellMannIndex N → ℝ,
      (∑ a : GellMannIndex N, μ a = 0) ∧
      (∑ a : GellMannIndex N, (μ a) ^ 2 = 2 * (N : ℝ) * frobNormSq X) ∧
      (∀ a : GellMannIndex N, |μ a| ≤ Real.sqrt 2 * frobNorm X) ∧
      (dExpMatrix N X).det = ∏ a : GellMannIndex N, sinc (μ a / 2) := by
  set B : Matrix (GellMannIndex N) (GellMannIndex N) ℂ := Complex.I • adMatrixC N X with hBdef
  have hA_conjT : (adMatrixC N X)ᴴ = -(adMatrixC N X) := by
    ext i j
    simp only [Matrix.conjTranspose_apply, adMatrixC, Matrix.map_apply, Matrix.neg_apply,
      Complex.star_def, Complex.conj_ofReal]
    have hsk := congrFun (congrFun (adMatrix_transpose hX) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
    rw [hsk, Complex.ofReal_neg]
  have hB : B.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hBdef, Matrix.conjTranspose_smul, hA_conjT]
    simp [smul_neg]
  set V := hB.eigenvectorUnitary
  set μ : GellMannIndex N → ℝ := hB.eigenvalues
  set lam : GellMannIndex N → ℂ := RCLike.ofReal ∘ μ
  have hspec : B = (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) * Matrix.diagonal lam *
      star (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) := by
    have := hB.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hVu : star (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) *
      (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem V.2
  have hVinv : star (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) =
      (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ)⁻¹ :=
    (Matrix.inv_eq_left_inv hVu).symm
  have hVunit : IsUnit (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) := by
    have : IsUnit (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ).det := by
      have h := congrArg Matrix.det hVu
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact IsUnit.of_mul_eq_one_right _ h
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  -- 1. `∑ a, μ a = 0`
  have hsum_zero : ∑ a : GellMannIndex N, μ a = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    have htr : Matrix.trace B = ∑ a : GellMannIndex N, (μ a : ℂ) := hB.trace_eq_sum_eigenvalues
    rw [← htr, hBdef, Matrix.trace_smul, smul_eq_mul]
    have htrA : Matrix.trace (adMatrixC N X) = ((Matrix.trace (adMatrix N X) : ℝ) : ℂ) := by
      simp [adMatrixC, Matrix.trace, Matrix.diag]
    rw [htrA, trace_adMatrix hX]
    simp
  -- 2. `∑ a, (μ a)^2 = 2 N ‖X‖_F²`
  have hsum_sq : ∑ a : GellMannIndex N, (μ a) ^ 2 = 2 * (N : ℝ) * frobNormSq X := by
    apply Complex.ofReal_injective
    have hBB : B * B = (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) *
        (Matrix.diagonal lam * Matrix.diagonal lam) *
        star (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) := by
      calc B * B
          = ((V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) * Matrix.diagonal lam *
              star (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ)) *
            ((V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) * Matrix.diagonal lam *
              star (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ)) := by rw [← hspec]
        _ = (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) * Matrix.diagonal lam *
              (star (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) *
                (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ)) *
              Matrix.diagonal lam * star (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) := by
                simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr1 : Matrix.trace (B * B) = ∑ a : GellMannIndex N, ((μ a : ℂ) ^ 2) := by
      rw [hBB, Matrix.trace_mul_cycle, hVu, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [lam, sq]
    have htr2 : Matrix.trace (B * B) = ((2 * (N : ℝ) * frobNormSq X : ℝ) : ℂ) := by
      rw [hBdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
        Matrix.trace_neg]
      have hmul : adMatrixC N X * adMatrixC N X = (adMatrix N X * adMatrix N X).map Complex.ofReal := by
        ext i j
        simp [adMatrixC, Matrix.mul_apply]
      rw [hmul]
      have htrMap : Matrix.trace ((adMatrix N X * adMatrix N X).map Complex.ofReal) =
          ((Matrix.trace (adMatrix N X * adMatrix N X) : ℝ) : ℂ) := by
        simp [Matrix.trace, Matrix.diag]
      rw [htrMap, trace_adMatrix_sq hN hX]
      push_cast
      ring
    have heq := htr1.symm.trans htr2
    simpa [Complex.ofReal_sum] using heq
  -- 3. `∀ a, |μ a| ≤ √2 ‖X‖_F`
  have hbound_μ : ∀ a : GellMannIndex N, |μ a| ≤ Real.sqrt 2 * frobNorm X := by
    intro a
    set v : GellMannIndex N → ℂ := ⇑(hB.eigenvectorBasis a)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hB.eigenvectorBasis.orthonormal.ne_zero a
      ext c
      exact congrFun hv0 c
    have hv_pos : 0 < ∑ c : GellMannIndex N, ‖v c‖ ^ 2 := by
      obtain ⟨c, hc⟩ : ∃ c, v c ≠ 0 := Function.ne_iff.mp hv_ne
      have hcpos : 0 < ‖v c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
      exact lt_of_lt_of_le hcpos
        (Finset.single_le_sum (fun b _ => sq_nonneg ‖v b‖) (Finset.mem_univ c))
    have heig : B.mulVec v = (μ a : ℝ) • v := hB.mulVec_eigenvectorBasis a
    have hAv : (adMatrixC N X).mulVec v = ((-Complex.I) * (μ a : ℂ)) • v := by
      have h1 : Complex.I • ((adMatrixC N X).mulVec v) = (μ a : ℂ) • v := by
        rw [← Matrix.smul_mulVec]
        simpa [hBdef, Complex.real_smul] using heig
      have h2 := congrArg (fun u => (-Complex.I) • u) h1
      ext c
      have hc := congrFun h2 c
      simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢
      have hI : (-Complex.I) * (Complex.I * ((adMatrixC N X).mulVec v c)) =
          (adMatrixC N X).mulVec v c := by
        calc (-Complex.I) * (Complex.I * ((adMatrixC N X).mulVec v c))
            = -(Complex.I * Complex.I) * ((adMatrixC N X).mulVec v c) := by ring
          _ = -(-1) * ((adMatrixC N X).mulVec v c) := by rw [Complex.I_mul_I]
          _ = (adMatrixC N X).mulVec v c := by ring
      rw [hI] at hc
      rw [hc]
      ring
    have hnormAv : ∑ c : GellMannIndex N, ‖(adMatrixC N X).mulVec v c‖ ^ 2 =
        (μ a) ^ 2 * ∑ c : GellMannIndex N, ‖v c‖ ^ 2 := by
      rw [hAv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hle := sum_normSq_mulVec_adMatrixC_le hX v
    rw [hnormAv] at hle
    have hμsq : (μ a) ^ 2 ≤ 2 * frobNormSq X := by nlinarith
    have hsq : |μ a| ^ 2 ≤ (Real.sqrt 2 * frobNorm X) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), frobNorm_sq]
      exact hμsq
    nlinarith [abs_nonneg (μ a), mul_nonneg (Real.sqrt_nonneg 2) (frobNorm_nonneg X)]
  -- 4. `det(dExpMatrix N X) = ∏ a, sinc (μ a / 2)`
  have hdet : (dExpMatrix N X).det = ∏ a : GellMannIndex N, sinc (μ a / 2) := by
    apply Complex.ofReal_injective
    have hdet_map : (((dExpMatrix N X).det : ℝ) : ℂ) =
        ((dExpMatrix N X).map Complex.ofReal).det := by
      have hmap : (dExpMatrix N X).map ⇑Complex.ofRealHom = (dExpMatrix N X).map Complex.ofReal := rfl
      rw [← hmap]
      exact RingHom.map_det Complex.ofRealHom (dExpMatrix N X)
    rw [hdet_map]
    -- Expand `(dExpMatrix N X).map ofReal` as a complex matrix series
    have hterm_map : ∀ k : ℕ,
        (dExpTerm N X k).map Complex.ofReal =
          (((k + 1).factorial : ℂ)⁻¹) • (-(adMatrixC N X)) ^ k := by
      intro k
      unfold dExpTerm adMatrixC
      have hpow : ((-(adMatrix N X)) ^ k).map Complex.ofReal =
          (-((adMatrix N X).map Complex.ofReal)) ^ k := by
        induction k with
        | zero =>
          ext i j
          by_cases hij : i = j <;> simp [hij]
        | succ k ih =>
          rw [pow_succ, pow_succ, ← ih]
          ext i j
          simp [Matrix.mul_apply]
      rw [← hpow]
      ext i j
      simp
    have hmap_tsum : (dExpMatrix N X).map Complex.ofReal =
        ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • (-(adMatrixC N X)) ^ k := by
      unfold dExpMatrix
      rw [matrix_map_ofReal_tsum (summable_dExpTerm N X)]
      exact tsum_congr hterm_map
    -- Diagonalize `-(adMatrixC N X) = I • B = V * diag(I * μ) * V⁻¹`
    have hnegA : -(adMatrixC N X) =
        (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) *
          Matrix.diagonal (fun a => Complex.I * (μ a : ℂ)) *
          (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ)⁻¹ := by
      have h1 : -(adMatrixC N X) = Complex.I • B := by
        rw [hBdef, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [h1, hspec, ← hVinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 2
    have hpow_diag : ∀ k : ℕ, (-(adMatrixC N X)) ^ k =
        (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) *
          Matrix.diagonal (fun a => (Complex.I * (μ a : ℂ)) ^ k) *
          (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ)⁻¹ := fun k => by
      rw [hnegA]
      exact matrix_conj_diag_pow V (fun a => Complex.I * (μ a : ℂ)) k
    -- Commute conjugation and `diagonal` past `tsum`
    let f_eig : ℕ → GellMannIndex N → ℂ := fun k a =>
      (((k + 1).factorial : ℂ)⁻¹) * (Complex.I * (μ a : ℂ)) ^ k
    have hf_sum : ∀ a : GellMannIndex N, Summable (fun k => f_eig k a) := by
      intro a
      refine Summable.of_norm_bounded (g := fun k : ℕ => |μ a| ^ k / (k.factorial : ℝ))
        (Real.summable_pow_div_factorial |μ a|) fun k => ?_
      simp only [f_eig, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
      have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hfac) (pow_nonneg (abs_nonneg _) k)
    have hdiag_sum : Summable (fun k : ℕ => Matrix.diagonal (f_eig k)) := by
      refine (Pi.summable (f := fun k => fun i j => Matrix.diagonal (f_eig k) i j)).mpr fun i => ?_
      refine (Pi.summable (f := fun k => fun j => Matrix.diagonal (f_eig k) i j)).mpr fun j => ?_
      by_cases hij : i = j
      · subst hij; simpa using hf_sum i
      · simp [hij]
    have hVdiag_sum : Summable (fun k : ℕ =>
        (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) * Matrix.diagonal (f_eig k)) := by
      refine (Pi.summable (f := fun k => fun i j =>
        ((V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) * Matrix.diagonal (f_eig k)) i j)).mpr
        fun i => ?_
      refine (Pi.summable (f := fun k => fun j =>
        ((V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) * Matrix.diagonal (f_eig k)) i j)).mpr
        fun j => ?_
      simp only [Matrix.mul_diagonal]
      exact (hf_sum j).mul_left _
    have hdiag_conj : (dExpMatrix N X).map Complex.ofReal =
        (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ) *
          Matrix.diagonal (fun a => ∑' k : ℕ, f_eig k a) *
          (V : Matrix (GellMannIndex N) (GellMannIndex N) ℂ)⁻¹ := by
      rw [hmap_tsum, matrix_diagonal_tsum f_eig hf_sum,
        matrix_mul_tsum_left hdiag_sum, matrix_tsum_mul_right hVdiag_sum]
      refine tsum_congr fun k => ?_
      rw [hpow_diag k, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      rfl
    rw [hdiag_conj, Matrix.det_conj hVunit _, Matrix.det_diagonal]
    simp_rw [f_eig, tsum_I_mul_div_factorial_succ, Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hphase_zero : ∑ a : GellMannIndex N, Complex.I * ((μ a / 2 : ℝ) : ℂ) = 0 := by
      have h1 : ∀ a : GellMannIndex N,
          Complex.I * ((μ a / 2 : ℝ) : ℂ) = (Complex.I / 2) * (μ a : ℂ) := by
        intro a; push_cast; ring
      simp_rw [h1, ← Finset.mul_sum, ← Complex.ofReal_sum, hsum_zero]
      simp
    rw [hphase_zero, Complex.exp_zero, one_mul, Complex.ofReal_prod]
  exact ⟨μ, hsum_zero, hsum_sq, hbound_μ, hdet⟩

/-- **Sharp Injectivity-Ball Strict Positivity**:
    For every `N ≥ 1` and every `X ∈ su(N)` with `‖X‖_F < √2 π`,
    `0 < det(dExpMatrix N X)`. -/
theorem det_dExpMatrix_pos {N : ℕ} (hN : 1 ≤ N) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (hball : frobNorm X < Real.sqrt 2 * Real.pi) :
    0 < (dExpMatrix N X).det := by
  obtain ⟨μ, _, _, hbound, hdet⟩ := spectral_det_dExpMatrix hN hX
  rw [hdet]
  refine Finset.prod_pos fun a _ => sinc_pos_of_abs_lt_pi ?_
  have h1 : |μ a / 2| = |μ a| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1]
  have h2 : |μ a| ≤ Real.sqrt 2 * frobNorm X := hbound a
  have h3 : Real.sqrt 2 * frobNorm X < Real.sqrt 2 * (Real.sqrt 2 * Real.pi) :=
    mul_lt_mul_of_pos_left hball (Real.sqrt_pos.mpr (by norm_num))
  have hsq2 : Real.sqrt 2 * (Real.sqrt 2 * Real.pi) = 2 * Real.pi := by
    rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have hlt : |μ a| < 2 * Real.pi := lt_of_le_of_lt h2 (hsq2 ▸ h3)
  linarith

/-! ## Section 6: Exact Quadratic Expansion `1 - (N / 12) ‖X‖_F² + O(‖X‖_F⁴)` -/

/-- Global lower bound `1 - t² / 6 ≤ sinc t` for all `t : ℝ`. -/
lemma one_sub_sq_div_six_le_sinc (t : ℝ) : 1 - t ^ 2 / 6 ≤ sinc t := by
  suffices hpos : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u by
    rcases le_total 0 t with ht | ht
    · by_cases h0 : t = 0
      · subst h0; simp [sinc_zero]
      · have hgt : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
        unfold sinc
        simp only [h0, ite_false]
        rw [le_div_iff₀ hgt]
        have := hpos t ht
        linarith
    · rw [← sinc_neg]
      have hnt : 0 ≤ -t := neg_nonneg.mpr ht
      by_cases h0 : -t = 0
      · rw [h0, sinc_zero]
        have : t = 0 := by linarith
        subst this; norm_num
      · have hgt : 0 < -t := lt_of_le_of_ne hnt (Ne.symm h0)
        unfold sinc
        simp only [h0, ite_false]
        rw [le_div_iff₀ hgt]
        have := hpos (-t) hnt
        have hsq : (-t) ^ 2 = t ^ 2 := by ring
        nlinarith
  intro u hu
  let f : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub
        (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · exact (Real.differentiable_sin.sub
        (differentiable_id.sub ((differentiable_pow 3).div_const 6))).differentiableOn
    · intro x _
      have hd : HasDerivAt f (Real.cos x - (1 - x ^ 2 / 2)) x := by
        have h1 := Real.hasDerivAt_sin x
        have h2 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
          convert (hasDerivAt_pow 3 x).div_const 6 using 1
          ring
        exact h1.sub ((hasDerivAt_id x).sub h2)
      rw [hd.deriv]
      linarith [one_sub_cos_le_half_sq x]
  have hf0 : f 0 = 0 := by simp [f]
  have hfu : 0 ≤ f u := by rw [← hf0]; exact hf_mono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [f] at hfu
  linarith

/-- Global upper bound `sinc t ≤ 1 - t² / 6 + t⁴ / 120` for all `t : ℝ`. -/
lemma sinc_le_one_sub_sq_div_six_add_pow_four (t : ℝ) :
    sinc t ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 := by
  have hsin_lb : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp
    · have hgt : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
      have h := one_sub_sq_div_six_le_sinc x
      unfold sinc at h
      simp only [h0, ite_false] at h
      rw [le_div_iff₀ hgt] at h
      linarith
  have hcos_ub : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    intro x hx
    let g : ℝ → ℝ := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
          ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
      · exact ((((differentiable_const _).sub ((differentiable_pow 2).div_const 2)).add
          ((differentiable_pow 4).div_const 24)).sub Real.differentiable_cos).differentiableOn
      · intro y hy
        have hy0 : 0 ≤ y := interior_subset hy
        have hd : HasDerivAt g (Real.sin y - (y - y ^ 3 / 6)) y := by
          have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2 / 2) (-y) y := by
            have := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)
            exact this.congr_deriv (by simp)
          have h2 : HasDerivAt (fun z : ℝ => z ^ 4 / 24) (y ^ 3 / 6) y := by
            have := (hasDerivAt_pow 4 y).div_const 24
            exact this.congr_deriv (by simp; ring)
          exact ((h1.add h2).sub (Real.hasDerivAt_cos y)).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [hsin_lb y hy0]
    have hg0 : g 0 = 0 := by simp [g]
    have hgx : 0 ≤ g x := by rw [← hg0]; exact hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
    dsimp only [g] at hgx
    linarith
  have hsin_ub : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
    intro u hu
    let f : ℝ → ℝ := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y
    have hf_mono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
          ((continuous_pow 5).div_const 120)).sub Real.continuous_sin).continuousOn
      · exact (((differentiable_id.sub ((differentiable_pow 3).div_const 6)).add
          ((differentiable_pow 5).div_const 120)).sub Real.differentiable_sin).differentiableOn
      · intro y hy
        have hy0 : 0 ≤ y := interior_subset hy
        have hd : HasDerivAt f ((1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) y := by
          have h1 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - y ^ 2 / 2) y := by
            have := (hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)
            exact this.congr_deriv (by simp; ring)
          have h2 : HasDerivAt (fun z : ℝ => z ^ 5 / 120) (y ^ 4 / 24) y := by
            have := (hasDerivAt_pow 5 y).div_const 120
            exact this.congr_deriv (by simp; ring)
          exact ((h1.add h2).sub (Real.hasDerivAt_sin y)).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [hcos_ub y hy0]
    have hf0 : f 0 = 0 := by simp [f]
    have hfu : 0 ≤ f u := by rw [← hf0]; exact hf_mono (Set.mem_Ici.mpr le_rfl) hu hu
    dsimp only [f] at hfu
    linarith
  rcases le_total 0 t with ht | ht
  · by_cases h0 : t = 0
    · subst h0; simp [sinc_zero]
    · have hgt : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
      unfold sinc
      simp only [h0, ite_false]
      rw [div_le_iff₀ hgt]
      linarith [hsin_ub t ht]
  · rw [← sinc_neg]
    have hnt : 0 ≤ -t := neg_nonneg.mpr ht
    by_cases h0 : -t = 0
    · rw [h0, sinc_zero]
      have : t = 0 := by linarith
      subst this; norm_num
    · have hgt : 0 < -t := lt_of_le_of_ne hnt (Ne.symm h0)
      unfold sinc
      simp only [h0, ite_false]
      rw [div_le_iff₀ hgt]
      have := hsin_ub (-t) hnt
      nlinarith

/-- Weierstrass product inequality: `1 - ∑ f_i ≤ ∏ (1 - f_i)` for `f_i ∈ [0, 1]`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hS_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => (hfs i hi).1
    have hih := ih hfs
    have hmul : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left hih (by linarith [hfa.2])
    nlinarith [hfa.1, hS_nn]

/-- Monotonicity of finite products of nonnegative reals. -/
lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hga (ih hfs fun i hi => hfg i (Finset.mem_insert_of_mem hi)) hprod_nn
      (le_trans hfa hga)

/-- Elementary exponential upper bound on `(-∞, 0]`: `exp u ≤ 1 + u + u² / 2` for `u ≤ 0`. -/
lemma exp_le_one_add_add_half_sq_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2)
  have hh_mono : MonotoneOn h (Set.Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) ?_ ?_ ?_
    · exact (Real.continuous_exp.sub
        ((continuous_const.add continuous_id).add ((continuous_pow 2).div_const 2))).continuousOn
    · exact (Real.differentiable_exp.sub
        (((differentiable_const _).add differentiable_id).add
          ((differentiable_pow 2).div_const 2))).differentiableOn
    · intro x _
      have hd : HasDerivAt h (Real.exp x - (1 + x)) x := by
        have h1 := Real.hasDerivAt_exp x
        have h2 : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2 / 2) (1 + x) x := by
          have := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
            ((hasDerivAt_pow 2 x).div_const 2)
          exact this.congr_deriv (by simp)
        exact h1.sub h2
      rw [hd.deriv]
      linarith [Real.add_one_le_exp x]
  have hh0 : h 0 = 0 := by simp [h]
  have hhu : h u ≤ 0 := by rw [← hh0]; exact hh_mono hu (Set.mem_Iic.mpr le_rfl) hu
  dsimp only [h] at hhu
  linarith

/-- **Exact Small-Field Quadratic Expansion & Strict Curvature Contraction of `det(dExp_X)`**:
    For every `N ≥ 1` and `X ∈ su(N)` with `‖X‖_F ≤ 1`:
    1. Exact lower bound `1 - (N / 12) ‖X‖_F² ≤ det(dExpMatrix N X)`;
    2. Exact quartic upper remainder
       `det(dExpMatrix N X) ≤ 1 - (N / 12) ‖X‖_F² + (N² / 144) ‖X‖_F⁴`;
    3. Both `O(‖X‖_F⁴)` and `O(‖X‖_F³)` absolute error bounds with explicit constant `N² / 144`;
    4. Strict curvature contraction `det(dExpMatrix N X) < 1` whenever `0 < ‖X‖_F ≤ 1`. -/
theorem det_dExpMatrix_quadratic_expansion {N : ℕ} (hN : 1 ≤ N)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : LoopEquations.IsInsuN X)
    (hsmall : frobNorm X ≤ 1) :
    1 - ((N : ℝ) / 12) * frobNormSq X ≤ (dExpMatrix N X).det ∧
    |(dExpMatrix N X).det - (1 - ((N : ℝ) / 12) * frobNormSq X)| ≤
      ((N : ℝ) ^ 2 / 144) * frobNorm X ^ 4 ∧
    |(dExpMatrix N X).det - (1 - ((N : ℝ) / 12) * frobNormSq X)| ≤
      ((N : ℝ) ^ 2 / 144) * frobNorm X ^ 3 ∧
    (0 < frobNorm X → (dExpMatrix N X).det < 1) := by
  obtain ⟨μ, _, hsum_sq, hbound_μ, hdet⟩ := spectral_det_dExpMatrix hN hX
  let t : GellMannIndex N → ℝ := fun a => μ a / 2
  let s : GellMannIndex N → ℝ := fun a => (t a) ^ 2 / 6
  have ht_sq_le : ∀ a : GellMannIndex N, (t a) ^ 2 ≤ (1 / 2 : ℝ) * frobNormSq X := by
    intro a
    have h1 : |μ a| ^ 2 ≤ (Real.sqrt 2 * frobNorm X) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbound_μ a) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), frobNorm_sq] at h1
    dsimp only [t]
    linarith
  have hfrobSq_le : frobNormSq X ≤ 1 := by
    rw [← frobNorm_sq]
    nlinarith [frobNorm_nonneg X]
  have hs_mem : ∀ a : GellMannIndex N, 0 ≤ s a ∧ s a ≤ 1 := by
    intro a
    have hsq := ht_sq_le a
    refine ⟨by dsimp only [s]; positivity, ?_⟩
    dsimp only [s]
    linarith
  have hsum_t2 : ∑ a : GellMannIndex N, (t a) ^ 2 = ((N : ℝ) / 2) * frobNormSq X := by
    have h1 : ∀ a : GellMannIndex N, (t a) ^ 2 = (1 / 4 : ℝ) * (μ a) ^ 2 := fun a => by
      dsimp only [t]; ring
    simp_rw [h1, ← Finset.mul_sum, hsum_sq]
    ring
  have hsum_s : ∑ a : GellMannIndex N, s a = ((N : ℝ) / 12) * frobNormSq X := by
    have h1 : ∀ a : GellMannIndex N, s a = (1 / 6 : ℝ) * (t a) ^ 2 := fun a => by
      dsimp only [s]; ring
    simp_rw [h1, ← Finset.mul_sum, hsum_t2]
    ring
  -- Part 1: Lower bound `1 - (N / 12) ‖X‖_F² ≤ det(dExpMatrix N X)`
  have hlower : 1 - ((N : ℝ) / 12) * frobNormSq X ≤ (dExpMatrix N X).det := by
    rw [hdet, ← hsum_s]
    calc 1 - ∑ a : GellMannIndex N, s a
        ≤ ∏ a : GellMannIndex N, (1 - s a) :=
          one_sub_sum_le_prod_one_sub Finset.univ s (fun a _ => hs_mem a)
      _ ≤ ∏ a : GellMannIndex N, sinc (t a) := by
          refine finset_prod_le_prod_of_nonneg Finset.univ (fun a => 1 - s a) (fun a => sinc (t a))
            (fun a _ => by linarith [(hs_mem a).2]) fun a _ => ?_
          exact one_sub_sq_div_six_le_sinc (t a)
  -- Part 2: Exponential upper bound `det(dExpMatrix N X) ≤ exp E`
  let E : ℝ := ∑ a : GellMannIndex N, (-s a + (t a) ^ 4 / 120)
  have hsum_t4_le : ∑ a : GellMannIndex N, (t a) ^ 4 ≤ ((N : ℝ) / 4) * frobNorm X ^ 4 := by
    calc ∑ a : GellMannIndex N, (t a) ^ 4
        = ∑ a : GellMannIndex N, (t a) ^ 2 * (t a) ^ 2 :=
          Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a : GellMannIndex N, ((1 / 2 : ℝ) * frobNormSq X) * (t a) ^ 2 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (ht_sq_le a) (sq_nonneg _)
      _ = ((1 / 2 : ℝ) * frobNormSq X) * ∑ a : GellMannIndex N, (t a) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ((1 / 2 : ℝ) * frobNormSq X) * (((N : ℝ) / 2) * frobNormSq X) := by rw [hsum_t2]
      _ = ((N : ℝ) / 4) * frobNorm X ^ 4 := by
          rw [← frobNorm_sq]; ring
  have hE_eq : E = -((N : ℝ) / 12) * frobNormSq X + (1 / 120 : ℝ) * ∑ a : GellMannIndex N, (t a) ^ 4 := by
    dsimp only [E]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum_s]
    have hdiv : ∑ a : GellMannIndex N, (t a) ^ 4 / 120 =
        (1 / 120 : ℝ) * ∑ a : GellMannIndex N, (t a) ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hdiv]
    ring
  have hE_nonpos : E ≤ 0 := by
    dsimp only [E]
    refine Finset.sum_nonpos fun a _ => ?_
    have htsq : (t a) ^ 2 ≤ 1 / 2 := by linarith [ht_sq_le a]
    have htsq_nn : 0 ≤ (t a) ^ 2 := sq_nonneg (t a)
    dsimp only [s]
    nlinarith
  have hE_ge : -((N : ℝ) / 12) * frobNormSq X ≤ E := by
    rw [hE_eq]
    have hnn : 0 ≤ ∑ a : GellMannIndex N, (t a) ^ 4 :=
      Finset.sum_nonneg fun a _ => by positivity
    linarith
  have hdet_le_exp : (dExpMatrix N X).det ≤ Real.exp E := by
    rw [hdet, Real.exp_sum]
    refine finset_prod_le_prod_of_nonneg Finset.univ (fun a => sinc (t a))
      (fun a => Real.exp (-s a + (t a) ^ 4 / 120)) (fun a _ => ?_) (fun a _ => ?_)
    · have hsa : (t a) ^ 2 / 6 ≤ 1 := (hs_mem a).2
      exact le_trans (by linarith) (one_sub_sq_div_six_le_sinc (t a))
    · calc sinc (t a)
          ≤ 1 - (t a) ^ 2 / 6 + (t a) ^ 4 / 120 := sinc_le_one_sub_sq_div_six_add_pow_four (t a)
        _ = (-s a + (t a) ^ 4 / 120) + 1 := by dsimp only [s]; ring
        _ ≤ Real.exp (-s a + (t a) ^ 4 / 120) := Real.add_one_le_exp _
  have hE_sq_le : E ^ 2 ≤ ((N : ℝ) ^ 2 / 144) * frobNorm X ^ 4 := by
    have h1 : E ^ 2 ≤ (-((N : ℝ) / 12) * frobNormSq X) ^ 2 := by nlinarith
    have h2 : (-((N : ℝ) / 12) * frobNormSq X) ^ 2 = ((N : ℝ) ^ 2 / 144) * frobNorm X ^ 4 := by
      rw [← frobNorm_sq]; ring
    linarith
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hupper : (dExpMatrix N X).det ≤
      1 - ((N : ℝ) / 12) * frobNormSq X + ((N : ℝ) ^ 2 / 144) * frobNorm X ^ 4 := by
    have hexp_le := exp_le_one_add_add_half_sq_of_nonpos hE_nonpos
    have h4_nn : 0 ≤ frobNorm X ^ 4 := by positivity
    calc (dExpMatrix N X).det
        ≤ Real.exp E := hdet_le_exp
      _ ≤ 1 + E + E ^ 2 / 2 := hexp_le
      _ = 1 - ((N : ℝ) / 12) * frobNormSq X +
            (1 / 120 : ℝ) * (∑ a : GellMannIndex N, (t a) ^ 4) + E ^ 2 / 2 := by
          rw [hE_eq]; ring
      _ ≤ 1 - ((N : ℝ) / 12) * frobNormSq X +
            (1 / 120 : ℝ) * (((N : ℝ) / 4) * frobNorm X ^ 4) +
            (((N : ℝ) ^ 2 / 144) * frobNorm X ^ 4) / 2 := by linarith
      _ = 1 - ((N : ℝ) / 12) * frobNormSq X +
            ((N : ℝ) / 480 + (N : ℝ) ^ 2 / 288) * frobNorm X ^ 4 := by ring
      _ ≤ 1 - ((N : ℝ) / 12) * frobNormSq X + ((N : ℝ) ^ 2 / 144) * frobNorm X ^ 4 := by
          nlinarith
  have habs4 : |(dExpMatrix N X).det - (1 - ((N : ℝ) / 12) * frobNormSq X)| ≤
      ((N : ℝ) ^ 2 / 144) * frobNorm X ^ 4 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have habs3 : |(dExpMatrix N X).det - (1 - ((N : ℝ) / 12) * frobNormSq X)| ≤
      ((N : ℝ) ^ 2 / 144) * frobNorm X ^ 3 := by
    have hpow : frobNorm X ^ 4 ≤ frobNorm X ^ 3 := by
      have h3_nn : 0 ≤ frobNorm X ^ 3 := pow_nonneg (frobNorm_nonneg X) 3
      calc frobNorm X ^ 4 = frobNorm X ^ 3 * frobNorm X := by ring
        _ ≤ frobNorm X ^ 3 * 1 := mul_le_mul_of_nonneg_left hsmall h3_nn
        _ = frobNorm X ^ 3 := mul_one _
    have hN2_nn : 0 ≤ (N : ℝ) ^ 2 / 144 := by positivity
    exact le_trans habs4 (mul_le_mul_of_nonneg_left hpow hN2_nn)
  have hstrict : 0 < frobNorm X → (dExpMatrix N X).det < 1 := by
    intro hpos
    have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
    have hfrobSq_pos : 0 < frobNormSq X := by
      rw [← frobNorm_sq]; positivity
    have hE_neg : E < 0 := by
      have h4_le_2 : frobNorm X ^ 4 ≤ frobNormSq X := by
        rw [← frobNorm_sq]
        have hsq_nn : 0 ≤ frobNorm X ^ 2 := sq_nonneg _
        have hsq_le : frobNorm X ^ 2 ≤ 1 := by nlinarith [frobNorm_nonneg X]
        calc frobNorm X ^ 4 = frobNorm X ^ 2 * frobNorm X ^ 2 := by ring
          _ ≤ frobNorm X ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq_le hsq_nn
          _ = frobNorm X ^ 2 := mul_one _
      have hE_ub : E ≤ -((N : ℝ) / 12) * frobNormSq X + ((N : ℝ) / 480) * frobNorm X ^ 4 := by
        rw [hE_eq]; linarith
      nlinarith
    exact lt_of_le_of_lt hdet_le_exp (by simpa [Real.exp_zero] using Real.exp_lt_exp.mpr hE_neg)
  exact ⟨hlower, habs4, habs3, hstrict⟩

/-! ## Section 7: Exact Duhamel Differential of `NormedSpace.exp` on `M_N(ℂ)` -/

lemma adIter_neg_eq {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∀ k : ℕ, adIter (-X) k Y = ((-1 : ℝ) ^ k : ℝ) • adIter X k Y
  | 0 => by simp [adIter]
  | k + 1 => by
    change (-X) * adIter (-X) k Y - adIter (-X) k Y * (-X) =
      ((-1 : ℝ) ^ (k + 1) : ℝ) • (X * adIter X k Y - adIter X k Y * X)
    rw [adIter_neg_eq X Y k, pow_succ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, sub_neg_eq_add,
      real_smul_eq_ofReal_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    push_cast
    ring

/-- Exact binomial expansion of `(-ad_X)^k(Y) = ∑_{j=0}^k C(k, j) (-X)^{k-j} Y X^j`. -/
lemma adIter_neg_eq_sum_choose {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∀ k : ℕ, adIter (-X) k Y =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ j)
  | 0 => by simp [adIter]
  | k + 1 => by
    change (-X) * adIter (-X) k Y - adIter (-X) k Y * (-X) = _
    rw [adIter_neg_eq_sum_choose X Y k]
    have h1 : (-X) * ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ j) =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) • ((-X) ^ (k + 1 - j) * Y * X ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Matrix.mul_smul]
      congr 1
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, pow_succ']
      simp only [Matrix.mul_assoc]
    have h2 : -(∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ j)) * (-X) =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ (j + 1)) := by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul]
      congr 1
      rw [pow_succ]
      simp only [Matrix.mul_assoc]
    have hcomb : (-X) * ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ j) -
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ j)) * (-X) =
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) • ((-X) ^ (k + 1 - j) * Y * X ^ j)) +
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ (j + 1))) := by
      rw [sub_eq_add_neg, ← Matrix.neg_mul, h1, h2]
    rw [hcomb]
    rw [Finset.sum_range_succ' (f := fun j => (Nat.choose k j : ℂ) • ((-X) ^ (k + 1 - j) * Y * X ^ j)),
      Finset.sum_range_succ (f := fun j => (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ (j + 1)))]
    rw [Finset.sum_range_succ' (f := fun j => (Nat.choose (k + 1) j : ℂ) • ((-X) ^ (k + 1 - j) * Y * X ^ j)),
      Finset.sum_range_succ (f := fun j => (Nat.choose (k + 1) (j + 1) : ℂ) • ((-X) ^ (k + 1 - (j + 1)) * Y * X ^ (j + 1)))]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero, pow_zero, Matrix.mul_one,
      Nat.choose_self, Nat.sub_self, Matrix.one_mul, Nat.succ_sub_succ_eq_sub]
    have hmid : (∑ j ∈ Finset.range k,
          (Nat.choose k (j + 1) : ℂ) • ((-X) ^ (k - j) * Y * X ^ (j + 1))) +
        (∑ j ∈ Finset.range k,
          (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ (j + 1))) =
        ∑ j ∈ Finset.range k,
          (Nat.choose (k + 1) (j + 1) : ℂ) • ((-X) ^ (k - j) * Y * X ^ (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul, Nat.choose_succ_succ]
      push_cast
      rw [add_comm]
    have hrearr :
        ((∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ℂ) • ((-X) ^ (k - j) * Y * X ^ (j + 1))) +
          (-X) ^ (k + 1) * Y) +
        ((∑ j ∈ Finset.range k, (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ (j + 1))) +
          Y * X ^ (k + 1)) =
        (((∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ℂ) • ((-X) ^ (k - j) * Y * X ^ (j + 1))) +
          (∑ j ∈ Finset.range k, (Nat.choose k j : ℂ) • ((-X) ^ (k - j) * Y * X ^ (j + 1)))) +
          Y * X ^ (k + 1)) + (-X) ^ (k + 1) * Y := by abel
    rw [hrearr, hmid]

/-- Explicit coercion from `Matrix (Fin N) (Fin N) ℂ` to the canonical sup-normed function space
    `Fin N → Fin N → ℂ`, keeping the inferred type strictly `Fin N → Fin N → ℂ`. -/
private def matToPi {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℂ :=
  fun i j => A i j

private lemma matToPi_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matToPi (A + B) = matToPi A + matToPi B := rfl

private lemma matToPi_smul {N : ℕ} (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    matToPi (r • A) = r • matToPi A := rfl

section DuhamelOp

open scoped Matrix.Norms.Operator

/-- Exact Baker–Hausdorff conjugation series in `Fin N → Fin N → ℂ`:
    `exp(-s X) Y exp(s X) = ∑' k, (s^k / k!) (-ad_X)^k(Y)`. -/
private lemma exp_conj_hasSum_pi {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    HasSum (fun k : ℕ => ((s ^ k / (k.factorial : ℝ)) : ℝ) • matToPi (adIter (-X) k Y))
      (matToPi (NormedSpace.exp ((-s) • X) * Y * NormedSpace.exp (s • X))) := by
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.completeSpace ℝ _
  let f : ℕ → Matrix (Fin N) (Fin N) ℂ := fun m => ((m.factorial : ℝ)⁻¹) • ((-s) • X) ^ m
  let g : ℕ → Matrix (Fin N) (Fin N) ℂ := fun n => Y * (((n.factorial : ℝ)⁻¹) • (s • X) ^ n)
  have hf_norm : Summable (fun m => ‖f m‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded
      (g := fun m : ℕ => ‖(-s) • X‖ ^ (m + 1) / ((m + 1).factorial : ℝ))
      ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖(-s) • X‖)) fun m => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos m))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hg_norm : Summable (fun n => ‖g n‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded
      (g := fun n : ℕ => ‖Y‖ * (‖s • X‖ ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖s • X‖)).mul_left ‖Y‖)
      fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    dsimp only [g]
    calc ‖Y * ((((n + 1).factorial : ℝ)⁻¹) • (s • X) ^ (n + 1))‖
        ≤ ‖Y‖ * ‖((((n + 1).factorial : ℝ)⁻¹) • (s • X) ^ (n + 1))‖ := norm_mul_le _ _
      _ = ‖Y‖ * ((((n + 1).factorial : ℝ)⁻¹) * ‖(s • X) ^ (n + 1)‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      _ ≤ ‖Y‖ * ((((n + 1).factorial : ℝ)⁻¹) * ‖s • X‖ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos n))
              (inv_nonneg.mpr (Nat.cast_nonneg _)))
            (norm_nonneg Y)
      _ = ‖Y‖ * (‖s • X‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) := by rw [div_eq_inv_mul]
  have hf_sum : ∑' m : ℕ, f m = NormedSpace.exp ((-s) • X) :=
    (congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) ((-s) • X)).symm
  have hg_sum : ∑' n : ℕ, g n = Y * NormedSpace.exp (s • X) := by
    have hexp_s : NormedSpace.exp (s • X) = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (s • X) ^ n :=
      congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) (s • X)
    have hs_sum : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (s • X) ^ n) := by
      refine Summable.of_norm ?_
      rw [← summable_nat_add_iff 1]
      refine Summable.of_norm_bounded
        (g := fun n : ℕ => ‖s • X‖ ^ (n + 1) / ((n + 1).factorial : ℝ))
        ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖s • X‖)) fun n => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos n))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [hexp_s]
    exact (hs_sum.hasSum.mul_left Y).tsum_eq
  have hprod : NormedSpace.exp ((-s) • X) * (Y * NormedSpace.exp (s • X)) =
      ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), f j * g (k - j) := by
    rw [← hf_sum, ← hg_sum]
    exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
  have htsum_eq : NormedSpace.exp ((-s) • X) * Y * NormedSpace.exp (s • X) =
      ∑' k : ℕ, ((s ^ k / (k.factorial : ℝ)) : ℝ) • adIter (-X) k Y := by
    rw [Matrix.mul_assoc, hprod]
    refine tsum_congr fun k => ?_
    have href : ∑ j ∈ Finset.range (k + 1), f j * g (k - j) =
        ∑ j ∈ Finset.range (k + 1), f (k - j) * g j := by
      have hrefl := Finset.sum_range_reflect (fun j => f (k - j) * g j) (k + 1)
      rw [← hrefl]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub1 : k + 1 - 1 - j = k - j := by omega
      rw [hsub1, Nat.sub_sub_self hjk]
    rw [href, adIter_neg_eq_sum_choose X Y k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp only [f, g]
    have hneg_smul : (-s) • X = s • (-X) := by rw [smul_neg, neg_smul]
    rw [hneg_smul, smul_pow, smul_pow]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, real_smul_eq_ofReal_smul]
    rw [Matrix.mul_assoc]
    congr 1
    have hchoose : ((Nat.choose k j : ℕ) : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hj_ne : (j.factorial : ℝ) ≠ 0 := by positivity
    have hkj_ne : ((k - j).factorial : ℝ) ≠ 0 := by positivity
    have hpow_s : s ^ (k - j) * s ^ j = s ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    have hreal : ((j.factorial : ℝ)⁻¹ * s ^ j) * (((k - j).factorial : ℝ)⁻¹ * s ^ (k - j)) =
        s ^ k / (k.factorial : ℝ) * (Nat.choose k j : ℝ) := by
      have hnum : (k.factorial : ℝ) *
          (((j.factorial : ℝ)⁻¹ * s ^ j) * (((k - j).factorial : ℝ)⁻¹ * s ^ (k - j))) =
          s ^ k * (Nat.choose k j : ℝ) := by
        rw [← hchoose]
        calc ((Nat.choose k j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ)) *
              (((j.factorial : ℝ)⁻¹ * s ^ j) * (((k - j).factorial : ℝ)⁻¹ * s ^ (k - j)))
            = (Nat.choose k j : ℝ) * (((j.factorial : ℝ) * (j.factorial : ℝ)⁻¹) *
                (((k - j).factorial : ℝ) * ((k - j).factorial : ℝ)⁻¹)) *
                (s ^ (k - j) * s ^ j) := by ring
          _ = (Nat.choose k j : ℝ) * (1 * 1) * s ^ k := by
              rw [mul_inv_cancel₀ hj_ne, mul_inv_cancel₀ hkj_ne, hpow_s]
          _ = s ^ k * (Nat.choose k j : ℝ) := by ring
      have hdiv : (((j.factorial : ℝ)⁻¹ * s ^ j) * (((k - j).factorial : ℝ)⁻¹ * s ^ (k - j))) =
          (s ^ k * (Nat.choose k j : ℝ)) / (k.factorial : ℝ) := by
        rw [eq_div_iff hk_ne]
        linarith
      rw [hdiv]
      ring
    have hreal' : (((j.factorial : ℝ)⁻¹ * s ^ j) * (((k - j).factorial : ℝ)⁻¹ * s ^ (k - j)) : ℂ) =
        (((s ^ k / (k.factorial : ℝ) * (Nat.choose k j : ℝ)) : ℝ) : ℂ) := by
      exact_mod_cast hreal
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, mul_assoc] using hreal'
  have hnorm_adIter : ∀ k : ℕ, ‖adIter (-X) k Y‖ ≤ (2 * ‖X‖) ^ k * ‖Y‖ := by
    intro k
    induction k with
    | zero => simp [adIter]
    | succ k ih =>
      change ‖(-X) * adIter (-X) k Y - adIter (-X) k Y * (-X)‖ ≤ _
      calc ‖(-X) * adIter (-X) k Y - adIter (-X) k Y * (-X)‖
          ≤ ‖(-X) * adIter (-X) k Y‖ + ‖adIter (-X) k Y * (-X)‖ := norm_sub_le _ _
        _ ≤ ‖-X‖ * ‖adIter (-X) k Y‖ + ‖adIter (-X) k Y‖ * ‖-X‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖X‖ * ‖adIter (-X) k Y‖ := by rw [norm_neg]; ring
        _ ≤ 2 * ‖X‖ * ((2 * ‖X‖) ^ k * ‖Y‖) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2 * ‖X‖) ^ (k + 1) * ‖Y‖ := by rw [pow_succ']; ring
  have hterm_sum : Summable (fun k : ℕ => ((s ^ k / (k.factorial : ℝ)) : ℝ) • adIter (-X) k Y) := by
    refine Summable.of_norm ?_
    refine Summable.of_norm_bounded
      (g := fun k : ℕ => (|s| * (2 * ‖X‖)) ^ k * ‖Y‖ / (k.factorial : ℝ))
      (((Real.summable_pow_div_factorial (|s| * (2 * ‖X‖))).mul_right ‖Y‖).congr fun k => by ring)
      fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_div,
      abs_pow]
    have hkf : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [hkf]
    calc |s| ^ k / (k.factorial : ℝ) * ‖adIter (-X) k Y‖
        ≤ |s| ^ k / (k.factorial : ℝ) * ((2 * ‖X‖) ^ k * ‖Y‖) :=
          mul_le_mul_of_nonneg_left (hnorm_adIter k) (by positivity)
      _ = (|s| * (2 * ‖X‖)) ^ k * ‖Y‖ / (k.factorial : ℝ) := by rw [mul_pow]; ring
  have hhs_op : HasSum (fun k : ℕ => ((s ^ k / (k.factorial : ℝ)) : ℝ) • adIter (-X) k Y)
      (NormedSpace.exp ((-s) • X) * Y * NormedSpace.exp (s • X)) := by
    rw [htsum_eq]
    exact hterm_sum.hasSum
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] (Fin N → Fin N → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℝ).symm.toLinearMap)
  exact hhs_op.map L.toAddMonoidHom L.continuous

/-- Entrywise continuity of the matrix exponential composed with any continuous map into
    `Fin N → Fin N → ℂ`. -/
private lemma continuous_exp_matrix_pi {N : ℕ} {α : Type*} [TopologicalSpace α]
    (g : α → Matrix (Fin N) (Fin N) ℂ) (hg : Continuous (fun a => matToPi (g a))) :
    Continuous (fun a : α => matToPi (NormedSpace.exp (g a))) := by
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.completeSpace ℝ _
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] (Fin N → Fin N → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℝ).symm.toLinearMap)
  let Linv : (Fin N → Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℝ).toLinearMap)
  exact L.continuous.comp (NormedSpace.exp_continuous.comp (Linv.continuous.comp hg))

/-- Derivative of the Duhamel homotopy path `u ↦ exp((1 - u) X) exp(u (X + t Y))`
    in the canonical sup-normed space `Fin N → Fin N → ℂ`. -/
private lemma hasDerivAt_duhamel_path {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (t s : ℝ) :
    HasDerivAt (F := Fin N → Fin N → ℂ)
      (fun u : ℝ =>
        matToPi (NormedSpace.exp ((1 - u) • X) * NormedSpace.exp (u • (X + t • Y))))
      (t • matToPi (NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • (X + t • Y)))) s := by
  have hsplit : ∀ u : ℝ, NormedSpace.exp ((1 - u) • X) =
      NormedSpace.exp X * NormedSpace.exp ((-u) • X) := by
    intro u
    have hadd : (1 - u) • X = X + (-u) • X := by rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]
    rw [hadd]
    exact Matrix.exp_add_of_commute X ((-u) • X) ((Commute.refl X).smul_right (-u))
  have hd1 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((1 - u) • X))
      (-(NormedSpace.exp ((1 - s) • X) * X)) s := by
    have hcomp := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (-s)).scomp s (hasDerivAt_neg s)
    have hmul : HasDerivAt (fun u : ℝ => NormedSpace.exp X * NormedSpace.exp ((-u) • X))
        (NormedSpace.exp X * ((-1 : ℝ) • (NormedSpace.exp ((-s) • X) * X))) s :=
      hcomp.const_mul (NormedSpace.exp X)
    have hfun : (fun u : ℝ => NormedSpace.exp X * NormedSpace.exp ((-u) • X)) =
        fun u : ℝ => NormedSpace.exp ((1 - u) • X) := funext fun u => (hsplit u).symm
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    rw [hsplit s]
    simp only [neg_one_smul, Matrix.mul_neg, Matrix.mul_assoc]
  have hd2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (X + t • Y)))
      ((X + t • Y) * NormedSpace.exp (s • (X + t • Y))) s :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (X + t • Y) s
  have hprod : HasDerivAt
      (fun u : ℝ => NormedSpace.exp ((1 - u) • X) * NormedSpace.exp (u • (X + t • Y)))
      (t • (NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • (X + t • Y)))) s := by
    refine (hd1.mul hd2).congr_deriv ?_
    simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
    abel
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] (Fin N → Fin N → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℝ).symm.toLinearMap)
  exact L.hasFDerivAt.comp_hasDerivAt s hprod

/-- Explicit uniform norm bound on the Duhamel kernel for `|t| ≤ 1` and `s ∈ [0, 1]`. -/
private lemma exists_bound_duhamelKernel {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∃ C : ℝ, ∀ t s : ℝ, |t| ≤ 1 → 0 ≤ s → s ≤ 1 →
      ‖matToPi (NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • (X + t • Y)))‖ ≤ C := by
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.completeSpace ℝ _
  set R : ℝ := ‖X‖ + ‖Y‖
  have hR_nonneg : 0 ≤ R := add_nonneg (norm_nonneg X) (norm_nonneg Y)
  set c1 : ℝ := ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ + 1
  have hc1_nonneg : 0 ≤ c1 := by positivity
  set M : ℝ := ∑' n : ℕ, c1 * (R ^ n / (n.factorial : ℝ))
  have hM_summable : Summable (fun n : ℕ => c1 * (R ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial R).mul_left c1
  have hM_nonneg : 0 ≤ M :=
    tsum_nonneg fun n => mul_nonneg hc1_nonneg
      (div_nonneg (pow_nonneg hR_nonneg n) (Nat.cast_nonneg _))
  have hexp_le : ∀ A : Matrix (Fin N) (Fin N) ℂ, ‖A‖ ≤ R → ‖NormedSpace.exp A‖ ≤ M := by
    intro A hA
    have hexpA : NormedSpace.exp A = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • A ^ n :=
      congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) A
    rw [hexpA]
    refine tsum_of_norm_bounded hM_summable.hasSum fun n => ?_
    cases n with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, div_one, mul_one,
        c1]
      linarith
    | succ n =>
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ← div_eq_inv_mul]
      have hpow : ‖A ^ (n + 1)‖ ≤ R ^ (n + 1) :=
        (norm_pow_le' A (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg A) hA _)
      have hdiv : ‖A ^ (n + 1)‖ / ((n + 1).factorial : ℝ) ≤
          R ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
      have hc1_ge : 1 ≤ c1 := by dsimp [c1]; linarith [norm_nonneg (1 : Matrix (Fin N) (Fin N) ℂ)]
      calc ‖A ^ (n + 1)‖ / ((n + 1).factorial : ℝ)
          ≤ R ^ (n + 1) / ((n + 1).factorial : ℝ) := hdiv
        _ = 1 * (R ^ (n + 1) / ((n + 1).factorial : ℝ)) := (one_mul _).symm
        _ ≤ c1 * (R ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hc1_ge
              (div_nonneg (pow_nonneg hR_nonneg _) (Nat.cast_nonneg _))
  refine ⟨M * ‖Y‖ * M, fun t s ht hs0 hs1 => ?_⟩
  have h1 : ‖(1 - s) • X‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
    calc (1 - s) * ‖X‖ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg X)
      _ = ‖X‖ := one_mul _
      _ ≤ R := le_add_of_nonneg_right (norm_nonneg Y)
  have h2 : ‖s • (X + t • Y)‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    have hxy : ‖X + t • Y‖ ≤ R := by
      have htY : |t| * ‖Y‖ ≤ 1 * ‖Y‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg Y)
      calc ‖X + t • Y‖ ≤ ‖X‖ + ‖t • Y‖ := norm_add_le _ _
        _ = ‖X‖ + |t| * ‖Y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ R := by dsimp only [R]; linarith
    calc s * ‖X + t • Y‖ ≤ 1 * R :=
        mul_le_mul hs1 hxy (norm_nonneg _) zero_le_one
      _ = R := one_mul R
  have hprod_le : ‖NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • (X + t • Y))‖ ≤
      M * ‖Y‖ * M := by
    calc ‖NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • (X + t • Y))‖
        ≤ ‖NormedSpace.exp ((1 - s) • X) * Y‖ * ‖NormedSpace.exp (s • (X + t • Y))‖ :=
          norm_mul_le _ _
      _ ≤ (‖NormedSpace.exp ((1 - s) • X)‖ * ‖Y‖) * ‖NormedSpace.exp (s • (X + t • Y))‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (M * ‖Y‖) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hexp_le _ h1) (norm_nonneg Y))
            (hexp_le _ h2) (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg Y))
  have hpi_le : ∀ A : Matrix (Fin N) (Fin N) ℂ, ‖matToPi A‖ ≤ ‖A‖ := fun A =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun j =>
        Matrix.norm_apply_le_linfty_opNorm A i j
  exact (hpi_le _).trans hprod_le

end DuhamelOp

/-- Continuity of matrix multiplication in the entrywise space `Fin N → Fin N → ℂ`. -/
private lemma continuous_matrix_mul_pi {N : ℕ} {α : Type*} [TopologicalSpace α]
    {f g : α → Matrix (Fin N) (Fin N) ℂ}
    (hf : Continuous (fun a => matToPi (f a)))
    (hg : Continuous (fun a => matToPi (g a))) :
    Continuous (fun a => matToPi (f a * g a)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [matToPi, Matrix.mul_apply]
  exact continuous_finsetSum Finset.univ fun k _ =>
    ((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hg))

/-- The canonical entrywise sup norm on `Fin N → Fin N → ℂ` is bounded by the Frobenius norm. -/
private lemma pi_norm_le_frobNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖matToPi A‖ ≤ frobNorm A := by
  refine (pi_norm_le_iff_of_nonneg (frobNorm_nonneg A)).mpr fun i => ?_
  refine (pi_norm_le_iff_of_nonneg (frobNorm_nonneg A)).mpr fun j => ?_
  change ‖A i j‖ ≤ frobNorm A
  have hsq : ‖A i j‖ ^ 2 ≤ frobNormSq A := by
    unfold frobNormSq
    have hj : ‖A i j‖ ^ 2 ≤ ∑ k : Fin N, ‖A i k‖ ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖A i k‖) (Finset.mem_univ j)
    have hi : (∑ k : Fin N, ‖A i k‖ ^ 2) ≤ ∑ r : Fin N, ∑ k : Fin N, ‖A r k‖ ^ 2 :=
      Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun k _ => sq_nonneg ‖A r k‖)
        (Finset.mem_univ i)
    exact hj.trans hi
  have hsq' : ‖A i j‖ ^ 2 ≤ frobNorm A ^ 2 := by rwa [frobNorm_sq]
  nlinarith [norm_nonneg (A i j), frobNorm_nonneg A]

/-- Duhamel integrand `exp((1 - s) X) * Y * exp(s (X + t Y))` in `Fin N → Fin N → ℂ`. -/
private def duhamelKernel {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (t s : ℝ) :
    Fin N → Fin N → ℂ :=
  matToPi (NormedSpace.exp ((1 - s) • X) * Y * NormedSpace.exp (s • (X + t • Y)))

/-- Continuity of the Duhamel integrand in the integration parameter `s`. -/
private lemma continuous_duhamelKernel_snd {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Continuous (fun s : ℝ => duhamelKernel X Y t s) := by
  have h1 : Continuous (fun s : ℝ => matToPi (NormedSpace.exp ((1 - s) • X))) :=
    continuous_exp_matrix_pi (fun s : ℝ => (1 - s) • X)
      ((continuous_const.sub continuous_id).smul continuous_const)
  have h2 : Continuous (fun s : ℝ => matToPi (NormedSpace.exp (s • (X + t • Y)))) :=
    continuous_exp_matrix_pi (fun s : ℝ => s • (X + t • Y))
      (continuous_id.smul continuous_const)
  exact continuous_matrix_mul_pi (continuous_matrix_mul_pi h1 continuous_const) h2

/-- Continuity of the Duhamel integrand in the perturbation parameter `t`. -/
private lemma continuous_duhamelKernel_fst {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (s : ℝ) :
    Continuous (fun t : ℝ => duhamelKernel X Y t s) := by
  have h1 : Continuous (fun _ : ℝ => matToPi (NormedSpace.exp ((1 - s) • X) * Y)) :=
    continuous_const
  have hg : Continuous (fun t : ℝ => matToPi (s • (X + t • Y))) :=
    ((continuous_const : Continuous (fun _ : ℝ => matToPi X)).add
      (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => matToPi Y)))).const_smul s
  have h2 : Continuous (fun t : ℝ => matToPi (NormedSpace.exp (s • (X + t • Y)))) :=
    continuous_exp_matrix_pi (fun t : ℝ => s • (X + t • Y)) hg
  exact continuous_matrix_mul_pi h1 h2

/-- Step 1 of Duhamel's formula: FTC identity in `Fin N → Fin N → ℂ`
    `exp(X + t Y) - exp(X) = t • ∫ s in 0..1, exp((1 - s) X) Y exp(s (X + t Y))`. -/
lemma exp_add_sub_exp_eq_integral {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    matToPi (NormedSpace.exp (X + t • Y)) - matToPi (NormedSpace.exp X) =
      t • ∫ s in (0 : ℝ)..1, duhamelKernel X Y t s := by
  let φ : ℝ → Fin N → Fin N → ℂ := fun s =>
    matToPi (NormedSpace.exp ((1 - s) • X) * NormedSpace.exp (s • (X + t • Y)))
  have hF_cont : Continuous (fun s : ℝ => duhamelKernel X Y t s) :=
    continuous_duhamelKernel_snd X Y t
  have hint : IntervalIntegrable (fun s => t • duhamelKernel X Y t s) volume 0 1 :=
    (hF_cont.const_smul t).intervalIntegrable 0 1
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := φ) (fun s _ => hasDerivAt_duhamel_path X Y t s) hint
  rw [intervalIntegral.integral_smul] at hval
  have hφ1 : φ 1 = matToPi (NormedSpace.exp (X + t • Y)) := by
    simp [φ, NormedSpace.exp_zero]
  have hφ0 : φ 0 = matToPi (NormedSpace.exp X) := by
    simp [φ, NormedSpace.exp_zero]
  rw [hφ1, hφ0] at hval
  exact hval.symm

/-- Step 2 of Duhamel's formula: term-by-term integral evaluation in `Fin N → Fin N → ℂ`
    `∫ s in 0..1, exp(-s X) Y exp(s X) = dExpOp X Y`. -/
lemma integral_exp_conj_eq_dExpOp {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∫ s in (0 : ℝ)..1,
      matToPi (NormedSpace.exp ((-s) • X) * Y * NormedSpace.exp (s • X)) =
    matToPi (dExpOp X Y) := by
  let G : ℕ → ℝ → Fin N → Fin N → ℂ := fun k s =>
    ((s ^ k / (k.factorial : ℝ)) : ℝ) • matToPi (adIter (-X) k Y)
  let B : ℕ → ℝ → ℝ := fun k _ => ((2 * frobNorm X) ^ k * frobNorm Y) / (k.factorial : ℝ)
  have hfrob_neg : frobNorm (-X) = frobNorm X := by unfold frobNorm frobNormSq; simp
  have hfrob_adIter : ∀ k : ℕ, frobNorm (adIter (-X) k Y) ≤ (2 * frobNorm X) ^ k * frobNorm Y := by
    intro k
    induction k with
    | zero => simp [adIter]
    | succ k ih =>
      change frobNorm ((-X) * adIter (-X) k Y - adIter (-X) k Y * (-X)) ≤ _
      have htri := frobNorm_sub_le ((-X) * adIter (-X) k Y) (adIter (-X) k Y * (-X))
      have hm1 := frobNorm_mul_le (-X) (adIter (-X) k Y)
      have hm2 := frobNorm_mul_le (adIter (-X) k Y) (-X)
      rw [hfrob_neg] at hm1 hm2
      have h2x : 0 ≤ 2 * frobNorm X := mul_nonneg (by norm_num) (frobNorm_nonneg X)
      have hle : frobNorm ((-X) * adIter (-X) k Y - adIter (-X) k Y * (-X)) ≤
          2 * frobNorm X * frobNorm (adIter (-X) k Y) := by linarith
      calc frobNorm ((-X) * adIter (-X) k Y - adIter (-X) k Y * (-X))
          ≤ 2 * frobNorm X * frobNorm (adIter (-X) k Y) := hle
        _ ≤ 2 * frobNorm X * ((2 * frobNorm X) ^ k * frobNorm Y) :=
            mul_le_mul_of_nonneg_left ih h2x
        _ = (2 * frobNorm X) ^ (k + 1) * frobNorm Y := by rw [pow_succ']; ring
  have hnorm_adIter : ∀ k : ℕ,
      ‖matToPi (adIter (-X) k Y)‖ ≤ (2 * frobNorm X) ^ k * frobNorm Y :=
    fun k => (pi_norm_le_frobNorm _).trans (hfrob_adIter k)
  have hB_sum : Summable (fun k : ℕ => ((2 * frobNorm X) ^ k * frobNorm Y) / (k.factorial : ℝ)) :=
    ((Real.summable_pow_div_factorial (2 * frobNorm X)).mul_right (frobNorm Y)).congr
      fun k => by ring
  have hB_int : IntervalIntegrable (fun s : ℝ => ∑' k : ℕ, B k s) volume 0 1 := by
    simp [B]
  have hhs := intervalIntegral.hasSum_integral_of_dominated_convergence (F := G) B
    (fun k => (((continuous_pow k).div_const _).smul continuous_const).aestronglyMeasurable)
    (fun k => ae_of_all _ fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      dsimp only [G, B]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (le_of_lt hs.1)]
      have hkf : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [hkf]
      have hs1 : s ^ k ≤ 1 := pow_le_one₀ (le_of_lt hs.1) hs.2
      calc s ^ k / (k.factorial : ℝ) * ‖matToPi (adIter (-X) k Y)‖
          ≤ 1 / (k.factorial : ℝ) * ((2 * frobNorm X) ^ k * frobNorm Y) :=
            mul_le_mul (div_le_div_of_nonneg_right hs1 (Nat.cast_nonneg _))
              (hnorm_adIter k) (norm_nonneg _) (by positivity)
        _ = (2 * frobNorm X) ^ k * frobNorm Y / (k.factorial : ℝ) := by ring)
    (ae_of_all _ fun _ _ => hB_sum)
    hB_int
    (ae_of_all _ fun s _ => exp_conj_hasSum_pi X Y s)
  have hterm_int : ∀ k : ℕ, ∫ s in (0 : ℝ)..1, G k s = matToPi (dExpOpTerm X Y k) := by
    intro k
    dsimp only [G]
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow]
    have h1 : (1 : ℝ) ^ (k + 1) = 1 := one_pow _
    have h0 : (0 : ℝ) ^ (k + 1) = 0 := zero_pow (Nat.succ_ne_zero k)
    rw [h1, h0, sub_zero]
    unfold dExpOpTerm
    rw [adIter_neg_eq X Y k, matToPi_smul, matToPi_smul, smul_smul]
    congr 1
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have h1k : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1k, hkf]
  simp_rw [hterm_int] at hhs
  have htsum_matToPi : (∑' k : ℕ, matToPi (dExpOpTerm X Y k)) = matToPi (dExpOp X Y) := by
    ext i j
    have hcont : Continuous (fun f : Fin N → Fin N → ℂ => f i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have h1 : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range M, matToPi (dExpOpTerm X Y k)) i j)
        atTop (nhds ((∑' k : ℕ, matToPi (dExpOpTerm X Y k)) i j)) :=
      hcont.continuousAt.tendsto.comp hhs.summable.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range M, dExpOpTerm X Y k) i j)
        atTop (nhds ((dExpOp X Y) i j)) := by
      have hcm : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact hcm.continuousAt.tendsto.comp (summable_dExpOpTerm X Y).hasSum.tendsto_sum_nat
    have heq : (fun M : ℕ => (∑ k ∈ Finset.range M, matToPi (dExpOpTerm X Y k)) i j) =
        fun M : ℕ => (∑ k ∈ Finset.range M, dExpOpTerm X Y k) i j := funext fun M => by
      simp [Finset.sum_apply, Matrix.sum_apply, matToPi]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  exact hhs.tsum_eq.symm.trans htsum_matToPi

/-- **Exact Duhamel Differential of the Matrix Exponential Map**:
    `d/dt|_{t=0} exp(X + t Y) = exp(X) * dExpOp X Y` in `Fin N → Fin N → ℂ`. -/
theorem hasDerivAt_exp_add_smul {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (F := Fin N → Fin N → ℂ)
      (fun t : ℝ => (NormedSpace.exp (X + t • Y) : Matrix (Fin N) (Fin N) ℂ))
      (NormedSpace.exp X * dExpOp X Y) 0 := by
  change HasDerivAt (F := Fin N → Fin N → ℂ)
    (fun t : ℝ => matToPi (NormedSpace.exp (X + t • Y)))
    (matToPi (NormedSpace.exp X * dExpOp X Y)) 0
  have hderiv_int : HasDerivAt (F := Fin N → Fin N → ℂ)
      (fun t : ℝ => matToPi (NormedSpace.exp (X + t • Y)))
      (∫ s in (0 : ℝ)..1, duhamelKernel X Y 0 s) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope_eq : ∀ᶠ t : ℝ in nhdsWithin 0 ({0}ᶜ),
        t⁻¹ • (matToPi (NormedSpace.exp (X + (0 + t) • Y)) -
          matToPi (NormedSpace.exp (X + (0 : ℝ) • Y))) =
        ∫ s in (0 : ℝ)..1, duhamelKernel X Y t s := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
      simp only [zero_add, zero_smul, add_zero]
      rw [exp_add_sub_exp_eq_integral X Y t, inv_smul_smul₀ ht0]
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hslope_eq) ?_
    obtain ⟨C, hC⟩ := exists_bound_duhamelKernel X Y
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun t => (continuous_duhamelKernel_snd X Y t).aestronglyMeasurable) ?_
      intervalIntegrable_const ?_
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht
      refine ae_of_all _ fun s hs => ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      have ht_le : |t| ≤ 1 := by
        have hlt : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        exact le_of_lt hlt
      exact hC t s ht_le (le_of_lt hs.1) hs.2
    · refine ae_of_all _ fun s _ => ?_
      exact (continuous_duhamelKernel_fst X Y s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hint_eq : ∫ s in (0 : ℝ)..1, duhamelKernel X Y 0 s =
      matToPi (NormedSpace.exp X * dExpOp X Y) := by
    have hF0 : ∀ s : ℝ, duhamelKernel X Y 0 s =
        matToPi (NormedSpace.exp X * (NormedSpace.exp ((-s) • X) * Y * NormedSpace.exp (s • X))) := by
      intro s
      unfold duhamelKernel
      simp only [zero_smul, add_zero]
      have hadd : (1 - s) • X = X + (-s) • X := by rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]
      rw [hadd, Matrix.exp_add_of_commute X ((-s) • X) ((Commute.refl X).smul_right (-s))]
      simp only [Matrix.mul_assoc]
    simp_rw [hF0]
    let Lmul : (Fin N → Fin N → ℂ) →L[ℝ] (Fin N → Fin N → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun Z => matToPi (NormedSpace.exp X * Matrix.of Z)
          map_add' := fun A B => by
            change matToPi (NormedSpace.exp X * (Matrix.of A + Matrix.of B)) = _
            rw [Matrix.mul_add, matToPi_add]
          map_smul' := fun r A => by
            change matToPi (NormedSpace.exp X * (r • Matrix.of A)) = _
            rw [Matrix.mul_smul, matToPi_smul]; rfl }
    have hint_conj : IntervalIntegrable
        (fun s : ℝ => matToPi (NormedSpace.exp ((-s) • X) * Y * NormedSpace.exp (s • X)))
        volume 0 1 := by
      have h1 : Continuous (fun s : ℝ => matToPi (NormedSpace.exp ((-s) • X))) :=
        continuous_exp_matrix_pi (fun s : ℝ => (-s) • X)
          (continuous_neg.smul continuous_const)
      have h2 : Continuous (fun s : ℝ => matToPi (NormedSpace.exp (s • X))) :=
        continuous_exp_matrix_pi (fun s : ℝ => s • X)
          (continuous_id.smul continuous_const)
      have hc_conj : Continuous (fun s : ℝ =>
          matToPi (NormedSpace.exp ((-s) • X) * Y * NormedSpace.exp (s • X))) :=
        continuous_matrix_mul_pi (continuous_matrix_mul_pi h1 continuous_const) h2
      exact hc_conj.intervalIntegrable 0 1
    have hpull : ∫ s in (0 : ℝ)..1,
          matToPi (NormedSpace.exp X * (NormedSpace.exp ((-s) • X) * Y * NormedSpace.exp (s • X))) =
        Lmul (∫ s in (0 : ℝ)..1,
          matToPi (NormedSpace.exp ((-s) • X) * Y * NormedSpace.exp (s • X))) :=
      Lmul.intervalIntegral_comp_comm hint_conj
    rw [hpull, integral_exp_conj_eq_dExpOp X Y]
    rfl
  rw [hint_eq] at hderiv_int
  exact hderiv_int

/-! ## Section 8: Flat Abelian `U(1)` Contrast (`ad_X = 0`, `det(dExp_X) = 1` Identically) -/

/-- The 1D real Lie algebra `u(1) = {X ∈ M₁(ℂ) | X† = -X}` of `AbelianObstruction.U1`. -/
def IsInu1 (X : Matrix (Fin 1) (Fin 1) ℂ) : Prop :=
  star X = -X

/-- Unit-norm basis generator `i · I₁ ∈ u(1)` of `AbelianObstruction.U1`. -/
def u1Gen : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ => Complex.I

/-- `1 × 1` real adjoint matrix of `ad_X` on the 1D Lie algebra `u(1)`. -/
def adU1Matrix (X : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ => (Matrix.trace (star u1Gen * adOp X u1Gen)).re

/-- `1 × 1` exponential-differential matrix `dExp_X = ∑' k, ((k + 1)!)⁻¹ (-ad_X)^k` on `u(1)`. -/
def dExpU1Matrix (X : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℝ :=
  ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • (-(adU1Matrix X)) ^ k

theorem adOp_u1_eq_zero (X Y : Matrix (Fin 1) (Fin 1) ℂ) : adOp X Y = 0 :=
  AbelianObstruction.su1_abelian X Y

theorem dExpOp_u1_eq_id (X Y : Matrix (Fin 1) (Fin 1) ℂ) : dExpOp X Y = Y := by
  unfold dExpOp
  rw [tsum_eq_single 0]
  · simp [dExpOpTerm, adIter]
  · intro k hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k =>
      unfold dExpOpTerm adIter
      rw [adOp_u1_eq_zero, smul_zero]

theorem adU1Matrix_eq_zero (X : Matrix (Fin 1) (Fin 1) ℂ) : adU1Matrix X = 0 := by
  ext i j
  unfold adU1Matrix
  rw [adOp_u1_eq_zero]
  simp

theorem dExpU1Matrix_eq_one (X : Matrix (Fin 1) (Fin 1) ℂ) : dExpU1Matrix X = 1 := by
  unfold dExpU1Matrix
  rw [adU1Matrix_eq_zero, neg_zero, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [zero_pow hk, smul_zero]

theorem det_dExpU1Matrix_eq_one (X : Matrix (Fin 1) (Fin 1) ℂ) : (dExpU1Matrix X).det = 1 := by
  rw [dExpU1Matrix_eq_one, Matrix.det_one]

/-! ## Section 9: Canonical Gap Specification and Proof (`YM-W616`) -/

/-- **Gap YM-W616 (Curved `SU(N)` Exponential-Map Haar Jacobian & Small-Field Expansion)**:
    1. For every `N ≥ 2` and `X, Y ∈ su(N)`:
       - `adMatrix N X` in the generalized Gell-Mann basis `ChatterjeeRecursion.gellMann` is
         skew-symmetric, traceless, and obeys the exact Killing form identity
         `Tr(ad_X ad_Y) = 2 N Re Tr(X Y) = -2 N Re Tr(X† Y)` and `‖ad_X‖_F² = 2 N ‖X‖_F²`;
       - `dExpMatrix N X = ∑' k, ((k + 1)!)⁻¹ (-adMatrix N X)^k` and `dExpOp X Y` converge
         absolutely, preserve `su(N)`, agree in Gell-Mann coordinates, satisfy the exact
         functional identity `ad_X * dExp_X = dExp_X * ad_X = 1 - exp(-ad_X)`, and realize
         the exact Duhamel derivative `d/dt|_{t=0} exp(X + t Y) = exp(X) * dExpOp X Y`.
    2. For every `N ≥ 2`, on the concrete small-field ball `‖X‖_F ≤ δ₀(N) := 1 / √(2 N)`:
       - `‖dExpMatrix N X - I‖_F ≤ (3/4) √(2 N) ‖X‖_F < 1`;
       - on the sharp `N`-independent injectivity ball `‖X‖_F < √2 π`, `0 < det(dExpMatrix N X)`;
       - on `‖X‖_F ≤ 1`, `det(dExpMatrix N X)` obeys the exact quadratic expansion
         `0 ≤ det(dExpMatrix N X) - (1 - (N / 12) ‖X‖_F²) ≤ (N² / 144) ‖X‖_F⁴ ≤ (N² / 144) ‖X‖_F³`,
         and strict curvature contraction `det(dExpMatrix N X) < 1` whenever `0 < ‖X‖_F ≤ 1`.
    3. Flat `U(1)` contrast: for every `X ∈ u(1)`, `ad X = 0`, `dExp_X = I`, and `det(dExp_X) = 1`
       identically. -/
def Stmt_SUNExpMapJacobianExpansion : Prop :=
  (∀ (N : ℕ), 2 ≤ N →
    ∀ (X Y : Matrix (Fin N) (Fin N) ℂ),
      LoopEquations.IsInsuN X → LoopEquations.IsInsuN Y →
      (adMatrix N X)ᵀ = -(adMatrix N X) ∧
      Matrix.trace (adMatrix N X) = 0 ∧
      Matrix.trace (adMatrix N X * adMatrix N Y) = 2 * (N : ℝ) * (Matrix.trace (X * Y)).re ∧
      Matrix.trace (adMatrix N X * adMatrix N Y) = -2 * (N : ℝ) * (Matrix.trace (X * star Y)).re ∧
      realFrobNormSq (adMatrix N X) = 2 * (N : ℝ) * BalabanSmallField.frobNormSq X ∧
      Summable (dExpTerm N X) ∧
      Summable (dExpOpTerm X Y) ∧
      LoopEquations.IsInsuN (dExpOp X Y) ∧
      gellMannCoord N (dExpOp X Y) = (dExpMatrix N X).mulVec (gellMannCoord N Y) ∧
      adMatrix N X * dExpMatrix N X = 1 - NormedSpace.exp (-(adMatrix N X)) ∧
      dExpMatrix N X * adMatrix N X = 1 - NormedSpace.exp (-(adMatrix N X)) ∧
      HasDerivAt (F := Fin N → Fin N → ℂ)
        (fun t : ℝ => (NormedSpace.exp (X + t • Y) : Matrix (Fin N) (Fin N) ℂ))
        (NormedSpace.exp X * dExpOp X Y) 0) ∧
  (∀ (N : ℕ), 2 ≤ N →
    let δ₀ : ℝ := 1 / Real.sqrt (2 * (N : ℝ))
    0 < δ₀ ∧
    (∀ (X : Matrix (Fin N) (Fin N) ℂ), LoopEquations.IsInsuN X →
      (BalabanBlockSpin.frobNorm X ≤ δ₀ →
        realFrobNorm (dExpMatrix N X - 1) ≤
          (3 / 4 : ℝ) * Real.sqrt (2 * (N : ℝ)) * BalabanBlockSpin.frobNorm X ∧
        realFrobNorm (dExpMatrix N X - 1) < 1) ∧
      (BalabanBlockSpin.frobNorm X < Real.sqrt 2 * Real.pi →
        0 < (dExpMatrix N X).det) ∧
      (BalabanBlockSpin.frobNorm X ≤ 1 →
        1 - ((N : ℝ) / 12) * BalabanSmallField.frobNormSq X ≤ (dExpMatrix N X).det ∧
        |(dExpMatrix N X).det - (1 - ((N : ℝ) / 12) * BalabanSmallField.frobNormSq X)| ≤
          ((N : ℝ) ^ 2 / 144) * BalabanBlockSpin.frobNorm X ^ 4 ∧
        |(dExpMatrix N X).det - (1 - ((N : ℝ) / 12) * BalabanSmallField.frobNormSq X)| ≤
          ((N : ℝ) ^ 2 / 144) * BalabanBlockSpin.frobNorm X ^ 3) ∧
      (0 < BalabanBlockSpin.frobNorm X → BalabanBlockSpin.frobNorm X ≤ 1 →
        (dExpMatrix N X).det < 1))) ∧
  (∀ (X : Matrix (Fin 1) (Fin 1) ℂ), IsInu1 X →
    adU1Matrix X = 0 ∧
    dExpU1Matrix X = 1 ∧
    (dExpU1Matrix X).det = 1 ∧
    (∀ Y : Matrix (Fin 1) (Fin 1) ℂ, adOp X Y = 0 ∧ dExpOp X Y = Y))

theorem sun_exp_map_jacobian_expansion : Stmt_SUNExpMapJacobianExpansion := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN X Y hX hY
    have hN1 : 1 ≤ N := by omega
    exact ⟨adMatrix_transpose hX, trace_adMatrix hX, trace_adMatrix_mul hN1 hX hY,
      trace_adMatrix_mul_star hN1 hX hY, realFrobNormSq_adMatrix hN1 hX,
      summable_dExpTerm N X, summable_dExpOpTerm X Y, dExpOp_isInsuN hX hY,
      gellMannCoord_dExpOp hX hY, adMatrix_mul_dExpMatrix N X, dExpMatrix_mul_adMatrix N X,
      hasDerivAt_exp_add_smul X Y⟩
  · intro N hN
    have hN1 : 1 ≤ N := by omega
    have hδpos : (0 : ℝ) < 1 / Real.sqrt (2 * (N : ℝ)) := by
      have h2N : (0 : ℝ) < 2 * (N : ℝ) := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      exact div_pos one_pos (Real.sqrt_pos.mpr h2N)
    refine ⟨hδpos, fun X hX => ?_⟩
    refine ⟨fun hsmall => realFrobNorm_dExpMatrix_sub_one_le hN1 hX hsmall,
      fun hball => det_dExpMatrix_pos hN1 hX hball,
      fun h1 => ?_,
      fun hpos h1 => (det_dExpMatrix_quadratic_expansion hN1 hX h1).2.2.2 hpos⟩
    have hq := det_dExpMatrix_quadratic_expansion hN1 hX h1
    exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
  · intro X _
    exact ⟨adU1Matrix_eq_zero X, dExpU1Matrix_eq_one X, det_dExpU1Matrix_eq_one X,
      fun Y => ⟨adOp_u1_eq_zero X Y, dExpOp_u1_eq_id X Y⟩⟩

end YangMillsMassGap.Research.SUNHaarExpJacobian

