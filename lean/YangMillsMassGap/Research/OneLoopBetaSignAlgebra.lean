import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.ContinuumBridge
import YangMillsMassGap.Research.BakryEmerySUN
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Exact One-Loop Asymptotic-Freedom Spin-1 Decomposition (`YM-W623`)

Building directly on `Defs.betaCoeff0`, `BakryEmerySUN.killingForm_gellMann` (adjoint Casimir
`C_A(SU(N)) = N`), `ChatterjeeRecursion.trace_gellMann` (fundamental Dynkin index `T_F = 1/2`),
and `AbelianObstruction.su1_abelian` (vanishing Abelian Lie bracket `C_A(U(1)) = 0`), this module
formalizes the exact algebraic **Nielsen–Hughes / Gross–Wilczek–Politzer one-loop beta-function
decomposition**:

1. **Nielsen–Hughes spin-1 antiscreening vs. diamagnetic+ghost screening (`11/3 = 4 - 1/3`)**:
   - From the verified Gell-Mann structure constants `BakryEmerySUN.structureConst`, we define
     the Killing form contraction `killingFormEntry N c d = ∑_{a,b} f_{abc} f_{abd}` and the
     averaged adjoint Casimir `adjointCasimirSUN N` (`= N` for `N ≥ 2`, `= 0` for `N = 1`),
     alongside the fundamental Dynkin index `dynkinIndexFundSUN N` (`= 1/2` for `N ≥ 2`).
   - Defining paramagnetic spin-1 antiscreening `bPara(C_A) = 4 C_A / (8 π²)` and
     diamagnetic+ghost screening `bDia(C_A) = -C_A / (24 π²)`, we prove for all `N ≥ 2`:
     `bParaSUN N > 0`, `bDiaSUN N < 0`, `bParaSUN N / (-bDiaSUN N) = 12`, and
     `bParaSUN N + bDiaSUN N = Defs.betaCoeff0 N = 11 N / (24 π²) > 0`.
2. **Exact `N_f` Dirac fermion & `N_s` complex scalar matter threshold & QCD `N_f ≤ 16` bound**:
   - With `oneLoopBetaMatter N Nf Ns = (11 N - 2 N_f - N_s / 2) / (24 π²)` (for `N ≥ 2`),
     we prove `0 < oneLoopBetaMatter N Nf Ns ↔ 2 N_f + N_s / 2 < 11 N`,
     the exact 3-color QCD threshold `0 < oneLoopBetaMatter 3 Nf 0 ↔ Nf ≤ 16` with sharp
     boundary evaluations at `N_f = 16, 17`, the 6-flavor Standard Model QCD value `7 / (8 π²)`,
     and the Standard Model `SU(2)_L` (`N = 2, N_f = 6, N_s = 1`) value `19 / (48 π²)`.
3. **`U(1)` vanishing adjoint Casimir & QED IR-freedom / Landau-pole sign**:
   - On `u(1)`, the Lie bracket vanishes identically, yielding `adjointCasimirU1 = 0`,
     `bPara adjointCasimirU1 = 0`, `bDia adjointCasimirU1 = 0`, and
     `b_0^{U(1)}(N_f, N_s) ≤ 0` (strictly `< 0` whenever charged fermions or scalars are present,
     and `= 0` for pure free 4D Maxwell), contrasting with the hardcoded `Defs.betaCoeff0 1 ≠ 0`.
4. **One-loop RG flow sign dichotomy**:
   - Solving `d(g²)/d(ln μ) = -b₀ g⁴` (`dg/d(ln μ) = -(b₀/2) g³`), `b₀ > 0` (`SU(N)`, `N ≥ 2`)
     forces UV asymptotic freedom `g²(μ) → 0⁺` as `μ → ∞` with exact lattice dimensional
     transmutation `a · Λ_YM = exp(-β / (2 N b₀(N)))`, whereas `b₀ < 0` (`U(1)` QED with charged
     matter) forces IR freedom `g²(μ) → 0⁺` as `μ → 0⁺` and divergence to `+∞` at a finite UV
     Landau pole `μ_L = μ₀ exp(1 / ((-b₀) g₀²)) > μ₀`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap Filter Topology
  YangMillsMassGap.Research.ChatterjeeRecursion
  YangMillsMassGap.Research.BakryEmerySUN
  YangMillsMassGap.Research.AbelianObstruction

namespace YangMillsMassGap.Research.OneLoopBetaSignAlgebra

/-! ## 1. Group-Theoretic Invariants from `BakryEmerySUN` and `ChatterjeeRecursion` -/

/-- Killing form contraction `K_{cd}(N) = ∑_{a,b} f_{abc} f_{abd}` in the generalized
    Gell-Mann basis of `su(N)`. -/
def killingFormEntry (N : ℕ) (c d : GellMannIndex N) : ℝ :=
  ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
    structureConst N a b c * structureConst N a b d

/-- Intrinsic adjoint Casimir `C_A(SU(N))` extracted as the normalized Killing trace
    `(1 / dim su(N)) ∑_c ∑_{a,b} f_{abc}²`. Evaluates to `N` for `N ≥ 2` and `0` for `N = 1`. -/
def adjointCasimirSUN (N : ℕ) : ℝ :=
  (∑ c : GellMannIndex N, killingFormEntry N c c) / (Fintype.card (GellMannIndex N) : ℝ)

/-- Intrinsic fundamental Dynkin index `T_F(SU(N))` extracted from the generalized Gell-Mann
    trace normalization `(1 / dim su(N)) ∑_a (-Re Tr(T_a²))`. Evaluates to `1/2` for `N ≥ 2`. -/
def dynkinIndexFundSUN (N : ℕ) : ℝ :=
  (∑ a : GellMannIndex N, -(Matrix.trace (gellMann N a * gellMann N a)).re) /
    (Fintype.card (GellMannIndex N) : ℝ)

/-- Unit anti-Hermitian generator `i • 1` of the Abelian Lie algebra `u(1)`. -/
def u1Generator : Matrix (Fin 1) (Fin 1) ℂ :=
  Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)

/-- Abelian `u(1)` structure constant `f_{u(1)}(X, Y, Z) = Re(-2 Tr(Z [X, Y]))`. -/
def u1StructureConst (X Y Z : Matrix (Fin 1) (Fin 1) ℂ) : ℝ :=
  (-2 * Matrix.trace (Z * (X * Y - Y * X))).re

/-- Adjoint Casimir `C_A(U(1))` of the 1D Abelian Lie algebra `u(1)`. -/
def adjointCasimirU1 : ℝ :=
  (u1StructureConst u1Generator u1Generator u1Generator) ^ 2

/-- Exact Killing form contraction `K_{cd}(N) = N δ_{cd}` from `BakryEmerySUN.killingForm_gellMann`. -/
theorem killingFormEntry_eq {N : ℕ} (hN : 1 ≤ N) (c d : GellMannIndex N) :
    killingFormEntry N c d = if c = d then (N : ℝ) else 0 :=
  killingForm_gellMann hN c d

/-- Cardinality of `GellMannIndex N` as a positive real number for `N ≥ 2`. -/
lemma card_gellMannIndex_pos {N : ℕ} (hN : 2 ≤ N) :
    (0 : ℝ) < (Fintype.card (GellMannIndex N) : ℝ) := by
  rw [card_gellMannIndex]
  have h1 : 1 ≤ N ^ 2 - 1 := by
    have : 4 ≤ N ^ 2 := by nlinarith
    omega
  exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 1) h1)

/-- For every `N ≥ 2`, the Killing-derived adjoint Casimir of `SU(N)` is `C_A(SU(N)) = N`. -/
theorem adjointCasimirSUN_eq {N : ℕ} (hN : 2 ≤ N) :
    adjointCasimirSUN N = (N : ℝ) := by
  unfold adjointCasimirSUN
  have hterm : ∀ c : GellMannIndex N, killingFormEntry N c c = (N : ℝ) := fun c => by
    rw [killingFormEntry_eq (by omega) c c, ite_eq_left rfl]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (GellMannIndex N) : ℝ) ≠ 0 :=
    ne_of_gt (card_gellMannIndex_pos hN)
  exact mul_div_cancel_left₀ (N : ℝ) hcard

/-- For `N = 1`, `su(1)` is 0-dimensional and `adjointCasimirSUN 1 = 0`. -/
theorem adjointCasimirSUN_one : adjointCasimirSUN 1 = 0 := by
  unfold adjointCasimirSUN
  have hcard : Fintype.card (GellMannIndex 1) = 0 := by
    rw [card_gellMannIndex]
    norm_num
  rw [hcard]
  simp

/-- For every `N ≥ 2`, the Gell-Mann fundamental Dynkin index is `T_F(SU(N)) = 1 / 2`. -/
theorem dynkinIndexFundSUN_eq {N : ℕ} (hN : 2 ≤ N) :
    dynkinIndexFundSUN N = 1 / 2 := by
  unfold dynkinIndexFundSUN
  have hterm : ∀ a : GellMannIndex N,
      -(Matrix.trace (gellMann N a * gellMann N a)).re = (1 / 2 : ℝ) := fun a => by
    rw [trace_gellMann N a a, ite_eq_left rfl]
    norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (GellMannIndex N) : ℝ) ≠ 0 :=
    ne_of_gt (card_gellMannIndex_pos hN)
  exact mul_div_cancel_left₀ (1 / 2 : ℝ) hcard

/-- The `u(1)` generator `i • 1` is anti-Hermitian. -/
lemma u1Generator_antiHermitian : star u1Generator = -u1Generator := by
  ext i j
  fin_cases i; fin_cases j
  simp [u1Generator, Matrix.star_apply]

/-- Every structure constant of `u(1)` vanishes identically by `AbelianObstruction.su1_abelian`. -/
theorem u1StructureConst_eq_zero (X Y Z : Matrix (Fin 1) (Fin 1) ℂ) :
    u1StructureConst X Y Z = 0 := by
  unfold u1StructureConst
  rw [su1_abelian X Y, Matrix.mul_zero, Matrix.trace_zero, mul_zero, Complex.zero_re]

/-- The Abelian adjoint Casimir vanishes identically: `C_A(U(1)) = 0`. -/
theorem adjointCasimirU1_eq_zero : adjointCasimirU1 = 0 := by
  unfold adjointCasimirU1
  rw [u1StructureConst_eq_zero]
  ring

/-! ## 2. Nielsen–Hughes / Gross–Wilczek–Politzer Spin-1 Decomposition (`11/3 = 4 - 1/3`) -/

/-- Universal Nielsen–Hughes (1981) magnetic susceptibility spin factor
    `(-1)^{2S} (4 S² - 1/3)` per two real on-shell polarization degrees of freedom:
    - Spin `1` boson (gluon): `+(4 - 1/3) = +11/3` (paramagnetic `+4`, diamagnetic+ghost `-1/3`);
    - Spin `1/2` Weyl fermion: `-(1 - 1/3) = -2/3` (`-4/3` per Dirac fermion);
    - Spin `0` complex scalar: `+(0 - 1/3) = -1/3` (pure orbital diamagnetism). -/
def nielsenHughesSpinFactor (spin : ℝ) (isFermion : Bool) : ℝ :=
  (if isFermion then (-1 : ℝ) else 1) * (4 * spin ^ 2 - 1 / 3)

/-- Exact spin-1 Nielsen–Hughes splitting: `4 - 1/3 = 11/3`. -/
theorem nielsenHughesSpinFactor_gluon :
    nielsenHughesSpinFactor 1 false = 4 - 1 / 3 ∧
    nielsenHughesSpinFactor 1 false = 11 / 3 := by
  unfold nielsenHughesSpinFactor
  constructor <;> norm_num

/-- Exact spin-1/2 Dirac fermion Nielsen–Hughes factor (2 Weyl helicities): `-4/3`. -/
theorem nielsenHughesSpinFactor_dirac :
    2 * nielsenHughesSpinFactor (1 / 2) true = -(4 / 3) := by
  unfold nielsenHughesSpinFactor
  norm_num

/-- Exact spin-0 complex scalar Nielsen–Hughes factor: `-1/3`. -/
theorem nielsenHughesSpinFactor_scalar :
    nielsenHughesSpinFactor 0 false = -(1 / 3) := by
  unfold nielsenHughesSpinFactor
  norm_num

/-- Paramagnetic spin-1 antiscreening contribution `b_para(C_A) = 4 C_A / (8 π²)`. -/
def bPara (CA : ℝ) : ℝ :=
  (4 * CA) / (8 * Real.pi ^ 2)

/-- Orbital diamagnetic + Faddeev–Popov ghost screening contribution `b_dia(C_A) = -C_A / (24 π²)`. -/
def bDia (CA : ℝ) : ℝ :=
  -CA / (24 * Real.pi ^ 2)

/-- Dirac fermion screening contribution `b_ferm(D_f) = -4 D_f / (24 π²)` for Dynkin weight `D_f`. -/
def bFermion (Df : ℝ) : ℝ :=
  -(4 * Df) / (24 * Real.pi ^ 2)

/-- Complex scalar diamagnetic screening contribution `b_scal(D_s) = -D_s / (24 π²)` for Dynkin weight `D_s`. -/
def bScalar (Ds : ℝ) : ℝ :=
  -Ds / (24 * Real.pi ^ 2)

/-- `SU(N)` paramagnetic spin-1 antiscreening term evaluated at `C_A(SU(N))`. -/
def bParaSUN (N : ℕ) : ℝ :=
  bPara (adjointCasimirSUN N)

/-- `SU(N)` diamagnetic + ghost screening term evaluated at `C_A(SU(N))`. -/
def bDiaSUN (N : ℕ) : ℝ :=
  bDia (adjointCasimirSUN N)

lemma pi_sq_pos : (0 : ℝ) < Real.pi ^ 2 :=
  sq_pos_of_pos Real.pi_pos

lemma twentyFour_pi_sq_pos : (0 : ℝ) < 24 * Real.pi ^ 2 := by
  have := pi_sq_pos
  positivity

/-- Exact algebraic spin-1 Nielsen–Hughes sum:
    `b_para(C_A) + b_dia(C_A) = (11/3) (C_A / (8 π²)) = 11 C_A / (24 π²)`. -/
theorem bPara_add_bDia (CA : ℝ) :
    bPara CA + bDia CA = (11 * CA) / (24 * Real.pi ^ 2) := by
  unfold bPara bDia
  have hpi : Real.pi ^ 2 ≠ 0 := ne_of_gt pi_sq_pos
  field_simp [hpi]
  ring

/-- Spin-1 splitting factored by the common loop prefactor `C_A / (8 π²)`. -/
theorem bPara_add_bDia_nielsen (CA : ℝ) :
    bPara CA = 4 * (CA / (8 * Real.pi ^ 2)) ∧
    bDia CA = -(1 / 3 : ℝ) * (CA / (8 * Real.pi ^ 2)) ∧
    bPara CA + bDia CA = (11 / 3 : ℝ) * (CA / (8 * Real.pi ^ 2)) := by
  unfold bPara bDia
  have hpi : Real.pi ^ 2 ≠ 0 := ne_of_gt pi_sq_pos
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hpi] <;> ring

/-- Exact 12-to-1 dominance of paramagnetic spin-1 antiscreening over diamagnetic+ghost screening. -/
theorem bPara_div_neg_bDia {CA : ℝ} (hCA : CA ≠ 0) :
    bPara CA / (-bDia CA) = 12 := by
  unfold bPara bDia
  have hpi : Real.pi ^ 2 ≠ 0 := ne_of_gt pi_sq_pos
  field_simp [hCA, hpi]
  ring

/-- Explicit evaluation of `bParaSUN N` for `N ≥ 2`. -/
theorem bParaSUN_eq {N : ℕ} (hN : 2 ≤ N) :
    bParaSUN N = (4 * (N : ℝ)) / (8 * Real.pi ^ 2) := by
  unfold bParaSUN bPara
  rw [adjointCasimirSUN_eq hN]

/-- Explicit evaluation of `bDiaSUN N` for `N ≥ 2`. -/
theorem bDiaSUN_eq {N : ℕ} (hN : 2 ≤ N) :
    bDiaSUN N = -(N : ℝ) / (24 * Real.pi ^ 2) := by
  unfold bDiaSUN bDia
  rw [adjointCasimirSUN_eq hN]

/-- Paramagnetic spin-1 contribution is strictly positive (antiscreening) for `N ≥ 2`. -/
theorem bParaSUN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < bParaSUN N := by
  rw [bParaSUN_eq hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hN
  have hpi := pi_sq_pos
  positivity

/-- Diamagnetic + ghost contribution is strictly negative (screening) for `N ≥ 2`. -/
theorem bDiaSUN_neg {N : ℕ} (hN : 2 ≤ N) : bDiaSUN N < 0 := by
  rw [bDiaSUN_eq hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hN
  have hden := twentyFour_pi_sq_pos
  rw [neg_div]
  exact neg_lt_zero.mpr (div_pos hNpos hden)

/-- Exact 12:1 dominance ratio `bParaSUN N / (-bDiaSUN N) = 12` for all `N ≥ 2`. -/
theorem bParaSUN_div_neg_bDiaSUN {N : ℕ} (hN : 2 ≤ N) :
    bParaSUN N / (-bDiaSUN N) = 12 := by
  unfold bParaSUN bDiaSUN
  rw [adjointCasimirSUN_eq hN]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  exact bPara_div_neg_bDia hN0

/-- **Exact Nielsen–Hughes pure Yang–Mills decomposition**:
    `bParaSUN N + bDiaSUN N = Defs.betaCoeff0 N = 11 N / (24 π²) > 0` for all `N ≥ 2`. -/
theorem bParaSUN_add_bDiaSUN_eq_betaCoeff0 {N : ℕ} (hN : 2 ≤ N) :
    bParaSUN N + bDiaSUN N = betaCoeff0 N := by
  unfold bParaSUN bDiaSUN betaCoeff0
  rw [adjointCasimirSUN_eq hN, bPara_add_bDia]

/-- Positivity of `Defs.betaCoeff0 N` derived directly from the paramagnetic/diamagnetic sum. -/
theorem betaCoeff0_pos_of_ge_two {N : ℕ} (hN : 2 ≤ N) : 0 < betaCoeff0 N := by
  unfold betaCoeff0
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hN
  have hden := twentyFour_pi_sq_pos
  exact div_pos (by positivity) hden

/-- Consistency with `Programs.ContinuumBridge.Stmt_AsymptoticFreedomSign`. -/
theorem asymptoticFreedomSign_from_decomposition :
    YangMillsMassGap.Programs.ContinuumBridge.Stmt_AsymptoticFreedomSign :=
  fun _ hN => betaCoeff0_pos_of_ge_two hN

/-! ## 3. Exact `N_f` Fermion & `N_s` Scalar Matter Threshold and QCD `N_f ≤ 16` Bound -/

/-- Unified Gross–Wilczek–Politzer one-loop coefficient `b₀ = 2 β₀^{std}` with adjoint
    Casimir `C_A`, Dirac fermion Dynkin weight `D_f`, and complex scalar Dynkin weight `D_s`:
    `b₀ = b_para(C_A) + b_dia(C_A) + b_ferm(D_f) + b_scal(D_s) = (11 C_A - 4 D_f - D_s) / (24 π²)`. -/
def oneLoopBetaGeneral (CA Df Ds : ℝ) : ℝ :=
  bPara CA + bDia CA + bFermion Df + bScalar Ds

/-- Exact closed form of `oneLoopBetaGeneral`. -/
theorem oneLoopBetaGeneral_eq (CA Df Ds : ℝ) :
    oneLoopBetaGeneral CA Df Ds = (11 * CA - 4 * Df - Ds) / (24 * Real.pi ^ 2) := by
  unfold oneLoopBetaGeneral bFermion bScalar
  rw [bPara_add_bDia]
  have hpi : Real.pi ^ 2 ≠ 0 := ne_of_gt pi_sq_pos
  field_simp [hpi]
  ring

/-- Unified Nielsen–Hughes spin representation of `oneLoopBetaGeneral`. -/
theorem oneLoopBetaGeneral_eq_nielsenHughes (CA Df Ds : ℝ) :
    oneLoopBetaGeneral CA Df Ds =
      (nielsenHughesSpinFactor 1 false * CA +
        (2 * nielsenHughesSpinFactor (1 / 2) true) * Df +
        nielsenHughesSpinFactor 0 false * Ds) / (8 * Real.pi ^ 2) := by
  rw [oneLoopBetaGeneral_eq, nielsenHughesSpinFactor_gluon.2,
    nielsenHughesSpinFactor_dirac, nielsenHughesSpinFactor_scalar]
  have hpi : Real.pi ^ 2 ≠ 0 := ne_of_gt pi_sq_pos
  field_simp [hpi]
  ring

/-- General asymptotic-freedom threshold criterion:
    `b₀(C_A, D_f, D_s) > 0 ↔ 4 D_f + D_s < 11 C_A`. -/
theorem oneLoopBetaGeneral_pos_iff (CA Df Ds : ℝ) :
    0 < oneLoopBetaGeneral CA Df Ds ↔ 4 * Df + Ds < 11 * CA := by
  rw [oneLoopBetaGeneral_eq, div_pos_iff_of_pos_right twentyFour_pi_sq_pos]
  constructor <;> intro h <;> linarith

/-- One-loop beta coefficient `b₀(N, N_f, N_s)` for 4D `SU(N)` Yang–Mills coupled to
    `N_f` fundamental Dirac fermions and `N_s` fundamental complex scalars, built directly
    from `adjointCasimirSUN N` and `dynkinIndexFundSUN N`. -/
def oneLoopBetaMatter (N Nf Ns : ℕ) : ℝ :=
  oneLoopBetaGeneral (adjointCasimirSUN N)
    (dynkinIndexFundSUN N * (Nf : ℝ))
    (dynkinIndexFundSUN N * (Ns : ℝ))

/-- Exact closed form for `SU(N)` (`N ≥ 2`) with `N_f` Dirac fermions and `N_s` complex scalars:
    `b₀(N, N_f, N_s) = (11 N - 2 N_f - N_s / 2) / (24 π²)`. -/
theorem oneLoopBetaMatter_eq {N : ℕ} (hN : 2 ≤ N) (Nf Ns : ℕ) :
    oneLoopBetaMatter N Nf Ns =
      (11 * (N : ℝ) - 2 * (Nf : ℝ) - (Ns : ℝ) / 2) / (24 * Real.pi ^ 2) := by
  unfold oneLoopBetaMatter
  rw [oneLoopBetaGeneral_eq, adjointCasimirSUN_eq hN, dynkinIndexFundSUN_eq hN]
  ring

/-- Pure Yang–Mills recovery: `oneLoopBetaMatter N 0 0 = Defs.betaCoeff0 N` for all `N ≥ 2`. -/
theorem oneLoopBetaMatter_pure {N : ℕ} (hN : 2 ≤ N) :
    oneLoopBetaMatter N 0 0 = betaCoeff0 N := by
  rw [oneLoopBetaMatter_eq hN]
  unfold betaCoeff0
  simp

/-- **Exact `SU(N)` Asymptotic-Freedom Matter Threshold**:
    For every `N ≥ 2` and `N_f, N_s : ℕ`,
    `b₀(N, N_f, N_s) > 0 ↔ 2 N_f + N_s / 2 < 11 N`. -/
theorem oneLoopBetaMatter_pos_iff {N : ℕ} (hN : 2 ≤ N) (Nf Ns : ℕ) :
    0 < oneLoopBetaMatter N Nf Ns ↔
      2 * (Nf : ℝ) + (Ns : ℝ) / 2 < 11 * (N : ℝ) := by
  rw [oneLoopBetaMatter_eq hN, div_pos_iff_of_pos_right twentyFour_pi_sq_pos]
  constructor <;> intro h <;> linarith

/-- Exact conformal boundary (zero one-loop beta coefficient) for `SU(N)` (`N ≥ 2`). -/
theorem oneLoopBetaMatter_zero_iff {N : ℕ} (hN : 2 ≤ N) (Nf Ns : ℕ) :
    oneLoopBetaMatter N Nf Ns = 0 ↔
      2 * (Nf : ℝ) + (Ns : ℝ) / 2 = 11 * (N : ℝ) := by
  rw [oneLoopBetaMatter_eq hN, div_eq_zero_iff]
  have hden : 24 * Real.pi ^ 2 ≠ 0 := ne_of_gt twentyFour_pi_sq_pos
  simp only [hden, or_false]
  constructor <;> intro h <;> linarith

/-- Loss of asymptotic freedom above the matter threshold for `SU(N)` (`N ≥ 2`). -/
theorem oneLoopBetaMatter_neg_iff {N : ℕ} (hN : 2 ≤ N) (Nf Ns : ℕ) :
    oneLoopBetaMatter N Nf Ns < 0 ↔
      11 * (N : ℝ) < 2 * (Nf : ℝ) + (Ns : ℝ) / 2 := by
  rw [oneLoopBetaMatter_eq hN, div_neg_iff]
  have hden := twentyFour_pi_sq_pos
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
  · intro h
    exact Or.inr ⟨by linarith, hden⟩

/-- Adding Dirac fermions or complex scalars monotonically screens (decreases) `b₀`. -/
theorem oneLoopBetaMatter_anti_matter {N : ℕ} (hN : 2 ≤ N)
    {Nf₁ Nf₂ Ns₁ Ns₂ : ℕ} (hf : Nf₁ ≤ Nf₂) (hs : Ns₁ ≤ Ns₂) :
    oneLoopBetaMatter N Nf₂ Ns₂ ≤ oneLoopBetaMatter N Nf₁ Ns₁ := by
  rw [oneLoopBetaMatter_eq hN, oneLoopBetaMatter_eq hN]
  have hfR : (Nf₁ : ℝ) ≤ (Nf₂ : ℝ) := by exact_mod_cast hf
  have hsR : (Ns₁ : ℝ) ≤ (Ns₂ : ℝ) := by exact_mod_cast hs
  exact div_le_div_of_nonneg_right (by linarith) twentyFour_pi_sq_pos.le

/-- **Exact QCD (`SU(3)`, `N_s = 0`) Asymptotic-Freedom Bound**:
    `b₀(3, N_f, 0) > 0 ↔ N_f ≤ 16`. -/
theorem qcd_asymptotic_freedom_iff (Nf : ℕ) :
    0 < oneLoopBetaMatter 3 Nf 0 ↔ Nf ≤ 16 := by
  rw [oneLoopBetaMatter_pos_iff (by omega : 2 ≤ 3)]
  constructor
  · intro h
    have hR : (Nf : ℝ) < 16.5 := by norm_num at h ⊢; linarith
    have hNat : 2 * Nf < 33 := by
      have : ((2 * Nf : ℕ) : ℝ) < ((33 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · intro h
    have hR : (Nf : ℝ) ≤ 16 := by exact_mod_cast h
    norm_num
    linarith

/-- Sharp QCD upper boundary `N_f = 16`: `b₀(3, 16, 0) = 1 / (24 π²) > 0`. -/
theorem qcd_Nf16_value :
    oneLoopBetaMatter 3 16 0 = 1 / (24 * Real.pi ^ 2) := by
  rw [oneLoopBetaMatter_eq (by omega)]
  norm_num

/-- First non-asymptotically-free QCD flavor count `N_f = 17`: `b₀(3, 17, 0) = -1 / (24 π²) < 0`. -/
theorem qcd_Nf17_value :
    oneLoopBetaMatter 3 17 0 = -(1 / (24 * Real.pi ^ 2)) := by
  rw [oneLoopBetaMatter_eq (by omega)]
  norm_num
  ring

/-- Physical 6-flavor Standard Model QCD (`N = 3, N_f = 6, N_s = 0`): `b₀ = 7 / (8 π²)`. -/
theorem qcd_sm6_value :
    oneLoopBetaMatter 3 6 0 = 7 / (8 * Real.pi ^ 2) := by
  rw [oneLoopBetaMatter_eq (by omega)]
  have hpi : Real.pi ^ 2 ≠ 0 := ne_of_gt pi_sq_pos
  field_simp [hpi]
  ring

/-- Physical Standard Model electroweak `SU(2)_L` (`N = 2`, 3 generations `= 6` equivalent Dirac
    doublets, `1` complex Higgs doublet): `b₀(2, 6, 1) = 19 / (48 π²)`. -/
theorem ew_su2_sm_value :
    oneLoopBetaMatter 2 6 1 = 19 / (48 * Real.pi ^ 2) := by
  rw [oneLoopBetaMatter_eq (by omega)]
  have hpi : Real.pi ^ 2 ≠ 0 := ne_of_gt pi_sq_pos
  field_simp [hpi]
  ring

/-! ## 4. `U(1)` Vanishing Adjoint Casimir & QED IR-Freedom / Landau-Pole Sign -/

/-- Unit-charge 4D `U(1)` QED one-loop coefficient with `N_f` unit-charge Dirac fermions (`q = 1`,
    `T = q² = 1`) and `N_s` unit-charge complex scalars:
    `b₀^{U(1)}(N_f, N_s) = -(4 N_f + N_s) / (24 π²)`. -/
def oneLoopBetaU1 (Nf Ns : ℕ) : ℝ :=
  oneLoopBetaGeneral adjointCasimirU1 (Nf : ℝ) (Ns : ℝ)

/-- `T_F = 1/2`-normalized `U(1)` one-loop coefficient matching `oneLoopBetaMatter` at `C_A = 0`:
    `-(2 N_f + N_s / 2) / (24 π²)`. -/
def oneLoopBetaU1HalfNorm (Nf Ns : ℕ) : ℝ :=
  oneLoopBetaGeneral adjointCasimirU1 ((1 / 2 : ℝ) * (Nf : ℝ)) ((1 / 2 : ℝ) * (Ns : ℝ))

/-- In `U(1)`, both the spin-1 paramagnetic and diamagnetic gluon self-couplings vanish. -/
theorem bPara_bDia_u1_eq_zero :
    bPara adjointCasimirU1 = 0 ∧ bDia adjointCasimirU1 = 0 := by
  rw [adjointCasimirU1_eq_zero]
  simp [bPara, bDia]

/-- **Universal `U(1)` Non-Positivity (`C_A(U(1)) = 0`)**:
    For ANY nonnegative fermionic and scalar charge-squared weights `D_f, D_s ≥ 0`,
    `b₀(C_A(U(1)), D_f, D_s) ≤ 0`, and it is strictly negative whenever charged matter exists. -/
theorem oneLoopBetaGeneral_u1_nonpos {Df Ds : ℝ} (hf : 0 ≤ Df) (hs : 0 ≤ Ds) :
    oneLoopBetaGeneral adjointCasimirU1 Df Ds ≤ 0 := by
  rw [oneLoopBetaGeneral_eq, adjointCasimirU1_eq_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) twentyFour_pi_sq_pos.le

theorem oneLoopBetaGeneral_u1_neg_of_matter {Df Ds : ℝ} (hf : 0 ≤ Df) (hs : 0 ≤ Ds)
    (hmat : 0 < Df ∨ 0 < Ds) :
    oneLoopBetaGeneral adjointCasimirU1 Df Ds < 0 := by
  rw [oneLoopBetaGeneral_eq, adjointCasimirU1_eq_zero]
  have hnum : 11 * 0 - 4 * Df - Ds < 0 := by
    rcases hmat with h | h <;> linarith
  exact div_neg_of_neg_of_pos hnum twentyFour_pi_sq_pos

theorem oneLoopBetaGeneral_u1_eq_zero_iff {Df Ds : ℝ} (hf : 0 ≤ Df) (hs : 0 ≤ Ds) :
    oneLoopBetaGeneral adjointCasimirU1 Df Ds = 0 ↔ Df = 0 ∧ Ds = 0 := by
  rw [oneLoopBetaGeneral_eq, adjointCasimirU1_eq_zero, div_eq_zero_iff]
  have hden : 24 * Real.pi ^ 2 ≠ 0 := ne_of_gt twentyFour_pi_sq_pos
  simp only [hden, or_false]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Closed form and non-positivity of unit-charge QED `oneLoopBetaU1 Nf Ns`. -/
theorem oneLoopBetaU1_eq (Nf Ns : ℕ) :
    oneLoopBetaU1 Nf Ns = -(4 * (Nf : ℝ) + (Ns : ℝ)) / (24 * Real.pi ^ 2) := by
  unfold oneLoopBetaU1
  rw [oneLoopBetaGeneral_eq, adjointCasimirU1_eq_zero]
  ring

theorem oneLoopBetaU1_nonpos (Nf Ns : ℕ) : oneLoopBetaU1 Nf Ns ≤ 0 :=
  oneLoopBetaGeneral_u1_nonpos (Nat.cast_nonneg Nf) (Nat.cast_nonneg Ns)

theorem oneLoopBetaU1_neg_of_matter {Nf Ns : ℕ} (hmat : 0 < Nf ∨ 0 < Ns) :
    oneLoopBetaU1 Nf Ns < 0 := by
  refine oneLoopBetaGeneral_u1_neg_of_matter (Nat.cast_nonneg Nf) (Nat.cast_nonneg Ns) ?_
  rcases hmat with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

/-- Pure free 4D Maxwell theory (`U(1)` with no matter) has exact zero beta coefficient. -/
theorem oneLoopBetaU1_pure_maxwell : oneLoopBetaU1 0 0 = 0 := by
  rw [oneLoopBetaU1_eq]
  simp

/-- Single-flavor electron QED (`N_f = 1, N_s = 0`): `b₀^{QED} = -1 / (6 π²)` (`β_QED(e) = +e³/(12π²)`). -/
theorem oneLoopBetaU1_qed_one_flavor :
    oneLoopBetaU1 1 0 = -(1 / (6 * Real.pi ^ 2)) := by
  rw [oneLoopBetaU1_eq]
  have hpi : Real.pi ^ 2 ≠ 0 := ne_of_gt pi_sq_pos
  field_simp [hpi]
  ring

/-- Closed form and non-positivity of the `T_F = 1/2`-normalized `U(1)` formula. -/
theorem oneLoopBetaU1HalfNorm_eq (Nf Ns : ℕ) :
    oneLoopBetaU1HalfNorm Nf Ns = -(2 * (Nf : ℝ) + (Ns : ℝ) / 2) / (24 * Real.pi ^ 2) := by
  unfold oneLoopBetaU1HalfNorm
  rw [oneLoopBetaGeneral_eq, adjointCasimirU1_eq_zero]
  ring

theorem oneLoopBetaU1HalfNorm_nonpos (Nf Ns : ℕ) : oneLoopBetaU1HalfNorm Nf Ns ≤ 0 :=
  oneLoopBetaGeneral_u1_nonpos (by positivity) (by positivity)

/-- Explicit `P06` specification contrast: `Defs.betaCoeff0 1 = 11/(24π²) ≠ 0` hardcodes
    `C_A = N` (valid for `N ≥ 2`), whereas the Killing-derived `C_A(U(1)) = 0` and
    `adjointCasimirSUN 1 = 0` both yield `b₀ = 0`. -/
theorem betaCoeff0_one_ne_zero : betaCoeff0 1 ≠ 0 := by
  unfold betaCoeff0
  have hden := twentyFour_pi_sq_pos
  exact ne_of_gt (div_pos (by norm_num) hden)

/-! ## 5. One-Loop RG Flow Sign Dichotomy: UV Asymptotic Freedom vs. QED UV Landau Pole -/

/-- One-loop beta function `β_{1-loop}(g) = -(b₀ / 2) g³` matching `b₀ = 2 β₀^{std}`
    (so `d(1/g²)/d(ln μ) = b₀`). -/
def oneLoopBetaFn (b0 g : ℝ) : ℝ :=
  -(b0 / 2) * g ^ 3

/-- Exact one-loop running squared coupling
    `g²(μ) = g₀² / (1 + b₀ g₀² ln(μ / μ₀))`. -/
def oneLoopRunningCouplingSq (b0 g0Sq μ0 μ : ℝ) : ℝ :=
  g0Sq / (1 + b0 * g0Sq * Real.log (μ / μ0))

/-- Characteristic one-loop singular scale `μ_* = μ₀ exp(-1 / (b₀ g₀²))`:
    - For `b₀ > 0` (`SU(N)`, `N ≥ 2`): `0 < μ_* < μ₀` is the IR dimensional-transmutation scale `Λ_YM`;
    - For `b₀ < 0` (`U(1)` QED with matter): `μ_* > μ₀` is the finite UV Landau pole `μ_L`. -/
def landauScale (b0 g0Sq μ0 : ℝ) : ℝ :=
  μ0 * Real.exp (-(1 / (b0 * g0Sq)))

/-- Sign equivalence for the one-loop beta function at positive coupling `g > 0`. -/
theorem oneLoopBetaFn_sign_iff {b0 g : ℝ} (hg : 0 < g) :
    (oneLoopBetaFn b0 g < 0 ↔ 0 < b0) ∧
    (0 < oneLoopBetaFn b0 g ↔ b0 < 0) ∧
    (oneLoopBetaFn b0 g = 0 ↔ b0 = 0) := by
  unfold oneLoopBetaFn
  have hg3 : 0 < g ^ 3 := pow_pos hg 3
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hle
      push Not at hle
      have : 0 ≤ -(b0 / 2) * g ^ 3 := mul_nonneg (by linarith) hg3.le
      linarith
    · intro hb0
      exact mul_neg_of_neg_of_pos (by linarith) hg3
  · constructor
    · intro h
      by_contra hge
      push Not at hge
      have : -(b0 / 2) * g ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hg3.le
      linarith
    · intro hb0
      exact mul_pos (by linarith) hg3
  · constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | h2
      · linarith
      · exact absurd h2 (ne_of_gt hg3)
    · intro hb0
      rw [hb0]
      ring

/-- Normalization `g²(μ₀) = g₀²` at the reference scale `μ₀ > 0`. -/
theorem oneLoopRunningCouplingSq_self (b0 g0Sq : ℝ) {μ0 : ℝ} (hμ0 : 0 < μ0) :
    oneLoopRunningCouplingSq b0 g0Sq μ0 μ0 = g0Sq := by
  unfold oneLoopRunningCouplingSq
  rw [div_self (ne_of_gt hμ0), Real.log_one, mul_zero, add_zero, div_one]

/-- Exact vanishing of the one-loop denominator at `μ = landauScale b0 g0Sq μ0`. -/
theorem oneLoop_denom_landau {b0 g0Sq μ0 : ℝ}
    (hb0 : b0 ≠ 0) (hg0 : g0Sq ≠ 0) (hμ0 : 0 < μ0) :
    1 + b0 * g0Sq * Real.log (landauScale b0 g0Sq μ0 / μ0) = 0 := by
  unfold landauScale
  rw [mul_div_cancel_left₀ _ (ne_of_gt hμ0), Real.log_exp]
  have hprod : b0 * g0Sq ≠ 0 := mul_ne_zero hb0 hg0
  field_simp [hprod]
  ring

/-- Exact one-loop RG ODE along `μ(t) = μ₀ e^t`:
    `d/dt [g²(μ₀ e^t)] = -b₀ (g²(μ₀ e^t))²`. -/
theorem hasDerivAt_oneLoopRunningCouplingSq {b0 g0Sq μ0 t : ℝ} (hμ0 : 0 < μ0)
    (hden : 1 + b0 * g0Sq * t ≠ 0) :
    HasDerivAt
      (fun s => oneLoopRunningCouplingSq b0 g0Sq μ0 (μ0 * Real.exp s))
      (-b0 * (oneLoopRunningCouplingSq b0 g0Sq μ0 (μ0 * Real.exp t)) ^ 2) t := by
  have hfun : (fun s => oneLoopRunningCouplingSq b0 g0Sq μ0 (μ0 * Real.exp s)) =
      fun s => g0Sq * (1 + b0 * g0Sq * s)⁻¹ := by
    funext s
    unfold oneLoopRunningCouplingSq
    rw [mul_div_cancel_left₀ _ (ne_of_gt hμ0), Real.log_exp, div_eq_mul_inv]
  have hval : oneLoopRunningCouplingSq b0 g0Sq μ0 (μ0 * Real.exp t) =
      g0Sq * (1 + b0 * g0Sq * t)⁻¹ := congrFun hfun t
  rw [hfun, hval]
  have hd : HasDerivAt (fun s : ℝ => 1 + b0 * g0Sq * s) (b0 * g0Sq) t := by
    simpa using ((hasDerivAt_id t).const_mul (b0 * g0Sq)).const_add (1 : ℝ)
  have hinv := (hd.inv hden).const_mul g0Sq
  convert hinv using 1
  field_simp [hden]

/-- Exact match between the one-loop IR scale `Λ_YM = landauScale b₀(N) (2N/β) (1/a)` and
    the canonical dimensional-transmutation factor `exp(-β / (2 N b₀(N)))` from `Defs.lean`. -/
theorem landauScale_matches_dimensional_transmutation {N : ℕ} (hN : 2 ≤ N)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    a * landauScale (betaCoeff0 N) (2 * (N : ℝ) / β) (1 / a) =
      Real.exp (-β / (2 * (N : ℝ) * betaCoeff0 N)) := by
  unfold landauScale
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hb0 : betaCoeff0 N ≠ 0 := ne_of_gt (betaCoeff0_pos_of_ge_two hN)
  have hcancel : a * (1 / a * Real.exp (-(1 / (betaCoeff0 N * (2 * (N : ℝ) / β))))) =
      Real.exp (-(1 / (betaCoeff0 N * (2 * (N : ℝ) / β)))) := by
    field_simp [ha0]
  rw [hcancel]
  congr 1
  field_simp [hβ0, hN0, hb0]

/-- **Asymptotic-Freedom Running Coupling Theorem (`b₀ > 0`)**:
    For `b₀ > 0`, `g₀² > 0`, `μ₀ > 0`:
    - `0 < Λ_YM < μ₀`,
    - `g²(μ)` is strictly positive and strictly decreasing on `(Λ_YM, ∞)`,
    - `g²(μ) → 0⁺` as `μ → ∞` (exact UV asymptotic freedom). -/
theorem oneLoop_asymptotic_freedom_flow {b0 g0Sq μ0 : ℝ}
    (hb0 : 0 < b0) (hg0 : 0 < g0Sq) (hμ0 : 0 < μ0) :
    let Λ := landauScale b0 g0Sq μ0
    0 < Λ ∧ Λ < μ0 ∧
    (∀ μ : ℝ, Λ < μ → 0 < 1 + b0 * g0Sq * Real.log (μ / μ0)) ∧
    StrictAntiOn (oneLoopRunningCouplingSq b0 g0Sq μ0) (Set.Ioi Λ) ∧
    Tendsto (oneLoopRunningCouplingSq b0 g0Sq μ0) atTop (nhds 0) := by
  intro Λ
  have hΛpos : 0 < Λ := mul_pos hμ0 (Real.exp_pos _)
  have hexp_lt : Real.exp (-(1 / (b0 * g0Sq))) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (div_pos one_pos (mul_pos hb0 hg0))
  have hΛlt : Λ < μ0 := by
    calc Λ = μ0 * Real.exp (-(1 / (b0 * g0Sq))) := rfl
      _ < μ0 * 1 := mul_lt_mul_of_pos_left hexp_lt hμ0
      _ = μ0 := mul_one μ0
  have hden_pos : ∀ μ : ℝ, Λ < μ → 0 < 1 + b0 * g0Sq * Real.log (μ / μ0) := by
    intro μ hμ
    have hlog : Real.log (Λ / μ0) < Real.log (μ / μ0) :=
      Real.log_lt_log (div_pos hΛpos hμ0) (div_lt_div_of_pos_right hμ hμ0)
    have h0 := oneLoop_denom_landau (ne_of_gt hb0) (ne_of_gt hg0) hμ0
    have hmul : b0 * g0Sq * Real.log (Λ / μ0) < b0 * g0Sq * Real.log (μ / μ0) :=
      mul_lt_mul_of_pos_left hlog (mul_pos hb0 hg0)
    linarith
  have hanti : StrictAntiOn (oneLoopRunningCouplingSq b0 g0Sq μ0) (Set.Ioi Λ) := by
    intro μ₁ hμ₁ μ₂ hμ₂ hlt
    unfold oneLoopRunningCouplingSq
    have hμ₁_pos : 0 < μ₁ := lt_trans hΛpos hμ₁
    have hlog : Real.log (μ₁ / μ0) < Real.log (μ₂ / μ0) :=
      Real.log_lt_log (div_pos hμ₁_pos hμ0) (div_lt_div_of_pos_right hlt hμ0)
    have hd1 : 0 < 1 + b0 * g0Sq * Real.log (μ₁ / μ0) := hden_pos μ₁ hμ₁
    have hd_lt : 1 + b0 * g0Sq * Real.log (μ₁ / μ0) < 1 + b0 * g0Sq * Real.log (μ₂ / μ0) := by
      have := mul_lt_mul_of_pos_left hlog (mul_pos hb0 hg0)
      linarith
    exact div_lt_div_of_pos_left hg0 hd1 hd_lt
  have htend : Tendsto (oneLoopRunningCouplingSq b0 g0Sq μ0) atTop (nhds 0) := by
    unfold oneLoopRunningCouplingSq
    have hdiv : Tendsto (fun μ : ℝ => μ / μ0) atTop atTop :=
      tendsto_id.atTop_div_const hμ0
    have hlog : Tendsto (fun μ : ℝ => Real.log (μ / μ0)) atTop atTop :=
      Real.tendsto_log_atTop.comp hdiv
    have hmul : Tendsto (fun μ : ℝ => b0 * g0Sq * Real.log (μ / μ0)) atTop atTop :=
      hlog.const_mul_atTop (mul_pos hb0 hg0)
    have hden : Tendsto (fun μ : ℝ => 1 + b0 * g0Sq * Real.log (μ / μ0)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 hmul
    exact tendsto_const_nhds.div_atTop hden
  exact ⟨hΛpos, hΛlt, hden_pos, hanti, htend⟩

/-- **QED IR-Freedom & Finite UV Landau-Pole Theorem (`b₀ < 0`)**:
    For `b₀ < 0`, `g₀² > 0`, `μ₀ > 0`:
    - `μ₀ < μ_L` (finite UV Landau pole above the reference scale),
    - `g²(μ)` is strictly positive and strictly increasing on `(0, μ_L)`,
    - `g²(μ) → 0⁺` as `μ → 0⁺` (exact IR freedom),
    - `g²(μ) → +∞` as `μ → μ_L⁻` (exact UV Landau-pole divergence). -/
theorem oneLoop_qed_landau_pole_flow {b0 g0Sq μ0 : ℝ}
    (hb0 : b0 < 0) (hg0 : 0 < g0Sq) (hμ0 : 0 < μ0) :
    let μL := landauScale b0 g0Sq μ0
    μ0 < μL ∧
    (∀ μ : ℝ, 0 < μ → μ < μL → 0 < 1 + b0 * g0Sq * Real.log (μ / μ0)) ∧
    StrictMonoOn (oneLoopRunningCouplingSq b0 g0Sq μ0) (Set.Ioo 0 μL) ∧
    Tendsto (oneLoopRunningCouplingSq b0 g0Sq μ0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (oneLoopRunningCouplingSq b0 g0Sq μ0) (nhdsWithin μL (Set.Iio μL)) atTop := by
  intro μL
  have hprod_neg : b0 * g0Sq < 0 := mul_neg_of_neg_of_pos hb0 hg0
  have harg_pos : 0 < -(1 / (b0 * g0Sq)) := by
    rw [neg_pos]
    exact div_neg_of_pos_of_neg one_pos hprod_neg
  have hexp_gt : 1 < Real.exp (-(1 / (b0 * g0Sq))) := Real.one_lt_exp_iff.mpr harg_pos
  have hμL_gt : μ0 < μL := by
    calc μ0 = μ0 * 1 := (mul_one μ0).symm
      _ < μ0 * Real.exp (-(1 / (b0 * g0Sq))) := mul_lt_mul_of_pos_left hexp_gt hμ0
      _ = μL := rfl
  have hμL_pos : 0 < μL := lt_trans hμ0 hμL_gt
  have hden_pos : ∀ μ : ℝ, 0 < μ → μ < μL → 0 < 1 + b0 * g0Sq * Real.log (μ / μ0) := by
    intro μ hμ0' hμL'
    have hlog : Real.log (μ / μ0) < Real.log (μL / μ0) :=
      Real.log_lt_log (div_pos hμ0' hμ0) (div_lt_div_of_pos_right hμL' hμ0)
    have h0 := oneLoop_denom_landau (ne_of_lt hb0) (ne_of_gt hg0) hμ0
    have hmul : b0 * g0Sq * Real.log (μL / μ0) < b0 * g0Sq * Real.log (μ / μ0) :=
      mul_lt_mul_of_neg_left hlog hprod_neg
    linarith
  have hmono : StrictMonoOn (oneLoopRunningCouplingSq b0 g0Sq μ0) (Set.Ioo 0 μL) := by
    intro μ₁ hμ₁ μ₂ hμ₂ hlt
    unfold oneLoopRunningCouplingSq
    have hlog : Real.log (μ₁ / μ0) < Real.log (μ₂ / μ0) :=
      Real.log_lt_log (div_pos hμ₁.1 hμ0) (div_lt_div_of_pos_right hlt hμ0)
    have hd2 : 0 < 1 + b0 * g0Sq * Real.log (μ₂ / μ0) := hden_pos μ₂ hμ₂.1 hμ₂.2
    have hd_lt : 1 + b0 * g0Sq * Real.log (μ₂ / μ0) < 1 + b0 * g0Sq * Real.log (μ₁ / μ0) := by
      have := mul_lt_mul_of_neg_left hlog hprod_neg
      linarith
    exact div_lt_div_of_pos_left hg0 hd2 hd_lt
  have hir : Tendsto (oneLoopRunningCouplingSq b0 g0Sq μ0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    unfold oneLoopRunningCouplingSq
    have hdiv_nhds : Tendsto (fun μ : ℝ => μ / μ0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Tendsto (fun μ : ℝ => μ / μ0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / μ0)) :=
        (continuousAt_id.div_const μ0).tendsto.mono_left nhdsWithin_le_nhds
      simpa using hc
    have hdiv_ne : Tendsto (fun μ : ℝ => μ / μ0) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv_nhds
        (eventually_nhdsWithin_of_forall fun μ hμ => ne_of_gt (div_pos hμ hμ0))
    have hlog_bot : Tendsto (fun μ : ℝ => Real.log (μ / μ0)) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
      Real.tendsto_log_nhdsNE_zero.comp hdiv_ne
    have hmul_top : Tendsto (fun μ : ℝ => b0 * g0Sq * Real.log (μ / μ0))
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      hlog_bot.const_mul_atBot_of_neg hprod_neg
    have hden_top : Tendsto (fun μ : ℝ => 1 + b0 * g0Sq * Real.log (μ / μ0))
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_atTop_add_const_left _ 1 hmul_top
    exact tendsto_const_nhds.div_atTop hden_top
  have hlandau : Tendsto (oneLoopRunningCouplingSq b0 g0Sq μ0)
      (nhdsWithin μL (Set.Iio μL)) atTop := by
    have hden_cont : ContinuousAt (fun μ : ℝ => 1 + b0 * g0Sq * Real.log (μ / μ0)) μL := by
      have hdiv_cont : ContinuousAt (fun μ : ℝ => μ / μ0) μL :=
        continuousAt_id.div_const μ0
      have hlog_cont : ContinuousAt (fun μ : ℝ => Real.log (μ / μ0)) μL :=
        hdiv_cont.log (ne_of_gt (div_pos hμL_pos hμ0))
      exact continuousAt_const.add (continuousAt_const.mul hlog_cont)
    have hden_val : 1 + b0 * g0Sq * Real.log (μL / μ0) = 0 :=
      oneLoop_denom_landau (ne_of_lt hb0) (ne_of_gt hg0) hμ0
    have hden_nhds : Tendsto (fun μ : ℝ => 1 + b0 * g0Sq * Real.log (μ / μ0))
        (nhdsWithin μL (Set.Iio μL)) (nhds 0) := by
      rw [← hden_val]
      exact hden_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hden_pos_ev : ∀ᶠ μ in nhdsWithin μL (Set.Iio μL),
        (1 + b0 * g0Sq * Real.log (μ / μ0)) ∈ Set.Ioi (0 : ℝ) := by
      have hpos_ev : ∀ᶠ μ in nhdsWithin μL (Set.Iio μL), (0 : ℝ) < μ :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hμL_pos)
      have hlt_ev : ∀ᶠ μ in nhdsWithin μL (Set.Iio μL), μ < μL := self_mem_nhdsWithin
      filter_upwards [hpos_ev, hlt_ev] with μ h1 h2
      exact hden_pos μ h1 h2
    have hden_gt : Tendsto (fun μ : ℝ => 1 + b0 * g0Sq * Real.log (μ / μ0))
        (nhdsWithin μL (Set.Iio μL)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_nhds hden_pos_ev
    have hinv_top : Tendsto (fun μ : ℝ => (1 + b0 * g0Sq * Real.log (μ / μ0))⁻¹)
        (nhdsWithin μL (Set.Iio μL)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden_gt
    have hscaled : Tendsto (fun μ : ℝ => g0Sq * (1 + b0 * g0Sq * Real.log (μ / μ0))⁻¹)
        (nhdsWithin μL (Set.Iio μL)) atTop :=
      hinv_top.const_mul_atTop hg0
    have heq : (fun μ : ℝ => g0Sq * (1 + b0 * g0Sq * Real.log (μ / μ0))⁻¹) =
        oneLoopRunningCouplingSq b0 g0Sq μ0 :=
      funext fun μ => (div_eq_mul_inv _ _).symm
    rwa [heq] at hscaled
  exact ⟨hμL_gt, hden_pos, hmono, hir, hlandau⟩

/-- Pure 4D Maxwell (`b₀ = 0`) has zero beta function and constant scale-invariant coupling. -/
theorem oneLoop_free_maxwell_flow (g0Sq μ0 μ : ℝ) :
    oneLoopBetaFn (oneLoopBetaU1 0 0) g0Sq = 0 ∧
    oneLoopRunningCouplingSq (oneLoopBetaU1 0 0) g0Sq μ0 μ = g0Sq := by
  rw [oneLoopBetaU1_pure_maxwell]
  simp [oneLoopBetaFn, oneLoopRunningCouplingSq]

/-! ## 6. Canonical Target Statement and Proof (`YM-W623`) -/

/-- **Gap YM-W623**: Exact Nielsen–Hughes / Gross–Wilczek–Politzer one-loop beta-function
    decomposition for 4D `SU(N)` Yang–Mills and `U(1)` QED:
    1. Exact spin-1 paramagnetic antiscreening vs. diamagnetic+ghost screening (`11/3 = 4 - 1/3`)
       anchored to `BakryEmerySUN.killingForm_gellMann` (`C_A(N) = N`), `ChatterjeeRecursion.trace_gellMann`
       (`T_F = 1/2`), and `Defs.betaCoeff0 N = 11 N / (24 π²) > 0` for `N ≥ 2`;
    2. Exact `N_f` Dirac fermion and `N_s` complex scalar asymptotic-freedom threshold
       `b₀(N, N_f, N_s) > 0 ↔ 2 N_f + N_s / 2 < 11 N`, exact QCD `N = 3, N_f ≤ 16` bound,
       and Standard Model evaluations;
    3. Exact `U(1)` vanishing adjoint Casimir `C_A(U(1)) = 0` forcing `b₀^{U(1)}(N_f, N_s) ≤ 0`
       (strictly negative with any charged matter, contrasting with `Defs.betaCoeff0 1 ≠ 0`);
    4. Exact one-loop RG flow sign dichotomy: non-Abelian UV asymptotic freedom & dimensional
       transmutation vs. QED IR freedom & finite UV Landau pole. -/
def Stmt_OneLoopAsymptoticFreedomDecomposition : Prop :=
  -- (1) Spin-1 Nielsen–Hughes splitting (11/3 = 4 - 1/3) & SU(N) Killing/Dynkin decomposition
  (nielsenHughesSpinFactor 1 false = 4 - 1 / 3 ∧
   nielsenHughesSpinFactor 1 false = 11 / 3 ∧
   2 * nielsenHughesSpinFactor (1 / 2) true = -(4 / 3) ∧
   nielsenHughesSpinFactor 0 false = -(1 / 3)) ∧
  (∀ (N : ℕ), 2 ≤ N →
    (∀ c d : GellMannIndex N, killingFormEntry N c d = if c = d then (N : ℝ) else 0) ∧
    adjointCasimirSUN N = (N : ℝ) ∧
    dynkinIndexFundSUN N = 1 / 2 ∧
    bParaSUN N = (4 * (N : ℝ)) / (8 * Real.pi ^ 2) ∧
    bDiaSUN N = -(N : ℝ) / (24 * Real.pi ^ 2) ∧
    0 < bParaSUN N ∧
    bDiaSUN N < 0 ∧
    bParaSUN N / (-bDiaSUN N) = 12 ∧
    bParaSUN N + bDiaSUN N = betaCoeff0 N ∧
    betaCoeff0 N = (11 * (N : ℝ)) / (24 * Real.pi ^ 2) ∧
    0 < betaCoeff0 N) ∧
  -- (2) Exact N_f fermion & N_s scalar matter threshold and QCD (N = 3, N_f ≤ 16) bound
  (∀ (N : ℕ), 2 ≤ N → ∀ (Nf Ns : ℕ),
    oneLoopBetaMatter N Nf Ns =
      (11 * (N : ℝ) - 2 * (Nf : ℝ) - (Ns : ℝ) / 2) / (24 * Real.pi ^ 2) ∧
    (0 < oneLoopBetaMatter N Nf Ns ↔ 2 * (Nf : ℝ) + (Ns : ℝ) / 2 < 11 * (N : ℝ))) ∧
  ((∀ Nf : ℕ, 0 < oneLoopBetaMatter 3 Nf 0 ↔ Nf ≤ 16) ∧
   oneLoopBetaMatter 3 16 0 = 1 / (24 * Real.pi ^ 2) ∧
   oneLoopBetaMatter 3 17 0 = -(1 / (24 * Real.pi ^ 2)) ∧
   oneLoopBetaMatter 3 6 0 = 7 / (8 * Real.pi ^ 2) ∧
   oneLoopBetaMatter 2 6 1 = 19 / (48 * Real.pi ^ 2)) ∧
  -- (3) Exact U(1) vanishing adjoint Casimir C_A(U(1)) = 0 forcing b_0^{U(1)}(N_f, N_s) ≤ 0
  ((∀ X Y Z : Matrix (Fin 1) (Fin 1) ℂ, u1StructureConst X Y Z = 0) ∧
   adjointCasimirU1 = 0 ∧
   adjointCasimirSUN 1 = 0 ∧
   bPara adjointCasimirU1 = 0 ∧
   bDia adjointCasimirU1 = 0 ∧
   (∀ Df Ds : ℝ, 0 ≤ Df → 0 ≤ Ds →
     oneLoopBetaGeneral adjointCasimirU1 Df Ds ≤ 0 ∧
     ((0 < Df ∨ 0 < Ds) → oneLoopBetaGeneral adjointCasimirU1 Df Ds < 0)) ∧
   (∀ Nf Ns : ℕ,
     oneLoopBetaU1 Nf Ns = -(4 * (Nf : ℝ) + (Ns : ℝ)) / (24 * Real.pi ^ 2) ∧
     oneLoopBetaU1 Nf Ns ≤ 0 ∧
     oneLoopBetaU1HalfNorm Nf Ns = -(2 * (Nf : ℝ) + (Ns : ℝ) / 2) / (24 * Real.pi ^ 2) ∧
     oneLoopBetaU1HalfNorm Nf Ns ≤ 0) ∧
   oneLoopBetaU1 0 0 = 0 ∧
   oneLoopBetaU1 1 0 = -(1 / (6 * Real.pi ^ 2)) ∧
   betaCoeff0 1 ≠ 0) ∧
  -- (4) Exact one-loop RG sign dichotomy: non-Abelian UV asymptotic freedom vs. QED Landau pole
  ((∀ (N : ℕ), 2 ≤ N → ∀ (g0Sq μ0 : ℝ), 0 < g0Sq → 0 < μ0 →
     let b0 := betaCoeff0 N
     let Λ := landauScale b0 g0Sq μ0
     (∀ g : ℝ, 0 < g → oneLoopBetaFn b0 g < 0) ∧
     0 < Λ ∧ Λ < μ0 ∧
     StrictAntiOn (oneLoopRunningCouplingSq b0 g0Sq μ0) (Set.Ioi Λ) ∧
     Tendsto (oneLoopRunningCouplingSq b0 g0Sq μ0) atTop (nhds 0)) ∧
   (∀ (N : ℕ), 2 ≤ N → ∀ (a β : ℝ), 0 < a → 0 < β →
     a * landauScale (betaCoeff0 N) (2 * (N : ℝ) / β) (1 / a) =
       Real.exp (-β / (2 * (N : ℝ) * betaCoeff0 N))) ∧
   (∀ (Nf Ns : ℕ), (0 < Nf ∨ 0 < Ns) → ∀ (g0Sq μ0 : ℝ), 0 < g0Sq → 0 < μ0 →
     let b0 := oneLoopBetaU1 Nf Ns
     let μL := landauScale b0 g0Sq μ0
     (∀ g : ℝ, 0 < g → 0 < oneLoopBetaFn b0 g) ∧
     μ0 < μL ∧
     StrictMonoOn (oneLoopRunningCouplingSq b0 g0Sq μ0) (Set.Ioo 0 μL) ∧
     Tendsto (oneLoopRunningCouplingSq b0 g0Sq μ0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
     Tendsto (oneLoopRunningCouplingSq b0 g0Sq μ0) (nhdsWithin μL (Set.Iio μL)) atTop) ∧
   (∀ (g0Sq μ0 μ : ℝ),
     oneLoopBetaFn (oneLoopBetaU1 0 0) g0Sq = 0 ∧
     oneLoopRunningCouplingSq (oneLoopBetaU1 0 0) g0Sq μ0 μ = g0Sq))

theorem oneLoop_asymptotic_freedom_decomposition :
    Stmt_OneLoopAsymptoticFreedomDecomposition := by
  refine ⟨⟨nielsenHughesSpinFactor_gluon.1, nielsenHughesSpinFactor_gluon.2,
      nielsenHughesSpinFactor_dirac, nielsenHughesSpinFactor_scalar⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN
    exact ⟨fun c d => killingFormEntry_eq (by omega) c d,
      adjointCasimirSUN_eq hN,
      dynkinIndexFundSUN_eq hN,
      bParaSUN_eq hN,
      bDiaSUN_eq hN,
      bParaSUN_pos hN,
      bDiaSUN_neg hN,
      bParaSUN_div_neg_bDiaSUN hN,
      bParaSUN_add_bDiaSUN_eq_betaCoeff0 hN,
      rfl,
      betaCoeff0_pos_of_ge_two hN⟩
  · intro N hN Nf Ns
    exact ⟨oneLoopBetaMatter_eq hN Nf Ns, oneLoopBetaMatter_pos_iff hN Nf Ns⟩
  · exact ⟨qcd_asymptotic_freedom_iff, qcd_Nf16_value, qcd_Nf17_value,
      qcd_sm6_value, ew_su2_sm_value⟩
  · refine ⟨u1StructureConst_eq_zero, adjointCasimirU1_eq_zero, adjointCasimirSUN_one,
      bPara_bDia_u1_eq_zero.1, bPara_bDia_u1_eq_zero.2,
      fun Df Ds hf hs => ⟨oneLoopBetaGeneral_u1_nonpos hf hs,
        oneLoopBetaGeneral_u1_neg_of_matter hf hs⟩,
      fun Nf Ns => ⟨oneLoopBetaU1_eq Nf Ns, oneLoopBetaU1_nonpos Nf Ns,
        oneLoopBetaU1HalfNorm_eq Nf Ns, oneLoopBetaU1HalfNorm_nonpos Nf Ns⟩,
      oneLoopBetaU1_pure_maxwell, oneLoopBetaU1_qed_one_flavor, betaCoeff0_one_ne_zero⟩
  · refine ⟨?_, ?_, ?_, oneLoop_free_maxwell_flow⟩
    · intro N hN g0Sq μ0 hg0 hμ0
      have hb0 := betaCoeff0_pos_of_ge_two hN
      have hflow := oneLoop_asymptotic_freedom_flow hb0 hg0 hμ0
      exact ⟨fun g hg => (oneLoopBetaFn_sign_iff hg).1.mpr hb0,
        hflow.1, hflow.2.1, hflow.2.2.2.1, hflow.2.2.2.2⟩
    · intro N hN a β ha hβ
      exact landauScale_matches_dimensional_transmutation hN ha hβ
    · intro Nf Ns hmat g0Sq μ0 hg0 hμ0
      have hb0 := oneLoopBetaU1_neg_of_matter hmat
      have hflow := oneLoop_qed_landau_pole_flow hb0 hg0 hμ0
      exact ⟨fun g hg => (oneLoopBetaFn_sign_iff hg).2.1.mpr hb0,
        hflow.1, hflow.2.2.1, hflow.2.2.2.1, hflow.2.2.2.2⟩

end YangMillsMassGap.Research.OneLoopBetaSignAlgebra
