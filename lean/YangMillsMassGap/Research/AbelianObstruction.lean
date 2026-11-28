import YangMillsMassGap.Defs
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.WeingartenSUN
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# YangMillsMassGap.Research.AbelianObstruction

Why the mass-gap problem is genuinely non-abelian, and higher `SU(N)` Haar moments.

* **YM-OB01** (`Stmt_AbelianNonAbelianSeparation`):
  `su(1)` is abelian with vanishing Casimir `C_F(1) = 0`, while for every `N ≥ 2`
  `su(N)` contains non-commuting elements and `C_F(N) ≥ 3/4`.  The 4D compact `U(1)`
  Wilson lattice theory (built from the same holonomy formula as `Defs.plaquetteHolonomy`)
  has a gauge-invariant plaquette density with values in `[0, 2]` and an abelian
  structure group.
* **YM-OB02** (`Stmt_SUNHigherWeingarten`), on the real Haar measure `sunHaarMeasure N`:
  `∫ U_{ij} U_{kl} = 0` for `N ≥ 3` (centre / phase argument),
  `∫ U_{ij} U_{kl} = ε_{ik} ε_{jl} / 2` for `SU(2)` (from `U = ε Ū εᵀ`),
  and `∫ (|Tr U|² - 1) = 0` for all `N ≥ 2`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.WeingartenSUN YangMillsMassGap.Research.LoopEquations

namespace YangMillsMassGap.Research.AbelianObstruction

/-! ## 1. Compact `U(1)` lattice gauge theory -/

/-- The compact abelian gauge group `U(1)`, realized as `1 × 1` unitary matrices. -/
abbrev U1 := Matrix.unitaryGroup (Fin 1) ℂ

/-- `U(1)` lattice gauge configuration on the 4D lattice. -/
abbrev U1Config := Link → U1

/-- `U(1)` local gauge transformation. -/
abbrev U1Transform := Site → U1

/-- Local `U(1)` gauge action `(g · U)_{x, μ} = g(x) U_{x, μ} g(x + e_μ)⁻¹`. -/
def u1GaugeAct (g : U1Transform) (U : U1Config) : U1Config :=
  fun l => g l.site * U l * (g (shiftSite l.site l.dir))⁻¹

/-- `U(1)` plaquette holonomy `U_p = U_{x,μ} U_{x+e_μ,ν} U_{x+e_ν,μ}⁻¹ U_{x,ν}⁻¹`. -/
def u1PlaquetteHolonomy (U : U1Config) (p : Plaquette) : U1 :=
  U ⟨p.site, p.dir1⟩ *
  U ⟨shiftSite p.site p.dir1, p.dir2⟩ *
  (U ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ *
  (U ⟨p.site, p.dir2⟩)⁻¹

/-- `U(1)` Wilson plaquette density `1 - Re Tr U_p` (`N = 1`). -/
def u1PlaquetteDensity (U : U1Config) (p : Plaquette) : ℝ :=
  1 - (Matrix.trace (u1PlaquetteHolonomy U p).1).re

/-- Levi-Civita symbol on `Fin 2`. -/
def eps2 (i j : Fin 2) : ℂ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-! ## 2. Target statements -/

/-- **YM-OB01**: abelian / non-abelian separation. -/
def Stmt_AbelianNonAbelianSeparation : Prop :=
  -- (a) `su(1)` is abelian and `C_F(1) = 0`
  ((∀ X Y : Matrix (Fin 1) (Fin 1) ℂ, IsInsuN X → IsInsuN Y → X * Y - Y * X = 0) ∧
    quadraticCasimir 1 = 0) ∧
  -- (b) `su(N)` is non-abelian and `C_F(N) ≥ 3/4` for `N ≥ 2`
  (∀ N : ℕ, 2 ≤ N →
    (∃ X Y : Matrix (Fin N) (Fin N) ℂ, IsInsuN X ∧ IsInsuN Y ∧ X * Y - Y * X ≠ 0) ∧
    (3 / 4 : ℝ) ≤ quadraticCasimir N) ∧
  -- (c) 4D compact `U(1)` Wilson theory: pinned definitions, gauge invariance, bounds,
  --     commutativity of the structure group
  ((∀ (g : U1Transform) (U : U1Config) (l : Link),
      u1GaugeAct g U l = g l.site * U l * (g (shiftSite l.site l.dir))⁻¹) ∧
    (∀ (U : U1Config) (p : Plaquette),
      u1PlaquetteHolonomy U p =
        U ⟨p.site, p.dir1⟩ * U ⟨shiftSite p.site p.dir1, p.dir2⟩ *
          (U ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ * (U ⟨p.site, p.dir2⟩)⁻¹) ∧
    (∀ (U : U1Config) (p : Plaquette),
      u1PlaquetteDensity U p = 1 - (Matrix.trace (u1PlaquetteHolonomy U p).1).re) ∧
    (∀ (g : U1Transform) (U : U1Config) (p : Plaquette),
      u1PlaquetteDensity (u1GaugeAct g U) p = u1PlaquetteDensity U p) ∧
    (∀ (U : U1Config) (p : Plaquette),
      0 ≤ u1PlaquetteDensity U p ∧ u1PlaquetteDensity U p ≤ 2) ∧
    (∀ a b : U1, a * b = b * a))

/-- **YM-OB02**: higher `SU(N)` Weingarten moments on `sunHaarMeasure N`. -/
def Stmt_SUNHigherWeingarten : Prop :=
  -- (a) holomorphic second moment vanishes for `N ≥ 3`
  (∀ N : ℕ, 3 ≤ N → ∀ i j k l : Fin N,
    ∫ U : SUN N, U.1 i j * U.1 k l
      ∂(YangMillsMassGap.Research.SUNHaar.sunHaarMeasure N) = 0) ∧
  -- (b) `SU(2)`: pinned Levi-Civita symbol and `∫ U_ij U_kl = ε_ik ε_jl / 2`
  ((eps2 0 0 = 0 ∧ eps2 0 1 = 1 ∧ eps2 1 0 = -1 ∧ eps2 1 1 = 0) ∧
    ∀ i j k l : Fin 2,
      ∫ U : SUN 2, U.1 i j * U.1 k l
        ∂(YangMillsMassGap.Research.SUNHaar.sunHaarMeasure 2) =
        (1 / 2 : ℂ) * eps2 i k * eps2 j l) ∧
  -- (c) `∫ (|Tr U|² - 1) dU = 0` for `N ≥ 2`
  (∀ N : ℕ, 2 ≤ N →
    ∫ U : SUN N, (‖Matrix.trace U.1‖ ^ 2 - 1 : ℝ)
      ∂(YangMillsMassGap.Research.SUNHaar.sunHaarMeasure N) = 0)

/-! ## 3. Proofs for YM-OB01 -/

theorem su1_abelian (X Y : Matrix (Fin 1) (Fin 1) ℂ) : X * Y - Y * X = 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem quadraticCasimir_one : quadraticCasimir 1 = 0 := by
  simp [quadraticCasimir]

theorem quadraticCasimir_ge (N : ℕ) (hN : 2 ≤ N) : (3 / 4 : ℝ) ≤ quadraticCasimir N := by
  unfold quadraticCasimir
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Real antisymmetric generator `E_{ab} - E_{ba}`. -/
def genX {N : ℕ} (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c => if r = a ∧ c = b then 1 else if r = b ∧ c = a then -1 else 0

/-- Imaginary symmetric generator `i (E_{ab} + E_{ba})`. -/
def genY {N : ℕ} (a b : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c => if r = a ∧ c = b then Complex.I else if r = b ∧ c = a then Complex.I else 0

theorem genX_mem {N : ℕ} {a b : Fin N} (hab : a ≠ b) : IsInsuN (genX a b) := by
  constructor
  · ext r c
    simp only [genX, Matrix.star_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases h1 : c = a <;> by_cases h2 : r = b <;> by_cases h3 : c = b <;>
      by_cases h4 : r = a <;> simp_all
  · simp only [Matrix.trace, Matrix.diag, genX, Matrix.of_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : r = a <;> by_cases h2 : r = b <;> simp_all

theorem genY_mem {N : ℕ} {a b : Fin N} (hab : a ≠ b) : IsInsuN (genY a b) := by
  constructor
  · ext r c
    simp only [genY, Matrix.star_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases h1 : c = a <;> by_cases h2 : r = b <;> by_cases h3 : c = b <;>
      by_cases h4 : r = a <;> simp_all
  · simp only [Matrix.trace, Matrix.diag, genY, Matrix.of_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : r = a <;> by_cases h2 : r = b <;> simp_all

theorem gen_comm_entry {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    (genX a b * genY a b - genY a b * genX a b) a a = 2 * Complex.I := by
  have hba : b ≠ a := fun h => hab h.symm
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single b, Finset.sum_eq_single b]
  all_goals first
    | (intro m _ hm; simp [genX, genY, hm, hab])
    | (intro h; exact absurd (Finset.mem_univ _) h)
    | (simp [genX, genY, hab, hba]; ring)

theorem suN_nonabelian (N : ℕ) (hN : 2 ≤ N) :
    ∃ X Y : Matrix (Fin N) (Fin N) ℂ, IsInsuN X ∧ IsInsuN Y ∧ X * Y - Y * X ≠ 0 := by
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h; have := congrArg Fin.val h; simp [a, b] at this
  refine ⟨genX a b, genY a b, genX_mem hab, genY_mem hab, fun h => ?_⟩
  have h2 := gen_comm_entry hab
  rw [h] at h2
  simp at h2

/-- `U(1)` is commutative. -/
theorem u1_mul_comm (a b : U1) : a * b = b * a := by
  apply Subtype.ext
  change a.1 * b.1 = b.1 * a.1
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- The commutative group structure on `U(1)` (same multiplication). -/
instance instCommGroupU1 : CommGroup U1 :=
  { (inferInstance : Group U1) with mul_comm := u1_mul_comm }

theorem commGroup_holonomy_cancel {G : Type*} [CommGroup G] (a b c d x y z w : G) :
    (a * x * b⁻¹) * (b * y * d⁻¹) * (c * z * d⁻¹)⁻¹ * (a * w * c⁻¹)⁻¹ =
      x * y * z⁻¹ * w⁻¹ := by
  calc (a * x * b⁻¹) * (b * y * d⁻¹) * (c * z * d⁻¹)⁻¹ * (a * w * c⁻¹)⁻¹
      = x * y * z⁻¹ * w⁻¹ * ((a * a⁻¹) * (b * b⁻¹) * (c * c⁻¹) * (d * d⁻¹)) := by
        simp only [mul_inv, inv_inv]; ac_rfl
    _ = x * y * z⁻¹ * w⁻¹ := by simp

theorem shiftSite_comm (x : Site) (μ ν : Fin 4) :
    shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ := by
  funext ρ
  simp only [shiftSite]
  ring

theorem u1_holonomy_gauge (g : U1Transform) (U : U1Config) (p : Plaquette) :
    u1PlaquetteHolonomy (u1GaugeAct g U) p = u1PlaquetteHolonomy U p := by
  unfold u1PlaquetteHolonomy u1GaugeAct
  simp only
  rw [shiftSite_comm p.site p.dir2 p.dir1]
  exact commGroup_holonomy_cancel _ _ _ _ _ _ _ _

theorem u1_density_gauge (g : U1Transform) (U : U1Config) (p : Plaquette) :
    u1PlaquetteDensity (u1GaugeAct g U) p = u1PlaquetteDensity U p := by
  unfold u1PlaquetteDensity
  rw [u1_holonomy_gauge]

theorem u1_density_bounds (U : U1Config) (p : Plaquette) :
    0 ≤ u1PlaquetteDensity U p ∧ u1PlaquetteDensity U p ≤ 2 := by
  unfold u1PlaquetteDensity
  rw [Matrix.trace_fin_one]
  have h := entry_norm_le_one_of_mem_unitaryGroup (u1PlaquetteHolonomy U p).2 0 0
  have h1 := Complex.abs_re_le_norm ((u1PlaquetteHolonomy U p).1 0 0)
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem abelian_nonabelian_separation : Stmt_AbelianNonAbelianSeparation :=
  ⟨⟨fun X Y _ _ => su1_abelian X Y, quadraticCasimir_one⟩,
    fun N hN => ⟨suN_nonabelian N hN, quadraticCasimir_ge N hN⟩,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    u1_density_gauge, u1_density_bounds, u1_mul_comm⟩

/-! ## 4. Proofs for YM-OB02 -/

/-- `∫ U_{ij} U_{kl} = 0` for `N ≥ 3`: left multiplication by the diagonal phase
    `diag(i at i, -i at m, 1 elsewhere) ∈ SU(N)` with `m ∉ {i, k}` multiplies the
    integrand by `i · s_k ∈ {-1, i}`, which is `≠ 1`. -/
theorem sun_holo_second_moment_zero (N : ℕ) (hN : 3 ≤ N) (i j k l : Fin N) :
    ∫ U : SUN N, U.1 i j * U.1 k l ∂(sunHaarMeasure N) = 0 := by
  obtain ⟨m, hmi, hmk⟩ : ∃ m : Fin N, m ≠ i ∧ m ≠ k := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hsub : (Finset.univ : Finset (Fin N)) ⊆ {i, k} := by
      intro m _
      by_cases h : m = i
      · simp [h]
      · simp [hcon m h]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this
    have := this.trans (Finset.card_le_two (a := i) (b := k))
    omega
  have him : i ≠ m := fun h => hmi h.symm
  let s := twoPhase i m Complex.I (-Complex.I)
  let D : SUN N := monSU 1 s (twoPhase_unit (by simp) (by simp)) (twoPhase_det (by simp))
  have hshift := integral_mul_left_eq_self (μ := sunHaarMeasure N)
    (fun U : SUN N => U.1 i j * U.1 k l) D
  have hsk : s k = if k = i then Complex.I else 1 := by
    simp only [s, twoPhase, Ne.symm hmk, ite_false, mul_one]
  have hsi : s i = Complex.I := twoPhase_left him _ _
  have hpt : ∀ U : SUN N, (D * U).1 i j * (D * U).1 k l =
      (Complex.I * s k) * (U.1 i j * U.1 k l) := by
    intro U
    simp only [D, monSU_one_mul_entry, hsi]
    ring
  simp only [hpt, integral_const_mul] at hshift
  have hc : Complex.I * s k ≠ 1 := by
    rw [hsk]
    split_ifs
    · rw [Complex.I_mul_I]; norm_num
    · rw [mul_one]; intro h; simpa using congrArg Complex.re h
  have h2 : (Complex.I * s k - 1) * ∫ U : SUN N, U.1 i j * U.1 k l ∂(sunHaarMeasure N) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hc)

/-- For `U ∈ SU(2)`: `star U = adjugate U`. -/
theorem su2_star_eq_adjugate (U : SUN 2) : star U.1 = Matrix.adjugate U.1 := by
  have hdet : U.1.det = 1 := ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).2
  have hU : star U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have hadj : U.1 * Matrix.adjugate U.1 = 1 := by
    rw [Matrix.mul_adjugate, hdet, one_smul]
  calc star U.1 = star U.1 * (U.1 * Matrix.adjugate U.1) := by rw [hadj, Matrix.mul_one]
    _ = (star U.1 * U.1) * Matrix.adjugate U.1 := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.adjugate U.1 := by rw [hU, Matrix.one_mul]

/-- Index flip on `Fin 2`. -/
def flip2 (k : Fin 2) : Fin 2 := if k = 0 then 1 else 0

/-- `U_{kl} = ε_{k k'} ε_{l l'} conj(U_{k' l'})` for `U ∈ SU(2)` (`U = ε Ū εᵀ`). -/
theorem su2_entry_eq (U : SUN 2) (k l : Fin 2) :
    U.1 k l = eps2 k (flip2 k) * eps2 l (flip2 l) * star (U.1 (flip2 k) (flip2 l)) := by
  have h := su2_star_eq_adjugate U
  rw [Matrix.adjugate_fin_two] at h
  have e : ∀ a b : Fin 2, star (U.1 b a) =
      (!![U.1 1 1, -U.1 0 1; -U.1 1 0, U.1 0 0] : Matrix (Fin 2) (Fin 2) ℂ) a b := by
    intro a b
    rw [← h]; rfl
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp at e00 e01 e10 e11
  fin_cases k <;> fin_cases l <;> simp [eps2, flip2, e00, e01, e10, e11]

theorem su2_holo_second_moment (i j k l : Fin 2) :
    ∫ U : SUN 2, U.1 i j * U.1 k l ∂(sunHaarMeasure 2) =
      (1 / 2 : ℂ) * eps2 i k * eps2 j l := by
  have hfun : (fun U : SUN 2 => U.1 i j * U.1 k l) = fun U =>
      (eps2 k (flip2 k) * eps2 l (flip2 l)) * (U.1 i j * star (U.1 (flip2 k) (flip2 l))) := by
    funext U
    rw [su2_entry_eq U k l]
    ring
  rw [hfun, integral_const_mul, sun_entry_mul_star (by norm_num)]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [eps2, flip2]

theorem sun_trace_sq_mean (N : ℕ) (hN : 2 ≤ N) :
    ∫ U : SUN N, (‖Matrix.trace U.1‖ ^ 2 - 1 : ℝ) ∂(sunHaarMeasure N) = 0 := by
  have hglue := sun_glue_trace (N := N) (by omega) 1 1
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at hglue
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [one_div, inv_mul_cancel₀ hN0] at hglue
  have hpt : ∀ U : SUN N, ‖Matrix.trace U.1‖ ^ 2 =
      (Matrix.trace U.1 * Matrix.trace (U⁻¹).1).re := by
    intro U
    rw [inv_val, ← re_mul_star_eq_norm_sq]
    congr 2
    exact (Matrix.trace_conjTranspose U.1).symm
  have hcont : Continuous (fun U : SUN N => Matrix.trace U.1 * Matrix.trace (U⁻¹).1) := by
    have h1 : Continuous (fun U : SUN N => U.1) := continuous_subtype_val
    have h2 : Continuous (fun U : SUN N => (U⁻¹).1) :=
      continuous_subtype_val.comp (continuous_inv_sun N)
    exact h1.matrix_trace.mul h2.matrix_trace
  have hint : Integrable (fun U : SUN N => Matrix.trace U.1 * Matrix.trace (U⁻¹).1)
      (sunHaarMeasure N) :=
    integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
  simp_rw [hpt]
  have h1 : ∫ U : SUN N, ((Matrix.trace U.1 * Matrix.trace (U⁻¹).1).re - 1 : ℝ)
      ∂(sunHaarMeasure N) =
      (∫ U : SUN N, (Matrix.trace U.1 * Matrix.trace (U⁻¹).1).re ∂(sunHaarMeasure N)) -
        ∫ _U : SUN N, (1 : ℝ) ∂(sunHaarMeasure N) :=
    integral_sub hint.re (integrable_const _)
  have h2 : ∫ U : SUN N, (Matrix.trace U.1 * Matrix.trace (U⁻¹).1).re ∂(sunHaarMeasure N) =
      (∫ U : SUN N, Matrix.trace U.1 * Matrix.trace (U⁻¹).1 ∂(sunHaarMeasure N)).re :=
    integral_re hint
  rw [h1, h2, hglue]
  simp

theorem sun_higher_weingarten : Stmt_SUNHigherWeingarten :=
  ⟨sun_holo_second_moment_zero,
    ⟨⟨by simp [eps2], by simp [eps2], by simp [eps2], by simp [eps2]⟩, su2_holo_second_moment⟩,
    sun_trace_sq_mean⟩

end YangMillsMassGap.Research.AbelianObstruction
