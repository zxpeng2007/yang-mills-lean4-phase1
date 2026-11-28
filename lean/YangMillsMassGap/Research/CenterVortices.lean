import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `ℤ_N` Center-Vortex & 't Hooft Disorder Framework for 4D `SU(N)` Lattice Gauge Theory

This module formalizes the exact `ℤ_N` center-symmetry, center-vortex twist, and 't Hooft
disorder operator framework for 4D `SU(N)` Wilson lattice gauge theory, tethered directly
to `YangMillsMassGap.Defs` (`SymmetricBox`, `boxWilsonPartitionFn`, `rectangularWilsonLoop`)
and `YangMillsMassGap.Research.SUNHaar.sunHaarMeasure`.

## Contents
1. **`ℤ_N` Center Phases and Central Matrices in `SU(N)`**:
   - `centerPhase N k = exp(2π i k / N)` and `centerElement N hN k = centerPhase N k • I_N ∈ SU(N)`.
   - Exact unitarity, determinant `= 1`, centrality `z_k U = U z_k`, group homomorphism
     `z_{j+k} = z_j z_k`, `ℤ_N` periodicity `z_{k+N} = z_k`, and non-triviality for `N ≥ 2`.
2. **Center-Vortex Twisted Wilson Action & 't Hooft Partition Function (`YM-V01`)**:
   - `twistedPlaquetteDensity`, `twistedWilsonAction`, `twistedBoxWeight`, and
     `twistedBoxPartitionFn` integrated against `Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)`.
   - Exact local `SU(N)` gauge invariance of `twistedWilsonAction`.
   - Coboundary twist `linkCoboundary c` and exact cohomological invariance
     `Z_{Λ,β}(Z + δc) = Z_{Λ,β}(Z)` proved via left-invariance of the product Haar measure
     under `U_l ↦ centerElement N hN (c l) * U_l`, implying
     `twistedBoxPartitionFn hN β Λ (linkCoboundary c) = boxWilsonPartitionFn (sunHaarMeasure N) β Λ`.
3. **'t Hooft Linking Phase Factorization & Uniform Partition Bounds (`YM-V02`)**:
   - `centerShiftConfig` and integer center flux `rectLoopCenterFlux c x μ R T`.
   - Exact linking phase factorization of arbitrary `R × T` rectangular Wilson loops:
     `rectangularWilsonLoop (centerShiftConfig hN c U) x μ R T = centerPhase N (rectLoopCenterFlux c x μ R T) * rectangularWilsonLoop U x μ R T`.
   - Discrete 2D Stokes' theorem identifying `rectLoopCenterFlux c x μ R T` with the surface
     sum of `linkCoboundary c` over all elementary plaquettes piercing the `R × T` rectangle.
   - Strict positivity and uniform two-sided exponential bounds
     `exp(-2 β |P_Λ|) ≤ twistedBoxPartitionFn hN β Λ Z ≤ 1` (`0 < twistedBoxPartitionFn hN β Λ Z`),
     together with well-definedness and bounds for the 't Hooft disorder ratio `Z(Z) / Z(0)`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory

namespace YangMillsMassGap.Research.CenterVortices

/-! ## 1. `ℤ_N` Center Phases and Central Matrices in `SU(N)` -/

/-- The `ℤ_N` center phase `exp(2π i k / N) ∈ U(1)`. -/
def centerPhase (N : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))

lemma centerPhase_eq_exp_ofReal_mul_I (N : ℕ) (k : ℤ) :
    centerPhase N k =
      Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold centerPhase
  congr 1
  push_cast
  ring

@[simp]
lemma centerPhase_zero (N : ℕ) : centerPhase N 0 = 1 := by
  simp [centerPhase]

lemma centerPhase_add (N : ℕ) (j k : ℤ) :
    centerPhase N (j + k) = centerPhase N j * centerPhase N k := by
  unfold centerPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma centerPhase_neg (N : ℕ) (k : ℤ) :
    centerPhase N (-k) = (centerPhase N k)⁻¹ := by
  unfold centerPhase
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma centerPhase_sub (N : ℕ) (j k : ℤ) :
    centerPhase N (j - k) = centerPhase N j * (centerPhase N k)⁻¹ := by
  rw [sub_eq_add_neg, centerPhase_add, centerPhase_neg]

lemma centerPhase_norm (N : ℕ) (k : ℤ) : ‖centerPhase N k‖ = 1 := by
  rw [centerPhase_eq_exp_ofReal_mul_I]
  exact Complex.norm_exp_ofReal_mul_I _

lemma centerPhase_star (N : ℕ) (k : ℤ) :
    star (centerPhase N k) = centerPhase N (-k) := by
  rw [centerPhase_eq_exp_ofReal_mul_I, centerPhase_eq_exp_ofReal_mul_I,
    Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  push_cast
  ring

lemma centerPhase_mul_star (N : ℕ) (k : ℤ) :
    centerPhase N k * star (centerPhase N k) = 1 := by
  rw [centerPhase_star, ← centerPhase_add, add_neg_cancel, centerPhase_zero]

/-- For `1 ≤ N`, every `centerPhase N k` is an `N`-th root of unity: `(centerPhase N k)^N = 1`. -/
lemma centerPhase_pow_N {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    (centerPhase N k) ^ N = 1 := by
  unfold centerPhase
  rw [← Complex.exp_nat_mul]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have harg : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hN0]
  rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- For `1 ≤ N`, `centerPhase N N = 1`. -/
lemma centerPhase_self {N : ℕ} (hN : 1 ≤ N) :
    centerPhase N (N : ℤ) = 1 := by
  unfold centerPhase
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) / (N : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hN0]
  rw [harg, Complex.exp_two_pi_mul_I]

/-- Periodicity of the center phase modulo `N`: `centerPhase N (k + N) = centerPhase N k`. -/
lemma centerPhase_add_N {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    centerPhase N (k + (N : ℤ)) = centerPhase N k := by
  rw [centerPhase_add, centerPhase_self hN, mul_one]

/-- `centerPhase N k` depends only on `k mod N`. -/
lemma centerPhase_eq_of_modEq {N : ℕ} (hN : 1 ≤ N) {j k : ℤ}
    (h : j ≡ k [ZMOD (N : ℤ)]) : centerPhase N j = centerPhase N k := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h.symm
  have hj : j = k + (N : ℤ) * m := by linarith
  rw [hj, centerPhase_add]
  have hNm : centerPhase N ((N : ℤ) * m) = 1 := by
    unfold centerPhase
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((N : ℤ) * m : ℤ) : ℂ) / (N : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hN0]
    rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [hNm, mul_one]

/-- For every physical gauge group `SU(N)` (`N ≥ 2`), the primitive center phase is non-trivial. -/
lemma centerPhase_one_ne_one {N : ℕ} (hN : 2 ≤ N) :
    centerPhase N 1 ≠ 1 := by
  rw [centerPhase_eq_exp_ofReal_mul_I]
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hθ_pos : 0 < 2 * Real.pi * ((1 : ℤ) : ℝ) / (N : ℝ) := by
    simp only [Int.cast_one, mul_one]
    exact div_pos (by linarith) hNpos
  have hθ_le_pi : 2 * Real.pi * ((1 : ℤ) : ℝ) / (N : ℝ) ≤ Real.pi := by
    simp only [Int.cast_one, mul_one]
    rw [div_le_iff₀ hNpos]
    nlinarith
  have hre := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re] at hre
  simp only [Complex.one_re] at hre
  have hlt : Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / (N : ℝ)) < Real.cos 0 :=
    Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ_pos.le, hθ_le_pi⟩ hθ_pos
  rw [Real.cos_zero] at hlt
  linarith

/-- Every `ℤ_N` scalar phase matrix `exp(2π i k / N) · I_N` lies in `SU(N)`. -/
theorem centerMatrix_mem_specialUnitaryGroup (N : ℕ) (hN : 1 ≤ N) (k : ℤ) :
    centerPhase N k • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    simp only [star_smul, star_one, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [mul_comm, centerPhase_mul_star, one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact centerPhase_pow_N hN k

/-- The `ℤ_N` center matrix `z_k = exp(2π i k / N) · I_N ∈ Z(SU(N)) ⊂ SU(N)`. -/
def centerElement (N : ℕ) (hN : 1 ≤ N) (k : ℤ) : SUN N :=
  ⟨centerPhase N k • (1 : Matrix (Fin N) (Fin N) ℂ),
    centerMatrix_mem_specialUnitaryGroup N hN k⟩

@[simp]
lemma centerElement_val (N : ℕ) (hN : 1 ≤ N) (k : ℤ) :
    (centerElement N hN k).1 = centerPhase N k • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl

lemma centerElement_mul_val (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (U : SUN N) :
    (centerElement N hN k * U).1 = centerPhase N k • U.1 := by
  change (centerElement N hN k).1 * U.1 = centerPhase N k • U.1
  simp [centerElement_val]

lemma mul_centerElement_val (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (U : SUN N) :
    (U * centerElement N hN k).1 = centerPhase N k • U.1 := by
  change U.1 * (centerElement N hN k).1 = centerPhase N k • U.1
  simp [centerElement_val]

/-- Centrality: every `centerElement N hN k` commutes with all `U ∈ SU(N)`. -/
theorem centerElement_mul_comm (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (U : SUN N) :
    centerElement N hN k * U = U * centerElement N hN k := by
  apply Subtype.ext
  rw [centerElement_mul_val, mul_centerElement_val]

@[simp]
theorem centerElement_zero (N : ℕ) (hN : 1 ≤ N) :
    centerElement N hN 0 = 1 := by
  apply Subtype.ext
  simp [centerElement_val, centerPhase_zero]

/-- Group homomorphism `ℤ → Z(SU(N))`: `z_{j + k} = z_j * z_k`. -/
theorem centerElement_add (N : ℕ) (hN : 1 ≤ N) (j k : ℤ) :
    centerElement N hN (j + k) = centerElement N hN j * centerElement N hN k := by
  apply Subtype.ext
  rw [centerElement_mul_val, centerElement_val, centerElement_val, smul_smul, centerPhase_add]

theorem centerElement_neg (N : ℕ) (hN : 1 ≤ N) (k : ℤ) :
    centerElement N hN (-k) = (centerElement N hN k)⁻¹ := by
  exact (inv_eq_of_mul_eq_one_left (by
    rw [← centerElement_add, neg_add_cancel, centerElement_zero])).symm

theorem centerElement_sub (N : ℕ) (hN : 1 ≤ N) (j k : ℤ) :
    centerElement N hN (j - k) = centerElement N hN j * (centerElement N hN k)⁻¹ := by
  rw [sub_eq_add_neg, centerElement_add, centerElement_neg]

/-- `ℤ_N` periodicity: `centerElement N hN (k + N) = centerElement N hN k`. -/
theorem centerElement_add_N (N : ℕ) (hN : 1 ≤ N) (k : ℤ) :
    centerElement N hN (k + (N : ℤ)) = centerElement N hN k := by
  apply Subtype.ext
  simp [centerElement_val, centerPhase_add_N hN]

lemma centerElement_eq_of_modEq (N : ℕ) (hN : 1 ≤ N) {j k : ℤ}
    (h : j ≡ k [ZMOD (N : ℤ)]) :
    centerElement N hN j = centerElement N hN k := by
  apply Subtype.ext
  simp [centerElement_val, centerPhase_eq_of_modEq hN h]

lemma centerElement_inv_mul (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (U : SUN N) :
    (centerElement N hN k * U)⁻¹ = centerElement N hN (-k) * U⁻¹ := by
  rw [mul_inv_rev, ← centerElement_neg, centerElement_mul_comm]

lemma trace_centerElement_mul {N : ℕ} (hN : 1 ≤ N) (k : ℤ) (U : SUN N) :
    Matrix.trace (centerElement N hN k * U).1 = centerPhase N k * Matrix.trace U.1 := by
  rw [centerElement_mul_val, Matrix.trace_smul, smul_eq_mul]

/-- For every `N ≥ 2`, `centerElement N _ 1 ≠ 1`, so the center `Z(SU(N)) ≅ ℤ_N` is non-trivial. -/
theorem centerElement_one_ne_one {N : ℕ} (hN : 2 ≤ N) :
    centerElement N (by omega) 1 ≠ 1 := by
  intro h
  have hval := congrArg (fun A : SUN N => A.1 ⟨0, by omega⟩ ⟨0, by omega⟩) h
  simp only [centerElement_val, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    OneMemClass.coe_one] at hval
  exact centerPhase_one_ne_one hN hval

/-! ## 2. Center-Vortex Twisted Wilson Action, Local Gauge Invariance & Coboundary Twist -/

/-- The `ℤ_N` center-vortex twisted plaquette action density:
    `s_p^Z(U) = 1 - (1 / N) Re Tr(z_{Z(p)} U_p)`. -/
def twistedPlaquetteDensity {N : ℕ} (hN : 1 ≤ N) (Z : Plaquette → ℤ)
    (U : GaugeConfig N) (p : Plaquette) : ℝ :=
  1 - ((1 : ℝ) / (N : ℝ)) *
    (Matrix.trace (centerElement N hN (Z p) * plaquetteHolonomy U p).1).re

/-- Total `ℤ_N` center-vortex twisted Wilson action on a finite set `Λ` of plaquettes. -/
def twistedWilsonAction {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : Finset Plaquette)
    (Z : Plaquette → ℤ) (U : GaugeConfig N) : ℝ :=
  β * ∑ p ∈ Λ, twistedPlaquetteDensity hN Z U p

/-- Finite-volume twisted Wilson Boltzmann weight on a symmetric box `Λ`. -/
def twistedBoxWeight {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (Z : Plaquette → ℤ) (U : FiniteBoxConfig N Λ) : ℝ :=
  Real.exp (-twistedWilsonAction hN β Λ.boxPlaquettes Z (extendBoxConfig U))

/-- Finite-volume 't Hooft twisted partition function `Z_{Λ, β}(Z)` integrated against the
    canonical product Haar probability measure `Measure.pi (fun _ => sunHaarMeasure N)`. -/
def twistedBoxPartitionFn {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (Z : Plaquette → ℤ) : ℝ :=
  ∫ U : FiniteBoxConfig N Λ, twistedBoxWeight hN β Λ Z U
    ∂(MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))

lemma twistedPlaquetteDensity_zero {N : ℕ} (hN : 1 ≤ N) (U : GaugeConfig N) (p : Plaquette) :
    twistedPlaquetteDensity hN (fun _ => 0) U p = wilsonPlaquetteDensity U p := by
  simp [twistedPlaquetteDensity, wilsonPlaquetteDensity, centerElement_zero]

lemma twistedWilsonAction_zero {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : Finset Plaquette)
    (U : GaugeConfig N) :
    twistedWilsonAction hN β Λ (fun _ => 0) U = wilsonAction β Λ U := by
  simp [twistedWilsonAction, wilsonAction, twistedPlaquetteDensity_zero]

lemma twistedBoxWeight_zero {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) :
    twistedBoxWeight hN β Λ (fun _ => 0) U = boxWilsonWeight β Λ U := by
  simp [twistedBoxWeight, boxWilsonWeight, twistedWilsonAction_zero]

lemma twistedBoxPartitionFn_zero {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox) :
    twistedBoxPartitionFn hN β Λ (fun _ => 0) =
      boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ := by
  simp [twistedBoxPartitionFn, boxWilsonPartitionFn, twistedBoxWeight_zero]

lemma shiftSite_comm (x : Site) (μ ν : Fin 4) :
    shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ := by
  funext α
  simp [shiftSite, unitStep]
  ring

lemma plaquetteHolonomy_gaugeAct {N : ℕ} (g : GaugeTransform N) (U : GaugeConfig N)
    (p : Plaquette) :
    plaquetteHolonomy (gaugeAct g U) p =
      g p.site * plaquetteHolonomy U p * (g p.site)⁻¹ := by
  have hcomm := shiftSite_comm p.site p.dir1 p.dir2
  simp only [plaquetteHolonomy, gaugeAct, mul_inv_rev, inv_inv, hcomm, mul_assoc]
  simp only [← mul_assoc, inv_mul_cancel, one_mul]

/-- Local `SU(N)` gauge invariance of the twisted plaquette density `s_p^Z(g · U) = s_p^Z(U)`. -/
theorem twistedPlaquetteDensity_gaugeInv {N : ℕ} (hN : 1 ≤ N) (Z : Plaquette → ℤ)
    (g : GaugeTransform N) (U : GaugeConfig N) (p : Plaquette) :
    twistedPlaquetteDensity hN Z (gaugeAct g U) p = twistedPlaquetteDensity hN Z U p := by
  unfold twistedPlaquetteDensity
  rw [plaquetteHolonomy_gaugeAct]
  have hconj :
      centerElement N hN (Z p) * (g p.site * plaquetteHolonomy U p * (g p.site)⁻¹) =
        g p.site * (centerElement N hN (Z p) * plaquetteHolonomy U p) * (g p.site)⁻¹ := by
    calc centerElement N hN (Z p) * (g p.site * plaquetteHolonomy U p * (g p.site)⁻¹)
        = (centerElement N hN (Z p) * g p.site) * plaquetteHolonomy U p * (g p.site)⁻¹ := by
            simp only [mul_assoc]
      _ = (g p.site * centerElement N hN (Z p)) * plaquetteHolonomy U p * (g p.site)⁻¹ := by
            rw [centerElement_mul_comm]
      _ = g p.site * (centerElement N hN (Z p) * plaquetteHolonomy U p) * (g p.site)⁻¹ := by
            simp only [mul_assoc]
  have htr :
      Matrix.trace
        (g p.site * (centerElement N hN (Z p) * plaquetteHolonomy U p) * (g p.site)⁻¹).1 =
      Matrix.trace (centerElement N hN (Z p) * plaquetteHolonomy U p).1 := by
    change Matrix.trace
      ((g p.site).1 * (centerElement N hN (Z p) * plaquetteHolonomy U p).1 * (g p.site)⁻¹.1) = _
    rw [Matrix.trace_mul_cycle]
    have hinv : (g p.site)⁻¹.1 * (g p.site).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (g p.site))
    rw [hinv, Matrix.one_mul]
  rw [hconj, htr]

/-- **Exact Local Gauge Invariance of the `ℤ_N` Center-Vortex Twisted Wilson Action**. -/
theorem twistedWilsonAction_gaugeInv {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : Finset Plaquette)
    (Z : Plaquette → ℤ) (g : GaugeTransform N) (U : GaugeConfig N) :
    twistedWilsonAction hN β Λ Z (gaugeAct g U) = twistedWilsonAction hN β Λ Z U := by
  unfold twistedWilsonAction
  rw [Finset.sum_congr rfl fun p _ => twistedPlaquetteDensity_gaugeInv hN Z g U p]

/-- Coboundary 2-cochain `δc` of an integer link-phase field `c : Link → ℤ` on plaquettes. -/
def linkCoboundary (c : Link → ℤ) (p : Plaquette) : ℤ :=
  c ⟨p.site, p.dir1⟩ + c ⟨shiftSite p.site p.dir1, p.dir2⟩ -
    c ⟨shiftSite p.site p.dir2, p.dir1⟩ - c ⟨p.site, p.dir2⟩

/-- Center-vortex link shift on infinite-lattice gauge configurations:
    `(c · U)_l = centerElement N hN (c l) * U_l`. -/
def centerShiftConfig {N : ℕ} (hN : 1 ≤ N) (c : Link → ℤ) (U : GaugeConfig N) : GaugeConfig N :=
  fun l => centerElement N hN (c l) * U l

/-- Center-vortex link shift on finite-box configurations `FiniteBoxConfig N Λ`. -/
def finiteCenterShift {N : ℕ} (hN : 1 ≤ N) {Λ : SymmetricBox} (c : Link → ℤ)
    (U : FiniteBoxConfig N Λ) : FiniteBoxConfig N Λ :=
  fun l => centerElement N hN (c l.1) * U l

/-- Helper to factor four central elements out of a product of four `SU(N)` elements. -/
private lemma mul_four_centerElement {N : ℕ} (hN : 1 ≤ N) (k₁ k₂ k₃ k₄ : ℤ)
    (A B C D : SUN N) :
    (centerElement N hN k₁ * A) * (centerElement N hN k₂ * B) *
      (centerElement N hN k₃ * C) * (centerElement N hN k₄ * D) =
      centerElement N hN (k₁ + k₂ + k₃ + k₄) * (A * B * C * D) := by
  have h12 : (centerElement N hN k₁ * A) * (centerElement N hN k₂ * B) =
      centerElement N hN (k₁ + k₂) * (A * B) := by
    calc (centerElement N hN k₁ * A) * (centerElement N hN k₂ * B)
        = centerElement N hN k₁ * (A * centerElement N hN k₂) * B := by simp only [mul_assoc]
      _ = centerElement N hN k₁ * (centerElement N hN k₂ * A) * B := by
            rw [← centerElement_mul_comm N hN k₂ A]
      _ = (centerElement N hN k₁ * centerElement N hN k₂) * (A * B) := by simp only [mul_assoc]
      _ = centerElement N hN (k₁ + k₂) * (A * B) := by rw [← centerElement_add]
  have h34 : (centerElement N hN k₃ * C) * (centerElement N hN k₄ * D) =
      centerElement N hN (k₃ + k₄) * (C * D) := by
    calc (centerElement N hN k₃ * C) * (centerElement N hN k₄ * D)
        = centerElement N hN k₃ * (C * centerElement N hN k₄) * D := by simp only [mul_assoc]
      _ = centerElement N hN k₃ * (centerElement N hN k₄ * C) * D := by
            rw [← centerElement_mul_comm N hN k₄ C]
      _ = (centerElement N hN k₃ * centerElement N hN k₄) * (C * D) := by simp only [mul_assoc]
      _ = centerElement N hN (k₃ + k₄) * (C * D) := by rw [← centerElement_add]
  calc (centerElement N hN k₁ * A) * (centerElement N hN k₂ * B) *
        (centerElement N hN k₃ * C) * (centerElement N hN k₄ * D)
      = ((centerElement N hN k₁ * A) * (centerElement N hN k₂ * B)) *
        ((centerElement N hN k₃ * C) * (centerElement N hN k₄ * D)) := by simp only [mul_assoc]
    _ = (centerElement N hN (k₁ + k₂) * (A * B)) *
        (centerElement N hN (k₃ + k₄) * (C * D)) := by rw [h12, h34]
    _ = centerElement N hN (k₁ + k₂) * ((A * B) * centerElement N hN (k₃ + k₄)) * (C * D) := by
          simp only [mul_assoc]
    _ = centerElement N hN (k₁ + k₂) * (centerElement N hN (k₃ + k₄) * (A * B)) * (C * D) := by
          rw [← centerElement_mul_comm N hN (k₃ + k₄) (A * B)]
    _ = (centerElement N hN (k₁ + k₂) * centerElement N hN (k₃ + k₄)) * ((A * B) * (C * D)) := by
          simp only [mul_assoc]
    _ = centerElement N hN (k₁ + k₂ + (k₃ + k₄)) * (A * B * C * D) := by
          rw [← centerElement_add]; simp only [mul_assoc]
    _ = centerElement N hN (k₁ + k₂ + k₃ + k₄) * (A * B * C * D) := by
          have hk : k₁ + k₂ + (k₃ + k₄) = k₁ + k₂ + k₃ + k₄ := by ring
          rw [hk]

/-- Under a link-center shift `c : Link → ℤ`, every plaquette holonomy shifts by the
    coboundary center phase `centerElement N hN (linkCoboundary c p)`. -/
theorem plaquetteHolonomy_centerShiftConfig {N : ℕ} (hN : 1 ≤ N) (c : Link → ℤ)
    (U : GaugeConfig N) (p : Plaquette) :
    plaquetteHolonomy (centerShiftConfig hN c U) p =
      centerElement N hN (linkCoboundary c p) * plaquetteHolonomy U p := by
  unfold plaquetteHolonomy centerShiftConfig linkCoboundary
  rw [centerElement_inv_mul, centerElement_inv_mul, mul_four_centerElement]
  have hk :
      c ⟨p.site, p.dir1⟩ + c ⟨shiftSite p.site p.dir1, p.dir2⟩ +
          -c ⟨shiftSite p.site p.dir2, p.dir1⟩ + -c ⟨p.site, p.dir2⟩ =
        c ⟨p.site, p.dir1⟩ + c ⟨shiftSite p.site p.dir1, p.dir2⟩ -
          c ⟨shiftSite p.site p.dir2, p.dir1⟩ - c ⟨p.site, p.dir2⟩ := by ring
  rw [hk]

/-! ### Finite-Box Geometry, Continuity, Integrability & Coboundary Invariance -/

lemma mem_boxLinks_iff {Λ : SymmetricBox} {l : Link} :
    l ∈ Λ.boxLinks ↔ l.site ∈ Λ.boxSites ∧ shiftSite l.site l.dir ∈ Λ.boxSites := by
  unfold SymmetricBox.boxLinks
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_true, Prod.exists]
  constructor
  · rintro ⟨⟨x, μ, hx, hEq⟩, hshift⟩
    cases hEq
    exact ⟨hx, hshift⟩
  · rintro ⟨hx, hshift⟩
    exact ⟨⟨l.site, l.dir, hx, by cases l; rfl⟩, hshift⟩

lemma boxPlaquettes_corners_mem {Λ : SymmetricBox} {p : Plaquette}
    (hp : p ∈ Λ.boxPlaquettes) :
    p.site ∈ Λ.boxSites ∧
    shiftSite p.site p.dir1 ∈ Λ.boxSites ∧
    shiftSite p.site p.dir2 ∈ Λ.boxSites ∧
    shiftSite (shiftSite p.site p.dir1) p.dir2 ∈ Λ.boxSites := by
  unfold SymmetricBox.boxPlaquettes at hp
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_true] at hp
  rcases hp with ⟨⟨⟨x, q⟩, hx, hEq⟩, h1, h2, h12⟩
  cases hEq
  exact ⟨hx, h1, h2, h12⟩

/-- Every elementary plaquette `p ∈ Λ.boxPlaquettes` has all four of its oriented boundary
    links strictly inside `Λ.boxLinks`. -/
lemma boxPlaquettes_links_mem {Λ : SymmetricBox} {p : Plaquette}
    (hp : p ∈ Λ.boxPlaquettes) :
    (⟨p.site, p.dir1⟩ : Link) ∈ Λ.boxLinks ∧
    (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ∈ Λ.boxLinks ∧
    (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ∈ Λ.boxLinks ∧
    (⟨p.site, p.dir2⟩ : Link) ∈ Λ.boxLinks := by
  obtain ⟨h0, h1, h2, h12⟩ := boxPlaquettes_corners_mem hp
  have h21 : shiftSite (shiftSite p.site p.dir2) p.dir1 ∈ Λ.boxSites := by
    rw [shiftSite_comm]
    exact h12
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mem_boxLinks_iff]
  · exact ⟨h0, h1⟩
  · exact ⟨h1, h12⟩
  · exact ⟨h2, h21⟩
  · exact ⟨h0, h2⟩

lemma extendBoxConfig_finiteCenterShift_of_mem {N : ℕ} (hN : 1 ≤ N) {Λ : SymmetricBox}
    (c : Link → ℤ) (U : FiniteBoxConfig N Λ) {l : Link} (hl : l ∈ Λ.boxLinks) :
    extendBoxConfig (finiteCenterShift hN c U) l =
      centerElement N hN (c l) * extendBoxConfig U l := by
  simp [extendBoxConfig, finiteCenterShift, hl]

/-- On any plaquette `p ∈ Λ.boxPlaquettes`, applying `finiteCenterShift` inside the box
    shifts the plaquette holonomy by `centerElement N hN (linkCoboundary c p)`. -/
lemma plaquetteHolonomy_extendBoxConfig_finiteCenterShift {N : ℕ} (hN : 1 ≤ N)
    {Λ : SymmetricBox} (c : Link → ℤ) (U : FiniteBoxConfig N Λ)
    {p : Plaquette} (hp : p ∈ Λ.boxPlaquettes) :
    plaquetteHolonomy (extendBoxConfig (finiteCenterShift hN c U)) p =
      centerElement N hN (linkCoboundary c p) * plaquetteHolonomy (extendBoxConfig U) p := by
  obtain ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem hp
  unfold plaquetteHolonomy linkCoboundary
  rw [extendBoxConfig_finiteCenterShift_of_mem hN c U hl1,
    extendBoxConfig_finiteCenterShift_of_mem hN c U hl2,
    extendBoxConfig_finiteCenterShift_of_mem hN c U hl3,
    extendBoxConfig_finiteCenterShift_of_mem hN c U hl4,
    centerElement_inv_mul, centerElement_inv_mul, mul_four_centerElement]
  have hk :
      c ⟨p.site, p.dir1⟩ + c ⟨shiftSite p.site p.dir1, p.dir2⟩ +
          -c ⟨shiftSite p.site p.dir2, p.dir1⟩ + -c ⟨p.site, p.dir2⟩ =
        c ⟨p.site, p.dir1⟩ + c ⟨shiftSite p.site p.dir1, p.dir2⟩ -
          c ⟨shiftSite p.site p.dir2, p.dir1⟩ - c ⟨p.site, p.dir2⟩ := by ring
  rw [hk]

lemma twistedBoxWeight_add_coboundary {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (Z : Plaquette → ℤ) (c : Link → ℤ) (U : FiniteBoxConfig N Λ) :
    twistedBoxWeight hN β Λ (fun p => Z p + linkCoboundary c p) U =
      twistedBoxWeight hN β Λ Z (finiteCenterShift hN c U) := by
  unfold twistedBoxWeight twistedWilsonAction
  apply congrArg Real.exp
  apply congrArg Neg.neg
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold twistedPlaquetteDensity
  rw [plaquetteHolonomy_extendBoxConfig_finiteCenterShift hN c U hp,
    ← mul_assoc, ← centerElement_add]

lemma continuous_extendBoxConfig_apply {N : ℕ} {Λ : SymmetricBox} (l : Link) :
    Continuous (fun U : FiniteBoxConfig N Λ => extendBoxConfig U l) := by
  unfold extendBoxConfig
  by_cases hl : l ∈ Λ.boxLinks
  · simp only [hl, ↓reduceDIte]
    exact continuous_apply (⟨l, hl⟩ : Λ.boxLinks)
  · simp only [hl, ↓reduceDIte]
    exact continuous_const

lemma continuous_plaquetteHolonomy_box {N : ℕ} {Λ : SymmetricBox} (p : Plaquette) :
    Continuous (fun U : FiniteBoxConfig N Λ => plaquetteHolonomy (extendBoxConfig U) p) := by
  unfold plaquetteHolonomy
  have h1 := continuous_extendBoxConfig_apply (N := N) (Λ := Λ) ⟨p.site, p.dir1⟩
  have h2 := continuous_extendBoxConfig_apply (N := N) (Λ := Λ) ⟨shiftSite p.site p.dir1, p.dir2⟩
  have h3 := continuous_extendBoxConfig_apply (N := N) (Λ := Λ) ⟨shiftSite p.site p.dir2, p.dir1⟩
  have h4 := continuous_extendBoxConfig_apply (N := N) (Λ := Λ) ⟨p.site, p.dir2⟩
  exact ((h1.mul h2).mul h3.inv).mul h4.inv

lemma continuous_twistedPlaquetteDensity_box {N : ℕ} (hN : 1 ≤ N) {Λ : SymmetricBox}
    (Z : Plaquette → ℤ) (p : Plaquette) :
    Continuous (fun U : FiniteBoxConfig N Λ =>
      twistedPlaquetteDensity hN Z (extendBoxConfig U) p) := by
  unfold twistedPlaquetteDensity
  have hhol : Continuous (fun U : FiniteBoxConfig N Λ =>
      (centerElement N hN (Z p) * plaquetteHolonomy (extendBoxConfig U) p).1) :=
    continuous_subtype_val.comp (continuous_const.mul (continuous_plaquetteHolonomy_box p))
  have htr : Continuous (fun U : FiniteBoxConfig N Λ =>
      Matrix.trace (centerElement N hN (Z p) * plaquetteHolonomy (extendBoxConfig U) p).1) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hhol)
  exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp htr))

lemma continuous_twistedWilsonAction_box {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (Z : Plaquette → ℤ) :
    Continuous (fun U : FiniteBoxConfig N Λ =>
      twistedWilsonAction hN β Λ.boxPlaquettes Z (extendBoxConfig U)) := by
  unfold twistedWilsonAction
  exact continuous_const.mul
    (continuous_finsetSum Λ.boxPlaquettes fun p _ =>
      continuous_twistedPlaquetteDensity_box hN Z p)

theorem continuous_twistedBoxWeight {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (Z : Plaquette → ℤ) :
    Continuous (twistedBoxWeight hN β Λ Z) :=
  Real.continuous_exp.comp (continuous_twistedWilsonAction_box hN β Λ Z).neg

theorem integrable_twistedBoxWeight {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (Z : Plaquette → ℤ) :
    Integrable (twistedBoxWeight hN β Λ Z)
      (MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
  (continuous_twistedBoxWeight hN β Λ Z).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Left-multiplication on each box link by `centerElement N hN (c l)` preserves the
    product Haar probability measure `Measure.pi (fun _ => sunHaarMeasure N)`. -/
theorem measurePreserving_finiteCenterShift {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox)
    (c : Link → ℤ) :
    MeasurePreserving (finiteCenterShift hN (Λ := Λ) c)
      (MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))
      (MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
    (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
    (f := fun l : Λ.boxLinks => fun u : SUN N => centerElement N hN (c l.1) * u)
    (fun l => MeasureTheory.measurePreserving_mul_left
      (SUNHaar.sunHaarMeasure N) (centerElement N hN (c l.1)))

/-- **Cohomological Invariance of the 't Hooft Twisted Partition Function**:
    shifting the center-vortex twist field `Z` by any coboundary `δc` leaves `Z_{Λ, β}(Z)`
    strictly unchanged (`Z_{Λ, β}(Z + δc) = Z_{Λ, β}(Z)`). -/
theorem twistedBoxPartitionFn_add_coboundary {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (Z : Plaquette → ℤ) (c : Link → ℤ) :
    twistedBoxPartitionFn hN β Λ (fun p => Z p + linkCoboundary c p) =
      twistedBoxPartitionFn hN β Λ Z := by
  unfold twistedBoxPartitionFn
  let μ := MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
  change ∫ U, twistedBoxWeight hN β Λ (fun p => Z p + linkCoboundary c p) U ∂μ =
    ∫ U, twistedBoxWeight hN β Λ Z U ∂μ
  simp_rw [twistedBoxWeight_add_coboundary hN β Λ Z c]
  have hmp : MeasurePreserving (finiteCenterShift hN (Λ := Λ) c) μ μ :=
    measurePreserving_finiteCenterShift hN Λ c
  have haesm : AEStronglyMeasurable (twistedBoxWeight hN β Λ Z) μ :=
    (continuous_twistedBoxWeight hN β Λ Z).aestronglyMeasurable
  calc ∫ U, twistedBoxWeight hN β Λ Z (finiteCenterShift hN c U) ∂μ
      = ∫ U, twistedBoxWeight hN β Λ Z U ∂(Measure.map (finiteCenterShift hN c) μ) :=
          (MeasureTheory.integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm
    _ = ∫ U, twistedBoxWeight hN β Λ Z U ∂μ := by rw [hmp.map_eq]

/-- **Exact Coboundary Invariance of the 't Hooft Twisted Partition Function**:
    for any link-center field `c : Link → ℤ`, `Z_{Λ, β}(δc) = Z_{Λ, β}` (the untwisted
    canonical Wilson partition function `boxWilsonPartitionFn`). -/
theorem twistedBoxPartitionFn_coboundary {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (c : Link → ℤ) :
    twistedBoxPartitionFn hN β Λ (linkCoboundary c) =
      boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ := by
  have hfun : linkCoboundary c = fun p => (0 : ℤ) + linkCoboundary c p := by
    funext p
    simp
  rw [hfun, twistedBoxPartitionFn_add_coboundary hN β Λ (fun _ => 0) c,
    twistedBoxPartitionFn_zero]

/-- `ℤ_N` cohomology factorization: `twistedBoxPartitionFn` depends only on `Z mod N` on
    `Λ.boxPlaquettes`. -/
theorem twistedBoxPartitionFn_congr_modEq {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    {Z₁ Z₂ : Plaquette → ℤ}
    (hZ : ∀ p ∈ Λ.boxPlaquettes, Z₁ p ≡ Z₂ p [ZMOD (N : ℤ)]) :
    twistedBoxPartitionFn hN β Λ Z₁ = twistedBoxPartitionFn hN β Λ Z₂ := by
  unfold twistedBoxPartitionFn
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  unfold twistedBoxWeight twistedWilsonAction
  apply congrArg Real.exp
  apply congrArg Neg.neg
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold twistedPlaquetteDensity
  rw [centerElement_eq_of_modEq N hN (hZ p hp)]

/-! ## 3. 't Hooft Center-Vortex Linking Phase Factorization & Discrete 2D Stokes' Theorem -/

/-- Accumulated integer center-vortex link charge along a positive walk of length `k`
    starting at `x` in direction `μ`. -/
def walkCenterFlux (c : Link → ℤ) (x : Site) (μ : Fin 4) : ℕ → ℤ
  | 0 => 0
  | k + 1 => walkCenterFlux c x μ k + c ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩

lemma walkCenterFlux_eq_sum (c : Link → ℤ) (x : Site) (μ : Fin 4) :
    ∀ k : ℕ,
      walkCenterFlux c x μ k =
        ∑ j ∈ Finset.range k, c ⟨fun ν => x ν + (j : ℤ) * unitStep μ ν, μ⟩
  | 0 => by simp [walkCenterFlux]
  | k + 1 => by
      rw [walkCenterFlux, walkCenterFlux_eq_sum c x μ k, Finset.sum_range_succ]

/-- Positive lattice parallel transport under `centerShiftConfig` acquires the exact
    accumulated center element `centerElement N hN (walkCenterFlux c x μ k)`. -/
lemma walkPositive_centerShiftConfig {N : ℕ} (hN : 1 ≤ N) (c : Link → ℤ)
    (U : GaugeConfig N) (x : Site) (μ : Fin 4) :
    ∀ k : ℕ,
      walkPositive (centerShiftConfig hN c U) x μ k =
        centerElement N hN (walkCenterFlux c x μ k) * walkPositive U x μ k
  | 0 => by simp [walkPositive, walkCenterFlux]
  | k + 1 => by
      have ih := walkPositive_centerShiftConfig hN c U x μ k
      simp only [walkPositive, walkCenterFlux, centerShiftConfig, ih]
      calc (centerElement N hN (walkCenterFlux c x μ k) * walkPositive U x μ k) *
            (centerElement N hN (c ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩) *
              U ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩)
          = centerElement N hN (walkCenterFlux c x μ k) *
              (walkPositive U x μ k *
                centerElement N hN (c ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩)) *
              U ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩ := by
                simp only [mul_assoc]
        _ = centerElement N hN (walkCenterFlux c x μ k) *
              (centerElement N hN (c ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩) *
                walkPositive U x μ k) *
              U ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩ := by
                rw [← centerElement_mul_comm N hN _ (walkPositive U x μ k)]
        _ = (centerElement N hN (walkCenterFlux c x μ k) *
              centerElement N hN (c ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩)) *
              (walkPositive U x μ k * U ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩) := by
                simp only [mul_assoc]
        _ = centerElement N hN
              (walkCenterFlux c x μ k + c ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩) *
              (walkPositive U x μ k * U ⟨fun ν => x ν + (k : ℤ) * unitStep μ ν, μ⟩) := by
                rw [← centerElement_add]

/-- Total integer center-vortex flux piercing the oriented `R × T` rectangular Wilson loop
    in the `(μ, 0)` plane starting at site `x`. -/
def rectLoopCenterFlux (c : Link → ℤ) (x : Site) (μ : Fin 4) (R T : ℕ) : ℤ :=
  let xR : Site := fun ν => x ν + (R : ℤ) * unitStep μ ν
  let xT : Site := fun ν => x ν + (T : ℤ) * unitStep 0 ν
  walkCenterFlux c x μ R +
    walkCenterFlux c xR 0 T -
    walkCenterFlux c xT μ R -
    walkCenterFlux c x 0 T

/-- **Exact 't Hooft Center-Vortex Linking Phase Factorization**:
    shifting the gauge configuration by a center-vortex link field `c : Link → ℤ` multiplies
    any `R × T` rectangular Wilson loop trace by the exact `ℤ_N` linking phase
    `centerPhase N (rectLoopCenterFlux c x μ R T)`. -/
theorem rectangularWilsonLoop_centerShiftConfig {N : ℕ} (hN : 1 ≤ N) (c : Link → ℤ)
    (U : GaugeConfig N) (x : Site) (μ : Fin 4) (R T : ℕ) :
    rectangularWilsonLoop (centerShiftConfig hN c U) x μ R T =
      centerPhase N (rectLoopCenterFlux c x μ R T) * rectangularWilsonLoop U x μ R T := by
  unfold rectangularWilsonLoop rectLoopCenterFlux
  dsimp only
  rw [walkPositive_centerShiftConfig hN c U x μ R,
    walkPositive_centerShiftConfig hN c U (fun ν => x ν + (R : ℤ) * unitStep μ ν) 0 T,
    walkPositive_centerShiftConfig hN c U (fun ν => x ν + (T : ℤ) * unitStep 0 ν) μ R,
    walkPositive_centerShiftConfig hN c U x 0 T,
    centerElement_inv_mul, centerElement_inv_mul, mul_four_centerElement]
  have hflux :
      walkCenterFlux c x μ R +
          walkCenterFlux c (fun ν => x ν + (R : ℤ) * unitStep μ ν) 0 T +
          -walkCenterFlux c (fun ν => x ν + (T : ℤ) * unitStep 0 ν) μ R +
          -walkCenterFlux c x 0 T =
        walkCenterFlux c x μ R +
          walkCenterFlux c (fun ν => x ν + (R : ℤ) * unitStep μ ν) 0 T -
          walkCenterFlux c (fun ν => x ν + (T : ℤ) * unitStep 0 ν) μ R -
          walkCenterFlux c x 0 T := by ring
  rw [hflux, trace_centerElement_mul]

/-- Lattice site at offset `(r, t)` inside the `R × T` rectangle spanning directions `(μ, 0)`. -/
def rectSite (x : Site) (μ : Fin 4) (r t : ℕ) : Site :=
  fun ν => x ν + (r : ℤ) * unitStep μ ν + (t : ℤ) * unitStep 0 ν

/-- Elementary `(μ, 0)` plaquette at offset `(r, t)` inside the `R × T` rectangular surface. -/
def rectPlaquette (x : Site) (μ : Fin 4) (hμ : μ ≠ 0) (r t : ℕ) : Plaquette :=
  ⟨rectSite x μ r t, μ, 0, hμ⟩

private lemma shiftSite_rectSite_dir1 (x : Site) (μ : Fin 4) (r t : ℕ) :
    shiftSite (rectSite x μ r t) μ = rectSite x μ (r + 1) t := by
  funext ν
  simp [shiftSite, rectSite, Nat.cast_add]
  ring

private lemma shiftSite_rectSite_dir2 (x : Site) (μ : Fin 4) (r t : ℕ) :
    shiftSite (rectSite x μ r t) 0 = rectSite x μ r (t + 1) := by
  funext ν
  simp [shiftSite, rectSite, Nat.cast_add]
  ring

private lemma rectSite_zero_right (x : Site) (μ : Fin 4) (r : ℕ) :
    rectSite x μ r 0 = fun ν => x ν + (r : ℤ) * unitStep μ ν := by
  funext ν
  simp [rectSite]

private lemma rectSite_zero_left (x : Site) (μ : Fin 4) (t : ℕ) :
    rectSite x μ 0 t = fun ν => x ν + (t : ℤ) * unitStep 0 ν := by
  funext ν
  simp [rectSite]

private lemma rectSite_T (x : Site) (μ : Fin 4) (r T : ℕ) :
    rectSite x μ r T =
      fun ν => (fun ν' => x ν' + (T : ℤ) * unitStep 0 ν') ν + (r : ℤ) * unitStep μ ν := by
  funext ν
  simp [rectSite]
  ring

private lemma rectSite_R (x : Site) (μ : Fin 4) (R t : ℕ) :
    rectSite x μ R t =
      fun ν => (fun ν' => x ν' + (R : ℤ) * unitStep μ ν') ν + (t : ℤ) * unitStep 0 ν := by
  funext ν
  simp [rectSite]

/-- **Discrete 2D Stokes' Theorem for Center-Vortex Flux**:
    the boundary linking flux `rectLoopCenterFlux c x μ R T` equals the exact surface sum
    of the coboundary `linkCoboundary c` over all `R × T` elementary plaquettes piercing
    the rectangular Wilson loop. -/
theorem rectLoopCenterFlux_eq_sum_coboundary (c : Link → ℤ) (x : Site) (μ : Fin 4)
    (hμ : μ ≠ 0) (R T : ℕ) :
    rectLoopCenterFlux c x μ R T =
      ∑ r ∈ Finset.range R, ∑ t ∈ Finset.range T,
        linkCoboundary c (rectPlaquette x μ hμ r t) := by
  have hterm : ∀ r t : ℕ,
      linkCoboundary c (rectPlaquette x μ hμ r t) =
        (c ⟨rectSite x μ (r + 1) t, 0⟩ - c ⟨rectSite x μ r t, 0⟩) -
        (c ⟨rectSite x μ r (t + 1), μ⟩ - c ⟨rectSite x μ r t, μ⟩) := by
    intro r t
    simp only [linkCoboundary, rectPlaquette, shiftSite_rectSite_dir1, shiftSite_rectSite_dir2]
    ring
  have hsplit :
      (∑ r ∈ Finset.range R, ∑ t ∈ Finset.range T,
          linkCoboundary c (rectPlaquette x μ hμ r t)) =
        (∑ r ∈ Finset.range R, ∑ t ∈ Finset.range T,
          (c ⟨rectSite x μ (r + 1) t, 0⟩ - c ⟨rectSite x μ r t, 0⟩)) -
        (∑ r ∈ Finset.range R, ∑ t ∈ Finset.range T,
          (c ⟨rectSite x μ r (t + 1), μ⟩ - c ⟨rectSite x μ r t, μ⟩)) := by
    calc ∑ r ∈ Finset.range R, ∑ t ∈ Finset.range T,
            linkCoboundary c (rectPlaquette x μ hμ r t)
        = ∑ r ∈ Finset.range R,
            ((∑ t ∈ Finset.range T, (c ⟨rectSite x μ (r + 1) t, 0⟩ - c ⟨rectSite x μ r t, 0⟩)) -
             (∑ t ∈ Finset.range T, (c ⟨rectSite x μ r (t + 1), μ⟩ - c ⟨rectSite x μ r t, μ⟩))) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp_rw [hterm r]
              exact Finset.sum_sub_distrib _ _
      _ = (∑ r ∈ Finset.range R, ∑ t ∈ Finset.range T,
            (c ⟨rectSite x μ (r + 1) t, 0⟩ - c ⟨rectSite x μ r t, 0⟩)) -
          (∑ r ∈ Finset.range R, ∑ t ∈ Finset.range T,
            (c ⟨rectSite x μ r (t + 1), μ⟩ - c ⟨rectSite x μ r t, μ⟩)) :=
          Finset.sum_sub_distrib _ _
  have h1 :
      (∑ r ∈ Finset.range R, ∑ t ∈ Finset.range T,
          (c ⟨rectSite x μ (r + 1) t, 0⟩ - c ⟨rectSite x μ r t, 0⟩)) =
        walkCenterFlux c (fun ν => x ν + (R : ℤ) * unitStep μ ν) 0 T -
          walkCenterFlux c x 0 T := by
    rw [Finset.sum_comm]
    have htele : ∀ t : ℕ,
        (∑ r ∈ Finset.range R, (c ⟨rectSite x μ (r + 1) t, 0⟩ - c ⟨rectSite x μ r t, 0⟩)) =
          c ⟨rectSite x μ R t, 0⟩ - c ⟨rectSite x μ 0 t, 0⟩ := fun t =>
      Finset.sum_range_sub (fun r => c ⟨rectSite x μ r t, 0⟩) R
    simp_rw [htele]
    rw [Finset.sum_sub_distrib, walkCenterFlux_eq_sum, walkCenterFlux_eq_sum]
    simp only [rectSite_R, Nat.cast_zero, zero_mul, add_zero]
  have h2 :
      (∑ r ∈ Finset.range R, ∑ t ∈ Finset.range T,
          (c ⟨rectSite x μ r (t + 1), μ⟩ - c ⟨rectSite x μ r t, μ⟩)) =
        walkCenterFlux c (fun ν => x ν + (T : ℤ) * unitStep 0 ν) μ R -
          walkCenterFlux c x μ R := by
    have htele : ∀ r : ℕ,
        (∑ t ∈ Finset.range T, (c ⟨rectSite x μ r (t + 1), μ⟩ - c ⟨rectSite x μ r t, μ⟩)) =
          c ⟨rectSite x μ r T, μ⟩ - c ⟨rectSite x μ r 0, μ⟩ := fun r =>
      Finset.sum_range_sub (fun t => c ⟨rectSite x μ r t, μ⟩) T
    simp_rw [htele]
    rw [Finset.sum_sub_distrib, walkCenterFlux_eq_sum, walkCenterFlux_eq_sum]
    simp only [rectSite_T, Nat.cast_zero, zero_mul, add_zero]
  rw [hsplit, h1, h2]
  unfold rectLoopCenterFlux
  ring

/-! ## 4. Strict Positivity & Uniform Bounds on the Twisted Partition Function -/

private lemma re_mul_star_eq (z : ℂ) : (z * star z).re = z.re ^ 2 + z.im ^ 2 := by
  simp [star, Complex.mul_re]
  ring

/-- Trace bound on `SU(N)`: every `A ∈ SU(N)` satisfies `-N ≤ Re Tr(A) ≤ N`. -/
lemma sun_trace_re_bounds {N : ℕ} (A : SUN N) :
    -(N : ℝ) ≤ (Matrix.trace A.1).re ∧ (Matrix.trace A.1).re ≤ (N : ℝ) := by
  have hU : A.1 * star A.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_specialUnitaryGroup_iff).mp A.2).1
  have hdiag : ∀ i : Fin N, -1 ≤ (A.1 i i).re ∧ (A.1 i i).re ≤ 1 := by
    intro i
    have hii : (A.1 * star A.1) i i = 1 := by
      rw [hU]
      simp
    have hsum : (∑ j : Fin N, (A.1 i j * star (A.1 i j)).re) = 1 := by
      have hre := congrArg Complex.re hii
      simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum] using hre
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ (A.1 i j * star (A.1 i j)).re := by
      intro j _
      rw [re_mul_star_eq]
      positivity
    have hle1 : (A.1 i i * star (A.1 i i)).re ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum hnonneg (Finset.mem_univ i)
    rw [re_mul_star_eq] at hle1
    have hsq : (A.1 i i).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (A.1 i i).im]
    constructor <;> nlinarith
  have htr : (Matrix.trace A.1).re = ∑ i : Fin N, (A.1 i i).re := by
    simp [Matrix.trace, Complex.re_sum]
  rw [htr]
  have hlower : (∑ _i : Fin N, (-1 : ℝ)) ≤ ∑ i : Fin N, (A.1 i i).re :=
    Finset.sum_le_sum fun i _ => (hdiag i).1
  have hupper : (∑ i : Fin N, (A.1 i i).re) ≤ ∑ _i : Fin N, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => (hdiag i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one,
    mul_one] at hlower hupper
  exact ⟨hlower, hupper⟩

/-- Pointwise bounds `0 ≤ s_p^Z(U) ≤ 2` on the center-vortex twisted plaquette density,
    valid for every center twist `Z : Plaquette → ℤ` because `z_{Z(p)} U_p ∈ SU(N)`. -/
theorem twistedPlaquetteDensity_bounds {N : ℕ} (hN : 1 ≤ N) (Z : Plaquette → ℤ)
    (U : GaugeConfig N) (p : Plaquette) :
    0 ≤ twistedPlaquetteDensity hN Z U p ∧ twistedPlaquetteDensity hN Z U p ≤ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hlow, hhigh⟩ := sun_trace_re_bounds (centerElement N hN (Z p) * plaquetteHolonomy U p)
  unfold twistedPlaquetteDensity
  have h1 : (1 : ℝ) / (N : ℝ) *
      (Matrix.trace (centerElement N hN (Z p) * plaquetteHolonomy U p).1).re ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hNpos]
    linarith
  have h2 : -1 ≤ (1 : ℝ) / (N : ℝ) *
      (Matrix.trace (centerElement N hN (Z p) * plaquetteHolonomy U p).1).re := by
    rw [one_div, le_inv_mul_iff₀ hNpos]
    linarith
  constructor <;> linarith

/-- Pointwise Boltzmann weight bounds `exp(-2 β |P_Λ|) ≤ exp(-S_W^Z) ≤ 1` for `β ≥ 0`. -/
theorem twistedBoxWeight_bounds {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (hβ : 0 ≤ β)
    (Λ : SymmetricBox) (Z : Plaquette → ℤ) (U : FiniteBoxConfig N Λ) :
    Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) ≤ twistedBoxWeight hN β Λ Z U ∧
      twistedBoxWeight hN β Λ Z U ≤ 1 := by
  have hsum_nonneg :
      0 ≤ ∑ p ∈ Λ.boxPlaquettes, twistedPlaquetteDensity hN Z (extendBoxConfig U) p :=
    Finset.sum_nonneg fun p _ => (twistedPlaquetteDensity_bounds hN Z (extendBoxConfig U) p).1
  have hsum_le :
      (∑ p ∈ Λ.boxPlaquettes, twistedPlaquetteDensity hN Z (extendBoxConfig U) p) ≤
        2 * (Λ.boxPlaquettes.card : ℝ) := by
    calc ∑ p ∈ Λ.boxPlaquettes, twistedPlaquetteDensity hN Z (extendBoxConfig U) p
        ≤ ∑ _p ∈ Λ.boxPlaquettes, (2 : ℝ) :=
          Finset.sum_le_sum fun p _ =>
            (twistedPlaquetteDensity_bounds hN Z (extendBoxConfig U) p).2
      _ = (Λ.boxPlaquettes.card : ℝ) * 2 := by simp [nsmul_eq_mul]
      _ = 2 * (Λ.boxPlaquettes.card : ℝ) := by ring
  have hact_nonneg : 0 ≤ twistedWilsonAction hN β Λ.boxPlaquettes Z (extendBoxConfig U) :=
    mul_nonneg hβ hsum_nonneg
  have hact_le :
      twistedWilsonAction hN β Λ.boxPlaquettes Z (extendBoxConfig U) ≤
        2 * β * (Λ.boxPlaquettes.card : ℝ) := by
    unfold twistedWilsonAction
    have hmul := mul_le_mul_of_nonneg_left hsum_le hβ
    linarith
  constructor
  · unfold twistedBoxWeight
    exact Real.exp_le_exp.mpr (by linarith)
  · unfold twistedBoxWeight
    calc Real.exp (-twistedWilsonAction hN β Λ.boxPlaquettes Z (extendBoxConfig U))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero

/-- **Uniform Exponential Bounds and Strict Positivity of the 't Hooft Twisted Partition Function**:
    for every `N ≥ 1`, `β ≥ 0`, symmetric box `Λ`, and center twist `Z : Plaquette → ℤ`,
    `exp(-2 β |P_Λ|) ≤ Z_{Λ, β}(Z) ≤ 1` and in particular `0 < Z_{Λ, β}(Z)`. -/
theorem twistedBoxPartitionFn_bounds {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (hβ : 0 ≤ β)
    (Λ : SymmetricBox) (Z : Plaquette → ℤ) :
    Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) ≤ twistedBoxPartitionFn hN β Λ Z ∧
      twistedBoxPartitionFn hN β Λ Z ≤ 1 ∧
      0 < twistedBoxPartitionFn hN β Λ Z := by
  let μ := MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
  have : IsProbabilityMeasure μ :=
    SUNHaar.instIsProbabilityMeasure_finiteLatticeHaarMeasure N Λ.boxLinks
  have hint : Integrable (twistedBoxWeight hN β Λ Z) μ :=
    integrable_twistedBoxWeight hN β Λ Z
  have hlow : Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) ≤ twistedBoxPartitionFn hN β Λ Z := by
    have hle := integral_mono (integrable_const (Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ))))
      hint (fun U => (twistedBoxWeight_bounds hN β hβ Λ Z U).1)
    simpa [twistedBoxPartitionFn, μ, integral_const] using hle
  have hhigh : twistedBoxPartitionFn hN β Λ Z ≤ 1 := by
    have hle := integral_mono hint (integrable_const (1 : ℝ))
      (fun U => (twistedBoxWeight_bounds hN β hβ Λ Z U).2)
    simpa [twistedBoxPartitionFn, μ, integral_const] using hle
  have hpos : 0 < twistedBoxPartitionFn hN β Λ Z :=
    lt_of_lt_of_le (Real.exp_pos _) hlow
  exact ⟨hlow, hhigh, hpos⟩

/-- The 't Hooft disorder ratio `D_{Λ, β}(Z) = Z_{Λ, β}(Z) / Z_{Λ, β}(0) = exp(-F_vortex(Z))`. -/
def thooftDisorderRatio {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox)
    (Z : Plaquette → ℤ) : ℝ :=
  twistedBoxPartitionFn hN β Λ Z / boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ

/-- Any coboundary center twist has trivial 't Hooft disorder ratio `D_{Λ, β}(δc) = 1`
    (zero center-vortex free energy). -/
theorem thooftDisorderRatio_coboundary {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (hβ : 0 ≤ β)
    (Λ : SymmetricBox) (c : Link → ℤ) :
    thooftDisorderRatio hN β Λ (linkCoboundary c) = 1 := by
  unfold thooftDisorderRatio
  rw [twistedBoxPartitionFn_coboundary hN β Λ c]
  have hpos : 0 < boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ := by
    rw [← twistedBoxPartitionFn_zero hN β Λ]
    exact (twistedBoxPartitionFn_bounds hN β hβ Λ (fun _ => 0)).2.2
  exact div_self hpos.ne'

/-- Strict positivity and uniform two-sided exponential bounds on the 't Hooft disorder ratio. -/
theorem thooftDisorderRatio_bounds {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (hβ : 0 ≤ β)
    (Λ : SymmetricBox) (Z : Plaquette → ℤ) :
    0 < thooftDisorderRatio hN β Λ Z ∧
      Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) ≤ thooftDisorderRatio hN β Λ Z ∧
      thooftDisorderRatio hN β Λ Z ≤ Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) := by
  obtain ⟨hZlow, hZhigh, hZpos⟩ := twistedBoxPartitionFn_bounds hN β hβ Λ Z
  obtain ⟨h0low, h0high, h0pos⟩ := twistedBoxPartitionFn_bounds hN β hβ Λ (fun _ => 0)
  rw [twistedBoxPartitionFn_zero] at h0low h0high h0pos
  unfold thooftDisorderRatio
  refine ⟨div_pos hZpos h0pos, ?_, ?_⟩
  · rw [le_div_iff₀ h0pos]
    calc Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) *
          boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ
        ≤ Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h0high (Real.exp_pos _).le
      _ = Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) := mul_one _
      _ ≤ twistedBoxPartitionFn hN β Λ Z := hZlow
  · rw [div_le_iff₀ h0pos]
    have hmul : Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
        Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    calc twistedBoxPartitionFn hN β Λ Z
        ≤ 1 := hZhigh
      _ = Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
            Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) := hmul.symm
      _ ≤ Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
            boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ :=
          mul_le_mul_of_nonneg_left h0low (Real.exp_pos _).le

/-! ## 5. Canonical Gap Statements (`YM-V01` and `YM-V02`) -/

/-- **Gap YM-V01**: `ℤ_N` Center-Vortex Group Structure, Twisted Wilson Gauge Invariance,
    and Exact Coboundary Invariance of the 't Hooft Twisted Partition Function. -/
def Stmt_CenterVortexTwistInvariance : Prop :=
  (∀ (N : ℕ), 1 ≤ N → ∀ (k : ℤ),
    centerPhase N k • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
  (∀ (N : ℕ) (hN : 1 ≤ N) (j k : ℤ) (U : SUN N),
    centerElement N hN k * U = U * centerElement N hN k ∧
    centerElement N hN (j + k) = centerElement N hN j * centerElement N hN k ∧
    centerElement N hN (k + (N : ℤ)) = centerElement N hN k) ∧
  (∀ (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (Λ : Finset Plaquette) (Z : Plaquette → ℤ)
      (g : GaugeTransform N) (U : GaugeConfig N),
    twistedWilsonAction hN β Λ Z (gaugeAct g U) = twistedWilsonAction hN β Λ Z U) ∧
  (∀ (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox) (Z : Plaquette → ℤ) (c : Link → ℤ),
    twistedBoxPartitionFn hN β Λ (fun p => Z p + linkCoboundary c p) =
      twistedBoxPartitionFn hN β Λ Z) ∧
  (∀ (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (Λ : SymmetricBox) (c : Link → ℤ),
    twistedBoxPartitionFn hN β Λ (linkCoboundary c) =
      boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)

theorem center_vortex_twist_invariance : Stmt_CenterVortexTwistInvariance := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hN k
    exact centerMatrix_mem_specialUnitaryGroup N hN k
  · intro N hN j k U
    exact ⟨centerElement_mul_comm N hN k U,
      centerElement_add N hN j k,
      centerElement_add_N N hN k⟩
  · intro N hN β Λ Z g U
    exact twistedWilsonAction_gaugeInv hN β Λ Z g U
  · intro N hN β Λ Z c
    exact twistedBoxPartitionFn_add_coboundary hN β Λ Z c
  · intro N hN β Λ c
    exact twistedBoxPartitionFn_coboundary hN β Λ c

/-- **Gap YM-V02**: Exact 't Hooft Center-Vortex Linking Phase Factorization of Rectangular
    Wilson Loops, Discrete 2D Stokes' Flux Theorem, and Uniform Positivity & Bounds on the
    Twisted Partition Function. -/
def Stmt_CenterVortexWilsonFactorization : Prop :=
  (∀ (N : ℕ) (hN : 1 ≤ N) (c : Link → ℤ) (U : GaugeConfig N)
      (x : Site) (μ : Fin 4) (R T : ℕ),
    rectangularWilsonLoop (centerShiftConfig hN c U) x μ R T =
      centerPhase N (rectLoopCenterFlux c x μ R T) * rectangularWilsonLoop U x μ R T) ∧
  (∀ (c : Link → ℤ) (x : Site) (μ : Fin 4) (hμ : μ ≠ 0) (R T : ℕ),
    rectLoopCenterFlux c x μ R T =
      ∑ r ∈ Finset.range R, ∑ t ∈ Finset.range T,
        linkCoboundary c (rectPlaquette x μ hμ r t)) ∧
  (∀ (N : ℕ) (hN : 1 ≤ N) (β : ℝ), 0 ≤ β →
    ∀ (Λ : SymmetricBox) (Z : Plaquette → ℤ),
      Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) ≤ twistedBoxPartitionFn hN β Λ Z ∧
      twistedBoxPartitionFn hN β Λ Z ≤ 1 ∧
      0 < twistedBoxPartitionFn hN β Λ Z)

theorem center_vortex_wilson_factorization : Stmt_CenterVortexWilsonFactorization := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN c U x μ R T
    exact rectangularWilsonLoop_centerShiftConfig hN c U x μ R T
  · intro c x μ hμ R T
    exact rectLoopCenterFlux_eq_sum_coboundary c x μ hμ R T
  · intro N hN β hβ Λ Z
    exact twistedBoxPartitionFn_bounds hN β hβ Λ Z

end YangMillsMassGap.Research.CenterVortices
