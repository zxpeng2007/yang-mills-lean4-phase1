import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.WeingartenSUN
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral

/-!
# YangMillsMassGap.Research.CharacterExpansion — `SU(N)` Character Moments & Mayer Expansion

This research module develops the concrete strong-coupling character and Mayer polymer
expansion engine on the canonical `SU(N)` Haar probability measure `SUNHaar.sunHaarMeasure N`
and finite time-reflection-symmetric 4D boxes `SymmetricBox`:

1. **Single-Plaquette `SU(N)` Character Bounds (`YM-CH01`)**:
   - Exact vanishing of the fundamental character integral:
     `∫ U : SUN N, Matrix.trace U.1 ∂(sunHaarMeasure N) = 0`.
   - Exact `L²`-normalization of the fundamental character:
     `∫ U : SUN N, Matrix.trace U.1 * star (Matrix.trace U.1) ∂(sunHaarMeasure N) = 1`.
   - Exact `O(β)` decay of the normalized 1-plaquette Wilson Boltzmann expectation:
     `0 < ∫ w_β dU` and `‖(∫ w_β dU)⁻¹ * ∫ w_β(U) Tr(U) dU‖ ≤ 2 N β exp(2 β)`.

2. **Finite-Volume Plaquette Mayer Expansion & Free-Link Haar Vanishing (`YM-CH02`)**:
   - Mayer plaquette activity `mayerActivity β p U = exp(-β s_p(U)) - 1` with exact
     uniform bound `|mayerActivity β p U| ≤ 2 β` for `N ≥ 2` and `β ≥ 0`.
   - Exact finite-volume Mayer polymer expansion of `boxWilsonWeight β Λ U` over
     `Λ.boxPlaquettes.powerset`.
   - Exact single-link Haar factorization on `FiniteBoxConfig N Λ`, yielding both the
     **Free-Link Haar Vanishing Rule** (`∫ G(U) Tr(A U_{l₀} B) dμ = 0` whenever `G` is
     independent of `U_{l₀}`) and the single-link Weingarten gluing identity on `SymmetricBox`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.WeingartenSUN

namespace YangMillsMassGap.Research.CharacterExpansion

/-! ## 1. Elementary Real & `SU(N)` Trace Bounds -/

/-- For every `x ≥ 0`, `|exp(-x) - 1| ≤ x`. -/
lemma abs_exp_neg_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1| ≤ x := by
  have h1 : Real.exp (-x) ≤ 1 := by
    calc Real.exp (-x) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have h2 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For any `U ∈ SU(N)`, `‖Tr(U)‖ ≤ N`. -/
lemma norm_trace_le_dim {N : ℕ} (U : SUN N) :
    ‖Matrix.trace U.1‖ ≤ (N : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  calc ‖∑ i : Fin N, U.1 i i‖
      ≤ ∑ i : Fin N, ‖U.1 i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_le_one U i i
    _ = (N : ℝ) := by simp

/-- For any `U ∈ SU(N)`, `|Re Tr(U)| ≤ N`. -/
lemma abs_re_trace_le_dim {N : ℕ} (U : SUN N) :
    |(Matrix.trace U.1).re| ≤ (N : ℝ) :=
  le_trans (Complex.abs_re_le_norm _) (norm_trace_le_dim U)

/-- Single-plaquette Wilson action density `s(U) = 1 - (1 / N) Re Tr(U)` on `SU(N)`. -/
def singlePlaquetteDensity {N : ℕ} (U : SUN N) : ℝ :=
  1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U.1).re

/-- Single-plaquette Wilson Boltzmann weight `w_β(U) = exp(-β (1 - (1 / N) Re Tr(U)))`. -/
def singlePlaquetteWeight {N : ℕ} (β : ℝ) (U : SUN N) : ℝ :=
  Real.exp (-β * singlePlaquetteDensity U)

/-- For `N ≥ 1`, the single-plaquette Wilson action density lies in `[0, 2]`. -/
lemma singlePlaquetteDensity_bounds {N : ℕ} (hN : 1 ≤ N) (U : SUN N) :
    0 ≤ singlePlaquetteDensity U ∧ singlePlaquetteDensity U ≤ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hre := abs_le.mp (abs_re_trace_le_dim U)
  unfold singlePlaquetteDensity
  have hlow : -1 ≤ ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U.1).re := by
    rw [one_div, le_inv_mul_iff₀ hNpos]
    linarith
  have hhigh : ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U.1).re ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hNpos]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- For `N ≥ 1` and `β ≥ 0`, `exp(-2 β) ≤ singlePlaquetteWeight β U ≤ 1`. -/
lemma singlePlaquetteWeight_bounds {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (U : SUN N) :
    Real.exp (-2 * β) ≤ singlePlaquetteWeight β U ∧ singlePlaquetteWeight β U ≤ 1 := by
  obtain ⟨h0, h2⟩ := singlePlaquetteDensity_bounds hN U
  unfold singlePlaquetteWeight
  have hmul_nonneg : 0 ≤ β * singlePlaquetteDensity U := mul_nonneg hβ h0
  have hmul_le : β * singlePlaquetteDensity U ≤ 2 * β := by nlinarith
  constructor
  · exact Real.exp_le_exp.mpr (by linarith)
  · calc Real.exp (-β * singlePlaquetteDensity U)
        ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero

/-- For `N ≥ 1` and `β ≥ 0`, `|singlePlaquetteWeight β U - 1| ≤ 2 β`. -/
lemma abs_singlePlaquetteWeight_sub_one_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (U : SUN N) :
    |singlePlaquetteWeight β U - 1| ≤ 2 * β := by
  obtain ⟨h0, h2⟩ := singlePlaquetteDensity_bounds hN U
  have hx : 0 ≤ β * singlePlaquetteDensity U := mul_nonneg hβ h0
  have hx_le : β * singlePlaquetteDensity U ≤ 2 * β := by nlinarith
  unfold singlePlaquetteWeight
  have harg : -β * singlePlaquetteDensity U = -(β * singlePlaquetteDensity U) := by ring
  rw [harg]
  exact le_trans (abs_exp_neg_sub_one_le hx) hx_le

/-! ## 2. Continuity & Integrability of Fundamental Character and Weight -/

/-- Continuity of `U ↦ Tr(U)` on `SUN N`. -/
lemma continuous_trace_sun (N : ℕ) :
    Continuous (fun U : SUN N => Matrix.trace U.1) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact continuous_finsetSum Finset.univ fun i _ => continuous_entry i i

/-- Continuity of `singlePlaquetteWeight β` on `SUN N`. -/
lemma continuous_singlePlaquetteWeight {N : ℕ} (β : ℝ) :
    Continuous (singlePlaquetteWeight (N := N) β) := by
  unfold singlePlaquetteWeight singlePlaquetteDensity
  exact Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp (continuous_trace_sun N)))))

/-- Integrability of `U ↦ Tr(U)` against `sunHaarMeasure N`. -/
lemma integrable_trace_sun (N : ℕ) :
    Integrable (fun U : SUN N => Matrix.trace U.1) (sunHaarMeasure N) :=
  (continuous_trace_sun N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrability of `singlePlaquetteWeight β` against `sunHaarMeasure N`. -/
lemma integrable_singlePlaquetteWeight {N : ℕ} (β : ℝ) :
    Integrable (singlePlaquetteWeight (N := N) β) (sunHaarMeasure N) :=
  (continuous_singlePlaquetteWeight β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Integrability of `U ↦ (w_β(U) : ℂ) * Tr(U)` against `sunHaarMeasure N`. -/
lemma integrable_singlePlaquetteWeight_mul_trace {N : ℕ} (β : ℝ) :
    Integrable (fun U : SUN N => (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1)
      (sunHaarMeasure N) :=
  ((Complex.continuous_ofReal.comp (continuous_singlePlaquetteWeight β)).mul
    (continuous_trace_sun N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## 3. Gap YM-CH01: Single-Plaquette `SU(N)` Character Moments & Decay Bounds -/

/-- **Gap YM-CH01**: Concrete `SU(N)` fundamental character moments and 1-plaquette
    strong-coupling Boltzmann expectation decay against `SUNHaar.sunHaarMeasure N`. -/
def Stmt_SinglePlaquetteCharacterBounds : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    (∫ U : SUN N, Matrix.trace U.1 ∂(SUNHaar.sunHaarMeasure N) = 0) ∧
    (∫ U : SUN N, Matrix.trace U.1 * star (Matrix.trace U.1) ∂(SUNHaar.sunHaarMeasure N) = 1) ∧
    (∀ (β : ℝ), 0 ≤ β →
      0 < ∫ U : SUN N, singlePlaquetteWeight β U ∂(SUNHaar.sunHaarMeasure N) ∧
      ‖(((∫ U : SUN N, singlePlaquetteWeight β U ∂(SUNHaar.sunHaarMeasure N) : ℝ) : ℂ))⁻¹ *
          (∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1
            ∂(SUNHaar.sunHaarMeasure N))‖ ≤
        2 * (N : ℝ) * β * Real.exp (2 * β))

/-- Exact vanishing of the fundamental character integral `∫ Tr(U) dU = 0` for `N ≥ 2`. -/
theorem integral_trace_sun_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∫ U : SUN N, Matrix.trace U.1 ∂(sunHaarMeasure N) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [integral_finsetSum Finset.univ fun i _ => integrable_entry i i]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact sun_first_moment_zero N hN i i

/-- Exact `L²`-normalization of the fundamental character `∫ |Tr(U)|² dU = 1` for `N ≥ 2`. -/
theorem integral_trace_mul_star_sun_eq_one {N : ℕ} (hN : 2 ≤ N) :
    ∫ U : SUN N, Matrix.trace U.1 * star (Matrix.trace U.1) ∂(sunHaarMeasure N) = 1 := by
  have hfun : ∀ U : SUN N,
      Matrix.trace U.1 * star (Matrix.trace U.1) =
        ∑ i : Fin N, ∑ k : Fin N, U.1 i i * star (U.1 k k) := by
    intro U
    simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hfun]
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun k _ => integrable_entry_mul_star i i k k]
  have hinner : ∀ i : Fin N,
      ∫ U : SUN N, ∑ k : Fin N, U.1 i i * star (U.1 k k) ∂(sunHaarMeasure N) =
        1 / (N : ℂ) := by
    intro i
    rw [integral_finsetSum Finset.univ fun k _ => integrable_entry_mul_star i i k k]
    have horth := (sun_weingarten_orthogonality N hN).1
    simp_rw [horth, and_self]
    simp
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp

/-- Strict positivity and exact lower bound `exp(-2 β) ≤ ∫ w_β dU` on `SU(N)`. -/
theorem exp_neg_two_mul_le_integral_singlePlaquetteWeight {N : ℕ} (hN : 1 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-2 * β) ≤ ∫ U : SUN N, singlePlaquetteWeight β U ∂(sunHaarMeasure N) := by
  have hle : ∫ _U : SUN N, Real.exp (-2 * β) ∂(sunHaarMeasure N) ≤
      ∫ U : SUN N, singlePlaquetteWeight β U ∂(sunHaarMeasure N) :=
    integral_mono (integrable_const _) (integrable_singlePlaquetteWeight β)
      fun U => (singlePlaquetteWeight_bounds hN hβ U).1
  simpa [integral_const] using hle

/-- Exact `O(β)` bound on the unnormalized 1-plaquette character integral
    `‖∫ w_β(U) Tr(U) dU‖ ≤ 2 N β`. -/
theorem norm_integral_singlePlaquetteWeight_mul_trace_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) :
    ‖∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N)‖ ≤
      2 * (N : ℝ) * β := by
  have hsub :
      ∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N) =
        ∫ U : SUN N, ((singlePlaquetteWeight β U - 1 : ℝ) : ℂ) * Matrix.trace U.1
          ∂(sunHaarMeasure N) := by
    have h0 : ∫ U : SUN N, Matrix.trace U.1 ∂(sunHaarMeasure N) = 0 :=
      integral_trace_sun_eq_zero hN
    calc ∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N)
        = (∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N)) -
            (∫ U : SUN N, Matrix.trace U.1 ∂(sunHaarMeasure N)) := by rw [h0, sub_zero]
      _ = ∫ U : SUN N, ((singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1 - Matrix.trace U.1)
            ∂(sunHaarMeasure N) :=
          (integral_sub (integrable_singlePlaquetteWeight_mul_trace β) (integrable_trace_sun N)).symm
      _ = ∫ U : SUN N, ((singlePlaquetteWeight β U - 1 : ℝ) : ℂ) * Matrix.trace U.1
            ∂(sunHaarMeasure N) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          push_cast
          ring
  rw [hsub]
  have hdiff_int : Integrable
      (fun U : SUN N => ‖((singlePlaquetteWeight β U - 1 : ℝ) : ℂ) * Matrix.trace U.1‖)
      (sunHaarMeasure N) := by
    have hcont : Continuous
        (fun U : SUN N => ‖((singlePlaquetteWeight β U - 1 : ℝ) : ℂ) * Matrix.trace U.1‖) :=
      ((Complex.continuous_ofReal.comp
        ((continuous_singlePlaquetteWeight β).sub continuous_const)).mul
        (continuous_trace_sun N)).norm
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ‖∫ U : SUN N, ((singlePlaquetteWeight β U - 1 : ℝ) : ℂ) * Matrix.trace U.1
          ∂(sunHaarMeasure N)‖
      ≤ ∫ U : SUN N, ‖((singlePlaquetteWeight β U - 1 : ℝ) : ℂ) * Matrix.trace U.1‖
          ∂(sunHaarMeasure N) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U : SUN N, (2 * (N : ℝ) * β) ∂(sunHaarMeasure N) := by
        refine integral_mono hdiff_int (integrable_const _) fun U => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |singlePlaquetteWeight β U - 1| ≤ 2 * β :=
          abs_singlePlaquetteWeight_sub_one_le (by omega) hβ U
        have h2 : ‖Matrix.trace U.1‖ ≤ (N : ℝ) := norm_trace_le_dim U
        have hnn1 : 0 ≤ |singlePlaquetteWeight β U - 1| := abs_nonneg _
        have hnn2 : 0 ≤ ‖Matrix.trace U.1‖ := norm_nonneg _
        have hmul : |singlePlaquetteWeight β U - 1| * ‖Matrix.trace U.1‖ ≤ (2 * β) * (N : ℝ) :=
          mul_le_mul h1 h2 hnn2 (by linarith)
        linarith
    _ = 2 * (N : ℝ) * β := by simp [integral_const]

/-- Proof of **YM-CH01** (`Stmt_SinglePlaquetteCharacterBounds`). -/
theorem single_plaquette_character_bounds : Stmt_SinglePlaquetteCharacterBounds := by
  intro N hN
  refine ⟨integral_trace_sun_eq_zero hN, integral_trace_mul_star_sun_eq_one hN, ?_⟩
  intro β hβ
  set Z : ℝ := ∫ U : SUN N, singlePlaquetteWeight β U ∂(sunHaarMeasure N)
  have hZ_lower : Real.exp (-2 * β) ≤ Z :=
    exp_neg_two_mul_le_integral_singlePlaquetteWeight (by omega) hβ
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lower
  refine ⟨hZ_pos, ?_⟩
  have hinv_le : Z⁻¹ ≤ Real.exp (2 * β) := by
    have h1 : Z⁻¹ ≤ (Real.exp (-2 * β))⁻¹ := inv_anti₀ (Real.exp_pos _) hZ_lower
    have h2 : (Real.exp (-2 * β))⁻¹ = Real.exp (2 * β) := by
      rw [← Real.exp_neg]
      ring_nf
    linarith
  have hnum :
      ‖∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N)‖ ≤
        2 * (N : ℝ) * β :=
    norm_integral_singlePlaquetteWeight_mul_trace_le hN hβ
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ_pos]
  have hprod :
      Z⁻¹ * ‖∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N)‖ ≤
        Real.exp (2 * β) * (2 * (N : ℝ) * β) :=
    mul_le_mul hinv_le hnum (norm_nonneg _) (Real.exp_pos _).le
  linarith

/-! ## 4. Mayer Plaquette Activity & Finite-Volume Polymer Expansion -/

/-- Mayer plaquette activity `f_p(β; U) = exp(-β s_p(U)) - 1`. -/
def mayerActivity {N : ℕ} (β : ℝ) (p : Plaquette) (U : GaugeConfig N) : ℝ :=
  Real.exp (-β * wilsonPlaquetteDensity U p) - 1

/-- Exact `O(β)` uniform bound on the Mayer plaquette activity for `N ≥ 2` and `β ≥ 0`. -/
theorem abs_mayerActivity_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (p : Plaquette) (U : GaugeConfig N) :
    |mayerActivity β p U| ≤ 2 * β := by
  have hdens : wilsonPlaquetteDensity U p = singlePlaquetteDensity (plaquetteHolonomy U p) := rfl
  unfold mayerActivity
  rw [hdens]
  exact abs_singlePlaquetteWeight_sub_one_le (by omega) hβ (plaquetteHolonomy U p)

/-- Exact finite-volume Mayer polymer expansion of `boxWilsonWeight β Λ U` over all subsets
    of `Λ.boxPlaquettes`. -/
theorem boxWilsonWeight_eq_mayer_expansion {N : ℕ} (Λ : SymmetricBox) (β : ℝ)
    (U : FiniteBoxConfig N Λ) :
    boxWilsonWeight β Λ U =
      ∑ S ∈ Λ.boxPlaquettes.powerset, ∏ p ∈ S, mayerActivity β p (extendBoxConfig U) := by
  unfold boxWilsonWeight wilsonAction
  have hneg :
      -(β * ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p) =
        ∑ p ∈ Λ.boxPlaquettes, (-β * wilsonPlaquetteDensity (extendBoxConfig U) p) := by
    rw [← neg_mul, Finset.mul_sum]
  rw [hneg, Real.exp_sum]
  have hrewrite :
      (∏ p ∈ Λ.boxPlaquettes, Real.exp (-β * wilsonPlaquetteDensity (extendBoxConfig U) p)) =
        ∏ p ∈ Λ.boxPlaquettes, (mayerActivity β p (extendBoxConfig U) + 1) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold mayerActivity
    ring
  rw [hrewrite, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp

/-! ## 5. Single-Link Haar Factorization & Free-Link Vanishing on `SymmetricBox` -/

/-- Exact Haar integral vanishing of `u ↦ Tr(A u B)` on `SU(N)` (`N ≥ 2`). -/
theorem integral_trace_mul_left_right_eq_zero {N : ℕ} (hN : 2 ≤ N)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∫ u : SUN N, Matrix.trace (A * u.1 * B) ∂(sunHaarMeasure N) = 0 := by
  have hfun : ∀ u : SUN N,
      Matrix.trace (A * u.1 * B) =
        ∑ a : Fin N, ∑ c : Fin N, ∑ b : Fin N, (A a b * B c a) * u.1 b c := by
    intro u
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hfun]
  have hint : ∀ a c b : Fin N,
      Integrable (fun u : SUN N => (A a b * B c a) * u.1 b c) (sunHaarMeasure N) :=
    fun a c b => (integrable_entry b c).const_mul _
  rw [integral_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun c _ =>
      integrable_finsetSum Finset.univ fun b _ => hint a c b]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_finsetSum Finset.univ fun c _ =>
    integrable_finsetSum Finset.univ fun b _ => hint a c b]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [integral_finsetSum Finset.univ fun b _ => hint a c b]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [integral_const_mul, sun_first_moment_zero N hN b c, mul_zero]

/-- Measurable equivalence splitting a finite product `ι → α` into coordinate `a₀`
    and the remaining coordinates `{ i : ι // i ≠ a₀ } → α`. -/
def splitCoordEquiv {α : Type*} [MeasurableSpace α] {ι : Type*} [DecidableEq ι] (a₀ : ι) :
    (ι → α) ≃ᵐ (α × ({ i : ι // i ≠ a₀ } → α)) where
  toFun U := (U a₀, fun i => U i.1)
  invFun p i := if hi : i = a₀ then p.1 else p.2 ⟨i, hi⟩
  left_inv U := by
    funext i
    by_cases hi : i = a₀
    · subst hi; simp
    · simp [hi]
  right_inv p := by
    rcases p with ⟨u, rest⟩
    apply Prod.ext
    · simp
    · funext x
      simp [x.2]
  measurable_toFun :=
    (measurable_pi_apply a₀).prodMk (Measurable.of_eval fun i => measurable_pi_apply i.1)
  measurable_invFun := Measurable.of_eval fun i => by
    change Measurable (fun p : α × ({ i : ι // i ≠ a₀ } → α) =>
      if hi : i = a₀ then p.1 else p.2 ⟨i, hi⟩)
    by_cases hi : i = a₀
    · simp only [hi, ↓reduceDIte]
      exact measurable_fst
    · simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i, hi⟩ : { i : ι // i ≠ a₀ })).comp measurable_snd

/-- Splitting off one coordinate from a finite product probability measure `Measure.pi`
    strictly preserves measure. -/
lemma measurePreserving_splitCoordEquiv_symm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [DecidableEq ι] (a₀ : ι) :
    MeasurePreserving (splitCoordEquiv (α := α) a₀).symm
      (μ.prod (Measure.pi (fun _ : { i : ι // i ≠ a₀ } => μ)))
      (Measure.pi (fun _ : ι => μ)) := by
  let e := splitCoordEquiv (α := α) a₀
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s _hs => ?_).symm⟩
  rw [e.symm.map_apply]
  have hpre : e.symm ⁻¹' (Set.univ.pi s) =
      s a₀ ×ˢ Set.univ.pi (fun i : { i : ι // i ≠ a₀ } => s i.1) := by
    ext ⟨u, rest⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    change (∀ i, (if hi : i = a₀ then u else rest ⟨i, hi⟩) ∈ s i) ↔
      u ∈ s a₀ ∧ ∀ i : { i : ι // i ≠ a₀ }, rest i ∈ s i.1
    constructor
    · intro h
      refine ⟨by simpa using h a₀, fun ⟨i, hi⟩ => ?_⟩
      simpa [hi] using h i
    · rintro ⟨hu, hrest⟩ i
      by_cases hi : i = a₀
      · subst hi; simpa using hu
      · simpa [hi] using hrest ⟨i, hi⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ i : ι, μ (s i) = μ (s a₀) * ∏ i : { i : ι // i ≠ a₀ }, μ (s i.1) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i : ι => μ (s i)) (Finset.mem_univ a₀)]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase a₀) (p := fun i => i ≠ a₀) (fun i => by simp)]
  exact hprod.symm

/-- **Exact Single-Coordinate Factorization on any Finite Product Probability Space**:
    splitting `Measure.pi` at a single coordinate `a₀ : ι` via `splitCoordEquiv` and
    Fubini (`integral_prod_mul`), any observable `G` independent of `U a₀` factors cleanly
    out of any single-coordinate function `f (U a₀)`. -/
theorem integral_mul_single_coord_factor {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] [Nonempty α]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₀ : ι) (G : (ι → α) → ℂ)
    (hG_indep : ∀ U V : ι → α, (∀ i : ι, i ≠ a₀ → U i = V i) → G U = G V)
    (f : α → ℂ) :
    ∫ U : ι → α, G U * f (U a₀) ∂(Measure.pi (fun _ : ι => μ)) =
      (∫ U : ι → α, G U ∂(Measure.pi (fun _ : ι => μ))) *
      (∫ u : α, f u ∂μ) := by
  let e := splitCoordEquiv (α := α) a₀
  have hmp_symm := measurePreserving_splitCoordEquiv_symm μ a₀
  obtain ⟨u₀⟩ := ‹Nonempty α›
  let g : ({ i : ι // i ≠ a₀ } → α) → ℂ := fun rest => G (e.symm (u₀, rest))
  have hG_eq : ∀ z : α × ({ i : ι // i ≠ a₀ } → α), G (e.symm z) = g z.2 := by
    rintro ⟨u, rest⟩
    refine hG_indep (e.symm (u, rest)) (e.symm (u₀, rest)) fun i hi => ?_
    change (if h : i = a₀ then u else rest ⟨i, h⟩) = (if h : i = a₀ then u₀ else rest ⟨i, h⟩)
    simp [hi]
  have hfactor : ∀ (h : α → ℂ),
      ∫ U : ι → α, G U * h (U a₀) ∂(Measure.pi (fun _ : ι => μ)) =
        (∫ rest, g rest ∂(Measure.pi (fun _ : { i : ι // i ≠ a₀ } => μ))) *
          (∫ u : α, h u ∂μ) := by
    intro h
    calc ∫ U : ι → α, G U * h (U a₀) ∂(Measure.pi (fun _ : ι => μ))
        = ∫ z : α × ({ i : ι // i ≠ a₀ } → α),
            G (e.symm z) * h (e.symm z a₀)
            ∂(μ.prod (Measure.pi (fun _ : { i : ι // i ≠ a₀ } => μ))) :=
          (hmp_symm.integral_comp' (fun U => G U * h (U a₀))).symm
      _ = ∫ z : α × ({ i : ι // i ≠ a₀ } → α),
            h z.1 * g z.2
            ∂(μ.prod (Measure.pi (fun _ : { i : ι // i ≠ a₀ } => μ))) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          rcases z with ⟨u, rest⟩
          dsimp only
          rw [hG_eq (u, rest)]
          have ha₀ : e.symm (u, rest) a₀ = u := by
            change (if h : a₀ = a₀ then u else rest ⟨a₀, h⟩) = u
            simp
          rw [ha₀, mul_comm]
      _ = (∫ u : α, h u ∂μ) *
            (∫ rest, g rest ∂(Measure.pi (fun _ : { i : ι // i ≠ a₀ } => μ))) :=
          integral_prod_mul h g
      _ = (∫ rest, g rest ∂(Measure.pi (fun _ : { i : ι // i ≠ a₀ } => μ))) *
            (∫ u : α, h u ∂μ) := mul_comm _ _
  have hG_int : ∫ U : ι → α, G U ∂(Measure.pi (fun _ : ι => μ)) =
      ∫ rest, g rest ∂(Measure.pi (fun _ : { i : ι // i ≠ a₀ } => μ)) := by
    have h1 := hfactor (fun _ => 1)
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    exact h1
  rw [hfactor f, hG_int]

/-- **Exact Single-Link Haar Factorization on `SymmetricBox`**:
    specialization of `integral_mul_single_coord_factor` to `FiniteBoxConfig N Λ`. -/
theorem integral_mul_single_link_factor {N : ℕ} (Λ : SymmetricBox)
    (l₀ : Link) (hl₀ : l₀ ∈ Λ.boxLinks)
    (G : FiniteBoxConfig N Λ → ℂ)
    (hG_indep : ∀ U V : FiniteBoxConfig N Λ,
      (∀ l : Λ.boxLinks, l ≠ ⟨l₀, hl₀⟩ → U l = V l) → G U = G V)
    (f : SUN N → ℂ) :
    ∫ U : FiniteBoxConfig N Λ, G U * f (U ⟨l₀, hl₀⟩)
        ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) =
      (∫ U : FiniteBoxConfig N Λ, G U
          ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N))) *
      (∫ u : SUN N, f u ∂(sunHaarMeasure N)) :=
  @integral_mul_single_coord_factor (SUN N) _ (sunHaarMeasure N) _ ⟨1⟩ Λ.boxLinks _ _
    ⟨l₀, hl₀⟩ G hG_indep f

/-- **Free-Link Haar Vanishing Rule on `SymmetricBox`**:
    any observable `G` independent of link `l₀ ∈ Λ.boxLinks` has vanishing Haar correlation
    with a single fundamental matrix insertion `Tr(A U_{l₀} B)`. -/
theorem free_link_haar_vanishing {N : ℕ} (hN : 2 ≤ N)
    (Λ : SymmetricBox) (l₀ : Link) (hl₀ : l₀ ∈ Λ.boxLinks)
    (G : FiniteBoxConfig N Λ → ℂ)
    (hG_indep : ∀ U V : FiniteBoxConfig N Λ,
      (∀ l : Λ.boxLinks, l ≠ ⟨l₀, hl₀⟩ → U l = V l) → G U = G V)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U : FiniteBoxConfig N Λ,
      G U * Matrix.trace (A * (U ⟨l₀, hl₀⟩).1 * B)
      ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) = 0 := by
  rw [integral_mul_single_link_factor Λ l₀ hl₀ G hG_indep (fun u => Matrix.trace (A * u.1 * B)),
    integral_trace_mul_left_right_eq_zero hN A B, mul_zero]

/-- **Free-Link Haar Vanishing Rule for Inverse Link Insertion**:
    same vanishing holds for `Tr(A U_{l₀}⁻¹ B)` by inversion invariance of `sunHaarMeasure N`. -/
theorem free_link_haar_vanishing_inv {N : ℕ} (hN : 2 ≤ N)
    (Λ : SymmetricBox) (l₀ : Link) (hl₀ : l₀ ∈ Λ.boxLinks)
    (G : FiniteBoxConfig N Λ → ℂ)
    (hG_indep : ∀ U V : FiniteBoxConfig N Λ,
      (∀ l : Λ.boxLinks, l ≠ ⟨l₀, hl₀⟩ → U l = V l) → G U = G V)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U : FiniteBoxConfig N Λ,
      G U * Matrix.trace (A * (U ⟨l₀, hl₀⟩)⁻¹.1 * B)
      ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) = 0 := by
  rw [integral_mul_single_link_factor Λ l₀ hl₀ G hG_indep
    (fun u => Matrix.trace (A * (u⁻¹).1 * B))]
  have hinv : ∫ u : SUN N, Matrix.trace (A * (u⁻¹).1 * B) ∂(sunHaarMeasure N) =
      ∫ u : SUN N, Matrix.trace (A * u.1 * B) ∂(sunHaarMeasure N) :=
    integral_inv_eq_self (fun u : SUN N => Matrix.trace (A * u.1 * B)) (sunHaarMeasure N)
  rw [hinv, integral_trace_mul_left_right_eq_zero hN A B, mul_zero]

/-- **Single-Link Weingarten Gluing Rule on `SymmetricBox`**:
    integrating out a link `l₀` shared by two opposite-orientation traces glues them with
    factor `1 / N`. -/
theorem single_link_haar_gluing {N : ℕ} (hN : 2 ≤ N)
    (Λ : SymmetricBox) (l₀ : Link) (hl₀ : l₀ ∈ Λ.boxLinks)
    (G : FiniteBoxConfig N Λ → ℂ)
    (hG_indep : ∀ U V : FiniteBoxConfig N Λ,
      (∀ l : Λ.boxLinks, l ≠ ⟨l₀, hl₀⟩ → U l = V l) → G U = G V)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U : FiniteBoxConfig N Λ,
      G U * (Matrix.trace (A * (U ⟨l₀, hl₀⟩).1) * Matrix.trace ((U ⟨l₀, hl₀⟩)⁻¹.1 * B))
      ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) =
      (∫ U : FiniteBoxConfig N Λ, G U
        ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N))) *
      ((1 / (N : ℂ)) * Matrix.trace (A * B)) := by
  rw [integral_mul_single_link_factor Λ l₀ hl₀ G hG_indep
    (fun u => Matrix.trace (A * u.1) * Matrix.trace ((u⁻¹).1 * B)),
    (sun_weingarten_orthogonality N hN).2 A B]

/-! ## 6. Gap YM-CH02: Mayer Polymer Expansion & Free-Link Vanishing -/

/-- **Gap YM-CH02**: Finite-volume plaquette Mayer polymer expansion, exact `O(β)` Mayer
    activity bound, and exact free-link Haar vanishing rule on canonical `SymmetricBox`. -/
def Stmt_PlaquetteMayerExpansionAndFreeLinkVanishing : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    (∀ (β : ℝ), 0 ≤ β → ∀ (p : Plaquette) (U : GaugeConfig N),
      |mayerActivity β p U| ≤ 2 * β) ∧
    (∀ (Λ : SymmetricBox) (β : ℝ) (U : FiniteBoxConfig N Λ),
      boxWilsonWeight β Λ U =
        ∑ S ∈ Λ.boxPlaquettes.powerset, ∏ p ∈ S, mayerActivity β p (extendBoxConfig U)) ∧
    (∀ (Λ : SymmetricBox) (l₀ : Link) (hl₀ : l₀ ∈ Λ.boxLinks)
      (G : FiniteBoxConfig N Λ → ℂ), Continuous G →
      (∀ U V : FiniteBoxConfig N Λ, (∀ l : Λ.boxLinks, l ≠ ⟨l₀, hl₀⟩ → U l = V l) → G U = G V) →
      ∀ (A B : Matrix (Fin N) (Fin N) ℂ),
        ∫ U : FiniteBoxConfig N Λ,
          G U * Matrix.trace (A * (U ⟨l₀, hl₀⟩).1 * B)
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0)

/-- Proof of **YM-CH02** (`Stmt_PlaquetteMayerExpansionAndFreeLinkVanishing`). -/
theorem plaquette_mayer_expansion_and_free_link_vanishing :
    Stmt_PlaquetteMayerExpansionAndFreeLinkVanishing := by
  intro N hN
  refine ⟨fun β hβ p U => abs_mayerActivity_le hN hβ p U,
    fun Λ β U => boxWilsonWeight_eq_mayer_expansion Λ β U,
    fun Λ l₀ hl₀ G _hG_cont hG_indep A B =>
      free_link_haar_vanishing hN Λ l₀ hl₀ G hG_indep A B⟩

end YangMillsMassGap.Research.CharacterExpansion
