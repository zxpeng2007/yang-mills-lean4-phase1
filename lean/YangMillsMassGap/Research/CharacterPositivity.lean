import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.WeingartenSUN
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.AbelianObstruction
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Exponential

/-!
# YangMillsMassGap.Research.CharacterPositivity

Single-plaquette strong-coupling leading order (`YM-CH03`) and the exact two-dimensional
area law for every `β > 0` in the independent-plaquette (axial gauge) model (`YM-CH04`).
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.WeingartenSUN YangMillsMassGap.Research.CharacterExpansion
  YangMillsMassGap.Research.AbelianObstruction

namespace YangMillsMassGap.Research.CharacterPositivity

variable {N : ℕ}

/-! ## 0. Generic helpers -/

lemma integrable_of_cont {E : Type*} [NormedAddCommGroup E] {f : SUN N → E}
    (hf : Continuous f) : Integrable f (sunHaarMeasure N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma continuous_re_trace (N : ℕ) : Continuous (fun U : SUN N => (Matrix.trace U.1).re) :=
  Complex.continuous_re.comp (continuous_trace_sun N)

lemma measureReal_univ_sun (N : ℕ) : (sunHaarMeasure N).real Set.univ = 1 := by
  simp

/-! ## 1. Second moments of the fundamental character -/

/-- `∫ Tr(U)² dU = 1` for `SU(2)` and `= 0` for `SU(N)`, `N ≥ 3`. -/
theorem integral_trace_sq (hN : 2 ≤ N) :
    ∫ U : SUN N, Matrix.trace U.1 * Matrix.trace U.1 ∂(sunHaarMeasure N) =
      if N = 2 then 1 else 0 := by
  have hfun : ∀ U : SUN N, Matrix.trace U.1 * Matrix.trace U.1 =
      ∑ i : Fin N, ∑ k : Fin N, U.1 i i * U.1 k k := by
    intro U
    simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hfun]
  have hint : ∀ i k : Fin N, Integrable (fun U : SUN N => U.1 i i * U.1 k k) (sunHaarMeasure N) :=
    fun i k => integrable_of_cont ((continuous_entry i i).mul (continuous_entry k k))
  rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun k _ => hint i k]
  simp_rw [integral_finsetSum Finset.univ fun k _ => hint _ k]
  split_ifs with h2
  · subst h2
    simp_rw [su2_holo_second_moment]
    simp [Fin.sum_univ_two, eps2]
    norm_num
  · have h3 : 3 ≤ N := by omega
    simp [sun_holo_second_moment_zero N h3]

/-- `∫ Tr(U) · Re Tr(U) dU = 1` for `SU(2)` and `= 1/2` for `SU(N)`, `N ≥ 3`. -/
theorem integral_trace_mul_re_trace (hN : 2 ≤ N) :
    ∫ U : SUN N, Matrix.trace U.1 * ((Matrix.trace U.1).re : ℂ) ∂(sunHaarMeasure N) =
      ((if N = 2 then 1 else 1 / 2 : ℝ) : ℂ) := by
  have hfun : ∀ U : SUN N, Matrix.trace U.1 * ((Matrix.trace U.1).re : ℂ) =
      (1 / 2 : ℂ) * (Matrix.trace U.1 * Matrix.trace U.1) +
        (1 / 2 : ℂ) * (Matrix.trace U.1 * star (Matrix.trace U.1)) := by
    intro U
    rw [Complex.re_eq_add_conj, Complex.star_def]
    ring
  simp_rw [hfun]
  have hc1 : Continuous (fun U : SUN N => Matrix.trace U.1 * Matrix.trace U.1) :=
    (continuous_trace_sun N).mul (continuous_trace_sun N)
  have hc2 : Continuous (fun U : SUN N => Matrix.trace U.1 * star (Matrix.trace U.1)) :=
    (continuous_trace_sun N).mul (continuous_star.comp (continuous_trace_sun N))
  rw [integral_add ((integrable_of_cont hc1).const_mul _) ((integrable_of_cont hc2).const_mul _),
    integral_const_mul, integral_const_mul, integral_trace_sq hN,
    integral_trace_mul_star_sun_eq_one hN]
  split_ifs <;> push_cast <;> norm_num

/-! ## 2. Taylor expansion of the single-plaquette weight -/

lemma weight_eq_exp_mul (β : ℝ) (U : SUN N) :
    singlePlaquetteWeight β U =
      Real.exp (-β) * Real.exp (β / N * (Matrix.trace U.1).re) := by
  unfold singlePlaquetteWeight singlePlaquetteDensity
  rw [← Real.exp_add]
  congr 1
  ring

lemma abs_weight_remainder_le (hN : 1 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (U : SUN N) :
    |singlePlaquetteWeight β U -
        Real.exp (-β) * (1 + β / N * (Matrix.trace U.1).re)| ≤ β ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set x := β / N * (Matrix.trace U.1).re with hx
  have hxabs : |x| ≤ β := by
    rw [hx, abs_mul, abs_of_nonneg (div_nonneg hβ0 hNpos.le)]
    calc β / N * |(Matrix.trace U.1).re| ≤ β / N * N :=
          mul_le_mul_of_nonneg_left (abs_re_trace_le_dim U) (div_nonneg hβ0 hNpos.le)
      _ = β := by field_simp
  have hx1 : |x| ≤ 1 := hxabs.trans hβ1
  rw [weight_eq_exp_mul]
  have hrem := Real.abs_exp_sub_one_sub_id_le hx1
  have he0 : 0 < Real.exp (-β) := Real.exp_pos _
  have he1 : Real.exp (-β) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hfac : Real.exp (-β) * Real.exp x - Real.exp (-β) * (1 + x) =
      Real.exp (-β) * (Real.exp x - 1 - x) := by ring
  rw [hfac, abs_mul, abs_of_pos he0]
  have hx2 : x ^ 2 ≤ β ^ 2 := by
    have := sq_abs x
    nlinarith [abs_nonneg x]
  calc Real.exp (-β) * |Real.exp x - 1 - x| ≤ 1 * x ^ 2 :=
        mul_le_mul he1 hrem (abs_nonneg _) zero_le_one
    _ ≤ β ^ 2 := by linarith

/-! ## 3. Gap YM-CH03 -/

/-- **Gap YM-CH03**: leading strong-coupling order of the normalized single-plaquette
    expectation `E_β[Tr U] = (∫ w_β)⁻¹ ∫ w_β Tr U` on `SU(N)` Haar measure:
    `∫ Tr U · Re Tr U = (if N = 2 then 1 else 1/2)` and, for `0 ≤ β ≤ 1`,
    `‖E_β[Tr U] - c_N β‖ ≤ (N + 1) e² β²` with `c_N = 1/2` for `N = 2`, `c_N = 1/(2N)` for
    `N ≥ 3`. -/
def Stmt_SinglePlaquetteLeadingOrder : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    (∫ U : SUN N, Matrix.trace U.1 * ((Matrix.trace U.1).re : ℂ)
        ∂(SUNHaar.sunHaarMeasure N) = ((if N = 2 then 1 else 1 / 2 : ℝ) : ℂ)) ∧
    (∀ (β : ℝ), 0 ≤ β → β ≤ 1 →
      0 < ∫ U : SUN N, singlePlaquetteWeight β U ∂(SUNHaar.sunHaarMeasure N) ∧
      ‖(((∫ U : SUN N, singlePlaquetteWeight β U ∂(SUNHaar.sunHaarMeasure N) : ℝ) : ℂ))⁻¹ *
            (∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1
              ∂(SUNHaar.sunHaarMeasure N)) -
          (((if N = 2 then (1 / 2 : ℝ) else 1 / (2 * (N : ℝ))) * β : ℝ) : ℂ)‖ ≤
        ((N : ℝ) + 1) * Real.exp 2 * β ^ 2)

theorem single_plaquette_leading_order : Stmt_SinglePlaquetteLeadingOrder := by
  intro N hN
  refine ⟨integral_trace_mul_re_trace hN, ?_⟩
  intro β hβ0 hβ1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set μ := sunHaarMeasure N
  set Z : ℝ := ∫ U : SUN N, singlePlaquetteWeight β U ∂μ with hZdef
  have hZ_lower : Real.exp (-2 * β) ≤ Z :=
    exp_neg_two_mul_le_integral_singlePlaquetteWeight (by omega) hβ0
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lower
  refine ⟨hZ_pos, ?_⟩
  set e : ℝ := Real.exp (-β) with he
  set a : ℝ := if N = 2 then 1 else 1 / 2 with ha
  set K : ℝ := (if N = 2 then (1 / 2 : ℝ) else 1 / (2 * (N : ℝ))) * β with hK
  have hKa : K = e⁻¹ * (e * β / N * a) := by
    have he0 : e ≠ 0 := (Real.exp_pos _).ne'
    rw [hK, ha]
    split_ifs with h2
    · subst h2; field_simp; ring_nf
    · field_simp
  have hK0 : 0 ≤ K := by
    rw [hK]; split_ifs <;> positivity
  have hK1 : K ≤ 1 := by
    rw [hK]
    have : (if N = 2 then (1 / 2 : ℝ) else 1 / (2 * (N : ℝ))) ≤ 1 := by
      split_ifs
      · norm_num
      · have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        rw [div_le_one (by positivity)]; linarith
    have h0 : 0 ≤ (if N = 2 then (1 / 2 : ℝ) else 1 / (2 * (N : ℝ))) := by split_ifs <;> positivity
    nlinarith
  -- remainder
  set r : SUN N → ℝ := fun U =>
    singlePlaquetteWeight β U - e * (1 + β / N * (Matrix.trace U.1).re) with hr
  have hr_bound : ∀ U, |r U| ≤ β ^ 2 := fun U => abs_weight_remainder_le (by omega) hβ0 hβ1 U
  have hr_cont : Continuous r :=
    (continuous_singlePlaquetteWeight β).sub
      (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_re_trace N))))
  have hint_re : ∫ U : SUN N, (Matrix.trace U.1).re ∂μ = 0 := by
    have h := integral_re (μ := μ) (integrable_trace_sun N)
    simp only [RCLike.re_to_complex] at h
    rw [h, integral_trace_sun_eq_zero hN]
    simp
  -- denominator decomposition
  set R2 : ℝ := ∫ U, r U ∂μ with hR2
  have hZ_eq : Z = e + R2 := by
    have hpt : ∀ U : SUN N, singlePlaquetteWeight β U =
        r U + (e + (e * β / N) * (Matrix.trace U.1).re) := by
      intro U; simp only [hr]; ring
    rw [hZdef]
    simp_rw [hpt]
    have hA : Integrable (fun U : SUN N => (e * β / N) * (Matrix.trace U.1).re) μ :=
      (integrable_of_cont (continuous_re_trace N)).const_mul _
    have hB : Integrable (fun U : SUN N => e + (e * β / N) * (Matrix.trace U.1).re) μ :=
      (integrable_const e).add hA
    rw [integral_add (integrable_of_cont hr_cont) hB,
      integral_add (integrable_const e) hA, integral_const_mul, hint_re]
    simp [R2]
    ring
  have hR2_bound : |R2| ≤ β ^ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := r) (C := β ^ 2)
      (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hr_bound U)
    rw [measureReal_univ_sun, mul_one, Real.norm_eq_abs] at this
    exact this
  -- numerator decomposition
  set R1 : ℂ := ∫ U, (r U : ℂ) * Matrix.trace U.1 ∂μ with hR1
  have hrT_cont : Continuous (fun U : SUN N => (r U : ℂ) * Matrix.trace U.1) :=
    (Complex.continuous_ofReal.comp hr_cont).mul (continuous_trace_sun N)
  have hTre_cont : Continuous
      (fun U : SUN N => Matrix.trace U.1 * ((Matrix.trace U.1).re : ℂ)) :=
    (continuous_trace_sun N).mul (Complex.continuous_ofReal.comp (continuous_re_trace N))
  have hNum : ∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1 ∂μ =
      R1 + ((e * β / N * a : ℝ) : ℂ) := by
    have hpt : ∀ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1 =
        (r U : ℂ) * Matrix.trace U.1 + ((e : ℂ) * Matrix.trace U.1 +
          ((e * β / N : ℝ) : ℂ) * (Matrix.trace U.1 * ((Matrix.trace U.1).re : ℂ))) := by
      intro U; simp only [hr]; push_cast; ring
    simp_rw [hpt]
    have hA : Integrable (fun U : SUN N => (e : ℂ) * Matrix.trace U.1) μ :=
      (integrable_trace_sun N).const_mul _
    have hB : Integrable (fun U : SUN N =>
        ((e * β / N : ℝ) : ℂ) * (Matrix.trace U.1 * ((Matrix.trace U.1).re : ℂ))) μ :=
      (integrable_of_cont hTre_cont).const_mul _
    have hC : Integrable (fun U : SUN N => (e : ℂ) * Matrix.trace U.1 +
        ((e * β / N : ℝ) : ℂ) * (Matrix.trace U.1 * ((Matrix.trace U.1).re : ℂ))) μ := hA.add hB
    rw [integral_add (integrable_of_cont hrT_cont) hC, integral_add hA hB,
      integral_const_mul, integral_const_mul, integral_trace_sun_eq_zero hN,
      integral_trace_mul_re_trace hN]
    simp only [R1, mul_zero, zero_add]
    push_cast
    ring
  have hR1_bound : ‖R1‖ ≤ (N : ℝ) * β ^ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun U : SUN N => (r U : ℂ) * Matrix.trace U.1) (C := β ^ 2 * N)
      (Filter.Eventually.of_forall fun U => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hr_bound U) (norm_trace_le_dim U) (norm_nonneg _) (sq_nonneg _))
    rw [measureReal_univ_sun, mul_one] at this
    linarith
  -- final algebra
  rw [hNum]
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ_pos.ne'
  have halg : ((Z : ℂ))⁻¹ * (R1 + ((e * β / N * a : ℝ) : ℂ)) - (K : ℂ) =
      ((Z : ℂ))⁻¹ * (R1 - (K : ℂ) * (R2 : ℂ)) := by
    have hZe : (Z : ℂ) = (e : ℂ) + (R2 : ℂ) := by rw [hZ_eq]; push_cast; ring
    have heK : ((e * β / N * a : ℝ) : ℂ) = (e : ℂ) * (K : ℂ) := by
      rw [hKa]
      have he0 : e ≠ 0 := (Real.exp_pos _).ne'
      push_cast
      field_simp
    rw [heK]
    field_simp
    rw [hZe]
    ring
  rw [halg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ_pos]
  have hinv_le : Z⁻¹ ≤ Real.exp 2 := by
    have h1 : Z⁻¹ ≤ (Real.exp (-2 * β))⁻¹ := inv_anti₀ (Real.exp_pos _) hZ_lower
    have h2 : (Real.exp (-2 * β))⁻¹ = Real.exp (2 * β) := by
      rw [← Real.exp_neg]; ring_nf
    have h3 : Real.exp (2 * β) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hdiff : ‖R1 - (K : ℂ) * (R2 : ℂ)‖ ≤ ((N : ℝ) + 1) * β ^ 2 := by
    calc ‖R1 - (K : ℂ) * (R2 : ℂ)‖ ≤ ‖R1‖ + ‖(K : ℂ) * (R2 : ℂ)‖ := norm_sub_le _ _
      _ = ‖R1‖ + K * |R2| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hK0]
      _ ≤ (N : ℝ) * β ^ 2 + 1 * β ^ 2 := by
          have : K * |R2| ≤ 1 * β ^ 2 := mul_le_mul hK1 hR2_bound (abs_nonneg _) zero_le_one
          linarith
      _ = ((N : ℝ) + 1) * β ^ 2 := by ring
  calc Z⁻¹ * ‖R1 - (K : ℂ) * (R2 : ℂ)‖ ≤ Real.exp 2 * (((N : ℝ) + 1) * β ^ 2) :=
        mul_le_mul hinv_le hdiff (norm_nonneg _) (Real.exp_pos _).le
    _ = ((N : ℝ) + 1) * Real.exp 2 * β ^ 2 := by ring

/-! ## 4. Conjugation invariance and the scalar first moment -/

lemma trace_conj (V U : SUN N) : Matrix.trace (V * U * V⁻¹).1 = Matrix.trace U.1 := by
  have h1 : (V * U * V⁻¹).1 = (V * U).1 * (V⁻¹).1 := rfl
  rw [h1, Matrix.trace_mul_comm]
  have h2 : (V⁻¹).1 * (V * U).1 = (V⁻¹ * (V * U)).1 := rfl
  rw [h2, inv_mul_cancel_left]

lemma weight_conj (β : ℝ) (V U : SUN N) :
    singlePlaquetteWeight β (V * U * V⁻¹) = singlePlaquetteWeight β U := by
  simp only [singlePlaquetteWeight, singlePlaquetteDensity, trace_conj]

lemma integral_conj_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SUN N → E) (V : SUN N) :
    ∫ U, f (V * U * V⁻¹) ∂(sunHaarMeasure N) = ∫ U, f U ∂(sunHaarMeasure N) := by
  have h := integral_mul_left_eq_self (μ := sunHaarMeasure N) (fun U => f (U * V⁻¹)) V
  exact h.trans (integral_mul_right_eq_self f V⁻¹)

lemma monSU_conj_entry (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ) (hs hdet) (U : SUN N)
    (a b : Fin N) :
    (monSU σ s hs hdet * U * (monSU σ s hs hdet)⁻¹).1 a b =
      s a * U.1 (σ.symm a) (σ.symm b) * star (s b) := by
  set P := monSU σ s hs hdet
  have h1 : (P * U * P⁻¹).1 a b = ∑ c, (P * U).1 a c * star (P.1 b c) := by
    change ((P * U).1 * (P⁻¹).1) a b = _
    rw [inv_val, Matrix.mul_apply]
    rfl
  rw [h1]
  simp only [P, monSU_mul_entry]
  have h2 : ∀ c, (monSU σ s hs hdet).1 b c = if b = σ c then s b else 0 := fun c => rfl
  simp only [h2]
  rw [Finset.sum_eq_single (σ.symm b)]
  · simp
  · intro c _ hc
    have : ¬ (b = σ c) := by
      intro h; apply hc; rw [h]; simp
    simp [this]
  · simp

/-- **Key lemma**: for a continuous conjugation-invariant real weight `w`, the matrix
    `M = ∫ w(U) U dU` is scalar: `M_ij = δ_ij (∫ w Tr U) / N`. -/
theorem integral_weight_mul_entry {w : SUN N → ℝ} (hw : Continuous w)
    (hconj : ∀ V U : SUN N, w (V * U * V⁻¹) = w U) (i j : Fin N) :
    ∫ U, (w U : ℂ) * U.1 i j ∂(sunHaarMeasure N) =
      if i = j then (∫ U, (w U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N)) / (N : ℂ)
      else 0 := by
  have hint : ∀ a b : Fin N, Integrable (fun U : SUN N => (w U : ℂ) * U.1 a b)
      (sunHaarMeasure N) :=
    fun a b => integrable_of_cont ((Complex.continuous_ofReal.comp hw).mul (continuous_entry a b))
  -- off-diagonal entries vanish
  have hoff : ∀ a b : Fin N, a ≠ b → ∫ U, (w U : ℂ) * U.1 a b ∂(sunHaarMeasure N) = 0 := by
    intro a b hab
    let s := twoPhase a b Complex.I (-Complex.I)
    let D : SUN N := monSU 1 s (twoPhase_unit (by simp) (by simp)) (twoPhase_det (by simp))
    have h := integral_conj_eq (fun U : SUN N => (w U : ℂ) * U.1 a b) D
    have hsa : s a = Complex.I := twoPhase_left hab _ _
    have hsb : s b = -Complex.I := twoPhase_right hab _ _
    have hpt : ∀ U : SUN N, (w (D * U * D⁻¹) : ℂ) * (D * U * D⁻¹).1 a b =
        -((w U : ℂ) * U.1 a b) := by
      intro U
      rw [hconj, monSU_conj_entry]
      simp only [show (1 : Equiv.Perm (Fin N)).symm = 1 from rfl, Equiv.Perm.one_apply, hsa, hsb]
      have : star (-Complex.I) = Complex.I := by simp
      rw [this]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((w U : ℂ) * U.1 a b) * hI
    simp only [hpt, integral_neg] at h
    exact eq_zero_of_eq_neg h.symm
  -- diagonal entries agree
  have hdiag : ∀ a b : Fin N, ∫ U, (w U : ℂ) * U.1 a a ∂(sunHaarMeasure N) =
      ∫ U, (w U : ℂ) * U.1 b b ∂(sunHaarMeasure N) := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    let s := twoPhase a b (-1) 1
    have hs : ∀ m, star (s m) * s m = 1 := twoPhase_unit (by simp) (by simp)
    have hdet : ((Equiv.Perm.sign (Equiv.swap a b) : ℤ) : ℂ) * ∏ m, s m = 1 := by
      simp [s, twoPhase, Equiv.Perm.sign_swap hab]
    let P : SUN N := monSU (Equiv.swap a b) s hs hdet
    have h := integral_conj_eq (fun U : SUN N => (w U : ℂ) * U.1 a a) P
    have hsa : s a = -1 := twoPhase_left hab _ _
    have hpt : ∀ U : SUN N, (w (P * U * P⁻¹) : ℂ) * (P * U * P⁻¹).1 a a =
        (w U : ℂ) * U.1 b b := by
      intro U
      rw [hconj, monSU_conj_entry]
      simp [hsa]
    simp only [hpt] at h
    exact h.symm
  -- trace identity
  have htr : ∫ U, (w U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N) =
      (N : ℂ) * ∫ U, (w U : ℂ) * U.1 j j ∂(sunHaarMeasure N) := by
    have hfun : ∀ U : SUN N, (w U : ℂ) * Matrix.trace U.1 = ∑ a, (w U : ℂ) * U.1 a a := by
      intro U; simp [Matrix.trace, Finset.mul_sum]
    simp_rw [hfun]
    rw [integral_finsetSum Finset.univ fun a _ => hint a a]
    simp_rw [hdiag _ j]
    simp
  have hN0 : (N : ℂ) ≠ 0 := by
    have : 0 < N := Fin.pos j
    exact_mod_cast this.ne'
  split_ifs with hij
  · subst hij
    rw [htr]; field_simp
  · exact hoff i j hij

/-! ## 5. Independent-plaquette integration -/

lemma continuous_listProd (n : ℕ) :
    Continuous (fun P : Fin n → SUN N => (List.ofFn P).prod) := by
  have h := continuous_list_prod (List.finRange n)
    (f := fun (i : Fin n) (P : Fin n → SUN N) => P i) (fun i _ => continuous_apply i)
  simpa [List.ofFn_eq_map] using h

/-- Integrating out `n` independent plaquettes with a conjugation-invariant weight. -/
theorem integral_plaquette_chain {w : SUN N → ℝ} (hw : Continuous w)
    (hconj : ∀ V U : SUN N, w (V * U * V⁻¹) = w U) (n : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) :
    ∫ P : Fin n → SUN N, ((∏ i, w (P i) : ℝ) : ℂ) * Matrix.trace (X * ((List.ofFn P).prod).1)
        ∂(Measure.pi fun _ => sunHaarMeasure N) =
      ((∫ U, (w U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N)) / (N : ℂ)) ^ n *
        Matrix.trace X := by
  set m : ℂ := (∫ U, (w U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N)) / (N : ℂ) with hm
  induction n generalizing X with
  | zero =>
    rw [integral_unique]
    simp
  | succ n ih =>
    set μ := sunHaarMeasure N
    let F : (Fin (n + 1) → SUN N) → ℂ := fun P =>
      ((∏ i, w (P i) : ℝ) : ℂ) * Matrix.trace (X * ((List.ofFn P).prod).1)
    have hFc : Continuous F := by
      refine (Complex.continuous_ofReal.comp
        (continuous_finsetProd _ fun i _ => hw.comp (continuous_apply i))).mul ?_
      exact (continuous_const.mul
        (continuous_subtype_val.comp (continuous_listProd (n + 1)))).matrix_trace
    have hFint : Integrable F (Measure.pi fun _ => μ) :=
      hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SUN N) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ => μ)
        (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ => μ) 0
    have hmps := MeasurePreserving.symm e hmp
    have hGint : Integrable (F ∘ e.symm) (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      (hmps.integrable_comp_emb e.symm.measurableEmbedding).mpr hFint
    have hesymm : ∀ z : SUN N × (Fin n → SUN N), e.symm z = Fin.cons z.1 z.2 := by
      rintro ⟨a, Q⟩
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hFcons : ∀ (a : SUN N) (Q : Fin n → SUN N),
        F (Fin.cons a Q) = (w a : ℂ) * (((∏ i, w (Q i) : ℝ) : ℂ) *
          Matrix.trace ((X * a.1) * ((List.ofFn Q).prod).1)) := by
      intro a Q
      simp only [F, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
        List.prod_cons]
      have : ((a * (List.ofFn Q).prod : SUN N)).1 = a.1 * ((List.ofFn Q).prod).1 := rfl
      rw [this, Matrix.mul_assoc]
      push_cast
      ring
    calc ∫ P, F P ∂(Measure.pi fun _ => μ)
        = ∫ z, F (e.symm z) ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) :=
          (hmps.integral_comp' F).symm
      _ = ∫ a, ∫ Q, F (e.symm (a, Q)) ∂(Measure.pi fun _ : Fin n => μ) ∂μ :=
          integral_prod _ hGint
      _ = ∫ a, (w a : ℂ) * (m ^ n * Matrix.trace (X * a.1)) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
          simp only [hesymm, hFcons]
          rw [integral_const_mul, ih]
      _ = m ^ n * ∫ a, (w a : ℂ) * Matrix.trace (X * a.1) ∂μ := by
          rw [← integral_const_mul]
          congr 1; funext a; ring
      _ = m ^ (n + 1) * Matrix.trace X := by
          have hfun : ∀ a : SUN N, (w a : ℂ) * Matrix.trace (X * a.1) =
              ∑ i, ∑ j, X i j * ((w a : ℂ) * a.1 j i) := by
            intro a
            rw [Matrix.trace, Finset.mul_sum]
            simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          have hint : ∀ i j : Fin N, Integrable
              (fun a : SUN N => X i j * ((w a : ℂ) * a.1 j i)) μ :=
            fun i j => (integrable_of_cont ((Complex.continuous_ofReal.comp hw).mul
              (continuous_entry j i))).const_mul _
          simp_rw [hfun]
          rw [integral_finsetSum Finset.univ fun i _ =>
            integrable_finsetSum Finset.univ fun j _ => hint i j]
          have hij : ∀ i j : Fin N, ∫ a, X i j * ((w a : ℂ) * a.1 j i) ∂μ =
              if j = i then X i j * m else 0 := by
            intro i j
            rw [integral_const_mul, integral_weight_mul_entry hw hconj]
            split_ifs
            · rfl
            · simp
          have hrow : ∀ i : Fin N, ∫ a, ∑ j, X i j * ((w a : ℂ) * a.1 j i) ∂μ = X i i * m := by
            intro i
            rw [integral_finsetSum Finset.univ fun j _ => hint i j,
              Finset.sum_congr rfl fun j _ => hij i j]
            simp
          rw [Finset.sum_congr rfl fun i _ => hrow i, Matrix.trace, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.diag_apply]
          ring

/-! ## 6. Reality and positivity of `u(β)` -/

lemma trace_inv (U : SUN N) : Matrix.trace (U⁻¹).1 = star (Matrix.trace U.1) := by
  rw [inv_val, ← Matrix.trace_conjTranspose]
  rfl

lemma weight_inv (β : ℝ) (U : SUN N) :
    singlePlaquetteWeight β U⁻¹ = singlePlaquetteWeight β U := by
  simp only [singlePlaquetteWeight, singlePlaquetteDensity, trace_inv, Complex.star_def,
    Complex.conj_re]

/-- `∫ w_β Tr U` is real: it equals `∫ w_β Re Tr U`. -/
theorem integral_weight_mul_trace_real (β : ℝ) :
    ∫ U, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1 ∂(sunHaarMeasure N) =
      ((∫ U, singlePlaquetteWeight β U * (Matrix.trace U.1).re ∂(sunHaarMeasure N) : ℝ) : ℂ) := by
  have hint := integrable_singlePlaquetteWeight_mul_trace (N := N) β
  apply Complex.ext
  · have h := integral_re hint
    simp only [RCLike.re_to_complex] at h
    rw [← h, Complex.ofReal_re]
    congr 1; funext U
    exact Complex.re_ofReal_mul _ _
  · have h := integral_im hint
    simp only [RCLike.im_to_complex] at h
    rw [← h, Complex.ofReal_im]
    have hfun : ∀ U : SUN N, ((singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1).im =
        singlePlaquetteWeight β U * (Matrix.trace U.1).im := fun U => Complex.im_ofReal_mul _ _
    simp_rw [hfun]
    have hinv := integral_inv_eq_self
      (fun U : SUN N => singlePlaquetteWeight β U * (Matrix.trace U.1).im) (sunHaarMeasure N)
    have hpt : ∀ U : SUN N, singlePlaquetteWeight β U⁻¹ * (Matrix.trace (U⁻¹).1).im =
        -(singlePlaquetteWeight β U * (Matrix.trace U.1).im) := by
      intro U
      rw [weight_inv, trace_inv, Complex.star_def, Complex.conj_im]
      ring
    simp only [hpt, integral_neg] at hinv
    linarith

lemma exists_two_indices (hN : 2 ≤ N) : ∃ a b : Fin N, a ≠ b :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩

/-- `0 < ∫ w_β Re Tr U` for `β > 0`. -/
theorem integral_weight_mul_re_trace_pos (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    0 < ∫ U, singlePlaquetteWeight β U * (Matrix.trace U.1).re ∂(sunHaarMeasure N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set e := Real.exp (-β)
  set f : SUN N → ℝ := fun U => (singlePlaquetteWeight β U - e) * (Matrix.trace U.1).re
  have hfc : Continuous f :=
    ((continuous_singlePlaquetteWeight β).sub continuous_const).mul (continuous_re_trace N)
  have hf_eq : ∫ U, f U ∂(sunHaarMeasure N) =
      ∫ U, singlePlaquetteWeight β U * (Matrix.trace U.1).re ∂(sunHaarMeasure N) := by
    have hpt : ∀ U : SUN N, f U = singlePlaquetteWeight β U * (Matrix.trace U.1).re -
        e * (Matrix.trace U.1).re := fun U => by simp only [f]; ring
    simp_rw [hpt]
    have hA : Integrable (fun U : SUN N => singlePlaquetteWeight β U * (Matrix.trace U.1).re)
        (sunHaarMeasure N) :=
      integrable_of_cont ((continuous_singlePlaquetteWeight β).mul (continuous_re_trace N))
    rw [integral_sub hA ((integrable_of_cont (continuous_re_trace N)).const_mul _),
      integral_const_mul]
    have h := integral_re (μ := sunHaarMeasure N) (integrable_trace_sun N)
    simp only [RCLike.re_to_complex] at h
    rw [h, integral_trace_sun_eq_zero hN]
    simp
  rw [← hf_eq]
  have hnonneg : 0 ≤ f := by
    intro U
    simp only [Pi.zero_apply, f]
    rw [weight_eq_exp_mul]
    set t := (Matrix.trace U.1).re
    have he0 : 0 < e := Real.exp_pos _
    have hfac : (e * Real.exp (β / N * t) - e) * t = e * ((Real.exp (β / N * t) - 1) * t) := by
      ring
    rw [hfac]
    refine mul_nonneg he0.le ?_
    rcases le_total 0 t with ht | ht
    · have : 0 ≤ β / N * t := mul_nonneg (div_nonneg hβ.le hNpos.le) ht
      have := Real.one_le_exp this
      exact mul_nonneg (by linarith) ht
    · have : β / N * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hβ.le hNpos.le) ht
      have := Real.exp_le_one_iff.mpr this
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) ht
  have htr1 : (Matrix.trace (1 : SUN N).1).re = N := by
    have : (1 : SUN N).1 = 1 := rfl
    rw [this, Matrix.trace_one]
    simp
  have hf1 : f 1 ≠ 0 := by
    simp only [f, htr1]
    have hw1 : singlePlaquetteWeight β (1 : SUN N) = 1 := by
      simp only [singlePlaquetteWeight, singlePlaquetteDensity, htr1]
      field_simp
      simp
    rw [hw1]
    have : e < 1 := by
      simp only [e]; rw [Real.exp_lt_one_iff]; linarith
    have : (1 - e) * (N : ℝ) > 0 := mul_pos (by linarith) hNpos
    linarith
  exact hfc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) hnonneg hf1

/-- `∫ w_β Re Tr U < N ∫ w_β` for every real `β`. -/
theorem integral_weight_mul_re_trace_lt (hN : 2 ≤ N) (β : ℝ) :
    ∫ U, singlePlaquetteWeight β U * (Matrix.trace U.1).re ∂(sunHaarMeasure N) <
      (N : ℝ) * ∫ U, singlePlaquetteWeight β U ∂(sunHaarMeasure N) := by
  set f : SUN N → ℝ := fun U => singlePlaquetteWeight β U * ((N : ℝ) - (Matrix.trace U.1).re)
  have hfc : Continuous f :=
    (continuous_singlePlaquetteWeight β).mul (continuous_const.sub (continuous_re_trace N))
  have hf_eq : ∫ U, f U ∂(sunHaarMeasure N) =
      (N : ℝ) * ∫ U, singlePlaquetteWeight β U ∂(sunHaarMeasure N) -
        ∫ U, singlePlaquetteWeight β U * (Matrix.trace U.1).re ∂(sunHaarMeasure N) := by
    have hpt : ∀ U : SUN N, f U = (N : ℝ) * singlePlaquetteWeight β U -
        singlePlaquetteWeight β U * (Matrix.trace U.1).re := fun U => by simp only [f]; ring
    simp_rw [hpt]
    have hA : Integrable (fun U : SUN N => singlePlaquetteWeight β U * (Matrix.trace U.1).re)
        (sunHaarMeasure N) :=
      integrable_of_cont ((continuous_singlePlaquetteWeight β).mul (continuous_re_trace N))
    have hB : Integrable (fun U : SUN N => (N : ℝ) * singlePlaquetteWeight β U)
        (sunHaarMeasure N) := (integrable_singlePlaquetteWeight β).const_mul _
    rw [integral_sub hB hA, integral_const_mul]
  have hnonneg : 0 ≤ f := by
    intro U
    simp only [Pi.zero_apply, f]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have := (abs_le.mp (abs_re_trace_le_dim U)).2
    linarith
  obtain ⟨a, b, hab⟩ := exists_two_indices hN
  let s := twoPhase a b Complex.I (-Complex.I)
  let D : SUN N := monSU 1 s (twoPhase_unit (by simp) (by simp)) (twoPhase_det (by simp))
  have hDdiag : ∀ m : Fin N, D.1 m m = s m := by
    intro m
    show (if m = (1 : Equiv.Perm (Fin N)) m then s m else 0) = s m
    simp
  have htrD : (Matrix.trace D.1).re < N := by
    have hsum : (Matrix.trace D.1).re = ∑ m : Fin N, (D.1 m m).re := by
      simp [Matrix.trace]
    rw [hsum]
    have hle : ∀ m ∈ (Finset.univ : Finset (Fin N)), (D.1 m m).re ≤ 1 :=
      fun m _ => (Complex.re_le_norm _).trans (entry_norm_le_one D m m)
    have hlt : (D.1 a a).re < 1 := by
      rw [hDdiag, show s a = Complex.I from twoPhase_left hab _ _]
      simp
    calc ∑ m : Fin N, (D.1 m m).re < ∑ _m : Fin N, (1 : ℝ) :=
          Finset.sum_lt_sum hle ⟨a, Finset.mem_univ _, hlt⟩
      _ = N := by simp
  have hfD : f D ≠ 0 := by
    simp only [f]
    have : 0 < singlePlaquetteWeight β D := Real.exp_pos _
    have : 0 < (N : ℝ) - (Matrix.trace D.1).re := by linarith
    positivity
  have hpos := hfc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := sunHaarMeasure N) (HasCompactSupport.of_compactSpace _) hnonneg hfD
  linarith

/-! ## 7. Gap YM-CH04 -/

/-- **Gap YM-CH04**: exact 2D area law for every `β > 0` in the independent-plaquette
    (temporal axial gauge, free boundary) model of an `R × T` Wilson loop. The `R T` plaquette
    variables `P : Fin (R*T) → SU(N)` carry the product Haar measure and the product weight
    `∏ w_β(P i)`; the loop is `W(P) = Tr(P 0 P 1 ⋯ P (RT-1))`. With
    `u(β) = E_β[Tr U] / N` (single-plaquette normalized ratio), the first moment matrix is
    `u(β)` times the identity, `E_{2D,β}[W] = N u(β)^{RT}`, `u(β)` is real with
    `0 < u(β) < 1`, the string tension `σ(β) = -log |u(β)|` is positive, and
    `|E_{2D,β}[W]| = N exp(-σ(β) R T)`. -/
def Stmt_TwoDimAreaLawAllBeta : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (R T : ℕ) (β : ℝ), 0 < β →
    ∀ (u : ℂ), u =
        ((((∫ U : SUN N, singlePlaquetteWeight β U ∂(SUNHaar.sunHaarMeasure N) : ℝ) : ℂ))⁻¹ *
          ∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * Matrix.trace U.1
            ∂(SUNHaar.sunHaarMeasure N)) / (N : ℂ) →
    ∀ (E : ℂ), E =
        (((∫ P : Fin (R * T) → SUN N, ∏ i, singlePlaquetteWeight β (P i)
            ∂(Measure.pi fun _ => SUNHaar.sunHaarMeasure N) : ℝ) : ℂ))⁻¹ *
          ∫ P : Fin (R * T) → SUN N, ((∏ i, singlePlaquetteWeight β (P i) : ℝ) : ℂ) *
            Matrix.trace ((List.ofFn P).prod).1 ∂(Measure.pi fun _ => SUNHaar.sunHaarMeasure N) →
    ∀ (σ : ℝ), σ = -Real.log ‖u‖ →
      (∀ i j : Fin N,
        (((∫ U : SUN N, singlePlaquetteWeight β U ∂(SUNHaar.sunHaarMeasure N) : ℝ) : ℂ))⁻¹ *
            ∫ U : SUN N, (singlePlaquetteWeight β U : ℂ) * U.1 i j ∂(SUNHaar.sunHaarMeasure N) =
          if i = j then u else 0) ∧
      E = (N : ℂ) * u ^ (R * T) ∧
      u.im = 0 ∧ 0 < u.re ∧ u.re < 1 ∧
      0 < σ ∧
      ‖E‖ = (N : ℝ) * Real.exp (-σ * ((R : ℝ) * (T : ℝ)))

lemma chain_algebra (Z A M : ℂ) (n : ℕ) :
    (Z ^ n)⁻¹ * ((A / M) ^ n * M) = M * (Z⁻¹ * A / M) ^ n := by
  rw [show Z⁻¹ * A / M = Z⁻¹ * (A / M) by ring, mul_pow, inv_pow]
  ring

theorem two_dim_area_law_all_beta : Stmt_TwoDimAreaLawAllBeta := by
  intro N hN R T β hβ u hu E hE σ hσ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  set Z : ℝ := ∫ U : SUN N, singlePlaquetteWeight β U ∂(sunHaarMeasure N) with hZdef
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _)
    (exp_neg_two_mul_le_integral_singlePlaquetteWeight (by omega) hβ.le)
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ_pos.ne'
  set J : ℝ := ∫ U, singlePlaquetteWeight β U * (Matrix.trace U.1).re ∂(sunHaarMeasure N) with hJdef
  have hJc := integral_weight_mul_trace_real (N := N) β
  have hJpos : 0 < J := integral_weight_mul_re_trace_pos hN hβ
  have hJlt : J < N * Z := integral_weight_mul_re_trace_lt hN β
  have hw := continuous_singlePlaquetteWeight (N := N) β
  have hconj : ∀ V U : SUN N,
      singlePlaquetteWeight β (V * U * V⁻¹) = singlePlaquetteWeight β U :=
    weight_conj β
  have hu' : u = ((Z⁻¹ * J / N : ℝ) : ℂ) := by
    rw [hu, hJc]; push_cast; ring
  have hure : u.re = Z⁻¹ * J / N := by rw [hu']; exact Complex.ofReal_re _
  have hupos : 0 < Z⁻¹ * J / N := by positivity
  have hult : Z⁻¹ * J / N < 1 := by
    rw [div_lt_one hNpos, inv_mul_lt_iff₀ hZ_pos]
    linarith
  have hnorm : ‖u‖ = Z⁻¹ * J / N := by
    rw [hu', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hupos]
  have hσpos : 0 < σ := by
    rw [hσ, hnorm, neg_pos]
    exact Real.log_neg hupos hult
  have hden : ∫ P : Fin (R * T) → SUN N, ∏ i, singlePlaquetteWeight β (P i)
      ∂(Measure.pi fun _ => sunHaarMeasure N) = Z ^ (R * T) := by
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ => singlePlaquetteWeight β)]
    simp [Z]
  have hnum := integral_plaquette_chain hw hconj (R * T) (1 : Matrix (Fin N) (Fin N) ℂ)
  simp only [Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] at hnum
  have hEval : E = (N : ℂ) * u ^ (R * T) := by
    rw [hE, hden, hnum, hu]
    push_cast
    exact chain_algebra _ _ _ _
  refine ⟨?_, hEval, ?_, ?_, ?_, hσpos, ?_⟩
  · intro i j
    rw [integral_weight_mul_entry hw hconj, hu]
    split_ifs
    · ring
    · ring
  · rw [hu']; exact Complex.ofReal_im _
  · rw [hure]; exact hupos
  · rw [hure]; exact hult
  · rw [hEval, norm_mul, norm_pow, Complex.norm_natCast, hσ, neg_neg]
    congr 1
    have hn0 : 0 < ‖u‖ := by rw [hnorm]; exact hupos
    rw [← Real.exp_log hn0, ← Real.exp_nat_mul, Real.exp_log hn0]
    congr 1
    push_cast
    ring

end YangMillsMassGap.Research.CharacterPositivity
