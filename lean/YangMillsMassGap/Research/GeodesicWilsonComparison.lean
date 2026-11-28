import YangMillsMassGap.Defs
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.CenterVortices
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.BalabanSmallField
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Frobenius–Wilson Identity, Geodesic Comparison & `O(N)` Center-Vortex Action Gap

This module formalizes Target 4 of the Heat-Kernel vs Wilson action comparison analysis (`YM-W603`),
interfacing directly with `YangMillsMassGap.Defs`, `CharacterExpansion`, `CenterVortices`,
`LoopEquations`, and `BalabanSmallField`:

1. **Exact Frobenius–Wilson Identity on `SU(N)`**:
   For every `N ≥ 1` and `U ∈ SU(N)`,
   `‖U - I‖_F² = 2 N s(U)` and `s(U) = (1 / (2 N)) ‖U - I‖_F²`,
   together with its direct lattice specialization
   `wilsonPlaquetteDensity U p = (1 / (2 N)) ‖U_p - I‖_F²`.
2. **Sharp Scalar Chordal–Geodesic Bounds on `[-π, π]`**:
   `(2 / π²) θ² ≤ 1 - cos θ ≤ (1 / 2) θ²` for all `|θ| ≤ π`,
   derived from Jordan's inequality `(2 / π) x ≤ sin x` on `[0, π / 2]`.
3. **Sharp Principal-Branch Geodesic–Wilson Comparison on `SU(N)`**:
   - On the principal diagonal torus `diagPhaseSUN θ` (`∑ θ_a = 0`, `|θ_a| ≤ π`),
     exact two-sided density bounds `(2 / (π² N)) ∑ θ_a² ≤ s(U) ≤ (1 / (2 N)) ∑ θ_a²`
     and exact two-sided Boltzmann weight comparison
     `exp(-(β / (2 N)) ∑ θ_a²) ≤ w_β(U) ≤ exp(-(2 β / (π² N)) ∑ θ_a²)`.
   - On the general spectral ball `‖X‖_F² ≤ π²` in `su(N)`, the same sharp two-sided
     density and Boltzmann weight comparison for `expSU X hX 1`.
4. **Exact `O(N)` `SU(N)` Center-Vortex Geodesic-vs-Wilson Divergence**:
   At the primitive `ℤ_N` center element `z₁ = exp(2π i / N) I_N` (`CenterVortices.centerElement`),
   the minimal `su(N)` logarithm `centerLog N = diag(2πi/N, ..., 2πi/N, -2πi(N-1)/N)` satisfies
   `IsInsuN (centerLog N)`, `exp(centerLog N) = z₁`,
   `‖centerLog N‖_F² = 4 π² (N - 1) / N`, `s(z₁) = 2 sin²(π / N)`, and
   `s(z₁) / ((1 / (2 N)) ‖centerLog N‖_F²) = N² sin²(π / N) / (π² (N - 1)) ≤ 1 / (N - 1)`,
   proving that no `N`-uniform lower comparison constant `c > 0` exists.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap

namespace YangMillsMassGap.Research.GeodesicWilsonComparison

/-! ## Part 1: Exact Frobenius–Wilson Identity on `SU(N)` -/

/-- Exact Frobenius norm squared of `U - I` for any `U ∈ SU(N)`:
    `‖U - I‖_F² = 2 (N - Re Tr(U))`. -/
theorem frobNormSq_sub_one_eq {N : ℕ} (U : SUN N) :
    BalabanSmallField.frobNormSq (U.1 - 1) =
      2 * ((N : ℝ) - (Matrix.trace U.1).re) := by
  rw [BalabanSmallField.frobNormSq_eq_re_trace_mul_star]
  have hunit : U.1 * star U.1 = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  have hexpand :
      (U.1 - 1) * star (U.1 - 1) =
        ((1 : Matrix (Fin N) (Fin N) ℂ) + 1) - U.1 - star U.1 := by
    rw [star_sub, star_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, hunit]
    abel
  have htr_star : (Matrix.trace (star U.1)).re = (Matrix.trace U.1).re := by
    have hs : Matrix.trace (star U.1) = star (Matrix.trace U.1) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, RCLike.star_def]
    rw [hs, Complex.star_def, Complex.conj_re]
  rw [hexpand, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_fin]
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, htr_star]
  ring

/-- **Exact Frobenius–Wilson Identity (`‖U - I‖_F² = 2 N s(U)`)** on `SU(N)` for `N ≥ 1`. -/
theorem frobNormSq_sub_one_eq_two_mul_dim_mul_density {N : ℕ} (hN : 1 ≤ N) (U : SUN N) :
    BalabanSmallField.frobNormSq (U.1 - 1) =
      2 * (N : ℝ) * CharacterExpansion.singlePlaquetteDensity U := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [frobNormSq_sub_one_eq U]
  unfold CharacterExpansion.singlePlaquetteDensity
  field_simp [hNne]

/-- **Exact Wilson–Frobenius Identity (`s(U) = (1 / (2 N)) ‖U - I‖_F²`)** on `SU(N)` for `N ≥ 1`. -/
theorem singlePlaquetteDensity_eq_frobNormSq_div {N : ℕ} (hN : 1 ≤ N) (U : SUN N) :
    CharacterExpansion.singlePlaquetteDensity U =
      (1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (U.1 - 1) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [frobNormSq_sub_one_eq_two_mul_dim_mul_density hN U]
  field_simp [hNne]

/-- Direct tether to `YangMillsMassGap.wilsonPlaquetteDensity`:
    on every 4D lattice plaquette `p`, `s_p(U) = (1 / (2 N)) ‖U_p - I‖_F²`. -/
theorem wilsonPlaquetteDensity_eq_frobNormSq_div {N : ℕ} (hN : 1 ≤ N)
    (U : GaugeConfig N) (p : Plaquette) :
    wilsonPlaquetteDensity U p =
      (1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
  exact singlePlaquetteDensity_eq_frobNormSq_div hN (plaquetteHolonomy U p)

/-! ## Part 2: Sharp Scalar Chordal–Geodesic Bounds on `[-π, π]` -/

/-- Jordan's inequality on `[0, π / 2]`: `(2 / π) x ≤ sin x`. -/
theorem two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ge_two : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h2div_pos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi_pos
  have h2div_le_one : 2 / Real.pi ≤ 1 := (div_le_one hpi_pos).mpr hpi_ge_two
  -- Locate the unique stationary point `c ∈ [0, π / 2]` where `cos c = 2 / π`.
  have hivt : -(2 / Real.pi) ∈ Set.Icc (-Real.cos 0) (-Real.cos (Real.pi / 2)) := by
    rw [Real.cos_zero, Real.cos_pi_div_two, neg_zero]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ Real.pi / 2)
      Real.continuous_cos.neg.continuousOn hivt
  have hcos_c : Real.cos c = 2 / Real.pi := by
    simp only [Pi.neg_apply] at hc_eq
    linarith
  have hc0 : 0 ≤ c := hc_mem.1
  have hc_half : c ≤ Real.pi / 2 := hc_mem.2
  have hc_pi : c ≤ Real.pi := by linarith
  let h : ℝ → ℝ := fun u => Real.sin u - (2 / Real.pi) * u
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (Real.cos u - 2 / Real.pi) u := by
    intro u
    have h1 := Real.hasDerivAt_sin u
    have h2 : HasDerivAt (fun t : ℝ => (2 / Real.pi) * t) (2 / Real.pi) u := by
      simpa using (hasDerivAt_id u).const_mul (2 / Real.pi)
    exact h1.sub h2
  have hh_cont : Continuous h :=
    Real.continuous_sin.sub (continuous_const.mul continuous_id)
  have hh_diff : Differentiable ℝ h :=
    Real.differentiable_sin.sub ((differentiable_const _).mul differentiable_id)
  -- `h` is monotone on `[0, c]` since `cos u ≥ cos c = 2 / π`.
  have hh_mono : MonotoneOn h (Set.Icc 0 c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c) hh_cont.continuousOn
      hh_diff.differentiableOn fun u hu => ?_
    have hu_mem : u ∈ Set.Icc 0 c := interior_subset hu
    rw [(hh_deriv u).deriv]
    have hcos_ge : Real.cos c ≤ Real.cos u :=
      Real.strictAntiOn_cos.antitoneOn ⟨hu_mem.1, le_trans hu_mem.2 hc_pi⟩
        ⟨hc0, hc_pi⟩ hu_mem.2
    linarith
  -- `-h` is monotone on `[c, π / 2]` since `cos u ≤ cos c = 2 / π`.
  have hnegh_mono : MonotoneOn (fun u => -h u) (Set.Icc c (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c (Real.pi / 2))
      hh_cont.neg.continuousOn hh_diff.neg.differentiableOn fun u hu => ?_
    have hu_mem : u ∈ Set.Icc c (Real.pi / 2) := interior_subset hu
    change 0 ≤ deriv (-h) u
    rw [(hh_deriv u).neg.deriv]
    have hcos_le : Real.cos u ≤ Real.cos c :=
      Real.strictAntiOn_cos.antitoneOn ⟨hc0, hc_pi⟩
        ⟨le_trans hc0 hu_mem.1, by linarith [hu_mem.2]⟩ hu_mem.1
    linarith
  have hh_nonneg : 0 ≤ h x := by
    rcases le_total x c with hxc | hcx
    · have h0 : h 0 = 0 := by simp [h]
      rw [← h0]
      exact hh_mono ⟨le_rfl, hc0⟩ ⟨hx0, hxc⟩ hx0
    · have hpi2 : h (Real.pi / 2) = 0 := by
        dsimp only [h]
        rw [Real.sin_pi_div_two]
        field_simp [ne_of_gt hpi_pos]
        ring
      have hle : -h x ≤ -h (Real.pi / 2) :=
        hnegh_mono ⟨hcx, hx1⟩ ⟨hc_half, le_rfl⟩ hx1
      rw [hpi2, neg_zero] at hle
      linarith
  dsimp only [h] at hh_nonneg
  linarith

/-- Sharp lower chordal–geodesic bound on `[-π, π]`:
    `(2 / π²) θ² ≤ 1 - cos θ`. -/
theorem two_div_pi_sq_mul_sq_le_one_sub_cos {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx0 : 0 ≤ |θ| / 2 := div_nonneg (abs_nonneg θ) (by norm_num)
  have hx1 : |θ| / 2 ≤ Real.pi / 2 := div_le_div_of_nonneg_right hθ (by norm_num)
  have hjordan : (2 / Real.pi) * (|θ| / 2) ≤ Real.sin (|θ| / 2) :=
    two_div_pi_mul_le_sin hx0 hx1
  have hlhs_nn : 0 ≤ (2 / Real.pi) * (|θ| / 2) := by positivity
  have hsq : ((2 / Real.pi) * (|θ| / 2)) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 :=
    pow_le_pow_left₀ hlhs_nn hjordan 2
  have hsin_sq : Real.sin (|θ| / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, neg_div, Real.sin_neg, neg_sq]
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hident : 2 * ((2 / Real.pi) * (|θ| / 2)) ^ 2 = (2 / Real.pi ^ 2) * θ ^ 2 := by
    have habs : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    calc 2 * ((2 / Real.pi) * (|θ| / 2)) ^ 2
        = (2 / Real.pi ^ 2) * |θ| ^ 2 := by ring
      _ = (2 / Real.pi ^ 2) * θ ^ 2 := by rw [habs]
  rw [hcos, ← hsin_sq, ← hident]
  linarith

/-- Combined sharp two-sided scalar chordal–geodesic bound on `[-π, π]`. -/
theorem chordal_geodesic_bounds {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ ∧
      1 - Real.cos θ ≤ (1 / 2) * θ ^ 2 :=
  ⟨two_div_pi_sq_mul_sq_le_one_sub_cos hθ, BalabanSmallField.one_sub_cos_le_half_sq θ⟩

/-! ## Part 3: Principal-Branch Diagonal & Spectral `su(N)` Geodesic–Wilson Comparison -/

/-- Diagonal anti-Hermitian matrix `diag(i θ₁, ..., i θ_N)` associated with angle vector `θ`. -/
def diagSuN {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun a => (θ a : ℂ) * Complex.I

/-- Whenever `∑ a, θ a = 0`, `diagSuN θ` belongs to the Lie algebra `su(N)`. -/
theorem diagSuN_mem_suN {N : ℕ} (θ : Fin N → ℝ) (hsum : ∑ a : Fin N, θ a = 0) :
    LoopEquations.IsInsuN (diagSuN θ) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [diagSuN, Matrix.star_apply, Matrix.neg_apply, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij
      simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji]
  · rw [diagSuN, Matrix.trace_diagonal, ← Finset.sum_mul]
    have hcast : (∑ a : Fin N, (θ a : ℂ)) = ((∑ a : Fin N, θ a : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, hsum, Complex.ofReal_zero, zero_mul]

/-- Exact Frobenius norm squared of `diagSuN θ`: `‖diag(i θ)‖_F² = ∑ a, θ_a²`. -/
theorem frobNormSq_diagSuN {N : ℕ} (θ : Fin N → ℝ) :
    BalabanSmallField.frobNormSq (diagSuN θ) = ∑ a : Fin N, (θ a) ^ 2 := by
  unfold BalabanSmallField.frobNormSq diagSuN
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [sq_abs]
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Diagonal unitary phase matrix `diag(e^{i θ₁}, ..., e^{i θ_N})` lies in `SU(N)`
    whenever `∑ a, θ a = 0`. -/
theorem diagPhase_mem_specialUnitaryGroup {N : ℕ} (θ : Fin N → ℝ)
    (hsum : ∑ a : Fin N, θ a = 0) :
    Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I)) ∈
      Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hstar : star (Complex.exp ((θ i : ℂ) * Complex.I)) =
            Complex.exp (-((θ i : ℂ) * Complex.I)) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          simp
        rw [hstar, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      · simp [hij, Ne.symm hij]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [Matrix.det_diagonal, ← Complex.exp_sum, ← Finset.sum_mul]
    have hcast : (∑ a : Fin N, (θ a : ℂ)) = ((∑ a : Fin N, θ a : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, hsum, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- Diagonal torus element `diag(e^{i θ₁}, ..., e^{i θ_N}) ∈ SU(N)` for `∑ a, θ a = 0`. -/
def diagPhaseSUN {N : ℕ} (θ : Fin N → ℝ) (hsum : ∑ a : Fin N, θ a = 0) : SUN N :=
  ⟨Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I),
    diagPhase_mem_specialUnitaryGroup θ hsum⟩

@[simp]
lemma diagPhaseSUN_val {N : ℕ} (θ : Fin N → ℝ) (hsum : ∑ a : Fin N, θ a = 0) :
    (diagPhaseSUN θ hsum).1 = Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I) := rfl

/-- Exact matrix exponential identity `exp(diag(i θ)) = diag(e^{i θ})`. -/
theorem exp_diagSuN {N : ℕ} (θ : Fin N → ℝ) :
    NormedSpace.exp (diagSuN θ) =
      Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I) := by
  rw [diagSuN, Matrix.exp_diagonal]
  congr 1
  funext a
  simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- Exact Wilson plaquette density on the diagonal torus `diagPhaseSUN θ`. -/
theorem singlePlaquetteDensity_diagPhaseSUN {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ)
    (hsum : ∑ a : Fin N, θ a = 0) :
    CharacterExpansion.singlePlaquetteDensity (diagPhaseSUN θ hsum) =
      ((1 : ℝ) / (N : ℝ)) * ∑ a : Fin N, (1 - Real.cos (θ a)) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold CharacterExpansion.singlePlaquetteDensity
  rw [diagPhaseSUN_val, Matrix.trace_diagonal, Complex.re_sum]
  have hcos : ∀ a : Fin N, (Complex.exp ((θ a : ℂ) * Complex.I)).re = Real.cos (θ a) :=
    fun a => Complex.exp_ofReal_mul_I_re (θ a)
  simp_rw [hcos]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp [hNne]

/-- Exact two-sided geodesic–Wilson density bounds on the principal diagonal torus
    `∑ θ_a = 0`, `|θ_a| ≤ π`. -/
theorem diagPhaseSUN_density_bounds {N : ℕ} (hN : 1 ≤ N) (θ : Fin N → ℝ)
    (hsum : ∑ a : Fin N, θ a = 0) (hpi : ∀ a : Fin N, |θ a| ≤ Real.pi) :
    (2 / (Real.pi ^ 2 * (N : ℝ))) * (∑ a : Fin N, (θ a) ^ 2) ≤
        CharacterExpansion.singlePlaquetteDensity (diagPhaseSUN θ hsum) ∧
      CharacterExpansion.singlePlaquetteDensity (diagPhaseSUN θ hsum) ≤
        (1 / (2 * (N : ℝ))) * (∑ a : Fin N, (θ a) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [singlePlaquetteDensity_diagPhaseSUN hN θ hsum]
  constructor
  · have hlow : ∑ a : Fin N, (2 / Real.pi ^ 2) * (θ a) ^ 2 ≤
        ∑ a : Fin N, (1 - Real.cos (θ a)) :=
      Finset.sum_le_sum fun a _ => two_div_pi_sq_mul_sq_le_one_sub_cos (hpi a)
    rw [← Finset.mul_sum] at hlow
    calc (2 / (Real.pi ^ 2 * (N : ℝ))) * ∑ a : Fin N, (θ a) ^ 2
        = ((1 : ℝ) / (N : ℝ)) * ((2 / Real.pi ^ 2) * ∑ a : Fin N, (θ a) ^ 2) := by ring
      _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ a : Fin N, (1 - Real.cos (θ a)) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · have hup : ∑ a : Fin N, (1 - Real.cos (θ a)) ≤
        ∑ a : Fin N, (1 / 2 : ℝ) * (θ a) ^ 2 :=
      Finset.sum_le_sum fun a _ => BalabanSmallField.one_sub_cos_le_half_sq (θ a)
    rw [← Finset.mul_sum] at hup
    calc ((1 : ℝ) / (N : ℝ)) * ∑ a : Fin N, (1 - Real.cos (θ a))
        ≤ ((1 : ℝ) / (N : ℝ)) * ((1 / 2 : ℝ) * ∑ a : Fin N, (θ a) ^ 2) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ = (1 / (2 * (N : ℝ))) * ∑ a : Fin N, (θ a) ^ 2 := by ring

/-- Exact two-sided Gaussian–Wilson Boltzmann weight comparison on the principal diagonal torus. -/
theorem diagPhaseSUN_weight_bounds {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (θ : Fin N → ℝ) (hsum : ∑ a : Fin N, θ a = 0) (hpi : ∀ a : Fin N, |θ a| ≤ Real.pi) :
    Real.exp (-(β / (2 * (N : ℝ))) * (∑ a : Fin N, (θ a) ^ 2)) ≤
        CharacterExpansion.singlePlaquetteWeight β (diagPhaseSUN θ hsum) ∧
      CharacterExpansion.singlePlaquetteWeight β (diagPhaseSUN θ hsum) ≤
        Real.exp (-(2 * β / (Real.pi ^ 2 * (N : ℝ))) * (∑ a : Fin N, (θ a) ^ 2)) := by
  obtain ⟨hlow, hup⟩ := diagPhaseSUN_density_bounds hN θ hsum hpi
  unfold CharacterExpansion.singlePlaquetteWeight
  constructor
  · apply Real.exp_le_exp.mpr
    have hmul : β * CharacterExpansion.singlePlaquetteDensity (diagPhaseSUN θ hsum) ≤
        β * ((1 / (2 * (N : ℝ))) * ∑ a : Fin N, (θ a) ^ 2) :=
      mul_le_mul_of_nonneg_left hup hβ
    calc -(β / (2 * (N : ℝ))) * ∑ a : Fin N, (θ a) ^ 2
        = -(β * ((1 / (2 * (N : ℝ))) * ∑ a : Fin N, (θ a) ^ 2)) := by ring
      _ ≤ -(β * CharacterExpansion.singlePlaquetteDensity (diagPhaseSUN θ hsum)) := neg_le_neg hmul
      _ = -β * CharacterExpansion.singlePlaquetteDensity (diagPhaseSUN θ hsum) := by ring
  · apply Real.exp_le_exp.mpr
    have hmul : β * ((2 / (Real.pi ^ 2 * (N : ℝ))) * ∑ a : Fin N, (θ a) ^ 2) ≤
        β * CharacterExpansion.singlePlaquetteDensity (diagPhaseSUN θ hsum) :=
      mul_le_mul_of_nonneg_left hlow hβ
    calc -β * CharacterExpansion.singlePlaquetteDensity (diagPhaseSUN θ hsum)
        = -(β * CharacterExpansion.singlePlaquetteDensity (diagPhaseSUN θ hsum)) := by ring
      _ ≤ -(β * ((2 / (Real.pi ^ 2 * (N : ℝ))) * ∑ a : Fin N, (θ a) ^ 2)) := neg_le_neg hmul
      _ = -(2 * β / (Real.pi ^ 2 * (N : ℝ))) * ∑ a : Fin N, (θ a) ^ 2 := by ring

/-- General non-diagonal spectral principal-ball (`‖X‖_F² ≤ π²`) two-sided geodesic–Wilson
    density and Boltzmann weight comparison for every `X ∈ su(N)`. -/
theorem general_suN_principal_geodesic_bounds {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
    (hpi : BalabanSmallField.frobNormSq X ≤ Real.pi ^ 2) :
    (2 / (Real.pi ^ 2 * (N : ℝ))) * BalabanSmallField.frobNormSq X ≤
        CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1) ∧
      CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1) ≤
        (1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq X ∧
      Real.exp (-(β / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq X) ≤
        CharacterExpansion.singlePlaquetteWeight β (LatticeSchwingerDyson.expSU X hX 1) ∧
      CharacterExpansion.singlePlaquetteWeight β (LatticeSchwingerDyson.expSU X hX 1) ≤
        Real.exp (-(2 * β / (Real.pi ^ 2 * (N : ℝ))) * BalabanSmallField.frobNormSq X) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  obtain ⟨ev, hfrob, htr⟩ := BalabanSmallField.spectral_frobNormSq_and_re_trace_expSU X hX
  have hdens : CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1) =
      ((1 : ℝ) / (N : ℝ)) * ∑ k : Fin N, (1 - Real.cos (ev k)) := by
    unfold CharacterExpansion.singlePlaquetteDensity
    rw [htr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp [hNne]
  have hev_le : ∀ k : Fin N, |ev k| ≤ Real.pi := by
    intro k
    have hk_sq : (ev k) ^ 2 ≤ Real.pi ^ 2 := by
      calc (ev k) ^ 2
          ≤ ∑ j : Fin N, (ev j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (ev j)) (Finset.mem_univ k)
        _ = BalabanSmallField.frobNormSq X := hfrob.symm
        _ ≤ Real.pi ^ 2 := hpi
    have habs_sq : |ev k| ^ 2 ≤ Real.pi ^ 2 := by simpa [sq_abs] using hk_sq
    nlinarith [abs_nonneg (ev k), Real.pi_pos]
  have hlow : (2 / (Real.pi ^ 2 * (N : ℝ))) * BalabanSmallField.frobNormSq X ≤
      CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1) := by
    rw [hdens, hfrob]
    have hsum : ∑ k : Fin N, (2 / Real.pi ^ 2) * (ev k) ^ 2 ≤
        ∑ k : Fin N, (1 - Real.cos (ev k)) :=
      Finset.sum_le_sum fun k _ => two_div_pi_sq_mul_sq_le_one_sub_cos (hev_le k)
    rw [← Finset.mul_sum] at hsum
    calc (2 / (Real.pi ^ 2 * (N : ℝ))) * ∑ k : Fin N, (ev k) ^ 2
        = ((1 : ℝ) / (N : ℝ)) * ((2 / Real.pi ^ 2) * ∑ k : Fin N, (ev k) ^ 2) := by ring
      _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ k : Fin N, (1 - Real.cos (ev k)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hup : CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1) ≤
      (1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq X := by
    rw [hdens, hfrob]
    have hsum : ∑ k : Fin N, (1 - Real.cos (ev k)) ≤
        ∑ k : Fin N, (1 / 2 : ℝ) * (ev k) ^ 2 :=
      Finset.sum_le_sum fun k _ => BalabanSmallField.one_sub_cos_le_half_sq (ev k)
    rw [← Finset.mul_sum] at hsum
    calc ((1 : ℝ) / (N : ℝ)) * ∑ k : Fin N, (1 - Real.cos (ev k))
        ≤ ((1 : ℝ) / (N : ℝ)) * ((1 / 2 : ℝ) * ∑ k : Fin N, (ev k) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 / (2 * (N : ℝ))) * ∑ k : Fin N, (ev k) ^ 2 := by ring
  refine ⟨hlow, hup, ?_, ?_⟩
  · unfold CharacterExpansion.singlePlaquetteWeight
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hup hβ
    calc -(β / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq X
        = -(β * ((1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq X)) := by ring
      _ ≤ -(β * CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1)) :=
          neg_le_neg hmul
      _ = -β * CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1) := by
          ring
  · unfold CharacterExpansion.singlePlaquetteWeight
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hlow hβ
    calc -β * CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1)
        = -(β * CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1)) := by
          ring
      _ ≤ -(β * ((2 / (Real.pi ^ 2 * (N : ℝ))) * BalabanSmallField.frobNormSq X)) :=
          neg_le_neg hmul
      _ = -(2 * β / (Real.pi ^ 2 * (N : ℝ))) * BalabanSmallField.frobNormSq X := by ring

/-! ## Part 4: Exact `O(N)` `SU(N)` Center-Vortex Geodesic-vs-Wilson Divergence -/

/-- Eigenvalue angles of the minimal `su(N)` logarithm of the primitive `ℤ_N` center element
    `z₁ = exp(2π i / N) I_N`: `2π / N` on indices `0, ..., N - 2` and `-2π(N - 1) / N` on `N - 1`. -/
def centerLogAngle (N : ℕ) (a : Fin N) : ℝ :=
  if a.val + 1 = N then -2 * Real.pi * ((N : ℝ) - 1) / (N : ℝ)
  else 2 * Real.pi / (N : ℝ)

/-- Minimal `su(N)` geodesic logarithm `X₁ = diag(2πi/N, ..., 2πi/N, -2πi(N-1)/N)` of `z₁`. -/
def centerLog (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  diagSuN (centerLogAngle N)

lemma centerLogAngle_sum_zero {N : ℕ} (hN : 1 ≤ N) :
    ∑ a : Fin N, centerLogAngle N a = 0 := by
  let last : Fin N := ⟨N - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ (centerLogAngle N) (Finset.mem_univ last)]
  have hlast : centerLogAngle N last = -2 * Real.pi * ((N : ℝ) - 1) / (N : ℝ) := by
    unfold centerLogAngle
    have hcond : last.val + 1 = N := by dsimp [last]; omega
    simp [hcond]
  have hrest : ∀ a ∈ Finset.univ.erase last, centerLogAngle N a = 2 * Real.pi / (N : ℝ) := by
    intro a ha
    have hne : a ≠ last := (Finset.mem_erase.mp ha).1
    have hcond : a.val + 1 ≠ N := by
      intro heq
      apply hne
      apply Fin.ext
      dsimp [last]
      omega
    unfold centerLogAngle
    simp [hcond]
  rw [hlast, Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
  ring

/-- `centerLog N` belongs to the Lie algebra `su(N)` for every `N ≥ 1`. -/
theorem centerLog_mem_suN {N : ℕ} (hN : 1 ≤ N) :
    LoopEquations.IsInsuN (centerLog N) :=
  diagSuN_mem_suN (centerLogAngle N) (centerLogAngle_sum_zero hN)

/-- Exact matrix exponential of `centerLog N` recovers the primitive `ℤ_N` center element
    `z₁ = CenterVortices.centerElement N hN 1`. -/
theorem exp_centerLog_eq_centerElement {N : ℕ} (hN : 1 ≤ N) :
    NormedSpace.exp (centerLog N) = (CenterVortices.centerElement N hN 1).1 := by
  have hNneC : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold centerLog
  rw [exp_diagSuN]
  ext i j
  simp only [CenterVortices.centerElement_val, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    unfold centerLogAngle CenterVortices.centerPhase
    by_cases hlast : i.val + 1 = N
    · simp only [hlast, ↓reduceIte]
      have harg :
          ((-2 * Real.pi * ((N : ℝ) - 1) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
            (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / (N : ℂ)) +
              -(2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hNneC]
        ring
      rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    · simp only [hlast, ↓reduceIte]
      congr 1
      push_cast
      ring
  · simp [hij]

/-- Exact Frobenius norm squared of `centerLog N`:
    `‖X₁‖_F² = 4 π² (N - 1) / N`. -/
theorem frobNormSq_centerLog {N : ℕ} (hN : 1 ≤ N) :
    BalabanSmallField.frobNormSq (centerLog N) =
      4 * Real.pi ^ 2 * ((N : ℝ) - 1) / (N : ℝ) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold centerLog
  rw [frobNormSq_diagSuN]
  let last : Fin N := ⟨N - 1, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ (fun a => (centerLogAngle N a) ^ 2) (Finset.mem_univ last)]
  have hlast : centerLogAngle N last = -2 * Real.pi * ((N : ℝ) - 1) / (N : ℝ) := by
    unfold centerLogAngle
    have hcond : last.val + 1 = N := by dsimp [last]; omega
    simp [hcond]
  have hrest : ∀ a ∈ Finset.univ.erase last,
      (centerLogAngle N a) ^ 2 = (2 * Real.pi / (N : ℝ)) ^ 2 := by
    intro a ha
    have hne : a ≠ last := (Finset.mem_erase.mp ha).1
    have hcond : a.val + 1 ≠ N := by
      intro heq
      apply hne
      apply Fin.ext
      dsimp [last]
      omega
    unfold centerLogAngle
    simp [hcond]
  rw [hlast, Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
  field_simp [hNne]
  ring

/-- Exact Wilson plaquette density at the primitive `ℤ_N` center element `z₁`:
    `s(z₁) = 1 - cos(2π / N) = 2 sin²(π / N)`. -/
theorem singlePlaquetteDensity_centerElement_one {N : ℕ} (hN : 1 ≤ N) :
    CharacterExpansion.singlePlaquetteDensity (CenterVortices.centerElement N hN 1) =
      2 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold CharacterExpansion.singlePlaquetteDensity
  rw [CenterVortices.centerElement_val, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, CenterVortices.centerPhase_eq_exp_ofReal_mul_I]
  have hre :
      (Complex.exp (((2 * Real.pi * ((1 : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) * (N : ℂ)).re =
        Real.cos (2 * Real.pi / (N : ℝ)) * (N : ℝ) := by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero]
    simp only [Int.cast_one, mul_one]
  rw [hre]
  have hsimp : 1 - ((1 : ℝ) / (N : ℝ)) * (Real.cos (2 * Real.pi / (N : ℝ)) * (N : ℝ)) =
      1 - Real.cos (2 * (Real.pi / (N : ℝ))) := by
    have harg : 2 * Real.pi / (N : ℝ) = 2 * (Real.pi / (N : ℝ)) := by ring
    rw [harg]
    field_simp [hNne]
  rw [hsimp]
  have hcos := Real.cos_two_mul' (Real.pi / (N : ℝ))
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / (N : ℝ))
  linarith

/-- Exact ratio of the Wilson action density to the minimal `su(N)` geodesic action at `z₁`:
    `s(z₁) / ((1 / (2 N)) ‖X₁‖_F²) = N² sin²(π / N) / (π² (N - 1))`. -/
theorem centerVortex_action_ratio_eq {N : ℕ} (hN : 2 ≤ N) :
    CharacterExpansion.singlePlaquetteDensity (CenterVortices.centerElement N (by omega) 1) /
        ((1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (centerLog N)) =
      (N : ℝ) ^ 2 * Real.sin (Real.pi / (N : ℝ)) ^ 2 / (Real.pi ^ 2 * ((N : ℝ) - 1)) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNsub_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  rw [singlePlaquetteDensity_centerElement_one hN1, frobNormSq_centerLog hN1]
  field_simp [ne_of_gt hNpos, ne_of_gt hNsub_pos, hpi_ne]
  ring

/-- Exact `O(1 / N)` upper bound on the Wilson-to-geodesic center-vortex action ratio:
    `s(z₁) / ((1 / (2 N)) ‖X₁‖_F²) ≤ 1 / (N - 1)`. -/
theorem centerVortex_action_ratio_le {N : ℕ} (hN : 2 ≤ N) :
    CharacterExpansion.singlePlaquetteDensity (CenterVortices.centerElement N (by omega) 1) /
        ((1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (centerLog N)) ≤
      1 / ((N : ℝ) - 1) := by
  rw [centerVortex_action_ratio_eq hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNsub_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin : |Real.sin (Real.pi / (N : ℝ))| ≤ |Real.pi / (N : ℝ)| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin (Real.pi / (N : ℝ)) ^ 2 ≤ (Real.pi / (N : ℝ)) ^ 2 := by
    have h1 : |Real.sin (Real.pi / (N : ℝ))| ^ 2 ≤ |Real.pi / (N : ℝ)| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsin 2
    simpa [sq_abs] using h1
  have hnum : (N : ℝ) ^ 2 * Real.sin (Real.pi / (N : ℝ)) ^ 2 ≤ Real.pi ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsin_sq (sq_nonneg (N : ℝ))
    have hcancel : (N : ℝ) ^ 2 * (Real.pi / (N : ℝ)) ^ 2 = Real.pi ^ 2 := by
      field_simp [ne_of_gt hNpos]
    linarith
  have hden_pos : 0 < Real.pi ^ 2 * ((N : ℝ) - 1) := by positivity
  calc (N : ℝ) ^ 2 * Real.sin (Real.pi / (N : ℝ)) ^ 2 / (Real.pi ^ 2 * ((N : ℝ) - 1))
      ≤ Real.pi ^ 2 / (Real.pi ^ 2 * ((N : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = 1 / ((N : ℝ) - 1) := by
        field_simp [ne_of_gt hpi_pos, ne_of_gt hNsub_pos]

/-- Quantitative impossibility of any `N`-uniform geodesic lower bound `c * (1/(2N)) ‖X‖_F² ≤ s(e^X)`
    across `SU(N)` (`N ≥ 2`), witnessed explicitly by the primitive `ℤ_N` center vortex `z₁`. -/
theorem no_uniform_geodesic_lower_bound (c : ℝ) (hc : 0 < c) :
    ∃ (N : ℕ) (_hN : 2 ≤ N),
      CharacterExpansion.singlePlaquetteDensity (CenterVortices.centerElement N (by omega) 1) <
        c * ((1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (centerLog N)) := by
  let N : ℕ := max 2 (Nat.ceil (1 / c) + 2)
  have hN : 2 ≤ N := le_max_left 2 _
  refine ⟨N, hN, ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNsub_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hgeo_pos : 0 < (1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (centerLog N) := by
    rw [frobNormSq_centerLog hN1]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    positivity
  have hratio := centerVortex_action_ratio_le hN
  have hceil_le : (1 / c : ℝ) ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil (1 / c)
  have hN_ge : (Nat.ceil (1 / c) + 2 : ℝ) ≤ (N : ℝ) := by
    have hnat : Nat.ceil (1 / c) + 2 ≤ N := le_max_right 2 _
    exact_mod_cast hnat
  have hinv_lt : 1 / ((N : ℝ) - 1) < c := by
    rw [div_lt_iff₀ hNsub_pos]
    have hgt : 1 / c < (N : ℝ) - 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left hgt hc
    have hcancel : c * (1 / c) = 1 := by field_simp [ne_of_gt hc]
    linarith
  have hratio_lt :
      CharacterExpansion.singlePlaquetteDensity (CenterVortices.centerElement N (by omega) 1) /
          ((1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (centerLog N)) < c :=
    lt_of_le_of_lt hratio hinv_lt
  exact (div_lt_iff₀ hgeo_pos).mp hratio_lt

/-! ## Part 5: Canonical Gap Specification (`YM-W603`) -/

/-- **Gap YM-W603 (Geodesic Frobenius–Wilson Comparison & `O(N)` Center-Vortex Action Gap)**:
    1. Exact Frobenius–Wilson identities `‖U - I‖_F² = 2 N s(U)` and `s(U) = (1 / (2 N)) ‖U - I‖_F²`
       on `SU(N)` (`N ≥ 1`), directly tethered to `Defs.wilsonPlaquetteDensity`.
    2. Sharp chordal–geodesic scalar bounds `(2 / π²) θ² ≤ 1 - cos θ ≤ (1 / 2) θ²` on `[-π, π]`.
    3. Sharp principal-branch diagonal torus and general `su(N)` spectral-ball (`‖X‖_F² ≤ π²`)
       two-sided density and Gaussian–Wilson Boltzmann weight comparison bounds.
    4. Exact `O(N)` `SU(N)` center-vortex geodesic-vs-Wilson divergence at `z₁ = exp(2π i / N) I_N`
       and impossibility of any `N`-uniform geodesic lower comparison constant `c > 0`. -/
def Stmt_GeodesicWilsonComparisonAndCenterVortexGap : Prop :=
  -- (a) Exact Frobenius–Wilson identity on `SU(N)` and on 4D lattice plaquettes
  (∀ (N : ℕ), 1 ≤ N → ∀ (U : SUN N),
    BalabanSmallField.frobNormSq (U.1 - 1) =
        2 * (N : ℝ) * CharacterExpansion.singlePlaquetteDensity U ∧
      CharacterExpansion.singlePlaquetteDensity U =
        (1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (U.1 - 1)) ∧
  (∀ (N : ℕ), 1 ≤ N → ∀ (U : GaugeConfig N) (p : Plaquette),
    wilsonPlaquetteDensity U p =
      (1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq ((plaquetteHolonomy U p).1 - 1)) ∧
  -- (b) Sharp chordal–geodesic two-sided bound on `[-π, π]`
  (∀ θ : ℝ, |θ| ≤ Real.pi →
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ (1 / 2) * θ ^ 2) ∧
  -- (c) Exact principal-branch diagonal `su(N)` density & Gaussian–Wilson weight comparison
  (∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ), 0 ≤ β → ∀ (θ : Fin N → ℝ) (hsum : ∑ a, θ a = 0),
    (∀ a, |θ a| ≤ Real.pi) →
    let U : SUN N := diagPhaseSUN θ hsum
    LoopEquations.IsInsuN (diagSuN θ) ∧
    NormedSpace.exp (diagSuN θ) = U.1 ∧
    BalabanSmallField.frobNormSq (diagSuN θ) = ∑ a, (θ a) ^ 2 ∧
    (2 / (Real.pi ^ 2 * (N : ℝ))) * (∑ a, (θ a) ^ 2) ≤
      CharacterExpansion.singlePlaquetteDensity U ∧
    CharacterExpansion.singlePlaquetteDensity U ≤
      (1 / (2 * (N : ℝ))) * (∑ a, (θ a) ^ 2) ∧
    Real.exp (-(β / (2 * (N : ℝ))) * (∑ a, (θ a) ^ 2)) ≤
      CharacterExpansion.singlePlaquetteWeight β U ∧
    CharacterExpansion.singlePlaquetteWeight β U ≤
      Real.exp (-(2 * β / (Real.pi ^ 2 * (N : ℝ))) * (∑ a, (θ a) ^ 2))) ∧
  -- (c') General `su(N)` spectral-ball (`‖X‖_F² ≤ π²`) geodesic–Wilson comparison
  (∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ), 0 ≤ β →
    ∀ (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X),
      BalabanSmallField.frobNormSq X ≤ Real.pi ^ 2 →
      (2 / (Real.pi ^ 2 * (N : ℝ))) * BalabanSmallField.frobNormSq X ≤
        CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1) ∧
      CharacterExpansion.singlePlaquetteDensity (LatticeSchwingerDyson.expSU X hX 1) ≤
        (1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq X ∧
      Real.exp (-(β / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq X) ≤
        CharacterExpansion.singlePlaquetteWeight β (LatticeSchwingerDyson.expSU X hX 1) ∧
      CharacterExpansion.singlePlaquetteWeight β (LatticeSchwingerDyson.expSU X hX 1) ≤
        Real.exp (-(2 * β / (Real.pi ^ 2 * (N : ℝ))) * BalabanSmallField.frobNormSq X)) ∧
  -- (d) Exact `O(N)` `SU(N)` center-vortex geodesic-to-Wilson divergence
  (∀ (N : ℕ) (hN : 2 ≤ N),
    LoopEquations.IsInsuN (centerLog N) ∧
    NormedSpace.exp (centerLog N) = (CenterVortices.centerElement N (by omega) 1).1 ∧
    BalabanSmallField.frobNormSq (centerLog N) = 4 * Real.pi ^ 2 * ((N : ℝ) - 1) / (N : ℝ) ∧
    CharacterExpansion.singlePlaquetteDensity (CenterVortices.centerElement N (by omega) 1) =
      2 * Real.sin (Real.pi / (N : ℝ)) ^ 2 ∧
    CharacterExpansion.singlePlaquetteDensity (CenterVortices.centerElement N (by omega) 1) /
        ((1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (centerLog N)) =
      (N : ℝ) ^ 2 * Real.sin (Real.pi / (N : ℝ)) ^ 2 / (Real.pi ^ 2 * ((N : ℝ) - 1)) ∧
    CharacterExpansion.singlePlaquetteDensity (CenterVortices.centerElement N (by omega) 1) /
        ((1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (centerLog N)) ≤
      1 / ((N : ℝ) - 1)) ∧
  -- (e) Impossibility of any `N`-uniform geodesic lower comparison constant `c > 0`
  (∀ c : ℝ, 0 < c → ∃ (N : ℕ) (_hN : 2 ≤ N),
    CharacterExpansion.singlePlaquetteDensity (CenterVortices.centerElement N (by omega) 1) <
      c * ((1 / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq (centerLog N)))

theorem geodesic_wilson_comparison_and_center_vortex_gap :
    Stmt_GeodesicWilsonComparisonAndCenterVortexGap := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN U
    exact ⟨frobNormSq_sub_one_eq_two_mul_dim_mul_density hN U,
      singlePlaquetteDensity_eq_frobNormSq_div hN U⟩
  · intro N hN U p
    exact wilsonPlaquetteDensity_eq_frobNormSq_div hN U p
  · intro θ hθ
    exact chordal_geodesic_bounds hθ
  · intro N hN β hβ θ hsum hpi
    have hN1 : 1 ≤ N := by omega
    obtain ⟨hlow, hup⟩ := diagPhaseSUN_density_bounds hN1 θ hsum hpi
    obtain ⟨hwlow, hwup⟩ := diagPhaseSUN_weight_bounds hN1 hβ θ hsum hpi
    exact ⟨diagSuN_mem_suN θ hsum, exp_diagSuN θ, frobNormSq_diagSuN θ,
      hlow, hup, hwlow, hwup⟩
  · intro N hN β hβ X hX hpi
    exact general_suN_principal_geodesic_bounds (by omega) hβ X hX hpi
  · intro N hN
    have hN1 : 1 ≤ N := by omega
    exact ⟨centerLog_mem_suN hN1, exp_centerLog_eq_centerElement hN1,
      frobNormSq_centerLog hN1, singlePlaquetteDensity_centerElement_one hN1,
      centerVortex_action_ratio_eq hN, centerVortex_action_ratio_le hN⟩
  · intro c hc
    exact no_uniform_geodesic_lower_bound c hc

end YangMillsMassGap.Research.GeodesicWilsonComparison
