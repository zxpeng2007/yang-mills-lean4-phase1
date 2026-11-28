import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LatticeAnimals
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.PolymerCluster
import YangMillsMassGap.Research.StrongCouplingGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Coupling-Free 4D `SU(N)` Dobrushin Uniqueness, Exponential Mixing & Infinite-Volume Gibbs Limit

This module establishes **Gap `YM-W507`** (`Stmt_DobrushinUniquenessAndExponentialMixing4D`),
proving sharp single-site Dobrushin uniqueness and coupling-free weighted oscillation contraction
for 4D `SU(N)` Wilson lattice gauge theory (`N ≥ 2`) throughout the entire regime
`0 < β` with `18 * Real.tanh β < 1` (`0 < β < arctanh (1 / 18) ≈ 0.05561`):

1. **Sharp Elementary Total-Variation Tilting Bound**:
   For any probability weight `p ≥ 0` (`∫ p = 1`) and bounded continuous tilt `X ∈ [a, b]`
   (`0 < a ≤ b`, `μ = ∫ p X`), the 4-line identity `(μ - √(a b))² ≥ 0` proves
   `(1 / 2) ∫ p |X / μ - 1| ≤ (√b - √a) / (√b + √a)`.
   For `X = exp(ΔH)` with `|ΔH| ≤ 2 β`, this gives `d_TV ≤ Real.tanh β`.
2. **Exact 4D Link–Plaquette Interdependence**:
   Using `LatticeAnimals.linkCoplaquettes_card` (`= 6`), `plaquetteBoundaryLinks_card` (`= 4`),
   and `plaquette_eq_of_two_shared_links`, every link interacts with exactly `18` neighbor links
   (`6` pairwise-disjoint triples), yielding Dobrushin sum `≤ 18 * Real.tanh β < 1`.
3. **Coupling-Free Weighted Oscillation Contraction**:
   On `FiniteBoxConfig N Λ`, greedy single-link Gibbs kernel updates `singleLinkKernel` strictly
   contract the weighted oscillation functional `Φ(f) = ∑ j, w j * oscAt j f` without requiring
   Wasserstein metrics or optimal-transport couplings.
4. **Two Direct Specializations**:
   - Uniform exponential clustering for ALL continuous bounded real local observables `F, G`
     separated by Euclidean time `d`, with rate `m = log (1 / (18 * Real.tanh β)) > 0` and
     `β`-uniform prefactor `|A| * M_F * M_G`.
   - Exponential finite-volume Cauchy convergence of `boxWilsonExpectation` as `Λ ↑ ℤ⁴` to a
     unique infinite-volume Gibbs expectation `E_inf`, with explicit boundary-depth decay
     `2 * |A| * M_F * exp (-m * D)`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory
  YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.LatticeAnimals
  YangMillsMassGap.Research.CharacterExpansion
  YangMillsMassGap.Research.PolymerCluster
  YangMillsMassGap.Research.StrongCouplingGap

namespace YangMillsMassGap.Research.DobrushinUniqueness

/-! ## 1. Elementary Real Algebra, Weighted Cauchy–Schwarz & Sharp TV Tilting Bound -/

lemma tanh_pos_of_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  refine div_pos ?_ (Real.cosh_pos β)
  have h1 : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (by linarith)
  linarith

lemma tanh_nonneg_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.tanh β := by
  rcases eq_or_lt_of_le hβ with rfl | hpos
  · simp
  · exact (tanh_pos_of_pos hpos).le

lemma integrable_of_cont {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Elementary weighted Cauchy–Schwarz inequality on a measure space:
    for nonneg weight `p` and real functions `X, Y`, `(∫ p X Y)² ≤ (∫ p X²) (∫ p Y²)`. -/
lemma sq_integral_weighted_mul_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {p X Y : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hXX : Integrable (fun ω => p ω * (X ω) ^ 2) ν)
    (hXY : Integrable (fun ω => p ω * (X ω * Y ω)) ν)
    (hYY : Integrable (fun ω => p ω * (Y ω) ^ 2) ν) :
    (∫ ω, p ω * (X ω * Y ω) ∂ν) ^ 2 ≤
      (∫ ω, p ω * (X ω) ^ 2 ∂ν) * (∫ ω, p ω * (Y ω) ^ 2 ∂ν) := by
  set A : ℝ := ∫ ω, p ω * (X ω) ^ 2 ∂ν
  set B : ℝ := ∫ ω, p ω * (X ω * Y ω) ∂ν
  set C : ℝ := ∫ ω, p ω * (Y ω) ^ 2 ∂ν
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hpt : ∀ ω, 0 ≤ p ω * (t * X ω + Y ω) ^ 2 :=
      fun ω => mul_nonneg (hp ω) (sq_nonneg _)
    have hdecomp : (fun ω => p ω * (t * X ω + Y ω) ^ 2) =
        fun ω => (t ^ 2 * (p ω * (X ω) ^ 2) + 2 * t * (p ω * (X ω * Y ω))) + (p ω * (Y ω) ^ 2) := by
      funext ω; ring
    have hnn : 0 ≤ ∫ ω, p ω * (t * X ω + Y ω) ^ 2 ∂ν := integral_nonneg hpt
    rw [hdecomp] at hnn
    have hint1 : Integrable (fun ω => t ^ 2 * (p ω * (X ω) ^ 2)) ν := hXX.const_mul _
    have hint2 : Integrable (fun ω => 2 * t * (p ω * (X ω * Y ω))) ν := hXY.const_mul _
    have hint12 : Integrable (fun ω => t ^ 2 * (p ω * (X ω) ^ 2) + 2 * t * (p ω * (X ω * Y ω))) ν :=
      hint1.add hint2
    rw [integral_add hint12 hYY, integral_add hint1 hint2,
        integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA : 0 ≤ A := integral_nonneg fun ω => mul_nonneg (hp ω) (sq_nonneg _)
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at hq
      have hcalc : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by
        field_simp [hBne]
      linarith
    rw [hA0, hB0]
    simp
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']
      ring
    rw [hcalc, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Weighted oscillation-covariance bound:
    if `p ≥ 0` integrates to `1`, `h` has total oscillation `≤ H`, and `|g| ≤ M_G`,
    then `|Cov_p(h, g)| ≤ (H / 2) * M_G`. -/
lemma abs_weighted_cov_le_half_osc_mul_bound {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {p h g : Ω → ℝ} (hp_cont : Continuous p) (hp_nn : ∀ ω, 0 ≤ p ω)
    (hp_int : ∫ ω, p ω ∂ν = 1)
    (hh_cont : Continuous h) (hg_cont : Continuous g)
    {H M_G : ℝ} (hH : 0 ≤ H) (hMG : 0 ≤ M_G)
    (hosc : ∀ ω₁ ω₂, |h ω₁ - h ω₂| ≤ H) (hg_bdd : ∀ ω, |g ω| ≤ M_G) :
    |(∫ ω, p ω * (h ω * g ω) ∂ν) - (∫ ω, p ω * h ω ∂ν) * (∫ ω, p ω * g ω ∂ν)| ≤
      (H / 2) * M_G := by
  set mh : ℝ := ∫ ω, p ω * h ω ∂ν
  set mg : ℝ := ∫ ω, p ω * g ω ∂ν
  let X : Ω → ℝ := fun ω => h ω - mh
  let Y : Ω → ℝ := fun ω => g ω - mg
  have hX_cont : Continuous X := hh_cont.sub continuous_const
  have hY_cont : Continuous Y := hg_cont.sub continuous_const
  have hcov_eq :
      (∫ ω, p ω * (h ω * g ω) ∂ν) - mh * mg = ∫ ω, p ω * (X ω * Y ω) ∂ν := by
    have hfun : (fun ω => p ω * (X ω * Y ω)) =
        fun ω => ((p ω * (h ω * g ω) - mg * (p ω * h ω)) - mh * (p ω * g ω)) + (mh * mg) * p ω := by
      funext ω; simp only [X, Y]; ring
    rw [hfun]
    have h1 : Integrable (fun ω => p ω * (h ω * g ω)) ν :=
      integrable_of_cont (hp_cont.mul (hh_cont.mul hg_cont))
    have h2 : Integrable (fun ω => mg * (p ω * h ω)) ν :=
      (integrable_of_cont (hp_cont.mul hh_cont)).const_mul mg
    have h3 : Integrable (fun ω => mh * (p ω * g ω)) ν :=
      (integrable_of_cont (hp_cont.mul hg_cont)).const_mul mh
    have h4 : Integrable (fun ω => (mh * mg) * p ω) ν :=
      (integrable_of_cont hp_cont).const_mul (mh * mg)
    have h12 : Integrable (fun ω => p ω * (h ω * g ω) - mg * (p ω * h ω)) ν := h1.sub h2
    have h123 : Integrable (fun ω => (p ω * (h ω * g ω) - mg * (p ω * h ω)) - mh * (p ω * g ω)) ν :=
      h12.sub h3
    rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
        integral_const_mul, integral_const_mul, integral_const_mul, hp_int]
    ring
  -- Find midpoint `c` of `h` on compact nonempty `Ω` so `|h ω - c| ≤ H / 2`.
  have hne : (Set.univ : Set Ω).Nonempty := Set.univ_nonempty
  obtain ⟨ω_min, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hh_cont.continuousOn
  obtain ⟨ω_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hh_cont.continuousOn
  set c : ℝ := (h ω_min + h ω_max) / 2 with hc
  have hspan : h ω_max - h ω_min ≤ H := by
    have hle := hosc ω_max ω_min
    have hord : h ω_min ≤ h ω_max := hmin (Set.mem_univ ω_max)
    rw [abs_of_nonneg (sub_nonneg.mpr hord)] at hle
    exact hle
  have hhc : ∀ ω, (h ω - c) ^ 2 ≤ (H / 2) ^ 2 := by
    intro ω
    have h1 : h ω_min ≤ h ω := hmin (Set.mem_univ ω)
    have h2 : h ω ≤ h ω_max := hmax (Set.mem_univ ω)
    have habs : |h ω - c| ≤ H / 2 := abs_le.mpr ⟨by linarith [hc], by linarith [hc]⟩
    nlinarith [sq_abs (h ω - c), abs_nonneg (h ω - c)]
  have hVarX : ∫ ω, p ω * (X ω) ^ 2 ∂ν ≤ (H / 2) ^ 2 := by
    have hshift :
        ∫ ω, p ω * (X ω) ^ 2 ∂ν =
          (∫ ω, p ω * (h ω - c) ^ 2 ∂ν) - (mh - c) ^ 2 := by
      have hfun : (fun ω => p ω * (X ω) ^ 2) =
          fun ω => (p ω * (h ω - c) ^ 2 - 2 * (mh - c) * (p ω * h ω)) + ((mh - c) * (mh + c)) * p ω := by
        funext ω; simp only [X]; ring
      rw [hfun]
      have h1 : Integrable (fun ω => p ω * (h ω - c) ^ 2) ν :=
        integrable_of_cont (hp_cont.mul ((hh_cont.sub continuous_const).pow 2))
      have h2 : Integrable (fun ω => 2 * (mh - c) * (p ω * h ω)) ν :=
        (integrable_of_cont (hp_cont.mul hh_cont)).const_mul (2 * (mh - c))
      have h3 : Integrable (fun ω => ((mh - c) * (mh + c)) * p ω) ν :=
        (integrable_of_cont hp_cont).const_mul ((mh - c) * (mh + c))
      have h12 : Integrable (fun ω => p ω * (h ω - c) ^ 2 - 2 * (mh - c) * (p ω * h ω)) ν :=
        h1.sub h2
      rw [integral_add h12 h3, integral_sub h1 h2,
          integral_const_mul, integral_const_mul, hp_int]
      ring
    rw [hshift]
    have hle : ∫ ω, p ω * (h ω - c) ^ 2 ∂ν ≤ (H / 2) ^ 2 := by
      calc ∫ ω, p ω * (h ω - c) ^ 2 ∂ν
          ≤ ∫ ω, p ω * (H / 2) ^ 2 ∂ν :=
            integral_mono (integrable_of_cont (hp_cont.mul ((hh_cont.sub continuous_const).pow 2)))
              (integrable_of_cont (hp_cont.mul continuous_const))
              (fun ω => mul_le_mul_of_nonneg_left (hhc ω) (hp_nn ω))
        _ = (H / 2) ^ 2 := by rw [integral_mul_const, hp_int, one_mul]
    nlinarith [sq_nonneg (mh - c)]
  have hVarY : ∫ ω, p ω * (Y ω) ^ 2 ∂ν ≤ M_G ^ 2 := by
    have hshift :
        ∫ ω, p ω * (Y ω) ^ 2 ∂ν = (∫ ω, p ω * (g ω) ^ 2 ∂ν) - mg ^ 2 := by
      have hfun : (fun ω => p ω * (Y ω) ^ 2) =
          fun ω => (p ω * (g ω) ^ 2 - (2 * mg) * (p ω * g ω)) + mg ^ 2 * p ω := by
        funext ω; simp only [Y]; ring
      rw [hfun]
      have h1 : Integrable (fun ω => p ω * (g ω) ^ 2) ν :=
        integrable_of_cont (hp_cont.mul (hg_cont.pow 2))
      have h2 : Integrable (fun ω => (2 * mg) * (p ω * g ω)) ν :=
        (integrable_of_cont (hp_cont.mul hg_cont)).const_mul (2 * mg)
      have h3 : Integrable (fun ω => mg ^ 2 * p ω) ν :=
        (integrable_of_cont hp_cont).const_mul (mg ^ 2)
      have h12 : Integrable (fun ω => p ω * (g ω) ^ 2 - (2 * mg) * (p ω * g ω)) ν := h1.sub h2
      rw [integral_add h12 h3, integral_sub h1 h2,
          integral_const_mul, integral_const_mul, hp_int]
      ring
    rw [hshift]
    have hle : ∫ ω, p ω * (g ω) ^ 2 ∂ν ≤ M_G ^ 2 := by
      calc ∫ ω, p ω * (g ω) ^ 2 ∂ν
          ≤ ∫ ω, p ω * M_G ^ 2 ∂ν :=
            integral_mono (integrable_of_cont (hp_cont.mul (hg_cont.pow 2)))
              (integrable_of_cont (hp_cont.mul continuous_const))
              (fun ω => by
                refine mul_le_mul_of_nonneg_left ?_ (hp_nn ω)
                nlinarith [hg_bdd ω, sq_abs (g ω), abs_nonneg (g ω)])
        _ = M_G ^ 2 := by rw [integral_mul_const, hp_int, one_mul]
    nlinarith [sq_nonneg mg]
  have hCS := sq_integral_weighted_mul_le (ν := ν) hp_nn
    (integrable_of_cont (hp_cont.mul (hX_cont.pow 2)))
    (integrable_of_cont (hp_cont.mul (hX_cont.mul hY_cont)))
    (integrable_of_cont (hp_cont.mul (hY_cont.pow 2)))
  have hVX_nn : 0 ≤ ∫ ω, p ω * (X ω) ^ 2 ∂ν :=
    integral_nonneg fun ω => mul_nonneg (hp_nn ω) (sq_nonneg _)
  have hVY_nn : 0 ≤ ∫ ω, p ω * (Y ω) ^ 2 ∂ν :=
    integral_nonneg fun ω => mul_nonneg (hp_nn ω) (sq_nonneg _)
  have hprod : (∫ ω, p ω * (X ω * Y ω) ∂ν) ^ 2 ≤ ((H / 2) * M_G) ^ 2 := by
    calc (∫ ω, p ω * (X ω * Y ω) ∂ν) ^ 2
        ≤ (∫ ω, p ω * (X ω) ^ 2 ∂ν) * (∫ ω, p ω * (Y ω) ^ 2 ∂ν) := hCS
      _ ≤ (H / 2) ^ 2 * M_G ^ 2 := mul_le_mul hVarX hVarY hVY_nn (sq_nonneg _)
      _ = ((H / 2) * M_G) ^ 2 := by ring
  rw [hcov_eq]
  have hrhs_nn : 0 ≤ (H / 2) * M_G := by positivity
  nlinarith [sq_abs (∫ ω, p ω * (X ω * Y ω) ∂ν), abs_nonneg (∫ ω, p ω * (X ω * Y ω) ∂ν)]

/-- Direct weighted covariance bound from `|h| ≤ M_F` and `|g| ≤ M_G` (`|Cov_p(h, g)| ≤ M_F * M_G`). -/
lemma abs_weighted_cov_le_mul_bounds {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {p h g : Ω → ℝ} (hp_cont : Continuous p) (hp_nn : ∀ ω, 0 ≤ p ω)
    (hp_int : ∫ ω, p ω ∂ν = 1)
    (hh_cont : Continuous h) (hg_cont : Continuous g)
    {M_F M_G : ℝ} (hMF : 0 ≤ M_F) (hMG : 0 ≤ M_G)
    (hh_bdd : ∀ ω, |h ω| ≤ M_F) (hg_bdd : ∀ ω, |g ω| ≤ M_G) :
    |(∫ ω, p ω * (h ω * g ω) ∂ν) - (∫ ω, p ω * h ω ∂ν) * (∫ ω, p ω * g ω ∂ν)| ≤
      M_F * M_G := by
  have hosc : ∀ ω₁ ω₂, |h ω₁ - h ω₂| ≤ 2 * M_F := fun ω₁ ω₂ => by
    calc |h ω₁ - h ω₂| ≤ |h ω₁| + |h ω₂| := abs_sub _ _
      _ ≤ M_F + M_F := add_le_add (hh_bdd ω₁) (hh_bdd ω₂)
      _ = 2 * M_F := by ring
  have hres := abs_weighted_cov_le_half_osc_mul_bound hp_cont hp_nn hp_int hh_cont hg_cont
    (by linarith) hMG hosc hg_bdd
  linarith

/-- **4-Line Sharp Total-Variation Tilting Inequality**:
    For any probability weight `p ≥ 0` (`∫ p = 1`) and continuous tilt `X : Ω → [a, b]`
    with `0 < a ≤ b` and mean `μ = ∫ p X`:
    `(1 / 2) * ∫ p |X / μ - 1| ≤ (√b - √a) / (√b + √a)`. -/
theorem sharp_tv_tilting_bound {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {p X : Ω → ℝ} (hp_cont : Continuous p) (hp_nn : ∀ ω, 0 ≤ p ω)
    (hp_int : ∫ ω, p ω ∂ν = 1) (hX_cont : Continuous X)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hX_range : ∀ ω, a ≤ X ω ∧ X ω ≤ b) :
    let μ : ℝ := ∫ ω, p ω * X ω ∂ν
    (1 / 2 : ℝ) * ∫ ω, p ω * |X ω / μ - 1| ∂ν ≤
      (Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a) := by
  intro μ
  have hμ_ge : a ≤ μ := by
    calc a = ∫ ω, p ω * a ∂ν := by rw [integral_mul_const, hp_int, one_mul]
      _ ≤ ∫ ω, p ω * X ω ∂ν :=
        integral_mono (integrable_of_cont (hp_cont.mul continuous_const))
          (integrable_of_cont (hp_cont.mul hX_cont))
          (fun ω => mul_le_mul_of_nonneg_left (hX_range ω).1 (hp_nn ω))
  have hμ_le : μ ≤ b := by
    calc ∫ ω, p ω * X ω ∂ν
        ≤ ∫ ω, p ω * b ∂ν :=
          integral_mono (integrable_of_cont (hp_cont.mul hX_cont))
            (integrable_of_cont (hp_cont.mul continuous_const))
            (fun ω => mul_le_mul_of_nonneg_left (hX_range ω).2 (hp_nn ω))
      _ = b := by rw [integral_mul_const, hp_int, one_mul]
  have hμ_pos : 0 < μ := lt_of_lt_of_le ha hμ_ge
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hμ_eq : μ = a := le_antisymm hμ_le hμ_ge
    have hzero : ∀ ω, p ω * |X ω / μ - 1| = 0 := by
      intro ω
      have hXeq : X ω = a := le_antisymm (hX_range ω).2 (hX_range ω).1
      rw [hXeq, hμ_eq, div_self ha.ne', sub_self, abs_zero, mul_zero]
    simp_rw [hzero]
    simp
  · -- Step 1: `∫ p |X - μ| = 2 ∫ p max(X - μ, 0)`.
    have hpos_cont : Continuous (fun ω => p ω * max (X ω - μ) 0) :=
      hp_cont.mul ((hX_cont.sub continuous_const).max continuous_const)
    have hstep1 : ∫ ω, p ω * |X ω - μ| ∂ν = 2 * ∫ ω, p ω * max (X ω - μ) 0 ∂ν := by
      have hpt : (fun ω => p ω * |X ω - μ|) =
          fun ω => 2 * (p ω * max (X ω - μ) 0) - (p ω * X ω - μ * p ω) := by
        funext ω
        rcases le_total (X ω - μ) 0 with hle | hge
        · rw [abs_of_nonpos hle, max_eq_right hle]; ring
        · rw [abs_of_nonneg hge, max_eq_left hge]; ring
      rw [hpt]
      have h1 : Integrable (fun ω => 2 * (p ω * max (X ω - μ) 0)) ν :=
        (integrable_of_cont hpos_cont).const_mul 2
      have h2 : Integrable (fun ω => p ω * X ω) ν := integrable_of_cont (hp_cont.mul hX_cont)
      have h3 : Integrable (fun ω => μ * p ω) ν := (integrable_of_cont hp_cont).const_mul μ
      have h23 : Integrable (fun ω => p ω * X ω - μ * p ω) ν := h2.sub h3
      rw [integral_sub h1 h23, integral_sub h2 h3, integral_const_mul, integral_const_mul, hp_int]
      have hμ_def : ∫ ω, p ω * X ω ∂ν = μ := rfl
      rw [hμ_def]
      ring
    -- Step 2: Pointwise `max (x - μ) 0 ≤ ((b - μ) / (b - a)) * (x - a)` on `[a, b]`.
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hpt2 : ∀ ω, p ω * max (X ω - μ) 0 ≤ p ω * (((b - μ) / (b - a)) * (X ω - a)) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (hp_nn ω)
      refine max_le ?_ ?_
      · rw [← sub_nonneg]
        have hident :
            ((b - μ) / (b - a)) * (X ω - a) - (X ω - μ) =
              ((b - X ω) * (μ - a)) / (b - a) := by
          field_simp [hba_pos.ne']
          ring
        rw [hident]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hX_range ω).2) (sub_nonneg.mpr hμ_ge)) hba_pos.le
      · exact mul_nonneg (div_nonneg (sub_nonneg.mpr hμ_le) hba_pos.le)
          (sub_nonneg.mpr (hX_range ω).1)
    -- Step 3: Integrate Step 2 and divide by `μ`.
    have hstep3 : ∫ ω, p ω * max (X ω - μ) 0 ∂ν ≤ ((b - μ) * (μ - a)) / (b - a) := by
      have hlin_cont : Continuous (fun ω => p ω * (((b - μ) / (b - a)) * (X ω - a))) :=
        hp_cont.mul (continuous_const.mul (hX_cont.sub continuous_const))
      calc ∫ ω, p ω * max (X ω - μ) 0 ∂ν
          ≤ ∫ ω, p ω * (((b - μ) / (b - a)) * (X ω - a)) ∂ν :=
            integral_mono (integrable_of_cont hpos_cont) (integrable_of_cont hlin_cont) hpt2
        _ = ((b - μ) / (b - a)) * ∫ ω, (p ω * X ω - a * p ω) ∂ν := by
            have hrew : (fun ω => p ω * (((b - μ) / (b - a)) * (X ω - a))) =
                fun ω => ((b - μ) / (b - a)) * (p ω * X ω - a * p ω) := by
              funext ω; ring
            rw [hrew, integral_const_mul]
        _ = ((b - μ) / (b - a)) * (μ - a) := by
            have h2 : Integrable (fun ω => p ω * X ω) ν := integrable_of_cont (hp_cont.mul hX_cont)
            have h3 : Integrable (fun ω => a * p ω) ν := (integrable_of_cont hp_cont).const_mul a
            rw [integral_sub h2 h3, integral_const_mul, hp_int, mul_one]
        _ = ((b - μ) * (μ - a)) / (b - a) := by ring
    -- Relate LHS to `(∫ p max(X - μ, 0)) / μ`.
    have hlhs :
        (1 / 2 : ℝ) * ∫ ω, p ω * |X ω / μ - 1| ∂ν =
          (∫ ω, p ω * max (X ω - μ) 0 ∂ν) / μ := by
      have hfun : (fun ω => p ω * |X ω / μ - 1|) =
          fun ω => μ⁻¹ * (p ω * |X ω - μ|) := by
        funext ω
        have hsub : X ω / μ - 1 = (X ω - μ) / μ := by field_simp [hμ_pos.ne']
        rw [hsub, abs_div, abs_of_pos hμ_pos]
        ring
      rw [hfun, integral_const_mul, hstep1]
      ring
    rw [hlhs]
    -- Step 4: `(√b - √a)² μ - (b - μ)(μ - a) = (μ - √a √b)² ≥ 0`.
    have hstep4 : ((b - μ) * (μ - a)) / ((b - a) * μ) ≤
        (Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a) := by
      have hsq_a : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
      have hsq_b : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (ha.le.trans hab)
      have hsum_pos : 0 < Real.sqrt b + Real.sqrt a :=
        add_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le ha hab)) (Real.sqrt_pos.mpr ha)
      have hden_pos : 0 < (b - a) * μ := mul_pos hba_pos hμ_pos
      rw [div_le_div_iff₀ hden_pos hsum_pos]
      have hdiff_factor : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by
        nlinarith [hsq_a, hsq_b]
      have hcore : (b - μ) * (μ - a) ≤ (Real.sqrt b - Real.sqrt a) ^ 2 * μ := by
        have hident :
            (Real.sqrt b - Real.sqrt a) ^ 2 * μ - (b - μ) * (μ - a) =
              (μ - Real.sqrt a * Real.sqrt b) ^ 2 := by
          nlinarith [hsq_a, hsq_b]
        nlinarith [sq_nonneg (μ - Real.sqrt a * Real.sqrt b)]
      rw [hdiff_factor]
      nlinarith [hsum_pos]
    calc (∫ ω, p ω * max (X ω - μ) 0 ∂ν) / μ
        ≤ (((b - μ) * (μ - a)) / (b - a)) / μ :=
          div_le_div_of_nonneg_right hstep3 hμ_pos.le
      _ = ((b - μ) * (μ - a)) / ((b - a) * μ) := by rw [div_div]
      _ ≤ (Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a) := hstep4

/-- Algebraic identity `(√(exp(2β)) - √(exp(-2β))) / (√(exp(2β)) + √(exp(-2β))) = tanh β`. -/
lemma sqrt_exp_ratio_eq_tanh (β : ℝ) :
    (Real.sqrt (Real.exp (2 * β)) - Real.sqrt (Real.exp (-2 * β))) /
      (Real.sqrt (Real.exp (2 * β)) + Real.sqrt (Real.exp (-2 * β))) = Real.tanh β := by
  have h1 : Real.sqrt (Real.exp (2 * β)) = Real.exp β := by
    have hsq : Real.exp (2 * β) = Real.exp β * Real.exp β := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_mul_self (Real.exp_pos β).le]
  have h2 : Real.sqrt (Real.exp (-2 * β)) = Real.exp (-β) := by
    have hsq : Real.exp (-2 * β) = Real.exp (-β) * Real.exp (-β) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq, Real.sqrt_mul_self (Real.exp_pos (-β)).le]
  rw [h1, h2, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : Real.exp β + Real.exp (-β) ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  field_simp [hpos]

/-- Normalized density-tilting expectation difference bound:
    if `w₁, w₂ > 0` are continuous on compact nonempty `Ω` with `exp(-2β) ≤ w₂ / w₁ ≤ exp(2β)`
    and `osc(h) ≤ H`, then `|Z₁⁻¹ ∫ w₁ h - Z₂⁻¹ ∫ w₂ h| ≤ tanh(β) * H`. -/
theorem abs_tilted_expectation_diff_le_tanh {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {w₁ w₂ h : Ω → ℝ} (hw₁_cont : Continuous w₁) (hw₂_cont : Continuous w₂)
    (hh_cont : Continuous h)
    (hw₁_pos : ∀ ω, 0 < w₁ ω) (hw₂_pos : ∀ ω, 0 < w₂ ω)
    {β H : ℝ} (hβ : 0 ≤ β) (hH : 0 ≤ H)
    (hratio : ∀ ω, Real.exp (-2 * β) ≤ w₂ ω / w₁ ω ∧ w₂ ω / w₁ ω ≤ Real.exp (2 * β))
    (hosc : ∀ ω₁ ω₂, |h ω₁ - h ω₂| ≤ H) :
    |(∫ ω, w₁ ω ∂ν)⁻¹ * (∫ ω, w₁ ω * h ω ∂ν) -
     (∫ ω, w₂ ω ∂ν)⁻¹ * (∫ ω, w₂ ω * h ω ∂ν)| ≤ Real.tanh β * H := by
  have hZpos : ∀ w : Ω → ℝ, Continuous w → (∀ ω, 0 < w ω) → 0 < ∫ ω, w ω ∂ν := by
    intro w hw_cont hw_pos
    obtain ⟨ω₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw_cont.continuousOn
    have hle : ∫ _ω, w ω₀ ∂ν ≤ ∫ ω, w ω ∂ν :=
      integral_mono (integrable_const _) (integrable_of_cont hw_cont) fun ω => hmin (Set.mem_univ ω)
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hw_pos ω₀) hle
  set Z₁ : ℝ := ∫ ω, w₁ ω ∂ν
  set Z₂ : ℝ := ∫ ω, w₂ ω ∂ν
  have hZ₁_pos : 0 < Z₁ := hZpos w₁ hw₁_cont hw₁_pos
  have hZ₂_pos : 0 < Z₂ := hZpos w₂ hw₂_cont hw₂_pos
  let p : Ω → ℝ := fun ω => Z₁⁻¹ * w₁ ω
  let X : Ω → ℝ := fun ω => w₂ ω / w₁ ω
  have hp_cont : Continuous p := continuous_const.mul hw₁_cont
  have hp_nn : ∀ ω, 0 ≤ p ω := fun ω => mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) (hw₁_pos ω).le
  have hp_int : ∫ ω, p ω ∂ν = 1 := by
    simp only [p]
    rw [integral_const_mul, inv_mul_cancel₀ hZ₁_pos.ne']
  have hX_cont : Continuous X := hw₂_cont.div hw₁_cont fun ω => (hw₁_pos ω).ne'
  have hμ_eq : ∫ ω, p ω * X ω ∂ν = Z₂ / Z₁ := by
    have hfun : (fun ω => p ω * X ω) = fun ω => Z₁⁻¹ * w₂ ω := by
      funext ω
      simp only [p, X]
      field_simp [(hw₁_pos ω).ne']
    rw [hfun, integral_const_mul, div_eq_inv_mul]
  -- Midpoint `c` of `h` so `|h ω - c| ≤ H / 2`.
  obtain ⟨ω_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh_cont.continuousOn
  obtain ⟨ω_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh_cont.continuousOn
  set c : ℝ := (h ω_min + h ω_max) / 2 with hc
  have hspan : h ω_max - h ω_min ≤ H := by
    have hle := hosc ω_max ω_min
    have hord : h ω_min ≤ h ω_max := hmin (Set.mem_univ ω_max)
    rw [abs_of_nonneg (sub_nonneg.mpr hord)] at hle
    exact hle
  have hhc : ∀ ω, |h ω - c| ≤ H / 2 := fun ω => by
    have h1 : h ω_min ≤ h ω := hmin (Set.mem_univ ω)
    have h2 : h ω ≤ h ω_max := hmax (Set.mem_univ ω)
    exact abs_le.mpr ⟨by linarith [hc], by linarith [hc]⟩
  have hdiff_eq :
      Z₂⁻¹ * (∫ ω, w₂ ω * h ω ∂ν) - Z₁⁻¹ * (∫ ω, w₁ ω * h ω ∂ν) =
        ∫ ω, p ω * (X ω / (Z₂ / Z₁) - 1) * (h ω - c) ∂ν := by
    have hpt :
        (fun ω => p ω * (X ω / (Z₂ / Z₁) - 1) * (h ω - c)) =
          fun ω => (Z₂⁻¹ * (w₂ ω * h ω) - Z₁⁻¹ * (w₁ ω * h ω)) -
            (c * Z₂⁻¹ * w₂ ω - c * Z₁⁻¹ * w₁ ω) := by
      funext ω
      simp only [p, X]
      field_simp [hZ₁_pos.ne', hZ₂_pos.ne', (hw₁_pos ω).ne']
    rw [hpt]
    have h1 : Integrable (fun ω => Z₂⁻¹ * (w₂ ω * h ω)) ν :=
      (integrable_of_cont (hw₂_cont.mul hh_cont)).const_mul Z₂⁻¹
    have h2 : Integrable (fun ω => Z₁⁻¹ * (w₁ ω * h ω)) ν :=
      (integrable_of_cont (hw₁_cont.mul hh_cont)).const_mul Z₁⁻¹
    have h3 : Integrable (fun ω => c * Z₂⁻¹ * w₂ ω) ν :=
      (integrable_of_cont hw₂_cont).const_mul (c * Z₂⁻¹)
    have h4 : Integrable (fun ω => c * Z₁⁻¹ * w₁ ω) ν :=
      (integrable_of_cont hw₁_cont).const_mul (c * Z₁⁻¹)
    have h12 : Integrable (fun ω => Z₂⁻¹ * (w₂ ω * h ω) - Z₁⁻¹ * (w₁ ω * h ω)) ν := h1.sub h2
    have h34 : Integrable (fun ω => c * Z₂⁻¹ * w₂ ω - c * Z₁⁻¹ * w₁ ω) ν := h3.sub h4
    rw [integral_sub h12 h34, integral_sub h1 h2, integral_sub h3 h4,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    have hcancel : c * Z₂⁻¹ * Z₂ - c * Z₁⁻¹ * Z₁ = 0 := by
      field_simp [hZ₁_pos.ne', hZ₂_pos.ne']
      ring
    linarith
  have htv := sharp_tv_tilting_bound hp_cont hp_nn hp_int hX_cont
    (Real.exp_pos (-2 * β)) (Real.exp_le_exp.mpr (by linarith)) hratio
  dsimp only at htv
  rw [hμ_eq, sqrt_exp_ratio_eq_tanh] at htv
  rw [abs_sub_comm, hdiff_eq]
  have hcont_abs : Continuous (fun ω => p ω * |X ω / (Z₂ / Z₁) - 1|) :=
    hp_cont.mul ((hX_cont.div_const _).sub continuous_const).abs
  have hcont_integrand : Continuous (fun ω => p ω * (X ω / (Z₂ / Z₁) - 1) * (h ω - c)) :=
    (hp_cont.mul ((hX_cont.div_const _).sub continuous_const)).mul (hh_cont.sub continuous_const)
  calc |∫ ω, p ω * (X ω / (Z₂ / Z₁) - 1) * (h ω - c) ∂ν|
      ≤ ∫ ω, |p ω * (X ω / (Z₂ / Z₁) - 1) * (h ω - c)| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun ω => p ω * (X ω / (Z₂ / Z₁) - 1) * (h ω - c))
    _ ≤ ∫ ω, (p ω * |X ω / (Z₂ / Z₁) - 1|) * (H / 2) ∂ν := by
        refine integral_mono (integrable_of_cont hcont_integrand.abs)
          (integrable_of_cont (hcont_abs.mul continuous_const)) fun ω => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hp_nn ω)]
        exact mul_le_mul_of_nonneg_left (hhc ω) (mul_nonneg (hp_nn ω) (abs_nonneg _))
    _ = ((1 / 2 : ℝ) * ∫ ω, p ω * |X ω / (Z₂ / Z₁) - 1| ∂ν) * H := by
        rw [integral_mul_const]; ring
    _ ≤ Real.tanh β * H := mul_le_mul_of_nonneg_right htv hH

/-! ## 2. Exact 4D Link–Plaquette Interdependence & Depth Geometry -/

/-- All links `l' ≠ l` sharing a positively ordered elementary plaquette with `l`. -/
def linkNeighbors (l : Link) : Finset Link :=
  ((linkCoplaquettes l).biUnion plaquetteBoundaryLinks).erase l

/-- Characterization of `linkNeighbors l`: links `l' ≠ l` sharing an ordered plaquette with `l`. -/
theorem mem_linkNeighbors (l l' : Link) :
    l' ∈ linkNeighbors l ↔
      l' ≠ l ∧ ∃ p : Plaquette,
        IsOrderedPlaquette p ∧ l ∈ plaquetteBoundaryLinks p ∧ l' ∈ plaquetteBoundaryLinks p := by
  unfold linkNeighbors
  rw [Finset.mem_erase, Finset.mem_biUnion]
  constructor
  · rintro ⟨hne, p, hp, hl'⟩
    rcases (mem_linkCoplaquettes l p).mp hp with ⟨hord, hl⟩
    exact ⟨hne, p, hord, hl, hl'⟩
  · rintro ⟨hne, p, hord, hl, hl'⟩
    exact ⟨hne, p, (mem_linkCoplaquettes l p).mpr ⟨hord, hl⟩, hl'⟩

/-- Symmetry of link adjacency via shared plaquettes. -/
lemma mem_linkNeighbors_symm {l l' : Link} :
    l' ∈ linkNeighbors l ↔ l ∈ linkNeighbors l' := by
  rw [mem_linkNeighbors, mem_linkNeighbors]
  constructor <;> rintro ⟨hne, p, hord, h1, h2⟩ <;> exact ⟨hne.symm, p, hord, h2, h1⟩

/-- Exact 4D link–link Dobrushin neighborhood size:
    every link shares an ordered plaquette with exactly `18 = 6 * 3` other links. -/
theorem linkNeighbors_card (l : Link) :
    (linkNeighbors l).card = 18 := by
  have heq : linkNeighbors l =
      (linkCoplaquettes l).biUnion (fun p => (plaquetteBoundaryLinks p).erase l) := by
    ext l'
    simp only [linkNeighbors, Finset.mem_erase, Finset.mem_biUnion]
    tauto
  rw [heq, Finset.card_biUnion]
  · have hsum : ∀ p ∈ linkCoplaquettes l, ((plaquetteBoundaryLinks p).erase l).card = 3 := by
      intro p hp
      have hlp : l ∈ plaquetteBoundaryLinks p := ((mem_linkCoplaquettes l p).mp hp).2
      rw [Finset.card_erase_of_mem hlp, plaquetteBoundaryLinks_card]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, linkCoplaquettes_card]
    rfl
  · intro p₁ hp₁ p₂ hp₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro l' hl'₁ hl'₂
    rw [Finset.mem_erase] at hl'₁ hl'₂
    have hp₁' := (mem_linkCoplaquettes l p₁).mp hp₁
    have hp₂' := (mem_linkCoplaquettes l p₂).mp hp₂
    exact hne (plaquette_eq_of_two_shared_links p₁ p₂ hp₁'.1 hp₂'.1 l l' hl'₁.1.symm
      hp₁'.2 hl'₁.2 hp₂'.2 hl'₂.2)

/-- Every boundary link `l` of a plaquette `p` has both endpoints in `[p.site ν, p.site ν + 1]`
    in every coordinate `ν : Fin 4`. -/
lemma plaquetteBoundaryLinks_coord_bounds {p : Plaquette} {l : Link}
    (hl : l ∈ plaquetteBoundaryLinks p) (ν : Fin 4) :
    (p.site ν ≤ l.site ν ∧ l.site ν ≤ p.site ν + 1) ∧
    (p.site ν ≤ l.site ν + unitStep l.dir ν ∧ l.site ν + unitStep l.dir ν ≤ p.site ν + 1) := by
  unfold plaquetteBoundaryLinks at hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  have hne : p.dir1 ≠ p.dir2 := p.h_ne
  rcases hl with rfl | rfl | rfl | rfl <;>
  · dsimp only [shiftSite, unitStep]
    split_ifs <;> omega

/-- Any two neighbor links `l, l'` differ by at most `1` in both start and end coordinates. -/
lemma linkNeighbors_coord_diff_le_one {l l' : Link} (h : l' ∈ linkNeighbors l) (ν : Fin 4) :
    (|l.site ν - l'.site ν| ≤ 1) ∧
    (|(l.site ν + unitStep l.dir ν) - (l'.site ν + unitStep l'.dir ν)| ≤ 1) := by
  rcases (mem_linkNeighbors l l').mp h with ⟨_, p, _, hl, hl'⟩
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := plaquetteBoundaryLinks_coord_bounds hl ν
  obtain ⟨⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩ := plaquetteBoundaryLinks_coord_bounds hl' ν
  constructor <;> rw [abs_le] <;> constructor <;> omega

/-- Box half-width along axis `ν` (`Lt` along time axis `0`, `Ls` along spatial axes). -/
def boxBound (Λ : SymmetricBox) (ν : Fin 4) : ℤ :=
  if ν = 0 then (Λ.Lt : ℤ) else (Λ.Ls : ℤ)

/-- Coordinate characterization of membership in `Λ.boxSites`. -/
lemma mem_boxSites_iff (Λ : SymmetricBox) (x : Site) :
    x ∈ Λ.boxSites ↔ ∀ ν : Fin 4, -boxBound Λ ν ≤ x ν ∧ x ν ≤ boxBound Λ ν := by
  unfold SymmetricBox.boxSites boxBound
  simp only [Fintype.mem_piFinset]
  constructor
  · intro h ν
    have hν := h ν
    split_ifs at hν ⊢
    · exact Finset.mem_Icc.mp hν
    · exact Finset.mem_Icc.mp hν
  · intro h ν
    have hν := h ν
    split_ifs at hν ⊢
    · exact Finset.mem_Icc.mpr hν
    · exact Finset.mem_Icc.mpr hν

/-- Coordinate characterization of membership in `Λ.boxLinks`. -/
lemma mem_boxLinks_iff (Λ : SymmetricBox) (l : Link) :
    l ∈ Λ.boxLinks ↔ l.site ∈ Λ.boxSites ∧ shiftSite l.site l.dir ∈ Λ.boxSites := by
  unfold SymmetricBox.boxLinks
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨x, d⟩, hx, hmk⟩, hsh⟩
    have hx' : x ∈ Λ.boxSites := (Finset.mem_product.mp hx).1
    cases hmk
    exact ⟨hx', hsh⟩
  · rintro ⟨hs, hsh⟩
    exact ⟨⟨(l.site, l.dir), Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩, hsh⟩

/-- Coordinate characterization of membership in `Λ.boxPlaquettes`. -/
lemma mem_boxPlaquettes_iff (Λ : SymmetricBox) (p : Plaquette) :
    p ∈ Λ.boxPlaquettes ↔
      IsOrderedPlaquette p ∧
      p.site ∈ Λ.boxSites ∧
      shiftSite p.site p.dir1 ∈ Λ.boxSites ∧
      shiftSite p.site p.dir2 ∈ Λ.boxSites ∧
      shiftSite (shiftSite p.site p.dir1) p.dir2 ∈ Λ.boxSites := by
  unfold SymmetricBox.boxPlaquettes IsOrderedPlaquette
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨x, ⟨⟨d1, d2⟩, hlt⟩⟩, hx, hmk⟩, h1, h2, h3⟩
    have hx' : x ∈ Λ.boxSites := (Finset.mem_product.mp hx).1
    cases hmk
    exact ⟨hlt, hx', h1, h2, h3⟩
  · rintro ⟨hlt, h0, h1, h2, h3⟩
    refine ⟨⟨(p.site, ⟨(p.dir1, p.dir2), hlt⟩),
      Finset.mem_product.mpr ⟨h0, Finset.mem_univ _⟩, ?_⟩, h1, h2, h3⟩
    cases p
    rfl

/-- Every boundary link of a box plaquette lies in `Λ.boxLinks`. -/
lemma plaquetteBoundaryLinks_subset_boxLinks (Λ : SymmetricBox) {p : Plaquette}
    (hp : p ∈ Λ.boxPlaquettes) :
    plaquetteBoundaryLinks p ⊆ Λ.boxLinks := by
  rcases (mem_boxPlaquettes_iff Λ p).mp hp with ⟨_, h0, h1, h2, h3⟩
  have hcomm : shiftSite (shiftSite p.site p.dir2) p.dir1 =
      shiftSite (shiftSite p.site p.dir1) p.dir2 := by
    funext ν; simp [shiftSite, unitStep]; ring
  intro l hl
  rw [mem_boxLinks_iff]
  unfold plaquetteBoundaryLinks at hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨h0, h1⟩
  · exact ⟨h1, h3⟩
  · rw [hcomm]; exact ⟨h2, h3⟩
  · exact ⟨h0, h2⟩

/-- Coordinate margin of link `l` inside `Λ` along axis `ν`. -/
def linkCoordMargin (Λ : SymmetricBox) (l : Link) (ν : Fin 4) : ℤ :=
  min (boxBound Λ ν + l.site ν) (boxBound Λ ν - (l.site ν + unitStep l.dir ν))

/-- Signed interior depth of link `l` inside `Λ`. -/
def linkDepthInt (Λ : SymmetricBox) (l : Link) : ℤ :=
  min (min (linkCoordMargin Λ l 0) (linkCoordMargin Λ l 1))
      (min (linkCoordMargin Λ l 2) (linkCoordMargin Λ l 3))

/-- Nonnegative interior depth of link `l` inside `Λ`. -/
def linkDepth (Λ : SymmetricBox) (l : Link) : ℕ :=
  (linkDepthInt Λ l).toNat

lemma le_linkDepthInt_iff (Λ : SymmetricBox) (l : Link) (D : ℤ) :
    D ≤ linkDepthInt Λ l ↔
      ∀ ν : Fin 4, -boxBound Λ ν + D ≤ l.site ν ∧ l.site ν + unitStep l.dir ν ≤ boxBound Λ ν - D := by
  unfold linkDepthInt linkCoordMargin
  simp only [le_min_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ν
    fin_cases ν <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    omega

lemma le_linkDepth_of_le_linkDepthInt (Λ : SymmetricBox) (l : Link) (D : ℕ)
    (h : (D : ℤ) ≤ linkDepthInt Λ l) : D ≤ linkDepth Λ l := by
  unfold linkDepth
  omega

lemma one_le_linkDepthInt_of_one_le_linkDepth (Λ : SymmetricBox) (l : Link)
    (h : 1 ≤ linkDepth Λ l) : (1 : ℤ) ≤ linkDepthInt Λ l := by
  unfold linkDepth at h
  omega

/-- If `0 ≤ linkDepthInt Λ l`, then `l ∈ Λ.boxLinks`. -/
lemma mem_boxLinks_of_nonneg_depth (Λ : SymmetricBox) (l : Link) (h0 : 0 ≤ linkDepthInt Λ l) :
    l ∈ Λ.boxLinks := by
  have h := (le_linkDepthInt_iff Λ l 0).mp h0
  rw [mem_boxLinks_iff, mem_boxSites_iff, mem_boxSites_iff]
  refine ⟨fun ν => ?_, fun ν => ?_⟩
  · have hν := h ν
    have hu : 0 ≤ unitStep l.dir ν := by unfold unitStep; split_ifs <;> omega
    omega
  · have hν := h ν
    have hu : 0 ≤ unitStep l.dir ν := by unfold unitStep; split_ifs <;> omega
    unfold shiftSite
    omega

/-- `linkDepth Λ` is 1-Lipschitz along plaquette-sharing link neighbors. -/
lemma linkDepth_le_succ_of_neighbor (Λ : SymmetricBox) {l l' : Link}
    (h : l' ∈ linkNeighbors l) :
    linkDepth Λ l ≤ linkDepth Λ l' + 1 := by
  have hmargin : ∀ ν : Fin 4, linkCoordMargin Λ l ν ≤ linkCoordMargin Λ l' ν + 1 := by
    intro ν
    obtain ⟨h1, h2⟩ := linkNeighbors_coord_diff_le_one h ν
    rw [abs_le] at h1 h2
    unfold linkCoordMargin
    omega
  have hint : linkDepthInt Λ l ≤ linkDepthInt Λ l' + 1 := by
    have h0 := hmargin 0; have h1 := hmargin 1; have h2 := hmargin 2; have h3 := hmargin 3
    unfold linkDepthInt
    omega
  unfold linkDepth
  omega

/-- If `linkDepth Λ l ≥ 1`, then ALL 6 ordered coplaquettes of `l` lie inside `Λ.boxPlaquettes`. -/
lemma linkCoplaquettes_subset_boxPlaquettes_of_depth_pos (Λ : SymmetricBox) {l : Link}
    (hdepth : 1 ≤ linkDepth Λ l) :
    linkCoplaquettes l ⊆ Λ.boxPlaquettes := by
  have hcoord := (le_linkDepthInt_iff Λ l 1).mp (one_le_linkDepthInt_of_one_le_linkDepth Λ l hdepth)
  intro p hp
  rcases (mem_linkCoplaquettes l p).mp hp with ⟨hord, hlp⟩
  rw [mem_boxPlaquettes_iff]
  have hsite_in : ∀ y : Site,
      (∀ ν : Fin 4, p.site ν ≤ y ν ∧ y ν ≤ p.site ν + 1) → y ∈ Λ.boxSites := by
    intro y hy
    rw [mem_boxSites_iff]
    intro ν
    obtain ⟨⟨h1a, h1b⟩, _⟩ := plaquetteBoundaryLinks_coord_bounds hlp ν
    have hν := hcoord ν
    have hu : 0 ≤ unitStep l.dir ν := by unfold unitStep; split_ifs <;> omega
    have hyν := hy ν
    omega
  refine ⟨hord, hsite_in p.site (fun ν => by omega),
    hsite_in (shiftSite p.site p.dir1) (fun ν => by unfold shiftSite unitStep; split_ifs <;> omega),
    hsite_in (shiftSite p.site p.dir2) (fun ν => by unfold shiftSite unitStep; split_ifs <;> omega),
    hsite_in (shiftSite (shiftSite p.site p.dir1) p.dir2) (fun ν => by
      have hne : p.dir1 ≠ p.dir2 := p.h_ne
      unfold shiftSite unitStep
      split_ifs <;> omega)⟩

/-- Monotonicity of box sites, links, and plaquettes under box enlargement `Λ₁ ≤ Λ₂`. -/
lemma boxSites_subset_of_le {Λ₁ Λ₂ : SymmetricBox} (hLs : Λ₁.Ls ≤ Λ₂.Ls) (hLt : Λ₁.Lt ≤ Λ₂.Lt) :
    Λ₁.boxSites ⊆ Λ₂.boxSites := by
  intro x hx
  rw [mem_boxSites_iff] at hx ⊢
  intro ν
  have hν := hx ν
  unfold boxBound at hν ⊢
  split_ifs at hν ⊢ <;> omega

lemma boxLinks_subset_of_le {Λ₁ Λ₂ : SymmetricBox} (hLs : Λ₁.Ls ≤ Λ₂.Ls) (hLt : Λ₁.Lt ≤ Λ₂.Lt) :
    Λ₁.boxLinks ⊆ Λ₂.boxLinks := by
  intro l hl
  rw [mem_boxLinks_iff] at hl ⊢
  exact ⟨boxSites_subset_of_le hLs hLt hl.1, boxSites_subset_of_le hLs hLt hl.2⟩

lemma boxPlaquettes_subset_of_le {Λ₁ Λ₂ : SymmetricBox} (hLs : Λ₁.Ls ≤ Λ₂.Ls) (hLt : Λ₁.Lt ≤ Λ₂.Lt) :
    Λ₁.boxPlaquettes ⊆ Λ₂.boxPlaquettes := by
  intro p hp
  rw [mem_boxPlaquettes_iff] at hp ⊢
  rcases hp with ⟨hord, h0, h1, h2, h3⟩
  have hsub := boxSites_subset_of_le hLs hLt
  exact ⟨hord, hsub h0, hsub h1, hsub h2, hsub h3⟩

/-! ## 3. Coupling-Free Greedy Weighted Oscillation Contraction Engine -/

/-- Single-coordinate oscillation `δ_i(f) = sup_{U, u} |f(U) - f(update U i u)|`. -/
def oscAt {V : Type*} [DecidableEq V] {S : Type*} (i : V) (f : (V → S) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ U : V → S, ∃ u : S, r = |f U - f (Function.update U i u)|}

lemma oscAt_nonneg {V : Type*} [DecidableEq V] {S : Type*} [Nonempty S]
    (i : V) {f : (V → S) → ℝ} (hbdd : ∃ M : ℝ, ∀ U, |f U| ≤ M) :
    0 ≤ oscAt i f := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨u₀⟩ := ‹Nonempty S›
  have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ U : V → S, ∃ u : S, r = |f U - f (Function.update U i u)|} :=
    ⟨fun _ => u₀, u₀, by simp⟩
  have htop : BddAbove {r : ℝ | ∃ U : V → S, ∃ u : S, r = |f U - f (Function.update U i u)|} := by
    refine ⟨2 * M, ?_⟩
    rintro r ⟨U, u, rfl⟩
    calc |f U - f (Function.update U i u)|
        ≤ |f U| + |f (Function.update U i u)| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM U) (hM _)
      _ = 2 * M := by ring
  exact le_csSup htop hmem

lemma abs_sub_update_le_oscAt {V : Type*} [DecidableEq V] {S : Type*}
    (i : V) {f : (V → S) → ℝ} (hbdd : ∃ M : ℝ, ∀ U, |f U| ≤ M)
    (U : V → S) (u : S) :
    |f U - f (Function.update U i u)| ≤ oscAt i f := by
  obtain ⟨M, hM⟩ := hbdd
  have htop : BddAbove {r : ℝ | ∃ U : V → S, ∃ u : S, r = |f U - f (Function.update U i u)|} := by
    refine ⟨2 * M, ?_⟩
    rintro r ⟨U', u', rfl⟩
    calc |f U' - f (Function.update U' i u')|
        ≤ |f U'| + |f (Function.update U' i u')| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM U') (hM _)
      _ = 2 * M := by ring
  exact le_csSup htop ⟨U, u, rfl⟩

lemma oscAt_le {V : Type*} [DecidableEq V] {S : Type*} [Nonempty S]
    (i : V) {f : (V → S) → ℝ} {c : ℝ}
    (hc : ∀ U : V → S, ∀ u : S, |f U - f (Function.update U i u)| ≤ c) :
    oscAt i f ≤ c := by
  obtain ⟨u₀⟩ := ‹Nonempty S›
  refine csSup_le ⟨0, fun _ => u₀, u₀, by simp⟩ ?_
  rintro r ⟨U, u, rfl⟩
  exact hc U u

lemma oscAt_eq_zero_of_indep {V : Type*} [DecidableEq V] {S : Type*} [Nonempty S]
    (i : V) {f : (V → S) → ℝ} (hbdd : ∃ M : ℝ, ∀ U, |f U| ≤ M)
    (hindep : ∀ U : V → S, ∀ u : S, f (Function.update U i u) = f U) :
    oscAt i f = 0 :=
  le_antisymm (oscAt_le i fun U u => by rw [hindep U u, sub_self, abs_zero]) (oscAt_nonneg i hbdd)

lemma bounded_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, ∀ x : X, |f x| ≤ M := by
  obtain ⟨x₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
  exact ⟨|f x₀|, fun x => hmax (Set.mem_univ x)⟩

/-- Coordinate-by-coordinate telescoping bound: `|f U - f U'| ≤ ∑ i, oscAt i f`. -/
lemma abs_sub_le_sum_oscAt {V : Type*} [Fintype V] [DecidableEq V] {S : Type*} [Nonempty S]
    {f : (V → S) → ℝ} (hbdd : ∃ M : ℝ, ∀ U, |f U| ≤ M) (U U' : V → S) :
    |f U - f U'| ≤ ∑ i : V, oscAt i f := by
  have hgen : ∀ s : Finset V, ∀ W : V → S, (∀ k, k ∉ s → W k = U' k) →
      |f W - f U'| ≤ ∑ i ∈ s, oscAt i f := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W hW
      have heq : W = U' := funext fun k => hW k (Finset.notMem_empty k)
      rw [heq, sub_self, abs_zero, Finset.sum_empty]
    | insert a s' ha ih =>
      intro W hW
      let W₁ := Function.update W a (U' a)
      have hW₁ : ∀ k, k ∉ s' → W₁ k = U' k := by
        intro k hk
        by_cases hka : k = a
        · subst hka; simp [W₁]
        · simp only [W₁, Function.update_of_ne hka]
          exact hW k (by simp [hka, hk])
      have h1 : |f W - f W₁| ≤ oscAt a f := abs_sub_update_le_oscAt a hbdd W (U' a)
      have h2 : |f W₁ - f U'| ≤ ∑ i ∈ s', oscAt i f := ih W₁ hW₁
      rw [Finset.sum_insert ha]
      calc |f W - f U'| = |(f W - f W₁) + (f W₁ - f U')| := by ring_nf
        _ ≤ |f W - f W₁| + |f W₁ - f U'| := abs_add_le _ _
        _ ≤ oscAt a f + ∑ i ∈ s', oscAt i f := add_le_add h1 h2
  exact hgen Finset.univ U (fun k hk => (hk (Finset.mem_univ k)).elim)

/-- **Coupling-Free Greedy Weighted Oscillation Contraction Theorem**:
    Given two normalized functionals `E₁, E₂` invariant under single-site Markov kernels `K i`
    for `i ∈ I`, with Dobrushin matrix `C` and positive weights `w` satisfying `w j ≥ 1` off `I`
    and `∑ j, C i j * w j ≤ θ * w i` (`θ < 1`) on `I`, we have
    `|E₁ f - E₂ f| ≤ ∑ j, w j * oscAt j f` for every continuous `f`. -/
theorem greedy_weighted_oscillation_contraction
    {V : Type*} [Fintype V] [DecidableEq V]
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    (I : Finset V)
    (K : V → ((V → S) → ℝ) → ((V → S) → ℝ))
    (C : V → V → ℝ) (w : V → ℝ) (θ : ℝ)
    (hw_pos : ∀ j : V, 0 < w j)
    (hw_bdry : ∀ j : V, j ∉ I → 1 ≤ w j)
    (hθ_lt : θ < 1)
    (hC_w : ∀ i ∈ I, ∑ j : V, C i j * w j ≤ θ * w i)
    (hK_cont : ∀ i ∈ I, ∀ f : (V → S) → ℝ, Continuous f → Continuous (K i f))
    (hK_self : ∀ i ∈ I, ∀ f : (V → S) → ℝ, Continuous f → oscAt i (K i f) = 0)
    (hK_other : ∀ i ∈ I, ∀ j : V, j ≠ i → ∀ f : (V → S) → ℝ, Continuous f →
      oscAt j (K i f) ≤ oscAt j f + C i j * oscAt i f)
    (hC_nn : ∀ i j : V, 0 ≤ C i j)
    (E₁ E₂ : ((V → S) → ℝ) → ℝ)
    (hE₁ : ∀ i ∈ I, ∀ f : (V → S) → ℝ, Continuous f → E₁ (K i f) = E₁ f)
    (hE₂ : ∀ i ∈ I, ∀ f : (V → S) → ℝ, Continuous f → E₂ (K i f) = E₂ f)
    (hE_osc : ∀ g : (V → S) → ℝ, Continuous g → ∀ R : ℝ,
      (∀ U U' : V → S, |g U - g U'| ≤ R) → |E₁ g - E₂ g| ≤ R)
    (f : (V → S) → ℝ) (hf : Continuous f) :
    |E₁ f - E₂ f| ≤ ∑ j : V, w j * oscAt j f := by
  let Φ : ((V → S) → ℝ) → ℝ := fun g => ∑ j : V, w j * oscAt j g
  have hΦ_nonneg : ∀ g : (V → S) → ℝ, Continuous g → 0 ≤ Φ g := fun g hg =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw_pos j).le (oscAt_nonneg j (bounded_of_continuous_compact hg))
  -- Trivial case: empty interior `I = ∅`.
  by_cases hI : I.Nonempty
  · -- One-step weighted Lyapunov contraction on `I`.
    have hstep : ∀ g : (V → S) → ℝ, Continuous g → ∀ i ∈ I,
        Φ (K i g) + (1 - θ) * (w i * oscAt i g) ≤ Φ g := by
      intro g hg i hi
      have hg_bdd := bounded_of_continuous_compact hg
      have hosc_i_nn : 0 ≤ oscAt i g := oscAt_nonneg i hg_bdd
      have hΦ_pi :
          Φ (K i g) = ∑ j ∈ Finset.univ.erase i, w j * oscAt j (K i g) := by
        dsimp only [Φ]
        rw [← Finset.add_sum_erase Finset.univ (fun j => w j * oscAt j (K i g)) (Finset.mem_univ i),
            hK_self i hi g hg, mul_zero, zero_add]
      have hΦ_g :
          Φ g = w i * oscAt i g + ∑ j ∈ Finset.univ.erase i, w j * oscAt j g := by
        dsimp only [Φ]
        rw [← Finset.add_sum_erase Finset.univ (fun j => w j * oscAt j g) (Finset.mem_univ i)]
      have hsum_le :
          ∑ j ∈ Finset.univ.erase i, w j * oscAt j (K i g) ≤
            (∑ j ∈ Finset.univ.erase i, w j * oscAt j g) +
            (∑ j ∈ Finset.univ.erase i, C i j * w j) * oscAt i g := by
        calc ∑ j ∈ Finset.univ.erase i, w j * oscAt j (K i g)
            ≤ ∑ j ∈ Finset.univ.erase i, w j * (oscAt j g + C i j * oscAt i g) := by
              refine Finset.sum_le_sum fun j hj => ?_
              exact mul_le_mul_of_nonneg_left
                (hK_other i hi j (Finset.ne_of_mem_erase hj) g hg) (hw_pos j).le
          _ = (∑ j ∈ Finset.univ.erase i, w j * oscAt j g) +
              ∑ j ∈ Finset.univ.erase i, (C i j * w j) * oscAt i g := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = (∑ j ∈ Finset.univ.erase i, w j * oscAt j g) +
              (∑ j ∈ Finset.univ.erase i, C i j * w j) * oscAt i g := by
              rw [Finset.sum_mul]
      have hC_erase :
          ∑ j ∈ Finset.univ.erase i, C i j * w j ≤ θ * w i := by
        calc ∑ j ∈ Finset.univ.erase i, C i j * w j
            ≤ ∑ j : V, C i j * w j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
                (fun j _ _ => mul_nonneg (hC_nn i j) (hw_pos j).le)
          _ ≤ θ * w i := hC_w i hi
      have hmul_C : (∑ j ∈ Finset.univ.erase i, C i j * w j) * oscAt i g ≤
          (θ * w i) * oscAt i g :=
        mul_le_mul_of_nonneg_right hC_erase hosc_i_nn
      linarith
    -- Define the greedy choice of `i ∈ I` maximizing `w i * oscAt i g`.
    let bestIdx : ((V → S) → ℝ) → V := fun g =>
      Classical.choose (I.exists_max_image (fun i => w i * oscAt i g) hI)
    have hbest_mem : ∀ g, bestIdx g ∈ I := fun g =>
      (Classical.choose_spec (I.exists_max_image (fun i => w i * oscAt i g) hI)).1
    have hbest_max : ∀ g, ∀ i ∈ I, w i * oscAt i g ≤ w (bestIdx g) * oscAt (bestIdx g) g :=
      fun g => (Classical.choose_spec (I.exists_max_image (fun i => w i * oscAt i g) hI)).2
    let seq : ℕ → ((V → S) → ℝ) := fun k =>
      Nat.rec f (fun _ g => K (bestIdx g) g) k
    have hseq_props : ∀ k : ℕ,
        Continuous (seq k) ∧ E₁ (seq k) = E₁ f ∧ E₂ (seq k) = E₂ f ∧ Φ (seq k) ≤ Φ f ∧
        (1 - θ) * ∑ t ∈ Finset.range k, w (bestIdx (seq t)) * oscAt (bestIdx (seq t)) (seq t) ≤
          Φ f - Φ (seq k) := by
      intro k
      induction k with
      | zero =>
        exact ⟨hf, rfl, rfl, by simp [seq], by simp [seq]⟩
      | succ k ih =>
        rcases ih with ⟨hcont_k, hE1_k, hE2_k, hΦ_k, hsum_k⟩
        let i₀ := bestIdx (seq k)
        have hi₀ : i₀ ∈ I := hbest_mem (seq k)
        have hcont_next : Continuous (seq (k + 1)) := hK_cont i₀ hi₀ (seq k) hcont_k
        have hstep_k := hstep (seq k) hcont_k i₀ hi₀
        have hMi_nn : 0 ≤ w i₀ * oscAt i₀ (seq k) :=
          mul_nonneg (hw_pos i₀).le (oscAt_nonneg i₀ (bounded_of_continuous_compact hcont_k))
        have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt
        refine ⟨hcont_next, ?_, ?_, ?_, ?_⟩
        · change E₁ (K i₀ (seq k)) = E₁ f
          rw [hE₁ i₀ hi₀ (seq k) hcont_k, hE1_k]
        · change E₂ (K i₀ (seq k)) = E₂ f
          rw [hE₂ i₀ hi₀ (seq k) hcont_k, hE2_k]
        · change Φ (K i₀ (seq k)) ≤ Φ f
          nlinarith
        · rw [Finset.sum_range_succ, mul_add]
          change (1 - θ) * ∑ t ∈ Finset.range k, w (bestIdx (seq t)) * oscAt (bestIdx (seq t)) (seq t) +
              (1 - θ) * (w i₀ * oscAt i₀ (seq k)) ≤ Φ f - Φ (K i₀ (seq k))
          linarith
    -- For every `M ≥ 1`, pick `k < M` with minimal greedy score `≤ Φ f / ((1 - θ) M)`.
    set Cw : ℝ := ∑ i ∈ I, (w i)⁻¹
    have hCw_nn : 0 ≤ Cw := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hw_pos i).le
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt
    have hbound_M : ∀ M : ℕ, 1 ≤ M →
        |E₁ f - E₂ f| ≤ Φ f + (Cw * Φ f / (1 - θ)) / (M : ℝ) := by
      intro M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hsum_le :
          ∑ t ∈ Finset.range M, w (bestIdx (seq t)) * oscAt (bestIdx (seq t)) (seq t) ≤
            Φ f / (1 - θ) := by
        rcases hseq_props M with ⟨hcontM, _, _, _, hsumM⟩
        have hΦM_nn := hΦ_nonneg (seq M) hcontM
        rw [le_div_iff₀ h1θ]
        linarith
      have hex_k : ∃ k ∈ Finset.range M,
          w (bestIdx (seq k)) * oscAt (bestIdx (seq k)) (seq k) ≤ Φ f / (1 - θ) / (M : ℝ) := by
        by_contra hall
        push Not at hall
        have hstrict :
            ∑ _t ∈ Finset.range M, (Φ f / (1 - θ) / (M : ℝ)) <
              ∑ t ∈ Finset.range M, w (bestIdx (seq t)) * oscAt (bestIdx (seq t)) (seq t) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
        have hMcancel : (M : ℝ) * (Φ f / (1 - θ) / (M : ℝ)) = Φ f / (1 - θ) := by
          field_simp [hMpos.ne']
        linarith
      obtain ⟨k, _, hk_le⟩ := hex_k
      rcases hseq_props k with ⟨hcont_k, hE1_k, hE2_k, hΦ_k, _⟩
      set g := seq k
      have hg_bdd := bounded_of_continuous_compact hcont_k
      have hsum_osc :
          ∑ j : V, oscAt j g ≤ Φ f + (Cw * Φ f / (1 - θ)) / (M : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V => j ∈ I) (fun j => oscAt j g)]
        have hpartI :
            ∑ j ∈ Finset.univ.filter (fun j : V => j ∈ I), oscAt j g ≤
              (Cw * Φ f / (1 - θ)) / (M : ℝ) := by
          have hfilt : Finset.univ.filter (fun j : V => j ∈ I) = I := by
            ext j; simp
          rw [hfilt]
          calc ∑ i ∈ I, oscAt i g
              ≤ ∑ i ∈ I, (w i)⁻¹ * (Φ f / (1 - θ) / (M : ℝ)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hwi := hw_pos i
                have hle_i : w i * oscAt i g ≤ Φ f / (1 - θ) / (M : ℝ) :=
                  le_trans (hbest_max g i hi) hk_le
                calc oscAt i g = (w i)⁻¹ * (w i * oscAt i g) := by field_simp [hwi.ne']
                  _ ≤ (w i)⁻¹ * (Φ f / (1 - θ) / (M : ℝ)) :=
                    mul_le_mul_of_nonneg_left hle_i (inv_nonneg.mpr hwi.le)
            _ = Cw * (Φ f / (1 - θ) / (M : ℝ)) := by rw [← Finset.sum_mul]
            _ = (Cw * Φ f / (1 - θ)) / (M : ℝ) := by ring
        have hpartOut :
            ∑ j ∈ Finset.univ.filter (fun j : V => j ∉ I), oscAt j g ≤ Φ f := by
          calc ∑ j ∈ Finset.univ.filter (fun j : V => j ∉ I), oscAt j g
              ≤ ∑ j ∈ Finset.univ.filter (fun j : V => j ∉ I), w j * oscAt j g := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjOut : j ∉ I := (Finset.mem_filter.mp hj).2
                have hnn := oscAt_nonneg j hg_bdd
                nlinarith [hw_bdry j hjOut]
            _ ≤ ∑ j : V, w j * oscAt j g :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun j _ _ => mul_nonneg (hw_pos j).le (oscAt_nonneg j hg_bdd))
            _ ≤ Φ f := hΦ_k
        linarith
      rw [← hE1_k, ← hE2_k]
      exact hE_osc g hcont_k _ fun U U' => le_trans (abs_sub_le_sum_oscAt hg_bdd U U') hsum_osc
    -- Pass to `M → ∞` via Archimedean property.
    by_contra hgt
    push Not at hgt
    set δ : ℝ := |E₁ f - E₂ f| - Φ f
    have hδ : 0 < δ := sub_pos.mpr hgt
    set B : ℝ := Cw * Φ f / (1 - θ)
    have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg hCw_nn (hΦ_nonneg f hf)) h1θ.le
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (B / δ + 1)
    have hM_ge1 : 1 ≤ M := by
      have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (by linarith [div_nonneg hB_nn hδ.le]) hM_gt
      exact_mod_cast this.le
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hBM : B / (M : ℝ) < δ := by
      rw [div_lt_iff₀ hMpos]
      have h1 : B / δ < (M : ℝ) := by linarith
      rw [div_lt_iff₀ hδ] at h1
      linarith
    have hcontra := hbound_M M hM_ge1
    linarith
  · -- Empty interior: `w j ≥ 1` for every `j : V`.
    have hnotI : ∀ j : V, j ∉ I := fun j hj => hI ⟨j, hj⟩
    have hf_bdd := bounded_of_continuous_compact hf
    exact hE_osc f hf (Φ f) fun U U' =>
      le_trans (abs_sub_le_sum_oscAt hf_bdd U U')
        (Finset.sum_le_sum fun j _ => by
          have hnn := oscAt_nonneg j hf_bdd
          nlinarith [hw_bdry j (hnotI j)])

/-! ## 4. Single-Link Gibbs Kernel on `FiniteBoxConfig N Λ` & Interdependence Bound -/

/-- Plaquette Boltzmann weight associated with an arbitrary finite plaquette set `P` on box `Λ`. -/
def plaqSetWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  Real.exp (-wilsonAction β P (extendBoxConfig U))

lemma plaqSetWeight_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette)
    (U : FiniteBoxConfig N Λ) : 0 < plaqSetWeight β Λ P U :=
  Real.exp_pos _

lemma continuous_plaqSetWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette) :
    Continuous (plaqSetWeight (N := N) β Λ P) := by
  unfold plaqSetWeight wilsonAction wilsonPlaquetteDensity
  refine Real.continuous_exp.comp (Continuous.neg (continuous_const.mul ?_))
  refine continuous_finsetSum P fun p _ => ?_
  exact continuous_const.sub
    (continuous_const.mul (Complex.continuous_re.comp (continuous_boxPlaquetteTrace Λ p)))

/-- Plaquette density at `p` depends only on the links in `plaquetteBoundaryLinks p`. -/
lemma wilsonPlaquetteDensity_congr_boundary {N : ℕ} {U V : GaugeConfig N} {p : Plaquette}
    (hUV : ∀ l ∈ plaquetteBoundaryLinks p, U l = V l) :
    wilsonPlaquetteDensity U p = wilsonPlaquetteDensity V p := by
  unfold wilsonPlaquetteDensity plaquetteHolonomy
  have h1 : U ⟨p.site, p.dir1⟩ = V ⟨p.site, p.dir1⟩ :=
    hUV _ (by simp [plaquetteBoundaryLinks])
  have h2 : U ⟨shiftSite p.site p.dir1, p.dir2⟩ = V ⟨shiftSite p.site p.dir1, p.dir2⟩ :=
    hUV _ (by simp [plaquetteBoundaryLinks])
  have h3 : U ⟨shiftSite p.site p.dir2, p.dir1⟩ = V ⟨shiftSite p.site p.dir2, p.dir1⟩ :=
    hUV _ (by simp [plaquetteBoundaryLinks])
  have h4 : U ⟨p.site, p.dir2⟩ = V ⟨p.site, p.dir2⟩ :=
    hUV _ (by simp [plaquetteBoundaryLinks])
  rw [h1, h2, h3, h4]

/-- Single-link local Boltzmann weight at link `i` inside box `Λ`. -/
def singleLinkWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) (u : SUN N) : ℝ :=
  plaqSetWeight β Λ (Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p))
    (Function.update U i u)

/-- Local normalization `Z_i(U_{-i}) = ∫ singleLinkWeight β Λ i U u dμ_Haar`. -/
def singleLinkZ {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  ∫ u : SUN N, singleLinkWeight β Λ i U u ∂(sunHaarMeasure N)

/-- Single-link Wilson Gibbs conditional expectation kernel `Π_i f`. -/
def singleLinkKernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  (singleLinkZ β Λ i U)⁻¹ *
    ∫ u : SUN N, singleLinkWeight β Λ i U u * f (Function.update U i u) ∂(sunHaarMeasure N)

lemma singleLinkWeight_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) (u : SUN N) :
    0 < singleLinkWeight β Λ i U u :=
  plaqSetWeight_pos _ _ _ _

lemma continuous_update_pair {V : Type*} [DecidableEq V] {S : Type*} [TopologicalSpace S] (i : V) :
    Continuous (fun p : (V → S) × S => Function.update p.1 i p.2) := by
  refine continuous_pi fun j => ?_
  by_cases hji : j = i
  · subst hji
    exact continuous_snd.congr fun p => by simp
  · exact ((continuous_apply j).comp continuous_fst).congr fun p => by
      simp [Function.update_of_ne hji]

lemma continuous_singleLinkWeight_pair {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks) :
    Continuous (fun p : FiniteBoxConfig N Λ × SUN N => singleLinkWeight β Λ i p.1 p.2) :=
  (continuous_plaqSetWeight β Λ _).comp (continuous_update_pair i)

lemma continuous_singleLinkWeight_snd {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) :
    Continuous (fun u : SUN N => singleLinkWeight β Λ i U u) := by
  have hupd : Continuous (fun u : SUN N => Function.update U i u) :=
    continuous_pi fun j => by
      by_cases hji : j = i
      · subst hji; exact continuous_id.congr fun u => by simp
      · exact (continuous_const (y := U j)).congr fun u => by simp [Function.update_of_ne hji]
  exact (continuous_plaqSetWeight β Λ _).comp hupd

/-- Continuity of parameter-dependent integrals over compact `Ω` against a probability measure `μ`. -/
lemma continuous_integral_compact_param {X Ω : Type*}
    [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : X → Ω → ℝ} (hF : Continuous (fun p : X × Ω => F p.1 p.2)) :
    Continuous (fun x : X => ∫ ω : Ω, F x ω ∂μ) := by
  by_cases hX : Nonempty X
  · obtain ⟨M, hM⟩ := bounded_of_continuous_compact (X := X × Ω) hF
    refine MeasureTheory.continuous_of_dominated (bound := fun _ : Ω => M) ?_ ?_ (integrable_const M) ?_
    · intro x
      exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro x
      exact Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hM (x, ω)
    · exact Filter.Eventually.of_forall fun ω =>
        hF.comp (continuous_id.prodMk continuous_const)
  · rw [continuous_iff_continuousAt]
    intro x
    exact (hX ⟨x⟩).elim

lemma singleLinkZ_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) :
    0 < singleLinkZ β Λ i U := by
  have hcont := continuous_singleLinkWeight_snd β Λ i U
  obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : ∫ _u : SUN N, singleLinkWeight β Λ i U u₀ ∂(sunHaarMeasure N) ≤ singleLinkZ β Λ i U :=
    integral_mono (integrable_const _) (integrable_of_cont hcont) (fun u => hmin (Set.mem_univ u))
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (singleLinkWeight_pos β Λ i U u₀) hle

lemma continuous_singleLinkZ {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks) :
    Continuous (singleLinkZ (N := N) β Λ i) :=
  continuous_integral_compact_param (sunHaarMeasure N) (continuous_singleLinkWeight_pair β Λ i)

lemma continuous_singleLinkKernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) :
    Continuous (singleLinkKernel β Λ i f) := by
  unfold singleLinkKernel
  have hinv : Continuous (fun U : FiniteBoxConfig N Λ => (singleLinkZ β Λ i U)⁻¹) :=
    (continuous_singleLinkZ β Λ i).inv₀ fun U => (singleLinkZ_pos β Λ i U).ne'
  have hnum : Continuous (fun U : FiniteBoxConfig N Λ =>
      ∫ u : SUN N, singleLinkWeight β Λ i U u * f (Function.update U i u) ∂(sunHaarMeasure N)) :=
    continuous_integral_compact_param (sunHaarMeasure N)
      ((continuous_singleLinkWeight_pair β Λ i).mul (hf.comp (continuous_update_pair i)))
  exact hinv.mul hnum

lemma singleLinkWeight_update_self {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) (v u : SUN N) :
    singleLinkWeight β Λ i (Function.update U i v) u = singleLinkWeight β Λ i U u := by
  unfold singleLinkWeight
  rw [Function.update_idem]

lemma singleLinkKernel_update_self {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) (v : SUN N) :
    singleLinkKernel β Λ i f (Function.update U i v) = singleLinkKernel β Λ i f U := by
  unfold singleLinkKernel singleLinkZ
  simp_rw [singleLinkWeight_update_self, Function.update_idem]

lemma oscAt_singleLinkKernel_self {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (i : Λ.boxLinks)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) :
    oscAt i (singleLinkKernel β Λ i f) = 0 :=
  oscAt_eq_zero_of_indep i (bounded_of_continuous_compact (continuous_singleLinkKernel β Λ i hf))
    (singleLinkKernel_update_self β Λ i f)

/-- If `j ≠ i` is NOT a plaquette neighbor of `i`, changing link `j` leaves `singleLinkWeight`
    at `i` identically unchanged. -/
lemma singleLinkWeight_update_nonneighbor {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {i j : Λ.boxLinks} (hne : j ≠ i) (hnot : j.1 ∉ linkNeighbors i.1)
    (U : FiniteBoxConfig N Λ) (v u : SUN N) :
    singleLinkWeight β Λ i (Function.update U j v) u = singleLinkWeight β Λ i U u := by
  unfold singleLinkWeight plaqSetWeight wilsonAction
  apply congrArg Real.exp
  apply congrArg Neg.neg
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_box : p ∈ Λ.boxPlaquettes := (Finset.mem_filter.mp hp).1
  have hi_p : i.1 ∈ plaquetteBoundaryLinks p := (Finset.mem_filter.mp hp).2
  have hj_not_p : j.1 ∉ plaquetteBoundaryLinks p := by
    intro hjp
    apply hnot
    rw [mem_linkNeighbors]
    exact ⟨fun h => hne (Subtype.ext h), p, isOrderedPlaquette_of_mem_boxPlaquettes Λ hp_box, hi_p, hjp⟩
  refine wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
  unfold extendBoxConfig
  by_cases hl_box : l ∈ Λ.boxLinks
  · simp only [hl_box, ↓reduceDIte]
    by_cases hli : (⟨l, hl_box⟩ : Λ.boxLinks) = i
    · rw [hli]; simp
    · have hlj : (⟨l, hl_box⟩ : Λ.boxLinks) ≠ j := by
        intro h
        exact hj_not_p (congrArg Subtype.val h ▸ hl)
      simp [Function.update_of_ne hli, Function.update_of_ne hlj]
  · simp [hl_box]

/-- Changing any single neighbor link `j ≠ i` changes the single-link Boltzmann weight at `i`
    by a factor in `[exp(-2β), exp(2β)]` (since at most one ordered plaquette contains both `i` and `j`). -/
lemma singleLinkWeight_ratio_bounds {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : SymmetricBox) {i j : Λ.boxLinks} (hne : j ≠ i)
    (U : FiniteBoxConfig N Λ) (v u : SUN N) :
    Real.exp (-2 * β) ≤
      singleLinkWeight β Λ i (Function.update U j v) u / singleLinkWeight β Λ i U u ∧
    singleLinkWeight β Λ i (Function.update U j v) u / singleLinkWeight β Λ i U u ≤
      Real.exp (2 * β) := by
  set P_i := Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p)
  let U₁ := Function.update U i u
  let U₂ := Function.update (Function.update U j v) i u
  have hdiv :
      singleLinkWeight β Λ i (Function.update U j v) u / singleLinkWeight β Λ i U u =
        Real.exp (-β * ∑ p ∈ P_i,
          (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
           wilsonPlaquetteDensity (extendBoxConfig U₁) p)) := by
    unfold singleLinkWeight plaqSetWeight wilsonAction
    rw [← Real.exp_sub]
    apply congrArg Real.exp
    rw [Finset.sum_sub_distrib]
    ring
  rw [hdiv]
  -- Every `p ∈ P_i` not containing `j` has identical density under `U₁` and `U₂`.
  have hagree : ∀ p ∈ P_i, j.1 ∉ plaquetteBoundaryLinks p →
      wilsonPlaquetteDensity (extendBoxConfig U₂) p =
        wilsonPlaquetteDensity (extendBoxConfig U₁) p := by
    intro p _ hjp
    refine wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
    unfold extendBoxConfig
    by_cases hl_box : l ∈ Λ.boxLinks
    · simp only [hl_box, ↓reduceDIte]
      by_cases hli : (⟨l, hl_box⟩ : Λ.boxLinks) = i
      · rw [hli]; simp [U₁, U₂]
      · have hlj : (⟨l, hl_box⟩ : Λ.boxLinks) ≠ j := by
          intro h
          exact hjp (congrArg Subtype.val h ▸ hl)
        simp [U₁, U₂, Function.update_of_ne hli, Function.update_of_ne hlj]
    · simp [hl_box]
  -- At most one plaquette in `P_i` contains `j.1`.
  by_cases hex : ∃ p₀ ∈ P_i, j.1 ∈ plaquetteBoundaryLinks p₀
  · obtain ⟨p₀, hp₀_mem, hj_p₀⟩ := hex
    have huniq : ∀ p ∈ P_i, p ≠ p₀ →
        wilsonPlaquetteDensity (extendBoxConfig U₂) p -
          wilsonPlaquetteDensity (extendBoxConfig U₁) p = 0 := by
      intro p hp hne_p
      have hj_not : j.1 ∉ plaquetteBoundaryLinks p := by
        intro hjp
        apply hne_p
        exact plaquette_eq_of_two_shared_links p p₀
          (isOrderedPlaquette_of_mem_boxPlaquettes Λ (Finset.mem_filter.mp hp).1)
          (isOrderedPlaquette_of_mem_boxPlaquettes Λ (Finset.mem_filter.mp hp₀_mem).1)
          i.1 j.1 (fun h => hne (Subtype.ext h.symm))
          (Finset.mem_filter.mp hp).2 hjp
          (Finset.mem_filter.mp hp₀_mem).2 hj_p₀
      rw [hagree p hp hj_not, sub_self]
    have hsum_eq :
        ∑ p ∈ P_i, (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
          wilsonPlaquetteDensity (extendBoxConfig U₁) p) =
          wilsonPlaquetteDensity (extendBoxConfig U₂) p₀ -
            wilsonPlaquetteDensity (extendBoxConfig U₁) p₀ :=
      Finset.sum_eq_single p₀ (fun p hp hnep => huniq p hp hnep)
        (fun h => (h hp₀_mem).elim)
    rw [hsum_eq]
    have hd1 := singlePlaquetteDensity_bounds (by omega : 1 ≤ N) (plaquetteHolonomy (extendBoxConfig U₁) p₀)
    have hd2 := singlePlaquetteDensity_bounds (by omega : 1 ≤ N) (plaquetteHolonomy (extendBoxConfig U₂) p₀)
    change 0 ≤ wilsonPlaquetteDensity (extendBoxConfig U₁) p₀ ∧
        wilsonPlaquetteDensity (extendBoxConfig U₁) p₀ ≤ 2 at hd1
    change 0 ≤ wilsonPlaquetteDensity (extendBoxConfig U₂) p₀ ∧
        wilsonPlaquetteDensity (extendBoxConfig U₂) p₀ ≤ 2 at hd2
    constructor <;> refine Real.exp_le_exp.mpr ?_ <;> nlinarith
  · push Not at hex
    have hsum0 :
        ∑ p ∈ P_i, (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
          wilsonPlaquetteDensity (extendBoxConfig U₁) p) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hagree p hp (hex p hp), sub_self]
    rw [hsum0, mul_zero]
    constructor <;> refine Real.exp_le_exp.mpr ?_ <;> linarith

/-- Explicit 4D Dobrushin interdependence matrix `C(i, j) = tanh β` if `j ∈ linkNeighbors i`, else `0`. -/
def dobrushinMatrix (β : ℝ) (Λ : SymmetricBox) (i j : Λ.boxLinks) : ℝ :=
  if j.1 ∈ linkNeighbors i.1 then Real.tanh β else 0

/-- Exact off-diagonal oscillation bound for `singleLinkKernel`:
    `oscAt j (Π_i f) ≤ oscAt j f + dobrushinMatrix β Λ i j * oscAt i f` for all `j ≠ i`. -/
theorem oscAt_singleLinkKernel_other {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : SymmetricBox) {i j : Λ.boxLinks} (hne : j ≠ i)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) :
    oscAt j (singleLinkKernel β Λ i f) ≤
      oscAt j f + dobrushinMatrix β Λ i j * oscAt i f := by
  have hf_bdd := bounded_of_continuous_compact hf
  refine oscAt_le j fun U v => ?_
  set U' := Function.update U j v
  let w₁ : SUN N → ℝ := fun u => singleLinkWeight β Λ i U u
  let w₂ : SUN N → ℝ := fun u => singleLinkWeight β Λ i U' u
  let h₁ : SUN N → ℝ := fun u => f (Function.update U i u)
  let h₂ : SUN N → ℝ := fun u => f (Function.update U' i u)
  have hw₁_cont : Continuous w₁ := continuous_singleLinkWeight_snd β Λ i U
  have hw₂_cont : Continuous w₂ := continuous_singleLinkWeight_snd β Λ i U'
  have hh₁_cont : Continuous h₁ :=
    hf.comp ((continuous_update_pair i).comp (continuous_const.prodMk continuous_id))
  have hh₂_cont : Continuous h₂ :=
    hf.comp ((continuous_update_pair i).comp (continuous_const.prodMk continuous_id))
  have hZ₁_pos : 0 < singleLinkZ β Λ i U := singleLinkZ_pos β Λ i U
  -- Split `Π_i f U - Π_i f U'` into `(h₁ - h₂)` term plus density-tilting term.
  have hsplit :
      singleLinkKernel β Λ i f U - singleLinkKernel β Λ i f U' =
        ((singleLinkZ β Λ i U)⁻¹ * ∫ u, w₁ u * (h₁ u - h₂ u) ∂(sunHaarMeasure N)) +
        ((singleLinkZ β Λ i U)⁻¹ * (∫ u, w₁ u * h₂ u ∂(sunHaarMeasure N)) -
         (singleLinkZ β Λ i U')⁻¹ * (∫ u, w₂ u * h₂ u ∂(sunHaarMeasure N))) := by
    unfold singleLinkKernel
    have hsub :
        ∫ u, w₁ u * (h₁ u - h₂ u) ∂(sunHaarMeasure N) =
          (∫ u, w₁ u * h₁ u ∂(sunHaarMeasure N)) - (∫ u, w₁ u * h₂ u ∂(sunHaarMeasure N)) := by
      have hfun : (fun u => w₁ u * (h₁ u - h₂ u)) = fun u => w₁ u * h₁ u - w₁ u * h₂ u := by
        funext u; ring
      have ha : Integrable (fun u => w₁ u * h₁ u) (sunHaarMeasure N) :=
        integrable_of_cont (hw₁_cont.mul hh₁_cont)
      have hb : Integrable (fun u => w₁ u * h₂ u) (sunHaarMeasure N) :=
        integrable_of_cont (hw₁_cont.mul hh₂_cont)
      rw [hfun, integral_sub ha hb]
    rw [hsub]
    ring
  -- Term 1: `|(Z₁)⁻¹ ∫ w₁ (h₁ - h₂)| ≤ oscAt j f`.
  have hterm1 :
      |(singleLinkZ β Λ i U)⁻¹ * ∫ u, w₁ u * (h₁ u - h₂ u) ∂(sunHaarMeasure N)| ≤ oscAt j f := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hZ₁_pos)]
    have hcomm_upd : ∀ u : SUN N, Function.update U' i u = Function.update (Function.update U i u) j v :=
      fun u => (Function.update_comm hne.symm u v U).symm
    have hnum : |∫ u, w₁ u * (h₁ u - h₂ u) ∂(sunHaarMeasure N)| ≤
        singleLinkZ β Λ i U * oscAt j f := by
      calc |∫ u, w₁ u * (h₁ u - h₂ u) ∂(sunHaarMeasure N)|
          ≤ ∫ u, |w₁ u * (h₁ u - h₂ u)| ∂(sunHaarMeasure N) := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun u => w₁ u * (h₁ u - h₂ u))
        _ ≤ ∫ u, w₁ u * oscAt j f ∂(sunHaarMeasure N) := by
            refine integral_mono
              (integrable_of_cont (hw₁_cont.mul (hh₁_cont.sub hh₂_cont)).abs)
              (integrable_of_cont (hw₁_cont.mul continuous_const)) fun u => ?_
            rw [abs_mul, abs_of_pos (singleLinkWeight_pos β Λ i U u)]
            refine mul_le_mul_of_nonneg_left ?_ (singleLinkWeight_pos β Λ i U u).le
            simp only [h₁, h₂, hcomm_upd u]
            exact abs_sub_update_le_oscAt j hf_bdd (Function.update U i u) v
        _ = singleLinkZ β Λ i U * oscAt j f := by
            rw [integral_mul_const]; rfl
    calc (singleLinkZ β Λ i U)⁻¹ * |∫ u, w₁ u * (h₁ u - h₂ u) ∂(sunHaarMeasure N)|
        ≤ (singleLinkZ β Λ i U)⁻¹ * (singleLinkZ β Λ i U * oscAt j f) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZ₁_pos.le)
      _ = oscAt j f := by field_simp [hZ₁_pos.ne']
  -- Term 2: `|Z₁⁻¹ ∫ w₁ h₂ - Z₂⁻¹ ∫ w₂ h₂| ≤ dobrushinMatrix β Λ i j * oscAt i f`.
  have hterm2 :
      |(singleLinkZ β Λ i U)⁻¹ * (∫ u, w₁ u * h₂ u ∂(sunHaarMeasure N)) -
       (singleLinkZ β Λ i U')⁻¹ * (∫ u, w₂ u * h₂ u ∂(sunHaarMeasure N))| ≤
        dobrushinMatrix β Λ i j * oscAt i f := by
    unfold dobrushinMatrix
    by_cases hnbr : j.1 ∈ linkNeighbors i.1
    · simp only [hnbr, ↓reduceIte]
      have hosc_h₂ : ∀ u₁ u₂ : SUN N, |h₂ u₁ - h₂ u₂| ≤ oscAt i f := fun u₁ u₂ => by
        have hupd : Function.update U' i u₂ = Function.update (Function.update U' i u₁) i u₂ := by
          rw [Function.update_idem]
        simp only [h₂, hupd]
        exact abs_sub_update_le_oscAt i hf_bdd (Function.update U' i u₁) u₂
      have htilde := abs_tilted_expectation_diff_le_tanh (ν := sunHaarMeasure N)
        hw₁_cont hw₂_cont hh₂_cont
        (singleLinkWeight_pos β Λ i U) (singleLinkWeight_pos β Λ i U')
        hβ (oscAt_nonneg i hf_bdd)
        (singleLinkWeight_ratio_bounds hN hβ Λ hne U v) hosc_h₂
      simpa only [singleLinkZ, w₁, w₂] using htilde
    · simp only [hnbr, ↓reduceIte, zero_mul]
      have hw_eq : w₂ = w₁ := funext fun u =>
        singleLinkWeight_update_nonneighbor β Λ hne hnbr U v u
      have hZ_eq : singleLinkZ β Λ i U' = singleLinkZ β Λ i U := by
        unfold singleLinkZ
        exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
          singleLinkWeight_update_nonneighbor β Λ hne hnbr U v u)
      rw [hZ_eq, hw_eq, sub_self, abs_zero]
  rw [hsplit]
  exact le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)

/-- Weighted row-sum contraction for any 1-Lipschitz nonnegative integer function `ψ : Link → ℕ`:
    `∑ j, C(i, j) * exp(-m' * ψ j) ≤ (18 * tanh β * exp m') * exp(-m' * ψ i)`. -/
lemma dobrushinMatrix_weighted_sum_le {β m' : ℝ} (hβ : 0 ≤ β) (hm' : 0 ≤ m')
    (Λ : SymmetricBox) (ψ : Link → ℕ)
    (hψ_lip : ∀ l l' : Link, l' ∈ linkNeighbors l → ψ l ≤ ψ l' + 1)
    (i : Λ.boxLinks) :
    ∑ j : Λ.boxLinks, dobrushinMatrix β Λ i j * Real.exp (-m' * (ψ j.1 : ℝ)) ≤
      (18 * Real.tanh β * Real.exp m') * Real.exp (-m' * (ψ i.1 : ℝ)) := by
  have htanh_nn : 0 ≤ Real.tanh β := tanh_nonneg_of_nonneg hβ
  set S : Finset Λ.boxLinks := Finset.univ.filter (fun j : Λ.boxLinks => j.1 ∈ linkNeighbors i.1)
  have hsum_eq :
      ∑ j : Λ.boxLinks, dobrushinMatrix β Λ i j * Real.exp (-m' * (ψ j.1 : ℝ)) =
        ∑ j ∈ S, Real.tanh β * Real.exp (-m' * (ψ j.1 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Λ.boxLinks => j.1 ∈ linkNeighbors i.1)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Λ.boxLinks => j.1 ∉ linkNeighbors i.1),
        dobrushinMatrix β Λ i j * Real.exp (-m' * (ψ j.1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot : j.1 ∉ linkNeighbors i.1 := (Finset.mem_filter.mp hj).2
        simp [dobrushinMatrix, hnot]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmem : j.1 ∈ linkNeighbors i.1 := (Finset.mem_filter.mp hj).2
    simp [dobrushinMatrix, hmem]
  have hcard_le : S.card ≤ 18 := by
    have hinj : (S.image Subtype.val).card = S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    have hsub : S.image Subtype.val ⊆ linkNeighbors i.1 := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    calc S.card = (S.image Subtype.val).card := hinj.symm
      _ ≤ (linkNeighbors i.1).card := Finset.card_le_card hsub
      _ = 18 := linkNeighbors_card i.1
  rw [hsum_eq]
  calc ∑ j ∈ S, Real.tanh β * Real.exp (-m' * (ψ j.1 : ℝ))
      ≤ ∑ _j ∈ S, Real.tanh β * (Real.exp m' * Real.exp (-m' * (ψ i.1 : ℝ))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hnbr : j.1 ∈ linkNeighbors i.1 := (Finset.mem_filter.mp hj).2
        have hlip : (ψ i.1 : ℝ) ≤ (ψ j.1 : ℝ) + 1 := by exact_mod_cast hψ_lip i.1 j.1 hnbr
        have hexp : Real.exp (-m' * (ψ j.1 : ℝ)) ≤ Real.exp m' * Real.exp (-m' * (ψ i.1 : ℝ)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_left hexp htanh_nn
    _ = (S.card : ℝ) * (Real.tanh β * (Real.exp m' * Real.exp (-m' * (ψ i.1 : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (18 : ℝ) * (Real.tanh β * (Real.exp m' * Real.exp (-m' * (ψ i.1 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) ?_
        exact mul_nonneg htanh_nn (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = (18 * Real.tanh β * Real.exp m') * Real.exp (-m' * (ψ i.1 : ℝ)) := by ring

/-! ## 5. Kernel Invariance via Single-Link Fubini Factorization -/

/-- Exact single-link factorization of `plaqSetWeight β Λ P` whenever `P` agrees with
    `Λ.boxPlaquettes` on all plaquettes incident to link `i`. -/
lemma plaqSetWeight_split_at_link {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette)
    (i : Λ.boxLinks)
    (hmatch : P.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p) =
      Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p))
    (U : FiniteBoxConfig N Λ) (u : SUN N) :
    plaqSetWeight β Λ P (Function.update U i u) =
      plaqSetWeight β Λ (P.filter (fun p => i.1 ∉ plaquetteBoundaryLinks p)) U *
        singleLinkWeight β Λ i U u := by
  unfold singleLinkWeight
  unfold plaqSetWeight wilsonAction
  rw [← Real.exp_add]
  apply congrArg Real.exp
  have hsum :
      ∑ p ∈ P, wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p =
        (∑ p ∈ P.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p),
          wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p) +
        (∑ p ∈ P.filter (fun p => i.1 ∉ plaquetteBoundaryLinks p),
          wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => i.1 ∈ plaquetteBoundaryLinks p) _).symm
  rw [hsum, hmatch]
  have hout :
      ∑ p ∈ P.filter (fun p => i.1 ∉ plaquetteBoundaryLinks p),
        wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p =
      ∑ p ∈ P.filter (fun p => i.1 ∉ plaquetteBoundaryLinks p),
        wilsonPlaquetteDensity (extendBoxConfig U) p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hi_not : i.1 ∉ plaquetteBoundaryLinks p := (Finset.mem_filter.mp hp).2
    refine wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
    unfold extendBoxConfig
    by_cases hl_box : l ∈ Λ.boxLinks
    · simp only [hl_box, ↓reduceDIte]
      have hne : (⟨l, hl_box⟩ : Λ.boxLinks) ≠ i := fun h => hi_not (congrArg Subtype.val h ▸ hl)
      exact Function.update_of_ne hne u U
    · simp [hl_box]
  rw [hout]
  ring

/-- Core single-link integral invariance: for any plaquette set `P` matching `Λ.boxPlaquettes`
    around `i`, integrating `plaqSetWeight β Λ P * (singleLinkKernel β Λ i f)` over the single
    coordinate `u` at `i` equals integrating `plaqSetWeight β Λ P * f`. -/
lemma integral_single_link_plaqSetWeight_kernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (P : Finset Plaquette) (i : Λ.boxLinks)
    (hmatch : P.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p) =
      Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p))
    (f : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) :
    ∫ u : SUN N,
        plaqSetWeight β Λ P (Function.update U i u) *
          singleLinkKernel β Λ i f (Function.update U i u)
      ∂(sunHaarMeasure N) =
    ∫ u : SUN N,
        plaqSetWeight β Λ P (Function.update U i u) * f (Function.update U i u)
      ∂(sunHaarMeasure N) := by
  set Wout : ℝ := plaqSetWeight β Λ (P.filter (fun p => i.1 ∉ plaquetteBoundaryLinks p)) U
  have h1 : ∀ u : SUN N,
      plaqSetWeight β Λ P (Function.update U i u) *
        singleLinkKernel β Λ i f (Function.update U i u) =
      (Wout * singleLinkKernel β Λ i f U) * singleLinkWeight β Λ i U u := by
    intro u
    rw [plaqSetWeight_split_at_link β Λ P i hmatch U u, singleLinkKernel_update_self]
    ring
  have h2 : ∀ u : SUN N,
      plaqSetWeight β Λ P (Function.update U i u) * f (Function.update U i u) =
      Wout * (singleLinkWeight β Λ i U u * f (Function.update U i u)) := by
    intro u
    rw [plaqSetWeight_split_at_link β Λ P i hmatch U u]
    ring
  simp_rw [h1, h2]
  rw [integral_const_mul, integral_const_mul]
  change (Wout * singleLinkKernel β Λ i f U) * singleLinkZ β Λ i U = _
  unfold singleLinkKernel
  have hZpos : singleLinkZ β Λ i U ≠ 0 := (singleLinkZ_pos β Λ i U).ne'
  field_simp [hZpos]

/-- Full-box Fubini invariance: for any plaquette set `P` matching `Λ.boxPlaquettes` around `i`,
    the unnormalized Gibbs integral against `plaqSetWeight β Λ P` is invariant under `singleLinkKernel β Λ i`. -/
theorem integral_plaqSetWeight_mul_singleLinkKernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (P : Finset Plaquette) (i : Λ.boxLinks)
    (hmatch : P.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p) =
      Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p))
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) :
    ∫ U : FiniteBoxConfig N Λ,
        plaqSetWeight β Λ P U * singleLinkKernel β Λ i f U
      ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) =
    ∫ U : FiniteBoxConfig N Λ,
        plaqSetWeight β Λ P U * f U
      ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) := by
  let e := splitCoordEquiv (α := SUN N) i
  have hmp := measurePreserving_splitCoordEquiv_symm (sunHaarMeasure N) i
  let μrest := Measure.pi (fun _ : {k : Λ.boxLinks // k ≠ i} => sunHaarMeasure N)
  have he_cont : Continuous e.symm := by
    refine continuous_pi fun k => ?_
    change Continuous (fun p : SUN N × ({k : Λ.boxLinks // k ≠ i} → SUN N) =>
      if hk : k = i then p.1 else p.2 ⟨k, hk⟩)
    by_cases hk : k = i
    · simp only [hk, ↓reduceDIte]; exact continuous_fst
    · simp only [hk, ↓reduceDIte]
      exact (continuous_apply (⟨k, hk⟩ : {k : Λ.boxLinks // k ≠ i})).comp continuous_snd
  have hint_lhs : Integrable
      (fun z : SUN N × ({k : Λ.boxLinks // k ≠ i} → SUN N) =>
        plaqSetWeight β Λ P (e.symm z) * singleLinkKernel β Λ i f (e.symm z))
      ((sunHaarMeasure N).prod μrest) :=
    integrable_of_cont
      (((continuous_plaqSetWeight β Λ P).mul (continuous_singleLinkKernel β Λ i hf)).comp he_cont)
  have hint_rhs : Integrable
      (fun z : SUN N × ({k : Λ.boxLinks // k ≠ i} → SUN N) =>
        plaqSetWeight β Λ P (e.symm z) * f (e.symm z))
      ((sunHaarMeasure N).prod μrest) :=
    integrable_of_cont (((continuous_plaqSetWeight β Λ P).mul hf).comp he_cont)
  rw [← hmp.integral_comp' (fun U => plaqSetWeight β Λ P U * singleLinkKernel β Λ i f U),
      ← hmp.integral_comp' (fun U => plaqSetWeight β Λ P U * f U),
      integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun rest => ?_)
  let U₀ : FiniteBoxConfig N Λ := e.symm (1, rest)
  have hupd : ∀ u : SUN N, e.symm (u, rest) = Function.update U₀ i u := by
    intro u; funext k
    by_cases hk : k = i
    · subst hk; simp [e, splitCoordEquiv]
    · simp [e, U₀, splitCoordEquiv, hk]
  simp_rw [hupd]
  exact integral_single_link_plaqSetWeight_kernel β Λ P i hmatch f U₀

/-! ## 6. Real–Complex Bridge for `boxWilsonExpectation` and `boxWilsonCovariance` -/

/-- Real-valued finite-volume Wilson Gibbs expectation against `sunHaarMeasure N`. -/
def boxWilsonExpectationReal {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℝ) : ℝ :=
  (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ *
    ∫ U : FiniteBoxConfig N Λ,
      boxWilsonWeight β Λ U * F (extendBoxConfig U)
      ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N))

lemma boxWilsonExpectation_ofReal {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (F : GaugeConfig N → ℝ) :
    boxWilsonExpectation (sunHaarMeasure N) β Λ (fun U => (F U : ℂ)) =
      ((boxWilsonExpectationReal β Λ F : ℝ) : ℂ) := by
  unfold boxWilsonExpectation boxWilsonExpectationReal
  have hfun :
      (fun U : FiniteBoxConfig N Λ => (boxWilsonWeight β Λ U : ℂ) * (F (extendBoxConfig U) : ℂ)) =
        fun U : FiniteBoxConfig N Λ => ((boxWilsonWeight β Λ U * F (extendBoxConfig U) : ℝ) : ℂ) := by
    funext U; push_cast; rfl
  have hint_cast :
      (∫ U : FiniteBoxConfig N Λ,
          ((boxWilsonWeight β Λ U * F (extendBoxConfig U) : ℝ) : ℂ)
          ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N))) =
      ((∫ U : FiniteBoxConfig N Λ,
          boxWilsonWeight β Λ U * F (extendBoxConfig U)
          ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hfun, hint_cast]
  push_cast
  rfl

lemma norm_boxWilsonCovariance_ofReal {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℝ) :
    ‖boxWilsonCovariance (sunHaarMeasure N) β Λ (fun U => (F U : ℂ)) (fun U => (G U : ℂ))‖ =
      |boxWilsonExpectationReal β Λ (fun U => F U * G U) -
        boxWilsonExpectationReal β Λ F * boxWilsonExpectationReal β Λ G| := by
  unfold boxWilsonCovariance
  have hmul : (fun U => star (F U : ℂ) * (G U : ℂ)) = fun U => ((F U * G U : ℝ) : ℂ) := by
    funext U; simp
  rw [hmul, boxWilsonExpectation_ofReal, boxWilsonExpectation_ofReal, boxWilsonExpectation_ofReal]
  have hstar : star ((boxWilsonExpectationReal β Λ F : ℝ) : ℂ) =
      ((boxWilsonExpectationReal β Λ F : ℝ) : ℂ) := by
    simp
  rw [hstar]
  have hcast :
      ((boxWilsonExpectationReal β Λ (fun U => F U * G U) : ℝ) : ℂ) -
        ((boxWilsonExpectationReal β Λ F : ℝ) : ℂ) * ((boxWilsonExpectationReal β Λ G : ℝ) : ℂ) =
        (((boxWilsonExpectationReal β Λ (fun U => F U * G U) -
          boxWilsonExpectationReal β Λ F * boxWilsonExpectationReal β Λ G : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- Helper: passing from `∀ m' ∈ [0, m), x ≤ C * exp(-m' * d)` to `x ≤ C * exp(-m * d)`. -/
lemma le_mul_exp_of_forall_lt {C x m : ℝ} {d : ℕ} (hm : 0 < m)
    (h : ∀ m' : ℝ, 0 ≤ m' → m' < m → x ≤ C * Real.exp (-m' * (d : ℝ))) :
    x ≤ C * Real.exp (-m * (d : ℝ)) := by
  let seq : ℕ → ℝ := fun n => m * (1 - 1 / ((n : ℝ) + 2))
  have hseq_nn : ∀ n : ℕ, 0 ≤ seq n := fun n => by
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact mul_nonneg hm.le (sub_nonneg.mpr hinv)
  have hseq_lt : ∀ n : ℕ, seq n < m := fun n => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (by positivity)
    nlinarith
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds m) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h2 : Filter.Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h1
    simpa [seq] using h2.const_mul m
  have hrhs_tendsto :
      Filter.Tendsto (fun n : ℕ => C * Real.exp (-(seq n) * (d : ℝ))) Filter.atTop
        (nhds (C * Real.exp (-m * (d : ℝ)))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp (hseq_tendsto.neg.mul_const (d : ℝ))).const_mul C
  exact ge_of_tendsto hrhs_tendsto (Filter.Eventually.of_forall fun n => h (seq n) (hseq_nn n) (hseq_lt n))

/-! ## 7. Application 1: Uniform Exponential Clustering for All Continuous Local Observables -/

/-- Conditioning normalization `Z(u_B)` integrating over all links outside `B`. -/
def condZ {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    (u_B : {l : Λ.boxLinks // l.1 ∈ B} → SUN N) : ℝ :=
  ∫ u_I : {l : Λ.boxLinks // l.1 ∉ B} → SUN N,
    boxWilsonWeight β Λ
      ((splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)).symm (u_B, u_I))
    ∂(Measure.pi (fun _ : {l : Λ.boxLinks // l.1 ∉ B} => sunHaarMeasure N))

/-- Conditional Gibbs expectation `E[f | U_B = u_B]` integrating over links outside `B`. -/
def condExp {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    (u_B : {l : Λ.boxLinks // l.1 ∈ B} → SUN N) (f : FiniteBoxConfig N Λ → ℝ) : ℝ :=
  (condZ β Λ B u_B)⁻¹ *
    ∫ u_I : {l : Λ.boxLinks // l.1 ∉ B} → SUN N,
      boxWilsonWeight β Λ
        ((splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)).symm (u_B, u_I)) *
      f ((splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)).symm (u_B, u_I))
      ∂(Measure.pi (fun _ : {l : Λ.boxLinks // l.1 ∉ B} => sunHaarMeasure N))

lemma continuous_splitPredEquiv_symm {V : Type*} {p : V → Prop} [DecidablePred p]
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] :
    Continuous (splitPredEquiv (α := S) p).symm := by
  refine continuous_pi fun l => ?_
  change Continuous (fun q : ({i : V // p i} → S) × ({i : V // ¬ p i} → S) =>
    if hl : p l then q.1 ⟨l, hl⟩ else q.2 ⟨l, hl⟩)
  by_cases hl : p l
  · simp only [hl, ↓reduceDIte]
    exact (continuous_apply (⟨l, hl⟩ : {i : V // p i})).comp continuous_fst
  · simp only [hl, ↓reduceDIte]
    exact (continuous_apply (⟨l, hl⟩ : {i : V // ¬ p i})).comp continuous_snd

lemma condZ_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    (u_B : {l : Λ.boxLinks // l.1 ∈ B} → SUN N) :
    0 < condZ β Λ B u_B := by
  let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)
  let μI := Measure.pi (fun _ : {l : Λ.boxLinks // l.1 ∉ B} => sunHaarMeasure N)
  have hcont : Continuous (fun u_I : {l : Λ.boxLinks // l.1 ∉ B} → SUN N =>
      boxWilsonWeight β Λ (eB.symm (u_B, u_I))) :=
    (continuous_boxWilsonWeight Λ β).comp
      (continuous_splitPredEquiv_symm.comp (continuous_const.prodMk continuous_id))
  obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : ∫ _u_I, boxWilsonWeight β Λ (eB.symm (u_B, u₀)) ∂μI ≤ condZ β Λ B u_B :=
    integral_mono (integrable_const _) (integrable_of_cont hcont) (fun u_I => hmin (Set.mem_univ u_I))
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

lemma continuous_condZ {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link) :
    Continuous (condZ (N := N) β Λ B) := by
  let μI := Measure.pi (fun _ : {l : Λ.boxLinks // l.1 ∉ B} => sunHaarMeasure N)
  exact continuous_integral_compact_param μI
    ((continuous_boxWilsonWeight Λ β).comp continuous_splitPredEquiv_symm)

lemma continuous_condExp {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) :
    Continuous (fun u_B : {l : Λ.boxLinks // l.1 ∈ B} → SUN N => condExp β Λ B u_B f) := by
  let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)
  let μI := Measure.pi (fun _ : {l : Λ.boxLinks // l.1 ∉ B} => sunHaarMeasure N)
  unfold condExp
  have hinv : Continuous (fun u_B : {l : Λ.boxLinks // l.1 ∈ B} → SUN N => (condZ β Λ B u_B)⁻¹) :=
    (continuous_condZ β Λ B).inv₀ fun u_B => (condZ_pos β Λ B u_B).ne'
  have hnum : Continuous (fun u_B : {l : Λ.boxLinks // l.1 ∈ B} → SUN N =>
      ∫ u_I, boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * f (eB.symm (u_B, u_I)) ∂μI) :=
    continuous_integral_compact_param μI
      (((continuous_boxWilsonWeight Λ β).mul hf).comp continuous_splitPredEquiv_symm)
  exact hinv.mul hnum

/-- `condExp β Λ B u_B` is invariant under `singleLinkKernel β Λ i` for every link `i ∉ B`. -/
lemma condExp_singleLinkKernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    (u_B : {l : Λ.boxLinks // l.1 ∈ B} → SUN N)
    (i : Λ.boxLinks) (hi : i.1 ∉ B)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) :
    condExp β Λ B u_B (singleLinkKernel β Λ i f) = condExp β Λ B u_B f := by
  unfold condExp
  congr 1
  let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)
  let V_I := {l : Λ.boxLinks // l.1 ∉ B}
  let i' : V_I := ⟨i, hi⟩
  let eI := splitCoordEquiv (α := SUN N) i'
  have hmp := measurePreserving_splitCoordEquiv_symm (sunHaarMeasure N) i'
  let μrest := Measure.pi (fun _ : {k : V_I // k ≠ i'} => sunHaarMeasure N)
  have heI_cont : Continuous eI.symm := by
    refine continuous_pi fun k => ?_
    change Continuous (fun p : SUN N × ({k : V_I // k ≠ i'} → SUN N) =>
      if hk : k = i' then p.1 else p.2 ⟨k, hk⟩)
    by_cases hk : k = i'
    · simp only [hk, ↓reduceDIte]; exact continuous_fst
    · simp only [hk, ↓reduceDIte]
      exact (continuous_apply (⟨k, hk⟩ : {k : V_I // k ≠ i'})).comp continuous_snd
  have hglue_cont : Continuous (fun z : SUN N × ({k : V_I // k ≠ i'} → SUN N) =>
      eB.symm (u_B, eI.symm z)) :=
    continuous_splitPredEquiv_symm.comp (continuous_const.prodMk heI_cont)
  have hint_lhs : Integrable
      (fun z : SUN N × ({k : V_I // k ≠ i'} → SUN N) =>
        boxWilsonWeight β Λ (eB.symm (u_B, eI.symm z)) *
          singleLinkKernel β Λ i f (eB.symm (u_B, eI.symm z)))
      ((sunHaarMeasure N).prod μrest) :=
    integrable_of_cont
      (((continuous_boxWilsonWeight Λ β).mul (continuous_singleLinkKernel β Λ i hf)).comp hglue_cont)
  have hint_rhs : Integrable
      (fun z : SUN N × ({k : V_I // k ≠ i'} → SUN N) =>
        boxWilsonWeight β Λ (eB.symm (u_B, eI.symm z)) * f (eB.symm (u_B, eI.symm z)))
      ((sunHaarMeasure N).prod μrest) :=
    integrable_of_cont (((continuous_boxWilsonWeight Λ β).mul hf).comp hglue_cont)
  change (∫ u_I : V_I → SUN N,
      boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * singleLinkKernel β Λ i f (eB.symm (u_B, u_I))
      ∂(Measure.pi (fun _ : V_I => sunHaarMeasure N))) =
    ∫ u_I : V_I → SUN N,
      boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * f (eB.symm (u_B, u_I))
      ∂(Measure.pi (fun _ : V_I => sunHaarMeasure N))
  rw [← hmp.integral_comp' (fun u_I =>
        boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * singleLinkKernel β Λ i f (eB.symm (u_B, u_I))),
      ← hmp.integral_comp' (fun u_I =>
        boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * f (eB.symm (u_B, u_I))),
      integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun rest => ?_)
  let U₀ : FiniteBoxConfig N Λ := eB.symm (u_B, eI.symm (1, rest))
  have hupd : ∀ u : SUN N, eB.symm (u_B, eI.symm (u, rest)) = Function.update U₀ i u := by
    intro u; funext l
    by_cases hl : l = i
    · subst hl
      simp [eB, eI, i', splitPredEquiv, splitCoordEquiv, hi]
    · by_cases hlB : l.1 ∈ B
      · simp [eB, U₀, splitPredEquiv, hl, hlB]
      · have hne' : (⟨l, hlB⟩ : V_I) ≠ i' := fun h => hl (congrArg Subtype.val h)
        simp [eB, eI, U₀, splitPredEquiv, splitCoordEquiv, hl, hlB, hne']
  simp_rw [hupd]
  exact integral_single_link_plaqSetWeight_kernel β Λ Λ.boxPlaquettes i rfl f U₀

/-- `|condExp u₁ g - condExp u₂ g| ≤ R` whenever `g` has global oscillation `≤ R`. -/
lemma abs_condExp_sub_le_osc {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Link)
    (u₁ u₂ : {l : Λ.boxLinks // l.1 ∈ B} → SUN N)
    {g : FiniteBoxConfig N Λ → ℝ} (hg : Continuous g) {R : ℝ}
    (hosc : ∀ U U' : FiniteBoxConfig N Λ, |g U - g U'| ≤ R) :
    |condExp β Λ B u₁ g - condExp β Λ B u₂ g| ≤ R := by
  let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)
  let μI := Measure.pi (fun _ : {l : Λ.boxLinks // l.1 ∉ B} => sunHaarMeasure N)
  have hZ1 : 0 < condZ β Λ B u₁ := condZ_pos β Λ B u₁
  have hZ2 : 0 < condZ β Λ B u₂ := condZ_pos β Λ B u₂
  have hw_cont : ∀ u_B : {l : Λ.boxLinks // l.1 ∈ B} → SUN N,
      Continuous (fun u_I : {l : Λ.boxLinks // l.1 ∉ B} → SUN N =>
        boxWilsonWeight β Λ (eB.symm (u_B, u_I))) := fun u_B =>
    (continuous_boxWilsonWeight Λ β).comp
      (continuous_splitPredEquiv_symm.comp (continuous_const.prodMk continuous_id))
  have hg_cont : ∀ u_B : {l : Λ.boxLinks // l.1 ∈ B} → SUN N,
      Continuous (fun u_I : {l : Λ.boxLinks // l.1 ∉ B} → SUN N =>
        g (eB.symm (u_B, u_I))) := fun u_B =>
    hg.comp (continuous_splitPredEquiv_symm.comp (continuous_const.prodMk continuous_id))
  -- Step 1: For every `U`, `|g U - condExp u₂ g| ≤ R`.
  have hpt : ∀ U : FiniteBoxConfig N Λ, |g U - condExp β Λ B u₂ g| ≤ R := by
    intro U
    have hrew : g U - condExp β Λ B u₂ g =
        (condZ β Λ B u₂)⁻¹ * ∫ u_I, boxWilsonWeight β Λ (eB.symm (u₂, u_I)) *
          (g U - g (eB.symm (u₂, u_I))) ∂μI := by
      unfold condExp
      have hfun : (fun u_I : {l : Λ.boxLinks // l.1 ∉ B} → SUN N =>
            boxWilsonWeight β Λ (eB.symm (u₂, u_I)) * (g U - g (eB.symm (u₂, u_I)))) =
          fun u_I => g U * boxWilsonWeight β Λ (eB.symm (u₂, u_I)) -
            boxWilsonWeight β Λ (eB.symm (u₂, u_I)) * g (eB.symm (u₂, u_I)) := by
        funext u_I; ring
      have ha : Integrable (fun u_I => g U * boxWilsonWeight β Λ (eB.symm (u₂, u_I))) μI :=
        (integrable_of_cont (hw_cont u₂)).const_mul (g U)
      have hb : Integrable (fun u_I =>
          boxWilsonWeight β Λ (eB.symm (u₂, u_I)) * g (eB.symm (u₂, u_I))) μI :=
        integrable_of_cont ((hw_cont u₂).mul (hg_cont u₂))
      rw [hfun, integral_sub ha hb, integral_const_mul]
      dsimp only [μI, eB]
      change g U - (condZ β Λ B u₂)⁻¹ * _ = (condZ β Λ B u₂)⁻¹ * (g U * condZ β Λ B u₂ - _)
      field_simp [hZ2.ne']
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hZ2)]
    have hnum : |∫ u_I, boxWilsonWeight β Λ (eB.symm (u₂, u_I)) *
        (g U - g (eB.symm (u₂, u_I))) ∂μI| ≤ condZ β Λ B u₂ * R := by
      calc |∫ u_I, boxWilsonWeight β Λ (eB.symm (u₂, u_I)) * (g U - g (eB.symm (u₂, u_I))) ∂μI|
          ≤ ∫ u_I, |boxWilsonWeight β Λ (eB.symm (u₂, u_I)) * (g U - g (eB.symm (u₂, u_I)))| ∂μI := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun u_I => boxWilsonWeight β Λ (eB.symm (u₂, u_I)) * (g U - g (eB.symm (u₂, u_I))))
        _ ≤ ∫ u_I, boxWilsonWeight β Λ (eB.symm (u₂, u_I)) * R ∂μI := by
            refine integral_mono
              (integrable_of_cont ((hw_cont u₂).mul (continuous_const.sub (hg_cont u₂))).abs)
              (integrable_of_cont ((hw_cont u₂).mul continuous_const)) fun u_I => ?_
            have hw_pos : 0 < boxWilsonWeight β Λ (eB.symm (u₂, u_I)) := Real.exp_pos _
            rw [abs_mul, abs_of_pos hw_pos]
            exact mul_le_mul_of_nonneg_left (hosc U _) hw_pos.le
        _ = condZ β Λ B u₂ * R := by rw [integral_mul_const]; rfl
    calc (condZ β Λ B u₂)⁻¹ * |∫ u_I, boxWilsonWeight β Λ (eB.symm (u₂, u_I)) *
            (g U - g (eB.symm (u₂, u_I))) ∂μI|
        ≤ (condZ β Λ B u₂)⁻¹ * (condZ β Λ B u₂ * R) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZ2.le)
      _ = R := by field_simp [hZ2.ne']
  -- Step 2: Integrate Step 1 against `condExp u₁`.
  have hrew1 : condExp β Λ B u₁ g - condExp β Λ B u₂ g =
      (condZ β Λ B u₁)⁻¹ * ∫ u_I, boxWilsonWeight β Λ (eB.symm (u₁, u_I)) *
        (g (eB.symm (u₁, u_I)) - condExp β Λ B u₂ g) ∂μI := by
    have hfun : (fun u_I : {l : Λ.boxLinks // l.1 ∉ B} → SUN N =>
          boxWilsonWeight β Λ (eB.symm (u₁, u_I)) *
          (g (eB.symm (u₁, u_I)) - condExp β Λ B u₂ g)) =
        fun u_I => boxWilsonWeight β Λ (eB.symm (u₁, u_I)) * g (eB.symm (u₁, u_I)) -
          condExp β Λ B u₂ g * boxWilsonWeight β Λ (eB.symm (u₁, u_I)) := by
      funext u_I; ring
    have ha : Integrable (fun u_I =>
        boxWilsonWeight β Λ (eB.symm (u₁, u_I)) * g (eB.symm (u₁, u_I))) μI :=
      integrable_of_cont ((hw_cont u₁).mul (hg_cont u₁))
    have hb : Integrable (fun u_I =>
        condExp β Λ B u₂ g * boxWilsonWeight β Λ (eB.symm (u₁, u_I))) μI :=
      (integrable_of_cont (hw_cont u₁)).const_mul _
    rw [hfun, integral_sub ha hb, integral_const_mul]
    unfold condExp
    dsimp only [μI, eB]
    change (condZ β Λ B u₁)⁻¹ * _ - _ = (condZ β Λ B u₁)⁻¹ * (_ - _ * condZ β Λ B u₁)
    field_simp [hZ1.ne']
  rw [hrew1, abs_mul, abs_of_pos (inv_pos.mpr hZ1)]
  have hnum1 : |∫ u_I, boxWilsonWeight β Λ (eB.symm (u₁, u_I)) *
      (g (eB.symm (u₁, u_I)) - condExp β Λ B u₂ g) ∂μI| ≤ condZ β Λ B u₁ * R := by
    calc |∫ u_I, boxWilsonWeight β Λ (eB.symm (u₁, u_I)) *
            (g (eB.symm (u₁, u_I)) - condExp β Λ B u₂ g) ∂μI|
        ≤ ∫ u_I, |boxWilsonWeight β Λ (eB.symm (u₁, u_I)) *
            (g (eB.symm (u₁, u_I)) - condExp β Λ B u₂ g)| ∂μI := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun u_I => boxWilsonWeight β Λ (eB.symm (u₁, u_I)) *
              (g (eB.symm (u₁, u_I)) - condExp β Λ B u₂ g))
      _ ≤ ∫ u_I, boxWilsonWeight β Λ (eB.symm (u₁, u_I)) * R ∂μI := by
          refine integral_mono
            (integrable_of_cont ((hw_cont u₁).mul ((hg_cont u₁).sub continuous_const)).abs)
            (integrable_of_cont ((hw_cont u₁).mul continuous_const)) fun u_I => ?_
          have hw_pos : 0 < boxWilsonWeight β Λ (eB.symm (u₁, u_I)) := Real.exp_pos _
          rw [abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_left (hpt _) hw_pos.le
      _ = condZ β Λ B u₁ * R := by rw [integral_mul_const]; rfl
  calc (condZ β Λ B u₁)⁻¹ * |∫ u_I, boxWilsonWeight β Λ (eB.symm (u₁, u_I)) *
          (g (eB.symm (u₁, u_I)) - condExp β Λ B u₂ g) ∂μI|
      ≤ (condZ β Λ B u₁)⁻¹ * (condZ β Λ B u₁ * R) :=
        mul_le_mul_of_nonneg_left hnum1 (inv_nonneg.mpr hZ1.le)
    _ = R := by field_simp [hZ1.ne']

/-- **Part 1 of `YM-W507`**: Uniform exponential clustering for ALL continuous bounded real
    local observables `F, G` separated in Euclidean time by `d`, for `18 * Real.tanh β < 1`. -/
theorem dobrushin_exponential_clustering_4D {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    (Λ : SymmetricBox) (A B : Finset Link) (F G : GaugeConfig N → ℝ) (d : ℕ)
    (hF_loc : ∀ U V, (∀ l ∈ A, U l = V l) → F U = F V)
    (hG_loc : ∀ U V, (∀ l ∈ B, U l = V l) → G U = G V)
    (hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hG_cont : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)))
    (hsep : ∀ l₁ ∈ A, ∀ l₂ ∈ B, (d : ℤ) ≤ l₂.site 0 - l₁.site 0)
    (M_F M_G : ℝ) (hMF : 0 ≤ M_F) (hMG : 0 ≤ M_G)
    (hF_bdd : ∀ U, |F U| ≤ M_F) (hG_bdd : ∀ U, |G U| ≤ M_G) :
    ‖boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun U => (F U : ℂ)) (fun U => (G U : ℂ))‖ ≤
      (A.card : ℝ) * M_F * M_G * Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (d : ℝ)) := by
  set m : ℝ := Real.log (1 / (18 * Real.tanh β))
  have htanh_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have h18t_pos : 0 < 18 * Real.tanh β := by linarith
  have hm_pos : 0 < m := Real.log_pos (by rw [one_lt_div h18t_pos]; exact hβ_dob)
  rw [norm_boxWilsonCovariance_ofReal]
  have hZpos : 0 < boxWilsonPartitionFn (sunHaarMeasure N) β Λ :=
    boxWilsonPartitionFn_pos (by omega) (sunHaarMeasure N) hβ.le Λ
  -- Case 1: `A = ∅`, so `F` is constant and covariance vanishes.
  by_cases hA : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hF_const : ∀ U : GaugeConfig N, F U = F (fun _ => 1) := fun U =>
      hF_loc U (fun _ => 1) fun l hl => by rw [hA] at hl; exact (Finset.notMem_empty l hl).elim
    have hFG : boxWilsonExpectationReal β Λ (fun U => F U * G U) =
        F (fun _ => 1) * boxWilsonExpectationReal β Λ G := by
      unfold boxWilsonExpectationReal
      simp_rw [hF_const]
      have hfun : (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * (F (fun _ => 1) * G (extendBoxConfig U))) =
          fun U : FiniteBoxConfig N Λ => F (fun _ => 1) * (boxWilsonWeight β Λ U * G (extendBoxConfig U)) := by
        funext U; ring
      rw [hfun, integral_const_mul]; ring
    have hF1 : boxWilsonExpectationReal β Λ F = F (fun _ => 1) := by
      unfold boxWilsonExpectationReal
      simp_rw [hF_const]
      rw [integral_mul_const]
      change (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ *
        (boxWilsonPartitionFn (sunHaarMeasure N) β Λ * F (fun _ => 1)) = F (fun _ => 1)
      field_simp [hZpos.ne']
    rw [hFG, hF1, sub_self, abs_zero, hA, Finset.card_empty]
    simp
  -- Case 2: `B = ∅`, so `G` is constant and covariance vanishes.
  by_cases hB : B.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hG_const : ∀ U : GaugeConfig N, G U = G (fun _ => 1) := fun U =>
      hG_loc U (fun _ => 1) fun l hl => by rw [hB] at hl; exact (Finset.notMem_empty l hl).elim
    have hFG : boxWilsonExpectationReal β Λ (fun U => F U * G U) =
        boxWilsonExpectationReal β Λ F * G (fun _ => 1) := by
      unfold boxWilsonExpectationReal
      simp_rw [hG_const]
      have hfun : (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * (F (extendBoxConfig U) * G (fun _ => 1))) =
          fun U : FiniteBoxConfig N Λ => (boxWilsonWeight β Λ U * F (extendBoxConfig U)) * G (fun _ => 1) := by
        funext U; ring
      rw [hfun, integral_mul_const]; ring
    have hG1 : boxWilsonExpectationReal β Λ G = G (fun _ => 1) := by
      unfold boxWilsonExpectationReal
      simp_rw [hG_const]
      rw [integral_mul_const]
      change (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ *
        (boxWilsonPartitionFn (sunHaarMeasure N) β Λ * G (fun _ => 1)) = G (fun _ => 1)
      field_simp [hZpos.ne']
    rw [hFG, hG1, sub_self, abs_zero]
    positivity
  -- Case 3: `d = 0` — direct Cauchy–Schwarz bound `M_F * M_G ≤ A.card * M_F * M_G`.
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    let μΛ := Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)
    let p : FiniteBoxConfig N Λ → ℝ := fun U =>
      (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ * boxWilsonWeight β Λ U
    have hp_cont : Continuous p := continuous_const.mul (continuous_boxWilsonWeight Λ β)
    have hp_nn : ∀ U, 0 ≤ p U := fun U => mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le
    have hp_int : ∫ U, p U ∂μΛ = 1 := by
      simp only [p]
      rw [integral_const_mul]
      exact inv_mul_cancel₀ hZpos.ne'
    have hcov_rew :
        boxWilsonExpectationReal β Λ (fun U => F U * G U) -
          boxWilsonExpectationReal β Λ F * boxWilsonExpectationReal β Λ G =
        (∫ U, p U * (F (extendBoxConfig U) * G (extendBoxConfig U)) ∂μΛ) -
          (∫ U, p U * F (extendBoxConfig U) ∂μΛ) * (∫ U, p U * G (extendBoxConfig U) ∂μΛ) := by
      unfold boxWilsonExpectationReal
      simp only [p, mul_assoc, integral_const_mul]
      rfl
    rw [hcov_rew]
    have hcs := abs_weighted_cov_le_mul_bounds hp_cont hp_nn hp_int hF_cont hG_cont hMF hMG
      (fun U => hF_bdd (extendBoxConfig U)) (fun U => hG_bdd (extendBoxConfig U))
    have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hA
    nlinarith [mul_nonneg hMF hMG]
  -- Case 4: `d ≥ 1`, `A.Nonempty`, `B.Nonempty`.
  let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)
  let V_B := {l : Λ.boxLinks // l.1 ∈ B}
  let V_I := {l : Λ.boxLinks // l.1 ∉ B}
  let μB := Measure.pi (fun _ : V_B => sunHaarMeasure N)
  let μI := Measure.pi (fun _ : V_I => sunHaarMeasure N)
  have hmpB := measurePreserving_splitPredEquiv_symm (sunHaarMeasure N)
    (fun l : Λ.boxLinks => l.1 ∈ B)
  let f : FiniteBoxConfig N Λ → ℝ := fun U => F (extendBoxConfig U)
  let h : (V_B → SUN N) → ℝ := fun u_B => condExp β Λ B u_B f
  let gB : (V_B → SUN N) → ℝ := fun u_B => G (extendBoxConfig (eB.symm (u_B, fun _ => 1)))
  let pB : (V_B → SUN N) → ℝ := fun u_B =>
    (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ * condZ β Λ B u_B
  have hh_cont : Continuous h := continuous_condExp β Λ B hF_cont
  have hgB_cont : Continuous gB :=
    hG_cont.comp (continuous_splitPredEquiv_symm.comp (continuous_id.prodMk continuous_const))
  have hpB_cont : Continuous pB := continuous_const.mul (continuous_condZ β Λ B)
  have hpB_nn : ∀ u_B, 0 ≤ pB u_B := fun u_B =>
    mul_nonneg (inv_nonneg.mpr hZpos.le) (condZ_pos β Λ B u_B).le
  have hgB_eq : ∀ u_B u_I, G (extendBoxConfig (eB.symm (u_B, u_I))) = gB u_B := by
    intro u_B u_I
    refine hG_loc _ _ fun l hlB => ?_
    unfold extendBoxConfig
    by_cases hl : l ∈ Λ.boxLinks
    · simp [eB, splitPredEquiv, hl, hlB]
    · simp [hl]
  have hZ_split : boxWilsonPartitionFn (sunHaarMeasure N) β Λ = ∫ u_B, condZ β Λ B u_B ∂μB := by
    unfold boxWilsonPartitionFn
    have hint_w : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) => boxWilsonWeight β Λ (eB.symm z)) (μB.prod μI) :=
      integrable_of_cont ((continuous_boxWilsonWeight Λ β).comp continuous_splitPredEquiv_symm)
    rw [← hmpB.integral_comp' (boxWilsonWeight β Λ), integral_prod _ hint_w]
    rfl
  have hpB_int : ∫ u_B, pB u_B ∂μB = 1 := by
    simp only [pB]
    rw [integral_const_mul, ← hZ_split, inv_mul_cancel₀ hZpos.ne']
  have hEF : boxWilsonExpectationReal β Λ F = ∫ u_B, pB u_B * h u_B ∂μB := by
    unfold boxWilsonExpectationReal
    have hint_wf : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) =>
          boxWilsonWeight β Λ (eB.symm z) * f (eB.symm z)) (μB.prod μI) :=
      integrable_of_cont (((continuous_boxWilsonWeight Λ β).mul hF_cont).comp continuous_splitPredEquiv_symm)
    rw [← hmpB.integral_comp' (fun U => boxWilsonWeight β Λ U * f U),
        integral_prod _ hint_wf, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
    have hZ_ne : condZ β Λ B u_B ≠ 0 := (condZ_pos β Λ B u_B).ne'
    dsimp only [pB, h, condExp, μI, eB, V_I]
    field_simp [hZ_ne]
  have hEG : boxWilsonExpectationReal β Λ G = ∫ u_B, pB u_B * gB u_B ∂μB := by
    unfold boxWilsonExpectationReal
    have hint_wg : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) =>
          boxWilsonWeight β Λ (eB.symm z) * G (extendBoxConfig (eB.symm z))) (μB.prod μI) :=
      integrable_of_cont (((continuous_boxWilsonWeight Λ β).mul hG_cont).comp continuous_splitPredEquiv_symm)
    rw [← hmpB.integral_comp' (fun U => boxWilsonWeight β Λ U * G (extendBoxConfig U)),
        integral_prod _ hint_wg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
    simp_rw [hgB_eq u_B]
    rw [integral_mul_const]
    simp only [pB, condZ]
    ring
  have hEFG : boxWilsonExpectationReal β Λ (fun U => F U * G U) =
      ∫ u_B, pB u_B * (h u_B * gB u_B) ∂μB := by
    unfold boxWilsonExpectationReal
    have hint_wfg : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) =>
          boxWilsonWeight β Λ (eB.symm z) * (f (eB.symm z) * G (extendBoxConfig (eB.symm z)))) (μB.prod μI) :=
      integrable_of_cont
        (((continuous_boxWilsonWeight Λ β).mul (hF_cont.mul hG_cont)).comp continuous_splitPredEquiv_symm)
    rw [← hmpB.integral_comp' (fun U => boxWilsonWeight β Λ U * (f U * G (extendBoxConfig U))),
        integral_prod _ hint_wfg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
    dsimp only
    have hZ_ne : condZ β Λ B u_B ≠ 0 := (condZ_pos β Λ B u_B).ne'
    have hinner :
        (fun u_I => boxWilsonWeight β Λ (eB.symm (u_B, u_I)) *
          (f (eB.symm (u_B, u_I)) * G (extendBoxConfig (eB.symm (u_B, u_I))))) =
        fun u_I => (boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * f (eB.symm (u_B, u_I))) * gB u_B := by
      funext u_I; rw [hgB_eq u_B u_I]; ring
    rw [hinner, integral_mul_const]
    dsimp only [pB, h, condExp, μI, eB, V_I]
    field_simp [hZ_ne]
  rw [hEFG, hEF, hEG]
  -- Pass from every `0 ≤ m' < m` to `m` via `le_mul_exp_of_forall_lt`.
  refine le_mul_exp_of_forall_lt hm_pos fun m' hm'_nn hm'_lt => ?_
  -- Define `t_B = min_{l ∈ B} l.site 0` and 1-Lipschitz time distance `ψ_time l = (t_B - l.site 0).toNat`.
  set tB : ℤ := (B.image (fun l => l.site 0)).min' (hB.image _)
  have htB_le : ∀ l ∈ B, tB ≤ l.site 0 := fun l hl =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hl)
  have htB_mem : ∃ l₂ ∈ B, l₂.site 0 = tB := by
    have hmem : tB ∈ B.image (fun l => l.site 0) := Finset.min'_mem _ _
    exact Finset.mem_image.mp hmem
  let ψ : Link → ℕ := fun l => (tB - l.site 0).toNat
  have hψ_lip : ∀ l l' : Link, l' ∈ linkNeighbors l → ψ l ≤ ψ l' + 1 := by
    intro l l' hnbr
    have hdiff := (linkNeighbors_coord_diff_le_one hnbr 0).1
    rw [abs_le] at hdiff
    dsimp only [ψ]
    omega
  let I : Finset Λ.boxLinks := Finset.univ.filter (fun l : Λ.boxLinks => l.1 ∉ B)
  let w : Λ.boxLinks → ℝ := fun l => Real.exp (-m' * (ψ l.1 : ℝ))
  set θ : ℝ := 18 * Real.tanh β * Real.exp m'
  have hθ_lt : θ < 1 := by
    have hexp_lt : Real.exp m' < Real.exp m := Real.exp_lt_exp.mpr hm'_lt
    have hexp_m : Real.exp m = 1 / (18 * Real.tanh β) :=
      Real.exp_log (div_pos zero_lt_one h18t_pos)
    rw [hexp_m] at hexp_lt
    calc θ = 18 * Real.tanh β * Real.exp m' := rfl
      _ < 18 * Real.tanh β * (1 / (18 * Real.tanh β)) :=
        mul_lt_mul_of_pos_left hexp_lt h18t_pos
      _ = 1 := by field_simp [h18t_pos.ne']
  -- Bound oscillation of `h` via greedy contraction!
  have hosc_h : ∀ u₁ u₂ : V_B → SUN N,
      |h u₁ - h u₂| ≤ 2 * (A.card : ℝ) * M_F * Real.exp (-m' * (d : ℝ)) := by
    intro u₁ u₂
    have hcontr := greedy_weighted_oscillation_contraction
      I (singleLinkKernel β Λ) (dobrushinMatrix β Λ) w θ
      (fun j => Real.exp_pos _)
      (fun j hjOut => by
        have hjB : j.1 ∈ B := by
          by_contra hnot
          exact hjOut (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
        have hψ0 : ψ j.1 = 0 := by
          have hle := htB_le j.1 hjB
          dsimp only [ψ]
          omega
        simp [w, hψ0])
      hθ_lt
      (fun i _ => dobrushinMatrix_weighted_sum_le hβ.le hm'_nn Λ ψ hψ_lip i)
      (fun i _ g hg => continuous_singleLinkKernel β Λ i hg)
      (fun i _ g hg => oscAt_singleLinkKernel_self β Λ i hg)
      (fun i _ j hne g hg => oscAt_singleLinkKernel_other hN hβ.le Λ hne hg)
      (fun i j => by
        unfold dobrushinMatrix
        split_ifs
        · exact htanh_pos.le
        · exact le_rfl)
      (condExp β Λ B u₁) (condExp β Λ B u₂)
      (fun i hi g hg => condExp_singleLinkKernel β Λ B u₁ i (Finset.mem_filter.mp hi).2 hg)
      (fun i hi g hg => condExp_singleLinkKernel β Λ B u₂ i (Finset.mem_filter.mp hi).2 hg)
      (fun g hg R hR => abs_condExp_sub_le_osc β Λ B u₁ u₂ hg hR)
      f hF_cont
    -- Bound `∑ j, w j * oscAt j f` by restricting to `j.1 ∈ A`.
    set SA : Finset Λ.boxLinks := Finset.univ.filter (fun j : Λ.boxLinks => j.1 ∈ A)
    have hsum_restrict :
        ∑ j : Λ.boxLinks, w j * oscAt j f = ∑ j ∈ SA, w j * oscAt j f := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Λ.boxLinks => j.1 ∈ A)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Λ.boxLinks => j.1 ∉ A), w j * oscAt j f = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hjnot : j.1 ∉ A := (Finset.mem_filter.mp hj).2
          have hosc0 : oscAt j f = 0 := by
            refine oscAt_eq_zero_of_indep j (bounded_of_continuous_compact hF_cont) fun U u => ?_
            refine hF_loc _ _ fun l hlA => ?_
            unfold extendBoxConfig
            by_cases hl : l ∈ Λ.boxLinks
            · simp only [hl, ↓reduceDIte]
              have hne : (⟨l, hl⟩ : Λ.boxLinks) ≠ j := fun heq => hjnot (congrArg Subtype.val heq ▸ hlA)
              exact Function.update_of_ne hne u U
            · simp [hl]
          rw [hosc0, mul_zero]
      rw [h0, add_zero]
    have hSA_card : SA.card ≤ A.card := by
      have hinj : (SA.image Subtype.val).card = SA.card :=
        Finset.card_image_of_injective SA Subtype.val_injective
      have hsub : SA.image Subtype.val ⊆ A := by
        intro l hl
        rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
      calc SA.card = (SA.image Subtype.val).card := hinj.symm
        _ ≤ A.card := Finset.card_le_card hsub
    have hsum_le :
        ∑ j ∈ SA, w j * oscAt j f ≤ 2 * (A.card : ℝ) * M_F * Real.exp (-m' * (d : ℝ)) := by
      calc ∑ j ∈ SA, w j * oscAt j f
          ≤ ∑ _j ∈ SA, Real.exp (-m' * (d : ℝ)) * (2 * M_F) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjA : j.1 ∈ A := (Finset.mem_filter.mp hj).2
            have hd_le : d ≤ ψ j.1 := by
              obtain ⟨l₂, hl₂B, hl₂t⟩ := htB_mem
              have hle := hsep j.1 hjA l₂ hl₂B
              rw [hl₂t] at hle
              dsimp only [ψ]
              omega
            have hw_le : w j ≤ Real.exp (-m' * (d : ℝ)) := by
              dsimp only [w]
              refine Real.exp_le_exp.mpr ?_
              have hcast : (d : ℝ) ≤ (ψ j.1 : ℝ) := by exact_mod_cast hd_le
              nlinarith
            have hosc_le : oscAt j f ≤ 2 * M_F :=
              oscAt_le j fun U u => by
                calc |f U - f (Function.update U j u)|
                    ≤ |f U| + |f (Function.update U j u)| := abs_sub _ _
                  _ ≤ M_F + M_F := add_le_add (hF_bdd _) (hF_bdd _)
                  _ = 2 * M_F := by ring
            exact mul_le_mul hw_le hosc_le
              (oscAt_nonneg j (bounded_of_continuous_compact hF_cont)) (Real.exp_pos _).le
        _ = (SA.card : ℝ) * (Real.exp (-m' * (d : ℝ)) * (2 * M_F)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A.card : ℝ) * (Real.exp (-m' * (d : ℝ)) * (2 * M_F)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hSA_card) (by positivity)
        _ = 2 * (A.card : ℝ) * M_F * Real.exp (-m' * (d : ℝ)) := by ring
    exact le_trans hcontr (hsum_restrict ▸ hsum_le)
  have hcov_bound := abs_weighted_cov_le_half_osc_mul_bound hpB_cont hpB_nn hpB_int
    hh_cont hgB_cont (by positivity) hMG hosc_h (fun u_B => hG_bdd _)
  have hclean : (2 * (A.card : ℝ) * M_F * Real.exp (-m' * (d : ℝ)) / 2) * M_G =
      (A.card : ℝ) * M_F * M_G * Real.exp (-m' * (d : ℝ)) := by ring
  linarith

/-! ## 8. Application 2: Exponential Infinite-Volume Convergence & Unique Gibbs Limit -/

/-- Reindexing measurable equivalence for finite product spaces along a bijection `ι₁ ≃ ι₂`. -/
def reindexPiEquiv {α : Type*} [MeasurableSpace α] {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    (ι₁ → α) ≃ᵐ (ι₂ → α) where
  toFun f j := f (e.symm j)
  invFun g i := g (e i)
  left_inv f := funext fun i => by simp
  right_inv g := funext fun j => by simp
  measurable_toFun := Measurable.of_eval fun j => measurable_pi_apply (e.symm j)
  measurable_invFun := Measurable.of_eval fun i => measurable_pi_apply (e i)

lemma measurePreserving_reindexPiEquiv_symm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) :
    MeasurePreserving (reindexPiEquiv (α := α) e).symm
      (Measure.pi (fun _ : ι₂ => μ)) (Measure.pi (fun _ : ι₁ => μ)) := by
  let ep := reindexPiEquiv (α := α) e
  refine ⟨ep.symm.measurable, (Measure.pi_eq fun s _hs => ?_).symm⟩
  rw [ep.symm.map_apply]
  have hpre : ep.symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun j : ι₂ => s (e.symm j)) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h j
      simpa [ep, reindexPiEquiv] using h (e.symm j)
    · intro h i
      simpa [ep, reindexPiEquiv] using h (e i)
  rw [hpre, Measure.pi_pi]
  exact (Fintype.prod_equiv e (fun i => μ (s i)) (fun j => μ (s (e.symm j))) (fun i => by simp)).symm

/-- Pushing a function on `FiniteBoxConfig N Λ₁` up to a larger box `Λ₂ ≥ Λ₁` leaves its
    product Haar integral unchanged. -/
lemma integral_restrict_eq_box {N : ℕ} {Λ₁ Λ₂ : SymmetricBox}
    (hLs : Λ₁.Ls ≤ Λ₂.Ls) (hLt : Λ₁.Lt ≤ Λ₂.Lt)
    (φ : FiniteBoxConfig N Λ₁ → ℝ) (hφ : Continuous φ) :
    let hsub := boxLinks_subset_of_le hLs hLt
    let restrict : FiniteBoxConfig N Λ₂ → FiniteBoxConfig N Λ₁ :=
      fun U l => U ⟨l.1, hsub l.2⟩
    ∫ U : FiniteBoxConfig N Λ₂, φ (restrict U)
      ∂(Measure.pi (fun _ : Λ₂.boxLinks => sunHaarMeasure N)) =
    ∫ U₁ : FiniteBoxConfig N Λ₁, φ U₁
      ∂(Measure.pi (fun _ : Λ₁.boxLinks => sunHaarMeasure N)) := by
  intro hsub restrict
  let p (l : Λ₂.boxLinks) : Prop := l.1 ∈ Λ₁.boxLinks
  let eP := splitPredEquiv (α := SUN N) p
  have hmpP := measurePreserving_splitPredEquiv_symm (sunHaarMeasure N) p
  let μ₁' := Measure.pi (fun _ : {l : Λ₂.boxLinks // p l} => sunHaarMeasure N)
  let μ₂' := Measure.pi (fun _ : {l : Λ₂.boxLinks // ¬ p l} => sunHaarMeasure N)
  let idxEquiv : {l : Λ₂.boxLinks // p l} ≃ Λ₁.boxLinks :=
    { toFun := fun l => ⟨l.1.1, l.2⟩
      invFun := fun l => ⟨⟨l.1, hsub l.2⟩, l.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eIdx := reindexPiEquiv (α := SUN N) idxEquiv
  have hmpIdx := measurePreserving_reindexPiEquiv_symm (sunHaarMeasure N) idxEquiv
  have hrestrict_eq : ∀ q₁ q₂, restrict (eP.symm (q₁, q₂)) = eIdx q₁ := by
    intro q₁ q₂; funext l
    simp only [restrict, eP, splitPredEquiv, eIdx, reindexPiEquiv, idxEquiv, p]
    simp [l.2]
  have hrestrict_cont : Continuous restrict :=
    continuous_pi fun l => continuous_apply (⟨l.1, hsub l.2⟩ : Λ₂.boxLinks)
  have hint_prod : Integrable
      (fun z : ({l : Λ₂.boxLinks // p l} → SUN N) × ({l : Λ₂.boxLinks // ¬ p l} → SUN N) =>
        φ (restrict (eP.symm z))) (μ₁'.prod μ₂') :=
    integrable_of_cont ((hφ.comp hrestrict_cont).comp continuous_splitPredEquiv_symm)
  rw [← hmpP.integral_comp' (fun U => φ (restrict U)), integral_prod _ hint_prod]
  have hinner : ∀ q₁ : {l : Λ₂.boxLinks // p l} → SUN N,
      ∫ q₂, φ (restrict (eP.symm (q₁, q₂))) ∂μ₂' = φ (eIdx q₁) := by
    intro q₁
    simp_rw [hrestrict_eq q₁]
    simp [integral_const]
  simp_rw [hinner]
  rw [← hmpIdx.integral_comp' (fun q₁ => φ (eIdx q₁))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U₁ => ?_)
  simp [eIdx]

/-- Normalized expectation functional on `FiniteBoxConfig N Λ` weighted by `plaqSetWeight β Λ P`. -/
def plaqSetExp {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette)
    (f : FiniteBoxConfig N Λ → ℝ) : ℝ :=
  (∫ U : FiniteBoxConfig N Λ, plaqSetWeight β Λ P U
    ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)))⁻¹ *
    ∫ U : FiniteBoxConfig N Λ, plaqSetWeight β Λ P U * f U
      ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N))

lemma integral_plaqSetWeight_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (P : Finset Plaquette) :
    0 < ∫ U : FiniteBoxConfig N Λ, plaqSetWeight β Λ P U
      ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) := by
  let μΛ := Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)
  have hcont := continuous_plaqSetWeight (N := N) β Λ P
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : ∫ _U, plaqSetWeight β Λ P U₀ ∂μΛ ≤ ∫ U, plaqSetWeight β Λ P U ∂μΛ :=
    integral_mono (integrable_const _) (integrable_of_cont hcont) (fun U => hmin (Set.mem_univ U))
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (plaqSetWeight_pos β Λ P U₀) hle

lemma abs_plaqSetExp_sub_le_osc {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (P₁ P₂ : Finset Plaquette) {g : FiniteBoxConfig N Λ → ℝ} (hg : Continuous g) {R : ℝ}
    (hosc : ∀ U U' : FiniteBoxConfig N Λ, |g U - g U'| ≤ R) :
    |plaqSetExp β Λ P₁ g - plaqSetExp β Λ P₂ g| ≤ R := by
  let μΛ := Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)
  set Z₁ := ∫ U : FiniteBoxConfig N Λ, plaqSetWeight β Λ P₁ U ∂μΛ
  set Z₂ := ∫ U : FiniteBoxConfig N Λ, plaqSetWeight β Λ P₂ U ∂μΛ
  have hZ₁ : 0 < Z₁ := integral_plaqSetWeight_pos β Λ P₁
  have hZ₂ : 0 < Z₂ := integral_plaqSetWeight_pos β Λ P₂
  have hpt : ∀ U : FiniteBoxConfig N Λ, |g U - plaqSetExp β Λ P₂ g| ≤ R := by
    intro U
    have hrew : g U - plaqSetExp β Λ P₂ g =
        Z₂⁻¹ * ∫ U', plaqSetWeight β Λ P₂ U' * (g U - g U') ∂μΛ := by
      unfold plaqSetExp
      have hfun : (fun U' => plaqSetWeight β Λ P₂ U' * (g U - g U')) =
          fun U' => g U * plaqSetWeight β Λ P₂ U' - plaqSetWeight β Λ P₂ U' * g U' := by
        funext U'; ring
      have ha : Integrable (fun U' => g U * plaqSetWeight β Λ P₂ U') μΛ :=
        (integrable_of_cont (continuous_plaqSetWeight β Λ P₂)).const_mul (g U)
      have hb : Integrable (fun U' => plaqSetWeight β Λ P₂ U' * g U') μΛ :=
        integrable_of_cont ((continuous_plaqSetWeight β Λ P₂).mul hg)
      rw [hfun, integral_sub ha hb, integral_const_mul]
      dsimp only [μΛ]
      change g U - Z₂⁻¹ * _ = Z₂⁻¹ * (g U * Z₂ - _)
      field_simp [hZ₂.ne']
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hZ₂)]
    have hnum : |∫ U', plaqSetWeight β Λ P₂ U' * (g U - g U') ∂μΛ| ≤ Z₂ * R := by
      calc |∫ U', plaqSetWeight β Λ P₂ U' * (g U - g U') ∂μΛ|
          ≤ ∫ U', |plaqSetWeight β Λ P₂ U' * (g U - g U')| ∂μΛ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun U' => plaqSetWeight β Λ P₂ U' * (g U - g U'))
        _ ≤ ∫ U', plaqSetWeight β Λ P₂ U' * R ∂μΛ := by
            refine integral_mono
              (integrable_of_cont ((continuous_plaqSetWeight β Λ P₂).mul (continuous_const.sub hg)).abs)
              (integrable_of_cont ((continuous_plaqSetWeight β Λ P₂).mul continuous_const)) fun U' => ?_
            rw [abs_mul, abs_of_pos (plaqSetWeight_pos β Λ P₂ U')]
            exact mul_le_mul_of_nonneg_left (hosc U U') (plaqSetWeight_pos β Λ P₂ U').le
        _ = Z₂ * R := by rw [integral_mul_const]
    calc Z₂⁻¹ * |∫ U', plaqSetWeight β Λ P₂ U' * (g U - g U') ∂μΛ|
        ≤ Z₂⁻¹ * (Z₂ * R) := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZ₂.le)
      _ = R := by field_simp [hZ₂.ne']
  have hrew1 : plaqSetExp β Λ P₁ g - plaqSetExp β Λ P₂ g =
      Z₁⁻¹ * ∫ U, plaqSetWeight β Λ P₁ U * (g U - plaqSetExp β Λ P₂ g) ∂μΛ := by
    have hfun : (fun U => plaqSetWeight β Λ P₁ U * (g U - plaqSetExp β Λ P₂ g)) =
        fun U => plaqSetWeight β Λ P₁ U * g U - plaqSetExp β Λ P₂ g * plaqSetWeight β Λ P₁ U := by
      funext U; ring
    have ha : Integrable (fun U => plaqSetWeight β Λ P₁ U * g U) μΛ :=
      integrable_of_cont ((continuous_plaqSetWeight β Λ P₁).mul hg)
    have hb : Integrable (fun U => plaqSetExp β Λ P₂ g * plaqSetWeight β Λ P₁ U) μΛ :=
      (integrable_of_cont (continuous_plaqSetWeight β Λ P₁)).const_mul _
    rw [hfun, integral_sub ha hb, integral_const_mul]
    unfold plaqSetExp
    dsimp only [μΛ]
    change Z₁⁻¹ * _ - _ = Z₁⁻¹ * (_ - _ * Z₁)
    field_simp [hZ₁.ne']
  rw [hrew1, abs_mul, abs_of_pos (inv_pos.mpr hZ₁)]
  have hnum1 : |∫ U, plaqSetWeight β Λ P₁ U * (g U - plaqSetExp β Λ P₂ g) ∂μΛ| ≤ Z₁ * R := by
    calc |∫ U, plaqSetWeight β Λ P₁ U * (g U - plaqSetExp β Λ P₂ g) ∂μΛ|
        ≤ ∫ U, |plaqSetWeight β Λ P₁ U * (g U - plaqSetExp β Λ P₂ g)| ∂μΛ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun U => plaqSetWeight β Λ P₁ U * (g U - plaqSetExp β Λ P₂ g))
      _ ≤ ∫ U, plaqSetWeight β Λ P₁ U * R ∂μΛ := by
          refine integral_mono
            (integrable_of_cont ((continuous_plaqSetWeight β Λ P₁).mul (hg.sub continuous_const)).abs)
            (integrable_of_cont ((continuous_plaqSetWeight β Λ P₁).mul continuous_const)) fun U => ?_
          rw [abs_mul, abs_of_pos (plaqSetWeight_pos β Λ P₁ U)]
          exact mul_le_mul_of_nonneg_left (hpt U) (plaqSetWeight_pos β Λ P₁ U).le
      _ = Z₁ * R := by rw [integral_mul_const]
  calc Z₁⁻¹ * |∫ U, plaqSetWeight β Λ P₁ U * (g U - plaqSetExp β Λ P₂ g) ∂μΛ|
      ≤ Z₁⁻¹ * (Z₁ * R) := mul_le_mul_of_nonneg_left hnum1 (inv_nonneg.mpr hZ₁.le)
    _ = R := by field_simp [hZ₁.ne']

/-- **Nested-Box Finite-Volume Difference Bound**:
    If `Λ₁ ≤ Λ₂` and `F` has support `A` at signed depth `≥ D` inside `Λ₁`, then
    `|E_{Λ₁, β}[F] - E_{Λ₂, β}[F]| ≤ 2 * |A| * M_F * exp (-m * D)`. -/
theorem nested_box_expectation_diff_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    {Λ₁ Λ₂ : SymmetricBox} (hLs : Λ₁.Ls ≤ Λ₂.Ls) (hLt : Λ₁.Lt ≤ Λ₂.Lt)
    (A : Finset Link) (F : GaugeConfig N → ℝ) (M_F : ℝ) (hMF : 0 ≤ M_F)
    (hF_bdd : ∀ U, |F U| ≤ M_F)
    (hF_loc : ∀ U V, (∀ l ∈ A, U l = V l) → F U = F V)
    (hF_cont₁ : Continuous (fun U : FiniteBoxConfig N Λ₁ => F (extendBoxConfig U)))
    (hF_cont₂ : Continuous (fun U : FiniteBoxConfig N Λ₂ => F (extendBoxConfig U)))
    (D : ℕ) (hD : ∀ l ∈ A, (D : ℤ) ≤ linkDepthInt Λ₁ l) :
    |boxWilsonExpectationReal β Λ₁ F - boxWilsonExpectationReal β Λ₂ F| ≤
      2 * (A.card : ℝ) * M_F * Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (D : ℝ)) := by
  set m : ℝ := Real.log (1 / (18 * Real.tanh β))
  have htanh_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have h18t_pos : 0 < 18 * Real.tanh β := by linarith
  have hm_pos : 0 < m := Real.log_pos (by rw [one_lt_div h18t_pos]; exact hβ_dob)
  have hsubLinks := boxLinks_subset_of_le hLs hLt
  let restrict : FiniteBoxConfig N Λ₂ → FiniteBoxConfig N Λ₁ :=
    fun U l => U ⟨l.1, hsubLinks l.2⟩
  -- For `U : FiniteBoxConfig N Λ₂`, `plaqSetWeight β Λ₂ Λ₁.boxPlaquettes U = boxWilsonWeight β Λ₁ (restrict U)`.
  have hw₁_eq : ∀ U : FiniteBoxConfig N Λ₂,
      plaqSetWeight β Λ₂ Λ₁.boxPlaquettes U = boxWilsonWeight β Λ₁ (restrict U) := by
    intro U
    unfold plaqSetWeight boxWilsonWeight wilsonAction
    apply congrArg Real.exp
    apply congrArg Neg.neg
    apply congrArg (β * ·)
    refine Finset.sum_congr rfl fun p hp => ?_
    refine wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
    have hl₁ : l ∈ Λ₁.boxLinks := plaquetteBoundaryLinks_subset_boxLinks Λ₁ hp hl
    have hl₂ : l ∈ Λ₂.boxLinks := hsubLinks hl₁
    simp [extendBoxConfig, restrict, hl₁, hl₂]
  -- Every `l ∈ A` lies in `Λ₁.boxLinks` (since `0 ≤ D ≤ linkDepthInt Λ₁ l`).
  have hA_in_Λ₁ : A ⊆ Λ₁.boxLinks := by
    intro l hlA
    have hD0 : (0 : ℤ) ≤ linkDepthInt Λ₁ l := le_trans (Nat.cast_nonneg D) (hD l hlA)
    exact mem_boxLinks_of_nonneg_depth Λ₁ l hD0
  -- Hence `F (extendBoxConfig U) = F (extendBoxConfig (restrict U))` on `FiniteBoxConfig N Λ₂`.
  have hF_eq : ∀ U : FiniteBoxConfig N Λ₂,
      F (extendBoxConfig U) = F (extendBoxConfig (restrict U)) := by
    intro U
    refine hF_loc _ _ fun l hlA => ?_
    have hl₁ : l ∈ Λ₁.boxLinks := hA_in_Λ₁ hlA
    have hl₂ : l ∈ Λ₂.boxLinks := hsubLinks hl₁
    simp [extendBoxConfig, restrict, hl₁, hl₂]
  -- Identify `boxWilsonExpectationReal β Λ₁ F = plaqSetExp β Λ₂ Λ₁.boxPlaquettes f₂`.
  let f₂ : FiniteBoxConfig N Λ₂ → ℝ := fun U => F (extendBoxConfig U)
  have hE₁_eq : boxWilsonExpectationReal β Λ₁ F = plaqSetExp β Λ₂ Λ₁.boxPlaquettes f₂ := by
    unfold boxWilsonExpectationReal boxWilsonPartitionFn plaqSetExp
    have hZ_eq :
        ∫ U : FiniteBoxConfig N Λ₂, plaqSetWeight β Λ₂ Λ₁.boxPlaquettes U
          ∂(Measure.pi (fun _ : Λ₂.boxLinks => sunHaarMeasure N)) =
        ∫ U₁ : FiniteBoxConfig N Λ₁, boxWilsonWeight β Λ₁ U₁
          ∂(Measure.pi (fun _ : Λ₁.boxLinks => sunHaarMeasure N)) := by
      simp_rw [hw₁_eq]
      exact integral_restrict_eq_box hLs hLt (boxWilsonWeight β Λ₁) (continuous_boxWilsonWeight Λ₁ β)
    have hnum_eq :
        ∫ U : FiniteBoxConfig N Λ₂, plaqSetWeight β Λ₂ Λ₁.boxPlaquettes U * f₂ U
          ∂(Measure.pi (fun _ : Λ₂.boxLinks => sunHaarMeasure N)) =
        ∫ U₁ : FiniteBoxConfig N Λ₁, boxWilsonWeight β Λ₁ U₁ * F (extendBoxConfig U₁)
          ∂(Measure.pi (fun _ : Λ₁.boxLinks => sunHaarMeasure N)) := by
      have hfun : (fun U : FiniteBoxConfig N Λ₂ => plaqSetWeight β Λ₂ Λ₁.boxPlaquettes U * f₂ U) =
          fun U : FiniteBoxConfig N Λ₂ =>
            boxWilsonWeight β Λ₁ (restrict U) * F (extendBoxConfig (restrict U)) := by
        funext U; simp only [f₂, hw₁_eq U, hF_eq U]
      rw [hfun]
      exact integral_restrict_eq_box hLs hLt
        (fun U₁ => boxWilsonWeight β Λ₁ U₁ * F (extendBoxConfig U₁))
        ((continuous_boxWilsonWeight Λ₁ β).mul hF_cont₁)
    rw [hZ_eq, hnum_eq]
  have hE₂_eq : boxWilsonExpectationReal β Λ₂ F = plaqSetExp β Λ₂ Λ₂.boxPlaquettes f₂ := rfl
  rw [hE₁_eq, hE₂_eq]
  -- Pass from every `0 ≤ m' < m` to `m`.
  refine le_mul_exp_of_forall_lt hm_pos fun m' hm'_nn hm'_lt => ?_
  let I : Finset Λ₂.boxLinks := Finset.univ.filter (fun l : Λ₂.boxLinks => 1 ≤ linkDepth Λ₁ l.1)
  let w : Λ₂.boxLinks → ℝ := fun l => Real.exp (-m' * (linkDepth Λ₁ l.1 : ℝ))
  set θ : ℝ := 18 * Real.tanh β * Real.exp m'
  have hθ_lt : θ < 1 := by
    have hexp_lt : Real.exp m' < Real.exp m := Real.exp_lt_exp.mpr hm'_lt
    have hexp_m : Real.exp m = 1 / (18 * Real.tanh β) :=
      Real.exp_log (div_pos zero_lt_one h18t_pos)
    rw [hexp_m] at hexp_lt
    calc θ = 18 * Real.tanh β * Real.exp m' := rfl
      _ < 18 * Real.tanh β * (1 / (18 * Real.tanh β)) :=
        mul_lt_mul_of_pos_left hexp_lt h18t_pos
      _ = 1 := by field_simp [h18t_pos.ne']
  -- For every `i ∈ I`, `Λ₁.boxPlaquettes` and `Λ₂.boxPlaquettes` contain the exact same
  -- 6 coplaquettes incident to `i`.
  have hmatch_I : ∀ i ∈ I,
      Λ₁.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p) =
        Λ₂.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p) := by
    intro i hi
    have hdepth : 1 ≤ linkDepth Λ₁ i.1 := (Finset.mem_filter.mp hi).2
    have hcopl := linkCoplaquettes_subset_boxPlaquettes_of_depth_pos Λ₁ hdepth
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp₁, hip⟩
      exact ⟨boxPlaquettes_subset_of_le hLs hLt hp₁, hip⟩
    · rintro ⟨hp₂, hip⟩
      have hmem : p ∈ linkCoplaquettes i.1 :=
        (mem_linkCoplaquettes i.1 p).mpr ⟨isOrderedPlaquette_of_mem_boxPlaquettes Λ₂ hp₂, hip⟩
      exact ⟨hcopl hmem, hip⟩
  have hcontr := greedy_weighted_oscillation_contraction
    I (singleLinkKernel β Λ₂) (dobrushinMatrix β Λ₂) w θ
    (fun j => Real.exp_pos _)
    (fun j hjOut => by
      have h0 : linkDepth Λ₁ j.1 = 0 := by
        by_contra hne
        have hpos : 1 ≤ linkDepth Λ₁ j.1 := Nat.one_le_iff_ne_zero.mpr hne
        exact hjOut (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      simp [w, h0])
    hθ_lt
    (fun i _ => dobrushinMatrix_weighted_sum_le hβ.le hm'_nn Λ₂ (linkDepth Λ₁)
      (fun l l' hnbr => linkDepth_le_succ_of_neighbor Λ₁ hnbr) i)
    (fun i _ g hg => continuous_singleLinkKernel β Λ₂ i hg)
    (fun i _ g hg => oscAt_singleLinkKernel_self β Λ₂ i hg)
    (fun i _ j hne g hg => oscAt_singleLinkKernel_other hN hβ.le Λ₂ hne hg)
    (fun i j => by
      unfold dobrushinMatrix
      split_ifs
      · exact htanh_pos.le
      · exact le_rfl)
    (plaqSetExp β Λ₂ Λ₁.boxPlaquettes) (plaqSetExp β Λ₂ Λ₂.boxPlaquettes)
    (fun i hi g hg => by
      unfold plaqSetExp
      rw [integral_plaqSetWeight_mul_singleLinkKernel β Λ₂ Λ₁.boxPlaquettes i (hmatch_I i hi) hg])
    (fun i _ g hg => by
      unfold plaqSetExp
      rw [integral_plaqSetWeight_mul_singleLinkKernel β Λ₂ Λ₂.boxPlaquettes i rfl hg])
    (fun g hg R hR => abs_plaqSetExp_sub_le_osc β Λ₂ Λ₁.boxPlaquettes Λ₂.boxPlaquettes hg hR)
    f₂ hF_cont₂
  -- Bound `∑ j, w j * oscAt j f₂` by restricting to `j.1 ∈ A`.
  set SA : Finset Λ₂.boxLinks := Finset.univ.filter (fun j : Λ₂.boxLinks => j.1 ∈ A)
  have hsum_restrict :
      ∑ j : Λ₂.boxLinks, w j * oscAt j f₂ = ∑ j ∈ SA, w j * oscAt j f₂ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Λ₂.boxLinks => j.1 ∈ A)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Λ₂.boxLinks => j.1 ∉ A), w j * oscAt j f₂ = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hjnot : j.1 ∉ A := (Finset.mem_filter.mp hj).2
        have hosc0 : oscAt j f₂ = 0 := by
          refine oscAt_eq_zero_of_indep j (bounded_of_continuous_compact hF_cont₂) fun U u => ?_
          refine hF_loc _ _ fun l hlA => ?_
          unfold extendBoxConfig
          by_cases hl : l ∈ Λ₂.boxLinks
          · simp only [hl, ↓reduceDIte]
            have hne : (⟨l, hl⟩ : Λ₂.boxLinks) ≠ j := fun heq => hjnot (congrArg Subtype.val heq ▸ hlA)
            exact Function.update_of_ne hne u U
          · simp [hl]
        rw [hosc0, mul_zero]
    rw [h0, add_zero]
  have hSA_card : SA.card ≤ A.card := by
    have hinj : (SA.image Subtype.val).card = SA.card :=
      Finset.card_image_of_injective SA Subtype.val_injective
    have hsub : SA.image Subtype.val ⊆ A := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    calc SA.card = (SA.image Subtype.val).card := hinj.symm
      _ ≤ A.card := Finset.card_le_card hsub
  have hsum_le :
      ∑ j ∈ SA, w j * oscAt j f₂ ≤ 2 * (A.card : ℝ) * M_F * Real.exp (-m' * (D : ℝ)) := by
    calc ∑ j ∈ SA, w j * oscAt j f₂
        ≤ ∑ _j ∈ SA, Real.exp (-m' * (D : ℝ)) * (2 * M_F) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjA : j.1 ∈ A := (Finset.mem_filter.mp hj).2
          have hw_le : w j ≤ Real.exp (-m' * (D : ℝ)) := by
            dsimp only [w]
            refine Real.exp_le_exp.mpr ?_
            have hDnat : D ≤ linkDepth Λ₁ j.1 :=
              le_linkDepth_of_le_linkDepthInt Λ₁ j.1 D (hD j.1 hjA)
            have hcast : (D : ℝ) ≤ (linkDepth Λ₁ j.1 : ℝ) := by exact_mod_cast hDnat
            nlinarith
          have hosc_le : oscAt j f₂ ≤ 2 * M_F :=
            oscAt_le j fun U u => by
              calc |f₂ U - f₂ (Function.update U j u)|
                  ≤ |f₂ U| + |f₂ (Function.update U j u)| := abs_sub _ _
                _ ≤ M_F + M_F := add_le_add (hF_bdd _) (hF_bdd _)
                _ = 2 * M_F := by ring
          exact mul_le_mul hw_le hosc_le
            (oscAt_nonneg j (bounded_of_continuous_compact hF_cont₂)) (Real.exp_pos _).le
      _ = (SA.card : ℝ) * (Real.exp (-m' * (D : ℝ)) * (2 * M_F)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * (Real.exp (-m' * (D : ℝ)) * (2 * M_F)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSA_card) (by positivity)
      _ = 2 * (A.card : ℝ) * M_F * Real.exp (-m' * (D : ℝ)) := by ring
  exact le_trans hcontr (hsum_restrict ▸ hsum_le)

/-- Standard cofinal sequence of hypercubic symmetric boxes `[-k-1, k+1]⁴`. -/
def cubeBox (k : ℕ) : SymmetricBox :=
  ⟨k + 1, k + 1, Nat.succ_pos k, Nat.succ_pos k⟩

/-- **Part 2 of `YM-W507`**: Exponential Cauchy convergence of `boxWilsonExpectation` as `Λ ↑ ℤ⁴`
    to a unique infinite-volume Gibbs expectation `E_inf`, with explicit depth bound. -/
theorem dobrushin_infinite_volume_gibbs_limit_4D {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    (A : Finset Link) (F : GaugeConfig N → ℝ) (M_F : ℝ)
    (hMF : 0 ≤ M_F) (hF_bdd : ∀ U, |F U| ≤ M_F)
    (hF_loc : ∀ U V, (∀ l ∈ A, U l = V l) → F U = F V)
    (hF_cont : ∀ Λ : SymmetricBox, Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    ∃ E_inf : ℂ, ∀ (Λ : SymmetricBox) (D : ℕ),
      (∀ l ∈ A, ∀ ν : Fin 4,
        let Lν : ℤ := if ν = 0 then Λ.Lt else Λ.Ls;
        -Lν + (D : ℤ) ≤ l.site ν ∧ l.site ν + unitStep l.dir ν ≤ Lν - (D : ℤ)) →
      ‖boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ (fun U => (F U : ℂ)) - E_inf‖ ≤
        2 * (A.card : ℝ) * M_F * Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (D : ℝ)) := by
  set m : ℝ := Real.log (1 / (18 * Real.tanh β))
  have htanh_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have h18t_pos : 0 < 18 * Real.tanh β := by linarith
  have hm_pos : 0 < m := Real.log_pos (by rw [one_lt_div h18t_pos]; exact hβ_dob)
  -- Find a finite radius `R : ℕ` containing all coordinates of `A`.
  have hexR : ∃ R : ℕ, ∀ l ∈ A, ∀ ν : Fin 4,
      -(R : ℤ) ≤ l.site ν ∧ l.site ν + unitStep l.dir ν ≤ (R : ℤ) := by
    let rad : Link → ℕ := fun l =>
      max (max ((l.site 0).natAbs + 1) ((l.site 1).natAbs + 1))
          (max ((l.site 2).natAbs + 1) ((l.site 3).natAbs + 1))
    refine ⟨A.sup rad, fun l hl ν => ?_⟩
    have hle : rad l ≤ A.sup rad := Finset.le_sup (f := rad) hl
    have hu : unitStep l.dir ν ≤ 1 := by unfold unitStep; split_ifs <;> omega
    have hcoord : (l.site ν).natAbs + 1 ≤ rad l := by
      dsimp only [rad]
      fin_cases ν <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    omega
  obtain ⟨R, hR⟩ := hexR
  let a : ℕ → ℝ := fun k => boxWilsonExpectationReal β (cubeBox k) F
  -- Show `a` is a Cauchy sequence in `ℝ`.
  have hCauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hexp_tendsto :
        Filter.Tendsto (fun n : ℕ => (2 * (A.card : ℝ) * M_F) * Real.exp (-m * (n : ℝ)))
          Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => -m * (n : ℝ)) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hm_pos) tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * (A.card : ℝ) * M_F)
    rw [Metric.tendsto_atTop] at hexp_tendsto
    obtain ⟨N₀, hN₀⟩ := hexp_tendsto ε hε
    refine ⟨R + N₀, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    rw [Real.dist_eq]
    have hord : ∀ p q : ℕ, R + N₀ ≤ p → p ≤ q → |a p - a q| < ε := by
      intro p q hp hpq
      have hdepth_p : ∀ l ∈ A, ((p + 1 - R : ℕ) : ℤ) ≤ linkDepthInt (cubeBox p) l := by
        intro l hl
        rw [le_linkDepthInt_iff]
        intro ν
        have hν := hR l hl ν
        dsimp only [boxBound, cubeBox]
        split_ifs <;> omega
      have hdiff := nested_box_expectation_diff_le hN hβ hβ_dob
        (show (cubeBox p).Ls ≤ (cubeBox q).Ls by dsimp [cubeBox]; omega)
        (show (cubeBox p).Lt ≤ (cubeBox q).Lt by dsimp [cubeBox]; omega)
        A F M_F hMF hF_bdd hF_loc (hF_cont _) (hF_cont _) (p + 1 - R) hdepth_p
      have hge : N₀ ≤ p + 1 - R := by omega
      have hsmall := hN₀ (p + 1 - R) hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
      exact lt_of_le_of_lt hdiff hsmall
    rcases le_total k₁ k₂ with hle | hle
    · exact hord k₁ k₂ hk₁ hle
    · rw [abs_sub_comm]
      exact hord k₂ k₁ hk₂ hle
  obtain ⟨E_inf_real, hlim⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨(E_inf_real : ℂ), fun Λ D hD => ?_⟩
  rw [boxWilsonExpectation_ofReal]
  have hnorm_eq :
      ‖((boxWilsonExpectationReal β Λ F : ℝ) : ℂ) - (E_inf_real : ℂ)‖ =
        |boxWilsonExpectationReal β Λ F - E_inf_real| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have hD_depth : ∀ l ∈ A, (D : ℤ) ≤ linkDepthInt Λ l := fun l hl =>
    (le_linkDepthInt_iff Λ l (D : ℤ)).mpr (hD l hl)
  have hev : ∀ᶠ k in Filter.atTop,
      |boxWilsonExpectationReal β Λ F - a k| ≤
        2 * (A.card : ℝ) * M_F * Real.exp (-m * (D : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (max Λ.Ls Λ.Lt)] with k hk
    exact nested_box_expectation_diff_le hN hβ hβ_dob
      (by dsimp [cubeBox]; omega) (by dsimp [cubeBox]; omega)
      A F M_F hMF hF_bdd hF_loc (hF_cont Λ) (hF_cont (cubeBox k)) D hD_depth
  have hlim_abs :
      Filter.Tendsto (fun k => |boxWilsonExpectationReal β Λ F - a k|) Filter.atTop
        (nhds |boxWilsonExpectationReal β Λ F - E_inf_real|) :=
    (tendsto_const_nhds.sub hlim).abs
  exact le_of_tendsto hlim_abs hev

/-! ## 9. Canonical Target Statement (`YM-W507`) & Master Proof -/

/-- **Gap `YM-W507` (`Stmt_DobrushinUniquenessAndExponentialMixing4D`)**:
    For every `N ≥ 2` and every `0 < β` with `18 * Real.tanh β < 1`
    (`0 < β < arctanh (1 / 18) ≈ 0.05561`), letting `m = Real.log (1 / (18 * Real.tanh β))`:
    (1) `0 < m`,
    (2) Uniform exponential clustering for ALL continuous bounded real local observables `F, G`
        separated by Euclidean time `d`, with `β`-uniform prefactor `|A| * M_F * M_G`, and
    (3) Exponential finite-volume Cauchy convergence of `boxWilsonExpectation` as `Λ ↑ ℤ⁴` to
        a unique infinite-volume Gibbs expectation `E_inf`, with boundary-depth decay
        `2 * |A| * M_F * Real.exp (-m * D)`. -/
def Stmt_DobrushinUniquenessAndExponentialMixing4D : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    ∀ (β : ℝ), 0 < β → 18 * Real.tanh β < 1 →
      let m : ℝ := Real.log (1 / (18 * Real.tanh β))
      0 < m ∧
      (∀ (Λ : SymmetricBox) (A B : Finset Link) (F G : GaugeConfig N → ℝ) (d : ℕ),
        (∀ U V, (∀ l ∈ A, U l = V l) → F U = F V) →
        (∀ U V, (∀ l ∈ B, U l = V l) → G U = G V) →
        Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) →
        Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)) →
        (∀ l₁ ∈ A, ∀ l₂ ∈ B, (d : ℤ) ≤ l₂.site 0 - l₁.site 0) →
        ∀ (M_F M_G : ℝ), 0 ≤ M_F → 0 ≤ M_G →
          (∀ U, |F U| ≤ M_F) → (∀ U, |G U| ≤ M_G) →
          ‖boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
              (fun U => (F U : ℂ)) (fun U => (G U : ℂ))‖ ≤
            (A.card : ℝ) * M_F * M_G * Real.exp (-m * (d : ℝ))) ∧
      (∀ (A : Finset Link) (F : GaugeConfig N → ℝ) (M_F : ℝ),
        0 ≤ M_F → (∀ U, |F U| ≤ M_F) →
        (∀ U V, (∀ l ∈ A, U l = V l) → F U = F V) →
        (∀ Λ : SymmetricBox, Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) →
        ∃ E_inf : ℂ, ∀ (Λ : SymmetricBox) (D : ℕ),
          (∀ l ∈ A, ∀ ν : Fin 4,
            let Lν : ℤ := if ν = 0 then Λ.Lt else Λ.Ls;
            -Lν + (D : ℤ) ≤ l.site ν ∧ l.site ν + unitStep l.dir ν ≤ Lν - (D : ℤ)) →
          ‖boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ (fun U => (F U : ℂ)) - E_inf‖ ≤
            2 * (A.card : ℝ) * M_F * Real.exp (-m * (D : ℝ)))

/-- Master proof of **Gap `YM-W507`**. -/
theorem dobrushin_uniqueness_and_exponential_mixing_4D :
    Stmt_DobrushinUniquenessAndExponentialMixing4D := by
  intro N hN β hβ hβ_dob
  have htanh_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have h18t_pos : 0 < 18 * Real.tanh β := by linarith
  have hm_pos : 0 < Real.log (1 / (18 * Real.tanh β)) :=
    Real.log_pos (by rw [one_lt_div h18t_pos]; exact hβ_dob)
  refine ⟨hm_pos, ?_, ?_⟩
  · intro Λ A B F G d hFloc hGloc hFcont hGcont hsep M_F M_G hMF hMG hFbdd hGbdd
    exact dobrushin_exponential_clustering_4D hN hβ hβ_dob Λ A B F G d
      hFloc hGloc hFcont hGcont hsep M_F M_G hMF hMG hFbdd hGbdd
  · intro A F M_F hMF hFbdd hFloc hFcont
    exact dobrushin_infinite_volume_gibbs_limit_4D hN hβ hβ_dob A F M_F hMF hFbdd hFloc hFcont

end YangMillsMassGap.Research.DobrushinUniqueness
