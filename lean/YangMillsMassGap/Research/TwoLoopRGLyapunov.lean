import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.ContinuumBridge
import YangMillsMassGap.Research.V2ContinuumTransfer
import YangMillsMassGap.Research.V2SlackBridge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# YangMillsMassGap.Research.TwoLoopRGLyapunov — Exact Two-Loop Discrete RG Lyapunov Invariant & V2 Handoff (`YM-W521`)

This module formalizes Target 4 of the Phase-1 Balaban UV RG analysis (`P09`): the exact
discrete two-loop renormalization-group Lyapunov invariant, uniform-in-`β₀` scale count
`K(β₀)`, and exact physical-scale handoff into `ContinuumYangMillsLimitV2`.

## Normalization Aligned with Sacred `Defs.lean`
In `YangMillsMassGap.Defs`:
- `betaCoeff0 N = 11 N / (24 π²) = 2 β₀^{std}(N)`,
- `twoLoopExponent = 51 / 121 = β₁^{std} / (2 (β₀^{std})²)`,
- `α(N) := 2 N betaCoeff0 N = 11 N² / (12 π²)`,
- `Δβ := α(N) log L` for coarsening factor `L > 1`.

Under coarsening by factor `L > 1`, the inverse squared bare coupling `g_k⁻² = β_k / (2 N)`
obeys `g_{k+1}⁻² = g_k⁻² - betaCoeff0(N) log L - 2 β₁^{std}(N) (log L) g_k² + r̃_k`, which in
terms of `β_k = 2 N / g_k²` is the discrete two-loop recursion:
`β_{k+1} = β_k - Δβ - (twoLoopExponent * α * Δβ) / β_k + ρ_k`, `|ρ_k| ≤ C₃ / β_k²`.

## Main Results
1. **One-Loop Discrete RG Trajectory & Scale Count (`oneLoop_discreteRG_bounds`)**:
   With cumulative remainder `∑_{k < K₁} |2 N r_k| ≤ R_err` and `K₁ = ⌊(β₀ - βStar) / Δβ⌋`,
   `β_{K₁} ∈ [βStar - R_err, βStar + Δβ + R_err]` and
   `L⁻¹ exp(-βStar / α) exp(β₀ / α) ≤ L^{K₁} ≤ exp(-βStar / α) exp(β₀ / α)`.
2. **Exact Two-Loop Discrete Lyapunov Invariant & Telescoping (`twoLoop_lyapunov_step_bound`,
   `twoLoop_discreteRG_scale_count`)**:
   For `Φ_N(β) := β / (2 N betaCoeff0 N) - twoLoopExponent * log β`, the `O(1/β_k)` terms cancel
   identically at every step above `βStar ≥ max(4 Δβ, 4 γ α, √(4 C₃ / Δβ))`:
   `|Φ_N(β_k) - Φ_N(β_{k+1}) - log L| ≤ C_step / β_k²`.
   Using the elementary telescoping bound `1 / β_k² ≤ (4 / (3 Δβ)) (1 / β_{k+1} - 1 / β_k)`,
   the cumulative error `∑_{k < K} 1 / β_k² ≤ 4 / (3 Δβ βStar)` is uniform in `β₀ ≥ βStar`.
   At the first scale `K(β₀)` entering `[βStar, βStar + 2 Δβ]` (`g_K² = Θ(1)`),
   `c₁ β₀^{-51/121} exp(β₀ / α) ≤ L^{K(β₀)} ≤ c₂ β₀^{-51/121} exp(β₀ / α)` uniformly in `β₀`.
3. **Exact V2 Continuum Handoff (`v2_coarsened_spacing_window`, `v2_twoLoop_trajectory_handoff`)**:
   Via `V2ContinuumTransfer.twoLoopDimensionalTransmutation_V2`, along every
   `T : ContinuumYangMillsLimitV2 N`, the coarsened spacing `T.spacing n * L^{K n}` stays trapped
   inside a fixed `O(1)` physical window `[a_min, a_max] ⊂ (0, ∞)` with `K n → ∞`, and any
   uniform `O(1)` IR mass-gap handoff `m_IR * (L^{K n})⁻¹ ≤ m n` transfers via
   `V2SlackBridge.physicalGapTransfer_V2_slack` to `HasMassGap T.Q.toQuantumTheory Δ`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap
open YangMillsMassGap.Programs.ContinuumBridge
open YangMillsMassGap.Research.V2ContinuumTransfer
open YangMillsMassGap.Research.V2SlackBridge
open Filter Topology

namespace YangMillsMassGap.Research.TwoLoopRGLyapunov

/-! ## Section 1: Canonical Definitions & Elementary Logarithmic Bounds -/

/-- Exact discrete two-loop RG Lyapunov invariant
    `Φ_N(β) = β / (2 N betaCoeff0 N) - (51 / 121) log β`. -/
def twoLoopLyapunov (N : ℕ) (β : ℝ) : ℝ :=
  β / (2 * (N : ℝ) * betaCoeff0 N) - twoLoopExponent * Real.log β

/-- Explicit per-step error constant `C_step` controlling
    `|Φ_N(β_k) - Φ_N(β_{k+1}) - log L| ≤ C_step / β_k²`. -/
def twoLoopStepConst (N : ℕ) (L C₃ βStar : ℝ) : ℝ :=
  let α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
  let Δβ : ℝ := α * Real.log L
  let γ : ℝ := twoLoopExponent
  C₃ / α + 2 * γ * (γ * α * Δβ + C₃ / βStar + 2 * Δβ ^ 2) + 8 * γ * Δβ ^ 2

/-- Positivity of the universal two-loop exponent `γ = 51 / 121`. -/
lemma twoLoopExponent_pos : (0 : ℝ) < twoLoopExponent := by
  unfold twoLoopExponent
  norm_num

/-- Positivity of the one-loop scaling step `Δβ = 2 N b₀(N) log L` for `N ≥ 2` and `L > 1`. -/
lemma deltaBeta_pos {N : ℕ} {L : ℝ} (hN : 2 ≤ N) (hL : 1 < L) :
    0 < 2 * (N : ℝ) * betaCoeff0 N * Real.log L :=
  mul_pos (rgExponent_pos hN) (Real.log_pos hL)

/-- Nonnegativity of the per-step Lyapunov error constant `twoLoopStepConst`. -/
lemma twoLoopStepConst_nonneg {N : ℕ} {L C₃ βStar : ℝ}
    (hN : 2 ≤ N) (hL : 1 < L) (hC₃ : 0 ≤ C₃) (hβStar : 0 < βStar) :
    0 ≤ twoLoopStepConst N L C₃ βStar := by
  unfold twoLoopStepConst
  have hα : 0 < 2 * (N : ℝ) * betaCoeff0 N := rgExponent_pos hN
  have hΔβ : 0 < 2 * (N : ℝ) * betaCoeff0 N * Real.log L := deltaBeta_pos hN hL
  have hγ : 0 < twoLoopExponent := twoLoopExponent_pos
  positivity

/-- Identity `exp(K * log L) = L ^ K` for `L > 0` and `K : ℕ`. -/
lemma exp_natMul_log {L : ℝ} (hL : 0 < L) (K : ℕ) :
    Real.exp ((K : ℝ) * Real.log L) = L ^ K := by
  rw [mul_comm, ← Real.rpow_def_of_pos hL (K : ℝ), Real.rpow_natCast]

/-- Exponential of the discrete two-loop Lyapunov invariant:
    `exp(Φ_N(β)) = β^{-51/121} exp(β / (2 N b₀(N)))` for `β > 0`. -/
lemma exp_twoLoopLyapunov {N : ℕ} {β : ℝ} (hβ : 0 < β) :
    Real.exp (twoLoopLyapunov N β) =
      β ^ (-twoLoopExponent) * Real.exp (β / (2 * (N : ℝ) * betaCoeff0 N)) := by
  unfold twoLoopLyapunov
  rw [sub_eq_add_neg, Real.exp_add, mul_comm, Real.rpow_def_of_pos hβ]
  congr 2
  ring

/-- Elementary upper bound `log (1 + x) ≤ x` for `x ≥ 0`. -/
lemma log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

/-- Elementary second-order lower bound `x - x² / 2 ≤ log (1 + x)` for `x ≥ 0`,
    proved via `monotoneOn_of_deriv_nonneg` on `f(t) = log (1 + t) - t + t² / 2`. -/
lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have hpos : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have hne : (1 : ℝ) + t ≠ 0 := ne_of_gt hpos
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := h1.log hne
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      convert h using 1
      norm_num
    have hcomb := (hlog.sub (hasDerivAt_id t)).add hsq
    convert hcomb using 1
    · ext s
      simp [f]
    · field_simp [hne]
      ring
  have hcont : ContinuousOn f (Set.Ici (0 : ℝ)) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici (0 : ℝ))) :=
    fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    have hmem : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
    rw [(hderiv t hmem).deriv]
    have hpos : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.mp hmem]
    positivity
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hcont hdiff hnonneg
  have hle : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp [f] at hle
  linarith

/-! ## Section 2: Part 1 — One-Loop Discrete RG Trajectory & Scale Count `K₁(β₀)` -/

/-- Exact telescoping identity along a one-loop discrete RG trajectory for `β_k = 2 N g_k⁻²`. -/
lemma oneLoop_beta_telescope {N : ℕ} {L β₀ : ℝ} {gInvSq r : ℕ → ℝ} {K₁ : ℕ}
    (hN : 2 ≤ N)
    (hinit : gInvSq 0 = β₀ / (2 * (N : ℝ)))
    (hrec : ∀ k < K₁, gInvSq (k + 1) = gInvSq k - betaCoeff0 N * Real.log L + r k) :
    ∀ j ≤ K₁,
      2 * (N : ℝ) * gInvSq j =
        β₀ - (j : ℝ) * (2 * (N : ℝ) * betaCoeff0 N * Real.log L) +
          ∑ k ∈ Finset.range j, 2 * (N : ℝ) * r k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hN
  have h2N_ne : (2 : ℝ) * (N : ℝ) ≠ 0 := by positivity
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, sub_zero, Finset.range_zero, Finset.sum_empty, add_zero,
      hinit]
    field_simp [h2N_ne]
  | succ j ih =>
    intro hj
    have hj_lt : j < K₁ := Nat.lt_of_succ_le hj
    have ihj := ih (Nat.le_of_lt hj_lt)
    rw [hrec j hj_lt, Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- **Part 1 (One-Loop Discrete RG Scale Count & Exponential Growth)**:
    With `K₁ = ⌊(β₀ - βStar) / Δβ⌋` and cumulative remainder `∑_{k < K₁} |2 N r_k| ≤ R_err`,
    the one-loop RG trajectory reaches `[βStar - R_err, βStar + Δβ + R_err]` and `L^{K₁}` scales as
    `Θ(exp(β₀ / (2 N b₀(N))))`. -/
theorem oneLoop_discreteRG_bounds
    (N : ℕ) (L β₀ βStar R_err : ℝ) (gInvSq r : ℕ → ℝ)
    (hN : 2 ≤ N) (hL : 1 < L) (_hβStar : 0 < βStar) (hβ₀ : βStar ≤ β₀) (_hR : 0 ≤ R_err)
    (hinit : gInvSq 0 = β₀ / (2 * (N : ℝ)))
    (hrec : ∀ k < Nat.floor ((β₀ - βStar) / (2 * (N : ℝ) * betaCoeff0 N * Real.log L)),
      gInvSq (k + 1) = gInvSq k - betaCoeff0 N * Real.log L + r k)
    (herr : ∑ k ∈ Finset.range (Nat.floor ((β₀ - βStar) / (2 * (N : ℝ) * betaCoeff0 N * Real.log L))),
      |2 * (N : ℝ) * r k| ≤ R_err) :
    let α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
    let Δβ : ℝ := α * Real.log L
    let K₁ : ℕ := Nat.floor ((β₀ - βStar) / Δβ)
    βStar - R_err ≤ 2 * (N : ℝ) * gInvSq K₁ ∧
    2 * (N : ℝ) * gInvSq K₁ ≤ βStar + Δβ + R_err ∧
    L⁻¹ * Real.exp (-βStar / α) * Real.exp (β₀ / α) ≤ L ^ K₁ ∧
    L ^ K₁ ≤ Real.exp (-βStar / α) * Real.exp (β₀ / α) := by
  dsimp only
  set α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
  set Δβ : ℝ := α * Real.log L
  set K₁ : ℕ := Nat.floor ((β₀ - βStar) / Δβ)
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  have hα : 0 < α := rgExponent_pos hN
  have hΔβ : 0 < Δβ := deltaBeta_pos hN hL
  have hratio_nonneg : 0 ≤ (β₀ - βStar) / Δβ := div_nonneg (sub_nonneg.mpr hβ₀) hΔβ.le
  have hfloor_le : (K₁ : ℝ) ≤ (β₀ - βStar) / Δβ := Nat.floor_le hratio_nonneg
  have hlt_floor : (β₀ - βStar) / Δβ < (K₁ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK_upper : (K₁ : ℝ) * Δβ ≤ β₀ - βStar := (le_div_iff₀ hΔβ).mp hfloor_le
  have hK_lower : β₀ - βStar < ((K₁ : ℝ) + 1) * Δβ := (div_lt_iff₀ hΔβ).mp hlt_floor
  have htele : 2 * (N : ℝ) * gInvSq K₁ =
      β₀ - (K₁ : ℝ) * Δβ + ∑ k ∈ Finset.range K₁, 2 * (N : ℝ) * r k :=
    oneLoop_beta_telescope hN hinit hrec K₁ le_rfl
  have habs_sum : |∑ k ∈ Finset.range K₁, 2 * (N : ℝ) * r k| ≤ R_err :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) herr
  have hsum_bounds := abs_le.mp habs_sum
  have hβ_low : βStar - R_err ≤ 2 * (N : ℝ) * gInvSq K₁ := by linarith
  have hβ_high : 2 * (N : ℝ) * gInvSq K₁ ≤ βStar + Δβ + R_err := by linarith
  have hKlog_upper : (K₁ : ℝ) * Real.log L ≤ -βStar / α + β₀ / α := by
    have hmul : (K₁ : ℝ) * Real.log L * α ≤ (-βStar / α + β₀ / α) * α := by
      have h1 : (K₁ : ℝ) * Real.log L * α = (K₁ : ℝ) * Δβ := by dsimp [Δβ]; ring
      have h2 : (-βStar / α + β₀ / α) * α = β₀ - βStar := by
        field_simp [ne_of_gt hα]
        ring
      rw [h1, h2]
      exact hK_upper
    exact le_of_mul_le_mul_right hmul hα
  have hKlog_lower : -Real.log L + -βStar / α + β₀ / α ≤ (K₁ : ℝ) * Real.log L := by
    have hmul : (-Real.log L + -βStar / α + β₀ / α) * α ≤ (K₁ : ℝ) * Real.log L * α := by
      have h1 : (K₁ : ℝ) * Real.log L * α = (K₁ : ℝ) * Δβ := by dsimp [Δβ]; ring
      have h2 : (-Real.log L + -βStar / α + β₀ / α) * α = β₀ - βStar - Δβ := by
        dsimp [Δβ]
        field_simp [ne_of_gt hα]
        ring
      rw [h1, h2]
      linarith
    exact le_of_mul_le_mul_right hmul hα
  have hpow_upper : L ^ K₁ ≤ Real.exp (-βStar / α) * Real.exp (β₀ / α) := by
    rw [← exp_natMul_log hLpos K₁, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hKlog_upper
  have hpow_lower : L⁻¹ * Real.exp (-βStar / α) * Real.exp (β₀ / α) ≤ L ^ K₁ := by
    rw [← exp_natMul_log hLpos K₁]
    have hinv : L⁻¹ = Real.exp (-Real.log L) := by
      rw [Real.exp_neg, Real.exp_log hLpos]
    rw [hinv, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hKlog_lower
  exact ⟨hβ_low, hβ_high, hpow_lower, hpow_upper⟩

/-! ## Section 3: Part 2 — Exact Two-Loop Discrete Lyapunov Invariant & Uniform Scale Count -/

/-- Unpacks the three lower bounds encoded in the threshold hypothesis
    `max (4 * Δβ) (max (4 * γ * α) (√(4 * C₃ / Δβ))) ≤ βStar`. -/
lemma threshold_unpack {N : ℕ} {L C₃ βStar : ℝ}
    (hN : 2 ≤ N) (hL : 1 < L) (hC₃ : 0 ≤ C₃)
    (hβStar : max (4 * (2 * (N : ℝ) * betaCoeff0 N * Real.log L))
      (max (4 * twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N))
        (Real.sqrt (4 * C₃ / (2 * (N : ℝ) * betaCoeff0 N * Real.log L)))) ≤ βStar) :
    let α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
    let Δβ : ℝ := α * Real.log L
    let γ : ℝ := twoLoopExponent
    0 < βStar ∧ 4 * Δβ ≤ βStar ∧ 4 * γ * α ≤ βStar ∧ C₃ / βStar ^ 2 ≤ Δβ / 4 := by
  dsimp only
  set α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
  set Δβ : ℝ := α * Real.log L
  set γ : ℝ := twoLoopExponent
  have hΔβ : 0 < Δβ := deltaBeta_pos hN hL
  have h1 : 4 * Δβ ≤ βStar := le_trans (le_max_left _ _) hβStar
  have hrest : max (4 * γ * α) (Real.sqrt (4 * C₃ / Δβ)) ≤ βStar :=
    le_trans (le_max_right _ _) hβStar
  have h2 : 4 * γ * α ≤ βStar := le_trans (le_max_left _ _) hrest
  have h3 : Real.sqrt (4 * C₃ / Δβ) ≤ βStar := le_trans (le_max_right _ _) hrest
  have hβ_pos : 0 < βStar := by linarith
  have hsq : 4 * C₃ / Δβ ≤ βStar ^ 2 := by
    have hnonneg : 0 ≤ 4 * C₃ / Δβ := by positivity
    have hmul := mul_le_mul h3 h3 (Real.sqrt_nonneg _) hβ_pos.le
    rw [← sq, ← sq, Real.sq_sqrt hnonneg] at hmul
    exact hmul
  have h4 : C₃ / βStar ^ 2 ≤ Δβ / 4 := by
    have hmul := (div_le_iff₀ hΔβ).mp hsq
    rw [div_le_div_iff₀ (by positivity : 0 < βStar ^ 2) (by norm_num : (0 : ℝ) < 4)]
    linarith
  exact ⟨hβ_pos, h1, h2, h4⟩

/-- **One-Step Two-Loop Step-Size & Telescoping Bounds**:
    Whenever `b ≥ βStar` obeys the two-loop recursion `b' = b - Δβ - (γ α Δβ) / b + ρ` with
    `|ρ| ≤ C₃ / b²`, the step `δ = b - b'` satisfies `(3/4) Δβ ≤ δ ≤ (3/2) Δβ`,
    `b / 2 ≤ b' < b`, and the 3-line telescoping bound `1 / b² ≤ (4 / (3 Δβ)) (1 / b' - 1 / b)`. -/
lemma twoLoop_step_bounds {N : ℕ} {L C₃ βStar b b' ρ : ℝ}
    (hN : 2 ≤ N) (hL : 1 < L) (hC₃ : 0 ≤ C₃)
    (hβStar : max (4 * (2 * (N : ℝ) * betaCoeff0 N * Real.log L))
      (max (4 * twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N))
        (Real.sqrt (4 * C₃ / (2 * (N : ℝ) * betaCoeff0 N * Real.log L)))) ≤ βStar)
    (hb : βStar ≤ b)
    (hrec : b' = b - (2 * (N : ℝ) * betaCoeff0 N * Real.log L) -
      (twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N) *
        (2 * (N : ℝ) * betaCoeff0 N * Real.log L)) / b + ρ)
    (hρ : |ρ| ≤ C₃ / b ^ 2) :
    let Δβ : ℝ := 2 * (N : ℝ) * betaCoeff0 N * Real.log L
    (3 / 4 : ℝ) * Δβ ≤ b - b' ∧
    b - b' ≤ (3 / 2 : ℝ) * Δβ ∧
    (1 / 2 : ℝ) * b ≤ b' ∧
    0 < b' ∧
    b' < b ∧
    1 / b ^ 2 ≤ (4 / (3 * Δβ)) * (1 / b' - 1 / b) := by
  dsimp only
  set α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
  set Δβ : ℝ := α * Real.log L
  set γ : ℝ := twoLoopExponent
  have hα : 0 < α := rgExponent_pos hN
  have hΔβ : 0 < Δβ := deltaBeta_pos hN hL
  have hγ : 0 < γ := twoLoopExponent_pos
  obtain ⟨hβ_pos, h4Δβ, h4γα, hC₃_bd⟩ := threshold_unpack hN hL hC₃ hβStar
  have hb_pos : 0 < b := lt_of_lt_of_le hβ_pos hb
  have hδ_eq : b - b' = Δβ + (γ * α * Δβ) / b - ρ := by linarith
  have htwo_pos : 0 < (γ * α * Δβ) / b := by positivity
  have htwo_le : (γ * α * Δβ) / b ≤ (1 / 4 : ℝ) * Δβ := by
    rw [div_le_iff₀ hb_pos]
    have hmul : 4 * γ * α * Δβ ≤ b * Δβ := by
      have h1 : 4 * γ * α ≤ b := le_trans h4γα hb
      exact mul_le_mul_of_nonneg_right h1 hΔβ.le
    linarith
  have hρ_le : |ρ| ≤ (1 / 4 : ℝ) * Δβ := by
    have hsq_le : βStar ^ 2 ≤ b ^ 2 := by nlinarith
    have hdiv : C₃ / b ^ 2 ≤ C₃ / βStar ^ 2 :=
      div_le_div_of_nonneg_left hC₃ (by positivity) hsq_le
    linarith
  have hρ_bd := abs_le.mp hρ_le
  have hδ_lo : (3 / 4 : ℝ) * Δβ ≤ b - b' := by linarith
  have hδ_hi : b - b' ≤ (3 / 2 : ℝ) * Δβ := by linarith
  have h4Δβ_b : 4 * Δβ ≤ b := le_trans h4Δβ hb
  have hb'_half : (1 / 2 : ℝ) * b ≤ b' := by linarith
  have hb'_pos : 0 < b' := by linarith
  have hb'_lt : b' < b := by linarith
  have htele : 1 / b ^ 2 ≤ (4 / (3 * Δβ)) * (1 / b' - 1 / b) := by
    have hdiff_eq : 1 / b' - 1 / b = (b - b') / (b * b') := by
      field_simp [ne_of_gt hb_pos, ne_of_gt hb'_pos]
    rw [hdiff_eq]
    have hprod_le : b * b' ≤ b ^ 2 := by nlinarith
    have hinv_le : 1 / b ^ 2 ≤ 1 / (b * b') :=
      one_div_le_one_div_of_le (mul_pos hb_pos hb'_pos) hprod_le
    have hstep1 : (3 * Δβ / 4) * (1 / b ^ 2) ≤ (b - b') / (b * b') := by
      calc
        (3 * Δβ / 4) * (1 / b ^ 2)
            ≤ (3 * Δβ / 4) * (1 / (b * b')) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ ≤ (b - b') * (1 / (b * b')) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (b - b') / (b * b') := by ring
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ 4 / (3 * Δβ))
    have hcancel : (4 / (3 * Δβ)) * ((3 * Δβ / 4) * (1 / b ^ 2)) = 1 / b ^ 2 := by
      field_simp [ne_of_gt hΔβ]
    linarith
  exact ⟨hδ_lo, hδ_hi, hb'_half, hb'_pos, hb'_lt, htele⟩

/-- **Exact One-Step Discrete Two-Loop Lyapunov Invariance**:
    Along the discrete two-loop RG recursion above `βStar`, the `O(1/β)` terms in
    `Φ_N(b) - Φ_N(b') - log L` cancel identically, leaving an `O(1/b²)` step error
    `|Φ_N(b) - Φ_N(b') - log L| ≤ twoLoopStepConst N L C₃ βStar / b²`. -/
theorem twoLoop_lyapunov_step_bound {N : ℕ} {L C₃ βStar b b' ρ : ℝ}
    (hN : 2 ≤ N) (hL : 1 < L) (hC₃ : 0 ≤ C₃)
    (hβStar : max (4 * (2 * (N : ℝ) * betaCoeff0 N * Real.log L))
      (max (4 * twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N))
        (Real.sqrt (4 * C₃ / (2 * (N : ℝ) * betaCoeff0 N * Real.log L)))) ≤ βStar)
    (hb : βStar ≤ b)
    (hrec : b' = b - (2 * (N : ℝ) * betaCoeff0 N * Real.log L) -
      (twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N) *
        (2 * (N : ℝ) * betaCoeff0 N * Real.log L)) / b + ρ)
    (hρ : |ρ| ≤ C₃ / b ^ 2) :
    |twoLoopLyapunov N b - twoLoopLyapunov N b' - Real.log L| ≤
      twoLoopStepConst N L C₃ βStar / b ^ 2 := by
  set α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
  set Δβ : ℝ := α * Real.log L
  set γ : ℝ := twoLoopExponent
  have hα : 0 < α := rgExponent_pos hN
  have hΔβ : 0 < Δβ := deltaBeta_pos hN hL
  have hγ : 0 < γ := twoLoopExponent_pos
  obtain ⟨hβ_pos, _, _, _⟩ := threshold_unpack hN hL hC₃ hβStar
  have hb_pos : 0 < b := lt_of_lt_of_le hβ_pos hb
  obtain ⟨hδ_lo, hδ_hi, hb'_half, hb'_pos, _, _⟩ :=
    twoLoop_step_bounds hN hL hC₃ hβStar hb hrec hρ
  change (3 / 4 : ℝ) * Δβ ≤ b - b' at hδ_lo
  change b - b' ≤ (3 / 2 : ℝ) * Δβ at hδ_hi
  set δ : ℝ := b - b'
  have hδ_pos : 0 < δ := by linarith only [hδ_lo, hΔβ]
  set x : ℝ := δ / b'
  have hx_nonneg : 0 ≤ x := by positivity
  have hlog_eq : Real.log b - Real.log b' = Real.log (1 + x) := by
    rw [← Real.log_div (ne_of_gt hb_pos) (ne_of_gt hb'_pos)]
    congr 1
    dsimp [x, δ]
    field_simp [ne_of_gt hb'_pos]
    ring
  have hδ_formula : δ = Δβ + (γ * α * Δβ) / b - ρ := by
    dsimp [δ, α, Δβ, γ]
    linarith
  have hdecomp :
      twoLoopLyapunov N b - twoLoopLyapunov N b' - Real.log L =
        (-ρ / α) +
        (γ * (-(γ * α * Δβ) / (b * b'))) +
        (γ * (ρ / b')) +
        (γ * (-(Δβ * δ) / (b * b'))) +
        (γ * (x - Real.log (1 + x))) := by
    unfold twoLoopLyapunov
    change (b / α - γ * Real.log b) - (b' / α - γ * Real.log b') - Real.log L = _
    have hlin : (b / α - γ * Real.log b) - (b' / α - γ * Real.log b') - Real.log L =
        (δ - Δβ) / α - γ * Real.log (1 + x) := by
      have hL_eq : Real.log L = Δβ / α := by
        dsimp [Δβ]
        field_simp [ne_of_gt hα]
      rw [hL_eq]
      have hsub : b / α - b' / α - Δβ / α = (δ - Δβ) / α := by
        dsimp [δ]; ring
      calc
        (b / α - γ * Real.log b) - (b' / α - γ * Real.log b') - Δβ / α
            = (b / α - b' / α - Δβ / α) - γ * (Real.log b - Real.log b') := by ring
        _ = (δ - Δβ) / α - γ * Real.log (1 + x) := by rw [hsub, hlog_eq]
    rw [hlin]
    have halg : (δ - Δβ) / α - γ * x =
        (-ρ / α) +
        (γ * (-(γ * α * Δβ) / (b * b'))) +
        (γ * (ρ / b')) +
        (γ * (-(Δβ * δ) / (b * b'))) := by
      have hb'_eq : b' = b - δ := by dsimp [δ]; ring
      have h1 : (δ - Δβ) / α = (γ * Δβ) / b - ρ / α := by
        rw [hδ_formula]
        field_simp [ne_of_gt hα, ne_of_gt hb_pos]
        ring
      rw [h1]
      dsimp [x]
      have h2 : Δβ / b - δ / b' =
          -(γ * α * Δβ) / (b * b') + ρ / b' - (Δβ * δ) / (b * b') := by
        have hstep_sub : Δβ - δ = -(γ * α * Δβ) / b + ρ := by
          rw [hδ_formula]
          ring
        have hnum : Δβ * b' - δ * b = -(γ * α * Δβ) + ρ * b - Δβ * δ := by
          calc
            Δβ * b' - δ * b = Δβ * (b - δ) - δ * b := by rw [hb'_eq]
            _ = b * (Δβ - δ) - Δβ * δ := by ring
            _ = b * (-(γ * α * Δβ) / b + ρ) - Δβ * δ := by rw [hstep_sub]
            _ = -(γ * α * Δβ) + ρ * b - Δβ * δ := by
              field_simp [ne_of_gt hb_pos]
        field_simp [ne_of_gt hb_pos, ne_of_gt hb'_pos]
        linarith only [hnum]
      calc
        γ * Δβ / b - ρ / α - γ * (δ / b')
            = -ρ / α + γ * (Δβ / b - δ / b') := by ring
        _ = -ρ / α + γ * (-(γ * α * Δβ) / (b * b') + ρ / b' - (Δβ * δ) / (b * b')) := by rw [h2]
        _ = (-ρ / α) + (γ * (-(γ * α * Δβ) / (b * b'))) + (γ * (ρ / b')) +
              (γ * (-(Δβ * δ) / (b * b'))) := by ring
    linarith only [halg]
  have hprod_ge : b ^ 2 / 2 ≤ b * b' := by
    calc
      b ^ 2 / 2 = b * ((1 / 2 : ℝ) * b) := by ring
      _ ≤ b * b' := mul_le_mul_of_nonneg_left hb'_half hb_pos.le
  have hinv_prod : 1 / (b * b') ≤ 2 / b ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hb_pos hb'_pos) (by positivity : 0 < b ^ 2)]
    linarith only [hprod_ge]
  have hterm1 : |-ρ / α| ≤ (C₃ / α) / b ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos hα]
    have h1 := div_le_div_of_nonneg_right hρ hα.le
    calc
      |ρ| / α ≤ (C₃ / b ^ 2) / α := h1
      _ = (C₃ / α) / b ^ 2 := by ring
  have hterm2 : |γ * (-(γ * α * Δβ) / (b * b'))| ≤ (2 * γ * (γ * α * Δβ)) / b ^ 2 := by
    have hneg_abs : |γ * (-(γ * α * Δβ) / (b * b'))| =
        γ * (γ * α * Δβ) * (1 / (b * b')) := by
      have heq : γ * (-(γ * α * Δβ) / (b * b')) = -(γ * (γ * α * Δβ) * (1 / (b * b'))) := by ring
      rw [heq, abs_neg, abs_of_pos (by positivity)]
    rw [hneg_abs]
    calc
      γ * (γ * α * Δβ) * (1 / (b * b'))
          ≤ γ * (γ * α * Δβ) * (2 / b ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_prod (by positivity)
      _ = (2 * γ * (γ * α * Δβ)) / b ^ 2 := by ring
  have hterm3 : |γ * (ρ / b')| ≤ (2 * γ * (C₃ / βStar)) / b ^ 2 := by
    rw [abs_mul, abs_of_pos hγ, abs_div, abs_of_pos hb'_pos]
    have hb'_ge_halfβ : βStar / 2 ≤ b' := by linarith only [hb, hb'_half]
    have hinv_b' : 1 / b' ≤ 2 / βStar := by
      rw [div_le_div_iff₀ hb'_pos hβ_pos]
      linarith only [hb'_ge_halfβ]
    calc
      γ * (|ρ| / b') = γ * |ρ| * (1 / b') := by ring
      _ ≤ γ * (C₃ / b ^ 2) * (2 / βStar) := by
        have h1 : γ * |ρ| ≤ γ * (C₃ / b ^ 2) := mul_le_mul_of_nonneg_left hρ hγ.le
        exact mul_le_mul h1 hinv_b' (by positivity) (by positivity)
      _ = (2 * γ * (C₃ / βStar)) / b ^ 2 := by ring
  have hterm4 : |γ * (-(Δβ * δ) / (b * b'))| ≤ (4 * γ * Δβ ^ 2) / b ^ 2 := by
    have heq : |γ * (-(Δβ * δ) / (b * b'))| = γ * (Δβ * δ) * (1 / (b * b')) := by
      have h0 : γ * (-(Δβ * δ) / (b * b')) = -(γ * (Δβ * δ) * (1 / (b * b'))) := by ring
      rw [h0, abs_neg, abs_of_pos (by positivity)]
    rw [heq]
    have hnum_le : γ * (Δβ * δ) ≤ γ * (Δβ * ((3 / 2 : ℝ) * Δβ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_hi hΔβ.le) hγ.le
    calc
      γ * (Δβ * δ) * (1 / (b * b'))
          ≤ γ * (Δβ * ((3 / 2 : ℝ) * Δβ)) * (2 / b ^ 2) :=
        mul_le_mul hnum_le hinv_prod (by positivity) (by positivity)
      _ = (3 * γ * Δβ ^ 2) / b ^ 2 := by ring
      _ ≤ (4 * γ * Δβ ^ 2) / b ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hpos_g : 0 ≤ γ * Δβ ^ 2 := by positivity
        linarith only [hpos_g]
  have hterm5 : |γ * (x - Real.log (1 + x))| ≤ (8 * γ * Δβ ^ 2) / b ^ 2 := by
    have hdiff_nonneg : 0 ≤ x - Real.log (1 + x) := by linarith only [log_one_add_le_self hx_nonneg]
    have hdiff_le : x - Real.log (1 + x) ≤ x ^ 2 / 2 := by
      linarith only [sub_sq_div_two_le_log_one_add hx_nonneg]
    rw [abs_of_nonneg (mul_nonneg hγ.le hdiff_nonneg)]
    have hx_le : x ≤ 3 * Δβ / b := by
      dsimp [x]
      rw [div_le_div_iff₀ hb'_pos hb_pos]
      calc
        δ * b ≤ ((3 / 2 : ℝ) * Δβ) * b := mul_le_mul_of_nonneg_right hδ_hi hb_pos.le
        _ = (3 * Δβ) * ((1 / 2 : ℝ) * b) := by ring
        _ ≤ (3 * Δβ) * b' := mul_le_mul_of_nonneg_left hb'_half (by positivity)
    have hx_sq : x ^ 2 ≤ (3 * Δβ / b) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hx_le hx_le hx_nonneg (by positivity)
    calc
      γ * (x - Real.log (1 + x))
          ≤ γ * (x ^ 2 / 2) := mul_le_mul_of_nonneg_left hdiff_le hγ.le
      _ ≤ γ * ((3 * Δβ / b) ^ 2 / 2) := by
        apply mul_le_mul_of_nonneg_left _ hγ.le
        linarith only [hx_sq]
      _ = ((9 / 2 : ℝ) * γ * Δβ ^ 2) / b ^ 2 := by ring
      _ ≤ (8 * γ * Δβ ^ 2) / b ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hpos_g : 0 ≤ γ * Δβ ^ 2 := by positivity
        linarith only [hpos_g]
  rw [hdecomp]
  have htri :
      |(-ρ / α) + (γ * (-(γ * α * Δβ) / (b * b'))) + (γ * (ρ / b')) +
        (γ * (-(Δβ * δ) / (b * b'))) + (γ * (x - Real.log (1 + x)))| ≤
      |-ρ / α| + |γ * (-(γ * α * Δβ) / (b * b'))| + |γ * (ρ / b')| +
        |γ * (-(Δβ * δ) / (b * b'))| + |γ * (x - Real.log (1 + x))| := by
    calc
      |(-ρ / α) + (γ * (-(γ * α * Δβ) / (b * b'))) + (γ * (ρ / b')) +
          (γ * (-(Δβ * δ) / (b * b'))) + (γ * (x - Real.log (1 + x)))|
          ≤ |(-ρ / α) + (γ * (-(γ * α * Δβ) / (b * b'))) + (γ * (ρ / b')) +
              (γ * (-(Δβ * δ) / (b * b')))| + |γ * (x - Real.log (1 + x))| := abs_add_le _ _
      _ ≤ (|(-ρ / α) + (γ * (-(γ * α * Δβ) / (b * b'))) + (γ * (ρ / b'))| +
              |γ * (-(Δβ * δ) / (b * b'))|) + |γ * (x - Real.log (1 + x))| := by
        gcongr; exact abs_add_le _ _
      _ ≤ ((|(-ρ / α) + (γ * (-(γ * α * Δβ) / (b * b')))| + |γ * (ρ / b')|) +
              |γ * (-(Δβ * δ) / (b * b'))|) + |γ * (x - Real.log (1 + x))| := by
        gcongr; exact abs_add_le _ _
      _ ≤ (((|-ρ / α| + |γ * (-(γ * α * Δβ) / (b * b'))|) + |γ * (ρ / b')|) +
              |γ * (-(Δβ * δ) / (b * b'))|) + |γ * (x - Real.log (1 + x))| := by
        gcongr; exact abs_add_le _ _
  have hsum_eq :
      (C₃ / α) / b ^ 2 + (2 * γ * (γ * α * Δβ)) / b ^ 2 + (2 * γ * (C₃ / βStar)) / b ^ 2 +
        (4 * γ * Δβ ^ 2) / b ^ 2 + (8 * γ * Δβ ^ 2) / b ^ 2 =
      twoLoopStepConst N L C₃ βStar / b ^ 2 := by
    unfold twoLoopStepConst
    dsimp only
    dsimp only [α, Δβ, γ]
    ring
  linarith only [htri, hterm1, hterm2, hterm3, hterm4, hterm5, hsum_eq]

/-- **Elementary 3-Line Telescoping Bound for `∑_{k < K} 1 / β_k²`**:
    Uniform in `K` and `β₀`, bounded above by `4 / (3 Δβ βStar)`. -/
lemma twoLoop_inv_sq_sum_bound {β_seq : ℕ → ℝ} {K : ℕ} {Δβ βStar : ℝ}
    (hΔβ : 0 < Δβ) (hβStar : 0 < βStar) (hβ₀ : 0 < β_seq 0) (hβK : βStar ≤ β_seq K)
    (hstep : ∀ k < K, 1 / (β_seq k) ^ 2 ≤ (4 / (3 * Δβ)) * (1 / β_seq (k + 1) - 1 / β_seq k)) :
    ∑ k ∈ Finset.range K, 1 / (β_seq k) ^ 2 ≤ 4 / (3 * Δβ * βStar) := by
  have hinv_le : 1 / β_seq K - 1 / β_seq 0 ≤ 1 / βStar := by
    have h1 : 1 / β_seq K ≤ 1 / βStar := one_div_le_one_div_of_le hβStar hβK
    have h2 : 0 < 1 / β_seq 0 := one_div_pos.mpr hβ₀
    linarith
  calc
    ∑ k ∈ Finset.range K, 1 / (β_seq k) ^ 2
        ≤ ∑ k ∈ Finset.range K, (4 / (3 * Δβ)) * (1 / β_seq (k + 1) - 1 / β_seq k) :=
      Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
    _ = (4 / (3 * Δβ)) * ∑ k ∈ Finset.range K, (1 / β_seq (k + 1) - 1 / β_seq k) := by
      rw [← Finset.mul_sum]
    _ = (4 / (3 * Δβ)) * (1 / β_seq K - 1 / β_seq 0) := by
      rw [Finset.sum_range_sub (fun k => 1 / β_seq k) K]
    _ ≤ (4 / (3 * Δβ)) * (1 / βStar) :=
      mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 4 / (3 * Δβ * βStar) := by ring

/-- **Existence of First Stopping Scale `K` Entering `[βStar, βStar + 2 Δβ]`**:
    Since each step above `βStar` decreases `β_k` by at least `(3/4) Δβ` and at most `(3/2) Δβ`,
    the trajectory strictly enters `[βStar, βStar + 2 Δβ]` without overshooting `βStar`. -/
lemma twoLoop_stopping_time_exists {N : ℕ} {L C₃ βStar : ℝ} {β_seq ρ : ℕ → ℝ}
    (hN : 2 ≤ N) (hL : 1 < L) (hC₃ : 0 ≤ C₃)
    (hβStar : max (4 * (2 * (N : ℝ) * betaCoeff0 N * Real.log L))
      (max (4 * twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N))
        (Real.sqrt (4 * C₃ / (2 * (N : ℝ) * betaCoeff0 N * Real.log L)))) ≤ βStar)
    (hβ₀ : βStar ≤ β_seq 0)
    (hrec : ∀ k, βStar ≤ β_seq k →
      β_seq (k + 1) = β_seq k - (2 * (N : ℝ) * betaCoeff0 N * Real.log L) -
        (twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N) *
          (2 * (N : ℝ) * betaCoeff0 N * Real.log L)) / β_seq k + ρ k ∧
      |ρ k| ≤ C₃ / (β_seq k) ^ 2) :
    let Δβ : ℝ := 2 * (N : ℝ) * betaCoeff0 N * Real.log L
    ∃ K : ℕ,
      (∀ k < K, βStar + 2 * Δβ < β_seq k) ∧
      βStar ≤ β_seq K ∧ β_seq K ≤ βStar + 2 * Δβ := by
  classical
  dsimp only
  set Δβ : ℝ := 2 * (N : ℝ) * betaCoeff0 N * Real.log L
  have hΔβ : 0 < Δβ := deltaBeta_pos hN hL
  have h_ex : ∃ k : ℕ, β_seq k ≤ βStar + 2 * Δβ := by
    by_contra hall
    push Not at hall
    have hdrop : ∀ k : ℕ, β_seq k ≤ β_seq 0 - (k : ℝ) * ((3 / 4 : ℝ) * Δβ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_ge : βStar ≤ β_seq k := by linarith [hall k]
        obtain ⟨hrec_k, hρ_k⟩ := hrec k hk_ge
        obtain ⟨hδ_lo, _, _, _, _, _⟩ := twoLoop_step_bounds hN hL hC₃ hβStar hk_ge hrec_k hρ_k
        change (3 / 4 : ℝ) * Δβ ≤ β_seq k - β_seq (k + 1) at hδ_lo
        rw [Nat.cast_succ]
        linarith
    let step : ℝ := (3 / 4 : ℝ) * Δβ
    have hstep_pos : 0 < step := by positivity
    let k₀ : ℕ := Nat.floor ((β_seq 0 - βStar) / step) + 1
    have hk₀_gt : (β_seq 0 - βStar) / step < (k₀ : ℝ) := by
      dsimp [k₀]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hk₀_mul : β_seq 0 - βStar < (k₀ : ℝ) * step := (div_lt_iff₀ hstep_pos).mp hk₀_gt
    have hcontra := hdrop k₀
    have hall_k₀ := hall k₀
    dsimp [step] at hk₀_mul
    linarith
  let K : ℕ := Nat.find h_ex
  have hK_le : β_seq K ≤ βStar + 2 * Δβ := Nat.find_spec h_ex
  have hK_min : ∀ k < K, βStar + 2 * Δβ < β_seq k :=
    fun k hk => lt_of_not_ge (Nat.find_min h_ex hk)
  have hK_ge : βStar ≤ β_seq K := by
    cases hK : K with
    | zero =>
      exact hβ₀
    | succ k =>
      have hk_lt : k < K := by omega
      have hk_gt : βStar + 2 * Δβ < β_seq k := hK_min k hk_lt
      have hk_ge : βStar ≤ β_seq k := by linarith
      obtain ⟨hrec_k, hρ_k⟩ := hrec k hk_ge
      obtain ⟨_, hδ_hi, _, _, _, _⟩ := twoLoop_step_bounds hN hL hC₃ hβStar hk_ge hrec_k hρ_k
      change β_seq k - β_seq (k + 1) ≤ (3 / 2 : ℝ) * Δβ at hδ_hi
      linarith
  exact ⟨K, hK_min, hK_ge, hK_le⟩

/-- **Global Uniform-in-`β₀` Lyapunov Drift Bound**:
    Summing the per-step bound across all `K` steps up to the stopping time gives
    `|Φ_N(β_0) - Φ_N(β_K) - K log L| ≤ C_step * (4 / (3 Δβ βStar))`, uniformly in `β_0`. -/
theorem twoLoop_lyapunov_global_bound {N : ℕ} {L C₃ βStar : ℝ} {β_seq ρ : ℕ → ℝ} {K : ℕ}
    (hN : 2 ≤ N) (hL : 1 < L) (hC₃ : 0 ≤ C₃)
    (hβStar : max (4 * (2 * (N : ℝ) * betaCoeff0 N * Real.log L))
      (max (4 * twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N))
        (Real.sqrt (4 * C₃ / (2 * (N : ℝ) * betaCoeff0 N * Real.log L)))) ≤ βStar)
    (hβ₀ : βStar ≤ β_seq 0)
    (hrec : ∀ k, βStar ≤ β_seq k →
      β_seq (k + 1) = β_seq k - (2 * (N : ℝ) * betaCoeff0 N * Real.log L) -
        (twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N) *
          (2 * (N : ℝ) * betaCoeff0 N * Real.log L)) / β_seq k + ρ k ∧
      |ρ k| ≤ C₃ / (β_seq k) ^ 2)
    (hK_above : ∀ k < K, βStar ≤ β_seq k)
    (hK_ge : βStar ≤ β_seq K) :
    let Δβ : ℝ := 2 * (N : ℝ) * betaCoeff0 N * Real.log L
    |twoLoopLyapunov N (β_seq 0) - twoLoopLyapunov N (β_seq K) - (K : ℝ) * Real.log L| ≤
      twoLoopStepConst N L C₃ βStar * (4 / (3 * Δβ * βStar)) := by
  dsimp only
  set Δβ : ℝ := 2 * (N : ℝ) * betaCoeff0 N * Real.log L
  have hΔβ : 0 < Δβ := deltaBeta_pos hN hL
  obtain ⟨hβ_pos, _, _, _⟩ := threshold_unpack hN hL hC₃ hβStar
  have hCstep_nonneg : 0 ≤ twoLoopStepConst N L C₃ βStar :=
    twoLoopStepConst_nonneg hN hL hC₃ hβ_pos
  have htele_phi :
      twoLoopLyapunov N (β_seq 0) - twoLoopLyapunov N (β_seq K) - (K : ℝ) * Real.log L =
        ∑ k ∈ Finset.range K,
          (twoLoopLyapunov N (β_seq k) - twoLoopLyapunov N (β_seq (k + 1)) - Real.log L) := by
    rw [Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun k => twoLoopLyapunov N (β_seq k)) K,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [htele_phi]
  have hinv_sum : ∑ k ∈ Finset.range K, 1 / (β_seq k) ^ 2 ≤ 4 / (3 * Δβ * βStar) := by
    apply twoLoop_inv_sq_sum_bound hΔβ hβ_pos (lt_of_lt_of_le hβ_pos hβ₀) hK_ge
    intro k hk
    have hk_ge := hK_above k hk
    obtain ⟨hrec_k, hρ_k⟩ := hrec k hk_ge
    exact (twoLoop_step_bounds hN hL hC₃ hβStar hk_ge hrec_k hρ_k).2.2.2.2.2
  calc
    |∑ k ∈ Finset.range K,
        (twoLoopLyapunov N (β_seq k) - twoLoopLyapunov N (β_seq (k + 1)) - Real.log L)|
        ≤ ∑ k ∈ Finset.range K,
            |twoLoopLyapunov N (β_seq k) - twoLoopLyapunov N (β_seq (k + 1)) - Real.log L| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range K, twoLoopStepConst N L C₃ βStar / (β_seq k) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hk_ge := hK_above k (Finset.mem_range.mp hk)
      obtain ⟨hrec_k, hρ_k⟩ := hrec k hk_ge
      exact twoLoop_lyapunov_step_bound hN hL hC₃ hβStar hk_ge hrec_k hρ_k
    _ = twoLoopStepConst N L C₃ βStar * ∑ k ∈ Finset.range K, 1 / (β_seq k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ ≤ twoLoopStepConst N L C₃ βStar * (4 / (3 * Δβ * βStar)) :=
      mul_le_mul_of_nonneg_left hinv_sum hCstep_nonneg

/-- **Part 2 (Uniform-in-`β₀` Two-Loop Scale Count `K(β₀)` & Exact Scaling)**:
    There exist explicit constants `0 < c₁, c₂` depending ONLY on `(N, L, C₃, βStar)` such that
    every two-loop discrete RG trajectory starting at `β_seq 0 ≥ βStar` hits `[βStar, βStar + 2 Δβ]`
    at a scale `K` obeying the exact two-sided two-loop scaling
    `c₁ β₀^{-51/121} exp(β₀ / (2 N b₀(N))) ≤ L^K ≤ c₂ β₀^{-51/121} exp(β₀ / (2 N b₀(N)))`. -/
theorem twoLoop_discreteRG_scale_count
    (N : ℕ) (L C₃ βStar : ℝ)
    (hN : 2 ≤ N) (hL : 1 < L) (hC₃ : 0 ≤ C₃)
    (hβStar : max (4 * (2 * (N : ℝ) * betaCoeff0 N * Real.log L))
      (max (4 * twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N))
        (Real.sqrt (4 * C₃ / (2 * (N : ℝ) * betaCoeff0 N * Real.log L)))) ≤ βStar) :
    let α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
    let Δβ : ℝ := α * Real.log L
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (β_seq ρ : ℕ → ℝ),
        βStar ≤ β_seq 0 →
        (∀ k, βStar ≤ β_seq k →
          β_seq (k + 1) = β_seq k - Δβ - (twoLoopExponent * α * Δβ) / β_seq k + ρ k ∧
          |ρ k| ≤ C₃ / (β_seq k) ^ 2) →
        ∃ K : ℕ,
          βStar ≤ β_seq K ∧ β_seq K ≤ βStar + 2 * Δβ ∧
          |twoLoopLyapunov N (β_seq 0) - twoLoopLyapunov N (β_seq K) - (K : ℝ) * Real.log L| ≤
            twoLoopStepConst N L C₃ βStar * (4 / (3 * Δβ * βStar)) ∧
          c₁ * (β_seq 0) ^ (-twoLoopExponent) * Real.exp (β_seq 0 / α) ≤ L ^ K ∧
          L ^ K ≤ c₂ * (β_seq 0) ^ (-twoLoopExponent) * Real.exp (β_seq 0 / α) := by
  dsimp only
  set α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
  set Δβ : ℝ := α * Real.log L
  set γ : ℝ := twoLoopExponent
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  have hα : 0 < α := rgExponent_pos hN
  have hΔβ : 0 < Δβ := deltaBeta_pos hN hL
  have hγ : 0 < γ := twoLoopExponent_pos
  obtain ⟨hβ_pos, _, _, _⟩ := threshold_unpack hN hL hC₃ hβStar
  set C_tot : ℝ := twoLoopStepConst N L C₃ βStar * (4 / (3 * Δβ * βStar))
  set Φ_hi : ℝ := (βStar + 2 * Δβ) / α - γ * Real.log βStar
  set Φ_lo : ℝ := βStar / α - γ * Real.log (βStar + 2 * Δβ)
  refine ⟨Real.exp (-(Φ_hi + C_tot)), Real.exp (C_tot - Φ_lo),
    Real.exp_pos _, Real.exp_pos _, ?_⟩
  intro β_seq ρ hβ₀ hrec
  obtain ⟨K, hK_min, hK_ge, hK_le⟩ :=
    twoLoop_stopping_time_exists hN hL hC₃ hβStar hβ₀ hrec
  have hK_above : ∀ k < K, βStar ≤ β_seq k := fun k hk => by
    have := hK_min k hk
    linarith
  have hglobal :
      |twoLoopLyapunov N (β_seq 0) - twoLoopLyapunov N (β_seq K) - (K : ℝ) * Real.log L| ≤ C_tot :=
    twoLoop_lyapunov_global_bound hN hL hC₃ hβStar hβ₀ hrec hK_above hK_ge
  have hglob_bd := abs_le.mp hglobal
  have hβK_pos : 0 < β_seq K := lt_of_lt_of_le hβ_pos hK_ge
  have hβ₀_pos : 0 < β_seq 0 := lt_of_lt_of_le hβ_pos hβ₀
  have hlogK_lo : Real.log βStar ≤ Real.log (β_seq K) := Real.log_le_log hβ_pos hK_ge
  have hlogK_hi : Real.log (β_seq K) ≤ Real.log (βStar + 2 * Δβ) := Real.log_le_log hβK_pos hK_le
  have hΦK_hi : twoLoopLyapunov N (β_seq K) ≤ Φ_hi := by
    unfold twoLoopLyapunov
    change β_seq K / α - γ * Real.log (β_seq K) ≤ (βStar + 2 * Δβ) / α - γ * Real.log βStar
    have h1 : β_seq K / α ≤ (βStar + 2 * Δβ) / α := div_le_div_of_nonneg_right hK_le hα.le
    have h2 : γ * Real.log βStar ≤ γ * Real.log (β_seq K) := mul_le_mul_of_nonneg_left hlogK_lo hγ.le
    linarith
  have hΦK_lo : Φ_lo ≤ twoLoopLyapunov N (β_seq K) := by
    unfold twoLoopLyapunov
    change βStar / α - γ * Real.log (βStar + 2 * Δβ) ≤ β_seq K / α - γ * Real.log (β_seq K)
    have h1 : βStar / α ≤ β_seq K / α := div_le_div_of_nonneg_right hK_ge hα.le
    have h2 : γ * Real.log (β_seq K) ≤ γ * Real.log (βStar + 2 * Δβ) :=
      mul_le_mul_of_nonneg_left hlogK_hi hγ.le
    linarith
  have hKlog_lo : -(Φ_hi + C_tot) + twoLoopLyapunov N (β_seq 0) ≤ (K : ℝ) * Real.log L := by
    linarith
  have hKlog_hi : (K : ℝ) * Real.log L ≤ (C_tot - Φ_lo) + twoLoopLyapunov N (β_seq 0) := by
    linarith
  have hpow_lo :
      Real.exp (-(Φ_hi + C_tot)) * (β_seq 0) ^ (-γ) * Real.exp (β_seq 0 / α) ≤ L ^ K := by
    rw [← exp_natMul_log hLpos K]
    have hexp := Real.exp_le_exp.mpr hKlog_lo
    rw [Real.exp_add, exp_twoLoopLyapunov hβ₀_pos, ← mul_assoc] at hexp
    exact hexp
  have hpow_hi :
      L ^ K ≤ Real.exp (C_tot - Φ_lo) * (β_seq 0) ^ (-γ) * Real.exp (β_seq 0 / α) := by
    rw [← exp_natMul_log hLpos K]
    have hexp := Real.exp_le_exp.mpr hKlog_hi
    rw [Real.exp_add, exp_twoLoopLyapunov hβ₀_pos, ← mul_assoc] at hexp
    exact hexp
  exact ⟨K, hK_ge, hK_le, hglobal, hpow_lo, hpow_hi⟩

/-! ## Section 4: Part 3 — Exact V2 Continuum Physical-Scale Handoff & Gap Transfer -/

/-- **V2 Coarsened Spacing Window & Divergent Scale Count**:
    Along any `T : ContinuumYangMillsLimitV2 N`, if `L ^ (K n)` matches the exact two-loop
    scaling `β_n^{-51/121} exp(β_n / (2 N b₀(N)))` up to uniform constants `0 < c₁, c₂`, then:
    (a) `T.spacing n * L ^ (K n)` stays trapped in a fixed `O(1)` physical window `[a_min, a_max]`,
    (b) `K n → ∞` as `n → ∞`. -/
theorem v2_coarsened_spacing_window
    {N : ℕ} (T : ContinuumYangMillsLimitV2 N) (L : ℝ) (K : ℕ → ℕ) (c₁ c₂ : ℝ)
    (hL : 1 < L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hscale : ∀ᶠ n in Filter.atTop,
      c₁ * (T.beta n) ^ (-twoLoopExponent) *
          Real.exp (T.beta n / (2 * (N : ℝ) * betaCoeff0 N)) ≤ L ^ (K n) ∧
      L ^ (K n) ≤
        c₂ * (T.beta n) ^ (-twoLoopExponent) *
          Real.exp (T.beta n / (2 * (N : ℝ) * betaCoeff0 N))) :
    ∃ a_min a_max : ℝ, 0 < a_min ∧ 0 < a_max ∧
      (∀ᶠ n in Filter.atTop,
        a_min ≤ T.spacing n * L ^ (K n) ∧ T.spacing n * L ^ (K n) ≤ a_max) ∧
      Filter.Tendsto K Filter.atTop Filter.atTop := by
  set α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
  set γ : ℝ := twoLoopExponent
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  obtain ⟨d₁, d₂, hd₁, hd₂, hdt⟩ := twoLoopDimensionalTransmutation_V2 T
  have hwin : ∀ᶠ n in Filter.atTop,
      d₁ * c₁ ≤ T.spacing n * L ^ (K n) ∧ T.spacing n * L ^ (K n) ≤ d₂ * c₂ := by
    filter_upwards [hdt, hscale] with n ⟨hsp_lo, hsp_hi⟩ ⟨hK_lo, hK_hi⟩
    have hβ_pos : 0 < T.beta n := T.beta_pos n
    have hsp_pos : 0 < T.spacing n := T.spacing_pos n
    have hrpow_cancel : (T.beta n) ^ γ * (T.beta n) ^ (-γ) = 1 := by
      rw [← Real.rpow_add hβ_pos, add_neg_cancel, Real.rpow_zero]
    have hexp_cancel : Real.exp (-(T.beta n) / α) * Real.exp (T.beta n / α) = 1 := by
      rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    have hlo : d₁ * c₁ ≤ T.spacing n * L ^ (K n) := by
      have hmul := mul_le_mul hsp_lo hK_lo (by positivity) hsp_pos.le
      have hprod :
          (d₁ * (T.beta n) ^ γ * Real.exp (-(T.beta n) / α)) *
            (c₁ * (T.beta n) ^ (-γ) * Real.exp (T.beta n / α)) = d₁ * c₁ := by
        calc
          (d₁ * (T.beta n) ^ γ * Real.exp (-(T.beta n) / α)) *
              (c₁ * (T.beta n) ^ (-γ) * Real.exp (T.beta n / α))
              = (d₁ * c₁) * ((T.beta n) ^ γ * (T.beta n) ^ (-γ)) *
                  (Real.exp (-(T.beta n) / α) * Real.exp (T.beta n / α)) := by ring
          _ = d₁ * c₁ := by rw [hrpow_cancel, hexp_cancel, mul_one, mul_one]
      rw [hprod] at hmul
      exact hmul
    have hhi : T.spacing n * L ^ (K n) ≤ d₂ * c₂ := by
      have hmul := mul_le_mul hsp_hi hK_hi (by positivity) (by positivity)
      have hprod :
          (d₂ * (T.beta n) ^ γ * Real.exp (-(T.beta n) / α)) *
            (c₂ * (T.beta n) ^ (-γ) * Real.exp (T.beta n / α)) = d₂ * c₂ := by
        calc
          (d₂ * (T.beta n) ^ γ * Real.exp (-(T.beta n) / α)) *
              (c₂ * (T.beta n) ^ (-γ) * Real.exp (T.beta n / α))
              = (d₂ * c₂) * ((T.beta n) ^ γ * (T.beta n) ^ (-γ)) *
                  (Real.exp (-(T.beta n) / α) * Real.exp (T.beta n / α)) := by ring
          _ = d₂ * c₂ := by rw [hrpow_cancel, hexp_cancel, mul_one, mul_one]
      rw [hprod] at hmul
      exact hmul
    exact ⟨hlo, hhi⟩
  refine ⟨d₁ * c₁, d₂ * c₂, mul_pos hd₁ hc₁, mul_pos hd₂ hc₂, hwin, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hthresh_pos : 0 < (d₁ * c₁) / L ^ M := div_pos (mul_pos hd₁ hc₁) (pow_pos hLpos M)
  have hsp_small : ∀ᶠ n in Filter.atTop, T.spacing n < (d₁ * c₁) / L ^ M :=
    T.spacing_tendsto_zero.eventually (gt_mem_nhds hthresh_pos)
  rcases Filter.eventually_atTop.mp (hwin.and hsp_small) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨⟨hwin_lo, _⟩, hsp_n⟩ := hN₀ n hn
  have hsp_pos : 0 < T.spacing n := T.spacing_pos n
  have hmul_lt : T.spacing n * L ^ M < d₁ * c₁ :=
    (lt_div_iff₀ (pow_pos hLpos M)).mp hsp_n
  have hpow_lt : L ^ M < L ^ (K n) :=
    lt_of_mul_lt_mul_left (lt_of_lt_of_le hmul_lt hwin_lo) hsp_pos.le
  exact Nat.le_of_lt ((pow_lt_pow_iff_right₀ hL).mp hpow_lt)

/-- **Part 3 (V2 Continuum Window & Slack-Tolerant IR-to-Continuum Mass Gap Handoff)**:
    Combines `v2_coarsened_spacing_window` (`YM-V2B03`) with
    `V2SlackBridge.physicalGapTransfer_V2_slack` (`YM-V2B04`). -/
theorem v2_continuum_handoff
    {N : ℕ} (T : ContinuumYangMillsLimitV2 N) (L : ℝ) (K : ℕ → ℕ) (c₁ c₂ m_IR : ℝ) (m : ℕ → ℝ)
    (hL : 1 < L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm_IR : 0 < m_IR)
    (hscale : ∀ᶠ n in Filter.atTop,
      c₁ * (T.beta n) ^ (-twoLoopExponent) *
          Real.exp (T.beta n / (2 * (N : ℝ) * betaCoeff0 N)) ≤ L ^ (K n) ∧
      L ^ (K n) ≤
        c₂ * (T.beta n) ^ (-twoLoopExponent) *
          Real.exp (T.beta n / (2 * (N : ℝ) * betaCoeff0 N))) :
    (∃ a_min a_max : ℝ, 0 < a_min ∧ 0 < a_max ∧
      (∀ᶠ n in Filter.atTop, a_min ≤ T.spacing n * L ^ (K n) ∧ T.spacing n * L ^ (K n) ≤ a_max) ∧
      Filter.Tendsto K Filter.atTop Filter.atTop) ∧
    ((∀ᶠ n in Filter.atTop, m_IR * (L ^ (K n))⁻¹ ≤ m n) →
      (∀ O : T.LocalObs, ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ᶠ n in Filter.atTop,
          0 ≤ @wilsonOSConnectedTwoPoint N T.mSUN T.μHaar (T.beta n) (T.box n)
                (T.evalObs n O) (T.evalObs n O) ∧
          ∀ s : ℕ,
            @wilsonOSConnectedTwoPoint N T.mSUN T.μHaar (T.beta n) (T.box n)
              (T.evalObs n O) (fun U => T.evalObs n O (timeShiftConfig s U)) ≤
            Real.exp (-(m n) * (s : ℝ)) *
              @wilsonOSConnectedTwoPoint N T.mSUN T.μHaar (T.beta n) (T.box n)
                (T.evalObs n O) (T.evalObs n O) + ε n) →
      ∃ Δ : ℝ, HasMassGap T.Q.toQuantumTheory Δ) := by
  have hLpos : 0 < L := lt_trans zero_lt_one hL
  obtain ⟨a_min, a_max, ha_min, ha_max, hwin, hK_top⟩ :=
    v2_coarsened_spacing_window T L K c₁ c₂ hL hc₁ hc₂ hscale
  refine ⟨⟨a_min, a_max, ha_min, ha_max, hwin, hK_top⟩, ?_⟩
  intro hm_lower hm_decay
  let Δ : ℝ := m_IR / a_max
  have hΔ : 0 < Δ := div_pos hm_IR ha_max
  have hm_phys : ∀ᶠ n in Filter.atTop, Δ * T.spacing n ≤ m n := by
    filter_upwards [hwin, hm_lower] with n ⟨_, hsp_hi⟩ hm_n
    have hpow_pos : 0 < L ^ (K n) := pow_pos hLpos (K n)
    have hinv_ge : T.spacing n / a_max ≤ (L ^ (K n))⁻¹ := by
      rw [div_le_iff₀ ha_max]
      have h1 : T.spacing n ≤ a_max * (L ^ (K n))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpow_pos]
        exact hsp_hi
      linarith
    have hmul : m_IR * (T.spacing n / a_max) ≤ m_IR * (L ^ (K n))⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_ge hm_IR.le
    have hrew : Δ * T.spacing n = m_IR * (T.spacing n / a_max) := by
      dsimp [Δ]
      ring
    linarith
  exact ⟨Δ, physicalGapTransfer_V2_slack T Δ m hΔ hm_phys hm_decay⟩

/-- **End-to-End V2 Two-Loop Trajectory Lock**:
    Along EVERY `T : ContinuumYangMillsLimitV2 N` and any family of discrete two-loop RG
    trajectories `(β_traj n, ρ_traj n)` starting at `β_traj n 0 = T.beta n`, there exist a
    divergent stopping scale sequence `K : ℕ → ℕ` (`K n → ∞`) and a fixed physical window
    `[a_min, a_max] ⊂ (0, ∞)` such that eventually both `β_traj n (K n) ∈ [βStar, βStar + 2 Δβ]`
    and `T.spacing n * L ^ (K n) ∈ [a_min, a_max]`. -/
theorem v2_twoLoop_trajectory_handoff
    {N : ℕ} (T : ContinuumYangMillsLimitV2 N) (L C₃ βStar : ℝ)
    (hL : 1 < L) (hC₃ : 0 ≤ C₃)
    (hβStar : max (4 * (2 * (N : ℝ) * betaCoeff0 N * Real.log L))
      (max (4 * twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N))
        (Real.sqrt (4 * C₃ / (2 * (N : ℝ) * betaCoeff0 N * Real.log L)))) ≤ βStar)
    (β_traj ρ_traj : ℕ → ℕ → ℝ)
    (hinit : ∀ n, β_traj n 0 = T.beta n)
    (hrec : ∀ n k, βStar ≤ β_traj n k →
      β_traj n (k + 1) = β_traj n k - (2 * (N : ℝ) * betaCoeff0 N * Real.log L) -
        (twoLoopExponent * (2 * (N : ℝ) * betaCoeff0 N) *
          (2 * (N : ℝ) * betaCoeff0 N * Real.log L)) / β_traj n k + ρ_traj n k ∧
      |ρ_traj n k| ≤ C₃ / (β_traj n k) ^ 2) :
    let Δβ : ℝ := 2 * (N : ℝ) * betaCoeff0 N * Real.log L
    ∃ (K : ℕ → ℕ) (a_min a_max : ℝ), 0 < a_min ∧ 0 < a_max ∧
      Filter.Tendsto K Filter.atTop Filter.atTop ∧
      ∀ᶠ n in Filter.atTop,
        βStar ≤ β_traj n (K n) ∧ β_traj n (K n) ≤ βStar + 2 * Δβ ∧
        a_min ≤ T.spacing n * L ^ (K n) ∧ T.spacing n * L ^ (K n) ≤ a_max := by
  classical
  dsimp only
  set α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
  set Δβ : ℝ := α * Real.log L
  obtain ⟨c₁, c₂, hc₁, hc₂, hscale_all⟩ :=
    twoLoop_discreteRG_scale_count N L C₃ βStar T.hN hL hC₃ hβStar
  let P : ℕ → ℕ → Prop := fun n k =>
    βStar ≤ β_traj n k ∧ β_traj n k ≤ βStar + 2 * Δβ ∧
    c₁ * (T.beta n) ^ (-twoLoopExponent) * Real.exp (T.beta n / α) ≤ L ^ k ∧
    L ^ k ≤ c₂ * (T.beta n) ^ (-twoLoopExponent) * Real.exp (T.beta n / α)
  let K : ℕ → ℕ := fun n =>
    if h : ∃ k, P n k then Classical.choose h else 0
  have hβ_large : ∀ᶠ n in Filter.atTop, βStar ≤ T.beta n :=
    T.beta_tendsto_infty.eventually (Filter.eventually_ge_atTop βStar)
  have hPK : ∀ᶠ n in Filter.atTop, P n (K n) := by
    filter_upwards [hβ_large] with n hn
    have h0 : βStar ≤ β_traj n 0 := by rw [hinit n]; exact hn
    obtain ⟨k, hk_lo, hk_hi, _, hL_lo, hL_hi⟩ := hscale_all (β_traj n) (ρ_traj n) h0 (hrec n)
    rw [hinit n] at hL_lo hL_hi
    have hex : ∃ j, P n j := ⟨k, hk_lo, hk_hi, hL_lo, hL_hi⟩
    dsimp [K]
    split_ifs
    exact Classical.choose_spec hex
  have hscale_ev : ∀ᶠ n in Filter.atTop,
      c₁ * (T.beta n) ^ (-twoLoopExponent) * Real.exp (T.beta n / α) ≤ L ^ (K n) ∧
      L ^ (K n) ≤ c₂ * (T.beta n) ^ (-twoLoopExponent) * Real.exp (T.beta n / α) :=
    hPK.mono fun n h => ⟨h.2.2.1, h.2.2.2⟩
  obtain ⟨a_min, a_max, ha_min, ha_max, hwin, hK_top⟩ :=
    v2_coarsened_spacing_window T L K c₁ c₂ hL hc₁ hc₂ hscale_ev
  refine ⟨K, a_min, a_max, ha_min, ha_max, hK_top, ?_⟩
  filter_upwards [hPK, hwin] with n hP_n ⟨hsp_lo, hsp_hi⟩
  exact ⟨hP_n.1, hP_n.2.1, hsp_lo, hsp_hi⟩

/-! ## Section 5: Canonical Gap `YM-W521` Statement & Complete Proof -/

/-- **Gap YM-W521 Canonical Statement (`Stmt_TwoLoopDiscreteRGLyapunovHandoff`)**:
    Complete formalization of Target 4 (`P09`) unifying:
    1. Exact one-loop discrete RG trajectory & exponential scale growth;
    2. Exact one-step discrete two-loop Lyapunov invariance for
       `Φ_N(β) = β / (2 N betaCoeff0 N) - twoLoopExponent * log β` and telescoping `O(1/β²)` bound;
    3. Uniform-in-`β₀` two-loop stopping scale count `K(β₀)` entering `[βStar, βStar + 2 Δβ]`
       with exact two-sided scaling `c₁ β₀^{-51/121} exp(β₀ / (2 N betaCoeff0 N)) ≤ L^{K(β₀)} ≤ c₂ β₀^{-51/121} exp(β₀ / (2 N betaCoeff0 N))`;
    4. Exact V2 continuum physical-scale window `[a_min, a_max] ⊂ (0, ∞)` (`K n → ∞`),
       slack-tolerant IR-to-continuum `HasMassGap` transfer, and end-to-end lock for every
       `ContinuumYangMillsLimitV2 N` trajectory. -/
def Stmt_TwoLoopDiscreteRGLyapunovHandoff : Prop :=
  (∀ (N : ℕ) (L β₀ βStar R_err : ℝ) (gInvSq r : ℕ → ℝ),
    2 ≤ N → 1 < L → 0 < βStar → βStar ≤ β₀ → 0 ≤ R_err →
    let α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
    let Δβ : ℝ := α * Real.log L
    let K₁ : ℕ := Nat.floor ((β₀ - βStar) / Δβ)
    gInvSq 0 = β₀ / (2 * (N : ℝ)) →
    (∀ k < K₁, gInvSq (k + 1) = gInvSq k - betaCoeff0 N * Real.log L + r k) →
    (∑ k ∈ Finset.range K₁, |2 * (N : ℝ) * r k|) ≤ R_err →
    βStar - R_err ≤ 2 * (N : ℝ) * gInvSq K₁ ∧
    2 * (N : ℝ) * gInvSq K₁ ≤ βStar + Δβ + R_err ∧
    L⁻¹ * Real.exp (-βStar / α) * Real.exp (β₀ / α) ≤ L ^ K₁ ∧
    L ^ K₁ ≤ Real.exp (-βStar / α) * Real.exp (β₀ / α)) ∧
  (∀ (N : ℕ) (L C₃ βStar b b' ρ : ℝ),
    2 ≤ N → 1 < L → 0 ≤ C₃ →
    let α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
    let Δβ : ℝ := α * Real.log L
    max (4 * Δβ) (max (4 * twoLoopExponent * α) (Real.sqrt (4 * C₃ / Δβ))) ≤ βStar →
    βStar ≤ b →
    b' = b - Δβ - (twoLoopExponent * α * Δβ) / b + ρ →
    |ρ| ≤ C₃ / b ^ 2 →
    1 / b ^ 2 ≤ (4 / (3 * Δβ)) * (1 / b' - 1 / b) ∧
    |twoLoopLyapunov N b - twoLoopLyapunov N b' - Real.log L| ≤
      twoLoopStepConst N L C₃ βStar / b ^ 2) ∧
  (∀ (N : ℕ) (L C₃ βStar : ℝ),
    2 ≤ N → 1 < L → 0 ≤ C₃ →
    let α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
    let Δβ : ℝ := α * Real.log L
    max (4 * Δβ) (max (4 * twoLoopExponent * α) (Real.sqrt (4 * C₃ / Δβ))) ≤ βStar →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (β_seq ρ : ℕ → ℝ),
        βStar ≤ β_seq 0 →
        (∀ k, βStar ≤ β_seq k →
          β_seq (k + 1) = β_seq k - Δβ - (twoLoopExponent * α * Δβ) / β_seq k + ρ k ∧
          |ρ k| ≤ C₃ / (β_seq k) ^ 2) →
        ∃ K : ℕ,
          βStar ≤ β_seq K ∧ β_seq K ≤ βStar + 2 * Δβ ∧
          |twoLoopLyapunov N (β_seq 0) - twoLoopLyapunov N (β_seq K) - (K : ℝ) * Real.log L| ≤
            twoLoopStepConst N L C₃ βStar * (4 / (3 * Δβ * βStar)) ∧
          c₁ * (β_seq 0) ^ (-twoLoopExponent) * Real.exp (β_seq 0 / α) ≤ L ^ K ∧
          L ^ K ≤ c₂ * (β_seq 0) ^ (-twoLoopExponent) * Real.exp (β_seq 0 / α)) ∧
  (∀ {N : ℕ} (T : ContinuumYangMillsLimitV2 N) (L : ℝ) (K : ℕ → ℕ) (c₁ c₂ m_IR : ℝ) (m : ℕ → ℝ),
    1 < L → 0 < c₁ → 0 < c₂ → 0 < m_IR →
    (∀ᶠ n in Filter.atTop,
      c₁ * (T.beta n) ^ (-twoLoopExponent) *
          Real.exp (T.beta n / (2 * (N : ℝ) * betaCoeff0 N)) ≤ L ^ (K n) ∧
      L ^ (K n) ≤
        c₂ * (T.beta n) ^ (-twoLoopExponent) *
          Real.exp (T.beta n / (2 * (N : ℝ) * betaCoeff0 N))) →
    (∃ a_min a_max : ℝ, 0 < a_min ∧ 0 < a_max ∧
      (∀ᶠ n in Filter.atTop, a_min ≤ T.spacing n * L ^ (K n) ∧ T.spacing n * L ^ (K n) ≤ a_max) ∧
      Filter.Tendsto K Filter.atTop Filter.atTop) ∧
    ((∀ᶠ n in Filter.atTop, m_IR * (L ^ (K n))⁻¹ ≤ m n) →
      (∀ O : T.LocalObs, ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ᶠ n in Filter.atTop,
          0 ≤ @wilsonOSConnectedTwoPoint N T.mSUN T.μHaar (T.beta n) (T.box n)
                (T.evalObs n O) (T.evalObs n O) ∧
          ∀ s : ℕ,
            @wilsonOSConnectedTwoPoint N T.mSUN T.μHaar (T.beta n) (T.box n)
              (T.evalObs n O) (fun U => T.evalObs n O (timeShiftConfig s U)) ≤
            Real.exp (-(m n) * (s : ℝ)) *
              @wilsonOSConnectedTwoPoint N T.mSUN T.μHaar (T.beta n) (T.box n)
                (T.evalObs n O) (T.evalObs n O) + ε n) →
      ∃ Δ : ℝ, HasMassGap T.Q.toQuantumTheory Δ)) ∧
  (∀ {N : ℕ} (T : ContinuumYangMillsLimitV2 N) (L C₃ βStar : ℝ),
    1 < L → 0 ≤ C₃ →
    let α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
    let Δβ : ℝ := α * Real.log L
    max (4 * Δβ) (max (4 * twoLoopExponent * α) (Real.sqrt (4 * C₃ / Δβ))) ≤ βStar →
    ∀ (β_traj ρ_traj : ℕ → ℕ → ℝ),
      (∀ n, β_traj n 0 = T.beta n) →
      (∀ n k, βStar ≤ β_traj n k →
        β_traj n (k + 1) = β_traj n k - Δβ - (twoLoopExponent * α * Δβ) / β_traj n k + ρ_traj n k ∧
        |ρ_traj n k| ≤ C₃ / (β_traj n k) ^ 2) →
      ∃ (K : ℕ → ℕ) (a_min a_max : ℝ), 0 < a_min ∧ 0 < a_max ∧
        Filter.Tendsto K Filter.atTop Filter.atTop ∧
        ∀ᶠ n in Filter.atTop,
          βStar ≤ β_traj n (K n) ∧ β_traj n (K n) ≤ βStar + 2 * Δβ ∧
          a_min ≤ T.spacing n * L ^ (K n) ∧ T.spacing n * L ^ (K n) ≤ a_max)

/-- Complete proof of `Stmt_TwoLoopDiscreteRGLyapunovHandoff` (`YM-W521`). -/
theorem twoLoopDiscreteRGLyapunovHandoff : Stmt_TwoLoopDiscreteRGLyapunovHandoff := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N L β₀ βStar R_err gInvSq r hN hL hβStar hβ₀ hR α Δβ K₁ hinit hrec herr
    exact oneLoop_discreteRG_bounds N L β₀ βStar R_err gInvSq r hN hL hβStar hβ₀ hR hinit hrec herr
  · intro N L C₃ βStar b b' ρ hN hL hC₃ α Δβ hβStar hb hrec hρ
    exact ⟨(twoLoop_step_bounds hN hL hC₃ hβStar hb hrec hρ).2.2.2.2.2,
      twoLoop_lyapunov_step_bound hN hL hC₃ hβStar hb hrec hρ⟩
  · intro N L C₃ βStar hN hL hC₃ α Δβ hβStar
    exact twoLoop_discreteRG_scale_count N L C₃ βStar hN hL hC₃ hβStar
  · intro N T L K c₁ c₂ m_IR m hL hc₁ hc₂ hm_IR hscale
    exact v2_continuum_handoff T L K c₁ c₂ m_IR m hL hc₁ hc₂ hm_IR hscale
  · intro N T L C₃ βStar hL hC₃ α Δβ hβStar β_traj ρ_traj hinit hrec
    exact v2_twoLoop_trajectory_handoff T L C₃ βStar hL hC₃ hβStar β_traj ρ_traj hinit hrec

end YangMillsMassGap.Research.TwoLoopRGLyapunov
