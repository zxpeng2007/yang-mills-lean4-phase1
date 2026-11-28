import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.ContinuumBridge
import YangMillsMassGap.Research.V2ContinuumTransfer

/-!
# YangMillsMassGap.Research.V2SlackBridge — V2b Free-BC Slack-Tolerant Gap Transfer (`RT2-6`)

Closes `grok-redteam-02` finding **RT2-6** (`agents/reports/grok_redteam_v2_wave2.md`):
on a finite `SymmetricBox` with free boundary conditions, boundary fluctuations near `n ~ Lt`
can introduce an `ε_k → 0` slack into the lattice connected two-point decay bound.
This module proves:
1. **`physicalGapTransfer_V2_slack` (`YM-V2B04`, `Stmt_PhysicalGapTransfer_V2_Slack`)**:
   allowing any observable-dependent slack `ε_k → 0` still yields exact continuum exponential
   decay and `HasMassGap L.Q.toQuantumTheory Δ`.
2. **`v2_bridge_implies_v2_slack`**: the strict V2 bridge implies the slack-tolerant V2b bridge.
3. **`v2_slack_bridge_implies_massGapSUN`** & **`v2_slack_bridge_implies_massGapSU2`**:
   the weaker slack-tolerant V2b bridge is still completely sufficient for the Clay Millennium
   mass gap targets `YangMillsMassGapSUN_V2` and `YangMillsMassGapSU2_V2`.
-/

noncomputable section

namespace YangMillsMassGap.Research.V2SlackBridge

open YangMillsMassGap
open YangMillsMassGap.Programs.ContinuumBridge
open YangMillsMassGap.Research.V2ContinuumTransfer

/-- For any observable `O` and continuum time `t ≥ 0`, slack-tolerant lattice decay
    `S₂ᶜ(O, n) ≤ e^{-m_k n} S₂ᶜ(O, 0) + ε_k` with `ε_k → 0` transfers in the scaling limit
    to exact continuum connected two-point decay `S₂ᶜ(embed O, t) ≤ e^{-Δ t} S₂ᶜ(embed O, 0)`. -/
lemma embedded_connectedTwoPoint_decay_slack
    {N : ℕ} (L : ContinuumYangMillsLimitV2 N) (Δ : ℝ) (m : ℕ → ℝ)
    (hm_gap : ∀ᶠ k in Filter.atTop, Δ * L.spacing k ≤ m k)
    (hm_decay : ∀ (O : L.LocalObs), ∃ ε : ℕ → ℝ,
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ k in Filter.atTop,
        0 ≤ @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
              (L.evalObs k O) (L.evalObs k O) ∧
        ∀ (n : ℕ),
          @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
            (L.evalObs k O) (fun U => L.evalObs k O (timeShiftConfig n U)) ≤
          Real.exp (-(m k) * (n : ℝ)) *
            @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
              (L.evalObs k O) (L.evalObs k O) + ε k)
    (O : L.LocalObs) {t : ℝ} (ht : 0 ≤ t) :
    connectedTwoPoint L.Q.toQuantumTheory (L.embed O) t ≤
      Real.exp (-Δ * t) * connectedTwoPoint L.Q.toQuantumTheory (L.embed O) 0 := by
  obtain ⟨ε, hε_tendsto, hdec_O⟩ := hm_decay O
  let n : ℕ → ℕ := fun k => Nat.floor (t / L.spacing k)
  have hn : Filter.Tendsto (fun k => (n k : ℝ) * L.spacing k) Filter.atTop (nhds t) :=
    tendsto_floor_mul_spacing L.spacing_pos L.spacing_tendsto_zero ht
  have hf_t := L.schwinger_twoPoint_convergence O t ht n hn
  have hn0 : Filter.Tendsto (fun k => ((0 : ℕ) : ℝ) * L.spacing k) Filter.atTop (nhds 0) := by
    simp
  have hf_0_raw := L.schwinger_twoPoint_convergence O 0 le_rfl (fun _ => 0) hn0
  have hf_0 :
      Filter.Tendsto
        (fun k =>
          @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
            (L.evalObs k O) (L.evalObs k O))
        Filter.atTop
        (nhds (connectedTwoPoint L.Q.toQuantumTheory (L.embed O) 0)) := by
    have hfun : ∀ k, (fun U => L.evalObs k O (timeShiftConfig 0 U)) = L.evalObs k O := by
      intro k
      funext U
      rw [timeShiftConfig_zero]
    simpa only [hfun] using hf_0_raw
  have hexp :
      Filter.Tendsto (fun k => Real.exp (-Δ * ((n k : ℝ) * L.spacing k)))
        Filter.atTop (nhds (Real.exp (-Δ * t))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hn)
  have hrhs_base := hexp.mul hf_0
  have hrhs :
      Filter.Tendsto
        (fun k =>
          Real.exp (-Δ * ((n k : ℝ) * L.spacing k)) *
            @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
              (L.evalObs k O) (L.evalObs k O) + ε k)
        Filter.atTop
        (nhds (Real.exp (-Δ * t) * connectedTwoPoint L.Q.toQuantumTheory (L.embed O) 0)) := by
    simpa only [add_zero] using hrhs_base.add hε_tendsto
  have hle_ev :
      ∀ᶠ k in Filter.atTop,
        @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
          (L.evalObs k O) (fun U => L.evalObs k O (timeShiftConfig (n k) U)) ≤
        Real.exp (-Δ * ((n k : ℝ) * L.spacing k)) *
          @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
            (L.evalObs k O) (L.evalObs k O) + ε k := by
    refine (hm_gap.and hdec_O).mono fun k ⟨hgap_k, hnonneg_k, hdec_k⟩ => ?_
    have hstep := hdec_k (n k)
    have hn_nonneg : (0 : ℝ) ≤ (n k : ℝ) := Nat.cast_nonneg (n k)
    have hexp_arg : -(m k) * (n k : ℝ) ≤ -Δ * ((n k : ℝ) * L.spacing k) := by
      have hmul := mul_le_mul_of_nonneg_right hgap_k hn_nonneg
      linarith
    have hexp_le : Real.exp (-(m k) * (n k : ℝ)) ≤ Real.exp (-Δ * ((n k : ℝ) * L.spacing k)) :=
      Real.exp_le_exp.mpr hexp_arg
    have hmul_le := mul_le_mul_of_nonneg_right hexp_le hnonneg_k
    linarith
  exact le_of_tendsto_of_tendsto hf_t hrhs hle_ev

/-- **Gap YM-V2B04 (`Stmt_PhysicalGapTransfer_V2_Slack`)**:
    Slack-tolerant finite-volume `SU(N)` Wilson OS connected two-point decay (`ε k → 0`)
    transfers directly to the continuum spectral mass gap `HasMassGap L.Q.toQuantumTheory Δ`. -/
theorem physicalGapTransfer_V2_slack : Stmt_PhysicalGapTransfer_V2_Slack := by
  intro N L Δ m hΔ hm_gap hm_decay
  refine ⟨hΔ, fun t ht ψ hψ => ?_⟩
  have h2t : 0 ≤ 2 * t := by linarith
  have hclosed :
      IsClosed {φ : L.Q.H |
        connectedTwoPoint L.Q.toQuantumTheory φ (2 * t) ≤
          Real.exp (-Δ * (2 * t)) * connectedTwoPoint L.Q.toQuantumTheory φ 0} :=
    isClosed_le
      (continuous_connectedTwoPoint L.Q.toQuantumTheory (2 * t))
      (continuous_const.mul (continuous_connectedTwoPoint L.Q.toQuantumTheory 0))
  have hdense :
      connectedTwoPoint L.Q.toQuantumTheory ψ (2 * t) ≤
        Real.exp (-Δ * (2 * t)) * connectedTwoPoint L.Q.toQuantumTheory ψ 0 :=
    L.embed_dense.induction_on ψ hclosed fun O =>
      embedded_connectedTwoPoint_decay_slack L Δ m hm_gap hm_decay O h2t
  rw [connectedTwoPoint_orth_two_mul L.Q.toQuantumTheory ψ hψ ht,
      connectedTwoPoint_orth_zero L.Q.toQuantumTheory ψ hψ] at hdense
  have hexp_sq : Real.exp (-Δ * (2 * t)) = (Real.exp (-Δ * t)) ^ 2 := by
    have harg : -Δ * (2 * t) = (-Δ * t) + (-Δ * t) := by ring
    rw [harg, Real.exp_add, sq]
  rw [hexp_sq] at hdense
  have hnorm_nonneg : 0 ≤ ‖L.Q.T t ψ‖ := norm_nonneg _
  have hrhs_nonneg : 0 ≤ Real.exp (-Δ * t) * ‖ψ‖ :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hsq : ‖L.Q.T t ψ‖ ^ 2 ≤ (Real.exp (-Δ * t) * ‖ψ‖) ^ 2 := by
    calc
      ‖L.Q.T t ψ‖ ^ 2 ≤ Real.exp (-Δ * t) ^ 2 * ‖ψ‖ ^ 2 := hdense
      _ = (Real.exp (-Δ * t) * ‖ψ‖) ^ 2 := by ring
  by_contra hlt
  have hgt : Real.exp (-Δ * t) * ‖ψ‖ < ‖L.Q.T t ψ‖ := lt_of_not_ge hlt
  nlinarith

/-- Strict finite-volume V2 bridge immediately implies the slack-tolerant V2b bridge (`ε ≡ 0`). -/
theorem v2_bridge_implies_v2_slack :
    Stmt_UniformRGMassGapBridge_V2 → Stmt_UniformRGMassGapBridge_V2_Slack := by
  intro hbridge N L
  obtain ⟨c, m, hc, hm_lower, hm_decay⟩ := hbridge L
  refine ⟨c, m, hc, hm_lower, fun O => ⟨fun _ => 0, tendsto_const_nhds, ?_⟩⟩
  refine (hm_decay O).mono fun k ⟨h0, hdec⟩ => ⟨h0, fun n => ?_⟩
  simpa only [add_zero] using hdec n

/-- The weaker slack-tolerant V2b uniform RG bridge still implies `YangMillsMassGapSUN_V2`. -/
theorem v2_slack_bridge_implies_massGapSUN :
    Stmt_UniformRGMassGapBridge_V2_Slack → YangMillsMassGapSUN_V2 := by
  intro hbridge N L
  obtain ⟨c, m, hc, hm_lower, hm_decay⟩ := hbridge L
  obtain ⟨c₁, c₂, _hc₁, hc₂, hdt⟩ := twoLoopDimensionalTransmutation_V2 L
  let Δ : ℝ := c / c₂
  have hΔ : 0 < Δ := div_pos hc hc₂
  have hm_phys : ∀ᶠ k in Filter.atTop, Δ * L.spacing k ≤ m k := by
    refine (hm_lower.and hdt).mono fun k ⟨hlow_k, _, hupper_k⟩ => ?_
    have hmul := mul_le_mul_of_nonneg_left hupper_k (le_of_lt hΔ)
    have hcancel :
        Δ * (c₂ * (L.beta k) ^ twoLoopExponent *
              Real.exp (-(L.beta k) / (2 * (N : ℝ) * betaCoeff0 N))) =
          c * (L.beta k) ^ twoLoopExponent *
            Real.exp (-(L.beta k) / (2 * (N : ℝ) * betaCoeff0 N)) := by
      dsimp [Δ]
      rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ c (ne_of_gt hc₂)]
    rw [hcancel] at hmul
    exact le_trans hmul hlow_k
  exact ⟨Δ, physicalGapTransfer_V2_slack L Δ m hΔ hm_phys hm_decay⟩

/-- Immediate `SU(2)` specialization of `v2_slack_bridge_implies_massGapSUN`. -/
theorem v2_slack_bridge_implies_massGapSU2 :
    Stmt_UniformRGMassGapBridge_V2_Slack → YangMillsMassGapSU2_V2 := by
  intro hbridge L
  exact v2_slack_bridge_implies_massGapSUN hbridge 2 L

end YangMillsMassGap.Research.V2SlackBridge
