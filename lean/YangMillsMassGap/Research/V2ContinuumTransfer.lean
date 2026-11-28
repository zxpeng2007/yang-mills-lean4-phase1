import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.ContinuumBridge

/-!
# YangMillsMassGap.Research.V2ContinuumTransfer — V2 Non-Vacuous Continuum Bridge

This research module proves the core V2 continuum-bridge theorems in
`YangMillsMassGap.Programs.ContinuumBridge` for the hardened non-vacuous
specification (`QuantumTheoryV2` and `ContinuumYangMillsLimitV2`):

1. **`physicalGapTransfer_V2` (`YM-V2B02`, `Stmt_PhysicalGapTransfer_V2`)**:
   Derives `HasMassGap L.Q.toQuantumTheory Δ` directly from finite-volume
   `SU(N)` Haar-measure Osterwalder–Schrader Wilson connected two-point decay
   at lattice rate `m k ≥ Δ · a_k`, using lattice time-step approximation
   `n_k = ⌊t / a_k⌋`, `schwinger_twoPoint_convergence`, dense extension along
   `L.embed_dense`, and semigroup self-adjointness at time `2 t`.

2. **`twoLoopDimensionalTransmutation_V2` (`YM-V2B03`, `Stmt_TwoLoopDimensionalTransmutation_V2`)**:
   Extracts explicit two-sided universal two-loop scaling bounds
   `c₁ · β_k^{51/121} exp(-β_k / (2 N b₀(N))) ≤ a_k ≤ c₂ · β_k^{51/121} exp(-β_k / (2 N b₀(N)))`
   from `L.asymptotic_freedom_twoloop`.

3. **Bonus structural results**:
   - `discontinuous_projection_excluded`: proves that `QuantumTheoryV2.T_stronglyContinuous`
     combined with `NonTrivialTheory` rules out the degenerate infinite-mass projection
     semigroup `T(t) ψ = 0` for all `t > 0` and `ψ ⊥ Ω`.
   - `v2_bridge_implies_massGapSUN` and `v2_bridge_implies_massGapSU2`: proves that the
     unsolved V2 uniform RG bridge `Stmt_UniformRGMassGapBridge_V2` implies both
     `YangMillsMassGapSUN_V2` and `YangMillsMassGapSU2_V2` with explicit gap `Δ = c / c₂ > 0`.
-/

noncomputable section

namespace YangMillsMassGap.Research.V2ContinuumTransfer

open YangMillsMassGap
open YangMillsMassGap.Programs.ContinuumBridge

/-! ## 1. Lattice Time Shift & Continuum Time-Step Approximation -/

/-- Shifting a 4D lattice site forward by `0` Euclidean time steps is the identity. -/
lemma timeShiftSite_zero (x : Site) : timeShiftSite 0 x = x := by
  funext μ
  by_cases h : μ = 0
  · subst h
    simp [timeShiftSite]
  · simp [timeShiftSite, h]

/-- Pulling back a 4D gauge configuration by `0` Euclidean time steps is the identity. -/
lemma timeShiftConfig_zero {N : ℕ} (U : GaugeConfig N) :
    timeShiftConfig 0 U = U := by
  funext l
  cases l with
  | mk site dir =>
    simp [timeShiftConfig, timeShiftSite_zero]

/-- Lattice-unit floor approximation `⌊t / a_k⌋ · a_k` converges to `t ≥ 0`
    whenever `a_k > 0` and `a_k → 0`. -/
lemma tendsto_floor_mul_spacing
    {spacing : ℕ → ℝ} (hpos : ∀ k, 0 < spacing k)
    (hzero : Filter.Tendsto spacing Filter.atTop (nhds 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun k => ((Nat.floor (t / spacing k) : ℕ) : ℝ) * spacing k)
      Filter.atTop (nhds t) := by
  have hlower_tendsto : Filter.Tendsto (fun k => t - spacing k) Filter.atTop (nhds t) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := t)).sub hzero
  have hupper_tendsto : Filter.Tendsto (fun _ : ℕ => t) Filter.atTop (nhds t) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_tendsto hupper_tendsto ?_ ?_
  · intro k
    have ha : 0 < spacing k := hpos k
    have hlt : t / spacing k < (Nat.floor (t / spacing k) : ℝ) + 1 :=
      Nat.lt_floor_add_one (t / spacing k)
    have hmul : (t / spacing k) * spacing k ≤ ((Nat.floor (t / spacing k) : ℝ) + 1) * spacing k :=
      mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt ha)
    rw [div_mul_cancel₀ t (ne_of_gt ha)] at hmul
    linarith
  · intro k
    have ha : 0 < spacing k := hpos k
    have hnonneg : 0 ≤ t / spacing k := div_nonneg ht (le_of_lt ha)
    have hle : (Nat.floor (t / spacing k) : ℝ) ≤ t / spacing k := Nat.floor_le hnonneg
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt ha)
    rwa [div_mul_cancel₀ t (ne_of_gt ha)] at hmul

/-! ## 2. Continuity & Orthogonal Identities for `connectedTwoPoint` -/

/-- For fixed Euclidean time `t`, the connected two-point function `φ ↦ S₂ᶜ(φ, t)`
    is continuous on the physical Hilbert space `Q.H`. -/
lemma continuous_connectedTwoPoint (Q : QuantumTheory) (t : ℝ) :
    Continuous (fun φ : Q.H => connectedTwoPoint Q φ t) := by
  unfold connectedTwoPoint
  have h1 : Continuous (fun φ : Q.H => (inner ℂ φ (Q.T t φ)).re) :=
    Complex.continuous_re.comp (continuous_id.inner (Q.T t).continuous)
  have h2 : Continuous (fun φ : Q.H => ‖inner ℂ Q.Ω φ‖ ^ 2) :=
    ((continuous_const.inner continuous_id).norm).pow 2
  exact h1.sub h2

/-- Real part of the complex inner product `⟨v, v⟩` equals `‖v‖²`. -/
private lemma inner_self_re_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) : (inner ℂ v v).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- On vectors `ψ ⊥ Ω`, the connected two-point function at `t = 0` equals `‖ψ‖²`. -/
lemma connectedTwoPoint_orth_zero (Q : QuantumTheory) (ψ : Q.H) (hψ : inner ℂ Q.Ω ψ = 0) :
    connectedTwoPoint Q ψ 0 = ‖ψ‖ ^ 2 := by
  unfold connectedTwoPoint
  rw [Q.T_zero, ContinuousLinearMap.id_apply, hψ, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    sub_zero]
  exact inner_self_re_eq_norm_sq ψ

/-- On vectors `ψ ⊥ Ω`, the connected two-point function at `2 t` (`t ≥ 0`) equals `‖T(t) ψ‖²`
    by the semigroup property `T(2t) = T(t) ∘ T(t)` and self-adjointness of `T(t)`. -/
lemma connectedTwoPoint_orth_two_mul (Q : QuantumTheory) (ψ : Q.H)
    (hψ : inner ℂ Q.Ω ψ = 0) {t : ℝ} (ht : 0 ≤ t) :
    connectedTwoPoint Q ψ (2 * t) = ‖Q.T t ψ‖ ^ 2 := by
  unfold connectedTwoPoint
  rw [hψ, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  have h2t : 2 * t = t + t := two_mul t
  rw [h2t, Q.T_add ht ht, ContinuousLinearMap.comp_apply, ← Q.T_selfAdjoint ht ψ (Q.T t ψ)]
  exact inner_self_re_eq_norm_sq (Q.T t ψ)

/-! ## 3. Gap YM-V2B02: V2 Non-Vacuous Continuum Mass Gap Transfer -/

/-- For each smeared positive-time local observable `O` and continuum time `t ≥ 0`,
    finite-volume lattice decay at rate `m k ≥ Δ · a_k` transfers in the scaling limit
    to continuum connected two-point decay `S₂ᶜ(embed O, t) ≤ e^{-Δ t} S₂ᶜ(embed O, 0)`. -/
lemma embedded_connectedTwoPoint_decay
    {N : ℕ} (L : ContinuumYangMillsLimitV2 N) (Δ : ℝ) (m : ℕ → ℝ)
    (hm_gap : ∀ᶠ k in Filter.atTop, Δ * L.spacing k ≤ m k)
    (hm_decay : ∀ (O : L.LocalObs), ∀ᶠ k in Filter.atTop,
      0 ≤ @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
            (L.evalObs k O) (L.evalObs k O) ∧
      ∀ (n : ℕ),
        @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
          (L.evalObs k O) (fun U => L.evalObs k O (timeShiftConfig n U)) ≤
        Real.exp (-(m k) * (n : ℝ)) *
          @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
            (L.evalObs k O) (L.evalObs k O))
    (O : L.LocalObs) {t : ℝ} (ht : 0 ≤ t) :
    connectedTwoPoint L.Q.toQuantumTheory (L.embed O) t ≤
      Real.exp (-Δ * t) * connectedTwoPoint L.Q.toQuantumTheory (L.embed O) 0 := by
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
  have hrhs := hexp.mul hf_0
  have hle_ev :
      ∀ᶠ k in Filter.atTop,
        @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
          (L.evalObs k O) (fun U => L.evalObs k O (timeShiftConfig (n k) U)) ≤
        Real.exp (-Δ * ((n k : ℝ) * L.spacing k)) *
          @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
            (L.evalObs k O) (L.evalObs k O) := by
    refine (hm_gap.and (hm_decay O)).mono fun k ⟨hgap_k, hnonneg_k, hdec_k⟩ => ?_
    have hstep := hdec_k (n k)
    have hn_nonneg : (0 : ℝ) ≤ (n k : ℝ) := Nat.cast_nonneg (n k)
    have hexp_arg : -(m k) * (n k : ℝ) ≤ -Δ * ((n k : ℝ) * L.spacing k) := by
      have hmul := mul_le_mul_of_nonneg_right hgap_k hn_nonneg
      linarith
    have hexp_le : Real.exp (-(m k) * (n k : ℝ)) ≤ Real.exp (-Δ * ((n k : ℝ) * L.spacing k)) :=
      Real.exp_le_exp.mpr hexp_arg
    exact le_trans hstep (mul_le_mul_of_nonneg_right hexp_le hnonneg_k)
  exact le_of_tendsto_of_tendsto hf_t hrhs hle_ev

/-- **Gap YM-V2B02 (`Stmt_PhysicalGapTransfer_V2`)**:
    Finite-volume `SU(N)` Wilson OS connected two-point exponential decay at lattice
    rate `m k ≥ Δ · a_k` (`Δ > 0`) transfers directly to the spectral mass gap
    `HasMassGap L.Q.toQuantumTheory Δ` via dense extension and semigroup self-adjointness. -/
theorem physicalGapTransfer_V2 : Stmt_PhysicalGapTransfer_V2 := by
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
      embedded_connectedTwoPoint_decay L Δ m hm_gap hm_decay O h2t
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

/-! ## 4. Exclusion of the Discontinuous Infinite-Mass Projection Semigroup -/

/-- Strong continuity at `t = 0⁺` (`QuantumTheoryV2.T_stronglyContinuous`) together with
    non-triviality (`dim H > 1`) rules out the pathological discontinuous projection
    semigroup `T(t) = P_Ω` (`∀ t > 0, ∀ ψ ⊥ Ω, T(t) ψ = 0`). -/
theorem discontinuous_projection_excluded (Q : QuantumTheoryV2)
    (hNT : NonTrivialTheory Q.toQuantumTheory) :
    ¬ (∀ (t : ℝ), 0 < t → ∀ (ψ : Q.H), inner ℂ Q.Ω ψ = 0 → Q.T t ψ = 0) := by
  intro hproj
  obtain ⟨ψ, hψ_orth, hψ_ne⟩ := hNT
  let seq : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hseq_pos : ∀ k, 0 < seq k := fun k => by
    dsimp [seq]
    positivity
  have hseq_zero : Filter.Tendsto seq Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq_within : Filter.Tendsto seq Filter.atTop (nhdsWithin 0 (Set.Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_zero
      (Filter.Eventually.of_forall fun k => le_of_lt (hseq_pos k))
  have hT_to_psi : Filter.Tendsto (fun k => Q.T (seq k) ψ) Filter.atTop (nhds ψ) :=
    (Q.T_stronglyContinuous ψ).comp hseq_within
  have hT_eq_zero : (fun k => Q.T (seq k) ψ) = fun _ => (0 : Q.H) := by
    funext k
    exact hproj (seq k) (hseq_pos k) ψ hψ_orth
  have hT_to_zero : Filter.Tendsto (fun k => Q.T (seq k) ψ) Filter.atTop (nhds (0 : Q.H)) := by
    rw [hT_eq_zero]
    exact tendsto_const_nhds
  exact hψ_ne (tendsto_nhds_unique hT_to_psi hT_to_zero)

/-! ## 5. Gap YM-V2B03: V2 Universal Two-Loop Dimensional Transmutation -/

/-- Positivity of the one-loop RG scaling exponent `α(N) = 2 N b₀(N)` for `N ≥ 2`. -/
lemma rgExponent_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < 2 * (N : ℝ) * betaCoeff0 N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hN
  unfold betaCoeff0
  positivity

/-- Explicit two-loop dimensional transmutation scaling bounds with closed-form constants
    `c₁ = exp(-C / α)` and `c₂ = exp(C / α)` for `α = 2 N b₀(N)`. -/
theorem twoLoopDimensionalTransmutation_V2_explicit
    {N : ℕ} (L : ContinuumYangMillsLimitV2 N) :
    ∃ C : ℝ,
      let α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
      ∀ᶠ k in Filter.atTop,
        Real.exp (-C / α) * (L.beta k) ^ twoLoopExponent * Real.exp (-(L.beta k) / α) ≤
          L.spacing k ∧
        L.spacing k ≤
          Real.exp (C / α) * (L.beta k) ^ twoLoopExponent * Real.exp (-(L.beta k) / α) := by
  set α : ℝ := 2 * (N : ℝ) * betaCoeff0 N
  set γ : ℝ := twoLoopExponent
  have hα : 0 < α := rgExponent_pos L.hN
  obtain ⟨C, hC⟩ := L.asymptotic_freedom_twoloop
  refine ⟨C, hC.mono fun k hCk => ?_⟩
  have hk := abs_le.mp hCk
  have ha : 0 < L.spacing k := L.spacing_pos k
  have hβ : 0 < L.beta k := L.beta_pos k
  have hlog : Real.log (1 / L.spacing k) = -Real.log (L.spacing k) := by
    rw [one_div, Real.log_inv]
  rw [hlog] at hk
  have hlow_log :
      -C / α + γ * Real.log (L.beta k) + -(L.beta k) / α ≤ Real.log (L.spacing k) := by
    have hmul : (-C / α + γ * Real.log (L.beta k) + -(L.beta k) / α) * α ≤
        Real.log (L.spacing k) * α := by
      have hring : (-C / α + γ * Real.log (L.beta k) + -(L.beta k) / α) * α =
          -C + α * γ * Real.log (L.beta k) - L.beta k := by
        field_simp [ne_of_gt hα]
        ring
      rw [hring]
      linarith
    exact le_of_mul_le_mul_right hmul hα
  have hhigh_log :
      Real.log (L.spacing k) ≤ C / α + γ * Real.log (L.beta k) + -(L.beta k) / α := by
    have hmul : Real.log (L.spacing k) * α ≤
        (C / α + γ * Real.log (L.beta k) + -(L.beta k) / α) * α := by
      have hring : (C / α + γ * Real.log (L.beta k) + -(L.beta k) / α) * α =
          C + α * γ * Real.log (L.beta k) - L.beta k := by
        field_simp [ne_of_gt hα]
        ring
      rw [hring]
      linarith
    exact le_of_mul_le_mul_right hmul hα
  have hlow := Real.exp_le_exp.mpr hlow_log
  have hhigh := Real.exp_le_exp.mpr hhigh_log
  rw [Real.exp_log ha] at hlow hhigh
  have hrpow : Real.exp (γ * Real.log (L.beta k)) = (L.beta k) ^ γ := by
    rw [Real.rpow_def_of_pos hβ, mul_comm]
  rw [Real.exp_add, Real.exp_add, hrpow] at hlow hhigh
  exact ⟨hlow, hhigh⟩

/-- **Gap YM-V2B03 (`Stmt_TwoLoopDimensionalTransmutation_V2`)**:
    Along any two-loop asymptotically free trajectory of `ContinuumYangMillsLimitV2 N`,
    the lattice spacing `a_k` satisfies two-sided asymptotic bounds
    `c₁ · β_k^{51/121} exp(-β_k / (2 N b₀(N))) ≤ a_k ≤ c₂ · β_k^{51/121} exp(-β_k / (2 N b₀(N)))`. -/
theorem twoLoopDimensionalTransmutation_V2 : Stmt_TwoLoopDimensionalTransmutation_V2 := by
  intro N L
  obtain ⟨C, hC⟩ := twoLoopDimensionalTransmutation_V2_explicit L
  exact ⟨Real.exp (-C / (2 * (N : ℝ) * betaCoeff0 N)),
    Real.exp (C / (2 * (N : ℝ) * betaCoeff0 N)),
    Real.exp_pos _, Real.exp_pos _, hC⟩

/-! ## 6. V2 Master Bridge Synthesis: `YM-B04-V2` Implies `YangMillsMassGapSUN_V2` -/

/-- Combining `YM-V2B02` (`physicalGapTransfer_V2`) and `YM-V2B03`
    (`twoLoopDimensionalTransmutation_V2`), the unsolved V2 uniform RG bridge
    `Stmt_UniformRGMassGapBridge_V2` implies the general non-vacuous V2 Millennium
    target `YangMillsMassGapSUN_V2` with explicit mass gap `Δ = c / c₂ > 0`. -/
theorem v2_bridge_implies_massGapSUN :
    Stmt_UniformRGMassGapBridge_V2 → YangMillsMassGapSUN_V2 := by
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
  exact ⟨Δ, physicalGapTransfer_V2 L Δ m hΔ hm_phys hm_decay⟩

/-- Immediate `SU(2)` specialization of `v2_bridge_implies_massGapSUN`. -/
theorem v2_bridge_implies_massGapSU2 :
    Stmt_UniformRGMassGapBridge_V2 → YangMillsMassGapSU2_V2 := by
  intro hbridge L
  exact v2_bridge_implies_massGapSUN hbridge 2 L

end YangMillsMassGap.Research.V2ContinuumTransfer
