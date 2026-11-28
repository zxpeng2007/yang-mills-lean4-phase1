import YangMillsMassGap.Defs

/-!
# Osterwalder–Schrader Correlator Log-Convexity, Effective Mass Monotonicity, and Spectral-Gap Equivalence

This research module establishes the foundational analytic properties of Euclidean two-point
correlators and lattice effective masses for any Osterwalder–Schrader reconstructed quantum
theory `Q : QuantumTheory.{0}`:

1. **OS Correlator Log-Convexity (`Stmt_OSCorrelatorLogConvex`)**:
   For `C_φ(t) = Re ⟨φ, T(t) φ⟩` and all `s, t ≥ 0`:
   - Positivity: `0 ≤ C_φ(t)`, and
   - Midpoint log-convexity: `(C_φ(s + t))² ≤ C_φ(2 s) · C_φ(2 t)`.

2. **Monotonicity of Euclidean Effective Mass (`Stmt_EffectiveMassMonotone`)**:
   For the lattice effective mass
   `m_eff(φ, t, a) = -(1 / a) * log (S₂ᶜ(φ, t + a) / S₂ᶜ(φ, t))`,
   whenever `t ≥ 0`, `a > 0`, and the connected correlators at `t`, `t + a`, `t + 2a` are
   strictly positive, `m_eff(φ, t + a, a) ≤ m_eff(φ, t, a)`.
   This is the rigorous lattice-QCD monotonicity theorem underlying glueball mass extraction:
   excited-state contamination can only bias the finite-time effective mass upward.

3. **Spectral-Gap Equivalence (`hasMassGap_iff_effectiveMass_ge`)**:
   For every `Δ > 0`, the spectral mass gap `HasMassGap Q Δ` holds if and only if the
   Euclidean effective mass of every state is uniformly bounded below by `Δ`:
   `∀ φ, ∀ t ≥ 0, ∀ a > 0, S₂ᶜ(φ, t) > 0 → S₂ᶜ(φ, t + a) > 0 → Δ ≤ m_eff(φ, t, a)`.
-/

noncomputable section

open YangMillsMassGap

namespace YangMillsMassGap.Research.EffectiveMass

/-- Unsubtracted Euclidean two-point correlator `C_φ(t) = Re ⟨φ, T(t) φ⟩`. -/
def correlator (Q : QuantumTheory.{0}) (φ : Q.H) (t : ℝ) : ℝ :=
  (inner ℂ φ (Q.T t φ)).re

/-- **Gap YM-E01**: Osterwalder–Schrader correlator positivity and midpoint log-convexity:
    for all `s, t ≥ 0`, `0 ≤ C_φ(t)` and `(C_φ(s + t))² ≤ C_φ(2s) C_φ(2t)`. -/
def Stmt_OSCorrelatorLogConvex : Prop :=
  ∀ (Q : QuantumTheory.{0}) (φ : Q.H) (s t : ℝ),
    0 ≤ s → 0 ≤ t →
    0 ≤ correlator Q φ t ∧
    (correlator Q φ (s + t)) ^ 2 ≤ correlator Q φ (2 * s) * correlator Q φ (2 * t)

/-- Euclidean lattice effective mass at time slice `t` with temporal step `a`:
    `m_eff(φ, t, a) = -(1 / a) * log (S₂ᶜ(φ, t + a) / S₂ᶜ(φ, t))`. -/
def effectiveMass (Q : QuantumTheory.{0}) (φ : Q.H) (t a : ℝ) : ℝ :=
  -(1 / a) * Real.log (connectedTwoPoint Q φ (t + a) / connectedTwoPoint Q φ t)

/-- **Gap YM-E02**: Monotonicity of the Euclidean effective mass in Euclidean time:
    for `t ≥ 0` and `a > 0`, whenever `S₂ᶜ(φ, t)`, `S₂ᶜ(φ, t + a)`, and `S₂ᶜ(φ, t + 2a)` are
    strictly positive, `m_eff(φ, t + a, a) ≤ m_eff(φ, t, a)`. -/
def Stmt_EffectiveMassMonotone : Prop :=
  ∀ (Q : QuantumTheory.{0}) (φ : Q.H) (t a : ℝ),
    0 ≤ t → 0 < a →
    0 < connectedTwoPoint Q φ t →
    0 < connectedTwoPoint Q φ (t + a) →
    0 < connectedTwoPoint Q φ (t + 2 * a) →
    effectiveMass Q φ (t + a) a ≤ effectiveMass Q φ t a

/-! ## 1. Basic Correlator Identities & OS Midpoint Log-Convexity -/

theorem correlator_nonneg (Q : QuantumTheory.{0}) (φ : Q.H) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ correlator Q φ t :=
  Q.T_pos ht φ

theorem correlator_zero (Q : QuantumTheory.{0}) (φ : Q.H) :
    correlator Q φ 0 = ‖φ‖ ^ 2 := by
  simp only [correlator, Q.T_zero, ContinuousLinearMap.id_apply]
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

theorem correlator_add_eq_inner_re (Q : QuantumTheory.{0}) (φ : Q.H)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    correlator Q φ (s + t) = (inner ℂ (Q.T s φ) (Q.T t φ)).re := by
  dsimp only [correlator]
  rw [Q.T_add hs ht, ContinuousLinearMap.comp_apply, ← Q.T_selfAdjoint hs]

theorem correlator_two_mul_eq_norm_sq (Q : QuantumTheory.{0}) (φ : Q.H)
    {s : ℝ} (hs : 0 ≤ s) :
    correlator Q φ (2 * s) = ‖Q.T s φ‖ ^ 2 := by
  have h2 : 2 * s = s + s := by ring
  rw [h2, correlator_add_eq_inner_re Q φ hs hs, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem correlator_sq_le (Q : QuantumTheory.{0}) (φ : Q.H)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (correlator Q φ (s + t)) ^ 2 ≤ correlator Q φ (2 * s) * correlator Q φ (2 * t) := by
  rw [correlator_add_eq_inner_re Q φ hs ht,
    correlator_two_mul_eq_norm_sq Q φ hs,
    correlator_two_mul_eq_norm_sq Q φ ht]
  have habs : |(inner ℂ (Q.T s φ) (Q.T t φ)).re| ≤ ‖Q.T s φ‖ * ‖Q.T t φ‖ :=
    le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm _ _)
  have hsq : |(inner ℂ (Q.T s φ) (Q.T t φ)).re| ^ 2 ≤ (‖Q.T s φ‖ * ‖Q.T t φ‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow] at hsq
  exact hsq

/-- Shift identity: `C_φ(2s + δ) = C_{T(s)φ}(δ)` for `s, δ ≥ 0`. -/
theorem correlator_shift (Q : QuantumTheory.{0}) (φ : Q.H)
    {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ) :
    correlator Q φ (2 * s + δ) = correlator Q (Q.T s φ) δ := by
  dsimp only [correlator]
  have hsplit : 2 * s + δ = s + (δ + s) := by ring
  rw [hsplit, Q.T_add hs (add_nonneg hδ hs), ContinuousLinearMap.comp_apply,
    Q.T_add hδ hs, ContinuousLinearMap.comp_apply, ← Q.T_selfAdjoint hs]

/-- Euclidean correlators are monotonically non-increasing for `t ≥ 0`. -/
theorem correlator_antitone (Q : QuantumTheory.{0}) (φ : Q.H)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    correlator Q φ t ≤ correlator Q φ s := by
  have hs2 : 0 ≤ s / 2 := by linarith
  have hδ : 0 ≤ t - s := sub_nonneg.mpr hst
  have ht_eq : t = 2 * (s / 2) + (t - s) := by ring
  have hs_eq : s = 2 * (s / 2) := by ring
  rw [ht_eq, correlator_shift Q φ hs2 hδ]
  conv_rhs => rw [hs_eq]
  rw [correlator_two_mul_eq_norm_sq Q φ hs2]
  set ψ : Q.H := Q.T (s / 2) φ
  dsimp only [correlator]
  calc
    (inner ℂ ψ (Q.T (t - s) ψ)).re
        ≤ |(inner ℂ ψ (Q.T (t - s) ψ)).re| := le_abs_self _
    _ ≤ ‖inner ℂ ψ (Q.T (t - s) ψ)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖Q.T (t - s) ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left (Q.T_contraction hδ ψ) (norm_nonneg _)
    _ = ‖ψ‖ ^ 2 := by ring

/-! ## 2. Connected Two-Point Reduction, Positivity, and Log-Convexity -/

theorem connectedTwoPoint_eq_correlator_perp (Q : QuantumTheory.{0}) (φ : Q.H)
    {t : ℝ} (ht : 0 ≤ t) :
    connectedTwoPoint Q φ t = correlator Q (φ - (inner ℂ Q.Ω φ) • Q.Ω) t := by
  dsimp only [connectedTwoPoint, correlator]
  set c : ℂ := inner ℂ Q.Ω φ
  set φ_perp : Q.H := φ - c • Q.Ω
  have hT : Q.T t φ_perp = Q.T t φ - c • Q.Ω := by
    simp only [φ_perp, map_sub, map_smul, Q.T_vacuum ht]
  have h1 : inner ℂ Q.Ω (Q.T t φ) = c := by
    rw [← Q.T_selfAdjoint ht Q.Ω φ, Q.T_vacuum ht]
  have h2 : inner ℂ φ Q.Ω = starRingEnd ℂ c := by
    rw [← inner_conj_symm]
  have h3 : inner ℂ Q.Ω Q.Ω = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Q.norm_Ω]
    norm_num
  have hinner : inner ℂ φ_perp (Q.T t φ_perp) = inner ℂ φ (Q.T t φ) - starRingEnd ℂ c * c := by
    rw [hT]
    simp only [φ_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      h1, h2, h3, mul_one]
    ring
  rw [hinner, Complex.sub_re]
  have hcc : (starRingEnd ℂ c * c).re = ‖c‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hcc]

theorem connectedTwoPoint_of_orth (Q : QuantumTheory.{0}) {ψ : Q.H}
    (hψ : inner ℂ Q.Ω ψ = 0) (t : ℝ) :
    connectedTwoPoint Q ψ t = correlator Q ψ t := by
  simp [connectedTwoPoint, correlator, hψ]

theorem connectedTwoPoint_nonneg (Q : QuantumTheory.{0}) (φ : Q.H)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ connectedTwoPoint Q φ t := by
  rw [connectedTwoPoint_eq_correlator_perp Q φ ht]
  exact correlator_nonneg Q _ ht

theorem connectedTwoPoint_sq_le (Q : QuantumTheory.{0}) (φ : Q.H)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (connectedTwoPoint Q φ (s + t)) ^ 2 ≤
      connectedTwoPoint Q φ (2 * s) * connectedTwoPoint Q φ (2 * t) := by
  rw [connectedTwoPoint_eq_correlator_perp Q φ (add_nonneg hs ht),
    connectedTwoPoint_eq_correlator_perp Q φ (by linarith),
    connectedTwoPoint_eq_correlator_perp Q φ (by linarith)]
  exact correlator_sq_le Q _ hs ht

theorem connectedTwoPoint_antitone (Q : QuantumTheory.{0}) (φ : Q.H)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    connectedTwoPoint Q φ t ≤ connectedTwoPoint Q φ s := by
  rw [connectedTwoPoint_eq_correlator_perp Q φ (le_trans hs hst),
    connectedTwoPoint_eq_correlator_perp Q φ hs]
  exact correlator_antitone Q _ hs hst

/-! ## 3. Effective Mass Monotonicity, Non-Negativity, and Step Coarsening -/

theorem effectiveMass_antitone_step : Stmt_EffectiveMassMonotone := by
  intro Q φ t a ht ha hc0 hc1 hc2
  dsimp only [effectiveMass]
  have hsplit : t + a + a = t + 2 * a := by ring
  rw [hsplit]
  have hs1 : 0 ≤ t / 2 := by linarith
  have hs2 : 0 ≤ (t + 2 * a) / 2 := by linarith
  have hlc := connectedTwoPoint_sq_le Q φ hs1 hs2
  have hsum : t / 2 + (t + 2 * a) / 2 = t + a := by ring
  have h2s1 : 2 * (t / 2) = t := by ring
  have h2s2 : 2 * ((t + 2 * a) / 2) = t + 2 * a := by ring
  rw [hsum, h2s1, h2s2] at hlc
  have hratio :
      connectedTwoPoint Q φ (t + a) / connectedTwoPoint Q φ t ≤
        connectedTwoPoint Q φ (t + 2 * a) / connectedTwoPoint Q φ (t + a) := by
    rw [div_le_div_iff₀ hc0 hc1]
    nlinarith
  have hlog :
      Real.log (connectedTwoPoint Q φ (t + a) / connectedTwoPoint Q φ t) ≤
        Real.log (connectedTwoPoint Q φ (t + 2 * a) / connectedTwoPoint Q φ (t + a)) :=
    Real.log_le_log (div_pos hc1 hc0) hratio
  have hinv_pos : 0 < 1 / a := one_div_pos.mpr ha
  have hmul :
      (1 / a) * Real.log (connectedTwoPoint Q φ (t + a) / connectedTwoPoint Q φ t) ≤
        (1 / a) * Real.log (connectedTwoPoint Q φ (t + 2 * a) / connectedTwoPoint Q φ (t + a)) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hinv_pos)
  linarith

/-- Endpoint positivity at `t + 2a` automatically implies positivity at `t` and `t + a`,
    yielding effective mass monotonicity from a single positivity hypothesis. -/
theorem effectiveMass_antitone_of_pos_end (Q : QuantumTheory.{0}) (φ : Q.H)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (hc2 : 0 < connectedTwoPoint Q φ (t + 2 * a)) :
    effectiveMass Q φ (t + a) a ≤ effectiveMass Q φ t a := by
  have hc1 : 0 < connectedTwoPoint Q φ (t + a) :=
    lt_of_lt_of_le hc2 (connectedTwoPoint_antitone Q φ (by linarith) (by linarith))
  have hc0 : 0 < connectedTwoPoint Q φ t :=
    lt_of_lt_of_le hc1 (connectedTwoPoint_antitone Q φ ht (by linarith))
  exact effectiveMass_antitone_step Q φ t a ht ha hc0 hc1 hc2

/-- Multi-step monotonicity: `m_eff(φ, t + n a, a) ≤ m_eff(φ, t, a)` for every `n : ℕ`. -/
theorem effectiveMass_antitone_nat (Q : QuantumTheory.{0}) (φ : Q.H)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) :
    ∀ n : ℕ, 0 < connectedTwoPoint Q φ (t + ((n + 1 : ℕ) : ℝ) * a) →
      effectiveMass Q φ (t + (n : ℝ) * a) a ≤ effectiveMass Q φ t a
  | 0, _ => by simp
  | n + 1, hpos => by
    have hna : 0 ≤ t + (n : ℝ) * a := by
      have : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg n) (le_of_lt ha)
      linarith
    have h_end_eq : t + (((n + 1) + 1 : ℕ) : ℝ) * a = (t + (n : ℝ) * a) + 2 * a := by
      push_cast
      ring
    have hstep :
        effectiveMass Q φ ((t + (n : ℝ) * a) + a) a ≤ effectiveMass Q φ (t + (n : ℝ) * a) a := by
      apply effectiveMass_antitone_of_pos_end Q φ hna ha
      rw [← h_end_eq]
      exact hpos
    have hpos_prev : 0 < connectedTwoPoint Q φ (t + ((n + 1 : ℕ) : ℝ) * a) := by
      refine lt_of_lt_of_le hpos (connectedTwoPoint_antitone Q φ ?_ ?_)
      · have : 0 ≤ ((n + 1 : ℕ) : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) (le_of_lt ha)
        linarith
      · push_cast
        linarith
    have ih := effectiveMass_antitone_nat Q φ ht ha n hpos_prev
    have h_shift : t + ((n + 1 : ℕ) : ℝ) * a = (t + (n : ℝ) * a) + a := by
      push_cast
      ring
    rw [h_shift]
    exact le_trans hstep ih

/-- Positivity of the OS transfer contraction implies `m_eff(φ, t, a) ≥ 0`. -/
theorem effectiveMass_nonneg (Q : QuantumTheory.{0}) (φ : Q.H)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (hc0 : 0 < connectedTwoPoint Q φ t) (hc1 : 0 < connectedTwoPoint Q φ (t + a)) :
    0 ≤ effectiveMass Q φ t a := by
  dsimp only [effectiveMass]
  have hle : connectedTwoPoint Q φ (t + a) ≤ connectedTwoPoint Q φ t :=
    connectedTwoPoint_antitone Q φ ht (by linarith)
  have hdiv : connectedTwoPoint Q φ (t + a) / connectedTwoPoint Q φ t ≤ 1 :=
    (div_le_one hc0).mpr hle
  have hlog : Real.log (connectedTwoPoint Q φ (t + a) / connectedTwoPoint Q φ t) ≤ 0 :=
    Real.log_nonpos (le_of_lt (div_pos hc1 hc0)) hdiv
  have hinv : 0 ≤ 1 / a := le_of_lt (one_div_pos.mpr ha)
  nlinarith

/-- Temporal blocking identity: doubling the step size averages adjacent effective masses,
    `m_eff(φ, t, 2a) = (m_eff(φ, t, a) + m_eff(φ, t + a, a)) / 2`. -/
theorem effectiveMass_two_step_eq_avg (Q : QuantumTheory.{0}) (φ : Q.H)
    {t a : ℝ} (ha : 0 < a)
    (hc0 : 0 < connectedTwoPoint Q φ t)
    (hc1 : 0 < connectedTwoPoint Q φ (t + a))
    (hc2 : 0 < connectedTwoPoint Q φ (t + 2 * a)) :
    effectiveMass Q φ t (2 * a) =
      (effectiveMass Q φ t a + effectiveMass Q φ (t + a) a) / 2 := by
  dsimp only [effectiveMass]
  have hsplit : t + a + a = t + 2 * a := by ring
  rw [hsplit]
  have hprod :
      connectedTwoPoint Q φ (t + 2 * a) / connectedTwoPoint Q φ t =
        (connectedTwoPoint Q φ (t + a) / connectedTwoPoint Q φ t) *
        (connectedTwoPoint Q φ (t + 2 * a) / connectedTwoPoint Q φ (t + a)) := by
    field_simp [ne_of_gt hc0, ne_of_gt hc1]
  rw [hprod, Real.log_mul (ne_of_gt (div_pos hc1 hc0)) (ne_of_gt (div_pos hc2 hc1))]
  have ha0 : a ≠ 0 := ne_of_gt ha
  field_simp [ha0]
  ring

/-! ## 4. Spectral-Gap Equivalence via Uniform Effective Mass Lower Bounds -/

/-- Under a spectral mass gap `Δ`, connected two-point functions contract by at least
    `exp(-Δ a)` across every Euclidean time interval `[t, t + a]`. -/
theorem connectedTwoPoint_decay_of_hasMassGap (Q : QuantumTheory.{0}) {Δ : ℝ}
    (hgap : HasMassGap Q Δ) (φ : Q.H) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    connectedTwoPoint Q φ (t + a) ≤ Real.exp (-Δ * a) * connectedTwoPoint Q φ t := by
  rw [connectedTwoPoint_eq_correlator_perp Q φ (add_nonneg ht ha),
    connectedTwoPoint_eq_correlator_perp Q φ ht]
  set φ_perp : Q.H := φ - (inner ℂ Q.Ω φ) • Q.Ω
  have hperp : inner ℂ Q.Ω φ_perp = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Q.norm_Ω]
    simp
  have ht2 : 0 ≤ t / 2 := by linarith
  set ψ : Q.H := Q.T (t / 2) φ_perp
  have hψ : inner ℂ Q.Ω ψ = 0 := by
    dsimp only [ψ]
    rw [← Q.T_selfAdjoint ht2 Q.Ω φ_perp, Q.T_vacuum ht2, hperp]
  have h_lhs : correlator Q φ_perp (t + a) = correlator Q ψ a := by
    have h_eq : t + a = 2 * (t / 2) + a := by ring
    rw [h_eq, correlator_shift Q φ_perp ht2 ha]
  have h_rhs : correlator Q φ_perp t = ‖ψ‖ ^ 2 := by
    have h_eq : t = 2 * (t / 2) := by ring
    rw [h_eq, correlator_two_mul_eq_norm_sq Q φ_perp ht2]
  rw [h_lhs, h_rhs]
  dsimp only [correlator]
  have hdecay : ‖Q.T a ψ‖ ≤ Real.exp (-Δ * a) * ‖ψ‖ := hgap.2 a ha ψ hψ
  calc
    (inner ℂ ψ (Q.T a ψ)).re
        ≤ |(inner ℂ ψ (Q.T a ψ)).re| := le_abs_self _
    _ ≤ ‖inner ℂ ψ (Q.T a ψ)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖Q.T a ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (Real.exp (-Δ * a) * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left hdecay (norm_nonneg _)
    _ = Real.exp (-Δ * a) * ‖ψ‖ ^ 2 := by ring

/-- Forward implication: a spectral mass gap `Δ` bounds every effective mass from below by `Δ`. -/
theorem effectiveMass_ge_of_hasMassGap (Q : QuantumTheory.{0}) {Δ : ℝ}
    (hgap : HasMassGap Q Δ) (φ : Q.H) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (hc0 : 0 < connectedTwoPoint Q φ t) (hc1 : 0 < connectedTwoPoint Q φ (t + a)) :
    Δ ≤ effectiveMass Q φ t a := by
  dsimp only [effectiveMass]
  have hdec := connectedTwoPoint_decay_of_hasMassGap Q hgap φ ht (le_of_lt ha)
  have hdiv : connectedTwoPoint Q φ (t + a) / connectedTwoPoint Q φ t ≤ Real.exp (-Δ * a) :=
    (div_le_iff₀ hc0).mpr hdec
  have hlog :
      Real.log (connectedTwoPoint Q φ (t + a) / connectedTwoPoint Q φ t) ≤ -Δ * a := by
    have h := Real.log_le_log (div_pos hc1 hc0) hdiv
    rwa [Real.log_exp] at h
  have hinv_pos : 0 < 1 / a := one_div_pos.mpr ha
  have hmul :
      (1 / a) * Real.log (connectedTwoPoint Q φ (t + a) / connectedTwoPoint Q φ t) ≤
        (1 / a) * (-Δ * a) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hinv_pos)
  have hsimp : (1 / a) * (-Δ * a) = -Δ := by
    field_simp [ne_of_gt ha]
  linarith

/-- Converse implication: a uniform effective mass lower bound `Δ > 0` implies `HasMassGap Q Δ`. -/
theorem hasMassGap_of_effectiveMass_ge (Q : QuantumTheory.{0}) {Δ : ℝ} (hΔ : 0 < Δ)
    (heff : ∀ (φ : Q.H) (t a : ℝ), 0 ≤ t → 0 < a →
      0 < connectedTwoPoint Q φ t →
      0 < connectedTwoPoint Q φ (t + a) →
      Δ ≤ effectiveMass Q φ t a) :
    HasMassGap Q Δ := by
  refine ⟨hΔ, fun t ht ψ hψ => ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Q.T_zero]
  by_cases hT0 : ‖Q.T t ψ‖ = 0
  · rw [hT0]
    exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hT_pos : 0 < ‖Q.T t ψ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hT0)
  have hψ_pos : 0 < ‖ψ‖ := lt_of_lt_of_le hT_pos (Q.T_contraction ht ψ)
  have hc0_eq : connectedTwoPoint Q ψ 0 = ‖ψ‖ ^ 2 := by
    rw [connectedTwoPoint_of_orth Q hψ 0, correlator_zero]
  have hc2t_eq : connectedTwoPoint Q ψ (0 + 2 * t) = ‖Q.T t ψ‖ ^ 2 := by
    rw [zero_add, connectedTwoPoint_of_orth Q hψ (2 * t),
      correlator_two_mul_eq_norm_sq Q ψ ht]
  have hc0_pos : 0 < connectedTwoPoint Q ψ 0 := by
    rw [hc0_eq]
    exact sq_pos_of_pos hψ_pos
  have hc2t_pos : 0 < connectedTwoPoint Q ψ (0 + 2 * t) := by
    rw [hc2t_eq]
    exact sq_pos_of_pos hT_pos
  have hbound := heff ψ 0 (2 * t) le_rfl (by linarith) hc0_pos hc2t_pos
  dsimp only [effectiveMass] at hbound
  rw [hc0_eq, hc2t_eq] at hbound
  have h2t_pos : 0 < 2 * t := by linarith
  have hlog : Real.log (‖Q.T t ψ‖ ^ 2 / ‖ψ‖ ^ 2) ≤ -(2 * Δ * t) := by
    have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt h2t_pos)
    have hcancel :
        (2 * t) * (-(1 / (2 * t)) * Real.log (‖Q.T t ψ‖ ^ 2 / ‖ψ‖ ^ 2)) =
          -Real.log (‖Q.T t ψ‖ ^ 2 / ‖ψ‖ ^ 2) := by
      field_simp [ne_of_gt h2t_pos]
    rw [hcancel] at hmul
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos (sq_pos_of_pos hT_pos) (sq_pos_of_pos hψ_pos))] at hexp
  have hexp_sq : Real.exp (-(2 * Δ * t)) = (Real.exp (-Δ * t)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp_sq, div_le_iff₀ (sq_pos_of_pos hψ_pos)] at hexp
  have hsq : ‖Q.T t ψ‖ ^ 2 ≤ (Real.exp (-Δ * t) * ‖ψ‖) ^ 2 := by
    rw [mul_pow]
    exact hexp
  have h_rhs_nonneg : 0 ≤ Real.exp (-Δ * t) * ‖ψ‖ :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (Q.T t ψ)]

/-- **Spectral-Gap / Effective-Mass Equivalence**:
    For any `Δ > 0`, a quantum theory `Q` has spectral mass gap `Δ` if and only if
    every positive Euclidean effective mass satisfies `m_eff(φ, t, a) ≥ Δ`. -/
theorem hasMassGap_iff_effectiveMass_ge (Q : QuantumTheory.{0}) {Δ : ℝ} (hΔ : 0 < Δ) :
    HasMassGap Q Δ ↔
      ∀ (φ : Q.H) (t a : ℝ), 0 ≤ t → 0 < a →
        0 < connectedTwoPoint Q φ t →
        0 < connectedTwoPoint Q φ (t + a) →
        Δ ≤ effectiveMass Q φ t a :=
  ⟨fun hgap φ _ _ ht ha hc0 hc1 => effectiveMass_ge_of_hasMassGap Q hgap φ ht ha hc0 hc1,
   fun heff => hasMassGap_of_effectiveMass_ge Q hΔ heff⟩

end YangMillsMassGap.Research.EffectiveMass
