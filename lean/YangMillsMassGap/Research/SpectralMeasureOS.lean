import YangMillsMassGap.Defs
import YangMillsMassGap.Research.EffectiveMass
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mass Gap ⇔ Connected-Correlator Decay, Single-Time Lifting, and the Effective-Mass Bound

For an Osterwalder–Schrader reconstructed theory `Q : QuantumTheoryV2` with transfer
semigroup `T(t)`, write `φ = ⟨Ω, φ⟩ Ω + ψ` with `ψ ⊥ Ω`. Since `T(t)` is self-adjoint and
fixes `Ω`, the connected two-point function satisfies
`S₂ᶜ(φ, 2s) = ‖T(s) ψ‖²` and `S₂ᶜ(φ, 0) = ‖ψ‖²`.

1. `Stmt_MassGapCorrelatorEquiv` (gap YM-SP01):
   (a) `HasMassGap Q Δ ↔ ∀ φ, ∀ t ≥ 0, S₂ᶜ(φ, t) ≤ e^{-Δ t} S₂ᶜ(φ, 0)`;
   (b) single-time lifting: the contraction bound at one time `t₀ > 0` on `Ω⊥` already
       implies the full mass gap `HasMassGap Q Δ` (proof: halving via Cauchy–Schwarz,
       additivity via the semigroup law, dyadic approximation from below plus the
       contraction property; no continuity is needed);
   (c) non-emptiness: for every `m > 0` there is a `QuantumTheoryV2` with the explicit
       transfer semigroup `T(t) x = e^{-mt} x + (1 - e^{-mt}) ⟨Ω, x⟩ Ω` (pinned), which
       is non-trivial and has mass gap exactly `m`.
2. `Stmt_EffectiveMassUpperBound` (gap YM-SP02): every positive connected correlator at a
   time `t₀ > 0` gives the upper bound `Δ ≤ -(1/t₀) log (S₂ᶜ(ψ, t₀) / S₂ᶜ(ψ, 0))` for every
   mass gap `Δ` (the logarithm's argument lies in `(0, 1]`), and the bound is attained in
   the explicit two-level model.

The spatial translation group `U_space` is not used in any hypothesis.
-/

noncomputable section

open YangMillsMassGap
open YangMillsMassGap.Research.EffectiveMass

namespace YangMillsMassGap.Research.SpectralMeasureOS

/-- **Gap YM-SP01**: mass gap ⇔ connected-correlator decay; single-time lifting;
    explicit non-trivial gapped model with pinned transfer semigroup. -/
def Stmt_MassGapCorrelatorEquiv : Prop :=
  (∀ (Q : QuantumTheoryV2) (Δ : ℝ), 0 < Δ →
    (HasMassGap Q.toQuantumTheory Δ ↔
      ∀ (φ : Q.H) (t : ℝ), 0 ≤ t →
        connectedTwoPoint Q.toQuantumTheory φ t ≤
          Real.exp (-Δ * t) * connectedTwoPoint Q.toQuantumTheory φ 0) ∧
    (∀ t₀ : ℝ, 0 < t₀ →
      ((∀ ψ : Q.H, inner ℂ Q.Ω ψ = 0 → ‖Q.T t₀ ψ‖ ≤ Real.exp (-Δ * t₀) * ‖ψ‖) ↔
        HasMassGap Q.toQuantumTheory Δ))) ∧
  (∀ m : ℝ, 0 < m → ∃ Q : QuantumTheoryV2,
    (∀ (t : ℝ) (x : Q.H), 0 ≤ t →
      Q.T t x = (Real.exp (-m * t) : ℂ) • x +
        (1 - (Real.exp (-m * t) : ℂ)) • (inner ℂ Q.Ω x • Q.Ω)) ∧
    NonTrivialTheory Q.toQuantumTheory ∧
    HasMassGap Q.toQuantumTheory m ∧
    ∀ Δ : ℝ, HasMassGap Q.toQuantumTheory Δ → Δ ≤ m)

/-- **Gap YM-SP02**: effective-mass upper bound on every mass gap, with sharpness in the
    explicit two-level model (pinned transfer semigroup). -/
def Stmt_EffectiveMassUpperBound : Prop :=
  (∀ (Q : QuantumTheoryV2) (ψ : Q.H) (t₀ : ℝ),
    NonTrivialTheory Q.toQuantumTheory → 0 < t₀ →
    0 < connectedTwoPoint Q.toQuantumTheory ψ t₀ →
    0 < connectedTwoPoint Q.toQuantumTheory ψ 0 ∧
    connectedTwoPoint Q.toQuantumTheory ψ t₀ ≤ connectedTwoPoint Q.toQuantumTheory ψ 0 ∧
    ∀ Δ : ℝ, HasMassGap Q.toQuantumTheory Δ →
      Δ ≤ -(1 / t₀) * Real.log (connectedTwoPoint Q.toQuantumTheory ψ t₀ /
        connectedTwoPoint Q.toQuantumTheory ψ 0)) ∧
  (∀ m : ℝ, 0 < m → ∃ Q : QuantumTheoryV2,
    (∀ (t : ℝ) (x : Q.H), 0 ≤ t →
      Q.T t x = (Real.exp (-m * t) : ℂ) • x +
        (1 - (Real.exp (-m * t) : ℂ)) • (inner ℂ Q.Ω x • Q.Ω)) ∧
    NonTrivialTheory Q.toQuantumTheory ∧
    HasMassGap Q.toQuantumTheory m ∧
    ∀ (ψ : Q.H) (t₀ : ℝ), inner ℂ Q.Ω ψ = 0 → ψ ≠ 0 → 0 < t₀ →
      0 < connectedTwoPoint Q.toQuantumTheory ψ t₀ ∧
      -(1 / t₀) * Real.log (connectedTwoPoint Q.toQuantumTheory ψ t₀ /
        connectedTwoPoint Q.toQuantumTheory ψ 0) = m)

/-! ## 1. Elementary helpers -/

lemma inner_self_ofReal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

lemma le_of_sq_le_sq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb (by norm_num)).mp h

lemma orth_T (Q : QuantumTheory.{0}) {s : ℝ} (hs : 0 ≤ s) {ψ : Q.H}
    (hψ : inner ℂ Q.Ω ψ = 0) : inner ℂ Q.Ω (Q.T s ψ) = 0 := by
  rw [← Q.T_selfAdjoint hs, Q.T_vacuum hs, hψ]

/-- The single-time contraction property on `Ω⊥`. -/
def GapAt (Q : QuantumTheory.{0}) (Δ s : ℝ) : Prop :=
  ∀ ψ : Q.H, inner ℂ Q.Ω ψ = 0 → ‖Q.T s ψ‖ ≤ Real.exp (-Δ * s) * ‖ψ‖

lemma gapAt_zero (Q : QuantumTheory.{0}) (Δ : ℝ) : GapAt Q Δ 0 := by
  intro ψ _
  simp [Q.T_zero]

lemma gapAt_add (Q : QuantumTheory.{0}) {Δ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : GapAt Q Δ a) (hB : GapAt Q Δ b) : GapAt Q Δ (a + b) := by
  intro ψ hψ
  rw [Q.T_add ha hb, ContinuousLinearMap.comp_apply]
  have h1 := hA (Q.T b ψ) (orth_T Q hb hψ)
  have h2 := hB ψ hψ
  have he : Real.exp (-Δ * (a + b)) = Real.exp (-Δ * a) * Real.exp (-Δ * b) := by
    rw [← Real.exp_add]; ring_nf
  rw [he, mul_assoc]
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))

lemma gapAt_half (Q : QuantumTheory.{0}) {Δ s : ℝ} (hs : 0 ≤ s)
    (h2 : GapAt Q Δ (2 * s)) : GapAt Q Δ s := by
  intro ψ hψ
  have hsq : ‖Q.T s ψ‖ ^ 2 = (inner ℂ ψ (Q.T (2 * s) ψ)).re := by
    have := correlator_two_mul_eq_norm_sq Q ψ hs
    simp only [correlator] at this
    exact this.symm
  have hb := h2 ψ hψ
  have hcs : (inner ℂ ψ (Q.T (2 * s) ψ)).re ≤ ‖ψ‖ * ‖Q.T (2 * s) ψ‖ :=
    le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  have he : Real.exp (-Δ * (2 * s)) = Real.exp (-Δ * s) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  apply le_of_sq_le_sq' (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  rw [hsq]
  calc (inner ℂ ψ (Q.T (2 * s) ψ)).re ≤ ‖ψ‖ * ‖Q.T (2 * s) ψ‖ := hcs
    _ ≤ ‖ψ‖ * (Real.exp (-Δ * (2 * s)) * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = (Real.exp (-Δ * s) * ‖ψ‖) ^ 2 := by rw [he]; ring

lemma gapAt_dyadic (Q : QuantumTheory.{0}) {Δ t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h : GapAt Q Δ t₀) : ∀ n : ℕ, GapAt Q Δ (t₀ * (1 / 2) ^ n)
  | 0 => by simpa using h
  | n + 1 => by
    apply gapAt_half Q (by positivity)
    have : 2 * (t₀ * (1 / 2) ^ (n + 1)) = t₀ * (1 / 2) ^ n := by ring
    rw [this]
    exact gapAt_dyadic Q ht₀ h n

lemma gapAt_nat_mul (Q : QuantumTheory.{0}) {Δ δ : ℝ} (hδ : 0 ≤ δ)
    (h : GapAt Q Δ δ) : ∀ k : ℕ, GapAt Q Δ ((k : ℝ) * δ)
  | 0 => by simpa using gapAt_zero Q Δ
  | k + 1 => by
    have : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
    rw [this]
    exact gapAt_add Q (mul_nonneg (Nat.cast_nonneg _) hδ) hδ (gapAt_nat_mul Q hδ h k) h

/-- **Single-time lifting**: the bound at one time `t₀ > 0` propagates to every `s ≥ 0`. -/
theorem gapAt_all_of_gapAt (Q : QuantumTheory.{0}) {Δ t₀ : ℝ} (hΔ : 0 ≤ Δ) (ht₀ : 0 < t₀)
    (h : GapAt Q Δ t₀) {s : ℝ} (hs : 0 ≤ s) : GapAt Q Δ s := by
  intro ψ hψ
  -- for every `n`, `‖T s ψ‖ ≤ (e^{-Δ s} ‖ψ‖) e^{Δ δ_n}` with `δ_n = t₀ / 2ⁿ`
  have key : ∀ n : ℕ, ‖Q.T s ψ‖ ≤
      (Real.exp (-Δ * s) * ‖ψ‖) * Real.exp (Δ * (t₀ * (1 / 2) ^ n)) := by
    intro n
    set δ : ℝ := t₀ * (1 / 2) ^ n with hδdef
    have hδ : 0 < δ := by positivity
    set k : ℕ := ⌊s / δ⌋₊
    have hk1 : (k : ℝ) * δ ≤ s := by
      have := Nat.floor_le (div_nonneg hs hδ.le)
      calc (k : ℝ) * δ ≤ (s / δ) * δ := mul_le_mul_of_nonneg_right this hδ.le
        _ = s := by field_simp
    have hk2 : s < (k : ℝ) * δ + δ := by
      have := Nat.lt_floor_add_one (s / δ)
      have h' : s / δ * δ < ((k : ℝ) + 1) * δ := mul_lt_mul_of_pos_right this hδ
      rw [div_mul_cancel₀ _ hδ.ne'] at h'
      linarith
    have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hgk := gapAt_nat_mul Q hδ.le (gapAt_dyadic Q ht₀.le h n) k ψ hψ
    have hsplit : s = (s - (k : ℝ) * δ) + (k : ℝ) * δ := by ring
    have hT : Q.T s ψ = Q.T (s - (k : ℝ) * δ) (Q.T ((k : ℝ) * δ) ψ) := by
      conv_lhs => rw [hsplit]
      rw [Q.T_add (by linarith) hkδ, ContinuousLinearMap.comp_apply]
    have hc : ‖Q.T s ψ‖ ≤ ‖Q.T ((k : ℝ) * δ) ψ‖ := by
      rw [hT]; exact Q.T_contraction (by linarith) _
    have hexp : Real.exp (-Δ * ((k : ℝ) * δ)) ≤ Real.exp (-Δ * s) * Real.exp (Δ * δ) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc ‖Q.T s ψ‖ ≤ ‖Q.T ((k : ℝ) * δ) ψ‖ := hc
      _ ≤ Real.exp (-Δ * ((k : ℝ) * δ)) * ‖ψ‖ := hgk
      _ ≤ (Real.exp (-Δ * s) * Real.exp (Δ * δ)) * ‖ψ‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = (Real.exp (-Δ * s) * ‖ψ‖) * Real.exp (Δ * δ) := by ring
  have hlim : Filter.Tendsto
      (fun n : ℕ => (Real.exp (-Δ * s) * ‖ψ‖) * Real.exp (Δ * (t₀ * (1 / 2) ^ n)))
      Filter.atTop (nhds (Real.exp (-Δ * s) * ‖ψ‖)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 := ((h0.const_mul t₀).const_mul Δ)
    have h2 := (Real.continuous_exp.tendsto _).comp h1
    have h3 := h2.const_mul (Real.exp (-Δ * s) * ‖ψ‖)
    simpa using h3
  exact ge_of_tendsto' hlim key

/-! ## 2. Part (a): mass gap ⇔ connected-correlator decay -/

theorem hasMassGap_iff_connected_decay (Q : QuantumTheory.{0}) {Δ : ℝ} (hΔ : 0 < Δ) :
    HasMassGap Q Δ ↔
      ∀ (φ : Q.H) (t : ℝ), 0 ≤ t →
        connectedTwoPoint Q φ t ≤ Real.exp (-Δ * t) * connectedTwoPoint Q φ 0 := by
  constructor
  · intro hgap φ t ht
    have := connectedTwoPoint_decay_of_hasMassGap Q hgap φ (le_refl 0) ht
    simpa using this
  · intro hdec
    refine ⟨hΔ, fun t ht ψ hψ => ?_⟩
    have h := hdec ψ (2 * t) (by linarith)
    rw [connectedTwoPoint_of_orth Q hψ, connectedTwoPoint_of_orth Q hψ,
      correlator_two_mul_eq_norm_sq Q ψ ht, correlator_zero] at h
    have he : Real.exp (-Δ * (2 * t)) = Real.exp (-Δ * t) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [he] at h
    apply le_of_sq_le_sq' (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    rw [mul_pow]; exact h

/-! ## 3. The explicit two-level gapped model -/

section Model

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `T(t) = e^{-mt} · id + (1 - e^{-mt}) |Ω⟩⟨Ω|`. -/
def gapOp (Ω : H) (m t : ℝ) : H →L[ℂ] H :=
  (Real.exp (-m * t) : ℂ) • ContinuousLinearMap.id ℂ H +
    (1 - (Real.exp (-m * t) : ℂ)) • (innerSL ℂ Ω).smulRight Ω

lemma gapOp_apply (Ω : H) (m t : ℝ) (x : H) :
    gapOp Ω m t x = (Real.exp (-m * t) : ℂ) • x +
      (1 - (Real.exp (-m * t) : ℂ)) • (inner ℂ Ω x • Ω) := by
  simp [gapOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

variable {Ω : H} (hΩ : ‖Ω‖ = 1)
include hΩ

lemma inner_Ω_Ω : inner ℂ Ω Ω = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, hΩ]; norm_num

lemma inner_Ω_gapOp (m t : ℝ) (x : H) : inner ℂ Ω (gapOp Ω m t x) = inner ℂ Ω x := by
  rw [gapOp_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_Ω_Ω hΩ]
  ring

lemma gapOp_add (m s t : ℝ) : gapOp Ω m (s + t) = (gapOp Ω m s).comp (gapOp Ω m t) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, gapOp_apply Ω m s, inner_Ω_gapOp hΩ, gapOp_apply,
    gapOp_apply]
  have he : (Real.exp (-m * (s + t)) : ℂ) =
      (Real.exp (-m * s) : ℂ) * (Real.exp (-m * t) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  rw [he]
  simp only [smul_add, smul_smul]
  module

lemma gapOp_vacuum (m t : ℝ) : gapOp Ω m t Ω = Ω := by
  rw [gapOp_apply, inner_Ω_Ω hΩ, one_smul, ← add_smul]
  simp

omit hΩ in
lemma gapOp_selfAdjoint (m t : ℝ) (x y : H) :
    inner ℂ (gapOp Ω m t x) y = inner ℂ x (gapOp Ω m t y) := by
  rw [gapOp_apply, gapOp_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_sub,
    map_one, Complex.conj_ofReal]
  rw [← inner_conj_symm Ω x, ← inner_conj_symm Ω y]
  simp only [inner_conj_symm]
  rw [← inner_conj_symm x Ω]
  ring

omit hΩ in
lemma inner_gapOp_self (m t : ℝ) (x : H) :
    inner ℂ x (gapOp Ω m t x) =
      ((Real.exp (-m * t) * ‖x‖ ^ 2 + (1 - Real.exp (-m * t)) * ‖inner ℂ Ω x‖ ^ 2 : ℝ) : ℂ) := by
  rw [gapOp_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_self_ofReal, ← inner_conj_symm x Ω, Complex.mul_conj']
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_pow]

lemma norm_inner_Ω_le (x : H) : ‖inner ℂ Ω x‖ ≤ ‖x‖ := by
  have := norm_inner_le_norm (𝕜 := ℂ) Ω x
  rwa [hΩ, one_mul] at this

omit hΩ in
lemma gapOp_pos {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (x : H) :
    0 ≤ (inner ℂ x (gapOp Ω m t x)).re := by
  rw [inner_gapOp_self, Complex.ofReal_re]
  have h1 : Real.exp (-m * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h0 := Real.exp_pos (-m * t)
  positivity

lemma gapOp_contraction {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (x : H) :
    ‖gapOp Ω m t x‖ ≤ ‖x‖ := by
  have hsq : ‖gapOp Ω m t x‖ ^ 2 = (inner ℂ x (gapOp Ω m (t + t) x)).re := by
    rw [gapOp_add hΩ, ContinuousLinearMap.comp_apply, ← gapOp_selfAdjoint,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [inner_gapOp_self, Complex.ofReal_re] at hsq
  have h1 : Real.exp (-m * (t + t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h0 := Real.exp_pos (-m * (t + t))
  have hc := norm_inner_Ω_le hΩ x
  have hc2 : ‖inner ℂ Ω x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  apply le_of_sq_le_sq' (norm_nonneg _) (norm_nonneg _)
  rw [hsq]
  nlinarith

omit hΩ in
lemma gapOp_orth (m t : ℝ) {ψ : H} (hψ : inner ℂ Ω ψ = 0) :
    gapOp Ω m t ψ = (Real.exp (-m * t) : ℂ) • ψ := by
  rw [gapOp_apply, hψ]; simp

omit hΩ in
lemma gapOp_continuous (m : ℝ) (x : H) : Continuous (fun t : ℝ => gapOp Ω m t x) := by
  simp only [gapOp_apply]
  fun_prop

omit hΩ in
/-- The explicit two-level `QuantumTheoryV2` with mass gap `m` (trivial spatial group). -/
def twoLevelTheory (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) (hΩ : ‖Ω‖ = 1) (m : ℝ) (hm : 0 ≤ m) : QuantumTheoryV2 where
  H := H
  Ω := Ω
  norm_Ω := hΩ
  T := fun t => gapOp Ω m t
  T_zero := by
    ext x; rw [gapOp_apply]; simp
  T_add := fun _ _ => gapOp_add hΩ m _ _
  T_vacuum := fun _ => gapOp_vacuum hΩ m _
  T_selfAdjoint := fun _ x y => gapOp_selfAdjoint m _ x y
  T_pos := fun ht x => gapOp_pos hm ht x
  T_contraction := fun ht x => gapOp_contraction hΩ hm ht x
  T_stronglyContinuous := by
    intro x
    have h := (gapOp_continuous (Ω := Ω) m x).tendsto 0
    have h0 : gapOp Ω m 0 x = x := by rw [gapOp_apply]; simp
    rw [h0] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  U_space := fun _ => ContinuousLinearMap.id ℂ H
  U_space_zero := rfl
  U_space_add := fun _ _ => rfl
  U_space_isometry := fun _ _ => rfl
  U_space_vacuum := fun _ => rfl
  U_space_comm_T := fun _ _ _ => rfl

end Model

/-- The concrete model on `ℂ² = EuclideanSpace ℂ (Fin 2)`, vacuum `e₀`. -/
def modelC2 (m : ℝ) (hm : 0 ≤ m) : QuantumTheoryV2 :=
  twoLevelTheory (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace.single 0 1)
    ((EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0) m hm

lemma modelC2_T (m : ℝ) (hm : 0 ≤ m) (t : ℝ) (x : (modelC2 m hm).H) :
    (modelC2 m hm).T t x = (Real.exp (-m * t) : ℂ) • x +
      (1 - (Real.exp (-m * t) : ℂ)) • (inner ℂ (modelC2 m hm).Ω x • (modelC2 m hm).Ω) :=
  gapOp_apply _ m t x

lemma modelC2_orth_T (m : ℝ) (hm : 0 ≤ m) (t : ℝ) {ψ : (modelC2 m hm).H}
    (hψ : inner ℂ (modelC2 m hm).Ω ψ = 0) :
    (modelC2 m hm).T t ψ = (Real.exp (-m * t) : ℂ) • ψ := by
  rw [modelC2_T, hψ]; simp

lemma modelC2_norm_orth_T (m : ℝ) (hm : 0 ≤ m) (t : ℝ) {ψ : (modelC2 m hm).H}
    (hψ : inner ℂ (modelC2 m hm).Ω ψ = 0) :
    ‖(modelC2 m hm).T t ψ‖ = Real.exp (-m * t) * ‖ψ‖ := by
  rw [modelC2_orth_T m hm t hψ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

lemma modelC2_nonTrivial (m : ℝ) (hm : 0 ≤ m) :
    NonTrivialTheory (modelC2 m hm).toQuantumTheory := by
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have hne : (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h
    have := hon.1 1
    simp only at this
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact ⟨EuclideanSpace.single 1 1, hon.2 (by decide), hne⟩

lemma modelC2_hasMassGap {m : ℝ} (hm : 0 < m) :
    HasMassGap (modelC2 m hm.le).toQuantumTheory m :=
  ⟨hm, fun t _ _ hψ => le_of_eq (modelC2_norm_orth_T m hm.le t hψ)⟩

lemma modelC2_gap_le {m : ℝ} (hm : 0 ≤ m) {Δ : ℝ}
    (h : HasMassGap (modelC2 m hm).toQuantumTheory Δ) : Δ ≤ m := by
  obtain ⟨ψ, hψ, hψ0⟩ := modelC2_nonTrivial m hm
  have hb := h.2 1 zero_le_one ψ hψ
  rw [modelC2_norm_orth_T m hm 1 hψ] at hb
  have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
  have he : Real.exp (-m * 1) ≤ Real.exp (-Δ * 1) := le_of_mul_le_mul_right hb hpos
  have := Real.exp_le_exp.mp he
  linarith

lemma modelC2_connected (m : ℝ) (hm : 0 ≤ m) {ψ : (modelC2 m hm).H}
    (hψ : inner ℂ (modelC2 m hm).Ω ψ = 0) (t : ℝ) :
    connectedTwoPoint (modelC2 m hm).toQuantumTheory ψ t = Real.exp (-m * t) * ‖ψ‖ ^ 2 := by
  rw [connectedTwoPoint_of_orth _ hψ]
  simp only [correlator]
  rw [modelC2_orth_T m hm t hψ, inner_smul_right, inner_self_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-! ## 4. Main theorems -/

theorem massGapCorrelatorEquiv : Stmt_MassGapCorrelatorEquiv := by
  refine ⟨fun Q Δ hΔ => ⟨hasMassGap_iff_connected_decay Q.toQuantumTheory hΔ,
    fun t₀ ht₀ => ⟨fun h => ⟨hΔ, fun s hs => gapAt_all_of_gapAt Q.toQuantumTheory hΔ.le ht₀ h hs⟩,
      fun h => h.2 t₀ ht₀.le⟩⟩, fun m hm => ?_⟩
  refine ⟨modelC2 m hm.le, fun t x _ => modelC2_T m hm.le t x, modelC2_nonTrivial m hm.le,
    modelC2_hasMassGap hm, fun Δ h => modelC2_gap_le hm.le h⟩

theorem effectiveMassUpperBound : Stmt_EffectiveMassUpperBound := by
  refine ⟨fun Q ψ t₀ _ ht₀ hpos => ?_, fun m hm => ?_⟩
  · have hle : connectedTwoPoint Q.toQuantumTheory ψ t₀ ≤
        connectedTwoPoint Q.toQuantumTheory ψ 0 :=
      connectedTwoPoint_antitone Q.toQuantumTheory ψ (le_refl 0) ht₀.le
    have h0 : 0 < connectedTwoPoint Q.toQuantumTheory ψ 0 := lt_of_lt_of_le hpos hle
    refine ⟨h0, hle, fun Δ hgap => ?_⟩
    have := effectiveMass_ge_of_hasMassGap Q.toQuantumTheory hgap ψ (le_refl 0) ht₀ h0
      (by simpa using hpos)
    simpa [effectiveMass] using this
  · refine ⟨modelC2 m hm.le, fun t x _ => modelC2_T m hm.le t x, modelC2_nonTrivial m hm.le,
      modelC2_hasMassGap hm, fun ψ t₀ hψ hψ0 ht₀ => ?_⟩
    have hn : 0 < ‖ψ‖ ^ 2 := by
      have : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
      positivity
    rw [modelC2_connected m hm.le hψ, modelC2_connected m hm.le hψ]
    refine ⟨mul_pos (Real.exp_pos _) hn, ?_⟩
    rw [mul_zero, Real.exp_zero, one_mul, mul_div_cancel_right₀ _ hn.ne', Real.log_exp]
    field_simp

end YangMillsMassGap.Research.SpectralMeasureOS
