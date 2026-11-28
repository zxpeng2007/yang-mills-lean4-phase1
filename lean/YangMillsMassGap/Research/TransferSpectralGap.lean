import YangMillsMassGap.Defs
import YangMillsMassGap.Research.MultiSlabTransfer
import YangMillsMassGap.Research.OSTransferMatrix
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Compact

/-!
# All-Coupling Finite-Volume Perron–Frobenius Existence & Sharp Spectral Gap (`YM-W501`)

This module proves `Stmt_FiniteVolumeAllCouplingSpectralGap` for the symmetric lattice Wilson
transfer operator `MultiSlabTransfer.transferOp N β Ls` for every `N ≥ 2`, `β ≥ 0`, `Ls ≥ 1`
(closing Red-Team Finding `RT4-3`), completely bypassing infinite-dimensional compact spectral
theory:

1. **Positive semidefiniteness**: `0 ≤ (∫ A, star (f A) * transferOp N β Ls f A ∂μ).re` via
   `OSCompletion.fullExpWilsonRP_integral` and the exact kernel factorization
   `K(A, B) = w(A) w(B) exp((β / N) ∑_l Re Tr(A_l B_l⁻¹))`.
2. **Exact spatial-action cancellation in the cross-ratio**:
   `K(A, B) * K(A', B') ≤ exp(4 β |sliceLinks Ls|) * (K(A, B') * K(A', B))`.
3. **Birkhoff–Hopf projective contraction & Perron–Frobenius ground state**:
   On the complete oscillation metric space `OscSpace (SliceConfig N Ls) (fun _ => 1)`, the
   projective map `Φ(u)(A) = log ((T e^u)(A) / (T e^u)(1))` is a contraction with factor
   `τ = Real.tanh (β * |sliceLinks Ls|) < 1`. Applying `ContractingWith.exists_fixedPoint` yields
   a continuous strictly positive unit-`L²` ground state `φ₀` and eigenvalue `lam₀ ∈ (0, 1]` with
   `transferOp φ₀ = lam₀ φ₀`; combining kernel and Haar invariance with
   `MultiSlabTransfer.transferOp_ground_state_unique_real` yields exact 3D gauge invariance
   `φ₀ (sliceGaugeAct h A) = φ₀ A`.
4. **Sharp all-coupling finite-volume `L²` spectral gap**:
   Passing to the Doob `h`-transformed symmetric Markov kernel
   `p(A, B) = K(A, B) / (lam₀ φ₀(A) φ₀(B))` with stationary weight `φ₀²`, the exact algebraic
   Dobrushin identity `(k - 1)/(k + 1) - (k² m - 1)(1 - m)/((k² - 1) m) = (k m - 1)²/((k² - 1) m)`
   gives `osc (P g) ≤ τ * osc g`. Applying `OSTransferMatrix.norm_le_of_bounded_moments` to
   `τ⁻¹ • P` on the `IsOpenPosMeasure`-definite weighted inner product space yields
   `∫ ‖transferOp f A‖² ∂μ ≤ (lam₀ * τ)² * ∫ ‖f A‖² ∂μ` for all `f ⊥ φ₀`.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open YangMillsMassGap MeasureTheory Topology Filter

namespace YangMillsMassGap.Research.TransferSpectralGap

/-! ## 1. Elementary Hyperbolic, Birkhoff, and Dobrushin Inequalities -/

lemma tanh_eq_exp_ratio (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq]
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hd1 : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hd2 : Real.exp (2 * x) + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hd1 hd2]
  have h3 : Real.exp (-x) * (Real.exp x * Real.exp x) = Real.exp x := by
    calc Real.exp (-x) * (Real.exp x * Real.exp x)
        = (Real.exp x * Real.exp (-x)) * Real.exp x := by ring
      _ = 1 * Real.exp x := by rw [h2]
      _ = Real.exp x := one_mul _
  have h4 : Real.exp (2 * x) * Real.exp (-x) = Real.exp x := by
    rw [h1]
    calc Real.exp x * Real.exp x * Real.exp (-x)
        = Real.exp x * (Real.exp x * Real.exp (-x)) := by ring
      _ = Real.exp x * 1 := by rw [h2]
      _ = Real.exp x := mul_one _
  nlinarith

lemma tanh_nonneg_and_lt_one {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.tanh x ∧ Real.tanh x < 1 := by
  rw [tanh_eq_exp_ratio]
  have he : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
  have hd : 0 < Real.exp (2 * x) + 1 := by positivity
  refine ⟨div_nonneg (by linarith) hd.le, ?_⟩
  rw [div_lt_one hd]
  linarith

/-- 1D scalar Birkhoff inequality: for `k ≥ 1` and `t ≥ 1`,
    `log ((t * k + 1) / (t + k)) ≤ ((k - 1) / (k + 1)) * log t`. -/
lemma log_birkhoff_ratio_le {k t : ℝ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    Real.log ((t * k + 1) / (t + k)) ≤ ((k - 1) / (k + 1)) * Real.log t := by
  let g : ℝ → ℝ := fun x =>
    Real.log (x * k + 1) - Real.log (x + k) - ((k - 1) / (k + 1)) * Real.log x
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt g (k / (x * k + 1) - 1 / (x + k) - ((k - 1) / (k + 1)) * x⁻¹) x := by
    intro x hx
    have h1 : x * k + 1 ≠ 0 := by nlinarith
    have h2 : x + k ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun y => Real.log (y * k + 1)) (k / (x * k + 1)) x := by
      have hlin : HasDerivAt (fun y => y * k + 1) k x := by
        simpa using ((hasDerivAt_id x).mul_const k).add_const (1 : ℝ)
      exact hlin.log h1
    have hd2 : HasDerivAt (fun y => Real.log (y + k)) (1 / (x + k)) x := by
      have hlin : HasDerivAt (fun y => y + k) 1 x := (hasDerivAt_id x).add_const k
      exact hlin.log h2
    have hd3 : HasDerivAt (fun y => ((k - 1) / (k + 1)) * Real.log y)
        (((k - 1) / (k + 1)) * x⁻¹) x :=
      (Real.hasDerivAt_log hx.ne').const_mul _
    exact (hd1.sub hd2).sub hd3
  have hcont : ContinuousOn g (Set.Ici (1 : ℝ)) := by
    intro x hx
    exact (hderiv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (1 : ℝ))) := by
    intro x hx
    rw [interior_Ici] at hx
    exact (hderiv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ x ∈ interior (Set.Ici (1 : ℝ)), deriv g x ≤ 0 := by
    intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    rw [(hderiv x hxpos).deriv]
    have h1 : 0 < x * k + 1 := by nlinarith
    have h2 : 0 < x + k := by linarith
    have h3 : 0 < k + 1 := by linarith
    have hEq : k / (x * k + 1) - 1 / (x + k) - ((k - 1) / (k + 1)) * x⁻¹ =
        -(k * (k - 1) * (x - 1) ^ 2) / ((x * k + 1) * (x + k) * (k + 1) * x) := by
      field_simp [h1.ne', h2.ne', h3.ne', hxpos.ne']
      ring
    rw [hEq]
    have hnum : 0 ≤ k * (k - 1) * (x - 1) ^ 2 := by
      have hk0 : 0 ≤ k := by linarith
      have hk1 : 0 ≤ k - 1 := by linarith
      exact mul_nonneg (mul_nonneg hk0 hk1) (sq_nonneg _)
    have hden : 0 < (x * k + 1) * (x + k) * (k + 1) * x := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le
  have hanti : AntitoneOn g (Set.Ici (1 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1) hcont hdiff hnonpos
  have hle : g t ≤ g 1 := hanti Set.self_mem_Ici ht ht
  have hg1 : g 1 = 0 := by
    simp only [g, one_mul, Real.log_one, mul_zero, sub_zero]
    rw [add_comm (1 : ℝ) k, sub_self]
  have hgt : g t = Real.log ((t * k + 1) / (t + k)) - ((k - 1) / (k + 1)) * Real.log t := by
    simp only [g]
    have h1 : t * k + 1 ≠ 0 := by nlinarith
    have h2 : t + k ≠ 0 := by linarith
    rw [Real.log_div h1 h2]
  linarith

/-- Homogeneous 4-point Birkhoff extremal inequality avoiding any division by `p₁` or `p₂`. -/
lemma birkhoff_four_point_ineq {p₁ q₁ p₂ q₂ t k : ℝ}
    (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁) (_hp₂ : 0 ≤ p₂) (hq₂ : 0 ≤ q₂)
    (h2 : 0 < p₂ + q₂) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hcr : q₁ * p₂ ≤ k ^ 2 * (p₁ * q₂)) :
    (p₁ + t ^ 2 * q₁) * (p₂ + q₂) * (t + k) ^ 2 ≤
      (t * k + 1) ^ 2 * (p₁ + q₁) * (p₂ + t ^ 2 * q₂) := by
  have ht2 : 0 ≤ t ^ 2 - 1 := by nlinarith
  have hk2 : 0 ≤ k ^ 2 - 1 := by nlinarith
  have hstepA : (p₁ + t ^ 2 * q₁) * (p₂ + k ^ 2 * q₂) ≤
      (p₁ + q₁) * (p₂ + t ^ 2 * k ^ 2 * q₂) := by
    have hdiff : (p₁ + q₁) * (p₂ + t ^ 2 * k ^ 2 * q₂) -
        (p₁ + t ^ 2 * q₁) * (p₂ + k ^ 2 * q₂) =
        (t ^ 2 - 1) * (k ^ 2 * (p₁ * q₂) - q₁ * p₂) := by ring
    have hnn : 0 ≤ (t ^ 2 - 1) * (k ^ 2 * (p₁ * q₂) - q₁ * p₂) :=
      mul_nonneg ht2 (by linarith)
    linarith
  have hstepB : (p₂ + t ^ 2 * k ^ 2 * q₂) * (p₂ + q₂) * (t + k) ^ 2 ≤
      (t * k + 1) ^ 2 * (p₂ + k ^ 2 * q₂) * (p₂ + t ^ 2 * q₂) := by
    have hdiff : (t * k + 1) ^ 2 * (p₂ + k ^ 2 * q₂) * (p₂ + t ^ 2 * q₂) -
        (p₂ + t ^ 2 * k ^ 2 * q₂) * (p₂ + q₂) * (t + k) ^ 2 =
        (t ^ 2 - 1) * (k ^ 2 - 1) * (p₂ - t * k * q₂) ^ 2 := by ring
    have hnn : 0 ≤ (t ^ 2 - 1) * (k ^ 2 - 1) * (p₂ - t * k * q₂) ^ 2 :=
      mul_nonneg (mul_nonneg ht2 hk2) (sq_nonneg _)
    linarith
  have hpos : 0 < p₂ + k ^ 2 * q₂ := by
    have : q₂ ≤ k ^ 2 * q₂ := by nlinarith
    linarith
  have h1 : 0 ≤ (p₂ + q₂) * (t + k) ^ 2 := mul_nonneg h2.le (sq_nonneg _)
  have h3 : 0 ≤ p₁ + q₁ := add_nonneg hp₁ hq₁
  have hcomb : (p₂ + k ^ 2 * q₂) * ((p₁ + t ^ 2 * q₁) * (p₂ + q₂) * (t + k) ^ 2) ≤
      (p₂ + k ^ 2 * q₂) * ((t * k + 1) ^ 2 * (p₁ + q₁) * (p₂ + t ^ 2 * q₂)) := by
    calc (p₂ + k ^ 2 * q₂) * ((p₁ + t ^ 2 * q₁) * (p₂ + q₂) * (t + k) ^ 2)
        = ((p₁ + t ^ 2 * q₁) * (p₂ + k ^ 2 * q₂)) * ((p₂ + q₂) * (t + k) ^ 2) := by ring
      _ ≤ ((p₁ + q₁) * (p₂ + t ^ 2 * k ^ 2 * q₂)) * ((p₂ + q₂) * (t + k) ^ 2) :=
          mul_le_mul_of_nonneg_right hstepA h1
      _ = (p₁ + q₁) * ((p₂ + t ^ 2 * k ^ 2 * q₂) * (p₂ + q₂) * (t + k) ^ 2) := by ring
      _ ≤ (p₁ + q₁) * ((t * k + 1) ^ 2 * (p₂ + k ^ 2 * q₂) * (p₂ + t ^ 2 * q₂)) :=
          mul_le_mul_of_nonneg_left hstepB h3
      _ = (p₂ + k ^ 2 * q₂) * ((t * k + 1) ^ 2 * (p₁ + q₁) * (p₂ + t ^ 2 * q₂)) := by ring
  exact le_of_mul_le_mul_left hcomb hpos

/-- Linear chord upper bound for `|x - 1|` on `[m, D * m]` when `m ≤ 1 ≤ D * m`. -/
lemma dobrushin_chord_bound {D m x : ℝ} (hD : 1 < D) (hm : 0 < m)
    (hm1 : m ≤ 1) (hDm : 1 ≤ D * m) (hxm : m ≤ x) (hxDm : x ≤ D * m) :
    |x - 1| ≤ ((D * m - x) * (1 - m) + (x - m) * (D * m - 1)) / ((D - 1) * m) := by
  have hden : 0 < (D - 1) * m := mul_pos (by linarith) hm
  rw [le_div_iff₀ hden, ← abs_of_pos hden, ← abs_mul, abs_le]
  have h1 : (D * m - x) * (1 - m) + (x - m) * (D * m - 1) - (x - 1) * ((D - 1) * m) =
      2 * (1 - m) * (D * m - x) := by ring
  have h2 : (D * m - x) * (1 - m) + (x - m) * (D * m - 1) + (x - 1) * ((D - 1) * m) =
      2 * (D * m - 1) * (x - m) := by ring
  have hnn1 : 0 ≤ 2 * (1 - m) * (D * m - x) := by nlinarith
  have hnn2 : 0 ≤ 2 * (D * m - 1) * (x - m) := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Exact algebraic Dobrushin identity:
    `(k - 1)/(k + 1) - (k² m - 1)(1 - m)/((k² - 1) m) = (k m - 1)²/((k² - 1) m) ≥ 0`. -/
lemma dobrushin_exact_identity {k m : ℝ} (hk : 1 < k) (hm : 0 < m) :
    (k - 1) / (k + 1) - (k ^ 2 * m - 1) * (1 - m) / ((k ^ 2 - 1) * m) =
      (k * m - 1) ^ 2 / ((k ^ 2 - 1) * m) := by
  have hk1 : k + 1 ≠ 0 := by linarith
  have hk2 : k ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hk1, hk2, hm.ne']
  ring

lemma dobrushin_ratio_le {k m : ℝ} (hk : 1 < k) (hm : 0 < m) :
    (k ^ 2 * m - 1) * (1 - m) / ((k ^ 2 - 1) * m) ≤ (k - 1) / (k + 1) := by
  have hid := dobrushin_exact_identity hk hm
  have hden : 0 < (k ^ 2 - 1) * m := mul_pos (by nlinarith) hm
  have hnn : 0 ≤ (k * m - 1) ^ 2 / ((k ^ 2 - 1) * m) := div_nonneg (sq_nonneg _) hden.le
  linarith

/-! ## 2. Complete Oscillation Metric Space `OscSpace X x₀` -/

section OscMetric

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Supremum of a continuous real function on a compact space. -/
def supVal (h : C(X, ℝ)) : ℝ := sSup (Set.range h)

/-- Infimum of a continuous real function on a compact space. -/
def infVal (h : C(X, ℝ)) : ℝ := sInf (Set.range h)

/-- Oscillation `osc h = sup h - inf h` of a continuous real function on a compact space. -/
def osc (h : C(X, ℝ)) : ℝ := supVal h - infVal h

lemma exists_isMax_range [Nonempty X] (h : C(X, ℝ)) :
    ∃ x : X, ∀ y : X, h y ≤ h x := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuous.continuousOn
  exact ⟨x, fun y => hx (Set.mem_univ y)⟩

lemma exists_isMin_range [Nonempty X] (h : C(X, ℝ)) :
    ∃ x : X, ∀ y : X, h x ≤ h y := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuous.continuousOn
  exact ⟨x, fun y => hx (Set.mem_univ y)⟩

lemma bddAbove_range_continuous [Nonempty X] (h : C(X, ℝ)) : BddAbove (Set.range h) := by
  obtain ⟨x, hx⟩ := exists_isMax_range h
  exact ⟨h x, by rintro _ ⟨y, rfl⟩; exact hx y⟩

lemma bddBelow_range_continuous [Nonempty X] (h : C(X, ℝ)) : BddBelow (Set.range h) := by
  obtain ⟨x, hx⟩ := exists_isMin_range h
  exact ⟨h x, by rintro _ ⟨y, rfl⟩; exact hx y⟩

lemma le_supVal [Nonempty X] (h : C(X, ℝ)) (x : X) : h x ≤ supVal h :=
  le_csSup (bddAbove_range_continuous h) ⟨x, rfl⟩

lemma infVal_le [Nonempty X] (h : C(X, ℝ)) (x : X) : infVal h ≤ h x :=
  csInf_le (bddBelow_range_continuous h) ⟨x, rfl⟩

lemma exists_eq_supVal [Nonempty X] (h : C(X, ℝ)) : ∃ x : X, h x = supVal h := by
  obtain ⟨x, hx⟩ := exists_isMax_range h
  refine ⟨x, le_antisymm (le_supVal h x) ?_⟩
  exact csSup_le (Set.range_nonempty h) (by rintro _ ⟨y, rfl⟩; exact hx y)

lemma exists_eq_infVal [Nonempty X] (h : C(X, ℝ)) : ∃ x : X, h x = infVal h := by
  obtain ⟨x, hx⟩ := exists_isMin_range h
  refine ⟨x, le_antisymm ?_ (infVal_le h x)⟩
  exact le_csInf (Set.range_nonempty h) (by rintro _ ⟨y, rfl⟩; exact hx y)

lemma osc_nonneg [Nonempty X] (h : C(X, ℝ)) : 0 ≤ osc h := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 := infVal_le h x
  have h2 := le_supVal h x
  unfold osc
  linarith

lemma osc_zero [Nonempty X] : osc (0 : C(X, ℝ)) = 0 := by
  obtain ⟨x, hx⟩ := exists_eq_supVal (0 : C(X, ℝ))
  obtain ⟨y, hy⟩ := exists_eq_infVal (0 : C(X, ℝ))
  unfold osc
  rw [← hx, ← hy]
  simp

lemma osc_le_iff [Nonempty X] (h : C(X, ℝ)) (c : ℝ) :
    osc h ≤ c ↔ ∀ x y : X, h x - h y ≤ c := by
  constructor
  · intro hle x y
    have h1 := le_supVal h x
    have h2 := infVal_le h y
    unfold osc at hle
    linarith
  · intro hxy
    obtain ⟨x, hx⟩ := exists_eq_supVal h
    obtain ⟨y, hy⟩ := exists_eq_infVal h
    unfold osc
    rw [← hx, ← hy]
    exact hxy x y

lemma osc_neg [Nonempty X] (h : C(X, ℝ)) : osc (-h) = osc h := by
  apply le_antisymm
  · rw [osc_le_iff]
    intro x y
    have h1 := le_supVal h y
    have h2 := infVal_le h x
    change -h x - -h y ≤ supVal h - infVal h
    linarith
  · rw [osc_le_iff]
    intro x y
    have h1 := le_supVal (-h) y
    have h2 := infVal_le (-h) x
    change -h y ≤ supVal (-h) at h1
    change infVal (-h) ≤ -h x at h2
    unfold osc
    linarith

lemma osc_add_le [Nonempty X] (f g : C(X, ℝ)) : osc (f + g) ≤ osc f + osc g := by
  rw [osc_le_iff]
  intro x y
  have hf : f x - f y ≤ osc f := (osc_le_iff f (osc f)).mp le_rfl x y
  have hg : g x - g y ≤ osc g := (osc_le_iff g (osc g)).mp le_rfl x y
  change (f x + g x) - (f y + g y) ≤ osc f + osc g
  linarith

lemma abs_le_osc_of_eq_zero [Nonempty X] (h : C(X, ℝ)) {x₀ : X} (hx₀ : h x₀ = 0) (x : X) :
    |h x| ≤ osc h := by
  have h1 : h x - h x₀ ≤ osc h := (osc_le_iff h (osc h)).mp le_rfl x x₀
  have h2 : h x₀ - h x ≤ osc h := (osc_le_iff h (osc h)).mp le_rfl x₀ x
  rw [hx₀] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma norm_le_osc_of_eq_zero [Nonempty X] (h : C(X, ℝ)) {x₀ : X} (hx₀ : h x₀ = 0) :
    ‖h‖ ≤ osc h := by
  rw [ContinuousMap.norm_le _ (osc_nonneg h)]
  intro x
  rw [Real.norm_eq_abs]
  exact abs_le_osc_of_eq_zero h hx₀ x

lemma osc_le_two_mul_norm [Nonempty X] (h : C(X, ℝ)) : osc h ≤ 2 * ‖h‖ := by
  rw [osc_le_iff]
  intro x y
  have hx : |h x| ≤ ‖h‖ := by
    simpa [Real.norm_eq_abs] using h.norm_coe_le_norm x
  have hy : |h y| ≤ ‖h‖ := by
    simpa [Real.norm_eq_abs] using h.norm_coe_le_norm y
  have hx' := (abs_le.mp hx).2
  have hy' := (abs_le.mp hy).1
  linarith

/-- Basepoint-normalized continuous functions `V₀ = { u ∈ C(X, ℝ) | u x₀ = 0 }` equipped with
    the oscillation metric `d_osc(u, v) = osc (u - v)`. -/
structure OscSpace (X : Type*) [TopologicalSpace X] (x₀ : X) where
  toContinuousMap : C(X, ℝ)
  at_base : toContinuousMap x₀ = 0

omit [CompactSpace X] in
@[ext]
lemma OscSpace.ext {x₀ : X} {u v : OscSpace X x₀}
    (h : u.toContinuousMap = v.toContinuousMap) : u = v := by
  cases u; cases v; congr

def OscSpace.zero (x₀ : X) : OscSpace X x₀ := ⟨0, rfl⟩

instance instMetricSpaceOscSpace (x₀ : X) : MetricSpace (OscSpace X x₀) where
  dist u v := osc (u.toContinuousMap - v.toContinuousMap)
  dist_self u := by
    have : Nonempty X := ⟨x₀⟩
    simpa using osc_zero (X := X)
  dist_comm u v := by
    have : Nonempty X := ⟨x₀⟩
    have h : u.toContinuousMap - v.toContinuousMap = -(v.toContinuousMap - u.toContinuousMap) := by
      ext x; simp
    rw [h, osc_neg]
  dist_triangle u v w := by
    have : Nonempty X := ⟨x₀⟩
    have h : u.toContinuousMap - w.toContinuousMap =
        (u.toContinuousMap - v.toContinuousMap) + (v.toContinuousMap - w.toContinuousMap) := by
      ext x; simp
    rw [h]
    exact osc_add_le _ _
  eq_of_dist_eq_zero {u v} h := by
    have : Nonempty X := ⟨x₀⟩
    have h0 : (u.toContinuousMap - v.toContinuousMap) x₀ = 0 := by
      simp [u.at_base, v.at_base]
    have hn : ‖u.toContinuousMap - v.toContinuousMap‖ ≤ 0 := by
      calc ‖u.toContinuousMap - v.toContinuousMap‖
          ≤ osc (u.toContinuousMap - v.toContinuousMap) := norm_le_osc_of_eq_zero _ h0
        _ = 0 := h
    have hzero : u.toContinuousMap - v.toContinuousMap = 0 :=
      norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    exact OscSpace.ext (sub_eq_zero.mp hzero)

lemma OscSpace.dist_eq {x₀ : X} (u v : OscSpace X x₀) :
    dist u v = osc (u.toContinuousMap - v.toContinuousMap) := rfl

lemma OscSpace.norm_sub_le_dist {x₀ : X} (u v : OscSpace X x₀) :
    dist u.toContinuousMap v.toContinuousMap ≤ dist u v := by
  have : Nonempty X := ⟨x₀⟩
  rw [dist_eq_norm, OscSpace.dist_eq]
  exact norm_le_osc_of_eq_zero _ (x₀ := x₀) (by simp [u.at_base, v.at_base])

lemma OscSpace.dist_le_two_mul_norm {x₀ : X} (u v : OscSpace X x₀) :
    dist u v ≤ 2 * dist u.toContinuousMap v.toContinuousMap := by
  have : Nonempty X := ⟨x₀⟩
  rw [dist_eq_norm, OscSpace.dist_eq]
  exact osc_le_two_mul_norm _

instance instCompleteSpaceOscSpace (x₀ : X) : CompleteSpace (OscSpace X x₀) := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  have hu_sup : CauchySeq (fun n => (u n).toContinuousMap) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt (OscSpace.norm_sub_le_dist (u m) (u n))
      (hN m hm n hn)⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu_sup
  have hg0 : g x₀ = 0 := by
    have heval : Tendsto (fun n => (u n).toContinuousMap x₀) atTop (nhds (g x₀)) := by
      rw [Metric.tendsto_atTop] at hg ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hg ε hε
      refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN n hn)⟩
      rw [dist_eq_norm, dist_eq_norm]
      exact ((u n).toContinuousMap - g).norm_coe_le_norm x₀
    have hzero : (fun n => (u n).toContinuousMap x₀) = fun _ => (0 : ℝ) := by
      funext n; exact (u n).at_base
    rw [hzero] at heval
    exact tendsto_nhds_unique heval tendsto_const_nhds
  refine ⟨⟨g, hg0⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := OscSpace.dist_le_two_mul_norm (u n) ⟨g, hg0⟩
  have h2 := hN n hn
  linarith

end OscMetric

/-! ## 3. Weighted `L²` Inner Product Space on Continuous Functions -/

section WeightedInnerProduct

/-- Wrapper around `C(X, ℂ)` carrying a strictly positive continuous weight `w` for the
    definite `L²(w dμ)` inner product without conflicting with the sup-norm on `C(X, ℂ)`. -/
structure WeightedCont (X : Type) [TopologicalSpace X] (w : X → ℝ) where
  toContinuousMap : C(X, ℂ)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {w : X → ℝ}

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
@[ext]
lemma WeightedCont.ext {u v : WeightedCont X w}
    (h : u.toContinuousMap = v.toContinuousMap) : u = v := by
  cases u; cases v; congr

instance : AddCommGroup (WeightedCont X w) where
  add u v := ⟨u.toContinuousMap + v.toContinuousMap⟩
  add_assoc _ _ _ := WeightedCont.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := WeightedCont.ext (zero_add _)
  add_zero _ := WeightedCont.ext (add_zero _)
  neg a := ⟨-a.toContinuousMap⟩
  sub u v := ⟨u.toContinuousMap - v.toContinuousMap⟩
  sub_eq_add_neg _ _ := WeightedCont.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := WeightedCont.ext (neg_add_cancel _)
  add_comm _ _ := WeightedCont.ext (add_comm _ _)
  nsmul n u := ⟨n • u.toContinuousMap⟩
  nsmul_zero _ := WeightedCont.ext (zero_nsmul _)
  nsmul_succ n _ := WeightedCont.ext (succ_nsmul _ n)
  zsmul z u := ⟨z • u.toContinuousMap⟩
  zsmul_zero' _ := WeightedCont.ext (zero_zsmul _)
  zsmul_succ' n u := WeightedCont.ext (SubNegMonoid.zsmul_succ' n u.toContinuousMap)
  zsmul_neg' n u := WeightedCont.ext (SubNegMonoid.zsmul_neg' n u.toContinuousMap)

instance : Module ℂ (WeightedCont X w) where
  smul c u := ⟨c • u.toContinuousMap⟩
  one_smul _ := WeightedCont.ext (one_smul ℂ _)
  mul_smul c d _ := WeightedCont.ext (mul_smul c d _)
  smul_zero c := WeightedCont.ext (smul_zero c)
  smul_add c _ _ := WeightedCont.ext (smul_add c _ _)
  add_smul c d _ := WeightedCont.ext (add_smul c d _)
  zero_smul _ := WeightedCont.ext (zero_smul ℂ _)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma WeightedCont.add_apply (u v : WeightedCont X w) (x : X) :
    (u + v).toContinuousMap x = u.toContinuousMap x + v.toContinuousMap x := rfl

omit [MeasurableSpace X] [BorelSpace X] in
lemma WeightedCont.smul_apply (c : ℂ) (u : WeightedCont X w) (x : X) :
    (c • u).toContinuousMap x = c * u.toContinuousMap x := rfl

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma WeightedCont.zero_apply (x : X) : (0 : WeightedCont X w).toContinuousMap x = 0 := rfl

/-- On an `IsOpenPosMeasure` probability space, a continuous nonnegative function with zero
    integral vanishes identically. -/
lemma eq_zero_of_integral_eq_zero_of_continuous_nonneg
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {g : X → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : ∫ x, g x ∂μ = 0) : ∀ x : X, g x = 0 := by
  intro x₀
  by_contra hne
  have hpos : 0 < g x₀ := lt_of_le_of_ne (hg_nn x₀) (Ne.symm hne)
  let U : Set X := g ⁻¹' Set.Ioi (g x₀ / 2)
  have hU_open : IsOpen U := isOpen_Ioi.preimage hg_cont
  have hU_ne : U.Nonempty := ⟨x₀, by simp [U]; linarith⟩
  have hμU_pos : 0 < μ U := hU_open.measure_pos μ hU_ne
  have hμU_real : 0 < (μ U).toReal := ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top μ U)
  have hle : ∀ x, U.indicator (fun _ => g x₀ / 2) x ≤ g x := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      exact le_of_lt hx
    · rw [Set.indicator_of_notMem hx]
      exact hg_nn x
  have hint_ind : Integrable (U.indicator (fun _ => g x₀ / 2)) μ :=
    (integrable_const (g x₀ / 2)).indicator hU_open.measurableSet
  have hint_g : Integrable g μ := MultiSlabTransfer.integrable_continuous_compact μ hg_cont
  have hmon := integral_mono hint_ind hint_g hle
  have hind_val : ∫ x, U.indicator (fun _ => g x₀ / 2) x ∂μ = (μ U).toReal * (g x₀ / 2) := by
    rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul]
    rfl
  rw [hind_val, hg_int] at hmon
  have hstrict : 0 < (μ U).toReal * (g x₀ / 2) := mul_pos hμU_real (half_pos hpos)
  linarith

/-- Definite `InnerProductSpace.Core ℂ` on `WeightedCont X w` for continuous `w > 0`. -/
@[instance_reducible]
def weightedInnerCore (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    InnerProductSpace.Core ℂ (WeightedCont X w) where
  inner u v := ∫ x, star (u.toContinuousMap x) * v.toContinuousMap x * (w x : ℂ) ∂μ
  conj_inner_symm u v := by
    change star (∫ x, star (v.toContinuousMap x) * u.toContinuousMap x * (w x : ℂ) ∂μ) =
      ∫ x, star (u.toContinuousMap x) * v.toContinuousMap x * (w x : ℂ) ∂μ
    rw [← LatticeRP.integral_star_complex]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  re_inner_nonneg u := by
    have hpt : (fun x => star (u.toContinuousMap x) * u.toContinuousMap x * (w x : ℂ)) =
        fun x => ((‖u.toContinuousMap x‖ ^ 2 * w x : ℝ) : ℂ) := by
      funext x
      have hmul : star (u.toContinuousMap x) * u.toContinuousMap x =
          ((‖u.toContinuousMap x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        simp
      rw [hmul]
      push_cast
      rfl
    change 0 ≤ (∫ x, star (u.toContinuousMap x) * u.toContinuousMap x * (w x : ℂ) ∂μ).re
    have hre : ∫ x, ((‖u.toContinuousMap x‖ ^ 2 * w x : ℝ) : ℂ) ∂μ =
        ((∫ x, ‖u.toContinuousMap x‖ ^ 2 * w x ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hpt, hre, Complex.ofReal_re]
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw_pos x).le
  add_left u v z := by
    have hpt : (fun x => star ((u + v).toContinuousMap x) * z.toContinuousMap x * (w x : ℂ)) =
        fun x => star (u.toContinuousMap x) * z.toContinuousMap x * (w x : ℂ) +
          star (v.toContinuousMap x) * z.toContinuousMap x * (w x : ℂ) := by
      funext x
      simp only [WeightedCont.add_apply, star_add]
      ring
    change ∫ x, star ((u + v).toContinuousMap x) * z.toContinuousMap x * (w x : ℂ) ∂μ = _
    rw [hpt]
    exact integral_add
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((u.toContinuousMap.continuous.star.mul z.toContinuousMap.continuous).mul
          (Complex.continuous_ofReal.comp hw_cont)))
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((v.toContinuousMap.continuous.star.mul z.toContinuousMap.continuous).mul
          (Complex.continuous_ofReal.comp hw_cont)))
  smul_left u v c := by
    have hpt : (fun x => star ((c • u).toContinuousMap x) * v.toContinuousMap x * (w x : ℂ)) =
        fun x => star c * (star (u.toContinuousMap x) * v.toContinuousMap x * (w x : ℂ)) := by
      funext x
      simp only [WeightedCont.smul_apply, star_mul']
      ring
    change ∫ x, star ((c • u).toContinuousMap x) * v.toContinuousMap x * (w x : ℂ) ∂μ = _
    rw [hpt, integral_const_mul]
    rfl
  definite u hu := by
    have hpt : (fun x => star (u.toContinuousMap x) * u.toContinuousMap x * (w x : ℂ)) =
        fun x => ((‖u.toContinuousMap x‖ ^ 2 * w x : ℝ) : ℂ) := by
      funext x
      have hmul : star (u.toContinuousMap x) * u.toContinuousMap x =
          ((‖u.toContinuousMap x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
        simp
      rw [hmul]
      push_cast
      rfl
    change ∫ x, star (u.toContinuousMap x) * u.toContinuousMap x * (w x : ℂ) ∂μ = 0 at hu
    have hofR : ∫ x, ((‖u.toContinuousMap x‖ ^ 2 * w x : ℝ) : ℂ) ∂μ =
        ((∫ x, ‖u.toContinuousMap x‖ ^ 2 * w x ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hpt, hofR] at hu
    have hre : ∫ x, ‖u.toContinuousMap x‖ ^ 2 * w x ∂μ = 0 := by
      have := congrArg Complex.re hu
      simpa using this
    have hzero := eq_zero_of_integral_eq_zero_of_continuous_nonneg μ
      ((u.toContinuousMap.continuous.norm.pow 2).mul hw_cont)
      (fun x => mul_nonneg (sq_nonneg _) (hw_pos x).le) hre
    apply WeightedCont.ext
    ext x
    have hx := hzero x
    have hsq : ‖u.toContinuousMap x‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hx with h1 | h2
      · exact h1
      · exact absurd h2 (hw_pos x).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end WeightedInnerProduct

/-! ## 4. Positive Semidefiniteness, Cross-Ratio Cancellation, and 3D Gauge Invariance -/

/-- Part 1: Positive semidefiniteness of `MultiSlabTransfer.transferOp N β Ls` for all
    `N ≥ 1, β ≥ 0, Ls : ℕ`, proved via `OSCompletion.fullExpWilsonRP_integral`. -/
theorem transferOp_pos_semidef {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ)
    (f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ)) :
    0 ≤ (∫ A : MultiSlabTransfer.SliceConfig N Ls,
      star (f A) * MultiSlabTransfer.transferOp N β Ls f A
      ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)).re := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let X := MultiSlabTransfer.SliceConfig N Ls
  let w : X → ℝ := fun A =>
    Real.exp (-(1 / 2 : ℝ) * MultiSlabTransfer.sliceSpatialAction β Ls A
      - (1 / 2 : ℝ) * β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ))
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp
      ((continuous_const.mul (MultiSlabTransfer.continuous_sliceSpatialAction N β Ls)).sub
        continuous_const)
  let U : MultiSlabTransfer.sliceLinks Ls → X → SUN N := fun l A => (A l)⁻¹
  have hU_cont : ∀ l ∈ (Finset.univ : Finset (MultiSlabTransfer.sliceLinks Ls)),
      Continuous (U l) := fun l _ => (continuous_apply l).inv
  have hrp := OSCompletion.fullExpWilsonRP_integral μ N hN
    (Finset.univ : Finset (MultiSlabTransfer.sliceLinks Ls)) β hβ
    w hw_cont U hU_cont f f.continuous
  have hK_factor : ∀ A B : X,
      MultiSlabTransfer.wilsonTransferKernel N β Ls A B =
        w A * w B *
          Real.exp ((β / (N : ℝ)) *
            ∑ l : MultiSlabTransfer.sliceLinks Ls,
              (Matrix.trace (((U l A)⁻¹).1 * (U l B).1)).re) := by
    intro A B
    unfold MultiSlabTransfer.wilsonTransferKernel MultiSlabTransfer.interSliceTemporalAction
    dsimp only [w, U]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsum : ∑ l : MultiSlabTransfer.sliceLinks Ls,
        (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (A l * (B l)⁻¹).1).re) =
        ((MultiSlabTransfer.sliceLinks Ls).card : ℝ) -
          ((1 : ℝ) / (N : ℝ)) *
            ∑ l : MultiSlabTransfer.sliceLinks Ls,
              (Matrix.trace (((A l)⁻¹⁻¹).1 * ((B l)⁻¹).1)).re := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one,
        inv_inv]
      rfl
    rw [hsum]
    ring
  have hint_prod : Integrable (fun q : X × X =>
      star (f q.1) * ((MultiSlabTransfer.wilsonTransferKernel N β Ls q.1 q.2 : ℂ) * f q.2))
      (μ.prod μ) :=
    MultiSlabTransfer.integrable_continuous_compact (μ.prod μ)
      ((f.continuous.comp continuous_fst).star.mul
        ((Complex.continuous_ofReal.comp
          (MultiSlabTransfer.continuous_wilsonTransferKernel N β Ls)).mul
          (f.continuous.comp continuous_snd)))
  have hrew : ∫ A : X, star (f A) * MultiSlabTransfer.transferOp N β Ls f A ∂μ =
      ∫ q : X × X,
        ((w q.1 * w q.2 : ℝ) : ℂ) * star (f q.1) * f q.2 *
          ((Real.exp ((β / (N : ℝ)) *
            ∑ l ∈ (Finset.univ : Finset (MultiSlabTransfer.sliceLinks Ls)),
              (Matrix.trace (((U l q.1)⁻¹).1 * (U l q.2).1)).re) : ℝ) : ℂ) ∂(μ.prod μ) := by
    calc ∫ A : X, star (f A) * MultiSlabTransfer.transferOp N β Ls f A ∂μ
        = ∫ A : X, ∫ B : X,
            star (f A) * ((MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * f B)
            ∂μ ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
            dsimp only [MultiSlabTransfer.transferOp, μ]
            rw [← integral_const_mul]
      _ = ∫ q : X × X,
            star (f q.1) * ((MultiSlabTransfer.wilsonTransferKernel N β Ls q.1 q.2 : ℂ) * f q.2)
            ∂(μ.prod μ) := (integral_prod _ hint_prod).symm
      _ = _ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
            dsimp only
            rw [hK_factor q.1 q.2]
            push_cast
            ring
  rw [hrew]
  exact hrp.1

/-- Upper bound `interSliceTemporalAction β Ls A B ≤ 2 * β * |sliceLinks Ls|`. -/
lemma interSliceTemporalAction_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ)
    (A B : MultiSlabTransfer.SliceConfig N Ls) :
    MultiSlabTransfer.interSliceTemporalAction β Ls A B ≤
      2 * β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ) := by
  unfold MultiSlabTransfer.interSliceTemporalAction
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : ∑ l : MultiSlabTransfer.sliceLinks Ls,
      (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (A l * (B l)⁻¹).1).re) ≤
      ∑ _l : MultiSlabTransfer.sliceLinks Ls, (2 : ℝ) := by
    refine Finset.sum_le_sum fun l _ => ?_
    have htr := OSCompletion.abs_re_trace_le_of_mem_sun (A l * (B l)⁻¹)
    have hneg : -(N : ℝ) ≤ (Matrix.trace (A l * (B l)⁻¹).1).re := (abs_le.mp htr).1
    have hdiv : -(1 : ℝ) ≤ ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (A l * (B l)⁻¹).1).re := by
      have h1 : -(N : ℝ) / (N : ℝ) ≤ (Matrix.trace (A l * (B l)⁻¹).1).re / (N : ℝ) :=
        div_le_div_of_nonneg_right hneg hNpos.le
      have h2 : -(N : ℝ) / (N : ℝ) = -1 := by field_simp [hNpos.ne']
      rw [h2] at h1
      simpa [div_eq_mul_inv, mul_comm] using h1
    linarith
  have hcard : ∑ _l : MultiSlabTransfer.sliceLinks Ls, (2 : ℝ) =
      2 * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ) := by
    simp [Finset.sum_const, mul_comm]
  calc β * ∑ l : MultiSlabTransfer.sliceLinks Ls,
        (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (A l * (B l)⁻¹).1).re)
      ≤ β * (2 * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)) := by
        rw [← hcard]
        exact mul_le_mul_of_nonneg_left hsum hβ
    _ = 2 * β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ) := by ring

/-- Exact spatial-action cancellation in the Wilson transfer kernel cross-ratio:
    `K(A, B) * K(A', B') ≤ exp(4 * β * |sliceLinks Ls|) * (K(A, B') * K(A', B))`. -/
theorem wilsonTransferKernel_cross_ratio_mul {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ)
    (A A' B B' : MultiSlabTransfer.SliceConfig N Ls) :
    MultiSlabTransfer.wilsonTransferKernel N β Ls A B *
        MultiSlabTransfer.wilsonTransferKernel N β Ls A' B' ≤
      Real.exp (4 * β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)) *
        (MultiSlabTransfer.wilsonTransferKernel N β Ls A B' *
          MultiSlabTransfer.wilsonTransferKernel N β Ls A' B) := by
  unfold MultiSlabTransfer.wilsonTransferKernel
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := MultiSlabTransfer.interSliceTemporalAction_nonneg hN hβ Ls A B
  have h2 := MultiSlabTransfer.interSliceTemporalAction_nonneg hN hβ Ls A' B'
  have h3 := interSliceTemporalAction_le hN hβ Ls A B'
  have h4 := interSliceTemporalAction_le hN hβ Ls A' B
  linarith

/-- Spatial Wilson action on a slice is invariant under 3D gauge transformations `sliceGaugeAct`. -/
lemma sliceSpatialAction_sliceGaugeAct {N : ℕ} (β : ℝ) (Ls : ℕ)
    (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls) :
    MultiSlabTransfer.sliceSpatialAction β Ls (MultiSlabTransfer.sliceGaugeAct h A) =
      MultiSlabTransfer.sliceSpatialAction β Ls A := by
  unfold MultiSlabTransfer.sliceSpatialAction
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
  let g : GaugeTransform N := fun x => h (MultiSlabTransfer.spatialCoords x)
  rw [← BalabanSmallField.wilsonPlaquetteDensity_gaugeAct g (MultiSlabTransfer.extendSlice A)
    (MultiSlabTransfer.embedPlaquette 0 p)]
  unfold wilsonPlaquetteDensity plaquetteHolonomy
  obtain ⟨hy0, hy1, hy2, hy12⟩ := (MultiSlabTransfer.mem_slicePlaquettes_iff Ls p).mp hp
  have hagree : ∀ (y : Fin 3 → ℤ) (i : Fin 3),
      y ∈ MultiSlabTransfer.sliceSites Ls →
      MultiSlabTransfer.shiftSpatialSite y i ∈ MultiSlabTransfer.sliceSites Ls →
      MultiSlabTransfer.extendSlice (MultiSlabTransfer.sliceGaugeAct h A)
          ⟨MultiSlabTransfer.embedSite 0 y, MultiSlabTransfer.embedDir i⟩ =
        gaugeAct g (MultiSlabTransfer.extendSlice A)
          ⟨MultiSlabTransfer.embedSite 0 y, MultiSlabTransfer.embedDir i⟩ := by
    intro y i hy hyi
    have hl : (y, i) ∈ MultiSlabTransfer.sliceLinks Ls :=
      (MultiSlabTransfer.mem_sliceLinks_iff Ls (y, i)).mpr ⟨hy, hyi⟩
    have hL : MultiSlabTransfer.extendSlice (MultiSlabTransfer.sliceGaugeAct h A)
        (MultiSlabTransfer.embedLink 0 (y, i)) =
        MultiSlabTransfer.sliceGaugeAct h A ⟨(y, i), hl⟩ :=
      MultiSlabTransfer.extendSlice_embedLink _ 0 ⟨(y, i), hl⟩
    have hR : MultiSlabTransfer.extendSlice A (MultiSlabTransfer.embedLink 0 (y, i)) =
        A ⟨(y, i), hl⟩ :=
      MultiSlabTransfer.extendSlice_embedLink A 0 ⟨(y, i), hl⟩
    change MultiSlabTransfer.extendSlice (MultiSlabTransfer.sliceGaugeAct h A)
        (MultiSlabTransfer.embedLink 0 (y, i)) =
      g (MultiSlabTransfer.embedSite 0 y) *
        MultiSlabTransfer.extendSlice A (MultiSlabTransfer.embedLink 0 (y, i)) *
        (g (shiftSite (MultiSlabTransfer.embedSite 0 y) (MultiSlabTransfer.embedDir i)))⁻¹
    rw [hL, hR, MultiSlabTransfer.shiftSite_embedSite_embedDir]
    rfl
  have he1 := hagree p.1 p.2.1.1 hy0 hy1
  have he2 := hagree (MultiSlabTransfer.shiftSpatialSite p.1 p.2.1.1) p.2.1.2 hy1 hy12
  have hcomm : MultiSlabTransfer.shiftSpatialSite
      (MultiSlabTransfer.shiftSpatialSite p.1 p.2.1.2) p.2.1.1 =
      MultiSlabTransfer.shiftSpatialSite
        (MultiSlabTransfer.shiftSpatialSite p.1 p.2.1.1) p.2.1.2 := by
    funext j
    simp only [MultiSlabTransfer.shiftSpatialSite]
    ring
  have he3 := hagree (MultiSlabTransfer.shiftSpatialSite p.1 p.2.1.2) p.2.1.1 hy2 (by rwa [hcomm])
  have he4 := hagree p.1 p.2.1.2 hy0 hy2
  dsimp only [MultiSlabTransfer.embedPlaquette]
  rw [MultiSlabTransfer.shiftSite_embedSite_embedDir, MultiSlabTransfer.shiftSite_embedSite_embedDir,
    he1, he2, he3, he4]

/-- Inter-slice temporal action is invariant under simultaneous 3D gauge transformation. -/
lemma interSliceTemporalAction_sliceGaugeAct {N : ℕ} (β : ℝ) (Ls : ℕ)
    (h : (Fin 3 → ℤ) → SUN N) (A B : MultiSlabTransfer.SliceConfig N Ls) :
    MultiSlabTransfer.interSliceTemporalAction β Ls
        (MultiSlabTransfer.sliceGaugeAct h A) (MultiSlabTransfer.sliceGaugeAct h B) =
      MultiSlabTransfer.interSliceTemporalAction β Ls A B := by
  unfold MultiSlabTransfer.interSliceTemporalAction
  refine congrArg (β * ·) (Finset.sum_congr rfl fun l _ => ?_)
  have hconj : MultiSlabTransfer.sliceGaugeAct h A l *
      (MultiSlabTransfer.sliceGaugeAct h B l)⁻¹ =
      h l.1.1 * (A l * (B l)⁻¹) * (h l.1.1)⁻¹ := by
    simp only [MultiSlabTransfer.sliceGaugeAct, mul_inv_rev, inv_inv, mul_assoc]
    have hcancel : (h (MultiSlabTransfer.shiftSpatialSite l.1.1 l.1.2))⁻¹ *
        (h (MultiSlabTransfer.shiftSpatialSite l.1.1 l.1.2) * ((B l)⁻¹ * (h l.1.1)⁻¹)) =
        (B l)⁻¹ * (h l.1.1)⁻¹ := by
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    rw [hcancel]
  have htr : Matrix.trace (MultiSlabTransfer.sliceGaugeAct h A l *
      (MultiSlabTransfer.sliceGaugeAct h B l)⁻¹).1 =
      Matrix.trace (A l * (B l)⁻¹).1 := by
    rw [hconj]
    have hmul : (h l.1.1 * (A l * (B l)⁻¹) * (h l.1.1)⁻¹).1 =
        (h l.1.1).1 * (A l * (B l)⁻¹).1 * ((h l.1.1)⁻¹).1 := rfl
    rw [hmul, Matrix.trace_mul_cycle]
    have hinv : ((h l.1.1)⁻¹).1 * (h l.1.1).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (h l.1.1))
    rw [hinv, Matrix.one_mul]
  rw [htr]

/-- The Wilson transfer kernel is invariant under simultaneous 3D gauge transformations. -/
theorem wilsonTransferKernel_sliceGaugeAct (N : ℕ) (β : ℝ) (Ls : ℕ)
    (h : (Fin 3 → ℤ) → SUN N) (A B : MultiSlabTransfer.SliceConfig N Ls) :
    MultiSlabTransfer.wilsonTransferKernel N β Ls
        (MultiSlabTransfer.sliceGaugeAct h A) (MultiSlabTransfer.sliceGaugeAct h B) =
      MultiSlabTransfer.wilsonTransferKernel N β Ls A B := by
  unfold MultiSlabTransfer.wilsonTransferKernel
  rw [sliceSpatialAction_sliceGaugeAct, sliceSpatialAction_sliceGaugeAct,
    interSliceTemporalAction_sliceGaugeAct]

lemma continuous_sliceGaugeAct (N : ℕ) (Ls : ℕ) (h : (Fin 3 → ℤ) → SUN N) :
    Continuous (MultiSlabTransfer.sliceGaugeAct (N := N) (Ls := Ls) h) := by
  refine continuous_pi fun l => ?_
  unfold MultiSlabTransfer.sliceGaugeAct
  exact (continuous_const.mul (continuous_apply l)).mul continuous_const

/-- `sliceGaugeAct h` as a measurable equivalence of `SliceConfig N Ls`. -/
def sliceGaugeActEquiv (N : ℕ) (Ls : ℕ) (h : (Fin 3 → ℤ) → SUN N) :
    MultiSlabTransfer.SliceConfig N Ls ≃ᵐ MultiSlabTransfer.SliceConfig N Ls where
  toFun := MultiSlabTransfer.sliceGaugeAct h
  invFun := MultiSlabTransfer.sliceGaugeAct (fun y => (h y)⁻¹)
  left_inv A := by
    funext l
    simp [MultiSlabTransfer.sliceGaugeAct, mul_assoc]
  right_inv A := by
    funext l
    simp [MultiSlabTransfer.sliceGaugeAct, mul_assoc]
  measurable_toFun := (continuous_sliceGaugeAct N Ls h).measurable
  measurable_invFun := (continuous_sliceGaugeAct N Ls (fun y => (h y)⁻¹)).measurable

lemma measurePreserving_sliceGaugeAct (N : ℕ) (Ls : ℕ) (h : (Fin 3 → ℤ) → SUN N) :
    MeasurePreserving (MultiSlabTransfer.sliceGaugeAct (N := N) (Ls := Ls) h)
      (MultiSlabTransfer.sliceHaarMeasure N Ls) (MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  unfold MultiSlabTransfer.sliceGaugeAct MultiSlabTransfer.sliceHaarMeasure
  refine MeasureTheory.measurePreserving_pi
    (fun _ : MultiSlabTransfer.sliceLinks Ls => SUNHaar.sunHaarMeasure N)
    (fun _ : MultiSlabTransfer.sliceLinks Ls => SUNHaar.sunHaarMeasure N)
    (f := fun l u => h l.1.1 * u * (h (MultiSlabTransfer.shiftSpatialSite l.1.1 l.1.2))⁻¹) ?_
  intro l
  exact (MeasureTheory.measurePreserving_mul_right (SUNHaar.sunHaarMeasure N) _).comp
    (MeasureTheory.measurePreserving_mul_left (SUNHaar.sunHaarMeasure N) _)

/-! ## 5. Birkhoff–Hopf Projective Contraction & Perron–Frobenius Ground State -/

/-- Real-valued single-slab Wilson transfer operator `(T_ℝ g)(A) = ∫ K(A, B) g(B) dμ(B)`. -/
def transferOpReal (N : ℕ) (β : ℝ) (Ls : ℕ) (g : MultiSlabTransfer.SliceConfig N Ls → ℝ)
    (A : MultiSlabTransfer.SliceConfig N Ls) : ℝ :=
  ∫ B : MultiSlabTransfer.SliceConfig N Ls,
    MultiSlabTransfer.wilsonTransferKernel N β Ls A B * g B
    ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)

lemma transferOp_ofReal_eq (N : ℕ) (β : ℝ) (Ls : ℕ) (g : MultiSlabTransfer.SliceConfig N Ls → ℝ)
    (A : MultiSlabTransfer.SliceConfig N Ls) :
    MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A =
      ((transferOpReal N β Ls g A : ℝ) : ℂ) := by
  unfold MultiSlabTransfer.transferOp transferOpReal
  have h : (fun B => (MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * (g B : ℂ)) =
      fun B => ((MultiSlabTransfer.wilsonTransferKernel N β Ls A B * g B : ℝ) : ℂ) := by
    funext B; push_cast; rfl
  have hofR : ∫ B : MultiSlabTransfer.SliceConfig N Ls,
      ((MultiSlabTransfer.wilsonTransferKernel N β Ls A B * g B : ℝ) : ℂ)
      ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) =
      ((∫ B : MultiSlabTransfer.SliceConfig N Ls,
        MultiSlabTransfer.wilsonTransferKernel N β Ls A B * g B
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [h, hofR]

lemma continuous_transferOpReal (N : ℕ) (β : ℝ) (Ls : ℕ)
    {g : MultiSlabTransfer.SliceConfig N Ls → ℝ} (hg : Continuous g) :
    Continuous (transferOpReal N β Ls g) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := MultiSlabTransfer.sliceHaarMeasure N Ls)
    (f := fun A B => MultiSlabTransfer.wilsonTransferKernel N β Ls A B * g B)
    ((MultiSlabTransfer.continuous_wilsonTransferKernel N β Ls).mul (hg.comp continuous_snd))
    isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

lemma transferOpReal_pos_of_pos (N : ℕ) (β : ℝ) (Ls : ℕ)
    {g : MultiSlabTransfer.SliceConfig N Ls → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ B, 0 < g B) (A : MultiSlabTransfer.SliceConfig N Ls) :
    0 < transferOpReal N β Ls g A := by
  have hre := MultiSlabTransfer.transferOp_positivity_improving N β Ls g hg_cont
    (fun B => (hg_pos B).le) ⟨fun _ => 1, hg_pos _⟩ A
  rwa [MultiSlabTransfer.transferOp_ofReal_re] at hre

/-- Identity configuration `1` on `SliceConfig N Ls` used as basepoint for `OscSpace`. -/
def baseSlice (N : ℕ) (Ls : ℕ) : MultiSlabTransfer.SliceConfig N Ls := fun _ => 1

/-- Projective transfer map `Φ(u)(A) = log ((T_ℝ e^u)(A) / (T_ℝ e^u)(1))` on `OscSpace`. -/
def projectiveMap (N : ℕ) (β : ℝ) (Ls : ℕ)
    (u : OscSpace (MultiSlabTransfer.SliceConfig N Ls) (baseSlice N Ls)) :
    OscSpace (MultiSlabTransfer.SliceConfig N Ls) (baseSlice N Ls) where
  toContinuousMap :=
    ⟨fun A => Real.log (transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) A /
        transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) (baseSlice N Ls)),
     by
      have hcont : Continuous (transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B))) :=
        continuous_transferOpReal N β Ls (Real.continuous_exp.comp u.toContinuousMap.continuous)
      have hpos : ∀ A,
          0 < transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) A :=
        transferOpReal_pos_of_pos N β Ls (Real.continuous_exp.comp u.toContinuousMap.continuous)
          (fun B => Real.exp_pos _)
      exact (hcont.div_const _).log fun A =>
        div_ne_zero (hpos A).ne' (hpos (baseSlice N Ls)).ne'⟩
  at_base := by
    have hpos := transferOpReal_pos_of_pos N β Ls
      (Real.continuous_exp.comp u.toContinuousMap.continuous) (fun B => Real.exp_pos _)
      (baseSlice N Ls)
    simp

/-- Birkhoff–Hopf projective contraction inequality in oscillation metric:
    `dist (Φ u) (Φ v) ≤ Real.tanh (β * |sliceLinks Ls|) * dist u v`. -/
theorem projectiveMap_dist_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ)
    (u v : OscSpace (MultiSlabTransfer.SliceConfig N Ls) (baseSlice N Ls)) :
    dist (projectiveMap N β Ls u) (projectiveMap N β Ls v) ≤
      Real.tanh (β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)) * dist u v := by
  let X := MultiSlabTransfer.SliceConfig N Ls
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let K := MultiSlabTransfer.wilsonTransferKernel N β Ls
  let E_card : ℝ := ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)
  let k : ℝ := Real.exp (2 * β * E_card)
  let τ : ℝ := Real.tanh (β * E_card)
  have : Nonempty X := ⟨baseSlice N Ls⟩
  have hk_ge : 1 ≤ k := Real.one_le_exp (by positivity)
  have hk_sq : k ^ 2 = Real.exp (4 * β * E_card) := by
    simp only [k, sq, ← Real.exp_add]
    congr 1; ring
  have hτ_eq : τ = (k - 1) / (k + 1) := by
    dsimp only [τ, k]
    rw [tanh_eq_exp_ratio]
    have hexp : Real.exp (2 * (β * E_card)) = Real.exp (2 * β * E_card) := by congr 1; ring
    rw [hexp]
  have hτ_nn : 0 ≤ τ := (tanh_nonneg_and_lt_one (by positivity)).1
  -- Rewrite dist in terms of pairwise differences
  rw [OscSpace.dist_eq, osc_le_iff]
  intro A A'
  set TuA := transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) A
  set TvA := transferOpReal N β Ls (fun B => Real.exp (v.toContinuousMap B)) A
  set TuA' := transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) A'
  set TvA' := transferOpReal N β Ls (fun B => Real.exp (v.toContinuousMap B)) A'
  set Tu0 := transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) (baseSlice N Ls)
  set Tv0 := transferOpReal N β Ls (fun B => Real.exp (v.toContinuousMap B)) (baseSlice N Ls)
  have hTuA : 0 < TuA := transferOpReal_pos_of_pos N β Ls
    (Real.continuous_exp.comp u.toContinuousMap.continuous) (fun _ => Real.exp_pos _) A
  have hTvA : 0 < TvA := transferOpReal_pos_of_pos N β Ls
    (Real.continuous_exp.comp v.toContinuousMap.continuous) (fun _ => Real.exp_pos _) A
  have hTuA' : 0 < TuA' := transferOpReal_pos_of_pos N β Ls
    (Real.continuous_exp.comp u.toContinuousMap.continuous) (fun _ => Real.exp_pos _) A'
  have hTvA' : 0 < TvA' := transferOpReal_pos_of_pos N β Ls
    (Real.continuous_exp.comp v.toContinuousMap.continuous) (fun _ => Real.exp_pos _) A'
  have hTu0 : 0 < Tu0 := transferOpReal_pos_of_pos N β Ls
    (Real.continuous_exp.comp u.toContinuousMap.continuous) (fun _ => Real.exp_pos _) _
  have hTv0 : 0 < Tv0 := transferOpReal_pos_of_pos N β Ls
    (Real.continuous_exp.comp v.toContinuousMap.continuous) (fun _ => Real.exp_pos _) _
  have hdiff_eq :
      ((projectiveMap N β Ls u).toContinuousMap - (projectiveMap N β Ls v).toContinuousMap) A -
      ((projectiveMap N β Ls u).toContinuousMap - (projectiveMap N β Ls v).toContinuousMap) A' =
      Real.log ((TuA * TvA') / (TvA * TuA')) := by
    change (Real.log (TuA / Tu0) - Real.log (TvA / Tv0)) -
      (Real.log (TuA' / Tu0) - Real.log (TvA' / Tv0)) = _
    rw [Real.log_div hTuA.ne' hTu0.ne', Real.log_div hTvA.ne' hTv0.ne',
      Real.log_div hTuA'.ne' hTu0.ne', Real.log_div hTvA'.ne' hTv0.ne',
      Real.log_div (mul_pos hTuA hTvA').ne' (mul_pos hTvA hTuA').ne',
      Real.log_mul hTuA.ne' hTvA'.ne', Real.log_mul hTvA.ne' hTuA'.ne']
    ring
  rw [hdiff_eq]
  set d := u.toContinuousMap - v.toContinuousMap
  set m := infVal d
  set M := supVal d
  have hmM : m ≤ M := by
    have h0 : 0 ≤ osc d := osc_nonneg d
    unfold osc at h0
    linarith
  have hd_osc : dist u v = M - m := rfl
  rw [hd_osc]
  rcases eq_or_lt_of_le hmM with heq | hlt
  · -- Degenerate case m = M: u - v is constant `m`
    have hconst : ∀ B, u.toContinuousMap B - v.toContinuousMap B = m := fun B =>
      le_antisymm (by rw [heq]; exact le_supVal d B) (infVal_le d B)
    have hscale : ∀ C, transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) C =
        Real.exp m * transferOpReal N β Ls (fun B => Real.exp (v.toContinuousMap B)) C := by
      intro C
      unfold transferOpReal
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
      dsimp only
      have hexp : Real.exp (u.toContinuousMap B) = Real.exp m * Real.exp (v.toContinuousMap B) := by
        rw [← Real.exp_add]
        congr 1
        linarith [hconst B]
      rw [hexp]; ring
    have hratio : (TuA * TvA') / (TvA * TuA') = 1 := by
      dsimp only [TuA, TuA']
      rw [hscale A, hscale A']
      have hden : TvA * (Real.exp m * TvA') ≠ 0 :=
        mul_ne_zero hTvA.ne' (mul_ne_zero (Real.exp_pos m).ne' hTvA'.ne')
      rw [div_eq_one_iff_eq hden]
      ring
    rw [hratio, Real.log_one, heq, sub_self, mul_zero]
  · -- Non-degenerate case m < M: convex combination decomposition
    set a := Real.exp m
    set b := Real.exp M
    have ha_pos : 0 < a := Real.exp_pos m
    have hab : a < b := Real.exp_lt_exp.mpr hlt
    have hba_pos : 0 < b - a := by linarith
    set t := Real.exp ((M - m) / 2)
    have ht_ge : 1 ≤ t := Real.one_le_exp (by linarith)
    have ht_sq : b = a * t ^ 2 := by
      simp only [a, b, t, sq, ← Real.exp_add]
      congr 1; ring
    let h : X → ℝ := fun B => Real.exp (u.toContinuousMap B - v.toContinuousMap B)
    let α : X → ℝ := fun B => (b - h B) / (b - a)
    let β' : X → ℝ := fun B => (h B - a) / (b - a)
    have hh_cont : Continuous h :=
      Real.continuous_exp.comp (u.toContinuousMap.continuous.sub v.toContinuousMap.continuous)
    have hα_cont : Continuous α := (continuous_const.sub hh_cont).div_const _
    have hβ'_cont : Continuous β' := (hh_cont.sub continuous_const).div_const _
    have hh_bounds : ∀ B, a ≤ h B ∧ h B ≤ b := fun B =>
      ⟨Real.exp_le_exp.mpr (infVal_le d B), Real.exp_le_exp.mpr (le_supVal d B)⟩
    have hα_nn : ∀ B, 0 ≤ α B := fun B => div_nonneg (by linarith [(hh_bounds B).2]) hba_pos.le
    have hβ'_nn : ∀ B, 0 ≤ β' B := fun B => div_nonneg (by linarith [(hh_bounds B).1]) hba_pos.le
    have hsum_ab : ∀ B, α B + β' B = 1 := fun B => by
      simp only [α, β']
      field_simp [hba_pos.ne']
      ring
    have hcomb_h : ∀ B, h B = a * α B + b * β' B := fun B => by
      simp only [α, β']
      field_simp [hba_pos.ne']
      ring
    have hexp_u : ∀ B, Real.exp (u.toContinuousMap B) = h B * Real.exp (v.toContinuousMap B) := by
      intro B
      simp only [h, ← Real.exp_add]
      congr 1; ring
    let p₁ := ∫ B, K A B * Real.exp (v.toContinuousMap B) * α B ∂μ
    let q₁ := ∫ B, K A B * Real.exp (v.toContinuousMap B) * β' B ∂μ
    let p₂ := ∫ B, K A' B * Real.exp (v.toContinuousMap B) * α B ∂μ
    let q₂ := ∫ B, K A' B * Real.exp (v.toContinuousMap B) * β' B ∂μ
    have hp₁ : 0 ≤ p₁ := integral_nonneg fun B =>
      mul_nonneg (mul_nonneg (MultiSlabTransfer.wilsonTransferKernel_pos N β Ls A B).le
        (Real.exp_pos _).le) (hα_nn B)
    have hq₁ : 0 ≤ q₁ := integral_nonneg fun B =>
      mul_nonneg (mul_nonneg (MultiSlabTransfer.wilsonTransferKernel_pos N β Ls A B).le
        (Real.exp_pos _).le) (hβ'_nn B)
    have hp₂ : 0 ≤ p₂ := integral_nonneg fun B =>
      mul_nonneg (mul_nonneg (MultiSlabTransfer.wilsonTransferKernel_pos N β Ls A' B).le
        (Real.exp_pos _).le) (hα_nn B)
    have hq₂ : 0 ≤ q₂ := integral_nonneg fun B =>
      mul_nonneg (mul_nonneg (MultiSlabTransfer.wilsonTransferKernel_pos N β Ls A' B).le
        (Real.exp_pos _).le) (hβ'_nn B)
    have hv_cont : Continuous (fun B => Real.exp (v.toContinuousMap B)) :=
      Real.continuous_exp.comp v.toContinuousMap.continuous
    have hKA_cont : Continuous (fun B => K A B) :=
      MultiSlabTransfer.continuous_wilsonTransferKernel_right N β Ls A
    have hKA'_cont : Continuous (fun B => K A' B) :=
      MultiSlabTransfer.continuous_wilsonTransferKernel_right N β Ls A'
    have hi_Aα : Integrable (fun B => K A B * Real.exp (v.toContinuousMap B) * α B) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ ((hKA_cont.mul hv_cont).mul hα_cont)
    have hi_Aβ : Integrable (fun B => K A B * Real.exp (v.toContinuousMap B) * β' B) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ ((hKA_cont.mul hv_cont).mul hβ'_cont)
    have hi_A'α : Integrable (fun B => K A' B * Real.exp (v.toContinuousMap B) * α B) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ ((hKA'_cont.mul hv_cont).mul hα_cont)
    have hi_A'β : Integrable (fun B => K A' B * Real.exp (v.toContinuousMap B) * β' B) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ ((hKA'_cont.mul hv_cont).mul hβ'_cont)
    have hTvA_eq : TvA = p₁ + q₁ := by
      dsimp only [TvA, transferOpReal, p₁, q₁]
      rw [← integral_add hi_Aα hi_Aβ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
      dsimp only [K]
      have := hsum_ab B
      calc MultiSlabTransfer.wilsonTransferKernel N β Ls A B * Real.exp (v.toContinuousMap B)
          = MultiSlabTransfer.wilsonTransferKernel N β Ls A B *
              Real.exp (v.toContinuousMap B) * (α B + β' B) := by rw [this, mul_one]
        _ = MultiSlabTransfer.wilsonTransferKernel N β Ls A B *
              Real.exp (v.toContinuousMap B) * α B +
              MultiSlabTransfer.wilsonTransferKernel N β Ls A B *
                Real.exp (v.toContinuousMap B) * β' B := by ring
    have hTvA'_eq : TvA' = p₂ + q₂ := by
      dsimp only [TvA', transferOpReal, p₂, q₂]
      rw [← integral_add hi_A'α hi_A'β]
      refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
      dsimp only [K]
      have := hsum_ab B
      calc MultiSlabTransfer.wilsonTransferKernel N β Ls A' B * Real.exp (v.toContinuousMap B)
          = MultiSlabTransfer.wilsonTransferKernel N β Ls A' B *
              Real.exp (v.toContinuousMap B) * (α B + β' B) := by rw [this, mul_one]
        _ = MultiSlabTransfer.wilsonTransferKernel N β Ls A' B *
              Real.exp (v.toContinuousMap B) * α B +
              MultiSlabTransfer.wilsonTransferKernel N β Ls A' B *
                Real.exp (v.toContinuousMap B) * β' B := by ring
    have hTuA_eq : TuA = a * (p₁ + t ^ 2 * q₁) := by
      dsimp only [TuA, transferOpReal, p₁, q₁]
      have h1 : a * (∫ B, K A B * Real.exp (v.toContinuousMap B) * α B ∂μ) +
          b * (∫ B, K A B * Real.exp (v.toContinuousMap B) * β' B ∂μ) =
          ∫ B, K A B * Real.exp (u.toContinuousMap B) ∂μ := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hi_Aα.const_mul a) (hi_Aβ.const_mul b)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
        dsimp only
        rw [hexp_u B, hcomb_h B]
        ring
      rw [← h1, ht_sq]
      ring
    have hTuA'_eq : TuA' = a * (p₂ + t ^ 2 * q₂) := by
      dsimp only [TuA', transferOpReal, p₂, q₂]
      have h1 : a * (∫ B, K A' B * Real.exp (v.toContinuousMap B) * α B ∂μ) +
          b * (∫ B, K A' B * Real.exp (v.toContinuousMap B) * β' B ∂μ) =
          ∫ B, K A' B * Real.exp (u.toContinuousMap B) ∂μ := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hi_A'α.const_mul a) (hi_A'β.const_mul b)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
        dsimp only
        rw [hexp_u B, hcomb_h B]
        ring
      rw [← h1, ht_sq]
      ring
    -- Cross-ratio inequality `q₁ * p₂ ≤ k² * (p₁ * q₂)`
    have hcr : q₁ * p₂ ≤ k ^ 2 * (p₁ * q₂) := by
      have hmul_lhs : q₁ * p₂ =
          ∫ q : X × X,
            (K A q.1 * K A' q.2) *
              (Real.exp (v.toContinuousMap q.1) * β' q.1 *
                (Real.exp (v.toContinuousMap q.2) * α q.2)) ∂(μ.prod μ) := by
        dsimp only [q₁, p₂]
        rw [← integral_prod_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        ring
      have hmul_rhs : p₁ * q₂ =
          ∫ q : X × X,
            (K A q.2 * K A' q.1) *
              (Real.exp (v.toContinuousMap q.1) * β' q.1 *
                (Real.exp (v.toContinuousMap q.2) * α q.2)) ∂(μ.prod μ) := by
        dsimp only [p₁, q₂]
        rw [mul_comm, ← integral_prod_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        ring
      rw [hmul_lhs, hmul_rhs, ← integral_const_mul]
      refine integral_mono ?_ ?_ ?_
      · exact MultiSlabTransfer.integrable_continuous_compact (μ.prod μ)
          ((((hKA_cont.comp continuous_fst).mul (hKA'_cont.comp continuous_snd))).mul
            (((hv_cont.comp continuous_fst).mul (hβ'_cont.comp continuous_fst)).mul
              ((hv_cont.comp continuous_snd).mul (hα_cont.comp continuous_snd))))
      · exact (MultiSlabTransfer.integrable_continuous_compact (μ.prod μ)
          ((((hKA_cont.comp continuous_snd).mul (hKA'_cont.comp continuous_fst))).mul
            (((hv_cont.comp continuous_fst).mul (hβ'_cont.comp continuous_fst)).mul
              ((hv_cont.comp continuous_snd).mul (hα_cont.comp continuous_snd))))).const_mul _
      · intro q
        have hKcr := wilsonTransferKernel_cross_ratio_mul hN hβ Ls A A' q.1 q.2
        rw [← hk_sq] at hKcr
        have hwt : 0 ≤ Real.exp (v.toContinuousMap q.1) * β' q.1 *
            (Real.exp (v.toContinuousMap q.2) * α q.2) :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (hβ'_nn q.1))
            (mul_nonneg (Real.exp_pos _).le (hα_nn q.2))
        calc (K A q.1 * K A' q.2) *
              (Real.exp (v.toContinuousMap q.1) * β' q.1 *
                (Real.exp (v.toContinuousMap q.2) * α q.2))
            ≤ (k ^ 2 * (K A q.2 * K A' q.1)) *
                (Real.exp (v.toContinuousMap q.1) * β' q.1 *
                  (Real.exp (v.toContinuousMap q.2) * α q.2)) :=
              mul_le_mul_of_nonneg_right hKcr hwt
          _ = k ^ 2 * ((K A q.2 * K A' q.1) *
                (Real.exp (v.toContinuousMap q.1) * β' q.1 *
                  (Real.exp (v.toContinuousMap q.2) * α q.2))) := by ring
    -- Apply 4-point Birkhoff inequality
    have h4pt := birkhoff_four_point_ineq hp₁ hq₁ hp₂ hq₂ (hTvA'_eq ▸ hTvA') ht_ge hk_ge hcr
    have hratio_le : (TuA * TvA') / (TvA * TuA') ≤ ((t * k + 1) / (t + k)) ^ 2 := by
      rw [hTuA_eq, hTvA_eq, hTuA'_eq, hTvA'_eq]
      have hd1 : 0 < (p₁ + q₁) * (a * (p₂ + t ^ 2 * q₂)) := by
        rw [← hTvA_eq, ← hTuA'_eq]; exact mul_pos hTvA hTuA'
      have hd2 : 0 < (t + k) ^ 2 := sq_pos_of_pos (by linarith)
      rw [div_pow, div_le_div_iff₀ hd1 hd2]
      have hmul := mul_le_mul_of_nonneg_left h4pt ha_pos.le
      linarith
    have hpos_ratio : 0 < (TuA * TvA') / (TvA * TuA') :=
      div_pos (mul_pos hTuA hTvA') (mul_pos hTvA hTuA')
    have htk_pos : 0 < (t * k + 1) / (t + k) := div_pos (by nlinarith) (by linarith)
    calc Real.log ((TuA * TvA') / (TvA * TuA'))
        ≤ Real.log (((t * k + 1) / (t + k)) ^ 2) := Real.log_le_log hpos_ratio hratio_le
      _ = 2 * Real.log ((t * k + 1) / (t + k)) := by
          rw [Real.log_pow]; norm_num
      _ ≤ 2 * (((k - 1) / (k + 1)) * Real.log t) :=
          mul_le_mul_of_nonneg_left (log_birkhoff_ratio_le hk_ge ht_ge) zero_le_two
      _ = τ * (M - m) := by
          rw [hτ_eq, Real.log_exp]
          ring

/-- Existence, strict positivity, normalization, eigenvalue bound `0 < lam₀ ≤ 1`, and exact
    3D gauge invariance of the Perron–Frobenius ground state `(φ₀, lam₀)` of `transferOp`. -/
theorem exists_perron_frobenius_ground_state {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ) :
    let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
    ∃ (φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ) (lam₀ : ℝ),
      Continuous φ₀ ∧
      (∀ A, 0 < φ₀ A) ∧
      (∫ A, (φ₀ A) ^ 2 ∂μ = 1) ∧
      0 < lam₀ ∧ lam₀ ≤ 1 ∧
      MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
        (fun A => (lam₀ : ℂ) * (φ₀ A : ℂ)) ∧
      (∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
        φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A) := by
  intro μ
  let X := MultiSlabTransfer.SliceConfig N Ls
  let τ : ℝ := Real.tanh (β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ))
  have hτ := tanh_nonneg_and_lt_one (show 0 ≤ β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)
    by positivity)
  let Knn : ℝ≥0 := ⟨τ, hτ.1⟩
  have hK_lt : Knn < 1 := by exact_mod_cast hτ.2
  have hLip : LipschitzWith Knn (projectiveMap N β Ls) :=
    LipschitzWith.of_dist_le_mul fun u v => projectiveMap_dist_le hN hβ Ls u v
  have hContr : ContractingWith Knn (projectiveMap N β Ls) := ⟨hK_lt, hLip⟩
  obtain ⟨u, hu_fix, _, _⟩ :=
    hContr.exists_fixedPoint (OscSpace.zero (baseSlice N Ls)) (edist_ne_top _ _)
  -- Unpack fixed point `Φ u = u`
  set lam₀ : ℝ :=
    transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) (baseSlice N Ls)
  have hlam₀_pos : 0 < lam₀ := transferOpReal_pos_of_pos N β Ls
    (Real.continuous_exp.comp u.toContinuousMap.continuous) (fun _ => Real.exp_pos _) _
  have heig_raw : ∀ A : X,
      transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) A =
        lam₀ * Real.exp (u.toContinuousMap A) := by
    intro A
    have hA : (projectiveMap N β Ls u).toContinuousMap A = u.toContinuousMap A :=
      congrArg (fun w : OscSpace X (baseSlice N Ls) => w.toContinuousMap A) hu_fix
    change Real.log (transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) A / lam₀) =
      u.toContinuousMap A at hA
    have hposA : 0 < transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) A :=
      transferOpReal_pos_of_pos N β Ls
        (Real.continuous_exp.comp u.toContinuousMap.continuous) (fun _ => Real.exp_pos _) A
    have hdiv : transferOpReal N β Ls (fun B => Real.exp (u.toContinuousMap B)) A / lam₀ =
        Real.exp (u.toContinuousMap A) := by
      rw [← hA, Real.exp_log (div_pos hposA hlam₀_pos)]
    rw [mul_comm]
    exact (div_eq_iff hlam₀_pos.ne').mp hdiv
  -- Normalize `e^u` in `L²(μ)`
  set normSq : ℝ := ∫ A : X, (Real.exp (u.toContinuousMap A)) ^ 2 ∂μ
  have hnormSq_pos : 0 < normSq := by
    have hcont : Continuous (fun A : X => (Real.exp (u.toContinuousMap A)) ^ 2) :=
      (Real.continuous_exp.comp u.toContinuousMap.continuous).pow 2
    obtain ⟨A₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
      (⟨baseSlice N Ls, Set.mem_univ _⟩ : (Set.univ : Set X).Nonempty) hcont.continuousOn
    have hm_pos : 0 < (Real.exp (u.toContinuousMap A₀)) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    have hmon : ∫ _A : X, (Real.exp (u.toContinuousMap A₀)) ^ 2 ∂μ ≤ normSq :=
      integral_mono (integrable_const _) (MultiSlabTransfer.integrable_continuous_compact μ hcont)
        (fun A => hmin (Set.mem_univ A))
    have hconst : ∫ _A : X, (Real.exp (u.toContinuousMap A₀)) ^ 2 ∂μ =
        (Real.exp (u.toContinuousMap A₀)) ^ 2 := by
      dsimp only [μ]
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    linarith
  set c : ℝ := (Real.sqrt normSq)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hnormSq_pos)
  let φ₀ : X → ℝ := fun A => c * Real.exp (u.toContinuousMap A)
  have hφ₀_cont : Continuous φ₀ :=
    continuous_const.mul (Real.continuous_exp.comp u.toContinuousMap.continuous)
  have hφ₀_pos : ∀ A, 0 < φ₀ A := fun A => mul_pos hc_pos (Real.exp_pos _)
  have hφ₀_norm : ∫ A : X, (φ₀ A) ^ 2 ∂μ = 1 := by
    have hpt : (fun A : X => (φ₀ A) ^ 2) =
        fun A => c ^ 2 * (Real.exp (u.toContinuousMap A)) ^ 2 := by
      funext A; simp only [φ₀]; ring
    rw [hpt, integral_const_mul]
    simp only [c, inv_pow, Real.sq_sqrt hnormSq_pos.le]
    exact inv_mul_cancel₀ hnormSq_pos.ne'
  have hφ₀_eig_real : ∀ A : X, transferOpReal N β Ls φ₀ A = lam₀ * φ₀ A := by
    intro A
    unfold transferOpReal
    have hpt : (fun B => MultiSlabTransfer.wilsonTransferKernel N β Ls A B * φ₀ B) =
        fun B => c * (MultiSlabTransfer.wilsonTransferKernel N β Ls A B *
          Real.exp (u.toContinuousMap B)) := by
      funext B; simp only [φ₀]; ring
    rw [hpt, integral_const_mul]
    have hA := heig_raw A
    unfold transferOpReal at hA
    rw [hA]
    simp only [φ₀]
    ring
  have hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ) := by
    funext A
    rw [transferOp_ofReal_eq, hφ₀_eig_real A]
    push_cast
    rfl
  -- Upper bound `lam₀ ≤ 1` via maximum principle
  have hlam₀_le : lam₀ ≤ 1 := by
    obtain ⟨A_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn
      (⟨baseSlice N Ls, Set.mem_univ _⟩ : (Set.univ : Set X).Nonempty) hφ₀_cont.continuousOn
    have hbound : transferOpReal N β Ls φ₀ A_max ≤ φ₀ A_max := by
      unfold transferOpReal
      have hmon : ∫ B : X, MultiSlabTransfer.wilsonTransferKernel N β Ls A_max B * φ₀ B ∂μ ≤
          ∫ _B : X, φ₀ A_max ∂μ := by
        refine integral_mono
          (MultiSlabTransfer.integrable_continuous_compact μ
            ((MultiSlabTransfer.continuous_wilsonTransferKernel_right N β Ls A_max).mul hφ₀_cont))
          (integrable_const _) (fun B => ?_)
        calc MultiSlabTransfer.wilsonTransferKernel N β Ls A_max B * φ₀ B
            ≤ 1 * φ₀ A_max := mul_le_mul
                (MultiSlabTransfer.wilsonTransferKernel_le_one hN hβ Ls A_max B)
                (hmax (Set.mem_univ B)) (hφ₀_pos B).le zero_le_one
          _ = φ₀ A_max := one_mul _
      have hconst : ∫ _B : X, φ₀ A_max ∂μ = φ₀ A_max := by
        dsimp only [μ]
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      linarith
    rw [hφ₀_eig_real A_max] at hbound
    exact le_of_mul_le_mul_right (by simpa using hbound) (hφ₀_pos A_max)
  -- Exact 3D gauge invariance of `φ₀` via uniqueness theorem `transferOp_ground_state_unique_real`
  have hφ₀_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : X),
      φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A := by
    intro h
    let ψ : X → ℝ := fun A => φ₀ (MultiSlabTransfer.sliceGaugeAct h A)
    have hψ_cont : Continuous ψ := hφ₀_cont.comp (continuous_sliceGaugeAct N Ls h)
    have hψ_eig_real : ∀ A : X, transferOpReal N β Ls ψ A = lam₀ * ψ A := by
      intro A
      unfold transferOpReal
      have hmp := measurePreserving_sliceGaugeAct N Ls h
      have hrew : ∫ B : X, MultiSlabTransfer.wilsonTransferKernel N β Ls A B * ψ B ∂μ =
          ∫ B : X, MultiSlabTransfer.wilsonTransferKernel N β Ls
            (MultiSlabTransfer.sliceGaugeAct h A) (MultiSlabTransfer.sliceGaugeAct h B) *
            φ₀ (MultiSlabTransfer.sliceGaugeAct h B) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
        dsimp only
        rw [wilsonTransferKernel_sliceGaugeAct N β Ls h A B]
      rw [hrew]
      have hcomp := hmp.integral_comp (sliceGaugeActEquiv N Ls h).measurableEmbedding
        (fun B' => MultiSlabTransfer.wilsonTransferKernel N β Ls
          (MultiSlabTransfer.sliceGaugeAct h A) B' * φ₀ B')
      change ∫ B : X, (fun B' => MultiSlabTransfer.wilsonTransferKernel N β Ls
          (MultiSlabTransfer.sliceGaugeAct h A) B' * φ₀ B')
          (MultiSlabTransfer.sliceGaugeAct h B) ∂μ = _
      rw [hcomp]
      exact hφ₀_eig_real (MultiSlabTransfer.sliceGaugeAct h A)
    have hψ_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (ψ B : ℂ)) =
        fun A => (lam₀ : ℂ) * (ψ A : ℂ) := by
      funext A
      rw [transferOp_ofReal_eq, hψ_eig_real A]
      push_cast; rfl
    obtain ⟨γ, hγ⟩ := MultiSlabTransfer.transferOp_ground_state_unique_real N β Ls φ₀ lam₀
      hφ₀_cont hφ₀_pos hlam₀_pos hφ₀_eig ψ hψ_cont hψ_eig
    have hγ_pos : 0 < γ := by
      have h0 := hγ (baseSlice N Ls)
      have hL : 0 < ψ (baseSlice N Ls) := hφ₀_pos _
      have hR : 0 < φ₀ (baseSlice N Ls) := hφ₀_pos _
      nlinarith
    have hγ_sq : γ ^ 2 = 1 := by
      have hmp := measurePreserving_sliceGaugeAct N Ls h
      have hint1 : ∫ A : X, (ψ A) ^ 2 ∂μ = ∫ A : X, (φ₀ A) ^ 2 ∂μ :=
        hmp.integral_comp (sliceGaugeActEquiv N Ls h).measurableEmbedding (fun A => (φ₀ A) ^ 2)
      have hint2 : ∫ A : X, (ψ A) ^ 2 ∂μ = γ ^ 2 * ∫ A : X, (φ₀ A) ^ 2 ∂μ := by
        have hpt : (fun A : X => (ψ A) ^ 2) = fun A => γ ^ 2 * (φ₀ A) ^ 2 := by
          funext A; rw [hγ A]; ring
        rw [hpt, integral_const_mul]
      rw [hφ₀_norm] at hint1 hint2
      linarith
    have hγ_one : γ = 1 := by nlinarith
    intro A
    simpa [ψ, hγ_one] using hγ A
  exact ⟨φ₀, lam₀, hφ₀_cont, hφ₀_pos, hφ₀_norm, hlam₀_pos, hlam₀_le, hφ₀_eig, hφ₀_gauge⟩

/-! ## 6. Doob `h`-Transform, Sharp Dobrushin Contraction & All-Coupling `L²` Spectral Gap -/

section DoobTransform

variable {N : ℕ} {β : ℝ} {Ls : ℕ}
variable (φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ) (lam₀ : ℝ)

/-- Doob `h`-transformed symmetric Markov kernel `p(A, B) = K(A, B) / (lam₀ * φ₀ A * φ₀ B)`. -/
def doobKernel (A B : MultiSlabTransfer.SliceConfig N Ls) : ℝ :=
  MultiSlabTransfer.wilsonTransferKernel N β Ls A B / (lam₀ * φ₀ A * φ₀ B)

/-- Real Doob `h`-transformed Markov operator `(P_ℝ g)(A) = ∫ p(A, B) g(B) φ₀(B)² dμ(B)`. -/
def doobOpReal (g : MultiSlabTransfer.SliceConfig N Ls → ℝ)
    (A : MultiSlabTransfer.SliceConfig N Ls) : ℝ :=
  ∫ B : MultiSlabTransfer.SliceConfig N Ls,
    doobKernel (β := β) φ₀ lam₀ A B * g B * (φ₀ B) ^ 2
    ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)

/-- Complex Doob `h`-transformed Markov operator `(P g)(A) = ∫ p(A, B) φ₀(B)² g(B) dμ(B)`. -/
def doobOpComplex (h : MultiSlabTransfer.SliceConfig N Ls → ℂ)
    (A : MultiSlabTransfer.SliceConfig N Ls) : ℂ :=
  ∫ B : MultiSlabTransfer.SliceConfig N Ls,
    ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) * h B
    ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)

lemma doobKernel_pos (hφ₀_pos : ∀ A, 0 < φ₀ A) (hlam₀_pos : 0 < lam₀)
    (A B : MultiSlabTransfer.SliceConfig N Ls) :
    0 < doobKernel (β := β) φ₀ lam₀ A B :=
  div_pos (MultiSlabTransfer.wilsonTransferKernel_pos N β Ls A B)
    (mul_pos (mul_pos hlam₀_pos (hφ₀_pos A)) (hφ₀_pos B))

lemma doobKernel_symm (A B : MultiSlabTransfer.SliceConfig N Ls) :
    doobKernel (β := β) φ₀ lam₀ A B = doobKernel (β := β) φ₀ lam₀ B A := by
  unfold doobKernel
  rw [MultiSlabTransfer.wilsonTransferKernel_symm N β Ls A B]
  congr 1; ring

lemma continuous_doobKernel (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hlam₀_pos : 0 < lam₀) :
    Continuous (Function.uncurry (doobKernel (β := β) φ₀ lam₀)) := by
  unfold Function.uncurry doobKernel
  refine (MultiSlabTransfer.continuous_wilsonTransferKernel N β Ls).div ?_ fun q =>
    (mul_pos (mul_pos hlam₀_pos (hφ₀_pos q.1)) (hφ₀_pos q.2)).ne'
  exact (continuous_const.mul (hφ₀_cont.comp continuous_fst)).mul (hφ₀_cont.comp continuous_snd)

lemma continuous_doobKernel_right (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hlam₀_pos : 0 < lam₀) (A : MultiSlabTransfer.SliceConfig N Ls) :
    Continuous (fun B => doobKernel (β := β) φ₀ lam₀ A B) := by
  unfold doobKernel
  exact (MultiSlabTransfer.continuous_wilsonTransferKernel_right N β Ls A).div
    (continuous_const.mul hφ₀_cont)
    fun B => (mul_pos (mul_pos hlam₀_pos (hφ₀_pos A)) (hφ₀_pos B)).ne'

/-- Markov property: `∫ p(A, B) * φ₀(B)² dμ(B) = 1`. -/
lemma doobKernel_integral_eq_one
    (hφ₀_pos : ∀ A, 0 < φ₀ A) (hlam₀_pos : 0 < lam₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (A : MultiSlabTransfer.SliceConfig N Ls) :
    ∫ B : MultiSlabTransfer.SliceConfig N Ls,
      doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2
      ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1 := by
  have hpt : (fun B => doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2) =
      fun B => (lam₀ * φ₀ A)⁻¹ *
        (MultiSlabTransfer.wilsonTransferKernel N β Ls A B * φ₀ B) := by
    funext B
    unfold doobKernel
    field_simp [hlam₀_pos.ne', (hφ₀_pos A).ne', (hφ₀_pos B).ne']
  rw [hpt, integral_const_mul]
  have heig_re : ∫ B : MultiSlabTransfer.SliceConfig N Ls,
      MultiSlabTransfer.wilsonTransferKernel N β Ls A B * φ₀ B
      ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = lam₀ * φ₀ A := by
    rw [← MultiSlabTransfer.transferOp_ofReal_re]
    have := congrArg Complex.re (congrFun hφ₀_eig A)
    simpa using this
  rw [heig_re]
  exact inv_mul_cancel₀ (mul_pos hlam₀_pos (hφ₀_pos A)).ne'

/-- Cross-ratio invariance under the Doob `h`-transform. -/
lemma doobKernel_cross_ratio_mul (hN : 1 ≤ N) (hβ : 0 ≤ β)
    (hφ₀_pos : ∀ A, 0 < φ₀ A) (hlam₀_pos : 0 < lam₀)
    (A A' B B' : MultiSlabTransfer.SliceConfig N Ls) :
    doobKernel (β := β) φ₀ lam₀ A B * doobKernel (β := β) φ₀ lam₀ A' B' ≤
      Real.exp (4 * β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)) *
        (doobKernel (β := β) φ₀ lam₀ A B' * doobKernel (β := β) φ₀ lam₀ A' B) := by
  unfold doobKernel
  have hden : 0 < (lam₀ * φ₀ A * φ₀ B) * (lam₀ * φ₀ A' * φ₀ B') :=
    mul_pos (mul_pos (mul_pos hlam₀_pos (hφ₀_pos A)) (hφ₀_pos B))
      (mul_pos (mul_pos hlam₀_pos (hφ₀_pos A')) (hφ₀_pos B'))
  have hden_eq : (lam₀ * φ₀ A * φ₀ B) * (lam₀ * φ₀ A' * φ₀ B') =
      (lam₀ * φ₀ A * φ₀ B') * (lam₀ * φ₀ A' * φ₀ B) := by ring
  have hcr := wilsonTransferKernel_cross_ratio_mul hN hβ Ls A A' B B'
  calc MultiSlabTransfer.wilsonTransferKernel N β Ls A B / (lam₀ * φ₀ A * φ₀ B) *
        (MultiSlabTransfer.wilsonTransferKernel N β Ls A' B' / (lam₀ * φ₀ A' * φ₀ B'))
      = (MultiSlabTransfer.wilsonTransferKernel N β Ls A B *
          MultiSlabTransfer.wilsonTransferKernel N β Ls A' B') /
          ((lam₀ * φ₀ A * φ₀ B) * (lam₀ * φ₀ A' * φ₀ B')) := by rw [div_mul_div_comm]
    _ ≤ (Real.exp (4 * β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)) *
          (MultiSlabTransfer.wilsonTransferKernel N β Ls A B' *
            MultiSlabTransfer.wilsonTransferKernel N β Ls A' B)) /
          ((lam₀ * φ₀ A * φ₀ B) * (lam₀ * φ₀ A' * φ₀ B')) :=
        div_le_div_of_nonneg_right hcr hden.le
    _ = Real.exp (4 * β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)) *
          (MultiSlabTransfer.wilsonTransferKernel N β Ls A B' / (lam₀ * φ₀ A * φ₀ B') *
            (MultiSlabTransfer.wilsonTransferKernel N β Ls A' B / (lam₀ * φ₀ A' * φ₀ B))) := by
        rw [hden_eq, div_mul_div_comm, mul_div_assoc]

lemma continuous_doobOpReal (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hlam₀_pos : 0 < lam₀) {g : MultiSlabTransfer.SliceConfig N Ls → ℝ} (hg : Continuous g) :
    Continuous (doobOpReal (β := β) φ₀ lam₀ g) := by
  have hcont_f : Continuous (Function.uncurry
      fun A B => doobKernel (β := β) φ₀ lam₀ A B * g B * (φ₀ B) ^ 2) :=
    ((continuous_doobKernel (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos).mul
      (hg.comp continuous_snd)).mul ((hφ₀_cont.pow 2).comp continuous_snd)
  have h := continuous_parametric_integral_of_continuous
    (μ := MultiSlabTransfer.sliceHaarMeasure N Ls)
    (f := fun A B => doobKernel (β := β) φ₀ lam₀ A B * g B * (φ₀ B) ^ 2)
    hcont_f isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

lemma continuous_doobOpComplex (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hlam₀_pos : 0 < lam₀) {h : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hh : Continuous h) :
    Continuous (doobOpComplex (β := β) φ₀ lam₀ h) := by
  have hcont_f : Continuous (Function.uncurry
      fun A B => ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) * h B) :=
    (Complex.continuous_ofReal.comp
      ((continuous_doobKernel (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos).mul
        ((hφ₀_cont.pow 2).comp continuous_snd))).mul (hh.comp continuous_snd)
  have hc := continuous_parametric_integral_of_continuous
    (μ := MultiSlabTransfer.sliceHaarMeasure N Ls)
    (f := fun A B => ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) * h B)
    hcont_f isCompact_univ
  rw [Measure.restrict_univ] at hc
  exact hc

/-- Sharp Dobrushin total-variation bound:
    `(1/2) * ∫ |p(A, B) - p(A', B)| * φ₀(B)² dμ(B) ≤ tanh(β * |sliceLinks Ls|)`. -/
lemma dobrushin_tv_bound (hN : 1 ≤ N) (hβ : 0 ≤ β)
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A) (hlam₀_pos : 0 < lam₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (A A' : MultiSlabTransfer.SliceConfig N Ls) :
    (1 / 2 : ℝ) * ∫ B : MultiSlabTransfer.SliceConfig N Ls,
        |doobKernel (β := β) φ₀ lam₀ A B - doobKernel (β := β) φ₀ lam₀ A' B| * (φ₀ B) ^ 2
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
      Real.tanh (β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)) := by
  let X := MultiSlabTransfer.SliceConfig N Ls
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let p := doobKernel (β := β) φ₀ lam₀
  let E_card : ℝ := ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)
  let k : ℝ := Real.exp (2 * β * E_card)
  let D : ℝ := Real.exp (4 * β * E_card)
  have hk_ge : 1 ≤ k := Real.one_le_exp (by positivity)
  have hD_eq : D = k ^ 2 := by
    simp only [D, k, sq, ← Real.exp_add]
    congr 1; ring
  have hτ_eq : Real.tanh (β * E_card) = (k - 1) / (k + 1) := by
    rw [tanh_eq_exp_ratio]
    simp only [k]
    have hexp : Real.exp (2 * (β * E_card)) = Real.exp (2 * β * E_card) := by congr 1; ring
    rw [hexp]
  have hp_pos : ∀ U V, 0 < p U V := doobKernel_pos (β := β) φ₀ lam₀ hφ₀_pos hlam₀_pos
  have hp_int : ∀ U, ∫ B, p U B * (φ₀ B) ^ 2 ∂μ = 1 :=
    doobKernel_integral_eq_one (β := β) φ₀ lam₀ hφ₀_pos hlam₀_pos hφ₀_eig
  have hp_cont_A : Continuous (fun B => p A B) :=
    continuous_doobKernel_right (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos A
  have hp_cont_A' : Continuous (fun B => p A' B) :=
    continuous_doobKernel_right (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos A'
  rcases eq_or_lt_of_le hk_ge with hk1 | hk_gt
  · -- Case k = 1 (D = 1, τ = 0): cross-ratio forces p(A, B) = p(A', B) identically
    have hD1 : D = 1 := by rw [hD_eq, ← hk1]; norm_num
    have hp_eq : ∀ B : X, p A B = p A' B := by
      intro B
      have h1 : ∀ B' : X, p A B * p A' B' = p A B' * p A' B := fun B' => by
        have hle1 := doobKernel_cross_ratio_mul (β := β) φ₀ lam₀ hN hβ hφ₀_pos hlam₀_pos A A' B B'
        have hle2 := doobKernel_cross_ratio_mul (β := β) φ₀ lam₀ hN hβ hφ₀_pos hlam₀_pos A' A B B'
        change p A B * p A' B' ≤ D * (p A B' * p A' B) at hle1
        change p A' B * p A B' ≤ D * (p A' B' * p A B) at hle2
        rw [hD1, one_mul] at hle1 hle2
        linarith
      have hint := congrArg (fun f : X → ℝ => ∫ B', f B' * (φ₀ B') ^ 2 ∂μ) (funext h1)
      have hL : ∫ B', (p A B * p A' B') * (φ₀ B') ^ 2 ∂μ = p A B := by
        have hpt : (fun B' => (p A B * p A' B') * (φ₀ B') ^ 2) =
            fun B' => p A B * (p A' B' * (φ₀ B') ^ 2) := by funext B'; ring
        rw [hpt, integral_const_mul, hp_int A', mul_one]
      have hR : ∫ B', (p A B' * p A' B) * (φ₀ B') ^ 2 ∂μ = p A' B := by
        have hpt : (fun B' => (p A B' * p A' B) * (φ₀ B') ^ 2) =
            fun B' => p A' B * (p A B' * (φ₀ B') ^ 2) := by funext B'; ring
        rw [hpt, integral_const_mul, hp_int A, mul_one]
      linarith
    have hzero : ∫ B : X, |p A B - p A' B| * (φ₀ B) ^ 2 ∂μ = 0 := by
      have hpt : (fun B : X => |p A B - p A' B| * (φ₀ B) ^ 2) = fun _ => (0 : ℝ) := by
        funext B; rw [hp_eq B, sub_self, abs_zero, zero_mul]
      rw [hpt, integral_zero]
    rw [hzero, mul_zero]
    exact (tanh_nonneg_and_lt_one (by positivity)).1
  · -- Case k > 1 (D = k² > 1): chord bound + exact algebraic Dobrushin identity
    have hD_gt : 1 < D := by rw [hD_eq]; nlinarith
    let r : X → ℝ := fun B => p A B / p A' B
    have hr_cont : Continuous r := hp_cont_A.div hp_cont_A' fun B => (hp_pos A' B).ne'
    obtain ⟨B₀, _, hB₀_min⟩ := isCompact_univ.exists_isMinOn
      (⟨baseSlice N Ls, Set.mem_univ _⟩ : (Set.univ : Set X).Nonempty) hr_cont.continuousOn
    set m : ℝ := r B₀
    have hm_pos : 0 < m := div_pos (hp_pos A B₀) (hp_pos A' B₀)
    have hr_ge : ∀ B, m ≤ r B := fun B => hB₀_min (Set.mem_univ B)
    have hr_le : ∀ B, r B ≤ D * m := fun B => by
      have hcr := doobKernel_cross_ratio_mul (β := β) φ₀ lam₀ hN hβ hφ₀_pos hlam₀_pos A A' B B₀
      change p A B * p A' B₀ ≤ D * (p A B₀ * p A' B) at hcr
      have hden : 0 < p A' B * p A' B₀ := mul_pos (hp_pos A' B) (hp_pos A' B₀)
      dsimp only [r, m]
      rw [mul_div_assoc', div_le_div_iff₀ (hp_pos A' B) (hp_pos A' B₀)]
      linarith
    have hm_le_one : m ≤ 1 := by
      have hmon : ∫ B, m * (p A' B * (φ₀ B) ^ 2) ∂μ ≤ ∫ B, p A B * (φ₀ B) ^ 2 ∂μ := by
        refine integral_mono
          ((MultiSlabTransfer.integrable_continuous_compact μ
            (hp_cont_A'.mul (hφ₀_cont.pow 2))).const_mul m)
          (MultiSlabTransfer.integrable_continuous_compact μ
            (hp_cont_A.mul (hφ₀_cont.pow 2))) (fun B => ?_)
        have h1 : m * p A' B ≤ p A B := (le_div_iff₀ (hp_pos A' B)).mp (hr_ge B)
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (φ₀ B))
        linarith
      rw [integral_const_mul, hp_int A', hp_int A, mul_one] at hmon
      exact hmon
    have hone_le_Dm : 1 ≤ D * m := by
      have hmon : ∫ B, p A B * (φ₀ B) ^ 2 ∂μ ≤ ∫ B, (D * m) * (p A' B * (φ₀ B) ^ 2) ∂μ := by
        refine integral_mono
          (MultiSlabTransfer.integrable_continuous_compact μ
            (hp_cont_A.mul (hφ₀_cont.pow 2)))
          ((MultiSlabTransfer.integrable_continuous_compact μ
            (hp_cont_A'.mul (hφ₀_cont.pow 2))).const_mul (D * m)) (fun B => ?_)
        have h1 : p A B ≤ D * m * p A' B := (div_le_iff₀ (hp_pos A' B)).mp (hr_le B)
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (φ₀ B))
        linarith
      rw [integral_const_mul, hp_int A', hp_int A, mul_one] at hmon
      exact hmon
    have hden_pos : 0 < (D - 1) * m := mul_pos (by linarith) hm_pos
    -- Pointwise chord bound multiplied by `p A' B * (φ₀ B)²`
    have hpt_bound : ∀ B : X,
        |p A B - p A' B| * (φ₀ B) ^ 2 ≤
          (((D * m - 1) * (1 - m) * 2 / ((D - 1) * m)) * (p A' B * (φ₀ B) ^ 2)) +
          ((D * m - 1 - (1 - m)) / ((D - 1) * m)) * ((p A B - p A' B) * (φ₀ B) ^ 2) := by
      intro B
      have hchord := dobrushin_chord_bound hD_gt hm_pos hm_le_one hone_le_Dm (hr_ge B) (hr_le B)
      have hmul := mul_le_mul_of_nonneg_right hchord
        (mul_nonneg (hp_pos A' B).le (sq_nonneg (φ₀ B)))
      have hL : |r B - 1| * (p A' B * (φ₀ B) ^ 2) = |p A B - p A' B| * (φ₀ B) ^ 2 := by
        have h1 : |r B - 1| * p A' B = |p A B - p A' B| := by
          calc |r B - 1| * p A' B
              = |r B - 1| * |p A' B| := by rw [abs_of_pos (hp_pos A' B)]
            _ = |(r B - 1) * p A' B| := (abs_mul _ _).symm
            _ = |p A B - p A' B| := by
                congr 1
                dsimp only [r]
                field_simp [(hp_pos A' B).ne']
        calc |r B - 1| * (p A' B * (φ₀ B) ^ 2)
            = (|r B - 1| * p A' B) * (φ₀ B) ^ 2 := by ring
          _ = |p A B - p A' B| * (φ₀ B) ^ 2 := by rw [h1]
      have hR : ((D * m - r B) * (1 - m) + (r B - m) * (D * m - 1)) / ((D - 1) * m) *
            (p A' B * (φ₀ B) ^ 2) =
          (((D * m - 1) * (1 - m) * 2 / ((D - 1) * m)) * (p A' B * (φ₀ B) ^ 2)) +
          ((D * m - 1 - (1 - m)) / ((D - 1) * m)) * ((p A B - p A' B) * (φ₀ B) ^ 2) := by
        dsimp only [r]
        field_simp [hden_pos.ne', (hp_pos A' B).ne']
        ring
      rw [hL, hR] at hmul
      exact hmul
    have hint1 : Integrable (fun B => |p A B - p A' B| * (φ₀ B) ^ 2) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        (((hp_cont_A.sub hp_cont_A').abs).mul (hφ₀_cont.pow 2))
    have hint_A : Integrable (fun B => p A B * (φ₀ B) ^ 2) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ (hp_cont_A.mul (hφ₀_cont.pow 2))
    have hint_A' : Integrable (fun B => p A' B * (φ₀ B) ^ 2) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ (hp_cont_A'.mul (hφ₀_cont.pow 2))
    have hint_diff : Integrable (fun B => (p A B - p A' B) * (φ₀ B) ^ 2) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        ((hp_cont_A.sub hp_cont_A').mul (hφ₀_cont.pow 2))
    have hint_rhs : Integrable (fun B =>
        (((D * m - 1) * (1 - m) * 2 / ((D - 1) * m)) * (p A' B * (φ₀ B) ^ 2)) +
        ((D * m - 1 - (1 - m)) / ((D - 1) * m)) * ((p A B - p A' B) * (φ₀ B) ^ 2)) μ :=
      (hint_A'.const_mul _).add (hint_diff.const_mul _)
    have hmon := integral_mono hint1 hint_rhs hpt_bound
    have hdiff_zero : ∫ B, (p A B - p A' B) * (φ₀ B) ^ 2 ∂μ = 0 := by
      have hpt : (fun B => (p A B - p A' B) * (φ₀ B) ^ 2) =
          fun B => p A B * (φ₀ B) ^ 2 - p A' B * (φ₀ B) ^ 2 := by funext B; ring
      rw [hpt, integral_sub hint_A hint_A', hp_int A, hp_int A', sub_self]
    rw [integral_add (hint_A'.const_mul _) (hint_diff.const_mul _),
      integral_const_mul, integral_const_mul, hp_int A', hdiff_zero, mul_one, mul_zero,
      add_zero] at hmon
    have hhalf : (1 / 2 : ℝ) * ∫ B, |p A B - p A' B| * (φ₀ B) ^ 2 ∂μ ≤
        (D * m - 1) * (1 - m) / ((D - 1) * m) := by
      have h2 : (D * m - 1) * (1 - m) * 2 / ((D - 1) * m) =
          2 * ((D * m - 1) * (1 - m) / ((D - 1) * m)) := by ring
      linarith
    rw [hD_eq] at hhalf
    rw [hτ_eq]
    exact hhalf.trans (dobrushin_ratio_le hk_gt hm_pos)

/-- Sharp oscillation contraction of `doobOpReal`:
    `osc (doobOpReal g) ≤ tanh(β * |sliceLinks Ls|) * osc g`. -/
lemma doobOpReal_osc_le (hN : 1 ≤ N) (hβ : 0 ≤ β)
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A) (hlam₀_pos : 0 < lam₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (g : C(MultiSlabTransfer.SliceConfig N Ls, ℝ)) :
    osc (⟨doobOpReal (β := β) φ₀ lam₀ g,
          continuous_doobOpReal (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos g.continuous⟩ :
          C(MultiSlabTransfer.SliceConfig N Ls, ℝ)) ≤
      Real.tanh (β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)) * osc g := by
  let X := MultiSlabTransfer.SliceConfig N Ls
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let p := doobKernel (β := β) φ₀ lam₀
  have : Nonempty X := ⟨baseSlice N Ls⟩
  rw [osc_le_iff]
  intro A A'
  set c : ℝ := (supVal g + infVal g) / 2
  have hg_c : ∀ B : X, |g B - c| ≤ osc g / 2 := fun B => by
    have h1 := le_supVal g B
    have h2 := infVal_le g B
    rw [abs_le]
    unfold osc
    dsimp only [c]
    constructor <;> linarith
  have hp_cont_A := continuous_doobKernel_right (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos A
  have hp_cont_A' := continuous_doobKernel_right (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos A'
  have hp_int := doobKernel_integral_eq_one (β := β) φ₀ lam₀ hφ₀_pos hlam₀_pos hφ₀_eig
  have hdiff : doobOpReal (β := β) φ₀ lam₀ g A - doobOpReal (β := β) φ₀ lam₀ g A' =
      ∫ B, (p A B - p A' B) * (g B - c) * (φ₀ B) ^ 2 ∂μ := by
    unfold doobOpReal
    have h1 : Integrable (fun B => p A B * g B * (φ₀ B) ^ 2) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        ((hp_cont_A.mul g.continuous).mul (hφ₀_cont.pow 2))
    have h2 : Integrable (fun B => p A' B * g B * (φ₀ B) ^ 2) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        ((hp_cont_A'.mul g.continuous).mul (hφ₀_cont.pow 2))
    have hA_int : Integrable (fun B => p A B * (φ₀ B) ^ 2) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ (hp_cont_A.mul (hφ₀_cont.pow 2))
    have hA'_int : Integrable (fun B => p A' B * (φ₀ B) ^ 2) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ (hp_cont_A'.mul (hφ₀_cont.pow 2))
    have hc_int : Integrable (fun B => (p A B - p A' B) * c * (φ₀ B) ^ 2) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        (((hp_cont_A.sub hp_cont_A').mul continuous_const).mul (hφ₀_cont.pow 2))
    have hc_zero : ∫ B, (p A B - p A' B) * c * (φ₀ B) ^ 2 ∂μ = 0 := by
      have hpt : (fun B => (p A B - p A' B) * c * (φ₀ B) ^ 2) =
          fun B => c * (p A B * (φ₀ B) ^ 2) - c * (p A' B * (φ₀ B) ^ 2) := by funext B; ring
      rw [hpt, integral_sub (hA_int.const_mul c) (hA'_int.const_mul c),
        integral_const_mul, integral_const_mul, hp_int A, hp_int A', sub_self]
    change (∫ B, p A B * g B * (φ₀ B) ^ 2 ∂μ) - (∫ B, p A' B * g B * (φ₀ B) ^ 2 ∂μ) = _
    rw [← integral_sub h1 h2]
    have hsub : ∫ B, (p A B * g B * (φ₀ B) ^ 2 - p A' B * g B * (φ₀ B) ^ 2) ∂μ -
        ∫ B, (p A B - p A' B) * c * (φ₀ B) ^ 2 ∂μ =
        ∫ B, (p A B - p A' B) * (g B - c) * (φ₀ B) ^ 2 ∂μ := by
      have h12 : Integrable (fun B => p A B * g B * (φ₀ B) ^ 2 - p A' B * g B * (φ₀ B) ^ 2) μ :=
        h1.sub h2
      rw [← integral_sub h12 hc_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
      dsimp only
      ring
    linarith
  change doobOpReal (β := β) φ₀ lam₀ g A - doobOpReal (β := β) φ₀ lam₀ g A' ≤ _
  rw [hdiff]
  have hmon : ∫ B, (p A B - p A' B) * (g B - c) * (φ₀ B) ^ 2 ∂μ ≤
      ∫ B, (osc g / 2) * (|p A B - p A' B| * (φ₀ B) ^ 2) ∂μ := by
    refine integral_mono
      (MultiSlabTransfer.integrable_continuous_compact μ
        (((hp_cont_A.sub hp_cont_A').mul (g.continuous.sub continuous_const)).mul
          (hφ₀_cont.pow 2)))
      ((MultiSlabTransfer.integrable_continuous_compact μ
        (((hp_cont_A.sub hp_cont_A').abs).mul (hφ₀_cont.pow 2))).const_mul _)
      (fun B => ?_)
    have h1 : (p A B - p A' B) * (g B - c) ≤ |p A B - p A' B| * |g B - c| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |p A B - p A' B| * |g B - c| ≤ |p A B - p A' B| * (osc g / 2) :=
      mul_le_mul_of_nonneg_left (hg_c B) (abs_nonneg _)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg (φ₀ B))
    linarith
  rw [integral_const_mul] at hmon
  have htv := dobrushin_tv_bound (β := β) φ₀ lam₀ hN hβ hφ₀_cont hφ₀_pos hlam₀_pos hφ₀_eig A A'
  have hosc_nn : 0 ≤ osc g := osc_nonneg g
  have hmul := mul_le_mul_of_nonneg_right htv hosc_nn
  linarith

/-- `doobOpReal` preserves the stationary integral `∫ g * φ₀² dμ`. -/
lemma doobOpReal_preserves_mean
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A) (hlam₀_pos : 0 < lam₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    {g : MultiSlabTransfer.SliceConfig N Ls → ℝ} (hg : Continuous g) :
    ∫ A, doobOpReal (β := β) φ₀ lam₀ g A * (φ₀ A) ^ 2
      ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) =
      ∫ B, g B * (φ₀ B) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  let X := MultiSlabTransfer.SliceConfig N Ls
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let p := doobKernel (β := β) φ₀ lam₀
  have hp_cont := continuous_doobKernel (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos
  have hint : Integrable (fun q : X × X =>
      (p q.1 q.2 * g q.2 * (φ₀ q.2) ^ 2) * (φ₀ q.1) ^ 2) (μ.prod μ) :=
    MultiSlabTransfer.integrable_continuous_compact (μ.prod μ)
      (((hp_cont.mul (hg.comp continuous_snd)).mul ((hφ₀_cont.pow 2).comp continuous_snd)).mul
        ((hφ₀_cont.pow 2).comp continuous_fst))
  calc ∫ A, doobOpReal (β := β) φ₀ lam₀ g A * (φ₀ A) ^ 2 ∂μ
      = ∫ A, ∫ B, (p A B * g B * (φ₀ B) ^ 2) * (φ₀ A) ^ 2 ∂μ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
          dsimp only [doobOpReal, p, μ]
          rw [← integral_mul_const]
    _ = ∫ q, (p q.1 q.2 * g q.2 * (φ₀ q.2) ^ 2) * (φ₀ q.1) ^ 2 ∂(μ.prod μ) :=
          (integral_prod _ hint).symm
    _ = ∫ B, ∫ A, (p A B * g B * (φ₀ B) ^ 2) * (φ₀ A) ^ 2 ∂μ ∂μ :=
          integral_prod_symm _ hint
    _ = ∫ B, g B * (φ₀ B) ^ 2 ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
          dsimp only
          have hpt : (fun A => (p A B * g B * (φ₀ B) ^ 2) * (φ₀ A) ^ 2) =
              fun A => (g B * (φ₀ B) ^ 2) * (p B A * (φ₀ A) ^ 2) := by
            funext A
            dsimp only [p]
            rw [doobKernel_symm (β := β) φ₀ lam₀ A B]
            ring
          rw [hpt, integral_const_mul,
            doobKernel_integral_eq_one (β := β) φ₀ lam₀ hφ₀_pos hlam₀_pos hφ₀_eig B, mul_one]

/-- Iterated sup-norm contraction of `doobOpReal` on mean-zero continuous real functions. -/
lemma doobOpReal_iterate_abs_le (hN : 1 ≤ N) (hβ : 0 ≤ β)
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (g : C(MultiSlabTransfer.SliceConfig N Ls, ℝ))
    (hg_zero : ∫ A, g A * (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∀ (n : ℕ) (A : MultiSlabTransfer.SliceConfig N Ls),
      |(doobOpReal (β := β) φ₀ lam₀)^[n] g A| ≤
        (Real.tanh (β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ))) ^ n * osc g := by
  let X := MultiSlabTransfer.SliceConfig N Ls
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let τ : ℝ := Real.tanh (β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ))
  have : Nonempty X := ⟨baseSlice N Ls⟩
  have hτ_nn : 0 ≤ τ := (tanh_nonneg_and_lt_one (by positivity)).1
  have hcont_iter : ∀ n : ℕ, Continuous ((doobOpReal (β := β) φ₀ lam₀)^[n] g) := by
    intro n
    induction n with
    | zero => exact g.continuous
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact continuous_doobOpReal (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos ih
  have hmean_iter : ∀ n : ℕ,
      ∫ A, ((doobOpReal (β := β) φ₀ lam₀)^[n] g A) * (φ₀ A) ^ 2 ∂μ = 0 := by
    intro n
    induction n with
    | zero => exact hg_zero
    | succ n ih =>
      rw [Function.iterate_succ_apply',
        doobOpReal_preserves_mean (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos hφ₀_eig
          (hcont_iter n)]
      exact ih
  have hosc_iter : ∀ n : ℕ,
      osc (⟨(doobOpReal (β := β) φ₀ lam₀)^[n] g, hcont_iter n⟩ : C(X, ℝ)) ≤ τ ^ n * osc g := by
    intro n
    induction n with
    | zero =>
      have h0 : (⟨(doobOpReal (β := β) φ₀ lam₀)^[0] g, hcont_iter 0⟩ : C(X, ℝ)) = g := by
        ext A; rfl
      rw [h0]; simp
    | succ n ih =>
      have hstep := doobOpReal_osc_le (β := β) φ₀ lam₀ hN hβ hφ₀_cont hφ₀_pos hlam₀_pos hφ₀_eig
        ⟨(doobOpReal (β := β) φ₀ lam₀)^[n] g, hcont_iter n⟩
      have heq : (⟨doobOpReal (β := β) φ₀ lam₀
            ⇑(⟨(doobOpReal (β := β) φ₀ lam₀)^[n] g, hcont_iter n⟩ : C(X, ℝ)),
            continuous_doobOpReal (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos
              (hcont_iter n)⟩ : C(X, ℝ)) =
          ⟨(doobOpReal (β := β) φ₀ lam₀)^[n + 1] g, hcont_iter (n + 1)⟩ := by
        ext A; simp [Function.iterate_succ_apply']
      rw [heq] at hstep
      calc osc (⟨(doobOpReal (β := β) φ₀ lam₀)^[n + 1] g, hcont_iter (n + 1)⟩ : C(X, ℝ))
          ≤ τ * osc (⟨(doobOpReal (β := β) φ₀ lam₀)^[n] g, hcont_iter n⟩ : C(X, ℝ)) := hstep
        _ ≤ τ * (τ ^ n * osc g) := mul_le_mul_of_nonneg_left ih hτ_nn
        _ = τ ^ (n + 1) * osc g := by rw [pow_succ']; ring
  intro n A
  let fn : C(X, ℝ) := ⟨(doobOpReal (β := β) φ₀ lam₀)^[n] g, hcont_iter n⟩
  have hinf_le_zero : infVal fn ≤ 0 := by
    have hmon : ∫ B, infVal fn * (φ₀ B) ^ 2 ∂μ ≤ ∫ B, fn B * (φ₀ B) ^ 2 ∂μ :=
      integral_mono
        ((MultiSlabTransfer.integrable_continuous_compact μ (hφ₀_cont.pow 2)).const_mul _)
        (MultiSlabTransfer.integrable_continuous_compact μ (fn.continuous.mul (hφ₀_cont.pow 2)))
        (fun B => mul_le_mul_of_nonneg_right (infVal_le fn B) (sq_nonneg _))
    rw [integral_const_mul, hφ₀_norm, mul_one] at hmon
    change infVal fn ≤ ∫ B, ((doobOpReal (β := β) φ₀ lam₀)^[n] g B) * (φ₀ B) ^ 2 ∂μ at hmon
    rw [hmean_iter n] at hmon
    exact hmon
  have hzero_le_sup : 0 ≤ supVal fn := by
    have hmon : ∫ B, fn B * (φ₀ B) ^ 2 ∂μ ≤ ∫ B, supVal fn * (φ₀ B) ^ 2 ∂μ :=
      integral_mono
        (MultiSlabTransfer.integrable_continuous_compact μ (fn.continuous.mul (hφ₀_cont.pow 2)))
        ((MultiSlabTransfer.integrable_continuous_compact μ (hφ₀_cont.pow 2)).const_mul _)
        (fun B => mul_le_mul_of_nonneg_right (le_supVal fn B) (sq_nonneg _))
    rw [integral_const_mul, hφ₀_norm, mul_one] at hmon
    change ∫ B, ((doobOpReal (β := β) φ₀ lam₀)^[n] g B) * (φ₀ B) ^ 2 ∂μ ≤ supVal fn at hmon
    rw [hmean_iter n] at hmon
    exact hmon
  have habs_osc : |fn A| ≤ osc fn := by
    have h1 := le_supVal fn A
    have h2 := infVal_le fn A
    rw [abs_le]
    unfold osc
    constructor <;> linarith
  exact habs_osc.trans (hosc_iter n)

/-- Real and imaginary part splitting for `doobOpComplex`. -/
lemma doobOpComplex_split
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A) (hlam₀_pos : 0 < lam₀)
    {h : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hh : Continuous h)
    (A : MultiSlabTransfer.SliceConfig N Ls) :
    doobOpComplex (β := β) φ₀ lam₀ h A =
      ((doobOpReal (β := β) φ₀ lam₀ (fun B => (h B).re) A : ℝ) : ℂ) +
      Complex.I * ((doobOpReal (β := β) φ₀ lam₀ (fun B => (h B).im) A : ℝ) : ℂ) := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let p := doobKernel (β := β) φ₀ lam₀
  have hp_cont := continuous_doobKernel_right (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos A
  unfold doobOpComplex doobOpReal
  have hpt : (fun B => ((p A B * (φ₀ B) ^ 2 : ℝ) : ℂ) * h B) =
      fun B => ((p A B * (h B).re * (φ₀ B) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((p A B * (h B).im * (φ₀ B) ^ 2 : ℝ) : ℂ) := by
    funext B
    apply Complex.ext <;> simp <;> ring
  have hi1 : Integrable (fun B => ((p A B * (h B).re * (φ₀ B) ^ 2 : ℝ) : ℂ)) μ :=
    MultiSlabTransfer.integrable_continuous_compact μ
      (Complex.continuous_ofReal.comp
        ((hp_cont.mul (Complex.continuous_re.comp hh)).mul (hφ₀_cont.pow 2)))
  have hi2 : Integrable (fun B => Complex.I * ((p A B * (h B).im * (φ₀ B) ^ 2 : ℝ) : ℂ)) μ :=
    MultiSlabTransfer.integrable_continuous_compact μ
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((hp_cont.mul (Complex.continuous_im.comp hh)).mul (hφ₀_cont.pow 2))))
  have hr1 : ∫ B, ((p A B * (h B).re * (φ₀ B) ^ 2 : ℝ) : ℂ) ∂μ =
      ((∫ B, p A B * (h B).re * (φ₀ B) ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  have hr2 : ∫ B, ((p A B * (h B).im * (φ₀ B) ^ 2 : ℝ) : ℂ) ∂μ =
      ((∫ B, p A B * (h B).im * (φ₀ B) ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  change ∫ B, ((p A B * (φ₀ B) ^ 2 : ℝ) : ℂ) * h B ∂μ = _
  rw [hpt, integral_add hi1 hi2, integral_const_mul, hr1, hr2]

/-- Real and imaginary part splitting for iterates `(doobOpComplex)^[n]`. -/
lemma doobOpComplex_iterate_split
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A) (hlam₀_pos : 0 < lam₀)
    {h : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hh : Continuous h) :
    ∀ (n : ℕ) (A : MultiSlabTransfer.SliceConfig N Ls),
      (doobOpComplex (β := β) φ₀ lam₀)^[n] h A =
        (((doobOpReal (β := β) φ₀ lam₀)^[n] (fun B => (h B).re) A : ℝ) : ℂ) +
        Complex.I * (((doobOpReal (β := β) φ₀ lam₀)^[n] (fun B => (h B).im) A : ℝ) : ℂ) := by
  have hcont_c : ∀ n : ℕ, Continuous ((doobOpComplex (β := β) φ₀ lam₀)^[n] h) := by
    intro n
    induction n with
    | zero => exact hh
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact continuous_doobOpComplex (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos ih
  intro n
  induction n with
  | zero =>
    intro A
    simp only [Function.iterate_zero, id_eq]
    exact (Complex.re_add_im (h A)).symm.trans (by ring)
  | succ n ih =>
    intro A
    rw [Function.iterate_succ_apply',
      doobOpComplex_split (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos (hcont_c n) A]
    have hre_eq : (fun B => ((doobOpComplex (β := β) φ₀ lam₀)^[n] h B).re) =
        (doobOpReal (β := β) φ₀ lam₀)^[n] (fun B => (h B).re) := by
      funext B
      rw [ih B]
      simp
    have him_eq : (fun B => ((doobOpComplex (β := β) φ₀ lam₀)^[n] h B).im) =
        (doobOpReal (β := β) φ₀ lam₀)^[n] (fun B => (h B).im) := by
      funext B
      rw [ih B]
      simp
    rw [hre_eq, him_eq, Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Exact intertwining `transferOp f A = lam₀ * φ₀ A * doobOpComplex (f / φ₀) A`. -/
lemma transferOp_eq_doobOpComplex
    (hφ₀_pos : ∀ A, 0 < φ₀ A) (hlam₀_pos : 0 < lam₀)
    (f : MultiSlabTransfer.SliceConfig N Ls → ℂ)
    (A : MultiSlabTransfer.SliceConfig N Ls) :
    MultiSlabTransfer.transferOp N β Ls f A =
      (lam₀ : ℂ) * (φ₀ A : ℂ) *
        doobOpComplex (β := β) φ₀ lam₀ (fun B => f B / (φ₀ B : ℂ)) A := by
  unfold MultiSlabTransfer.transferOp doobOpComplex doobKernel
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
  have hl : (lam₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam₀_pos.ne'
  have hA : (φ₀ A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ₀_pos A).ne'
  have hB : (φ₀ B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ₀_pos B).ne'
  push_cast
  field_simp [hl, hA, hB]

/-- Sharp all-coupling finite-volume `L²` spectral gap for `MultiSlabTransfer.transferOp`:
    for every `f : C(SliceConfig N Ls, ℂ)` orthogonal to `φ₀`,
    `∫ ‖transferOp f A‖² ∂μ ≤ (lam₀ * tanh(β |sliceLinks Ls|))² * ∫ ‖f A‖² ∂μ`. -/
theorem transferOp_l2_spectral_gap (hN : 1 ≤ N) (hβ : 0 ≤ β)
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ))
    (hperp : ∫ A, (φ₀ A : ℂ) * f A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
      (lam₀ * Real.tanh (β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ))) ^ 2 *
        ∫ A, ‖f A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  let X := MultiSlabTransfer.SliceConfig N Ls
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let w : X → ℝ := fun A => (φ₀ A) ^ 2
  let τ : ℝ := Real.tanh (β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ))
  have hw_cont : Continuous w := hφ₀_cont.pow 2
  have hw_pos : ∀ A, 0 < w A := fun A => sq_pos_of_pos (hφ₀_pos A)
  have hτ_nn : 0 ≤ τ := (tanh_nonneg_and_lt_one (by positivity)).1
  -- Set `h = f / φ₀` continuous
  let h : C(X, ℂ) := ⟨fun A => f A / (φ₀ A : ℂ),
    f.continuous.div (Complex.continuous_ofReal.comp hφ₀_cont)
      fun A => Complex.ofReal_ne_zero.mpr (hφ₀_pos A).ne'⟩
  -- Mean-zero conditions for `h.re` and `h.im` against `w = φ₀²`
  have hh_zero : ∫ A, h A * (w A : ℂ) ∂μ = 0 := by
    have hpt : (fun A => h A * (w A : ℂ)) = fun A => (φ₀ A : ℂ) * f A := by
      funext A
      simp only [h, w, ContinuousMap.coe_mk]
      have hne : (φ₀ A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ₀_pos A).ne'
      push_cast
      field_simp [hne]
    rw [hpt]
    exact hperp
  let h_re : C(X, ℝ) := ⟨fun A => (h A).re, Complex.continuous_re.comp h.continuous⟩
  let h_im : C(X, ℝ) := ⟨fun A => (h A).im, Complex.continuous_im.comp h.continuous⟩
  have hh_split : ((∫ A, h_re A * (φ₀ A) ^ 2 ∂μ : ℝ) : ℂ) +
      Complex.I * ((∫ A, h_im A * (φ₀ A) ^ 2 ∂μ : ℝ) : ℂ) = 0 := by
    have hpt : (fun A => h A * (w A : ℂ)) =
        fun A => ((h_re A * (φ₀ A) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((h_im A * (φ₀ A) ^ 2 : ℝ) : ℂ) := by
      funext A
      apply Complex.ext
      · simp [h_re, h_im, w]; ring
      · simp [h_re, h_im, w]
    have hi1 : Integrable (fun A => ((h_re A * (φ₀ A) ^ 2 : ℝ) : ℂ)) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        (Complex.continuous_ofReal.comp (h_re.continuous.mul hw_cont))
    have hi2 : Integrable (fun A => Complex.I * ((h_im A * (φ₀ A) ^ 2 : ℝ) : ℂ)) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        (continuous_const.mul (Complex.continuous_ofReal.comp (h_im.continuous.mul hw_cont)))
    have hr1 : ∫ A, ((h_re A * (φ₀ A) ^ 2 : ℝ) : ℂ) ∂μ =
        ((∫ A, h_re A * (φ₀ A) ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
    have hr2 : ∫ A, ((h_im A * (φ₀ A) ^ 2 : ℝ) : ℂ) ∂μ =
        ((∫ A, h_im A * (φ₀ A) ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
    rw [hpt, integral_add hi1 hi2, integral_const_mul, hr1, hr2] at hh_zero
    exact hh_zero
  have hh_re_zero : ∫ A, h_re A * (φ₀ A) ^ 2 ∂μ = 0 := by
    have := congrArg Complex.re hh_split
    simpa using this
  have hh_im_zero : ∫ A, h_im A * (φ₀ A) ^ 2 ∂μ = 0 := by
    have := congrArg Complex.im hh_split
    simpa using this
  -- Rewrite the goal via the unitary intertwining `f = φ₀ * h`
  have hLHS : ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ =
      lam₀ ^ 2 * ∫ A, ‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    dsimp only
    rw [transferOp_eq_doobOpComplex (β := β) φ₀ lam₀ hφ₀_pos hlam₀_pos f A]
    change ‖(lam₀ : ℂ) * (φ₀ A : ℂ) * doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 =
      lam₀ ^ 2 * (‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * (φ₀ A) ^ 2)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hlam₀_pos, abs_of_pos (hφ₀_pos A)]
    ring
  have hRHS : ∫ A, ‖f A‖ ^ 2 ∂μ = ∫ A, ‖h A‖ ^ 2 * w A ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    dsimp only
    have hfA : f A = (φ₀ A : ℂ) * h A := by
      simp only [h, ContinuousMap.coe_mk]
      exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hφ₀_pos A).ne')).symm
    rw [hfA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hφ₀_pos A)]
    dsimp only [w]
    ring
  rw [hLHS, hRHS, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg lam₀)
  -- Now prove `∫ ‖P h‖² * w ≤ τ² * ∫ ‖h‖² * w`
  rcases eq_or_lt_of_le hτ_nn with hτ0 | hτ_pos
  · -- Case τ = 0: `doobOpComplex h` vanishes identically
    have hτ0' : Real.tanh (β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ)) = 0 := hτ0.symm
    have hzero_A : ∀ A : X, doobOpComplex (β := β) φ₀ lam₀ h A = 0 := by
      intro A
      rw [doobOpComplex_split (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos h.continuous A]
      have hre1 := doobOpReal_iterate_abs_le (β := β) φ₀ lam₀ hN hβ hφ₀_cont hφ₀_pos
        hφ₀_norm hlam₀_pos hφ₀_eig h_re hh_re_zero 1 A
      have him1 := doobOpReal_iterate_abs_le (β := β) φ₀ lam₀ hN hβ hφ₀_cont hφ₀_pos
        hφ₀_norm hlam₀_pos hφ₀_eig h_im hh_im_zero 1 A
      simp only [Function.iterate_one, pow_one, hτ0', zero_mul] at hre1 him1
      have hre0 : doobOpReal (β := β) φ₀ lam₀ (fun B => (h B).re) A = 0 :=
        abs_nonpos_iff.mp hre1
      have him0 : doobOpReal (β := β) φ₀ lam₀ (fun B => (h B).im) A = 0 :=
        abs_nonpos_iff.mp him1
      simp [hre0, him0]
    have hL0 : ∫ A, ‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A ∂μ = 0 := by
      have hpt : (fun A => ‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A) = fun _ => (0 : ℝ) := by
        funext A; simp [hzero_A A]
      rw [hpt, integral_zero]
    rw [hL0, hτ0', zero_pow two_ne_zero, zero_mul]
  · -- Case τ > 0: apply `OSTransferMatrix.norm_le_of_bounded_moments` to `S = τ⁻¹ • P`
    let core := weightedInnerCore (X := X) (w := w) μ hw_cont hw_pos
    let : NormedAddCommGroup (WeightedCont X w) :=
      InnerProductSpace.Core.toNormedAddCommGroup (cd := core)
    let : InnerProductSpace ℂ (WeightedCont X w) :=
      InnerProductSpace.ofCore core.toCore
    have hinner_eq : ∀ u v : WeightedCont X w,
        inner ℂ u v = ∫ A, star (u.toContinuousMap A) * v.toContinuousMap A * (w A : ℂ) ∂μ :=
      fun _ _ => rfl
    have hnorm_sq : ∀ u : WeightedCont X w,
        ‖u‖ ^ 2 = ∫ A, ‖u.toContinuousMap A‖ ^ 2 * w A ∂μ := by
      intro u
      have h1 : (inner ℂ u u).re = ‖u‖ ^ 2 := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) u)
      rw [← h1, hinner_eq u u]
      have hpt : (fun A => star (u.toContinuousMap A) * u.toContinuousMap A * (w A : ℂ)) =
          fun A => ((‖u.toContinuousMap A‖ ^ 2 * w A : ℝ) : ℂ) := by
        funext A
        have hmul : star (u.toContinuousMap A) * u.toContinuousMap A =
            ((‖u.toContinuousMap A‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul']
          simp
        rw [hmul]; push_cast; rfl
      have hofR : ∫ A, ((‖u.toContinuousMap A‖ ^ 2 * w A : ℝ) : ℂ) ∂μ =
          ((∫ A, ‖u.toContinuousMap A‖ ^ 2 * w A ∂μ : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
      rw [hpt, hofR, Complex.ofReal_re]
    -- Define the rescaled linear operator `S = τ⁻¹ • P` on `WeightedCont X w`
    let S : WeightedCont X w →ₗ[ℂ] WeightedCont X w :=
      { toFun := fun u =>
          ⟨⟨fun A => ((τ⁻¹ : ℝ) : ℂ) * doobOpComplex (β := β) φ₀ lam₀ u.toContinuousMap A,
            continuous_const.mul
              (continuous_doobOpComplex (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos
                u.toContinuousMap.continuous)⟩⟩
        map_add' := fun u v => by
          apply WeightedCont.ext; ext A
          change ((τ⁻¹ : ℝ) : ℂ) *
              doobOpComplex (β := β) φ₀ lam₀ (u.toContinuousMap + v.toContinuousMap) A =
            ((τ⁻¹ : ℝ) : ℂ) * doobOpComplex (β := β) φ₀ lam₀ u.toContinuousMap A +
            ((τ⁻¹ : ℝ) : ℂ) * doobOpComplex (β := β) φ₀ lam₀ v.toContinuousMap A
          rw [← mul_add]
          congr 1
          unfold doobOpComplex
          have hpt : (fun B => ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
              (⇑u.toContinuousMap + ⇑v.toContinuousMap) B) =
              fun B => ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
                  u.toContinuousMap B +
                ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
                  v.toContinuousMap B := by
            funext B
            simp only [Pi.add_apply]
            ring
          have hp_A := continuous_doobKernel_right (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos A
          rw [hpt]
          exact integral_add
            (MultiSlabTransfer.integrable_continuous_compact μ
              ((Complex.continuous_ofReal.comp (hp_A.mul hw_cont)).mul
                u.toContinuousMap.continuous))
            (MultiSlabTransfer.integrable_continuous_compact μ
              ((Complex.continuous_ofReal.comp (hp_A.mul hw_cont)).mul
                v.toContinuousMap.continuous))
        map_smul' := fun c u => by
          apply WeightedCont.ext; ext A
          change ((τ⁻¹ : ℝ) : ℂ) *
              doobOpComplex (β := β) φ₀ lam₀ (c • u.toContinuousMap) A =
            c * (((τ⁻¹ : ℝ) : ℂ) * doobOpComplex (β := β) φ₀ lam₀ u.toContinuousMap A)
          unfold doobOpComplex
          have hpt : (fun B => ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
              (c * u.toContinuousMap B)) =
              fun B => c * (((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
                u.toContinuousMap B) := by funext B; ring
          change ((τ⁻¹ : ℝ) : ℂ) *
              ∫ B, ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
                (c * u.toContinuousMap B) ∂μ = _
          rw [hpt, integral_const_mul]
          ring }
    -- Symmetry of `S`
    have hS_symm : ∀ u v : WeightedCont X w, inner ℂ u (S v) = inner ℂ (S u) v := by
      intro u v
      rw [hinner_eq, hinner_eq]
      have hp_cont := continuous_doobKernel (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos
      have hint : Integrable (fun q : X × X =>
          star (u.toContinuousMap q.1) *
            (((τ⁻¹ : ℝ) : ℂ) * (((doobKernel (β := β) φ₀ lam₀ q.1 q.2 * (φ₀ q.2) ^ 2 : ℝ) : ℂ) *
              v.toContinuousMap q.2)) * (w q.1 : ℂ)) (μ.prod μ) :=
        MultiSlabTransfer.integrable_continuous_compact (μ.prod μ)
          (((u.toContinuousMap.continuous.comp continuous_fst).star.mul
            (continuous_const.mul
              ((Complex.continuous_ofReal.comp
                (hp_cont.mul (hw_cont.comp continuous_snd))).mul
                (v.toContinuousMap.continuous.comp continuous_snd)))).mul
            (Complex.continuous_ofReal.comp (hw_cont.comp continuous_fst)))
      calc ∫ A, star (u.toContinuousMap A) * (S v).toContinuousMap A * (w A : ℂ) ∂μ
          = ∫ A, ∫ B, star (u.toContinuousMap A) *
              (((τ⁻¹ : ℝ) : ℂ) * (((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
                v.toContinuousMap B)) * (w A : ℂ) ∂μ ∂μ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
              change star (u.toContinuousMap A) *
                (((τ⁻¹ : ℝ) : ℂ) * ∫ B, ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
                  v.toContinuousMap B ∂μ) * (w A : ℂ) = _
              rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
        _ = ∫ q, star (u.toContinuousMap q.1) *
              (((τ⁻¹ : ℝ) : ℂ) * (((doobKernel (β := β) φ₀ lam₀ q.1 q.2 * (φ₀ q.2) ^ 2 : ℝ) : ℂ) *
                v.toContinuousMap q.2)) * (w q.1 : ℂ) ∂(μ.prod μ) :=
              (integral_prod _ hint).symm
        _ = ∫ B, ∫ A, star (u.toContinuousMap A) *
              (((τ⁻¹ : ℝ) : ℂ) * (((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
                v.toContinuousMap B)) * (w A : ℂ) ∂μ ∂μ :=
              integral_prod_symm _ hint
        _ = ∫ B, star ((S u).toContinuousMap B) * v.toContinuousMap B * (w B : ℂ) ∂μ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
              dsimp only
              change _ = star (((τ⁻¹ : ℝ) : ℂ) *
                ∫ A, ((doobKernel (β := β) φ₀ lam₀ B A * (φ₀ A) ^ 2 : ℝ) : ℂ) *
                  u.toContinuousMap A ∂μ) * v.toContinuousMap B * (w B : ℂ)
              rw [star_mul', ← LatticeRP.integral_star_complex]
              simp only [Complex.star_def, Complex.conj_ofReal]
              rw [← integral_const_mul, ← integral_mul_const, ← integral_mul_const]
              refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
              dsimp only
              simp only [map_mul, Complex.conj_ofReal]
              rw [doobKernel_symm (β := β) φ₀ lam₀ A B]
              dsimp only [w]
              push_cast
              ring
    -- Formula for powers `(S ^ n) v₀`
    let v₀ : WeightedCont X w := ⟨h⟩
    have hSpow : ∀ (n : ℕ) (A : X),
        ((S ^ n) v₀).toContinuousMap A =
          (((τ⁻¹ : ℝ) ^ n : ℝ) : ℂ) * (doobOpComplex (β := β) φ₀ lam₀)^[n] h A := by
      intro n
      induction n with
      | zero =>
        intro A
        simp [v₀]
      | succ n ih =>
        intro A
        rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply']
        change ((τ⁻¹ : ℝ) : ℂ) *
            (∫ B, ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
              ((S ^ n) v₀).toContinuousMap B ∂μ) =
          (((τ⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) *
            ∫ B, ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
              (doobOpComplex (β := β) φ₀ lam₀)^[n] h B ∂μ
        have hfun : ((S ^ n) v₀).toContinuousMap =
            fun B => (((τ⁻¹ : ℝ) ^ n : ℝ) : ℂ) * (doobOpComplex (β := β) φ₀ lam₀)^[n] h B :=
          funext ih
        rw [hfun]
        have hpt : (fun B => ((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
            ((((τ⁻¹ : ℝ) ^ n : ℝ) : ℂ) * (doobOpComplex (β := β) φ₀ lam₀)^[n] h B)) =
            fun B => (((τ⁻¹ : ℝ) ^ n : ℝ) : ℂ) *
              (((doobKernel (β := β) φ₀ lam₀ A B * (φ₀ B) ^ 2 : ℝ) : ℂ) *
                (doobOpComplex (β := β) φ₀ lam₀)^[n] h B) := by funext B; ring
        rw [hpt, integral_const_mul, pow_succ']
        push_cast
        ring
    -- Uniform moment bound for `v₀`
    have hmoments : ∃ C : ℝ, ∀ n : ℕ, ‖inner ℂ v₀ ((S ^ n) v₀)‖ ≤ C := by
      let B_sup : ℝ := osc h_re + osc h_im
      refine ⟨‖h‖ * B_sup, fun n => ?_⟩
      rw [hinner_eq]
      have hpt_norm : ∀ A : X,
          ‖star (h A) * ((S ^ n) v₀).toContinuousMap A * (w A : ℂ)‖ ≤
            (‖h‖ * B_sup) * w A := by
        intro A
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hw_pos A)]
        have hSn_le : ‖((S ^ n) v₀).toContinuousMap A‖ ≤ B_sup := by
          rw [hSpow n A,
            doobOpComplex_iterate_split (β := β) φ₀ lam₀ hφ₀_cont hφ₀_pos hlam₀_pos
              h.continuous n A]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (pow_pos (inv_pos.mpr hτ_pos) n)]
          have htri : ‖(((doobOpReal (β := β) φ₀ lam₀)^[n] h_re A : ℝ) : ℂ) +
              Complex.I * (((doobOpReal (β := β) φ₀ lam₀)^[n] h_im A : ℝ) : ℂ)‖ ≤
              |(doobOpReal (β := β) φ₀ lam₀)^[n] h_re A| +
              |(doobOpReal (β := β) φ₀ lam₀)^[n] h_im A| := by
            calc ‖(((doobOpReal (β := β) φ₀ lam₀)^[n] h_re A : ℝ) : ℂ) +
                  Complex.I * (((doobOpReal (β := β) φ₀ lam₀)^[n] h_im A : ℝ) : ℂ)‖
                ≤ ‖(((doobOpReal (β := β) φ₀ lam₀)^[n] h_re A : ℝ) : ℂ)‖ +
                  ‖Complex.I * (((doobOpReal (β := β) φ₀ lam₀)^[n] h_im A : ℝ) : ℂ)‖ :=
                  norm_add_le _ _
              _ = |(doobOpReal (β := β) φ₀ lam₀)^[n] h_re A| +
                  |(doobOpReal (β := β) φ₀ lam₀)^[n] h_im A| := by
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs]
          have hre_bd := doobOpReal_iterate_abs_le (β := β) φ₀ lam₀ hN hβ hφ₀_cont hφ₀_pos
            hφ₀_norm hlam₀_pos hφ₀_eig h_re hh_re_zero n A
          have him_bd := doobOpReal_iterate_abs_le (β := β) φ₀ lam₀ hN hβ hφ₀_cont hφ₀_pos
            hφ₀_norm hlam₀_pos hφ₀_eig h_im hh_im_zero n A
          have hcancel : (τ⁻¹) ^ n * (τ ^ n * osc h_re + τ ^ n * osc h_im) = B_sup := by
            have hinv : (τ⁻¹) ^ n * τ ^ n = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ hτ_pos.ne', one_pow]
            calc (τ⁻¹) ^ n * (τ ^ n * osc h_re + τ ^ n * osc h_im)
                = ((τ⁻¹) ^ n * τ ^ n) * (osc h_re + osc h_im) := by ring
              _ = 1 * B_sup := by rw [hinv]
              _ = B_sup := one_mul _
          calc (τ⁻¹) ^ n *
                ‖(((doobOpReal (β := β) φ₀ lam₀)^[n] (fun B => (h B).re) A : ℝ) : ℂ) +
                  Complex.I *
                    (((doobOpReal (β := β) φ₀ lam₀)^[n] (fun B => (h B).im) A : ℝ) : ℂ)‖
              ≤ (τ⁻¹) ^ n *
                  (|(doobOpReal (β := β) φ₀ lam₀)^[n] h_re A| +
                    |(doobOpReal (β := β) φ₀ lam₀)^[n] h_im A|) :=
                mul_le_mul_of_nonneg_left htri (pow_nonneg (inv_nonneg.mpr hτ_nn) n)
            _ ≤ (τ⁻¹) ^ n * (τ ^ n * osc h_re + τ ^ n * osc h_im) :=
                mul_le_mul_of_nonneg_left (add_le_add hre_bd him_bd)
                  (pow_nonneg (inv_nonneg.mpr hτ_nn) n)
            _ = B_sup := hcancel
        have hB_nn : 0 ≤ B_sup := by
          have : Nonempty X := ⟨baseSlice N Ls⟩
          exact add_nonneg (osc_nonneg h_re) (osc_nonneg h_im)
        have hmul : ‖h A‖ * ‖((S ^ n) v₀).toContinuousMap A‖ ≤ ‖h‖ * B_sup :=
          mul_le_mul (h.norm_coe_le_norm A) hSn_le (norm_nonneg _) (norm_nonneg h)
        exact mul_le_mul_of_nonneg_right hmul (hw_pos A).le
      calc ‖∫ A, star (h A) * ((S ^ n) v₀).toContinuousMap A * (w A : ℂ) ∂μ‖
          ≤ ∫ A, ‖star (h A) * ((S ^ n) v₀).toContinuousMap A * (w A : ℂ)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ A, (‖h‖ * B_sup) * w A ∂μ :=
            integral_mono
              (MultiSlabTransfer.integrable_continuous_compact μ
                (((h.continuous.star.mul ((S ^ n) v₀).toContinuousMap.continuous).mul
                  (Complex.continuous_ofReal.comp hw_cont)).norm))
              ((MultiSlabTransfer.integrable_continuous_compact μ hw_cont).const_mul _)
              hpt_norm
        _ = ‖h‖ * B_sup := by
            rw [integral_const_mul, hφ₀_norm, mul_one]
    -- Apply `OSTransferMatrix.norm_le_of_bounded_moments`
    have hcontr : ‖S v₀‖ ≤ ‖v₀‖ :=
      OSTransferMatrix.norm_le_of_bounded_moments S hS_symm v₀ hmoments
    have hsq : ‖S v₀‖ ^ 2 ≤ ‖v₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcontr 2
    rw [hnorm_sq (S v₀), hnorm_sq v₀] at hsq
    have hSv₀_eq : ∫ A, ‖(S v₀).toContinuousMap A‖ ^ 2 * w A ∂μ =
        (τ⁻¹) ^ 2 * ∫ A, ‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
      change ‖((τ⁻¹ : ℝ) : ℂ) * doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ_pos)]
      ring
    rw [hSv₀_eq] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg τ)
    have hcancel : τ ^ 2 * ((τ⁻¹) ^ 2 * ∫ A, ‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A ∂μ) =
        ∫ A, ‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A ∂μ := by
      have h1 : τ ^ 2 * (τ⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hτ_pos.ne', one_pow]
      calc τ ^ 2 * ((τ⁻¹) ^ 2 * ∫ A, ‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A ∂μ)
          = (τ ^ 2 * (τ⁻¹) ^ 2) * ∫ A, ‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A ∂μ := by ring
        _ = 1 * ∫ A, ‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A ∂μ := by rw [h1]
        _ = ∫ A, ‖doobOpComplex (β := β) φ₀ lam₀ h A‖ ^ 2 * w A ∂μ := one_mul _
    linarith

end DoobTransform

/-! ## 7. Canonical Statement & Main Theorem (`YM-W501`) -/

/-- **Gap `YM-W501`**: All-coupling finite-volume Perron–Frobenius ground-state existence,
    3D gauge invariance, positive semidefiniteness, and sharp `L²` spectral gap
    `λ₁ / λ₀ ≤ tanh(β * |sliceLinks Ls|) < 1` for `MultiSlabTransfer.transferOp N β Ls`
    for every `N ≥ 2`, `β ≥ 0`, `Ls ≥ 1` (closing Red-Team Finding `RT4-3`). -/
def Stmt_FiniteVolumeAllCouplingSpectralGap : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ), 0 ≤ β → ∀ (Ls : ℕ), 1 ≤ Ls →
    let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
    let τ : ℝ := Real.tanh (β * ((MultiSlabTransfer.sliceLinks Ls).card : ℝ))
    (0 ≤ τ ∧ τ < 1) ∧
    (∀ f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      0 ≤ (∫ A, star (f A) * MultiSlabTransfer.transferOp N β Ls f A ∂μ).re) ∧
    (∃ (φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ) (lam₀ : ℝ),
      Continuous φ₀ ∧
      (∀ A, 0 < φ₀ A) ∧
      (∫ A, (φ₀ A) ^ 2 ∂μ = 1) ∧
      0 < lam₀ ∧ lam₀ ≤ 1 ∧
      MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
        (fun A => (lam₀ : ℂ) * (φ₀ A : ℂ)) ∧
      (∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
        φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A) ∧
      (∀ f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
        (∫ A, (φ₀ A : ℂ) * f A ∂μ = 0) →
        ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ ≤
          (lam₀ * τ) ^ 2 * ∫ A, ‖f A‖ ^ 2 ∂μ))

theorem finite_volume_all_coupling_spectral_gap :
    Stmt_FiniteVolumeAllCouplingSpectralGap := by
  intro N hN2 β hβ Ls _hLs
  have hN1 : 1 ≤ N := by omega
  refine ⟨tanh_nonneg_and_lt_one (by positivity),
    transferOp_pos_semidef hN1 hβ Ls, ?_⟩
  obtain ⟨φ₀, lam₀, hφ₀_cont, hφ₀_pos, hφ₀_norm, hlam₀_pos, hlam₀_le, hφ₀_eig, hφ₀_gauge⟩ :=
    exists_perron_frobenius_ground_state hN1 hβ Ls
  exact ⟨φ₀, lam₀, hφ₀_cont, hφ₀_pos, hφ₀_norm, hlam₀_pos, hlam₀_le, hφ₀_eig, hφ₀_gauge,
    fun f hperp => transferOp_l2_spectral_gap (β := β) φ₀ lam₀ hN1 hβ hφ₀_cont hφ₀_pos
      hφ₀_norm hlam₀_pos hφ₀_eig f hperp⟩

end YangMillsMassGap.Research.TransferSpectralGap
