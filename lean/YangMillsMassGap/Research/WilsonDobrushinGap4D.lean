import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LatticeAnimals
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.PolymerCluster
import YangMillsMassGap.Research.LatticeOSTransfer
import YangMillsMassGap.Research.DobrushinUniqueness
import YangMillsMassGap.Research.V2SpecAudit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# End-to-End 4D Wilson OS Connected Exponential Decay, Susceptibility & Block Stability (`YM-W614`)

This module combines `DobrushinUniqueness` (`YM-W507`) and `V2SpecAudit` (`YM-W502`) to
establish **Gap `YM-W614`** (`Stmt_Wilson4DDobrushinOSDecayAndSusceptibility`) across the
full 4D `SU(N)` Dobrushin strong-coupling regime `0 < β` with `18 * Real.tanh β < 1`
(i.e. `0 < β < arctanh (1 / 18) ≈ 0.05561`, strictly containing `0 < β ≤ 1 / 18`), for every
`N ≥ 2` and every Borel bi-invariant Haar probability measure `μHaar` on `SU(N)`:

1. **Strict Coupling-Domain Inclusion (`0 < β ≤ 1 / 18 ⇒ 18 * tanh β < 1`)**:
   Elementary MVT proof that `Real.tanh x < x` for all `x > 0`, placing the entire `0 < β ≤ 1 / 18`
   window strictly inside `18 * Real.tanh β < 1` with strictly sharper decay rate
   `Real.log (1 / (18 * β)) < Real.log (1 / (18 * Real.tanh β))`.
2. **Uniform 4D OS Connected Exponential Decay, Reflection Positivity & All Temporal Moments**:
   For every `Λ : SymmetricBox` and every bounded box-continuous positive-time local complex
   observable `F : GaugeConfig N → ℂ` with finite support `S` and `∀ U, ‖F U‖ ≤ M_F`:
   - unconditional OS reflection positivity `0 ≤ wilsonOSConnectedTwoPoint μHaar β Λ F F`,
     shift continuity, and OS Cauchy–Schwarz (via `V2SpecAudit`);
   - volume-uniform exponential decay
     `|wilsonOSConnectedTwoPoint μHaar β Λ F (F ∘ τ_n)| ≤ 2 * |S| * M_F² * exp (-m * n)`
     with `m = Real.log (1 / (18 * Real.tanh β)) > 0` (via `DobrushinUniqueness`);
   - absolute summability and volume-uniform finite temporal susceptibility
     `∑' n, |S₂ᶜ(F, F ∘ τ_n)| ≤ (2 * |S| * M_F²) / (1 - 18 * Real.tanh β)` (and finite-horizon
     sums over `Finset.range K`);
   - geometric growth of all `p`-th rising-factorial moments
     `∑' n, C(n + p, p) * |S₂ᶜ(F, F ∘ τ_n)| ≤ (2 * |S| * M_F²) / (1 - 18 * Real.tanh β) ^ (p + 1)`
     and finiteness of all polynomial moments `n ^ p`.
3. **Sharp Oscillation-Seminorm OS Exponential Decay & Susceptibility**:
   Without requiring an external global `L^∞` bound `M_F`, proves the exact zero-constant-shift
   oscillation bound
   `|S₂ᶜ(F, F ∘ τ_n)| ≤ (1 / 4) * ((totalBoxOsc Λ f_re) ^ 2 + (totalBoxOsc Λ f_im) ^ 2) * exp (-m * n)`
   and its corresponding finite temporal susceptibility bound.
4. **Finite-Block Dobrushin–Shlosman `C_V` Stability & Openness in `β`**:
   Constructs the exact finite-block Wilson Gibbs conditional expectation `wilsonBlockCond N β Λ B`,
   certifies its DLR invariance and block independence, and proves via the sharp TV tilting bound
   that `|wilsonBlockCond N β Λ B g U - wilsonBlockCond N β₀ Λ B g U| ≤
   Real.tanh (|β - β₀| * |blockPlaquettes Λ B|) * ∑ l ∈ B, oscAt l g`, yielding explicit openness
   in `β` around every `β₀ : ℝ`.
5. **Strict Non-Vacuity Witness**:
   The gauge-invariant positive-time spatial plaquette glueball `F_p(U) = Tr(U_{p₀})` obeys
   `0 < Real.exp (-12 * β) ≤ S₂ᶜ_{Λ, β}(F_p, F_p)` uniformly in `Λ`, together with uniform
   exponential decay `8 * N² * exp (-m * n)` and finite temporal susceptibility.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory YangMillsMassGap
  YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.LatticeAnimals
  YangMillsMassGap.Research.CharacterExpansion
  YangMillsMassGap.Research.PolymerCluster
  YangMillsMassGap.Research.LatticeOSTransfer
  YangMillsMassGap.Research.DobrushinUniqueness
  YangMillsMassGap.Research.V2SpecAudit

namespace YangMillsMassGap.Research.WilsonDobrushinGap4D

/-! ## 1. Elementary Hyperbolic, Geometric, and Rising-Factorial Moment Bounds -/

/-- Strict hyperbolic tangent bound `Real.tanh x < x` for all `x > 0`. -/
theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  let h : ℝ → ℝ := fun t => (t - 1) * Real.exp (2 * t) + (t + 1)
  have hderiv : ∀ t : ℝ, HasDerivAt h ((2 * t - 1) * Real.exp (2 * t) + 1) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (Real.exp (2 * t) * 2) t := by
      have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      exact hlin.exp
    have h3 : HasDerivAt (fun u : ℝ => (u - 1) * Real.exp (2 * u))
        (1 * Real.exp (2 * t) + (t - 1) * (Real.exp (2 * t) * 2)) t := h1.mul h2
    have h4 : HasDerivAt (fun u : ℝ => u + 1) 1 t := (hasDerivAt_id t).add_const 1
    convert h3.add h4 using 1
    ring
  have hcont : ContinuousOn h (Set.Icc 0 x) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo 0 x, HasDerivAt h ((2 * t - 1) * Real.exp (2 * t) + 1) t :=
    fun t _ => hderiv t
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h _ hx hcont hdiff
  have hc_pos : 0 < c := hc_mem.1
  have hderiv_pos : 0 < (2 * c - 1) * Real.exp (2 * c) + 1 := by
    have hne : -2 * c ≠ 0 := by linarith
    have hexp : -2 * c + 1 < Real.exp (-2 * c) := Real.add_one_lt_exp hne
    have hmul : (-2 * c + 1) * Real.exp (2 * c) < Real.exp (-2 * c) * Real.exp (2 * c) :=
      mul_lt_mul_of_pos_right hexp (Real.exp_pos (2 * c))
    have hprod : Real.exp (-2 * c) * Real.exp (2 * c) = 1 := by
      rw [← Real.exp_add]; simp
    rw [hprod] at hmul
    linarith
  have h0 : h 0 = 0 := by simp [h]
  have hx_pos : 0 < h x := by
    rw [h0, sub_zero, sub_zero] at hc_eq
    have hdiv : 0 < h x / x := hc_eq ▸ hderiv_pos
    exact (div_pos_iff_of_pos_right hx).mp hdiv
  have hmul_neg : 0 < h x * Real.exp (-x) := mul_pos hx_pos (Real.exp_pos (-x))
  have hexp_ident : h x * Real.exp (-x) =
      x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x)) := by
    dsimp only [h]
    have h2x : Real.exp (2 * x) * Real.exp (-x) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    calc ((x - 1) * Real.exp (2 * x) + (x + 1)) * Real.exp (-x)
        = (x - 1) * (Real.exp (2 * x) * Real.exp (-x)) + (x + 1) * Real.exp (-x) := by ring
      _ = (x - 1) * Real.exp x + (x + 1) * Real.exp (-x) := by rw [h2x]
      _ = x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x)) := by ring
  rw [hexp_ident] at hmul_neg
  have hden_pos : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hsimp : ((Real.exp x - Real.exp (-x)) / 2) / ((Real.exp x + Real.exp (-x)) / 2) =
      (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
    field_simp [hden_pos.ne']
  rw [hsimp, div_lt_iff₀ hden_pos]
  linarith

/-- Non-strict hyperbolic tangent bound `Real.tanh x ≤ x` for all `x ≥ 0`. -/
theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact (tanh_lt_self hpos).le

/-- Every `0 < β ≤ 1 / 18` lies strictly inside the Dobrushin domain `18 * Real.tanh β < 1`. -/
theorem eighteen_mul_tanh_lt_one_of_le {β : ℝ} (hβ : 0 < β) (hβ_le : β ≤ (1 : ℝ) / 18) :
    18 * Real.tanh β < 1 := by
  have ht : Real.tanh β < β := tanh_lt_self hβ
  linarith

/-- On `0 < β`, the sharp Dobrushin rate strictly dominates `Real.log (1 / (18 * β))`. -/
theorem log_dobrushin_rate_gt_linear {β : ℝ} (hβ : 0 < β) :
    Real.log (1 / (18 * β)) < Real.log (1 / (18 * Real.tanh β)) := by
  have ht_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have ht_lt : Real.tanh β < β := tanh_lt_self hβ
  refine Real.log_lt_log (div_pos zero_lt_one (by linarith)) ?_
  exact div_lt_div_of_pos_left zero_lt_one (by linarith) (by linarith)

/-- Exact exponential-to-geometric identity for the 4D Dobrushin rate. -/
lemma exp_neg_dobrushin_rate_mul {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) = (18 * Real.tanh β) ^ n := by
  have h18t_pos : 0 < 18 * Real.tanh β := by linarith [tanh_pos_of_pos hβ]
  have hstep : Real.exp (-Real.log (1 / (18 * Real.tanh β))) = 18 * Real.tanh β := by
    rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one h18t_pos), one_div, inv_inv]
  calc Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ))
      = Real.exp ((n : ℝ) * (-Real.log (1 / (18 * Real.tanh β)))) := by congr 1; ring
    _ = (Real.exp (-Real.log (1 / (18 * Real.tanh β)))) ^ n := Real.exp_nat_mul _ n
    _ = (18 * Real.tanh β) ^ n := by rw [hstep]

/-- Hockey-stick binomial identity `∑_{k ≤ n} C(k + p, p) = C(n + p + 1, p + 1)`. -/
lemma sum_range_choose_add (p n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (k + p) p = Nat.choose (n + p + 1) (p + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + p + 1 = (n + p + 1) + 1 := by omega
    have h2 : n + 1 + p = n + p + 1 := by omega
    rw [h1, h2, add_comm]
    exact (Nat.choose_succ_succ (n + p + 1) p).symm

/-- Elementary absorption identity `(a + 1) * C(a, k) = C(a + 1, k + 1) * (k + 1)`. -/
lemma add_one_mul_choose_eq (a k : ℕ) :
    (a + 1) * Nat.choose a k = Nat.choose (a + 1) (k + 1) * (k + 1) := by
  induction a generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ n =>
      have h0 : Nat.choose 1 (n + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  | succ a ih =>
    cases k with
    | zero =>
      simp [Nat.choose_one_right]
    | succ k =>
      rw [Nat.choose_succ_succ a k, Nat.choose_succ_succ (a + 1) (k + 1)]
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : Nat.choose a k + Nat.choose a (k + 1) = Nat.choose (a + 1) (k + 1) :=
        (Nat.choose_succ_succ a k).symm
      linarith

/-- Elementary comparison `n ^ p ≤ p! * C(n + p, p)` relating polynomial and rising-factorial moments. -/
lemma pow_le_factorial_mul_choose (n p : ℕ) :
    n ^ p ≤ p.factorial * Nat.choose (n + p) p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hrec : (n + p + 1) * Nat.choose (n + p) p =
        Nat.choose (n + p + 1) (p + 1) * (p + 1) :=
      add_one_mul_choose_eq (n + p) p
    have hfact : (p + 1).factorial * Nat.choose (n + (p + 1)) (p + 1) =
        (n + p + 1) * (p.factorial * Nat.choose (n + p) p) := by
      have harg : n + (p + 1) = n + p + 1 := by omega
      rw [harg, Nat.factorial_succ]
      calc (p + 1) * p.factorial * Nat.choose (n + p + 1) (p + 1)
          = p.factorial * (Nat.choose (n + p + 1) (p + 1) * (p + 1)) := by ring
        _ = p.factorial * ((n + p + 1) * Nat.choose (n + p) p) := by rw [hrec]
        _ = (n + p + 1) * (p.factorial * Nat.choose (n + p) p) := by ring
    rw [hfact, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

/-- Finite-horizon upper bound for the `p`-th rising-factorial geometric series. -/
theorem sum_range_choose_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (p K : ℕ) :
    ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * r ^ n ≤ (1 - r)⁻¹ ^ (p + 1) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : ∀ M : ℕ, ∑ j ∈ Finset.range M, r ^ j ≤ (1 - r)⁻¹ := by
    intro M
    rw [geom_sum_eq (ne_of_lt hr1)]
    have hnum : 1 - r ^ M ≤ 1 := by linarith [pow_nonneg hr0 M]
    have hrew : (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
      have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
      have hne2 : 1 - r ≠ 0 := h1r_pos.ne'
      field_simp [hne1, hne2]
      ring
    rw [hrew, div_eq_mul_inv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr h1r_pos.le)
  induction p generalizing K with
  | zero =>
    simpa using hgeom K
  | succ p ih =>
    let s : Finset (Σ _ : ℕ, ℕ) := (Finset.range K).sigma (fun n => Finset.range (n + 1))
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 - x.2)
    let g : ℕ × ℕ → ℝ := fun y => ((Nat.choose (y.1 + p) p : ℝ) * r ^ y.1) * r ^ y.2
    have hlhs :
        ∑ n ∈ Finset.range K, (Nat.choose (n + (p + 1)) (p + 1) : ℝ) * r ^ n =
          ∑ x ∈ s, g (φ x) := by
      have hterm : ∀ n : ℕ,
          (Nat.choose (n + (p + 1)) (p + 1) : ℝ) * r ^ n =
            ∑ k ∈ Finset.range (n + 1), ((Nat.choose (k + p) p : ℝ) * r ^ k) * r ^ (n - k) := by
        intro n
        have harg : n + (p + 1) = n + p + 1 := by omega
        rw [harg, ← sum_range_choose_add p n, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : r ^ n = r ^ k * r ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hkn]
        rw [hpow]
        ring
      simp_rw [hterm]
      dsimp only [s, g, φ]
      rw [Finset.sum_sigma']
    have hφ_inj : Set.InjOn φ (s : Set (Σ _ : ℕ, ℕ)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.2 ≤ x₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx₁).2)
      have h2 : x₂.2 ≤ x₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx₂).2)
      have hfst : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have hsnd : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd heq
      have hf1 : x₁.1 = x₂.1 := by omega
      cases x₁; cases x₂
      simp only at hf1 hfst
      subst hf1; subst hfst; rfl
    have hsub : s.image φ ⊆ Finset.range K ×ˢ Finset.range K := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx1 : x.1 < K := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
      have hx2 : x.2 < x.1 + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2
      dsimp only [φ]
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hprod_le :
        ∑ n ∈ Finset.range K, (Nat.choose (n + (p + 1)) (p + 1) : ℝ) * r ^ n ≤
          (∑ k ∈ Finset.range K, (Nat.choose (k + p) p : ℝ) * r ^ k) *
            (∑ j ∈ Finset.range K, r ^ j) := by
      rw [hlhs, ← Finset.sum_image hφ_inj]
      calc ∑ y ∈ s.image φ, g y
          ≤ ∑ y ∈ Finset.range K ×ˢ Finset.range K, g y :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by dsimp only [g]; positivity
        _ = (∑ k ∈ Finset.range K, (Nat.choose (k + p) p : ℝ) * r ^ k) *
              (∑ j ∈ Finset.range K, r ^ j) := by
            dsimp only [g]
            rw [Finset.sum_product]
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
    calc ∑ n ∈ Finset.range K, (Nat.choose (n + (p + 1)) (p + 1) : ℝ) * r ^ n
        ≤ (∑ k ∈ Finset.range K, (Nat.choose (k + p) p : ℝ) * r ^ k) *
            (∑ j ∈ Finset.range K, r ^ j) := hprod_le
      _ ≤ (1 - r)⁻¹ ^ (p + 1) * (1 - r)⁻¹ :=
          mul_le_mul (ih K) (hgeom K) (Finset.sum_nonneg fun j _ => pow_nonneg hr0 j)
            (pow_nonneg (inv_nonneg.mpr h1r_pos.le) (p + 1))
      _ = (1 - r)⁻¹ ^ (p + 1 + 1) := by ring

/-- Summability and explicit geometric bound for the `p`-th rising-factorial geometric series. -/
theorem summable_and_tsum_choose_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (p : ℕ) :
    Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * r ^ n) ∧
    (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * r ^ n) ≤ (1 - r)⁻¹ ^ (p + 1) := by
  have hs : Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * r ^ n) :=
    summable_of_sum_range_le (fun n => by positivity) (sum_range_choose_mul_pow_le hr0 hr1 p)
  refine ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun K => sum_range_choose_mul_pow_le hr0 hr1 p K)⟩

/-- Generic geometric-decay-to-susceptibility-and-moments engine:
    any sequence `a : ℕ → ℝ` obeying `|a n| ≤ C * r ^ n` (`0 ≤ r < 1`, `0 ≤ C`) has finite
    absolute susceptibility `≤ C / (1 - r)`, geometric rising-factorial moments
    `≤ C / (1 - r) ^ (p + 1)`, and finite polynomial moments of all orders `p : ℕ`. -/
theorem geometric_decay_susceptibility_and_moments {a : ℕ → ℝ} {C r : ℝ}
    (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) (hdecay : ∀ n : ℕ, |a n| ≤ C * r ^ n) :
    Summable (fun n : ℕ => |a n|) ∧
    Summable a ∧
    (∀ K : ℕ, ∑ n ∈ Finset.range K, |a n| ≤ C / (1 - r)) ∧
    (∑' n : ℕ, |a n|) ≤ C / (1 - r) ∧
    |∑' n : ℕ, a n| ≤ C / (1 - r) ∧
    ∀ p : ℕ,
      Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * |a n|) ∧
      (∀ K : ℕ, ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * |a n| ≤
        C / (1 - r) ^ (p + 1)) ∧
      (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * |a n|) ≤ C / (1 - r) ^ (p + 1) ∧
      Summable (fun n : ℕ => (n : ℝ) ^ p * |a n|) ∧
      (∑' n : ℕ, (n : ℝ) ^ p * |a n|) ≤ (p.factorial : ℝ) * C / (1 - r) ^ (p + 1) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hmoments : ∀ p : ℕ,
      Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * |a n|) ∧
      (∀ K : ℕ, ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * |a n| ≤
        C / (1 - r) ^ (p + 1)) ∧
      (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * |a n|) ≤ C / (1 - r) ^ (p + 1) ∧
      Summable (fun n : ℕ => (n : ℝ) ^ p * |a n|) ∧
      (∑' n : ℕ, (n : ℝ) ^ p * |a n|) ≤ (p.factorial : ℝ) * C / (1 - r) ^ (p + 1) := by
    intro p
    have hK : ∀ K : ℕ, ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * |a n| ≤
        C / (1 - r) ^ (p + 1) := by
      intro K
      calc ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * |a n|
          ≤ ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * (C * r ^ n) :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hdecay n) (Nat.cast_nonneg _)
        _ = C * ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * r ^ n := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ C * (1 - r)⁻¹ ^ (p + 1) :=
            mul_le_mul_of_nonneg_left (sum_range_choose_mul_pow_le hr0 hr1 p K) hC
        _ = C / (1 - r) ^ (p + 1) := by rw [inv_pow, div_eq_mul_inv]
    have hs_choose : Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * |a n|) :=
      summable_of_sum_range_le (fun n => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hK
    have htsum_choose : (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * |a n|) ≤ C / (1 - r) ^ (p + 1) :=
      le_of_tendsto hs_choose.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hK)
    have hK_poly : ∀ K : ℕ, ∑ n ∈ Finset.range K, (n : ℝ) ^ p * |a n| ≤
        (p.factorial : ℝ) * C / (1 - r) ^ (p + 1) := by
      intro K
      calc ∑ n ∈ Finset.range K, (n : ℝ) ^ p * |a n|
          ≤ ∑ n ∈ Finset.range K, ((p.factorial : ℝ) * (Nat.choose (n + p) p : ℝ)) * |a n| := by
            refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact_mod_cast pow_le_factorial_mul_choose n p
        _ = (p.factorial : ℝ) * ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * |a n| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ (p.factorial : ℝ) * (C / (1 - r) ^ (p + 1)) :=
            mul_le_mul_of_nonneg_left (hK K) (Nat.cast_nonneg _)
        _ = (p.factorial : ℝ) * C / (1 - r) ^ (p + 1) := by ring
    have hs_poly : Summable (fun n : ℕ => (n : ℝ) ^ p * |a n|) :=
      summable_of_sum_range_le (fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) p) (abs_nonneg _)) hK_poly
    have htsum_poly : (∑' n : ℕ, (n : ℝ) ^ p * |a n|) ≤ (p.factorial : ℝ) * C / (1 - r) ^ (p + 1) :=
      le_of_tendsto hs_poly.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hK_poly)
    exact ⟨hs_choose, hK, htsum_choose, hs_poly, htsum_poly⟩
  obtain ⟨hs0, hK0, htsum0, _, _⟩ := hmoments 0
  have hs_abs : Summable (fun n : ℕ => |a n|) := by simpa using hs0
  have hK_abs : ∀ K : ℕ, ∑ n ∈ Finset.range K, |a n| ≤ C / (1 - r) := fun K => by simpa using hK0 K
  have htsum_abs : (∑' n : ℕ, |a n|) ≤ C / (1 - r) := by simpa using htsum0
  have hnorm : Summable (fun n : ℕ => ‖a n‖) := by
    simpa only [Real.norm_eq_abs] using hs_abs
  have hs_a : Summable a := Summable.of_norm hnorm
  have habs_tsum : |∑' n : ℕ, a n| ≤ C / (1 - r) := by
    have h1 : |∑' n : ℕ, a n| ≤ ∑' n : ℕ, |a n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    exact h1.trans htsum_abs
  exact ⟨hs_abs, hs_a, hK_abs, htsum_abs, habs_tsum, hmoments⟩

/-! ## 2. Complex `wilsonOSConnectedTwoPoint` Decomposition & Volume-Uniform OS Decay -/

lemma integrable_of_cont_complex {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {f : Ω → ℂ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Real-and-imaginary splitting of `boxWilsonExpectation` for any box-continuous complex observable. -/
lemma boxWilsonExpectation_re_im {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ)
    (hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    boxWilsonExpectation (sunHaarMeasure N) β Λ F =
      ((boxWilsonExpectationReal β Λ (fun U => (F U).re) : ℝ) : ℂ) +
        Complex.I * ((boxWilsonExpectationReal β Λ (fun U => (F U).im) : ℝ) : ℂ) := by
  let μΛ := Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)
  have hw_cont : Continuous (fun U : FiniteBoxConfig N Λ => (boxWilsonWeight β Λ U : ℂ)) :=
    Complex.continuous_ofReal.comp (LatticeOSTransfer.continuous_boxWilsonWeight β Λ)
  have hre_cont : Continuous (fun U : FiniteBoxConfig N Λ => (F (extendBoxConfig U)).re) :=
    Complex.continuous_re.comp hF_cont
  have him_cont : Continuous (fun U : FiniteBoxConfig N Λ => (F (extendBoxConfig U)).im) :=
    Complex.continuous_im.comp hF_cont
  have h1 : Integrable (fun U : FiniteBoxConfig N Λ =>
      (boxWilsonWeight β Λ U : ℂ) * ((F (extendBoxConfig U)).re : ℂ)) μΛ :=
    integrable_of_cont_complex (hw_cont.mul (Complex.continuous_ofReal.comp hre_cont))
  have h2 : Integrable (fun U : FiniteBoxConfig N Λ =>
      Complex.I * ((boxWilsonWeight β Λ U : ℂ) * ((F (extendBoxConfig U)).im : ℂ))) μΛ :=
    integrable_of_cont_complex
      (continuous_const.mul (hw_cont.mul (Complex.continuous_ofReal.comp him_cont)))
  have hpt :
      (fun U : FiniteBoxConfig N Λ => (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)) =
        fun U : FiniteBoxConfig N Λ =>
          (boxWilsonWeight β Λ U : ℂ) * ((F (extendBoxConfig U)).re : ℂ) +
            Complex.I * ((boxWilsonWeight β Λ U : ℂ) * ((F (extendBoxConfig U)).im : ℂ)) := by
    funext U
    conv_lhs => rw [← Complex.re_add_im (F (extendBoxConfig U))]
    ring
  rw [← boxWilsonExpectation_ofReal β Λ (fun U => (F U).re),
      ← boxWilsonExpectation_ofReal β Λ (fun U => (F U).im)]
  unfold boxWilsonExpectation
  change ((boxWilsonPartitionFn (sunHaarMeasure N) β Λ : ℂ))⁻¹ *
      (∫ U, (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U) ∂μΛ) = _
  rw [hpt, integral_add h1 h2, integral_const_mul]
  ring

/-- Real part of `boxWilsonCovariance` splits exactly as the sum of real-part and imaginary-part
    real covariances. -/
lemma re_boxWilsonCovariance_split {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ)
    (hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hG_cont : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U))) :
    (boxWilsonCovariance (sunHaarMeasure N) β Λ F G).re =
      (boxWilsonExpectationReal β Λ (fun U => (F U).re * (G U).re) -
        boxWilsonExpectationReal β Λ (fun U => (F U).re) *
          boxWilsonExpectationReal β Λ (fun U => (G U).re)) +
      (boxWilsonExpectationReal β Λ (fun U => (F U).im * (G U).im) -
        boxWilsonExpectationReal β Λ (fun U => (F U).im) *
          boxWilsonExpectationReal β Λ (fun U => (G U).im)) := by
  let μΛ := Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) :=
    LatticeOSTransfer.continuous_boxWilsonWeight β Λ
  have hFr : Continuous (fun U : FiniteBoxConfig N Λ => (F (extendBoxConfig U)).re) :=
    Complex.continuous_re.comp hF_cont
  have hFi : Continuous (fun U : FiniteBoxConfig N Λ => (F (extendBoxConfig U)).im) :=
    Complex.continuous_im.comp hF_cont
  have hGr : Continuous (fun U : FiniteBoxConfig N Λ => (G (extendBoxConfig U)).re) :=
    Complex.continuous_re.comp hG_cont
  have hGi : Continuous (fun U : FiniteBoxConfig N Λ => (G (extendBoxConfig U)).im) :=
    Complex.continuous_im.comp hG_cont
  have hprod_cont : Continuous (fun U : FiniteBoxConfig N Λ =>
      star (F (extendBoxConfig U)) * G (extendBoxConfig U)) :=
    (continuous_star.comp hF_cont).mul hG_cont
  have hprod_re : (fun U : GaugeConfig N => (star (F U) * G U).re) =
      fun U => (F U).re * (G U).re + (F U).im * (G U).im := by
    funext U; simp
  have hadd_real :
      boxWilsonExpectationReal β Λ (fun U => (F U).re * (G U).re + (F U).im * (G U).im) =
        boxWilsonExpectationReal β Λ (fun U => (F U).re * (G U).re) +
        boxWilsonExpectationReal β Λ (fun U => (F U).im * (G U).im) := by
    unfold boxWilsonExpectationReal
    have hfun : (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          ((F (extendBoxConfig U)).re * (G (extendBoxConfig U)).re +
           (F (extendBoxConfig U)).im * (G (extendBoxConfig U)).im)) =
        fun U => boxWilsonWeight β Λ U * ((F (extendBoxConfig U)).re * (G (extendBoxConfig U)).re) +
          boxWilsonWeight β Λ U * ((F (extendBoxConfig U)).im * (G (extendBoxConfig U)).im) := by
      funext U; ring
    have hIA : Integrable (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U * ((F (extendBoxConfig U)).re * (G (extendBoxConfig U)).re)) μΛ :=
      integrable_of_cont (hw_cont.mul (hFr.mul hGr))
    have hIB : Integrable (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U * ((F (extendBoxConfig U)).im * (G (extendBoxConfig U)).im)) μΛ :=
      integrable_of_cont (hw_cont.mul (hFi.mul hGi))
    rw [hfun, integral_add hIA hIB]
    ring
  unfold boxWilsonCovariance
  rw [boxWilsonExpectation_re_im β Λ (fun U => star (F U) * G U) hprod_cont,
      boxWilsonExpectation_re_im β Λ F hF_cont,
      boxWilsonExpectation_re_im β Λ G hG_cont,
      hprod_re, hadd_real]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

/-- Forward Euclidean time shift of a lattice link by `n` steps. -/
def timeShiftLink (n : ℕ) (l : Link) : Link :=
  ⟨timeShiftSite n l.site, l.dir⟩

/-- Backward Euclidean time shift of a lattice link by `n` steps (inverse of `timeShiftLink n`). -/
def timeUnshiftLink (n : ℕ) (l : Link) : Link :=
  ⟨fun μ => if μ = 0 then l.site 0 - (n : ℤ) else l.site μ, l.dir⟩

lemma timeShiftLink_timeUnshiftLink (n : ℕ) (l : Link) :
    timeShiftLink n (timeUnshiftLink n l) = l := by
  cases l with
  | mk x d =>
    simp only [timeShiftLink, timeUnshiftLink, Link.mk.injEq, and_true]
    funext μ
    by_cases h : μ = 0
    · subst h; simp [timeShiftSite]
    · simp [h, timeShiftSite]

lemma timeUnshiftLink_timeShiftLink (n : ℕ) (l : Link) :
    timeUnshiftLink n (timeShiftLink n l) = l := by
  cases l with
  | mk x d =>
    simp only [timeShiftLink, timeUnshiftLink, Link.mk.injEq, and_true]
    funext μ
    by_cases h : μ = 0
    · subst h; simp [timeShiftSite]
    · simp [h, timeShiftSite]

lemma reflectLink_site_zero_nonpos {l : Link} (hl : 0 ≤ l.site 0) :
    (reflectLink l).site 0 ≤ 0 := by
  unfold reflectLink
  split_ifs with hd
  · dsimp only [timeReflectSite, shiftSite, unitStep]
    simp only [↓reduceIte]
    omega
  · dsimp only [timeReflectSite]
    simp only [↓reduceIte]
    omega

lemma timeReflect_local {N : ℕ} {S : Finset Link} {F : GaugeConfig N → ℂ}
    (hLoc : ∀ U V, (∀ l ∈ S, U l = V l) → F U = F V) :
    ∀ U V, (∀ l ∈ S.image reflectLink, U l = V l) →
      F (timeReflectConfig U) = F (timeReflectConfig V) := by
  intro U V hUV
  refine hLoc _ _ fun l hl => ?_
  rw [timeReflectConfig_apply, timeReflectConfig_apply, hUV _ (Finset.mem_image_of_mem _ hl)]

lemma timeShift_local {N : ℕ} {S : Finset Link} {F : GaugeConfig N → ℂ}
    (hLoc : ∀ U V, (∀ l ∈ S, U l = V l) → F U = F V) (n : ℕ) :
    ∀ U V, (∀ l ∈ S.image (timeShiftLink n), U l = V l) →
      F (timeShiftConfig n U) = F (timeShiftConfig n V) := by
  intro U V hUV
  refine hLoc _ _ fun l hl => ?_
  exact hUV (timeShiftLink n l) (Finset.mem_image_of_mem _ hl)

lemma continuous_boxReflect_4D (N : ℕ) (Λ : SymmetricBox) :
    Continuous (boxReflect (N := N) Λ) := by
  refine continuous_pi fun l => ?_
  unfold boxReflect
  split_ifs
  · exact (continuous_apply (boxLinkReflect Λ l)).inv
  · exact continuous_apply (boxLinkReflect Λ l)

lemma continuous_timeReflect_extendBoxConfig {N : ℕ} {Λ : SymmetricBox}
    {F : GaugeConfig N → ℂ}
    (hCont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    Continuous (fun U : FiniteBoxConfig N Λ => F (timeReflectConfig (extendBoxConfig U))) := by
  have heq :
      (fun U : FiniteBoxConfig N Λ => F (timeReflectConfig (extendBoxConfig U))) =
        (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) ∘ boxReflect Λ := by
    funext U
    simp only [Function.comp_apply, extendBoxConfig_boxReflect]
  rw [heq]
  exact hCont.comp (continuous_boxReflect_4D N Λ)

/-- Volume-uniform 4D exponential decay for `wilsonOSConnectedTwoPoint` of ANY two bounded
    box-continuous positive-time local complex observables `F, G` separated by time shift `n`,
    with respect to any Borel left-invariant Haar probability measure `μHaar` on `SU(N)`. -/
theorem wilsonOSConnectedTwoPoint_pair_decay {N : ℕ} (hN : 2 ≤ N)
    [mSUN : MeasurableSpace (SUN N)] [hBorel : BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [hProb : IsProbabilityMeasure μHaar]
    [hLeft : μHaar.IsMulLeftInvariant]
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    (Λ : SymmetricBox) (SF SG : Finset Link) (F G : GaugeConfig N → ℂ) (M_F M_G : ℝ)
    (hMF : 0 ≤ M_F) (hMG : 0 ≤ M_G)
    (hF_loc : ∀ U V, (∀ l ∈ SF, U l = V l) → F U = F V)
    (hG_loc : ∀ U V, (∀ l ∈ SG, U l = V l) → G U = G V)
    (hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hG_cont : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)))
    (hF_bdd : ∀ U, ‖F U‖ ≤ M_F) (hG_bdd : ∀ U, ‖G U‖ ≤ M_G)
    (hPosF : ∀ l ∈ SF, 0 ≤ l.site 0) (hPosG : ∀ l ∈ SG, 0 ≤ l.site 0)
    (n : ℕ) :
    |wilsonOSConnectedTwoPoint μHaar β Λ F (fun U => G (timeShiftConfig n U))| ≤
      2 * (SF.card : ℝ) * M_F * M_G *
        Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) := by
  have hm : mSUN = SUNHaar.instMeasurableSpaceSUN N := hBorel.measurable_eq
  subst hm
  have hμ : μHaar = SUNHaar.sunHaarMeasure N := @SUNHaar.sunHaarMeasure_unique N μHaar hProb hLeft
  subst hμ
  let A : Finset Link := SF.image reflectLink
  let B : Finset Link := SG.image (timeShiftLink n)
  let F_ref : GaugeConfig N → ℂ := fun U => F (timeReflectConfig U)
  let G_sh : GaugeConfig N → ℂ := fun U => G (timeShiftConfig n U)
  have hsep : ∀ l₁ ∈ A, ∀ l₂ ∈ B, (n : ℤ) ≤ l₂.site 0 - l₁.site 0 := by
    intro l₁ hl₁ l₂ hl₂
    rcases Finset.mem_image.mp hl₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hl₂ with ⟨b, hb, rfl⟩
    have h1 : (reflectLink a).site 0 ≤ 0 := reflectLink_site_zero_nonpos (hPosF a ha)
    have h2 : (timeShiftLink n b).site 0 = b.site 0 + (n : ℤ) := by
      simp [timeShiftLink, timeShiftSite]
    have hb0 : 0 ≤ b.site 0 := hPosG b hb
    omega
  have hF_ref_cont : Continuous (fun U : FiniteBoxConfig N Λ => F_ref (extendBoxConfig U)) :=
    continuous_timeReflect_extendBoxConfig hF_cont
  have hG_sh_cont : Continuous (fun U : FiniteBoxConfig N Λ => G_sh (extendBoxConfig U)) :=
    continuous_timeShift_extendBoxConfig G SG hG_loc hG_cont hPosG n
  have hrr := dobrushin_exponential_clustering_4D hN hβ hβ_dob Λ A B
    (fun U => (F_ref U).re) (fun U => (G_sh U).re) n
    (fun U V h => congrArg Complex.re (timeReflect_local hF_loc U V h))
    (fun U V h => congrArg Complex.re (timeShift_local hG_loc n U V h))
    (Complex.continuous_re.comp hF_ref_cont) (Complex.continuous_re.comp hG_sh_cont)
    hsep M_F M_G hMF hMG
    (fun U => (Complex.abs_re_le_norm _).trans (hF_bdd _))
    (fun U => (Complex.abs_re_le_norm _).trans (hG_bdd _))
  have hii := dobrushin_exponential_clustering_4D hN hβ hβ_dob Λ A B
    (fun U => (F_ref U).im) (fun U => (G_sh U).im) n
    (fun U V h => congrArg Complex.im (timeReflect_local hF_loc U V h))
    (fun U V h => congrArg Complex.im (timeShift_local hG_loc n U V h))
    (Complex.continuous_im.comp hF_ref_cont) (Complex.continuous_im.comp hG_sh_cont)
    hsep M_F M_G hMF hMG
    (fun U => (Complex.abs_im_le_norm _).trans (hF_bdd _))
    (fun U => (Complex.abs_im_le_norm _).trans (hG_bdd _))
  rw [norm_boxWilsonCovariance_ofReal] at hrr hii
  have heq_os :
      wilsonOSConnectedTwoPoint (sunHaarMeasure N) β Λ F G_sh =
        (boxWilsonCovariance (sunHaarMeasure N) β Λ F_ref G_sh).re := rfl
  rw [heq_os, re_boxWilsonCovariance_split β Λ F_ref G_sh hF_ref_cont hG_sh_cont]
  have hcard : (A.card : ℝ) ≤ (SF.card : ℝ) := by
    exact_mod_cast Finset.card_image_le (f := reflectLink) (s := SF)
  calc |(boxWilsonExpectationReal β Λ (fun U => (F_ref U).re * (G_sh U).re) -
          boxWilsonExpectationReal β Λ (fun U => (F_ref U).re) *
            boxWilsonExpectationReal β Λ (fun U => (G_sh U).re)) +
        (boxWilsonExpectationReal β Λ (fun U => (F_ref U).im * (G_sh U).im) -
          boxWilsonExpectationReal β Λ (fun U => (F_ref U).im) *
            boxWilsonExpectationReal β Λ (fun U => (G_sh U).im))|
      ≤ |boxWilsonExpectationReal β Λ (fun U => (F_ref U).re * (G_sh U).re) -
          boxWilsonExpectationReal β Λ (fun U => (F_ref U).re) *
            boxWilsonExpectationReal β Λ (fun U => (G_sh U).re)| +
        |boxWilsonExpectationReal β Λ (fun U => (F_ref U).im * (G_sh U).im) -
          boxWilsonExpectationReal β Λ (fun U => (F_ref U).im) *
            boxWilsonExpectationReal β Λ (fun U => (G_sh U).im)| := abs_add_le _ _
    _ ≤ (A.card : ℝ) * M_F * M_G * Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) +
        (A.card : ℝ) * M_F * M_G * Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) :=
        add_le_add hrr hii
    _ = 2 * (A.card : ℝ) * M_F * M_G * Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) := by
        ring
    _ ≤ 2 * (SF.card : ℝ) * M_F * M_G * Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) := by
        have hfac : 0 ≤ 2 * M_F * M_G * Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) := by
          positivity
        nlinarith

/-- End-to-end volume-uniform 4D OS reflection positivity, Cauchy–Schwarz, exponential decay,
    finite temporal susceptibility, and all rising-factorial / polynomial moments for any
    bounded box-continuous positive-time local complex observable `F`. -/
theorem wilsonOSConnectedTwoPoint_decay_and_susceptibility {N : ℕ} (hN : 2 ≤ N)
    [mSUN : MeasurableSpace (SUN N)] [hBorel : BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [hProb : IsProbabilityMeasure μHaar]
    [hLeft : μHaar.IsMulLeftInvariant]
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    (Λ : SymmetricBox) (S : Finset Link) (F : GaugeConfig N → ℂ) (M_F : ℝ)
    (hMF : 0 ≤ M_F)
    (hF_loc : ∀ U V, (∀ l ∈ S, U l = V l) → F U = F V)
    (hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hF_bdd : ∀ U, ‖F U‖ ≤ M_F)
    (hPos : ∀ l ∈ S, 0 ≤ l.site 0) :
    let m : ℝ := Real.log (1 / (18 * Real.tanh β))
    let C_F : ℝ := 2 * (S.card : ℝ) * M_F ^ 2
    let S2 : ℕ → ℝ := fun n =>
      wilsonOSConnectedTwoPoint μHaar β Λ F (fun U => F (timeShiftConfig n U))
    0 ≤ wilsonOSConnectedTwoPoint μHaar β Λ F F ∧
    (∀ n : ℕ, Continuous (fun U : FiniteBoxConfig N Λ =>
      F (timeShiftConfig n (extendBoxConfig U)))) ∧
    (∀ n : ℕ, (S2 n) ^ 2 ≤
      wilsonOSConnectedTwoPoint μHaar β Λ F F *
        wilsonOSConnectedTwoPoint μHaar β Λ
          (fun U => F (timeShiftConfig n U)) (fun U => F (timeShiftConfig n U))) ∧
    (∀ n : ℕ, |S2 n| ≤ C_F * Real.exp (-m * (n : ℝ))) ∧
    Summable (fun n : ℕ => |S2 n|) ∧
    Summable S2 ∧
    (∀ K : ℕ, ∑ n ∈ Finset.range K, |S2 n| ≤ C_F / (1 - 18 * Real.tanh β)) ∧
    (∑' n : ℕ, |S2 n|) ≤ C_F / (1 - 18 * Real.tanh β) ∧
    |∑' n : ℕ, S2 n| ≤ C_F / (1 - 18 * Real.tanh β) ∧
    ∀ p : ℕ,
      Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * |S2 n|) ∧
      (∀ K : ℕ, ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * |S2 n| ≤
        C_F / (1 - 18 * Real.tanh β) ^ (p + 1)) ∧
      (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * |S2 n|) ≤
        C_F / (1 - 18 * Real.tanh β) ^ (p + 1) ∧
      Summable (fun n : ℕ => (n : ℝ) ^ p * |S2 n|) ∧
      (∑' n : ℕ, (n : ℝ) ^ p * |S2 n|) ≤
        (p.factorial : ℝ) * C_F / (1 - 18 * Real.tanh β) ^ (p + 1) := by
  intro m C_F S2
  have hnonneg : 0 ≤ wilsonOSConnectedTwoPoint μHaar β Λ F F := by
    rw [wilsonOSConnectedTwoPoint_eq_canonical mSUN hBorel μHaar hProb hLeft]
    exact wilsonOSConnectedTwoPoint_self_nonneg β Λ F S hF_loc hF_cont hPos
  have hsh_cont : ∀ n : ℕ, Continuous (fun U : FiniteBoxConfig N Λ =>
      F (timeShiftConfig n (extendBoxConfig U))) :=
    fun n => continuous_timeShift_extendBoxConfig F S hF_loc hF_cont hPos n
  have hcs : ∀ n : ℕ, (S2 n) ^ 2 ≤
      wilsonOSConnectedTwoPoint μHaar β Λ F F *
        wilsonOSConnectedTwoPoint μHaar β Λ
          (fun U => F (timeShiftConfig n U)) (fun U => F (timeShiftConfig n U)) := by
    intro n
    dsimp only [S2]
    rw [wilsonOSConnectedTwoPoint_eq_canonical mSUN hBorel μHaar hProb hLeft,
        wilsonOSConnectedTwoPoint_eq_canonical mSUN hBorel μHaar hProb hLeft,
        wilsonOSConnectedTwoPoint_eq_canonical mSUN hBorel μHaar hProb hLeft]
    refine wilsonOSConnectedTwoPoint_cauchy_schwarz β Λ F (fun U => F (timeShiftConfig n U))
      S (S.image (timeShiftLink n)) hF_loc (timeShift_local hF_loc n) hF_cont (hsh_cont n) hPos ?_
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨a, ha, rfl⟩
    have ha0 : 0 ≤ a.site 0 := hPos a ha
    have hsh0 : (timeShiftLink n a).site 0 = a.site 0 + (n : ℤ) := by
      simp [timeShiftLink, timeShiftSite]
    omega
  have hdecay : ∀ n : ℕ, |S2 n| ≤ C_F * Real.exp (-m * (n : ℝ)) := by
    intro n
    have hpair := wilsonOSConnectedTwoPoint_pair_decay hN μHaar hβ hβ_dob Λ S S F F M_F M_F
      hMF hMF hF_loc hF_loc hF_cont hF_cont hF_bdd hF_bdd hPos hPos n
    have hsq : 2 * (S.card : ℝ) * M_F * M_F = C_F := by dsimp only [C_F]; ring
    simpa only [S2, m, hsq] using hpair
  have hgeom : ∀ n : ℕ, |S2 n| ≤ C_F * (18 * Real.tanh β) ^ n := fun n => by
    rw [← exp_neg_dobrushin_rate_mul hβ n]
    exact hdecay n
  have h18t_nn : 0 ≤ 18 * Real.tanh β := by linarith [tanh_pos_of_pos hβ]
  have hCF_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  obtain ⟨hs_abs, hs_S2, hK_abs, htsum_abs, habs_tsum, hmoments⟩ :=
    geometric_decay_susceptibility_and_moments hCF_nn h18t_nn hβ_dob hgeom
  exact ⟨hnonneg, hsh_cont, hcs, hdecay, hs_abs, hs_S2, hK_abs, htsum_abs, habs_tsum, hmoments⟩

/-! ## 3. Sharp Oscillation-Seminorm 4D Dobrushin OS Decay & Susceptibility (P18 Target 4(a)) -/

/-- Total box oscillation seminorm `∑_{l ∈ Λ.boxLinks} oscAt l f` on `FiniteBoxConfig N Λ`. -/
def totalBoxOsc {N : ℕ} (Λ : SymmetricBox) (f : FiniteBoxConfig N Λ → ℝ) : ℝ :=
  ∑ l : Λ.boxLinks, oscAt l f

lemma totalBoxOsc_nonneg {N : ℕ} (Λ : SymmetricBox) {f : FiniteBoxConfig N Λ → ℝ}
    (hf : Continuous f) : 0 ≤ totalBoxOsc Λ f :=
  Finset.sum_nonneg fun l _ => oscAt_nonneg l (bounded_of_continuous_compact hf)

/-- Popoviciu oscillation covariance bound:
    if `p ≥ 0` integrates to `1`, `osc(h) ≤ H`, and `osc(g) ≤ K`, then
    `|Cov_p(h, g)| ≤ (1 / 4) * H * K`. -/
lemma abs_weighted_cov_le_quarter_osc_mul_osc {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {p h g : Ω → ℝ} (hp_cont : Continuous p) (hp_nn : ∀ ω, 0 ≤ p ω)
    (hp_int : ∫ ω, p ω ∂ν = 1)
    (hh_cont : Continuous h) (hg_cont : Continuous g)
    {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hosc_h : ∀ ω₁ ω₂, |h ω₁ - h ω₂| ≤ H) (hosc_g : ∀ ω₁ ω₂, |g ω₁ - g ω₂| ≤ K) :
    |(∫ ω, p ω * (h ω * g ω) ∂ν) - (∫ ω, p ω * h ω ∂ν) * (∫ ω, p ω * g ω ∂ν)| ≤
      (1 / 4 : ℝ) * H * K := by
  obtain ⟨ω_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg_cont.continuousOn
  obtain ⟨ω_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg_cont.continuousOn
  set c : ℝ := (g ω_min + g ω_max) / 2 with hc
  have hspan : g ω_max - g ω_min ≤ K := by
    have hle := hosc_g ω_max ω_min
    have hord : g ω_min ≤ g ω_max := hmin (Set.mem_univ ω_max)
    rw [abs_of_nonneg (sub_nonneg.mpr hord)] at hle
    exact hle
  have hg_shift_bdd : ∀ ω, |g ω - c| ≤ K / 2 := fun ω => by
    have h1 : g ω_min ≤ g ω := hmin (Set.mem_univ ω)
    have h2 : g ω ≤ g ω_max := hmax (Set.mem_univ ω)
    exact abs_le.mpr ⟨by linarith [hc], by linarith [hc]⟩
  have hcov_shift :
      (∫ ω, p ω * (h ω * g ω) ∂ν) - (∫ ω, p ω * h ω ∂ν) * (∫ ω, p ω * g ω ∂ν) =
      (∫ ω, p ω * (h ω * (g ω - c)) ∂ν) - (∫ ω, p ω * h ω ∂ν) * (∫ ω, p ω * (g ω - c) ∂ν) := by
    have hfun1 : (fun ω => p ω * (h ω * (g ω - c))) =
        fun ω => p ω * (h ω * g ω) - c * (p ω * h ω) := by funext ω; ring
    have hfun2 : (fun ω => p ω * (g ω - c)) =
        fun ω => p ω * g ω - c * p ω := by funext ω; ring
    have ha1 : Integrable (fun ω => p ω * (h ω * g ω)) ν :=
      integrable_of_cont (hp_cont.mul (hh_cont.mul hg_cont))
    have hb1 : Integrable (fun ω => c * (p ω * h ω)) ν :=
      (integrable_of_cont (hp_cont.mul hh_cont)).const_mul c
    have ha2 : Integrable (fun ω => p ω * g ω) ν :=
      integrable_of_cont (hp_cont.mul hg_cont)
    have hb2 : Integrable (fun ω => c * p ω) ν :=
      (integrable_of_cont hp_cont).const_mul c
    rw [hfun1, hfun2, integral_sub ha1 hb1, integral_sub ha2 hb2,
        integral_const_mul, integral_const_mul, hp_int]
    ring
  rw [hcov_shift]
  have hg_sub_cont : Continuous (fun ω => g ω - c) := hg_cont.sub continuous_const
  have hres := abs_weighted_cov_le_half_osc_mul_bound hp_cont hp_nn hp_int hh_cont
    hg_sub_cont hH (by linarith) hosc_h hg_shift_bdd
  linarith

/-- Sharp oscillation-seminorm exponential clustering for real local box-continuous observables
    `F, G` separated by Euclidean time `d` on `18 * Real.tanh β < 1`, with zero `M_F` requirement
    and sharp constant `1 / 4`. -/
theorem dobrushin_osc_clustering_real_4D {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    (Λ : SymmetricBox) (A B : Finset Link) (F G : GaugeConfig N → ℝ) (d : ℕ)
    (hF_loc : ∀ U V, (∀ l ∈ A, U l = V l) → F U = F V)
    (hG_loc : ∀ U V, (∀ l ∈ B, U l = V l) → G U = G V)
    (hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hG_cont : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)))
    (hsep : ∀ l₁ ∈ A, ∀ l₂ ∈ B, (d : ℤ) ≤ l₂.site 0 - l₁.site 0) :
    let f : FiniteBoxConfig N Λ → ℝ := fun U => F (extendBoxConfig U)
    let g : FiniteBoxConfig N Λ → ℝ := fun U => G (extendBoxConfig U)
    |boxWilsonExpectationReal β Λ (fun U => F U * G U) -
      boxWilsonExpectationReal β Λ F * boxWilsonExpectationReal β Λ G| ≤
      (1 / 4 : ℝ) * totalBoxOsc Λ f * totalBoxOsc Λ g *
        Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (d : ℝ)) := by
  intro f g
  set m : ℝ := Real.log (1 / (18 * Real.tanh β))
  have htanh_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have h18t_pos : 0 < 18 * Real.tanh β := by linarith
  have hm_pos : 0 < m := Real.log_pos (by rw [one_lt_div h18t_pos]; exact hβ_dob)
  have hZpos : 0 < boxWilsonPartitionFn (sunHaarMeasure N) β Λ :=
    LatticeOSTransfer.boxWilsonPartitionFn_pos N β Λ
  have hOf : 0 ≤ totalBoxOsc Λ f := totalBoxOsc_nonneg Λ hF_cont
  have hOg : 0 ≤ totalBoxOsc Λ g := totalBoxOsc_nonneg Λ hG_cont
  -- Case 1: `A = ∅`, so `F` is constant.
  by_cases hA : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hF_const : ∀ U : GaugeConfig N, F U = F (fun _ => 1) := fun U =>
      hF_loc U (fun _ => 1) fun l hl => by rw [hA] at hl; exact (Finset.notMem_empty l hl).elim
    have hFG : boxWilsonExpectationReal β Λ (fun U => F U * G U) =
        F (fun _ => 1) * boxWilsonExpectationReal β Λ G := by
      unfold boxWilsonExpectationReal
      simp_rw [hF_const]
      have hfun : (fun U : FiniteBoxConfig N Λ =>
          boxWilsonWeight β Λ U * (F (fun _ => 1) * G (extendBoxConfig U))) =
          fun U => F (fun _ => 1) * (boxWilsonWeight β Λ U * G (extendBoxConfig U)) := by
        funext U; ring
      rw [hfun, integral_const_mul]; ring
    have hF1 : boxWilsonExpectationReal β Λ F = F (fun _ => 1) := by
      unfold boxWilsonExpectationReal
      simp_rw [hF_const]
      rw [integral_mul_const]
      change (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ *
        (boxWilsonPartitionFn (sunHaarMeasure N) β Λ * F (fun _ => 1)) = F (fun _ => 1)
      field_simp [hZpos.ne']
    rw [hFG, hF1, sub_self, abs_zero]
    positivity
  -- Case 2: `B = ∅`, so `G` is constant.
  by_cases hB : B.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hG_const : ∀ U : GaugeConfig N, G U = G (fun _ => 1) := fun U =>
      hG_loc U (fun _ => 1) fun l hl => by rw [hB] at hl; exact (Finset.notMem_empty l hl).elim
    have hFG : boxWilsonExpectationReal β Λ (fun U => F U * G U) =
        boxWilsonExpectationReal β Λ F * G (fun _ => 1) := by
      unfold boxWilsonExpectationReal
      simp_rw [hG_const]
      have hfun : (fun U : FiniteBoxConfig N Λ =>
          boxWilsonWeight β Λ U * (F (extendBoxConfig U) * G (fun _ => 1))) =
          fun U => (boxWilsonWeight β Λ U * F (extendBoxConfig U)) * G (fun _ => 1) := by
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
  -- Case 3: `d = 0` — direct Popoviciu oscillation bound.
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    let μΛ := Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)
    let p : FiniteBoxConfig N Λ → ℝ := fun U =>
      (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ * boxWilsonWeight β Λ U
    have hp_cont : Continuous p :=
      continuous_const.mul (LatticeOSTransfer.continuous_boxWilsonWeight β Λ)
    have hp_nn : ∀ U, 0 ≤ p U := fun U => mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le
    have hp_int : ∫ U, p U ∂μΛ = 1 := by
      simp only [p]
      rw [integral_const_mul]
      exact inv_mul_cancel₀ hZpos.ne'
    have hcov_rew :
        boxWilsonExpectationReal β Λ (fun U => F U * G U) -
          boxWilsonExpectationReal β Λ F * boxWilsonExpectationReal β Λ G =
        (∫ U, p U * (f U * g U) ∂μΛ) - (∫ U, p U * f U ∂μΛ) * (∫ U, p U * g U ∂μΛ) := by
      unfold boxWilsonExpectationReal
      simp only [p, f, g, mul_assoc, integral_const_mul]
      rfl
    rw [hcov_rew]
    exact abs_weighted_cov_le_quarter_osc_mul_osc hp_cont hp_nn hp_int hF_cont hG_cont hOf hOg
      (abs_sub_le_sum_oscAt (bounded_of_continuous_compact hF_cont))
      (abs_sub_le_sum_oscAt (bounded_of_continuous_compact hG_cont))
  -- Case 4: `d ≥ 1`, `A.Nonempty`, `B.Nonempty`.
  let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)
  let V_B := {l : Λ.boxLinks // l.1 ∈ B}
  let V_I := {l : Λ.boxLinks // l.1 ∉ B}
  let μB := Measure.pi (fun _ : V_B => sunHaarMeasure N)
  let μI := Measure.pi (fun _ : V_I => sunHaarMeasure N)
  have hmpB := measurePreserving_splitPredEquiv_symm (sunHaarMeasure N)
    (fun l : Λ.boxLinks => l.1 ∈ B)
  let h : (V_B → SUN N) → ℝ := fun u_B => condExp β Λ B u_B f
  let gB : (V_B → SUN N) → ℝ := fun u_B => g (eB.symm (u_B, fun _ => 1))
  let pB : (V_B → SUN N) → ℝ := fun u_B =>
    (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ * condZ β Λ B u_B
  have hh_cont : Continuous h := continuous_condExp β Λ B hF_cont
  have hgB_cont : Continuous gB :=
    hG_cont.comp (continuous_splitPredEquiv_symm.comp (continuous_id.prodMk continuous_const))
  have hpB_cont : Continuous pB := continuous_const.mul (continuous_condZ β Λ B)
  have hpB_nn : ∀ u_B, 0 ≤ pB u_B := fun u_B =>
    mul_nonneg (inv_nonneg.mpr hZpos.le) (condZ_pos β Λ B u_B).le
  have hgB_eq : ∀ u_B u_I, g (eB.symm (u_B, u_I)) = gB u_B := by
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
      integrable_of_cont
        ((LatticeOSTransfer.continuous_boxWilsonWeight β Λ).comp continuous_splitPredEquiv_symm)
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
      integrable_of_cont
        (((LatticeOSTransfer.continuous_boxWilsonWeight β Λ).mul hF_cont).comp
          continuous_splitPredEquiv_symm)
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
          boxWilsonWeight β Λ (eB.symm z) * g (eB.symm z)) (μB.prod μI) :=
      integrable_of_cont
        (((LatticeOSTransfer.continuous_boxWilsonWeight β Λ).mul hG_cont).comp
          continuous_splitPredEquiv_symm)
    rw [← hmpB.integral_comp' (fun U => boxWilsonWeight β Λ U * g U),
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
          boxWilsonWeight β Λ (eB.symm z) * (f (eB.symm z) * g (eB.symm z))) (μB.prod μI) :=
      integrable_of_cont
        (((LatticeOSTransfer.continuous_boxWilsonWeight β Λ).mul (hF_cont.mul hG_cont)).comp
          continuous_splitPredEquiv_symm)
    rw [← hmpB.integral_comp' (fun U => boxWilsonWeight β Λ U * (f U * g U)),
        integral_prod _ hint_wfg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
    dsimp only
    have hZ_ne : condZ β Λ B u_B ≠ 0 := (condZ_pos β Λ B u_B).ne'
    have hinner :
        (fun u_I => boxWilsonWeight β Λ (eB.symm (u_B, u_I)) *
          (f (eB.symm (u_B, u_I)) * g (eB.symm (u_B, u_I)))) =
        fun u_I => (boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * f (eB.symm (u_B, u_I))) * gB u_B := by
      funext u_I; rw [hgB_eq u_B u_I]; ring
    rw [hinner, integral_mul_const]
    dsimp only [pB, h, condExp, μI, eB, V_I]
    field_simp [hZ_ne]
  rw [hEFG, hEF, hEG]
  refine le_mul_exp_of_forall_lt hm_pos fun m' hm'_nn hm'_lt => ?_
  set tB : ℤ := (B.image (fun l => l.site 0)).min' (hB.image _)
  have htB_le : ∀ l ∈ B, tB ≤ l.site 0 := fun l hl =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hl)
  have htB_mem : ∃ l₂ ∈ B, l₂.site 0 = tB := Finset.mem_image.mp (Finset.min'_mem _ _)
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
      _ < 18 * Real.tanh β * (1 / (18 * Real.tanh β)) := mul_lt_mul_of_pos_left hexp_lt h18t_pos
      _ = 1 := by field_simp [h18t_pos.ne']
  have hosc_h : ∀ u₁ u₂ : V_B → SUN N,
      |h u₁ - h u₂| ≤ totalBoxOsc Λ f * Real.exp (-m' * (d : ℝ)) := by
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
      (fun i _ g' hg' => continuous_singleLinkKernel β Λ i hg')
      (fun i _ g' hg' => oscAt_singleLinkKernel_self β Λ i hg')
      (fun i _ j hne g' hg' => oscAt_singleLinkKernel_other hN hβ.le Λ hne hg')
      (fun i j => by unfold dobrushinMatrix; split_ifs; exact htanh_pos.le; exact le_rfl)
      (condExp β Λ B u₁) (condExp β Λ B u₂)
      (fun i hi g' hg' => condExp_singleLinkKernel β Λ B u₁ i (Finset.mem_filter.mp hi).2 hg')
      (fun i hi g' hg' => condExp_singleLinkKernel β Λ B u₂ i (Finset.mem_filter.mp hi).2 hg')
      (fun g' hg' R hR => abs_condExp_sub_le_osc β Λ B u₁ u₂ hg' hR)
      f hF_cont
    have hsum_le :
        ∑ j : Λ.boxLinks, w j * oscAt j f ≤ totalBoxOsc Λ f * Real.exp (-m' * (d : ℝ)) := by
      have hterm : ∀ j : Λ.boxLinks,
          w j * oscAt j f ≤ oscAt j f * Real.exp (-m' * (d : ℝ)) := by
        intro j
        by_cases hjA : j.1 ∈ A
        · have hd_le : d ≤ ψ j.1 := by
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
          have hnn := oscAt_nonneg j (bounded_of_continuous_compact hF_cont)
          rw [mul_comm (oscAt j f)]
          exact mul_le_mul_of_nonneg_right hw_le hnn
        · have hosc0 : oscAt j f = 0 := by
            refine oscAt_eq_zero_of_indep j (bounded_of_continuous_compact hF_cont) fun U u => ?_
            refine hF_loc _ _ fun l hlA => ?_
            unfold extendBoxConfig
            by_cases hl : l ∈ Λ.boxLinks
            · simp only [hl, ↓reduceDIte]
              have hne : (⟨l, hl⟩ : Λ.boxLinks) ≠ j := fun heq => hjA (congrArg Subtype.val heq ▸ hlA)
              exact Function.update_of_ne hne u U
            · simp [hl]
          rw [hosc0, mul_zero, zero_mul]
      calc ∑ j : Λ.boxLinks, w j * oscAt j f
          ≤ ∑ j : Λ.boxLinks, oscAt j f * Real.exp (-m' * (d : ℝ)) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = totalBoxOsc Λ f * Real.exp (-m' * (d : ℝ)) := by
            rw [← Finset.sum_mul]; rfl
    exact hcontr.trans hsum_le
  have hosc_gB : ∀ u₁ u₂ : V_B → SUN N, |gB u₁ - gB u₂| ≤ totalBoxOsc Λ g := fun u₁ u₂ =>
    abs_sub_le_sum_oscAt (bounded_of_continuous_compact hG_cont) _ _
  have hcov := abs_weighted_cov_le_quarter_osc_mul_osc hpB_cont hpB_nn hpB_int
    hh_cont hgB_cont (by positivity) hOg hosc_h hosc_gB
  linarith

/-- Box reflection preserves total box oscillation seminorm. -/
lemma totalBoxOsc_boxReflect_le {N : ℕ} (Λ : SymmetricBox) {f : FiniteBoxConfig N Λ → ℝ}
    (hf : Continuous f) :
    totalBoxOsc Λ (fun U => f (boxReflect Λ U)) ≤ totalBoxOsc Λ f := by
  have hbdd := bounded_of_continuous_compact hf
  have hcoord : ∀ j : Λ.boxLinks,
      oscAt j (fun U => f (boxReflect Λ U)) ≤ oscAt (boxLinkReflect Λ j) f := by
    intro j
    refine oscAt_le j fun U u => ?_
    let u' : SUN N := if j.1.dir = 0 then u⁻¹ else u
    have hupd : boxReflect Λ (Function.update U j u) =
        Function.update (boxReflect Λ U) (boxLinkReflect Λ j) u' := by
      funext k
      by_cases hk : k = boxLinkReflect Λ j
      · subst hk
        have hinv : boxLinkReflect Λ (boxLinkReflect Λ j) = j := (boxLinkReflect Λ).symm_apply_apply j
        have hdir : (boxLinkReflect Λ j).1.dir = j.1.dir := reflectLink_dir j.1
        simp only [boxReflect, hinv, hdir, Function.update_self, u']
      · have hne : boxLinkReflect Λ k ≠ j := by
          intro h
          apply hk
          have h2 := congrArg (boxLinkReflect Λ) h
          have hinv : boxLinkReflect Λ (boxLinkReflect Λ k) = k :=
            Subtype.ext (reflectLink_reflectLink k.1)
          rw [hinv] at h2
          exact h2
        simp only [boxReflect, Function.update_of_ne hk, Function.update_of_ne hne]
    rw [hupd]
    exact abs_sub_update_le_oscAt (boxLinkReflect Λ j) hbdd (boxReflect Λ U) u'
  unfold totalBoxOsc
  calc ∑ j : Λ.boxLinks, oscAt j (fun U => f (boxReflect Λ U))
      ≤ ∑ j : Λ.boxLinks, oscAt (boxLinkReflect Λ j) f :=
        Finset.sum_le_sum fun j _ => hcoord j
    _ = ∑ k : Λ.boxLinks, oscAt k f :=
        Equiv.sum_comp (boxLinkReflect Λ) (fun k => oscAt k f)

lemma oscAt_shiftBox_eq_zero_of_not_mem {N : ℕ} (Λ : SymmetricBox) (n : ℕ)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f)
    (j : Λ.boxLinks) (hjnot : timeUnshiftLink n j.1 ∉ Λ.boxLinks) :
    oscAt j (fun U => f (shiftBox n U)) = 0 := by
  have hbdd_sh := bounded_of_continuous_compact (hf.comp (continuous_shiftBox N Λ n))
  refine oscAt_eq_zero_of_indep j hbdd_sh fun U u => ?_
  congr 1
  funext k
  unfold shiftBox extendBoxConfig
  by_cases hmem : (⟨timeShiftSite n k.1.site, k.1.dir⟩ : Link) ∈ Λ.boxLinks
  · simp only [hmem, ↓reduceDIte]
    have hne : (⟨⟨timeShiftSite n k.1.site, k.1.dir⟩, hmem⟩ : Λ.boxLinks) ≠ j := by
      intro heq
      have hlink : timeShiftLink n k.1 = j.1 := congrArg Subtype.val heq
      have hun : k.1 = timeUnshiftLink n j.1 := by
        rw [← hlink, timeUnshiftLink_timeShiftLink]
      exact hjnot (hun ▸ k.2)
    exact Function.update_of_ne hne u U
  · simp only [hmem, ↓reduceDIte]

lemma oscAt_shiftBox_le_of_mem {N : ℕ} (Λ : SymmetricBox) (n : ℕ)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f)
    (j : Λ.boxLinks) (hj : timeUnshiftLink n j.1 ∈ Λ.boxLinks) :
    oscAt j (fun U => f (shiftBox n U)) ≤ oscAt (⟨timeUnshiftLink n j.1, hj⟩ : Λ.boxLinks) f := by
  have hbdd := bounded_of_continuous_compact hf
  let k₀ : Λ.boxLinks := ⟨timeUnshiftLink n j.1, hj⟩
  refine oscAt_le j fun U u => ?_
  have hupd : shiftBox n (Function.update U j u) = Function.update (shiftBox n U) k₀ u := by
    funext k
    by_cases hk : k = k₀
    · subst hk
      have hsh : (⟨timeShiftSite n k₀.1.site, k₀.1.dir⟩ : Link) = j.1 :=
        timeShiftLink_timeUnshiftLink n j.1
      have hmem : (⟨timeShiftSite n k₀.1.site, k₀.1.dir⟩ : Link) ∈ Λ.boxLinks := hsh ▸ j.2
      simp only [shiftBox, extendBoxConfig, hmem, ↓reduceDIte, Function.update_self]
      have hsub : (⟨⟨timeShiftSite n k₀.1.site, k₀.1.dir⟩, hmem⟩ : Λ.boxLinks) = j :=
        Subtype.ext hsh
      rw [hsub, Function.update_self]
    · simp only [Function.update_of_ne hk, shiftBox, extendBoxConfig]
      by_cases hmem : (⟨timeShiftSite n k.1.site, k.1.dir⟩ : Link) ∈ Λ.boxLinks
      · simp only [hmem, ↓reduceDIte]
        have hne : (⟨⟨timeShiftSite n k.1.site, k.1.dir⟩, hmem⟩ : Λ.boxLinks) ≠ j := by
          intro heq
          apply hk
          apply Subtype.ext
          have hlink : timeShiftLink n k.1 = j.1 := congrArg Subtype.val heq
          calc k.1 = timeUnshiftLink n (timeShiftLink n k.1) :=
                (timeUnshiftLink_timeShiftLink n k.1).symm
            _ = timeUnshiftLink n j.1 := by rw [hlink]
        exact Function.update_of_ne hne u U
      · simp only [hmem, ↓reduceDIte]
  rw [hupd]
  exact abs_sub_update_le_oscAt k₀ hbdd (shiftBox n U) u

/-- Forward box time shift does not increase total box oscillation seminorm. -/
lemma totalBoxOsc_shiftBox_le {N : ℕ} (Λ : SymmetricBox) (n : ℕ) {f : FiniteBoxConfig N Λ → ℝ}
    (hf : Continuous f) :
    totalBoxOsc Λ (fun U => f (shiftBox n U)) ≤ totalBoxOsc Λ f := by
  have hbdd := bounded_of_continuous_compact hf
  let J : Finset Λ.boxLinks :=
    Finset.univ.filter (fun j : Λ.boxLinks => timeUnshiftLink n j.1 ∈ Λ.boxLinks)
  let K : Finset Λ.boxLinks :=
    Finset.univ.filter (fun k : Λ.boxLinks => timeShiftLink n k.1 ∈ Λ.boxLinks)
  unfold totalBoxOsc
  have hrestrict :
      ∑ j : Λ.boxLinks, oscAt j (fun U => f (shiftBox n U)) =
        ∑ j ∈ J, oscAt j (fun U => f (shiftBox n U)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_
    have hjnot : timeUnshiftLink n j.1 ∉ Λ.boxLinks := by
      intro hmem
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
    exact oscAt_shiftBox_eq_zero_of_not_mem Λ n hf j hjnot
  rw [hrestrict, ← Finset.sum_attach J (fun j => oscAt j (fun U => f (shiftBox n U)))]
  calc ∑ j ∈ J.attach, oscAt j.1 (fun U => f (shiftBox n U))
      ≤ ∑ j ∈ J.attach, oscAt (⟨timeUnshiftLink n j.1.1, (Finset.mem_filter.mp j.2).2⟩ : Λ.boxLinks) f :=
        Finset.sum_le_sum fun j _ => oscAt_shiftBox_le_of_mem Λ n hf j.1 (Finset.mem_filter.mp j.2).2
    _ = ∑ k ∈ K, oscAt k f := by
        refine Finset.sum_bij (fun j _ => ⟨timeUnshiftLink n j.1.1, (Finset.mem_filter.mp j.2).2⟩)
          ?_ ?_ ?_ ?_
        · intro j _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [timeShiftLink_timeUnshiftLink]
          exact j.1.2
        · intro j₁ _ j₂ _ heq
          apply Subtype.ext
          apply Subtype.ext
          have hv : timeUnshiftLink n j₁.1.1 = timeUnshiftLink n j₂.1.1 := congrArg Subtype.val heq
          calc j₁.1.1 = timeShiftLink n (timeUnshiftLink n j₁.1.1) :=
                (timeShiftLink_timeUnshiftLink n j₁.1.1).symm
            _ = timeShiftLink n (timeUnshiftLink n j₂.1.1) := by rw [hv]
            _ = j₂.1.1 := timeShiftLink_timeUnshiftLink n j₂.1.1
        · intro k hk
          have hksh : timeShiftLink n k.1 ∈ Λ.boxLinks := (Finset.mem_filter.mp hk).2
          have hjmem : (⟨timeShiftLink n k.1, hksh⟩ : Λ.boxLinks) ∈ J := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [timeUnshiftLink_timeShiftLink]
            exact k.2
          refine ⟨⟨⟨timeShiftLink n k.1, hksh⟩, hjmem⟩, Finset.mem_attach _ _, ?_⟩
          apply Subtype.ext
          exact timeUnshiftLink_timeShiftLink n k.1
        · intro j _
          rfl
    _ ≤ ∑ k : Λ.boxLinks, oscAt k f :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
          fun k _ _ => oscAt_nonneg k hbdd

/-- Single-shift sharp oscillation-seminorm OS decay for `sunHaarMeasure N`. -/
lemma wilsonOSConnectedTwoPoint_osc_decay_one {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    (Λ : SymmetricBox) (S : Finset Link) (F : GaugeConfig N → ℂ)
    (hF_loc : ∀ U V, (∀ l ∈ S, U l = V l) → F U = F V)
    (hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hPos : ∀ l ∈ S, 0 ≤ l.site 0) (n : ℕ) :
    |wilsonOSConnectedTwoPoint (sunHaarMeasure N) β Λ F (fun U => F (timeShiftConfig n U))| ≤
      (1 / 4 : ℝ) *
        (totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).re) ^ 2 +
         totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).im) ^ 2) *
        Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) := by
  let A : Finset Link := S.image reflectLink
  let B : Finset Link := S.image (timeShiftLink n)
  let F_ref : GaugeConfig N → ℂ := fun U => F (timeReflectConfig U)
  let F_sh : GaugeConfig N → ℂ := fun U => F (timeShiftConfig n U)
  have hsep : ∀ l₁ ∈ A, ∀ l₂ ∈ B, (n : ℤ) ≤ l₂.site 0 - l₁.site 0 := by
    intro l₁ hl₁ l₂ hl₂
    rcases Finset.mem_image.mp hl₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hl₂ with ⟨b, hb, rfl⟩
    have h1 : (reflectLink a).site 0 ≤ 0 := reflectLink_site_zero_nonpos (hPos a ha)
    have h2 : (timeShiftLink n b).site 0 = b.site 0 + (n : ℤ) := by
      simp [timeShiftLink, timeShiftSite]
    have hb0 : 0 ≤ b.site 0 := hPos b hb
    omega
  have hF_ref_cont : Continuous (fun U : FiniteBoxConfig N Λ => F_ref (extendBoxConfig U)) :=
    continuous_timeReflect_extendBoxConfig hF_cont
  have hF_sh_cont : Continuous (fun U : FiniteBoxConfig N Λ => F_sh (extendBoxConfig U)) :=
    continuous_timeShift_extendBoxConfig F S hF_loc hF_cont hPos n
  have hre_cont : Continuous (fun U : FiniteBoxConfig N Λ => (F (extendBoxConfig U)).re) :=
    Complex.continuous_re.comp hF_cont
  have him_cont : Continuous (fun U : FiniteBoxConfig N Λ => (F (extendBoxConfig U)).im) :=
    Complex.continuous_im.comp hF_cont
  have hrr := dobrushin_osc_clustering_real_4D hN hβ hβ_dob Λ A B
    (fun U => (F_ref U).re) (fun U => (F_sh U).re) n
    (fun U V h => congrArg Complex.re (timeReflect_local hF_loc U V h))
    (fun U V h => congrArg Complex.re (timeShift_local hF_loc n U V h))
    (Complex.continuous_re.comp hF_ref_cont) (Complex.continuous_re.comp hF_sh_cont) hsep
  have hii := dobrushin_osc_clustering_real_4D hN hβ hβ_dob Λ A B
    (fun U => (F_ref U).im) (fun U => (F_sh U).im) n
    (fun U V h => congrArg Complex.im (timeReflect_local hF_loc U V h))
    (fun U V h => congrArg Complex.im (timeShift_local hF_loc n U V h))
    (Complex.continuous_im.comp hF_ref_cont) (Complex.continuous_im.comp hF_sh_cont) hsep
  have href_re_eq : (fun U : FiniteBoxConfig N Λ => (F_ref (extendBoxConfig U)).re) =
      fun U => (F (extendBoxConfig (boxReflect Λ U))).re := by
    funext U; simp only [F_ref, extendBoxConfig_boxReflect]
  have href_im_eq : (fun U : FiniteBoxConfig N Λ => (F_ref (extendBoxConfig U)).im) =
      fun U => (F (extendBoxConfig (boxReflect Λ U))).im := by
    funext U; simp only [F_ref, extendBoxConfig_boxReflect]
  have hsh_re_eq : (fun U : FiniteBoxConfig N Λ => (F_sh (extendBoxConfig U)).re) =
      fun U => (F (extendBoxConfig (shiftBox n U))).re := by
    funext U
    exact congrArg Complex.re (hF_loc _ _ fun l hl =>
      timeShiftConfig_extendBoxConfig_eq_shiftBox n U (hPos l hl))
  have hsh_im_eq : (fun U : FiniteBoxConfig N Λ => (F_sh (extendBoxConfig U)).im) =
      fun U => (F (extendBoxConfig (shiftBox n U))).im := by
    funext U
    exact congrArg Complex.im (hF_loc _ _ fun l hl =>
      timeShiftConfig_extendBoxConfig_eq_shiftBox n U (hPos l hl))
  have hO_ref_re : totalBoxOsc Λ (fun U => (F_ref (extendBoxConfig U)).re) ≤
      totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).re) := by
    rw [href_re_eq]
    exact totalBoxOsc_boxReflect_le Λ (f := fun U => (F (extendBoxConfig U)).re) hre_cont
  have hO_ref_im : totalBoxOsc Λ (fun U => (F_ref (extendBoxConfig U)).im) ≤
      totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).im) := by
    rw [href_im_eq]
    exact totalBoxOsc_boxReflect_le Λ (f := fun U => (F (extendBoxConfig U)).im) him_cont
  have hO_sh_re : totalBoxOsc Λ (fun U => (F_sh (extendBoxConfig U)).re) ≤
      totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).re) := by
    rw [hsh_re_eq]
    exact totalBoxOsc_shiftBox_le Λ n (f := fun U => (F (extendBoxConfig U)).re) hre_cont
  have hO_sh_im : totalBoxOsc Λ (fun U => (F_sh (extendBoxConfig U)).im) ≤
      totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).im) := by
    rw [hsh_im_eq]
    exact totalBoxOsc_shiftBox_le Λ n (f := fun U => (F (extendBoxConfig U)).im) him_cont
  have hprod_re :
      totalBoxOsc Λ (fun U => (F_ref (extendBoxConfig U)).re) *
        totalBoxOsc Λ (fun U => (F_sh (extendBoxConfig U)).re) ≤
        totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).re) ^ 2 := by
    rw [sq]
    exact mul_le_mul hO_ref_re hO_sh_re
      (totalBoxOsc_nonneg Λ (Complex.continuous_re.comp hF_sh_cont))
      (totalBoxOsc_nonneg Λ hre_cont)
  have hprod_im :
      totalBoxOsc Λ (fun U => (F_ref (extendBoxConfig U)).im) *
        totalBoxOsc Λ (fun U => (F_sh (extendBoxConfig U)).im) ≤
        totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).im) ^ 2 := by
    rw [sq]
    exact mul_le_mul hO_ref_im hO_sh_im
      (totalBoxOsc_nonneg Λ (Complex.continuous_im.comp hF_sh_cont))
      (totalBoxOsc_nonneg Λ him_cont)
  have heq_os :
      wilsonOSConnectedTwoPoint (sunHaarMeasure N) β Λ F F_sh =
        (boxWilsonCovariance (sunHaarMeasure N) β Λ F_ref F_sh).re := rfl
  rw [heq_os, re_boxWilsonCovariance_split β Λ F_ref F_sh hF_ref_cont hF_sh_cont]
  have hexp_nn : 0 ≤ Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) := (Real.exp_pos _).le
  calc |(boxWilsonExpectationReal β Λ (fun U => (F_ref U).re * (F_sh U).re) -
          boxWilsonExpectationReal β Λ (fun U => (F_ref U).re) *
            boxWilsonExpectationReal β Λ (fun U => (F_sh U).re)) +
        (boxWilsonExpectationReal β Λ (fun U => (F_ref U).im * (F_sh U).im) -
          boxWilsonExpectationReal β Λ (fun U => (F_ref U).im) *
            boxWilsonExpectationReal β Λ (fun U => (F_sh U).im))|
      ≤ |boxWilsonExpectationReal β Λ (fun U => (F_ref U).re * (F_sh U).re) -
          boxWilsonExpectationReal β Λ (fun U => (F_ref U).re) *
            boxWilsonExpectationReal β Λ (fun U => (F_sh U).re)| +
        |boxWilsonExpectationReal β Λ (fun U => (F_ref U).im * (F_sh U).im) -
          boxWilsonExpectationReal β Λ (fun U => (F_ref U).im) *
            boxWilsonExpectationReal β Λ (fun U => (F_sh U).im)| := abs_add_le _ _
    _ ≤ (1 / 4 : ℝ) * totalBoxOsc Λ (fun U => (F_ref (extendBoxConfig U)).re) *
          totalBoxOsc Λ (fun U => (F_sh (extendBoxConfig U)).re) *
            Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) +
        (1 / 4 : ℝ) * totalBoxOsc Λ (fun U => (F_ref (extendBoxConfig U)).im) *
          totalBoxOsc Λ (fun U => (F_sh (extendBoxConfig U)).im) *
            Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) :=
        add_le_add hrr hii
    _ ≤ (1 / 4 : ℝ) *
          (totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).re) ^ 2 +
           totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).im) ^ 2) *
          Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) := by
        nlinarith

/-- **Sharp Oscillation-Seminorm OS Exponential Decay & Susceptibility (P18 Target 4(a))**:
    Valid for EVERY box-continuous positive-time local complex observable `F` without requiring
    an external global `L^∞` bound `M_F`, with full Dobrushin rate `m = log (1 / (18 * tanh β))`
    and sharp constant `1 / 4`. -/
theorem wilsonOSConnectedTwoPoint_osc_decay_and_susceptibility {N : ℕ} (hN : 2 ≤ N)
    [mSUN : MeasurableSpace (SUN N)] [hBorel : BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [hProb : IsProbabilityMeasure μHaar]
    [hLeft : μHaar.IsMulLeftInvariant]
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    (Λ : SymmetricBox) (S : Finset Link) (F : GaugeConfig N → ℂ)
    (hF_loc : ∀ U V, (∀ l ∈ S, U l = V l) → F U = F V)
    (hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hPos : ∀ l ∈ S, 0 ≤ l.site 0) :
    let m : ℝ := Real.log (1 / (18 * Real.tanh β))
    let C_osc : ℝ :=
      (1 / 4 : ℝ) *
        (totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).re) ^ 2 +
         totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).im) ^ 2)
    let S2 : ℕ → ℝ := fun n =>
      wilsonOSConnectedTwoPoint μHaar β Λ F (fun U => F (timeShiftConfig n U))
    (∀ n : ℕ, |S2 n| ≤ C_osc * Real.exp (-m * (n : ℝ))) ∧
    Summable (fun n : ℕ => |S2 n|) ∧
    (∀ K : ℕ, ∑ n ∈ Finset.range K, |S2 n| ≤ C_osc / (1 - 18 * Real.tanh β)) ∧
    (∑' n : ℕ, |S2 n|) ≤ C_osc / (1 - 18 * Real.tanh β) := by
  have hm : mSUN = SUNHaar.instMeasurableSpaceSUN N := hBorel.measurable_eq
  subst hm
  have hμ : μHaar = SUNHaar.sunHaarMeasure N := @SUNHaar.sunHaarMeasure_unique N μHaar hProb hLeft
  subst hμ
  intro m C_osc S2
  have hdecay : ∀ n : ℕ, |S2 n| ≤ C_osc * Real.exp (-m * (n : ℝ)) := fun n =>
    wilsonOSConnectedTwoPoint_osc_decay_one hN hβ hβ_dob Λ S F hF_loc hF_cont hPos n
  have hgeom : ∀ n : ℕ, |S2 n| ≤ C_osc * (18 * Real.tanh β) ^ n := fun n => by
    rw [← exp_neg_dobrushin_rate_mul hβ n]
    exact hdecay n
  have h18t_nn : 0 ≤ 18 * Real.tanh β := by linarith [tanh_pos_of_pos hβ]
  have hCosc_nn : 0 ≤ C_osc := by dsimp only [C_osc]; positivity
  obtain ⟨hs_abs, _, hK_abs, htsum_abs, _, _⟩ :=
    geometric_decay_susceptibility_and_moments hCosc_nn h18t_nn hβ_dob hgeom
  exact ⟨hdecay, hs_abs, hK_abs, htsum_abs⟩

/-! ## 4. Finite-Block Dobrushin–Shlosman `C_V` Stability & Openness in `β` (P18 Target 4(b)) -/

/-- All box plaquettes incident to at least one link in the finite block `B : Finset Λ.boxLinks`. -/
def blockPlaquettes (Λ : SymmetricBox) (B : Finset Λ.boxLinks) : Finset Plaquette :=
  Λ.boxPlaquettes.filter (fun p => ∃ l ∈ B, l.1 ∈ plaquetteBoundaryLinks p)

/-- Paste an interior block configuration `u_B` into a background configuration `U`. -/
def pasteBlock {N : ℕ} {Λ : SymmetricBox} (B : Finset Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) (u_B : {l : Λ.boxLinks // l ∈ B} → SUN N) :
    FiniteBoxConfig N Λ :=
  fun l => if hl : l ∈ B then u_B ⟨l, hl⟩ else U l

/-- Local block Wilson Boltzmann weight at coupling `β`. -/
def blockWilsonWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) (u_B : {l : Λ.boxLinks // l ∈ B} → SUN N) : ℝ :=
  plaqSetWeight β Λ (blockPlaquettes Λ B) (pasteBlock B U u_B)

/-- Local block Wilson partition function `Z_B(β; U)`. -/
def blockWilsonZ {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  ∫ u_B : {l : Λ.boxLinks // l ∈ B} → SUN N,
    blockWilsonWeight β Λ B U u_B
    ∂(Measure.pi (fun _ : {l : Λ.boxLinks // l ∈ B} => sunHaarMeasure N))

/-- Exact finite-block Wilson Gibbs conditional expectation operator `P_{B, β} g`. -/
def wilsonBlockCond (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (g : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  (blockWilsonZ β Λ B U)⁻¹ *
    ∫ u_B : {l : Λ.boxLinks // l ∈ B} → SUN N,
      blockWilsonWeight β Λ B U u_B * g (pasteBlock B U u_B)
      ∂(Measure.pi (fun _ : {l : Λ.boxLinks // l ∈ B} => sunHaarMeasure N))

lemma continuous_pasteBlock_pair {N : ℕ} (Λ : SymmetricBox) (B : Finset Λ.boxLinks) :
    Continuous (fun p : FiniteBoxConfig N Λ × ({l : Λ.boxLinks // l ∈ B} → SUN N) =>
      pasteBlock B p.1 p.2) := by
  refine continuous_pi fun l => ?_
  unfold pasteBlock
  by_cases hl : l ∈ B
  · simp only [hl, ↓reduceDIte]
    exact (continuous_apply (⟨l, hl⟩ : {l : Λ.boxLinks // l ∈ B})).comp continuous_snd
  · simp only [hl, ↓reduceDIte]
    exact (continuous_apply l).comp continuous_fst

lemma continuous_pasteBlock_snd {N : ℕ} (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) :
    Continuous (fun u_B : {l : Λ.boxLinks // l ∈ B} → SUN N => pasteBlock B U u_B) :=
  (continuous_pasteBlock_pair Λ B).comp (continuous_const.prodMk continuous_id)

lemma continuous_blockWilsonWeight_pair {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks) :
    Continuous (fun p : FiniteBoxConfig N Λ × ({l : Λ.boxLinks // l ∈ B} → SUN N) =>
      blockWilsonWeight β Λ B p.1 p.2) :=
  (continuous_plaqSetWeight β Λ (blockPlaquettes Λ B)).comp (continuous_pasteBlock_pair Λ B)

lemma continuous_blockWilsonWeight_snd {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) :
    Continuous (fun u_B : {l : Λ.boxLinks // l ∈ B} → SUN N => blockWilsonWeight β Λ B U u_B) :=
  (continuous_plaqSetWeight β Λ (blockPlaquettes Λ B)).comp (continuous_pasteBlock_snd Λ B U)

lemma blockWilsonWeight_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) (u_B : {l : Λ.boxLinks // l ∈ B} → SUN N) :
    0 < blockWilsonWeight β Λ B U u_B :=
  plaqSetWeight_pos _ _ _ _

lemma blockWilsonZ_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (U : FiniteBoxConfig N Λ) : 0 < blockWilsonZ β Λ B U := by
  let μB := Measure.pi (fun _ : {l : Λ.boxLinks // l ∈ B} => sunHaarMeasure N)
  have hcont := continuous_blockWilsonWeight_snd β Λ B U
  obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : ∫ _u_B, blockWilsonWeight β Λ B U u₀ ∂μB ≤ blockWilsonZ β Λ B U :=
    integral_mono (integrable_const _) (integrable_of_cont hcont) fun u_B => hmin (Set.mem_univ u_B)
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (blockWilsonWeight_pos β Λ B U u₀) hle

lemma continuous_blockWilsonZ {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks) :
    Continuous (blockWilsonZ (N := N) β Λ B) :=
  continuous_integral_compact_param
    (Measure.pi (fun _ : {l : Λ.boxLinks // l ∈ B} => sunHaarMeasure N))
    (continuous_blockWilsonWeight_pair β Λ B)

lemma continuous_wilsonBlockCond (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    {g : FiniteBoxConfig N Λ → ℝ} (hg : Continuous g) :
    Continuous (wilsonBlockCond N β Λ B g) := by
  let μB := Measure.pi (fun _ : {l : Λ.boxLinks // l ∈ B} => sunHaarMeasure N)
  unfold wilsonBlockCond
  have hinv : Continuous (fun U : FiniteBoxConfig N Λ => (blockWilsonZ β Λ B U)⁻¹) :=
    (continuous_blockWilsonZ β Λ B).inv₀ fun U => (blockWilsonZ_pos β Λ B U).ne'
  have hnum : Continuous (fun U : FiniteBoxConfig N Λ =>
      ∫ u_B, blockWilsonWeight β Λ B U u_B * g (pasteBlock B U u_B) ∂μB) :=
    continuous_integral_compact_param μB
      ((continuous_blockWilsonWeight_pair β Λ B).mul (hg.comp (continuous_pasteBlock_pair Λ B)))
  exact hinv.mul hnum

lemma pasteBlock_congr_outside {N : ℕ} {Λ : SymmetricBox} (B : Finset Λ.boxLinks)
    {U U' : FiniteBoxConfig N Λ} (h : ∀ l : Λ.boxLinks, l ∉ B → U l = U' l)
    (u_B : {l : Λ.boxLinks // l ∈ B} → SUN N) :
    pasteBlock B U u_B = pasteBlock B U' u_B := by
  funext l
  unfold pasteBlock
  by_cases hl : l ∈ B
  · simp [hl]
  · simp [hl, h l hl]

/-- `wilsonBlockCond N β Λ B g` is independent of every interior coordinate `l ∈ B`. -/
lemma oscAt_wilsonBlockCond_of_mem (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    {g : FiniteBoxConfig N Λ → ℝ} (hg : Continuous g) {l : Λ.boxLinks} (hl : l ∈ B) :
    oscAt l (wilsonBlockCond N β Λ B g) = 0 := by
  refine oscAt_eq_zero_of_indep l
    (bounded_of_continuous_compact (continuous_wilsonBlockCond N β Λ B hg)) fun U u => ?_
  have hpaste : ∀ u_B, pasteBlock B (Function.update U l u) u_B = pasteBlock B U u_B :=
    pasteBlock_congr_outside B fun k hk =>
      Function.update_of_ne (fun (h : k = l) => hk (h ▸ hl)) u U
  unfold wilsonBlockCond blockWilsonZ blockWilsonWeight
  simp_rw [hpaste]

/-- Box plaquettes disjoint from all links in `B`. -/
def blockOutPlaquettes (Λ : SymmetricBox) (B : Finset Λ.boxLinks) : Finset Plaquette :=
  Λ.boxPlaquettes.filter (fun p => ¬ ∃ l ∈ B, l.1 ∈ plaquetteBoundaryLinks p)

lemma boxWilsonWeight_split_block {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (u_B : {l : Λ.boxLinks // l ∈ B} → SUN N) (u_O : {l : Λ.boxLinks // l ∉ B} → SUN N) :
    let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l ∈ B)
    boxWilsonWeight β Λ (eB.symm (u_B, u_O)) =
      plaqSetWeight β Λ (blockOutPlaquettes Λ B) (eB.symm (fun _ => 1, u_O)) *
        blockWilsonWeight β Λ B (eB.symm (fun _ => 1, u_O)) u_B := by
  intro eB
  have hpaste_eq : pasteBlock B (eB.symm (fun _ => 1, u_O)) u_B = eB.symm (u_B, u_O) := by
    funext l
    by_cases hl : l ∈ B <;> simp [pasteBlock, eB, splitPredEquiv, hl]
  unfold blockWilsonWeight boxWilsonWeight plaqSetWeight wilsonAction
  rw [hpaste_eq, ← Real.exp_add]
  apply congrArg Real.exp
  have hsum :
      ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig (eB.symm (u_B, u_O))) p =
        (∑ p ∈ blockPlaquettes Λ B,
          wilsonPlaquetteDensity (extendBoxConfig (eB.symm (u_B, u_O))) p) +
        (∑ p ∈ blockOutPlaquettes Λ B,
          wilsonPlaquetteDensity (extendBoxConfig (eB.symm (u_B, u_O))) p) :=
    (Finset.sum_filter_add_sum_filter_not Λ.boxPlaquettes
      (fun p => ∃ l ∈ B, l.1 ∈ plaquetteBoundaryLinks p) _).symm
  have hout :
      ∑ p ∈ blockOutPlaquettes Λ B, wilsonPlaquetteDensity (extendBoxConfig (eB.symm (u_B, u_O))) p =
        ∑ p ∈ blockOutPlaquettes Λ B,
          wilsonPlaquetteDensity (extendBoxConfig (eB.symm (fun _ => 1, u_O))) p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hnot : ¬ ∃ l ∈ B, l.1 ∈ plaquetteBoundaryLinks p := (Finset.mem_filter.mp hp).2
    refine wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
    unfold extendBoxConfig
    by_cases hlb : l ∈ Λ.boxLinks
    · have hlB : (⟨l, hlb⟩ : Λ.boxLinks) ∉ B := fun hmem => hnot ⟨⟨l, hlb⟩, hmem, hl⟩
      simp [eB, splitPredEquiv, hlb, hlB]
    · simp [hlb]
  rw [hsum, hout]
  ring

lemma wilsonBlockCond_indep_block (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (g : FiniteBoxConfig N Λ → ℝ)
    (u_B : {l : Λ.boxLinks // l ∈ B} → SUN N) (u_O : {l : Λ.boxLinks // l ∉ B} → SUN N) :
    let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l ∈ B)
    wilsonBlockCond N β Λ B g (eB.symm (u_B, u_O)) =
      wilsonBlockCond N β Λ B g (eB.symm (fun _ => 1, u_O)) := by
  intro eB
  have hpaste : ∀ v_B, pasteBlock B (eB.symm (u_B, u_O)) v_B =
      pasteBlock B (eB.symm (fun _ => 1, u_O)) v_B :=
    pasteBlock_congr_outside B fun l hl => by simp [eB, splitPredEquiv, hl]
  unfold wilsonBlockCond blockWilsonZ blockWilsonWeight
  simp_rw [hpaste]

lemma integral_block_inner_eq (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (g : FiniteBoxConfig N Λ → ℝ) (u_O : {l : Λ.boxLinks // l ∉ B} → SUN N) :
    let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l ∈ B)
    let μB := Measure.pi (fun _ : {l : Λ.boxLinks // l ∈ B} => sunHaarMeasure N)
    ∫ u_B, boxWilsonWeight β Λ (eB.symm (u_B, u_O)) *
        wilsonBlockCond N β Λ B g (eB.symm (u_B, u_O)) ∂μB =
      ∫ u_B, boxWilsonWeight β Λ (eB.symm (u_B, u_O)) * g (eB.symm (u_B, u_O)) ∂μB := by
  intro eB μB
  set U₀ : FiniteBoxConfig N Λ := eB.symm (fun _ => 1, u_O)
  set W_out : ℝ := plaqSetWeight β Λ (blockOutPlaquettes Λ B) U₀
  have h1 : ∀ u_B : {l : Λ.boxLinks // l ∈ B} → SUN N,
      boxWilsonWeight β Λ (eB.symm (u_B, u_O)) * wilsonBlockCond N β Λ B g (eB.symm (u_B, u_O)) =
        (W_out * wilsonBlockCond N β Λ B g U₀) * blockWilsonWeight β Λ B U₀ u_B := by
    intro u_B
    rw [boxWilsonWeight_split_block β Λ B u_B u_O, wilsonBlockCond_indep_block N β Λ B g u_B u_O]
    ring
  have h2 : ∀ u_B : {l : Λ.boxLinks // l ∈ B} → SUN N,
      boxWilsonWeight β Λ (eB.symm (u_B, u_O)) * g (eB.symm (u_B, u_O)) =
        W_out * (blockWilsonWeight β Λ B U₀ u_B * g (pasteBlock B U₀ u_B)) := by
    intro u_B
    have hpaste_eq : pasteBlock B U₀ u_B = eB.symm (u_B, u_O) := by
      funext l
      by_cases hl : l ∈ B <;> simp [pasteBlock, U₀, eB, splitPredEquiv, hl]
    rw [boxWilsonWeight_split_block β Λ B u_B u_O, hpaste_eq]
    ring
  simp_rw [h1, h2]
  rw [integral_const_mul, integral_const_mul]
  change (W_out * wilsonBlockCond N β Λ B g U₀) * blockWilsonZ β Λ B U₀ = _
  unfold wilsonBlockCond
  have hZne : blockWilsonZ β Λ B U₀ ≠ 0 := (blockWilsonZ_pos β Λ B U₀).ne'
  dsimp only [μB]
  field_simp [hZne]

/-- Exact DLR invariance of `wilsonBlockCond N β Λ B` under the finite-box Wilson Gibbs measure. -/
theorem integral_boxWilsonWeight_mul_wilsonBlockCond (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (B : Finset Λ.boxLinks) {g : FiniteBoxConfig N Λ → ℝ} (hg : Continuous g) :
    ∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U * wilsonBlockCond N β Λ B g U
        ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) =
      ∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U * g U
        ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) := by
  let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l ∈ B)
  let V_B := {l : Λ.boxLinks // l ∈ B}
  let V_O := {l : Λ.boxLinks // l ∉ B}
  let μB := Measure.pi (fun _ : V_B => sunHaarMeasure N)
  let μO := Measure.pi (fun _ : V_O => sunHaarMeasure N)
  have hμB_eq :
      @Measure.pi {l : Λ.boxLinks // l ∈ B} (fun _ => SUN N)
        (Subtype.fintype (fun l : Λ.boxLinks => l ∈ B)) (fun _ => inferInstance)
        (fun _ => sunHaarMeasure N) = μB :=
    congrArg
      (fun (inst : Fintype {l : Λ.boxLinks // l ∈ B}) =>
        @Measure.pi {l : Λ.boxLinks // l ∈ B} (fun _ => SUN N) inst (fun _ => inferInstance)
          (fun _ => sunHaarMeasure N))
      (Subsingleton.elim _ _)
  have hmp : MeasurePreserving eB.symm (μB.prod μO)
      (Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) := by
    rw [← hμB_eq]
    exact measurePreserving_splitPredEquiv_symm (sunHaarMeasure N) (fun l : Λ.boxLinks => l ∈ B)
  have hint_lhs : Integrable
      (fun z : (V_B → SUN N) × (V_O → SUN N) =>
        boxWilsonWeight β Λ (eB.symm z) * wilsonBlockCond N β Λ B g (eB.symm z))
      (μB.prod μO) :=
    integrable_of_cont
      (((LatticeOSTransfer.continuous_boxWilsonWeight β Λ).mul
        (continuous_wilsonBlockCond N β Λ B hg)).comp continuous_splitPredEquiv_symm)
  have hint_rhs : Integrable
      (fun z : (V_B → SUN N) × (V_O → SUN N) =>
        boxWilsonWeight β Λ (eB.symm z) * g (eB.symm z))
      (μB.prod μO) :=
    integrable_of_cont
      (((LatticeOSTransfer.continuous_boxWilsonWeight β Λ).mul hg).comp continuous_splitPredEquiv_symm)
  rw [← hmp.integral_comp' (fun U => boxWilsonWeight β Λ U * wilsonBlockCond N β Λ B g U),
      ← hmp.integral_comp' (fun U => boxWilsonWeight β Λ U * g U),
      integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u_O =>
    integral_block_inner_eq N β Λ B g u_O)

/-- Coordinate telescoping restricted to a finite subset `s` on which two configurations differ. -/
lemma abs_sub_le_sum_oscAt_of_agree_outside {V : Type*} [DecidableEq V] {S : Type*} [Nonempty S]
    {f : (V → S) → ℝ} (hbdd : ∃ M : ℝ, ∀ U, |f U| ≤ M)
    (s : Finset V) {W W' : V → S} (hagree : ∀ k, k ∉ s → W k = W' k) :
    |f W - f W'| ≤ ∑ i ∈ s, oscAt i f := by
  induction s using Finset.induction_on generalizing W with
  | empty =>
    have heq : W = W' := funext fun k => hagree k (Finset.notMem_empty k)
    rw [heq, sub_self, abs_zero, Finset.sum_empty]
  | insert a s' ha ih =>
    let W₁ := Function.update W a (W' a)
    have hW₁ : ∀ k, k ∉ s' → W₁ k = W' k := by
      intro k hk
      by_cases hka : k = a
      · subst hka; simp [W₁]
      · simp only [W₁, Function.update_of_ne hka]
        exact hagree k (by simp [hka, hk])
    have h1 : |f W - f W₁| ≤ oscAt a f := abs_sub_update_le_oscAt a hbdd W (W' a)
    have h2 : |f W₁ - f W'| ≤ ∑ i ∈ s', oscAt i f := ih hW₁
    rw [Finset.sum_insert ha]
    calc |f W - f W'| = |(f W - f W₁) + (f W₁ - f W')| := by ring_nf
      _ ≤ |f W - f W₁| + |f W₁ - f W'| := abs_add_le _ _
      _ ≤ oscAt a f + ∑ i ∈ s', oscAt i f := add_le_add h1 h2

/-- **Quantitative Finite-Block `C_V` Stability Bound in `β` (P18 Target 4(b))**:
    Changing `β₀ ↦ β` perturbs `wilsonBlockCond N β Λ B g U` by at most
    `Real.tanh (|β - β₀| * |blockPlaquettes Λ B|) * ∑ l ∈ B, oscAt l g`. -/
theorem wilsonBlockCond_beta_stability_tanh {N : ℕ} (hN : 2 ≤ N)
    (Λ : SymmetricBox) (B : Finset Λ.boxLinks) (β β₀ : ℝ)
    {g : FiniteBoxConfig N Λ → ℝ} (hg : Continuous g) (U : FiniteBoxConfig N Λ) :
    |wilsonBlockCond N β Λ B g U - wilsonBlockCond N β₀ Λ B g U| ≤
      Real.tanh (|β - β₀| * ((blockPlaquettes Λ B).card : ℝ)) * (∑ l ∈ B, oscAt l g) := by
  let μB := Measure.pi (fun _ : {l : Λ.boxLinks // l ∈ B} => sunHaarMeasure N)
  let w₁ : ({l : Λ.boxLinks // l ∈ B} → SUN N) → ℝ := fun u_B => blockWilsonWeight β₀ Λ B U u_B
  let w₂ : ({l : Λ.boxLinks // l ∈ B} → SUN N) → ℝ := fun u_B => blockWilsonWeight β Λ B U u_B
  let h : ({l : Λ.boxLinks // l ∈ B} → SUN N) → ℝ := fun u_B => g (pasteBlock B U u_B)
  have hbdd := bounded_of_continuous_compact hg
  have hH_nn : 0 ≤ ∑ l ∈ B, oscAt l g := Finset.sum_nonneg fun l _ => oscAt_nonneg l hbdd
  have hosc_h : ∀ u₁ u₂ : {l : Λ.boxLinks // l ∈ B} → SUN N, |h u₁ - h u₂| ≤ ∑ l ∈ B, oscAt l g :=
    fun u₁ u₂ => abs_sub_le_sum_oscAt_of_agree_outside hbdd B fun k hk => by
      simp [pasteBlock, hk]
  have hratio : ∀ u_B : {l : Λ.boxLinks // l ∈ B} → SUN N,
      Real.exp (-2 * (|β - β₀| * ((blockPlaquettes Λ B).card : ℝ))) ≤ w₂ u_B / w₁ u_B ∧
      w₂ u_B / w₁ u_B ≤ Real.exp (2 * (|β - β₀| * ((blockPlaquettes Λ B).card : ℝ))) := by
    intro u_B
    set S_B : ℝ := ∑ p ∈ blockPlaquettes Λ B,
      wilsonPlaquetteDensity (extendBoxConfig (pasteBlock B U u_B)) p
    have hdiv : w₂ u_B / w₁ u_B = Real.exp (-(β - β₀) * S_B) := by
      dsimp only [w₁, w₂, blockWilsonWeight, plaqSetWeight, wilsonAction, S_B]
      rw [← Real.exp_sub]
      apply congrArg Real.exp
      ring
    have hSB_nn : 0 ≤ S_B := Finset.sum_nonneg fun p _ =>
      (singlePlaquetteDensity_bounds (by omega : 1 ≤ N) _).1
    have hSB_le : S_B ≤ 2 * ((blockPlaquettes Λ B).card : ℝ) := by
      calc S_B ≤ ∑ _p ∈ blockPlaquettes Λ B, (2 : ℝ) :=
            Finset.sum_le_sum fun p _ => (singlePlaquetteDensity_bounds (by omega : 1 ≤ N) _).2
        _ = 2 * ((blockPlaquettes Λ B).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have habs_diff := abs_le.mp (le_refl |β - β₀|)
    rw [hdiv]
    constructor <;> refine Real.exp_le_exp.mpr ?_
    · nlinarith [abs_nonneg (β - β₀)]
    · nlinarith [abs_nonneg (β - β₀)]
  have hh_cont : Continuous h := hg.comp (continuous_pasteBlock_snd Λ B U)
  have hres := abs_tilted_expectation_diff_le_tanh (ν := μB)
    (continuous_blockWilsonWeight_snd β₀ Λ B U)
    (continuous_blockWilsonWeight_snd β Λ B U)
    hh_cont
    (blockWilsonWeight_pos β₀ Λ B U)
    (blockWilsonWeight_pos β Λ B U)
    (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    hH_nn hratio hosc_h
  rw [abs_sub_comm]
  simpa only [wilsonBlockCond, blockWilsonZ, w₁, w₂, h, μB] using hres

/-- **Openness in `β` of Finite-Block Dobrushin–Shlosman `C_V` Certificates (P18 Target 4(b))**. -/
theorem wilsonBlockCond_beta_openness {N : ℕ} (hN : 2 ≤ N)
    (Λ : SymmetricBox) (B : Finset Λ.boxLinks) (β₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ β : ℝ, |β - β₀| < δ →
        ∀ (g : FiniteBoxConfig N Λ → ℝ), Continuous g →
          ∀ U : FiniteBoxConfig N Λ,
            |wilsonBlockCond N β Λ B g U - wilsonBlockCond N β₀ Λ B g U| ≤
              ε * (∑ l ∈ B, oscAt l g) := by
  set M : ℝ := ((blockPlaquettes Λ B).card : ℝ) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun β hβ g hg U => ?_⟩
  have hstab := wilsonBlockCond_beta_stability_tanh hN Λ B β β₀ hg U
  have harg_nn : 0 ≤ |β - β₀| * ((blockPlaquettes Λ B).card : ℝ) :=
    mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have htanh_le : Real.tanh (|β - β₀| * ((blockPlaquettes Λ B).card : ℝ)) ≤ ε := by
    have h1 := tanh_le_self harg_nn
    have h2 : |β - β₀| * ((blockPlaquettes Λ B).card : ℝ) ≤ |β - β₀| * M := by
      dsimp only [M]
      nlinarith [abs_nonneg (β - β₀)]
    have h3 : |β - β₀| * M < ε := (lt_div_iff₀ hM_pos).mp hβ
    linarith
  have hosc_nn : 0 ≤ ∑ l ∈ B, oscAt l g :=
    Finset.sum_nonneg fun l _ => oscAt_nonneg l (bounded_of_continuous_compact hg)
  exact hstab.trans (mul_le_mul_of_nonneg_right htanh_le hosc_nn)

/-! ## 5. Strict Non-Vacuity Witness: Gauge-Invariant Spatial Plaquette Glueball -/

/-- Canonical spatial plaquette `p₀ = ⟨0, 1, 2⟩` lying in the Euclidean reflection plane `x₀ = 0`. -/
def originSpatialPlaquette : Plaquette :=
  ⟨fun _ => 0, 1, 2, by decide⟩

/-- Gauge-invariant positive-time spatial plaquette trace glueball observable `F_p(U) = Tr(U_{p₀})`. -/
def originPlaquetteTrace (N : ℕ) (U : GaugeConfig N) : ℂ :=
  Matrix.trace (plaquetteHolonomy U originSpatialPlaquette).1

lemma originPlaquetteTrace_gaugeInv (N : ℕ) (g : GaugeTransform N) (U : GaugeConfig N) :
    originPlaquetteTrace N (gaugeAct g U) = originPlaquetteTrace N U :=
  trace_plaquetteHolonomy_gaugeAct g U originSpatialPlaquette

lemma originPlaquetteTrace_local (N : ℕ) :
    ∀ U V : GaugeConfig N,
      (∀ l ∈ plaquetteBoundaryLinks originSpatialPlaquette, U l = V l) →
        originPlaquetteTrace N U = originPlaquetteTrace N V := by
  intro U V hUV
  unfold originPlaquetteTrace plaquetteHolonomy
  have h1 : U ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir1⟩ =
      V ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir1⟩ :=
    hUV _ (by simp [plaquetteBoundaryLinks])
  have h2 : U ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1,
        originSpatialPlaquette.dir2⟩ =
      V ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1,
        originSpatialPlaquette.dir2⟩ :=
    hUV _ (by simp [plaquetteBoundaryLinks])
  have h3 : U ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2,
        originSpatialPlaquette.dir1⟩ =
      V ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2,
        originSpatialPlaquette.dir1⟩ :=
    hUV _ (by simp [plaquetteBoundaryLinks])
  have h4 : U ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir2⟩ =
      V ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir2⟩ :=
    hUV _ (by simp [plaquetteBoundaryLinks])
  rw [h1, h2, h3, h4]

lemma originPlaquetteTrace_posTime :
    ∀ l ∈ plaquetteBoundaryLinks originSpatialPlaquette, 0 ≤ l.site 0 := by
  intro l hl
  unfold plaquetteBoundaryLinks originSpatialPlaquette at hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> simp [shiftSite, unitStep]

lemma originPlaquetteTrace_continuous (N : ℕ) (Λ : SymmetricBox) :
    Continuous (fun U : FiniteBoxConfig N Λ => originPlaquetteTrace N (extendBoxConfig U)) := by
  unfold originPlaquetteTrace plaquetteHolonomy
  refine (CharacterExpansion.continuous_trace_sun N).comp ?_
  exact (((LatticeOSTransfer.continuous_extendBoxConfig_apply _).mul
    (LatticeOSTransfer.continuous_extendBoxConfig_apply _)).mul
    (LatticeOSTransfer.continuous_extendBoxConfig_apply _).inv).mul
    (LatticeOSTransfer.continuous_extendBoxConfig_apply _).inv

lemma originPlaquetteTrace_timeReflect (N : ℕ) (U : GaugeConfig N) :
    originPlaquetteTrace N (timeReflectConfig U) = originPlaquetteTrace N U := by
  refine originPlaquetteTrace_local N _ _ fun l hl => ?_
  unfold plaquetteBoundaryLinks originSpatialPlaquette at hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · have htr : timeReflectSite (fun _ : Fin 4 => (0 : ℤ)) = (fun _ : Fin 4 => (0 : ℤ)) := by
      funext μ; unfold timeReflectSite; split_ifs <;> simp
    simp [timeReflectConfig, htr]
  · have htr : timeReflectSite (shiftSite (fun _ : Fin 4 => (0 : ℤ)) 1) =
        shiftSite (fun _ : Fin 4 => (0 : ℤ)) 1 := by
      funext μ; fin_cases μ <;> simp [timeReflectSite, shiftSite, unitStep]
    simp [timeReflectConfig, htr]
  · have htr : timeReflectSite (shiftSite (fun _ : Fin 4 => (0 : ℤ)) 2) =
        shiftSite (fun _ : Fin 4 => (0 : ℤ)) 2 := by
      funext μ; fin_cases μ <;> simp [timeReflectSite, shiftSite, unitStep]
    simp [timeReflectConfig, htr]
  · have htr : timeReflectSite (fun _ : Fin 4 => (0 : ℤ)) = (fun _ : Fin 4 => (0 : ℤ)) := by
      funext μ; unfold timeReflectSite; split_ifs <;> simp
    simp [timeReflectConfig, htr]

lemma originLink_mem_boxLinks (Λ : SymmetricBox) :
    (⟨fun _ => 0, 1⟩ : Link) ∈ Λ.boxLinks := by
  have hLs : 1 ≤ Λ.Ls := Λ.hLs
  rw [DobrushinUniqueness.mem_boxLinks_iff]
  constructor
  · rw [DobrushinUniqueness.mem_boxSites_iff]
    intro ν
    dsimp only
    unfold boxBound
    split_ifs <;> omega
  · rw [DobrushinUniqueness.mem_boxSites_iff]
    intro ν
    dsimp only
    unfold boxBound shiftSite unitStep
    fin_cases ν <;> simp
    omega

/-- Exact single-Haar-link `L²`-variance lower bound: for any `V ∈ SU(N)` and any `c ∈ ℂ`,
    `1 ≤ ∫ u : SU(N), ‖Tr(u * V) - c‖² dμ_Haar(u)` (`N ≥ 2`). -/
lemma one_le_integral_norm_sq_trace_mul_sub {N : ℕ} (hN : 2 ≤ N) (V : SUN N) (c : ℂ) :
    1 ≤ ∫ u : SUN N, ‖Matrix.trace (u * V).1 - c‖ ^ 2 ∂(sunHaarMeasure N) := by
  have hcomp := (MeasureTheory.measurePreserving_mul_right (sunHaarMeasure N) V).integral_comp
    (sunMulRightEquiv N V).measurableEmbedding
    (fun u : SUN N => ‖Matrix.trace u.1 - c‖ ^ 2)
  change 1 ≤ ∫ u : SUN N, ‖Matrix.trace (u * V).1 - c‖ ^ 2 ∂(sunHaarMeasure N)
  rw [hcomp]
  have hexpand : (fun u : SUN N => ‖Matrix.trace u.1 - c‖ ^ 2) =
      fun u : SUN N =>
        (Matrix.trace u.1 * star (Matrix.trace u.1)).re -
          2 * (star c * Matrix.trace u.1).re + ‖c‖ ^ 2 := by
    funext u
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hexpand]
  have h1_cont : Continuous (fun u : SUN N => (Matrix.trace u.1 * star (Matrix.trace u.1)).re) :=
    Complex.continuous_re.comp ((continuous_trace_sun N).mul (continuous_star.comp (continuous_trace_sun N)))
  have h2_cont : Continuous (fun u : SUN N => 2 * (star c * Matrix.trace u.1).re) :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul (continuous_trace_sun N)))
  have h1_int : Integrable (fun u : SUN N => (Matrix.trace u.1 * star (Matrix.trace u.1)).re)
      (sunHaarMeasure N) := integrable_of_cont h1_cont
  have h2_int : Integrable (fun u : SUN N => 2 * (star c * Matrix.trace u.1).re)
      (sunHaarMeasure N) := integrable_of_cont h2_cont
  have h12_int : Integrable (fun u : SUN N =>
      (Matrix.trace u.1 * star (Matrix.trace u.1)).re - 2 * (star c * Matrix.trace u.1).re)
      (sunHaarMeasure N) := h1_int.sub h2_int
  rw [integral_add h12_int (integrable_const _), integral_sub h1_int h2_int,
      integral_const_mul]
  have hint1 :
      ∫ u : SUN N, (Matrix.trace u.1 * star (Matrix.trace u.1)).re ∂(sunHaarMeasure N) = 1 := by
    have hre := Complex.reCLM.integral_comp_comm
      (integrable_of_cont_complex (ν := sunHaarMeasure N)
        (f := fun u : SUN N => Matrix.trace u.1 * star (Matrix.trace u.1))
        ((continuous_trace_sun N).mul (continuous_star.comp (continuous_trace_sun N))))
    change ∫ u : SUN N, Complex.reCLM (Matrix.trace u.1 * star (Matrix.trace u.1)) ∂(sunHaarMeasure N) = 1
    rw [hre, integral_trace_mul_star_sun_eq_one hN]
    rfl
  have hint2 :
      ∫ u : SUN N, (star c * Matrix.trace u.1).re ∂(sunHaarMeasure N) = 0 := by
    have hre := Complex.reCLM.integral_comp_comm
      (integrable_of_cont_complex (ν := sunHaarMeasure N)
        (f := fun u : SUN N => star c * Matrix.trace u.1)
        (continuous_const.mul (continuous_trace_sun N)))
    change ∫ u : SUN N, Complex.reCLM (star c * Matrix.trace u.1) ∂(sunHaarMeasure N) = 0
    rw [hre, integral_const_mul, integral_trace_sun_eq_zero hN, mul_zero]
    rfl
  rw [hint1, hint2, integral_const]
  simp only [probReal_univ, one_smul, mul_zero, sub_zero]
  linarith [sq_nonneg ‖c‖]

/-- **Uniform Strict Positivity Lower Bound on `S₂ᶜ_{Λ, β}(Tr U_{p₀}, Tr U_{p₀})`**:
    For every `N ≥ 2`, `β ≥ 0`, `Λ : SymmetricBox`, and any Borel left-invariant Haar probability
    measure `μHaar`, `Real.exp (-12 * β) ≤ wilsonOSConnectedTwoPoint μHaar β Λ F_p F_p`. -/
theorem originPlaquetteTrace_os_variance_lower_bound {N : ℕ} (hN : 2 ≤ N)
    [mSUN : MeasurableSpace (SUN N)] [hBorel : BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [hProb : IsProbabilityMeasure μHaar]
    [hLeft : μHaar.IsMulLeftInvariant]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) :
    Real.exp (-12 * β) ≤
      wilsonOSConnectedTwoPoint μHaar β Λ (originPlaquetteTrace N) (originPlaquetteTrace N) := by
  have hm : mSUN = SUNHaar.instMeasurableSpaceSUN N := hBorel.measurable_eq
  subst hm
  have hμ : μHaar = SUNHaar.sunHaarMeasure N := @SUNHaar.sunHaarMeasure_unique N μHaar hProb hLeft
  subst hμ
  let μΛ := Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)
  set Z : ℝ := boxWilsonPartitionFn (sunHaarMeasure N) β Λ
  have hZpos : 0 < Z := LatticeOSTransfer.boxWilsonPartitionFn_pos N β Λ
  set c : ℂ := boxWilsonExpectation (sunHaarMeasure N) β Λ (originPlaquetteTrace N)
  have hFp_cont : Continuous (fun U : FiniteBoxConfig N Λ => originPlaquetteTrace N (extendBoxConfig U)) :=
    originPlaquetteTrace_continuous N Λ
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) :=
    LatticeOSTransfer.continuous_boxWilsonWeight β Λ
  -- Express `S₂ᶜ(F_p, F_p)` as the nonnegative `L²` variance `Z⁻¹ * ∫ w * ‖F_p - c‖²`.
  have hvar_eq :
      wilsonOSConnectedTwoPoint (sunHaarMeasure N) β Λ (originPlaquetteTrace N) (originPlaquetteTrace N) =
        Z⁻¹ * ∫ U : FiniteBoxConfig N Λ,
          boxWilsonWeight β Λ U * ‖originPlaquetteTrace N (extendBoxConfig U) - c‖ ^ 2 ∂μΛ := by
    have hre_exp : ∀ G : GaugeConfig N → ℂ,
        Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)) →
        (boxWilsonExpectation (sunHaarMeasure N) β Λ G).re =
          Z⁻¹ * ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * (G (extendBoxConfig U)).re ∂μΛ := by
      intro G hG
      rw [boxWilsonExpectation_re_im β Λ G hG]
      simp [boxWilsonExpectationReal, Z, μΛ]
    have hpt :
        (fun U : FiniteBoxConfig N Λ =>
          boxWilsonWeight β Λ U * ‖originPlaquetteTrace N (extendBoxConfig U) - c‖ ^ 2) =
        fun U : FiniteBoxConfig N Λ =>
          (boxWilsonWeight β Λ U * (star (originPlaquetteTrace N (extendBoxConfig U)) *
            originPlaquetteTrace N (extendBoxConfig U)).re -
           2 * (boxWilsonWeight β Λ U * (star c * originPlaquetteTrace N (extendBoxConfig U)).re)) +
          ‖c‖ ^ 2 * boxWilsonWeight β Λ U := by
      funext U
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hI1 : Integrable (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U * (star (originPlaquetteTrace N (extendBoxConfig U)) *
          originPlaquetteTrace N (extendBoxConfig U)).re) μΛ :=
      integrable_of_cont (hw_cont.mul (Complex.continuous_re.comp
        ((continuous_star.comp hFp_cont).mul hFp_cont)))
    have hI2 : Integrable (fun U : FiniteBoxConfig N Λ =>
        2 * (boxWilsonWeight β Λ U * (star c * originPlaquetteTrace N (extendBoxConfig U)).re)) μΛ :=
      (integrable_of_cont (hw_cont.mul (Complex.continuous_re.comp
        (continuous_const.mul hFp_cont)))).const_mul 2
    have hI3 : Integrable (fun U : FiniteBoxConfig N Λ => ‖c‖ ^ 2 * boxWilsonWeight β Λ U) μΛ :=
      (integrable_of_cont hw_cont).const_mul (‖c‖ ^ 2)
    have hI12 : Integrable (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U * (star (originPlaquetteTrace N (extendBoxConfig U)) *
          originPlaquetteTrace N (extendBoxConfig U)).re -
        2 * (boxWilsonWeight β Λ U * (star c * originPlaquetteTrace N (extendBoxConfig U)).re)) μΛ :=
      hI1.sub hI2
    rw [hpt, integral_add hI12 hI3, integral_sub hI1 hI2, integral_const_mul,
        integral_const_mul]
    have hZ_eq : ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U ∂μΛ = Z := rfl
    rw [hZ_eq]
    have hE2 := hre_exp (fun U => star (originPlaquetteTrace N U) * originPlaquetteTrace N U)
      ((continuous_star.comp hFp_cont).mul hFp_cont)
    have hE1 := hre_exp (fun U => star c * originPlaquetteTrace N U)
      (continuous_const.mul hFp_cont)
    have hEc_mul :
        boxWilsonExpectation (sunHaarMeasure N) β Λ (fun U => star c * originPlaquetteTrace N U) =
          star c * c := by
      unfold boxWilsonExpectation
      have hfun : (fun U : FiniteBoxConfig N Λ =>
          (boxWilsonWeight β Λ U : ℂ) * (star c * originPlaquetteTrace N (extendBoxConfig U))) =
          fun U => star c * ((boxWilsonWeight β Λ U : ℂ) * originPlaquetteTrace N (extendBoxConfig U)) := by
        funext U; ring
      rw [hfun, integral_const_mul]
      dsimp only [c, boxWilsonExpectation]
      ring
    rw [hEc_mul] at hE1
    have hcc_re : (star c * c).re = ‖c‖ ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply, Complex.mul_re]
    have hos_eq :
        wilsonOSConnectedTwoPoint (sunHaarMeasure N) β Λ (originPlaquetteTrace N) (originPlaquetteTrace N) =
          (boxWilsonExpectation (sunHaarMeasure N) β Λ
            (fun U => star (originPlaquetteTrace N U) * originPlaquetteTrace N U)).re - ‖c‖ ^ 2 := by
      unfold wilsonOSConnectedTwoPoint
      simp_rw [originPlaquetteTrace_timeReflect]
      rw [Complex.sub_re]
      change _ - (star c * c).re = _
      rw [hcc_re]
    rw [hos_eq, hE2]
    rw [hcc_re] at hE1
    have hcancel : Z⁻¹ * (‖c‖ ^ 2 * Z) = ‖c‖ ^ 2 := by field_simp [hZpos.ne']
    have hmul_sub :
        Z⁻¹ * ((∫ U, boxWilsonWeight β Λ U *
          (star (originPlaquetteTrace N (extendBoxConfig U)) *
            originPlaquetteTrace N (extendBoxConfig U)).re ∂μΛ) -
          2 * (∫ U, boxWilsonWeight β Λ U *
            (star c * originPlaquetteTrace N (extendBoxConfig U)).re ∂μΛ) + ‖c‖ ^ 2 * Z) =
        (Z⁻¹ * ∫ U, boxWilsonWeight β Λ U *
          (star (originPlaquetteTrace N (extendBoxConfig U)) *
            originPlaquetteTrace N (extendBoxConfig U)).re ∂μΛ) -
          2 * (Z⁻¹ * ∫ U, boxWilsonWeight β Λ U *
            (star c * originPlaquetteTrace N (extendBoxConfig U)).re ∂μΛ) +
          Z⁻¹ * (‖c‖ ^ 2 * Z) := by ring
    rw [hmul_sub, ← hE1, hcancel]
    ring
  rw [hvar_eq]
  -- Condition on all links except `l₀ = ⟨0, 1⟩`.
  let i₀ : Λ.boxLinks := ⟨⟨fun _ => 0, 1⟩, originLink_mem_boxLinks Λ⟩
  let e := splitCoordEquiv (α := SUN N) i₀
  have hmp := measurePreserving_splitCoordEquiv_symm (sunHaarMeasure N) i₀
  let μrest := Measure.pi (fun _ : {k : Λ.boxLinks // k ≠ i₀} => sunHaarMeasure N)
  have he_cont : Continuous e.symm := by
    refine continuous_pi fun k => ?_
    change Continuous (fun p : SUN N × ({k : Λ.boxLinks // k ≠ i₀} → SUN N) =>
      if hk : k = i₀ then p.1 else p.2 ⟨k, hk⟩)
    by_cases hk : k = i₀
    · simp only [hk, ↓reduceDIte]; exact continuous_fst
    · simp only [hk, ↓reduceDIte]
      exact (continuous_apply (⟨k, hk⟩ : {k : Λ.boxLinks // k ≠ i₀})).comp continuous_snd
  have hint_var : Integrable
      (fun z : SUN N × ({k : Λ.boxLinks // k ≠ i₀} → SUN N) =>
        boxWilsonWeight β Λ (e.symm z) * ‖originPlaquetteTrace N (extendBoxConfig (e.symm z)) - c‖ ^ 2)
      ((sunHaarMeasure N).prod μrest) :=
    integrable_of_cont ((hw_cont.mul ((hFp_cont.sub continuous_const).norm.pow 2)).comp he_cont)
  have hint_w : Integrable
      (fun z : SUN N × ({k : Λ.boxLinks // k ≠ i₀} → SUN N) => boxWilsonWeight β Λ (e.symm z))
      ((sunHaarMeasure N).prod μrest) :=
    integrable_of_cont (hw_cont.comp he_cont)
  have hnum_ge : Real.exp (-12 * β) * Z ≤
      ∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U * ‖originPlaquetteTrace N (extendBoxConfig U) - c‖ ^ 2 ∂μΛ := by
    have hZ_rew : Z = ∫ rest, ∫ u : SUN N, boxWilsonWeight β Λ (e.symm (u, rest))
        ∂(sunHaarMeasure N) ∂μrest := by
      change ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U ∂μΛ = _
      rw [← hmp.integral_comp' (boxWilsonWeight β Λ), integral_prod_symm _ hint_w]
    have hvar_rew :
        (∫ U : FiniteBoxConfig N Λ,
          boxWilsonWeight β Λ U * ‖originPlaquetteTrace N (extendBoxConfig U) - c‖ ^ 2 ∂μΛ) =
        ∫ rest, ∫ u : SUN N,
          boxWilsonWeight β Λ (e.symm (u, rest)) *
            ‖originPlaquetteTrace N (extendBoxConfig (e.symm (u, rest))) - c‖ ^ 2
          ∂(sunHaarMeasure N) ∂μrest := by
      rw [← hmp.integral_comp' (fun U =>
            boxWilsonWeight β Λ U * ‖originPlaquetteTrace N (extendBoxConfig U) - c‖ ^ 2),
          integral_prod_symm _ hint_var]
    rw [hvar_rew, hZ_rew, ← integral_const_mul]
    have hint_outer_l : Integrable (fun rest => Real.exp (-12 * β) *
        ∫ u : SUN N, boxWilsonWeight β Λ (e.symm (u, rest)) ∂(sunHaarMeasure N)) μrest :=
      (integrable_of_cont (continuous_integral_compact_param (sunHaarMeasure N)
        (hw_cont.comp (he_cont.comp continuous_swap)))).const_mul _
    have hint_outer_r : Integrable (fun rest =>
        ∫ u : SUN N, boxWilsonWeight β Λ (e.symm (u, rest)) *
          ‖originPlaquetteTrace N (extendBoxConfig (e.symm (u, rest))) - c‖ ^ 2
          ∂(sunHaarMeasure N)) μrest :=
      integrable_of_cont (continuous_integral_compact_param (sunHaarMeasure N)
        ((hw_cont.mul ((hFp_cont.sub continuous_const).norm.pow 2)).comp (he_cont.comp continuous_swap)))
    refine integral_mono hint_outer_l hint_outer_r fun rest => ?_
    let U₀ : FiniteBoxConfig N Λ := e.symm (1, rest)
    have hupd : ∀ u : SUN N, e.symm (u, rest) = Function.update U₀ i₀ u := by
      intro u; funext k
      by_cases hk : k = i₀
      · subst hk; simp [e, splitCoordEquiv]
      · simp [e, U₀, splitCoordEquiv, hk]
    simp_rw [hupd]
    set W_out : ℝ := plaqSetWeight β Λ
      (Λ.boxPlaquettes.filter (fun p => i₀.1 ∉ plaquetteBoundaryLinks p)) U₀
    have hW_out_pos : 0 < W_out := plaqSetWeight_pos _ _ _ _
    have hsplit : ∀ u : SUN N,
        boxWilsonWeight β Λ (Function.update U₀ i₀ u) = W_out * singleLinkWeight β Λ i₀ U₀ u :=
      fun u => plaqSetWeight_split_at_link β Λ Λ.boxPlaquettes i₀ rfl U₀ u
    -- Bound `singleLinkWeight` in `[exp (-12 * β), 1]`.
    have hP_card : (Λ.boxPlaquettes.filter (fun p => i₀.1 ∈ plaquetteBoundaryLinks p)).card ≤ 6 := by
      have hsub : Λ.boxPlaquettes.filter (fun p => i₀.1 ∈ plaquetteBoundaryLinks p) ⊆
          linkCoplaquettes i₀.1 := by
        intro p hp
        exact (mem_linkCoplaquettes i₀.1 p).mpr
          ⟨isOrderedPlaquette_of_mem_boxPlaquettes Λ (Finset.mem_filter.mp hp).1,
            (Finset.mem_filter.mp hp).2⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq (linkCoplaquettes_card i₀.1))
    have hsw_bounds : ∀ u : SUN N,
        Real.exp (-12 * β) ≤ singleLinkWeight β Λ i₀ U₀ u ∧ singleLinkWeight β Λ i₀ U₀ u ≤ 1 := by
      intro u
      unfold singleLinkWeight plaqSetWeight wilsonAction
      set P_i := Λ.boxPlaquettes.filter (fun p => i₀.1 ∈ plaquetteBoundaryLinks p)
      have hsum_nn : 0 ≤ ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U₀ i₀ u)) p :=
        Finset.sum_nonneg fun p _ => (singlePlaquetteDensity_bounds (by omega : 1 ≤ N) _).1
      have hsum_le : ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U₀ i₀ u)) p ≤ 12 := by
        calc ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U₀ i₀ u)) p
            ≤ ∑ _p ∈ P_i, (2 : ℝ) :=
              Finset.sum_le_sum fun p _ => (singlePlaquetteDensity_bounds (by omega : 1 ≤ N) _).2
          _ = 2 * (P_i.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 12 := by
              have hcard_r : (P_i.card : ℝ) ≤ 6 := by exact_mod_cast hP_card
              linarith
      constructor
      · exact Real.exp_le_exp.mpr (by nlinarith)
      · calc Real.exp (-(β * ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U₀ i₀ u)) p))
            ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
          _ = 1 := Real.exp_zero
    have hZ_le_one : singleLinkZ β Λ i₀ U₀ ≤ 1 := by
      unfold singleLinkZ
      calc ∫ u : SUN N, singleLinkWeight β Λ i₀ U₀ u ∂(sunHaarMeasure N)
          ≤ ∫ _u : SUN N, (1 : ℝ) ∂(sunHaarMeasure N) :=
            integral_mono (integrable_of_cont (continuous_singleLinkWeight_snd β Λ i₀ U₀))
              (integrable_const _) fun u => (hsw_bounds u).2
        _ = 1 := by simp [integral_const]
    -- Factor `plaquetteHolonomy` at `originSpatialPlaquette` as `u * V`.
    let V : SUN N :=
      extendBoxConfig U₀ ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1,
          originSpatialPlaquette.dir2⟩ *
      (extendBoxConfig U₀ ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2,
          originSpatialPlaquette.dir1⟩)⁻¹ *
      (extendBoxConfig U₀ ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir2⟩)⁻¹
    have hhol : ∀ u : SUN N,
        plaquetteHolonomy (extendBoxConfig (Function.update U₀ i₀ u)) originSpatialPlaquette = u * V := by
      intro u
      have hne2 : (⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1,
          originSpatialPlaquette.dir2⟩ : Link) ≠ i₀.1 := by
        intro h; have hd := congrArg Link.dir h; simp [originSpatialPlaquette, i₀] at hd
      have hne3 : (⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2,
          originSpatialPlaquette.dir1⟩ : Link) ≠ i₀.1 := by
        intro h
        have hs := congrFun (congrArg Link.site h) 2
        simp [originSpatialPlaquette, i₀, shiftSite, unitStep] at hs
      have hne4 : (⟨originSpatialPlaquette.site, originSpatialPlaquette.dir2⟩ : Link) ≠ i₀.1 := by
        intro h; have hd := congrArg Link.dir h; simp [originSpatialPlaquette, i₀] at hd
      have heval_ne : ∀ l : Link, l ≠ i₀.1 →
          extendBoxConfig (Function.update U₀ i₀ u) l = extendBoxConfig U₀ l := by
        intro l hl
        unfold extendBoxConfig
        by_cases hlb : l ∈ Λ.boxLinks
        · simp only [hlb, ↓reduceDIte]
          exact Function.update_of_ne
            (fun (heq : (⟨l, hlb⟩ : Λ.boxLinks) = i₀) => hl (congrArg Subtype.val heq)) u U₀
        · simp [hlb]
      have heval_eq : extendBoxConfig (Function.update U₀ i₀ u)
          ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir1⟩ = u := by
        have hlink : (⟨originSpatialPlaquette.site, originSpatialPlaquette.dir1⟩ : Link) = i₀.1 := rfl
        rw [hlink]
        simp only [extendBoxConfig, i₀.2, ↓reduceDIte, Subtype.coe_eta, Function.update_self]
      unfold plaquetteHolonomy
      rw [heval_eq, heval_ne _ hne2, heval_ne _ hne3, heval_ne _ hne4]
      dsimp only [V]
      simp only [mul_assoc]
    have hupd_cont : Continuous (fun u : SUN N => Function.update U₀ i₀ u) :=
      (continuous_update_pair i₀).comp (continuous_const.prodMk continuous_id)
    have hvar_u_cont : Continuous (fun u : SUN N => ‖Matrix.trace (u * V).1 - c‖ ^ 2) :=
      (((continuous_trace_sun N).comp (continuous_mul_const V)).sub continuous_const).norm.pow 2
    have hinner_ge :
        Real.exp (-12 * β) * (W_out * singleLinkZ β Λ i₀ U₀) ≤
          ∫ u : SUN N, W_out * singleLinkWeight β Λ i₀ U₀ u *
            ‖Matrix.trace (u * V).1 - c‖ ^ 2 ∂(sunHaarMeasure N) := by
      calc Real.exp (-12 * β) * (W_out * singleLinkZ β Λ i₀ U₀)
          ≤ Real.exp (-12 * β) * (W_out * 1) := by
            have h1 : W_out * singleLinkZ β Λ i₀ U₀ ≤ W_out * 1 :=
              mul_le_mul_of_nonneg_left hZ_le_one hW_out_pos.le
            exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (W_out * Real.exp (-12 * β)) * 1 := by ring
        _ ≤ (W_out * Real.exp (-12 * β)) *
              ∫ u : SUN N, ‖Matrix.trace (u * V).1 - c‖ ^ 2 ∂(sunHaarMeasure N) :=
            mul_le_mul_of_nonneg_left (one_le_integral_norm_sq_trace_mul_sub hN V c)
              (mul_nonneg hW_out_pos.le (Real.exp_pos _).le)
        _ = ∫ u : SUN N, (W_out * Real.exp (-12 * β)) * ‖Matrix.trace (u * V).1 - c‖ ^ 2
              ∂(sunHaarMeasure N) := (integral_const_mul _ _).symm
        _ ≤ ∫ u : SUN N, W_out * singleLinkWeight β Λ i₀ U₀ u *
              ‖Matrix.trace (u * V).1 - c‖ ^ 2 ∂(sunHaarMeasure N) := by
            refine integral_mono
              (integrable_of_cont (continuous_const.mul hvar_u_cont))
              (integrable_of_cont ((continuous_const.mul (continuous_singleLinkWeight_snd β Λ i₀ U₀)).mul hvar_u_cont))
              fun u => ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hsw_bounds u).1 hW_out_pos.le) (sq_nonneg _)
    simp_rw [hsplit]
    rw [integral_const_mul]
    have hrew : (fun u : SUN N =>
        W_out * singleLinkWeight β Λ i₀ U₀ u *
          ‖originPlaquetteTrace N (extendBoxConfig (Function.update U₀ i₀ u)) - c‖ ^ 2) =
        fun u => W_out * singleLinkWeight β Λ i₀ U₀ u * ‖Matrix.trace (u * V).1 - c‖ ^ 2 := by
      funext u
      unfold originPlaquetteTrace
      rw [hhol u]
    rw [hrew]
    exact hinner_ge
  calc Real.exp (-12 * β) = Z⁻¹ * (Real.exp (-12 * β) * Z) := by field_simp [hZpos.ne']
    _ ≤ Z⁻¹ * ∫ U : FiniteBoxConfig N Λ,
          boxWilsonWeight β Λ U * ‖originPlaquetteTrace N (extendBoxConfig U) - c‖ ^ 2 ∂μΛ :=
        mul_le_mul_of_nonneg_left hnum_ge (inv_nonneg.mpr hZpos.le)

/-! ## 6. Canonical Target Statement (`YM-W614`) & Master Proof -/

/-- **Gap `YM-W614` (`Stmt_Wilson4DDobrushinOSDecayAndSusceptibility`)**:
    End-to-end 4D `SU(N)` Wilson Osterwalder–Schrader connected exponential decay,
    finite temporal susceptibility, all higher rising-factorial and polynomial temporal moments,
    sharp oscillation-seminorm decay, finite-block `C_V` stability and openness in `β`, and
    strict non-vacuity across `0 < β < arctanh (1 / 18)` (`18 * Real.tanh β < 1`). -/
def Stmt_Wilson4DDobrushinOSDecayAndSusceptibility : Prop :=
  -- (1) Strict inclusion of `0 < β ≤ 1 / 18` into `18 * Real.tanh β < 1` with sharper rate
  (∀ β : ℝ, 0 < β → β ≤ (1 : ℝ) / 18 →
    18 * Real.tanh β < 1 ∧
    Real.log (1 / (18 * β)) < Real.log (1 / (18 * Real.tanh β))) ∧
  -- (2) Uniform 4D OS reflection positivity, exponential decay, finite temporal susceptibility,
  --     and geometric growth of all rising-factorial and polynomial moments
  (∀ (N : ℕ), 2 ≤ N →
    ∀ [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
      (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
      [μHaar.IsMulLeftInvariant] [μHaar.IsMulRightInvariant],
      ∀ (β : ℝ), 0 < β → 18 * Real.tanh β < 1 →
        let m : ℝ := Real.log (1 / (18 * Real.tanh β))
        0 < m ∧
        (∀ (Λ : SymmetricBox) (S : Finset Link) (F : GaugeConfig N → ℂ) (M_F : ℝ),
          0 ≤ M_F →
          (∀ U V, (∀ l ∈ S, U l = V l) → F U = F V) →
          Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) →
          (∀ U, ‖F U‖ ≤ M_F) →
          (∀ l ∈ S, 0 ≤ l.site 0) →
          let C_F : ℝ := 2 * (S.card : ℝ) * M_F ^ 2
          let S2 : ℕ → ℝ := fun n =>
            wilsonOSConnectedTwoPoint μHaar β Λ F (fun U => F (timeShiftConfig n U))
          0 ≤ wilsonOSConnectedTwoPoint μHaar β Λ F F ∧
          (∀ n : ℕ, Continuous (fun U : FiniteBoxConfig N Λ =>
            F (timeShiftConfig n (extendBoxConfig U)))) ∧
          (∀ n : ℕ, (S2 n) ^ 2 ≤
            wilsonOSConnectedTwoPoint μHaar β Λ F F *
              wilsonOSConnectedTwoPoint μHaar β Λ
                (fun U => F (timeShiftConfig n U)) (fun U => F (timeShiftConfig n U))) ∧
          (∀ n : ℕ, |S2 n| ≤ C_F * Real.exp (-m * (n : ℝ))) ∧
          Summable (fun n : ℕ => |S2 n|) ∧
          Summable S2 ∧
          (∀ K : ℕ, ∑ n ∈ Finset.range K, |S2 n| ≤ C_F / (1 - 18 * Real.tanh β)) ∧
          (∑' n : ℕ, |S2 n|) ≤ C_F / (1 - 18 * Real.tanh β) ∧
          |∑' n : ℕ, S2 n| ≤ C_F / (1 - 18 * Real.tanh β) ∧
          ∀ p : ℕ,
            Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * |S2 n|) ∧
            (∀ K : ℕ, ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * |S2 n| ≤
              C_F / (1 - 18 * Real.tanh β) ^ (p + 1)) ∧
            (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * |S2 n|) ≤
              C_F / (1 - 18 * Real.tanh β) ^ (p + 1) ∧
            Summable (fun n : ℕ => (n : ℝ) ^ p * |S2 n|) ∧
            (∑' n : ℕ, (n : ℝ) ^ p * |S2 n|) ≤
              (p.factorial : ℝ) * C_F / (1 - 18 * Real.tanh β) ^ (p + 1)) ∧
        -- (3) Sharp oscillation-seminorm OS exponential decay & susceptibility (no external `M_F`)
        (∀ (Λ : SymmetricBox) (S : Finset Link) (F : GaugeConfig N → ℂ),
          (∀ U V, (∀ l ∈ S, U l = V l) → F U = F V) →
          Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) →
          (∀ l ∈ S, 0 ≤ l.site 0) →
          let C_osc : ℝ :=
            (1 / 4 : ℝ) *
              (totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).re) ^ 2 +
               totalBoxOsc Λ (fun U => (F (extendBoxConfig U)).im) ^ 2)
          let S2 : ℕ → ℝ := fun n =>
            wilsonOSConnectedTwoPoint μHaar β Λ F (fun U => F (timeShiftConfig n U))
          (∀ n : ℕ, |S2 n| ≤ C_osc * Real.exp (-m * (n : ℝ))) ∧
          Summable (fun n : ℕ => |S2 n|) ∧
          (∀ K : ℕ, ∑ n ∈ Finset.range K, |S2 n| ≤ C_osc / (1 - 18 * Real.tanh β)) ∧
          (∑' n : ℕ, |S2 n|) ≤ C_osc / (1 - 18 * Real.tanh β)) ∧
        -- (4) Strict non-vacuity witness: gauge-invariant spatial plaquette glueball
        (∀ (Λ : SymmetricBox),
          let F_p : GaugeConfig N → ℂ := originPlaquetteTrace N
          let S2_p : ℕ → ℝ := fun n =>
            wilsonOSConnectedTwoPoint μHaar β Λ F_p (fun U => F_p (timeShiftConfig n U))
          (∀ g U, F_p (gaugeAct g U) = F_p U) ∧
          0 < Real.exp (-12 * β) ∧
          Real.exp (-12 * β) ≤ wilsonOSConnectedTwoPoint μHaar β Λ F_p F_p ∧
          (∀ n : ℕ, |S2_p n| ≤ 8 * (N : ℝ) ^ 2 * Real.exp (-m * (n : ℝ))) ∧
          (∑' n : ℕ, |S2_p n|) ≤ 8 * (N : ℝ) ^ 2 / (1 - 18 * Real.tanh β))) ∧
  -- (5) Finite-block Dobrushin–Shlosman `C_V` DLR invariance, stability & openness in `β`
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (B : Finset Λ.boxLinks) (β₀ : ℝ),
    (∀ (g : FiniteBoxConfig N Λ → ℝ), Continuous g →
      Continuous (wilsonBlockCond N β₀ Λ B g) ∧
      (∀ l ∈ B, oscAt l (wilsonBlockCond N β₀ Λ B g) = 0) ∧
      (∫ U : FiniteBoxConfig N Λ,
          boxWilsonWeight β₀ Λ U * wilsonBlockCond N β₀ Λ B g U
          ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) =
        ∫ U : FiniteBoxConfig N Λ,
          boxWilsonWeight β₀ Λ U * g U
          ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)))) ∧
    (∀ (β : ℝ) (g : FiniteBoxConfig N Λ → ℝ), Continuous g → ∀ U : FiniteBoxConfig N Λ,
      |wilsonBlockCond N β Λ B g U - wilsonBlockCond N β₀ Λ B g U| ≤
        Real.tanh (|β - β₀| * ((blockPlaquettes Λ B).card : ℝ)) * (∑ l ∈ B, oscAt l g)) ∧
    (∀ (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (β : ℝ), |β - β₀| < δ →
        ∀ (g : FiniteBoxConfig N Λ → ℝ), Continuous g → ∀ U : FiniteBoxConfig N Λ,
          |wilsonBlockCond N β Λ B g U - wilsonBlockCond N β₀ Λ B g U| ≤
            ε * (∑ l ∈ B, oscAt l g)))

/-- Master proof of **Gap `YM-W614`** (`Stmt_Wilson4DDobrushinOSDecayAndSusceptibility`). -/
theorem wilson_4d_dobrushin_os_decay_and_susceptibility :
    Stmt_Wilson4DDobrushinOSDecayAndSusceptibility := by
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ hβ_le
    exact ⟨eighteen_mul_tanh_lt_one_of_le hβ hβ_le, log_dobrushin_rate_gt_linear hβ⟩
  · intro N hN mSUN hBorel μHaar hProb hLeft _hRight β hβ hβ_dob
    have h18t_pos : 0 < 18 * Real.tanh β := by linarith [tanh_pos_of_pos hβ]
    have hm_pos : 0 < Real.log (1 / (18 * Real.tanh β)) :=
      Real.log_pos (by rw [one_lt_div h18t_pos]; exact hβ_dob)
    refine ⟨hm_pos, ?_, ?_, ?_⟩
    · intro Λ S F M_F hMF hFloc hFcont hFbdd hPos
      exact wilsonOSConnectedTwoPoint_decay_and_susceptibility hN μHaar hβ hβ_dob Λ S F M_F hMF
        hFloc hFcont hFbdd hPos
    · intro Λ S F hFloc hFcont hPos
      exact wilsonOSConnectedTwoPoint_osc_decay_and_susceptibility hN μHaar hβ hβ_dob Λ S F
        hFloc hFcont hPos
    · intro Λ
      have hFp_bdd : ∀ U : GaugeConfig N, ‖originPlaquetteTrace N U‖ ≤ (N : ℝ) := fun U =>
        norm_trace_le_dim (plaquetteHolonomy U originSpatialPlaquette)
      obtain ⟨_, _, _, hdec, _, _, _, htsum, _, _⟩ :=
        wilsonOSConnectedTwoPoint_decay_and_susceptibility hN μHaar hβ hβ_dob Λ
          (plaquetteBoundaryLinks originSpatialPlaquette) (originPlaquetteTrace N) (N : ℝ)
          (Nat.cast_nonneg N) (originPlaquetteTrace_local N)
          (originPlaquetteTrace_continuous N Λ) hFp_bdd originPlaquetteTrace_posTime
      have hcard : ((plaquetteBoundaryLinks originSpatialPlaquette).card : ℝ) = 4 := by
        exact_mod_cast plaquetteBoundaryLinks_card originSpatialPlaquette
      have hconst : 2 * ((plaquetteBoundaryLinks originSpatialPlaquette).card : ℝ) * (N : ℝ) ^ 2 =
          8 * (N : ℝ) ^ 2 := by rw [hcard]; ring
      refine ⟨originPlaquetteTrace_gaugeInv N, Real.exp_pos _,
        originPlaquetteTrace_os_variance_lower_bound hN μHaar hβ.le Λ, ?_, ?_⟩
      · intro n
        simpa only [hconst] using hdec n
      · simpa only [hconst] using htsum
  · intro N hN Λ B β₀
    refine ⟨fun g hg => ⟨continuous_wilsonBlockCond N β₀ Λ B hg,
        fun l hl => oscAt_wilsonBlockCond_of_mem N β₀ Λ B hg hl,
        integral_boxWilsonWeight_mul_wilsonBlockCond N β₀ Λ B hg⟩,
      fun β g hg U => wilsonBlockCond_beta_stability_tanh hN Λ B β β₀ hg U,
      fun ε hε => wilsonBlockCond_beta_openness hN Λ B β₀ hε⟩

end YangMillsMassGap.Research.WilsonDobrushinGap4D
