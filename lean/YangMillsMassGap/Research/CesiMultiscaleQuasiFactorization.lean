import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LatticeAnimals
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.PolymerCluster
import YangMillsMassGap.Research.LatticeOSTransfer
import YangMillsMassGap.Research.DobrushinUniqueness
import YangMillsMassGap.Research.WilsonDobrushinGap4D
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.WilsonHessianBakryEmery
import YangMillsMassGap.Research.SUNHaarPoincareTensor
import YangMillsMassGap.Research.ZegarlinskiDobrushinLSI
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cesi (2001) Multiscale Conditional-Entropy Quasi-Factorization & Volume-Uniform 4D Global LSI (`YM-W817`)

This module formalizes **Cesi's (2001) multiscale conditional-entropy quasi-factorization theorem**
for 4D `SU(N)` Wilson lattice gauge theory (`N ≥ 2`), lifting finite-block logarithmic Sobolev
inequalities and Dobrushin–Shlosman exponential slab mixing (`DS(L₀)`) to volume-uniform global
LSI across all finite 4D boxes `Λ : SymmetricBox` and onto the infinite-volume Gibbs state on `ℤ⁴`:

1. **Sharp Pinsker Inequality & General Cesi Two-Set Conditional-Entropy Quasi-Factorization**:
   - Proves the sharp elementary inequality `(h - 1)² ≤ ((2/3) h + 4/3)(h log h - h + 1)` on `[0, ∞)`
     and deduces Sharp Pinsker `(∫ |h - 1| dμ)² ≤ 2 ∫ h log h dμ` on any probability space.
   - Proves Cesi's two-set quasi-factorization inequality
     `Ent_μ(f) ≤ ((1 - ε) / (1 - 2 ε)) * ((Ent_μ(f) - Ent_μ(E_A f)) + (Ent_μ(f) - Ent_μ(E_B f)))`
     under `L¹ × L¹` covariance mixing with constant `0 ≤ ε < 1 / 2`.
2. **4D Wilson Block Conditional Measures, DLR Tower Consistency, Base-Scale Holley–Stroock &
   Disjoint-Overlap Cut-Averaging**:
   - Constructs the exact conditional Wilson Gibbs probability measure `blockWilsonMeasure N β Λ R η`
     and conditional entropy functional `blockWilsonEntropy N β Λ R f η` for any block `R ⊆ Λ.boxLinks`.
   - Proves exact DLR tower consistency for nested blocks `A ⊆ R`, identification at `R = Finset.univ`
     with `ZegarlinskiDobrushinLSI.boxWilsonMeasure`, uniform base-scale Holley–Stroock block LSI
     `ρ₀ * exp(-12 β |R|)`, and disjoint-overlap `s`-cut averaging killing the overlap factor of `2`.
3. **4D Rectangular Hypercube Multiscale Geometry & Exact Weighted/Unweighted Quasi-Factorization**:
   - Defines 4D rectangular regions `Rect4D` with `3/2`-geometric scale progression `scaleLen M (k + 1) =
     scaleLen M k + scaleLen M k / 2`, explicit `s_k = 2^{k / 6}` pairwise-disjoint overlap slabs of
     thickness `d_k = 2 M * 2^{k / 6}`, and convergent degradation sum `≤ 52`.
   - Proves at ANY `β ≥ 0` under `SatisfiesWilsonDSSlabMixing N β C_mix m` that there exists a
     volume-independent base scale `L₀ ≥ 1` such that on EVERY `Λ : SymmetricBox`, relative entropy
     quasi-factorizes over base-scale `≤ L₀`-blocks:
     `Ent_{Λ,β}(f) ≤ ∑_{B ∈ ℬ} w(B) E[Ent_B(f)] ≤ exp(52) ∑_{B ∈ ℬ} E[Ent_B(f)]`
     with uniform link multiplicity `∑_{B ∋ l} w(B) ≤ exp(52)`, lifting uniform base-block LSI(`ρ₀`)
     to volume-uniform global LSI `ρ₀ * exp(-52)` (plus Poincaré and Herbst concentration) on all `Λ`.
4. **Unconditional 4D Dobrushin-to-Radon–Nikodym Slab-Mixing Bridge (`0 < β < arctanh (1 / 18)`)**:
   - Interpolates boundary plaquettes `P_∂` by `s ∈ [0, 1]` and applies
     `DobrushinUniqueness.greedy_weighted_oscillation_contraction` uniformly in `s ∈ [0, 1]` to prove
     `SatisfiesWilsonDSSlabMixing N β (192 * β) (Real.log (1 / (18 * Real.tanh β)))` unconditionally
     for all `N ≥ 2` and `0 < β` with `18 * Real.tanh β < 1`.
5. **Unconditional Strong-Coupling Quasi-Factorization & Infinite-Volume `ℤ⁴` Cylinder LSI**:
   - Combines Parts 3 & 4 with `DobrushinUniqueness.dobrushin_infinite_volume_gibbs_limit_4D` to
     establish unconditional Cesi entropy quasi-factorization, volume-uniform global LSI on all
     `Λ : SymmetricBox`, and the exact infinite-volume `ℤ⁴` global LSI on every finite-support
     local `C¹` cylinder observable.
-/

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology YangMillsMassGap

namespace YangMillsMassGap.Research.CesiMultiscaleQuasiFactorization

private lemma continuous_finset_sum {α ι β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α E μ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_aux s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
    have hgi : 0 ≤ g i := hfi.trans (hfg i (Finset.mem_insert_self i s))
    have hps : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj))) hps hgi

/-! ## 1. Elementary Convexity & Sharp Pinsker Inequality -/

/-- Elementary scalar entropy nonnegativity: `0 ≤ h * log h - h + 1` for all `h ≥ 0`. -/
lemma mul_log_sub_add_one_nonneg {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ h * Real.log h - h + 1 := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · simp
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hcancel : h * (h⁻¹ - 1) = 1 - h := by
      field_simp [hpos.ne']
    rw [hcancel] at hmul
    linarith

/-- Sharp pointwise polynomial–logarithm inequality powering Pinsker's inequality:
    for all `h ≥ 0`, `(h - 1)² ≤ ((2 / 3) * h + 4 / 3) * (h * log h - h + 1)`. -/
theorem scalar_pinsker_poly_ineq {h : ℝ} (hh : 0 ≤ h) :
    (h - 1) ^ 2 ≤ ((2 / 3 : ℝ) * h + 4 / 3) * (h * Real.log h - h + 1) := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · norm_num
  · let f : ℝ → ℝ := fun t => ((2 / 3 : ℝ) * t + 4 / 3) * (t * Real.log t - t + 1) - (t - 1) ^ 2
    let f' : ℝ → ℝ := fun t => ((4 / 3 : ℝ) * t + 4 / 3) * Real.log t - (8 / 3 : ℝ) * (t - 1)
    have hf'_deriv : ∀ t : ℝ, 0 < t →
        HasDerivAt f' ((4 / 3 : ℝ) * (Real.log t + t⁻¹ - 1)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ => (4 / 3 : ℝ) * s + 4 / 3) (4 / 3 : ℝ) t := by
        simpa using ((hasDerivAt_id t).const_mul (4 / 3 : ℝ)).add_const (4 / 3 : ℝ)
      have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
      have h3 : HasDerivAt (fun s : ℝ => (8 / 3 : ℝ) * (s - 1)) (8 / 3 : ℝ) t := by
        simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (8 / 3 : ℝ)
      have hd := (h1.mul h2).sub h3
      convert hd using 1
      field_simp [ht.ne']
      ring
    have hf_deriv : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s + 4 / 3) (2 / 3 : ℝ) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 / 3 : ℝ)).add_const (4 / 3 : ℝ)
      have hlog : HasDerivAt (fun s : ℝ => s * Real.log s - s + 1) (Real.log t) t := by
        have hm : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
          (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
        have hs : HasDerivAt (fun s : ℝ => s * Real.log s - s + 1)
            (1 * Real.log t + t * t⁻¹ - 1) t :=
          (hm.sub (hasDerivAt_id t)).add_const (1 : ℝ)
        convert hs using 1
        field_simp [ht.ne']
        ring
      have hsq : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (t - 1)) t := by
        have h1 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const (1 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ => (s - 1) * (s - 1)) (1 * (t - 1) + (t - 1) * 1) t :=
          h1.mul h1
        have heq : (fun s : ℝ => (s - 1) ^ 2) = fun s => (s - 1) * (s - 1) :=
          funext fun s => sq (s - 1)
        rw [heq]
        convert h2 using 1
        ring
      have hd := (h1.mul hlog).sub hsq
      convert hd using 1
      dsimp only [f']
      ring
    have hf'_mono : MonotoneOn f' (Set.Ioi (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
        (fun t ht => (hf'_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht_pos : 0 < t := interior_subset ht
      rw [(hf'_deriv t ht_pos).deriv]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      rw [Real.log_inv] at hlog
      linarith
    have hf'_one : f' 1 = 0 := by simp [f']
    have hf_one : f 1 = 0 := by simp [f]
    have hf_nn : 0 ≤ f h := by
      rcases le_total h 1 with hle | hge
      · have hanti : AntitoneOn f (Set.Ioc (0 : ℝ) 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioc (0 : ℝ) 1)
            (fun t ht => (hf_deriv t ht.1).continuousAt.continuousWithinAt)
            (fun t ht => (hf_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
            (fun t ht => ?_)
          have ht_mem : t ∈ Set.Ioc (0 : ℝ) 1 := interior_subset ht
          rw [(hf_deriv t ht_mem.1).deriv]
          have hle' := hf'_mono ht_mem.1 (Set.mem_Ioi.mpr zero_lt_one) ht_mem.2
          linarith
        have h0 := hanti ⟨hpos, hle⟩ ⟨zero_lt_one, le_rfl⟩ hle
        linarith
      · have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ))
            (fun t ht => (hf_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt)
            (fun t ht => (hf_deriv t (lt_of_lt_of_le zero_lt_one (interior_subset ht))).differentiableAt.differentiableWithinAt)
            (fun t ht => ?_)
          have ht_mem : (1 : ℝ) ≤ t := interior_subset ht
          rw [(hf_deriv t (lt_of_lt_of_le zero_lt_one ht_mem)).deriv]
          have hge' := hf'_mono (Set.mem_Ioi.mpr zero_lt_one) (lt_of_lt_of_le zero_lt_one ht_mem) ht_mem
          linarith
        have h0 := hmono (Set.mem_Ici.mpr le_rfl) hge hge
        linarith
    dsimp only [f] at hf_nn
    linarith

/-- **Sharp Pinsker Inequality** on an arbitrary probability space `(X, μ)`:
    for any nonnegative `h ∈ L¹(μ)` with `h log h ∈ L¹(μ)` and `∫ h dμ = 1`,
    `(∫ |h - 1| dμ)² ≤ 2 ∫ h log h dμ`. -/
theorem sharp_pinsker {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (h : X → ℝ)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_int : Integrable h μ)
    (hhlog_int : Integrable (fun x => h x * Real.log (h x)) μ)
    (hh_mean : ∫ x, h x ∂μ = 1) :
    (∫ x, |h x - 1| ∂μ) ^ 2 ≤ 2 * ∫ x, h x * Real.log (h x) ∂μ := by
  let w : X → ℝ := fun x => (2 / 3 : ℝ) * h x + 4 / 3
  let p : X → ℝ := fun x => h x * Real.log (h x) - h x + 1
  have hw_int : Integrable w μ := (hh_int.const_mul (2 / 3 : ℝ)).add (integrable_const (4 / 3 : ℝ))
  have hp_int : Integrable p μ := (hhlog_int.sub hh_int).add (integrable_const (1 : ℝ))
  have habs_int : Integrable (fun x => |h x - 1|) μ := (hh_int.sub (integrable_const (1 : ℝ))).abs
  have hw_mean : ∫ x, w x ∂μ = 2 := by
    dsimp only [w]
    rw [integral_add (hh_int.const_mul (2 / 3 : ℝ)) (integrable_const (4 / 3 : ℝ)),
      integral_const_mul, hh_mean, integral_const, probReal_univ, one_smul]
    norm_num
  set E : ℝ := ∫ x, h x * Real.log (h x) ∂μ
  have hp_mean : ∫ x, p x ∂μ = E := by
    dsimp only [p]
    have hsub_int : Integrable (fun x => h x * Real.log (h x) - h x) μ := hhlog_int.sub hh_int
    rw [integral_add hsub_int (integrable_const (1 : ℝ)),
      integral_sub hhlog_int hh_int, hh_mean, integral_const, probReal_univ, one_smul]
    ring
  have hE_nn : 0 ≤ E := by
    rw [← hp_mean]
    exact integral_nonneg fun x => mul_log_sub_add_one_nonneg (hh_nn x)
  have hL1_nn : 0 ≤ ∫ x, |h x - 1| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have hbound : ∀ t : ℝ, 0 < t → ∫ x, |h x - 1| ∂μ ≤ t + E / (2 * t) := by
    intro t ht
    have hpt : ∀ x, |h x - 1| ≤ (t / 2) * w x + (1 / (2 * t)) * p x := by
      intro x
      have hpoly := scalar_pinsker_poly_ineq (hh_nn x)
      have hw_nn : 0 ≤ w x := by dsimp only [w]; linarith [hh_nn x]
      have hp_nn : 0 ≤ p x := mul_log_sub_add_one_nonneg (hh_nn x)
      have hrhs_nn : 0 ≤ (t / 2) * w x + (1 / (2 * t)) * p x := by positivity
      have hsq : (|h x - 1|) ^ 2 ≤ ((t / 2) * w x + (1 / (2 * t)) * p x) ^ 2 := by
        rw [sq_abs]
        have hident : ((t / 2) * w x + (1 / (2 * t)) * p x) ^ 2 - w x * p x =
            ((t / 2) * w x - (1 / (2 * t)) * p x) ^ 2 := by
          field_simp [ht.ne']
          ring
        have hwp : (h x - 1) ^ 2 ≤ w x * p x := hpoly
        nlinarith [sq_nonneg ((t / 2) * w x - (1 / (2 * t)) * p x)]
      nlinarith [abs_nonneg (h x - 1)]
    calc ∫ x, |h x - 1| ∂μ
        ≤ ∫ x, ((t / 2) * w x + (1 / (2 * t)) * p x) ∂μ :=
          integral_mono habs_int ((hw_int.const_mul (t / 2)).add (hp_int.const_mul (1 / (2 * t)))) hpt
      _ = (t / 2) * (∫ x, w x ∂μ) + (1 / (2 * t)) * (∫ x, p x ∂μ) := by
          rw [integral_add (hw_int.const_mul _) (hp_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = t + E / (2 * t) := by
          rw [hw_mean, hp_mean]
          field_simp [ht.ne']
  rcases eq_or_lt_of_le hE_nn with hE0 | hEpos
  · have hzero : ∫ x, |h x - 1| ∂μ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hb := hbound ε hε
      rw [← hE0, zero_div, add_zero] at hb
      linarith
    have heq : ∫ x, |h x - 1| ∂μ = 0 := le_antisymm hzero hL1_nn
    rw [heq, zero_pow two_ne_zero, ← hE0, mul_zero]
  · set t₀ : ℝ := Real.sqrt (E / 2)
    have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (by positivity)
    have ht₀_sq : t₀ ^ 2 = E / 2 := Real.sq_sqrt (by positivity)
    have hb := hbound t₀ ht₀_pos
    have hsimp : t₀ + E / (2 * t₀) = 2 * t₀ := by
      have hE_eq : E = 2 * t₀ ^ 2 := by linarith
      rw [hE_eq]
      field_simp [ht₀_pos.ne']
      ring
    rw [hsimp] at hb
    calc (∫ x, |h x - 1| ∂μ) ^ 2
        ≤ (2 * t₀) ^ 2 := pow_le_pow_left₀ hL1_nn hb 2
      _ = 4 * t₀ ^ 2 := by ring
      _ = 2 * E := by rw [ht₀_sq]; ring

/-! ## 2. General Cesi (2001) Two-Set Conditional-Entropy Quasi-Factorization -/

/-- Relative entropy functional `Ent_μ(f) = ∫ f log f dμ - (∫ f dμ) log(∫ f dμ)`. -/
def relEntropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  (∫ x, f x * Real.log (f x) ∂μ) - (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ)

/-- Abstract `L¹ × L¹` covariance mixing between coordinate complements `Aᶜ` and `Bᶜ`
    on a product configuration space `V → S` with constant `ε`. -/
def SatisfiesL1CovMixing {V S : Type*} [DecidableEq V] [MeasurableSpace (V → S)]
    (μ : Measure (V → S)) (A B : Finset V) (ε : ℝ) : Prop :=
  ∀ u v : (V → S) → ℝ,
    (∀ x y, (∀ i ∉ A, x i = y i) → u x = u y) →
    (∀ x y, (∀ i ∉ B, x i = y i) → v x = v y) →
    Integrable u μ → Integrable v μ →
    ∫ x, u x ∂μ = 0 → ∫ x, v x ∂μ = 0 →
    |∫ x, u x * v x ∂μ| ≤ ε * (∫ x, |u x| ∂μ) * (∫ x, |v x| ∂μ)

/-- Elementary `relEntropy` nonnegativity for strictly positive continuous functions on a
    compact probability space. -/
lemma relEntropy_nonneg_of_pos {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    0 ≤ relEntropy μ f := by
  have hf_int : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  set Z : ℝ := ∫ x, f x ∂μ
  have hZ_pos : 0 < Z := by
    have hle : ∫ _x : X, f x₀ ∂μ ≤ Z :=
      integral_mono (integrable_const _) hf_int fun x => hmin (Set.mem_univ x)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hf_pos x₀) hle
  have hlog_cont : Continuous (fun x => Real.log (f x)) :=
    Continuous.log hf fun x => (hf_pos x).ne'
  have hflog_int : Integrable (fun x => f x * Real.log (f x)) μ :=
    (hf.mul hlog_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x, 0 ≤ f x * Real.log (f x / Z) - f x + Z := fun x =>
    SUNHaarPoincareTensor.mul_log_div_sub_add_nonneg (hf_pos x) hZ_pos
  have hrew : (fun x => f x * Real.log (f x / Z) - f x + Z) =
      fun x => (f x * Real.log (f x) - (Real.log Z + 1) * f x) + Z := by
    funext x
    rw [Real.log_div (hf_pos x).ne' hZ_pos.ne']
    ring
  have hnn : 0 ≤ ∫ x, (f x * Real.log (f x / Z) - f x + Z) ∂μ := integral_nonneg hpt
  have hsub_int : Integrable (fun x => f x * Real.log (f x) - (Real.log Z + 1) * f x) μ :=
    hflog_int.sub (hf_int.const_mul _)
  rw [hrew, integral_add hsub_int (integrable_const Z),
    integral_sub hflog_int (hf_int.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnn
  unfold relEntropy
  linarith

/-- **Cesi (2001) Two-Set Conditional-Entropy Quasi-Factorization Theorem**:
    Given probability measure `μ` on a compact product space `V → S`, two subsets `A, B ⊆ V`
    with conditional expectation operators `EA, EB` and `L¹ × L¹` covariance mixing with
    constant `0 ≤ ε < 1 / 2`, every strictly positive continuous `f` satisfies
    `Ent_μ(f) ≤ ((1 - ε) / (1 - 2 ε)) * ((Ent_μ(f) - Ent_μ(EA f)) + (Ent_μ(f) - Ent_μ(EB f)))`. -/
theorem cesi_two_set_quasi_factorization
    {V S : Type*} [Fintype V] [DecidableEq V]
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [MeasurableSpace (V → S)] [BorelSpace (V → S)]
    (μ : Measure (V → S)) [IsProbabilityMeasure μ]
    (A B : Finset V) (EA EB : ((V → S) → ℝ) → ((V → S) → ℝ)) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    (hmix : SatisfiesL1CovMixing μ A B ε)
    (hE : ∀ f : (V → S) → ℝ, Continuous f →
      Continuous (EA f) ∧ Continuous (EB f) ∧
      ((∀ x, 0 < f x) → (∀ x, 0 < EA f x) ∧ (∀ x, 0 < EB f x)) ∧
      (∀ x y, (∀ i ∉ A, x i = y i) → EA f x = EA f y) ∧
      (∀ x y, (∀ i ∉ B, x i = y i) → EB f x = EB f y) ∧
      (∫ x, EA f x ∂μ = ∫ x, f x ∂μ) ∧ (∫ x, EB f x ∂μ = ∫ x, f x ∂μ) ∧
      (∀ u, Continuous u → (∀ x y, (∀ i ∉ A, x i = y i) → u x = u y) →
        ∫ x, EA f x * u x ∂μ = ∫ x, f x * u x ∂μ) ∧
      (∀ v, Continuous v → (∀ x y, (∀ i ∉ B, x i = y i) → v x = v y) →
        ∫ x, EB f x * v x ∂μ = ∫ x, f x * v x ∂μ))
    (f : (V → S) → ℝ) (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    relEntropy μ f ≤
      ((1 - ε) / (1 - 2 * ε)) *
        ((relEntropy μ f - relEntropy μ (EA f)) + (relEntropy μ f - relEntropy μ (EB f))) := by
  rcases hE f hf_cont with
    ⟨hu_cont, hv_cont, huv_pos, hu_loc, hv_loc, hu_mean, hv_mean, hu_sa, hv_sa⟩
  obtain ⟨hu_pos, hv_pos⟩ := huv_pos hf_pos
  let u := EA f
  let v := EB f
  have hint_c : ∀ g : (V → S) → ℝ, Continuous g → Integrable g μ := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_int : Integrable f μ := hint_c f hf_cont
  have hu_int : Integrable u μ := hint_c u hu_cont
  have hv_int : Integrable v μ := hint_c v hv_cont
  set Z : ℝ := ∫ x, f x ∂μ
  have hZ_pos : 0 < Z := by
    obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    have hle : ∫ _x : V → S, f x₀ ∂μ ≤ Z :=
      integral_mono (integrable_const _) hf_int fun x => hmin (Set.mem_univ x)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hf_pos x₀) hle
  have hlogu_cont : Continuous (fun x => Real.log (u x)) :=
    Continuous.log hu_cont fun x => (hu_pos x).ne'
  have hlogv_cont : Continuous (fun x => Real.log (v x)) :=
    Continuous.log hv_cont fun x => (hv_pos x).ne'
  have hlogf_cont : Continuous (fun x => Real.log (f x)) :=
    Continuous.log hf_cont fun x => (hf_pos x).ne'
  have hu_log_eq : ∫ x, u x * Real.log (u x) ∂μ = ∫ x, f x * Real.log (u x) ∂μ :=
    hu_sa (fun x => Real.log (u x)) hlogu_cont fun x y hxy => by dsimp only [u]; rw [hu_loc x y hxy]
  have hv_log_eq : ∫ x, v x * Real.log (v x) ∂μ = ∫ x, f x * Real.log (v x) ∂μ :=
    hv_sa (fun x => Real.log (v x)) hlogv_cont fun x y hxy => by dsimp only [v]; rw [hv_loc x y hxy]
  -- Step 1: `Ent(u) + Ent(v) - Ent(f) = ∫ f log((u v) / (Z f)) ≤ (1 / Z) ∫ u v - Z`.
  have hstep1 : relEntropy μ u + relEntropy μ v - relEntropy μ f ≤
      Z⁻¹ * (∫ x, u x * v x ∂μ) - Z := by
    have hident : relEntropy μ u + relEntropy μ v - relEntropy μ f =
        ∫ x, f x * Real.log ((u x * v x) / (Z * f x)) ∂μ := by
      unfold relEntropy
      change ((∫ x, u x * Real.log (u x) ∂μ) - (∫ x, u x ∂μ) * Real.log (∫ x, u x ∂μ)) +
          ((∫ x, v x * Real.log (v x) ∂μ) - (∫ x, v x ∂μ) * Real.log (∫ x, v x ∂μ)) -
          ((∫ x, f x * Real.log (f x) ∂μ) - Z * Real.log Z) = _
      rw [hu_mean, hv_mean, hu_log_eq, hv_log_eq]
      have hpt : (fun x => f x * Real.log ((u x * v x) / (Z * f x))) =
          fun x => ((f x * Real.log (u x) + f x * Real.log (v x)) - f x * Real.log (f x)) -
            Real.log Z * f x := by
        funext x
        rw [Real.log_div (mul_pos (hu_pos x) (hv_pos x)).ne' (mul_pos hZ_pos (hf_pos x)).ne',
          Real.log_mul (hu_pos x).ne' (hv_pos x).ne',
          Real.log_mul hZ_pos.ne' (hf_pos x).ne']
        ring
      rw [hpt]
      have h1 : Integrable (fun x => f x * Real.log (u x)) μ := hint_c _ (hf_cont.mul hlogu_cont)
      have h2 : Integrable (fun x => f x * Real.log (v x)) μ := hint_c _ (hf_cont.mul hlogv_cont)
      have h3 : Integrable (fun x => f x * Real.log (f x)) μ := hint_c _ (hf_cont.mul hlogf_cont)
      have h4 : Integrable (fun x => Real.log Z * f x) μ := hf_int.const_mul (Real.log Z)
      have h12 : Integrable (fun x => f x * Real.log (u x) + f x * Real.log (v x)) μ := h1.add h2
      have h123 : Integrable (fun x => f x * Real.log (u x) + f x * Real.log (v x) -
          f x * Real.log (f x)) μ := h12.sub h3
      rw [integral_sub h123 h4, integral_sub h12 h3,
        integral_add h1 h2, integral_const_mul]
      change _ = _ - Real.log Z * Z
      ring
    rw [hident]
    have hpt_le : ∀ x, f x * Real.log ((u x * v x) / (Z * f x)) ≤
        Z⁻¹ * (u x * v x) - f x := by
      intro x
      have hpos_r : 0 < (u x * v x) / (Z * f x) :=
        div_pos (mul_pos (hu_pos x) (hv_pos x)) (mul_pos hZ_pos (hf_pos x))
      have hlog := Real.log_le_sub_one_of_pos hpos_r
      have hmul := mul_le_mul_of_nonneg_left hlog (hf_pos x).le
      have hsimp : f x * ((u x * v x) / (Z * f x) - 1) = Z⁻¹ * (u x * v x) - f x := by
        field_simp [hZ_pos.ne', (hf_pos x).ne']
      linarith
    have hcont_lhs : Continuous (fun x => f x * Real.log ((u x * v x) / (Z * f x))) :=
      hf_cont.mul (Continuous.log ((hu_cont.mul hv_cont).div (continuous_const.mul hf_cont)
        fun x => (mul_pos hZ_pos (hf_pos x)).ne')
        fun x => (div_pos (mul_pos (hu_pos x) (hv_pos x)) (mul_pos hZ_pos (hf_pos x))).ne')
    have hcont_rhs : Continuous (fun x => Z⁻¹ * (u x * v x) - f x) :=
      (continuous_const.mul (hu_cont.mul hv_cont)).sub hf_cont
    calc ∫ x, f x * Real.log ((u x * v x) / (Z * f x)) ∂μ
        ≤ ∫ x, (Z⁻¹ * (u x * v x) - f x) ∂μ :=
          integral_mono (hint_c _ hcont_lhs) (hint_c _ hcont_rhs) hpt_le
      _ = Z⁻¹ * (∫ x, u x * v x ∂μ) - Z := by
          have huv_int : Integrable (fun x => u x * v x) μ := hint_c _ (hu_cont.mul hv_cont)
          rw [integral_sub (huv_int.const_mul Z⁻¹) hf_int, integral_const_mul]
  -- Step 2: Apply `L¹ × L¹` covariance mixing + Sharp Pinsker + AM–GM to `(u / Z - 1, v / Z - 1)`.
  let u₀ : (V → S) → ℝ := fun x => u x / Z - 1
  let v₀ : (V → S) → ℝ := fun x => v x / Z - 1
  have hu₀_cont : Continuous u₀ := (hu_cont.div_const Z).sub continuous_const
  have hv₀_cont : Continuous v₀ := (hv_cont.div_const Z).sub continuous_const
  have hu₀_mean : ∫ x, u₀ x ∂μ = 0 := by
    dsimp only [u₀]
    rw [integral_sub (hu_int.div_const Z) (integrable_const 1), integral_div, hu_mean,
      integral_const, probReal_univ, one_smul, div_self hZ_pos.ne', sub_self]
  have hv₀_mean : ∫ x, v₀ x ∂μ = 0 := by
    dsimp only [v₀]
    rw [integral_sub (hv_int.div_const Z) (integrable_const 1), integral_div, hv_mean,
      integral_const, probReal_univ, one_smul, div_self hZ_pos.ne', sub_self]
  have hcov_eq : Z⁻¹ * (∫ x, u x * v x ∂μ) - Z = Z * (∫ x, u₀ x * v₀ x ∂μ) := by
    have hpt : (fun x => u₀ x * v₀ x) =
        fun x => ((Z⁻¹ * Z⁻¹) * (u x * v x) - Z⁻¹ * u x) - Z⁻¹ * v x + 1 := by
      funext x; dsimp only [u₀, v₀]; field_simp [hZ_pos.ne']; ring
    rw [hpt]
    have h1 : Integrable (fun x => (Z⁻¹ * Z⁻¹) * (u x * v x)) μ :=
      (hint_c _ (hu_cont.mul hv_cont)).const_mul (Z⁻¹ * Z⁻¹)
    have h2 : Integrable (fun x => Z⁻¹ * u x) μ := hu_int.const_mul Z⁻¹
    have h3 : Integrable (fun x => Z⁻¹ * v x) μ := hv_int.const_mul Z⁻¹
    have h12 : Integrable (fun x => (Z⁻¹ * Z⁻¹) * (u x * v x) - Z⁻¹ * u x) μ := h1.sub h2
    have h123 : Integrable (fun x => ((Z⁻¹ * Z⁻¹) * (u x * v x) - Z⁻¹ * u x) - Z⁻¹ * v x) μ :=
      h12.sub h3
    rw [integral_add h123 (integrable_const 1),
      integral_sub h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hu_mean, hv_mean]
    change _ = Z * ((Z⁻¹ * Z⁻¹) * (∫ x, u x * v x ∂μ) - Z⁻¹ * Z - Z⁻¹ * Z + 1)
    field_simp [hZ_pos.ne']
    ring
  have hmix_uv : |∫ x, u₀ x * v₀ x ∂μ| ≤ ε * (∫ x, |u₀ x| ∂μ) * (∫ x, |v₀ x| ∂μ) :=
    hmix u₀ v₀
      (fun x y hxy => by dsimp only [u₀, u]; rw [hu_loc x y hxy])
      (fun x y hxy => by dsimp only [v₀, v]; rw [hv_loc x y hxy])
      (hint_c u₀ hu₀_cont) (hint_c v₀ hv₀_cont) hu₀_mean hv₀_mean
  -- Pinsker on `u / Z` and `v / Z`.
  have hEnt_scale : ∀ (g : (V → S) → ℝ), Continuous g → (∀ x, 0 < g x) → ∫ x, g x ∂μ = Z →
      ∫ x, (g x / Z) * Real.log (g x / Z) ∂μ = Z⁻¹ * relEntropy μ g := by
    intro g hg hg_pos hg_mean
    have hpt : (fun x => (g x / Z) * Real.log (g x / Z)) =
        fun x => Z⁻¹ * (g x * Real.log (g x)) - (Z⁻¹ * Real.log Z) * g x := by
      funext x
      rw [Real.log_div (hg_pos x).ne' hZ_pos.ne']
      ring
    rw [hpt]
    have hg_int : Integrable g μ := hint_c g hg
    have hglog_int : Integrable (fun x => g x * Real.log (g x)) μ :=
      hint_c _ (hg.mul (Continuous.log hg fun x => (hg_pos x).ne'))
    rw [integral_sub (hglog_int.const_mul Z⁻¹) (hg_int.const_mul (Z⁻¹ * Real.log Z)),
      integral_const_mul, integral_const_mul, hg_mean]
    unfold relEntropy
    rw [hg_mean]
    ring
  have hpinsk_u : (∫ x, |u₀ x| ∂μ) ^ 2 ≤ 2 * (Z⁻¹ * relEntropy μ u) := by
    rw [← hEnt_scale u hu_cont hu_pos hu_mean]
    exact sharp_pinsker μ (fun x => u x / Z)
      (fun x => div_nonneg (hu_pos x).le hZ_pos.le)
      (hu_int.div_const Z)
      (hint_c _ ((hu_cont.div_const Z).mul (Continuous.log (hu_cont.div_const Z)
        fun x => (div_pos (hu_pos x) hZ_pos).ne')))
      (by rw [integral_div, hu_mean, div_self hZ_pos.ne'])
  have hpinsk_v : (∫ x, |v₀ x| ∂μ) ^ 2 ≤ 2 * (Z⁻¹ * relEntropy μ v) := by
    rw [← hEnt_scale v hv_cont hv_pos hv_mean]
    exact sharp_pinsker μ (fun x => v x / Z)
      (fun x => div_nonneg (hv_pos x).le hZ_pos.le)
      (hv_int.div_const Z)
      (hint_c _ ((hv_cont.div_const Z).mul (Continuous.log (hv_cont.div_const Z)
        fun x => (div_pos (hv_pos x) hZ_pos).ne')))
      (by rw [integral_div, hv_mean, div_self hZ_pos.ne'])
  have hAMGM : Z * ((∫ x, |u₀ x| ∂μ) * (∫ x, |v₀ x| ∂μ)) ≤ relEntropy μ u + relEntropy μ v := by
    have hsq : 2 * ((∫ x, |u₀ x| ∂μ) * (∫ x, |v₀ x| ∂μ)) ≤
        (∫ x, |u₀ x| ∂μ) ^ 2 + (∫ x, |v₀ x| ∂μ) ^ 2 := by
      nlinarith [sq_nonneg ((∫ x, |u₀ x| ∂μ) - (∫ x, |v₀ x| ∂μ))]
    have hsum : (∫ x, |u₀ x| ∂μ) * (∫ x, |v₀ x| ∂μ) ≤
        Z⁻¹ * (relEntropy μ u + relEntropy μ v) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hZ_pos.le
    have hcancel : Z * (Z⁻¹ * (relEntropy μ u + relEntropy μ v)) =
        relEntropy μ u + relEntropy μ v := by field_simp [hZ_pos.ne']
    rw [hcancel] at hmul
    exact hmul
  have hcov_le : Z * (∫ x, u₀ x * v₀ x ∂μ) ≤ ε * (relEntropy μ u + relEntropy μ v) := by
    calc Z * (∫ x, u₀ x * v₀ x ∂μ)
        ≤ Z * |∫ x, u₀ x * v₀ x ∂μ| := mul_le_mul_of_nonneg_left (le_abs_self _) hZ_pos.le
      _ ≤ Z * (ε * (∫ x, |u₀ x| ∂μ) * (∫ x, |v₀ x| ∂μ)) :=
          mul_le_mul_of_nonneg_left hmix_uv hZ_pos.le
      _ = ε * (Z * ((∫ x, |u₀ x| ∂μ) * (∫ x, |v₀ x| ∂μ))) := by ring
      _ ≤ ε * (relEntropy μ u + relEntropy μ v) := mul_le_mul_of_nonneg_left hAMGM hε0
  -- Step 3: Algebraic rearrangement `(1 - 2 ε) Ent(f) ≤ (1 - ε) ((Ent(f) - Ent(u)) + (Ent(f) - Ent(v)))`.
  have hcomb : (1 - ε) * (relEntropy μ u + relEntropy μ v) ≤ relEntropy μ f := by
    linarith [hstep1, hcov_eq, hcov_le]
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hkey : (1 - 2 * ε) * relEntropy μ f ≤
      (1 - ε) * ((relEntropy μ f - relEntropy μ u) + (relEntropy μ f - relEntropy μ v)) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h12]
  linarith

/-- **Radon–Nikodym `L^∞` Mixing Bridge**: on a product space `X₁ × X₂` with reference probability
    measures `λ₁, λ₂`, if a probability density `p(x, y) > 0` with marginals `p₁(x), p₂(y)` obeys
    `|p(x, y) / (p₁(x) * p₂(y)) - 1| ≤ ε`, then zero-mean integrable observables `u(x), v(y)`
    satisfy `|∬ u(x) v(y) p(x, y)| ≤ ε (∫ |u| p₁)(∫ |v| p₂)`. -/
lemma l1_cov_mixing_of_radon_nikodym_ratio
    {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [CompactSpace X₁] [Nonempty X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [Nonempty X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    (lam₁ : Measure X₁) [IsProbabilityMeasure lam₁]
    (lam₂ : Measure X₂) [IsProbabilityMeasure lam₂]
    (p : X₁ × X₂ → ℝ) (hp_cont : Continuous p) (hp_pos : ∀ z, 0 < p z)
    (p₁ : X₁ → ℝ) (hp₁_cont : Continuous p₁) (hp₁_pos : ∀ x, 0 < p₁ x)
    (hp₁_eq : ∀ x, p₁ x = ∫ y, p (x, y) ∂lam₂)
    (p₂ : X₂ → ℝ) (hp₂_cont : Continuous p₂) (hp₂_pos : ∀ y, 0 < p₂ y)
    (hp₂_eq : ∀ y, p₂ y = ∫ x, p (x, y) ∂lam₁)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hratio : ∀ x y, |p (x, y) / (p₁ x * p₂ y) - 1| ≤ ε)
    (u : X₁ → ℝ) (v : X₂ → ℝ)
    (hu_int : Integrable (fun x => p₁ x * u x) lam₁)
    (hv_int : Integrable (fun y => p₂ y * v y) lam₂)
    (hu_zero : ∫ x, p₁ x * u x ∂lam₁ = 0)
    (hv_zero : ∫ y, p₂ y * v y ∂lam₂ = 0)
    (huv_int : Integrable (fun z : X₁ × X₂ => p z * (u z.1 * v z.2)) (lam₁.prod lam₂)) :
    |∫ z : X₁ × X₂, p z * (u z.1 * v z.2) ∂(lam₁.prod lam₂)| ≤
      ε * (∫ x, p₁ x * |u x| ∂lam₁) * (∫ y, p₂ y * |v y| ∂lam₂) := by
  have _ := hp_cont; have _ := hp_pos; have _ := hp₁_cont; have _ := hp₂_cont
  have _ := hp₁_eq; have _ := hp₂_eq
  -- Product integral of `(p₁ x * u x) * (p₂ y * v y)` vanishes because `∫ p₁ u = 0`.
  have hprod_int : Integrable (fun z : X₁ × X₂ => (p₁ z.1 * u z.1) * (p₂ z.2 * v z.2)) (lam₁.prod lam₂) :=
    hu_int.mul_prod hv_int
  have hprod_zero : ∫ z : X₁ × X₂, (p₁ z.1 * u z.1) * (p₂ z.2 * v z.2) ∂(lam₁.prod lam₂) = 0 := by
    rw [MeasureTheory.integral_prod_mul (f := fun x => p₁ x * u x) (g := fun y => p₂ y * v y),
      hu_zero, zero_mul]
  have hsub_eq :
      ∫ z : X₁ × X₂, p z * (u z.1 * v z.2) ∂(lam₁.prod lam₂) =
        ∫ z : X₁ × X₂, (p z - p₁ z.1 * p₂ z.2) * (u z.1 * v z.2) ∂(lam₁.prod lam₂) := by
    have hpt : (fun z : X₁ × X₂ => (p z - p₁ z.1 * p₂ z.2) * (u z.1 * v z.2)) =
        fun z => p z * (u z.1 * v z.2) - (p₁ z.1 * u z.1) * (p₂ z.2 * v z.2) := by
      funext z; ring
    rw [hpt, integral_sub huv_int hprod_int, hprod_zero, sub_zero]
  rw [hsub_eq]
  have habs_prod_int : Integrable
      (fun z : X₁ × X₂ => ε * ((p₁ z.1 * |u z.1|) * (p₂ z.2 * |v z.2|))) (lam₁.prod lam₂) := by
    have hu_abs : Integrable (fun x => p₁ x * |u x|) lam₁ := by
      have h : (fun x => |p₁ x * u x|) = fun x => p₁ x * |u x| := by
        funext x; rw [abs_mul, abs_of_pos (hp₁_pos x)]
      exact h ▸ hu_int.abs
    have hv_abs : Integrable (fun y => p₂ y * |v y|) lam₂ := by
      have h : (fun y => |p₂ y * v y|) = fun y => p₂ y * |v y| := by
        funext y; rw [abs_mul, abs_of_pos (hp₂_pos y)]
      exact h ▸ hv_int.abs
    exact (hu_abs.mul_prod hv_abs).const_mul ε
  have hdiff_int : Integrable
      (fun z : X₁ × X₂ => (p z - p₁ z.1 * p₂ z.2) * (u z.1 * v z.2)) (lam₁.prod lam₂) := by
    have hpt : (fun z : X₁ × X₂ => (p z - p₁ z.1 * p₂ z.2) * (u z.1 * v z.2)) =
        fun z => p z * (u z.1 * v z.2) - (p₁ z.1 * u z.1) * (p₂ z.2 * v z.2) := by
      funext z; ring
    rw [hpt]
    exact huv_int.sub hprod_int
  calc |∫ z : X₁ × X₂, (p z - p₁ z.1 * p₂ z.2) * (u z.1 * v z.2) ∂(lam₁.prod lam₂)|
      ≤ ∫ z : X₁ × X₂, |(p z - p₁ z.1 * p₂ z.2) * (u z.1 * v z.2)| ∂(lam₁.prod lam₂) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun z : X₁ × X₂ => (p z - p₁ z.1 * p₂ z.2) * (u z.1 * v z.2))
    _ ≤ ∫ z : X₁ × X₂, ε * ((p₁ z.1 * |u z.1|) * (p₂ z.2 * |v z.2|)) ∂(lam₁.prod lam₂) := by
        refine integral_mono hdiff_int.abs habs_prod_int fun z => ?_
        have hden : 0 < p₁ z.1 * p₂ z.2 := mul_pos (hp₁_pos z.1) (hp₂_pos z.2)
        have hr := hratio z.1 z.2
        have hsub : |p z - p₁ z.1 * p₂ z.2| ≤ ε * (p₁ z.1 * p₂ z.2) := by
          have hrew : p z - p₁ z.1 * p₂ z.2 = (p z / (p₁ z.1 * p₂ z.2) - 1) * (p₁ z.1 * p₂ z.2) := by
            rw [sub_mul, div_mul_cancel₀ _ hden.ne', one_mul]
          rw [hrew, abs_mul, abs_of_pos hden]
          exact mul_le_mul_of_nonneg_right hr hden.le
        rw [abs_mul, abs_mul]
        calc |p z - p₁ z.1 * p₂ z.2| * (|u z.1| * |v z.2|)
            ≤ (ε * (p₁ z.1 * p₂ z.2)) * (|u z.1| * |v z.2|) :=
              mul_le_mul_of_nonneg_right hsub (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = ε * ((p₁ z.1 * |u z.1|) * (p₂ z.2 * |v z.2|)) := by ring
    _ = ε * ((∫ x, p₁ x * |u x| ∂lam₁) * (∫ y, p₂ y * |v y| ∂lam₂)) := by
        rw [integral_const_mul,
          MeasureTheory.integral_prod_mul (f := fun x => p₁ x * |u x|) (g := fun y => p₂ y * |v y|)]
    _ = ε * (∫ x, p₁ x * |u x| ∂lam₁) * (∫ y, p₂ y * |v y| ∂lam₂) := by ring

/-! ## 3. 4D Wilson Block Conditional Measures, DLR Tower, Holley–Stroock & Cut-Averaging -/

/-- Product Haar probability measure on a finite link block `R ⊆ Λ.boxLinks`. -/
def blockHaarMeasure (N : ℕ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks) :
    Measure ({l : Λ.boxLinks // l ∈ R} → SUN N) :=
  Measure.pi (fun _ : {l : Λ.boxLinks // l ∈ R} => SUNHaar.sunHaarMeasure N)

instance instIsProbabilityMeasure_blockHaarMeasure (N : ℕ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) :
    IsProbabilityMeasure (blockHaarMeasure N Λ R) := by
  unfold blockHaarMeasure
  infer_instance

/-- Normalized Radon–Nikodym density of the conditional 4D Wilson Gibbs measure on block `R`
    given exterior configuration `η : FiniteBoxConfig N Λ`. -/
def blockWilsonDensity (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    (η : FiniteBoxConfig N Λ) (u_R : {l : Λ.boxLinks // l ∈ R} → SUN N) : ℝ :=
  (WilsonDobrushinGap4D.blockWilsonZ β Λ R η)⁻¹ *
    WilsonDobrushinGap4D.blockWilsonWeight β Λ R η u_R

/-- Conditional 4D Wilson Gibbs probability measure on block `R ⊆ Λ.boxLinks` with
    exterior boundary condition `η`. -/
def blockWilsonMeasure (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    (η : FiniteBoxConfig N Λ) : Measure ({l : Λ.boxLinks // l ∈ R} → SUN N) :=
  (blockHaarMeasure N Λ R).withDensity (fun u_R => ENNReal.ofReal (blockWilsonDensity N β Λ R η u_R))

lemma continuous_blockWilsonDensity (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    (η : FiniteBoxConfig N Λ) :
    Continuous (blockWilsonDensity N β Λ R η) :=
  continuous_const.mul (WilsonDobrushinGap4D.continuous_blockWilsonWeight_snd β Λ R η)

lemma blockWilsonDensity_pos (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    (η : FiniteBoxConfig N Λ) (u_R : {l : Λ.boxLinks // l ∈ R} → SUN N) :
    0 < blockWilsonDensity N β Λ R η u_R :=
  mul_pos (inv_pos.mpr (WilsonDobrushinGap4D.blockWilsonZ_pos β Λ R η))
    (WilsonDobrushinGap4D.blockWilsonWeight_pos β Λ R η u_R)

lemma blockWilsonDensity_nonneg (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    (η : FiniteBoxConfig N Λ) (u_R : {l : Λ.boxLinks // l ∈ R} → SUN N) :
    0 ≤ blockWilsonDensity N β Λ R η u_R :=
  (blockWilsonDensity_pos N β Λ R η u_R).le

lemma integral_blockWilsonDensity_eq_one (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    (η : FiniteBoxConfig N Λ) :
    ∫ u_R, blockWilsonDensity N β Λ R η u_R ∂(blockHaarMeasure N Λ R) = 1 := by
  unfold blockWilsonDensity
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (WilsonDobrushinGap4D.blockWilsonZ_pos β Λ R η).ne'

instance instIsProbabilityMeasure_blockWilsonMeasure (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) (η : FiniteBoxConfig N Λ) :
    IsProbabilityMeasure (blockWilsonMeasure N β Λ R η) where
  measure_univ := by
    unfold blockWilsonMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (SUNHaarPoincareTensor.integrable_of_continuous_prod (continuous_blockWilsonDensity N β Λ R η))
        (Eventually.of_forall (blockWilsonDensity_nonneg N β Λ R η)),
      integral_blockWilsonDensity_eq_one, ENNReal.ofReal_one]

/-- Exact Radon–Nikodym integral identity for `blockWilsonMeasure N β Λ R η`. -/
theorem integral_blockWilsonMeasure_eq_density (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) (η : FiniteBoxConfig N Λ)
    (f : ({l : Λ.boxLinks // l ∈ R} → SUN N) → ℝ) :
    ∫ u_R, f u_R ∂(blockWilsonMeasure N β Λ R η) =
      ∫ u_R, blockWilsonDensity N β Λ R η u_R * f u_R ∂(blockHaarMeasure N Λ R) := by
  unfold blockWilsonMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun u_R => ENNReal.ofReal (blockWilsonDensity N β Λ R η u_R))
    (ENNReal.continuous_ofReal.comp (continuous_blockWilsonDensity N β Λ R η)).measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun u_R => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (blockWilsonDensity_nonneg N β Λ R η u_R), smul_eq_mul]

/-- Exact identification of `blockWilsonMeasure` integrals with `WilsonDobrushinGap4D.wilsonBlockCond`. -/
theorem integral_blockWilsonMeasure_paste_eq (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) (η : FiniteBoxConfig N Λ) (f : FiniteBoxConfig N Λ → ℝ) :
    ∫ u_R, f (WilsonDobrushinGap4D.pasteBlock R η u_R) ∂(blockWilsonMeasure N β Λ R η) =
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ R f η := by
  rw [integral_blockWilsonMeasure_eq_density]
  unfold blockWilsonDensity WilsonDobrushinGap4D.wilsonBlockCond blockHaarMeasure
  have hmul : (fun u_R : {l : Λ.boxLinks // l ∈ R} → SUN N =>
      (WilsonDobrushinGap4D.blockWilsonZ β Λ R η)⁻¹ *
        WilsonDobrushinGap4D.blockWilsonWeight β Λ R η u_R *
        f (WilsonDobrushinGap4D.pasteBlock R η u_R)) =
      fun u_R => (WilsonDobrushinGap4D.blockWilsonZ β Λ R η)⁻¹ *
        (WilsonDobrushinGap4D.blockWilsonWeight β Λ R η u_R *
          f (WilsonDobrushinGap4D.pasteBlock R η u_R)) := by
    funext u_R; ring
  rw [hmul, integral_const_mul]

/-- Conditional relative entropy on block `R ⊆ Λ.boxLinks` as a function of exterior configuration `η`. -/
def blockWilsonEntropy (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) (η : FiniteBoxConfig N Λ) : ℝ :=
  WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (fun U => f U * Real.log (f U)) η -
    WilsonDobrushinGap4D.wilsonBlockCond N β Λ R f η *
      Real.log (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R f η)

lemma blockWilsonEntropy_eq_relEntropy (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) (f : FiniteBoxConfig N Λ → ℝ) (η : FiniteBoxConfig N Λ) :
    blockWilsonEntropy N β Λ R f η =
      relEntropy (blockWilsonMeasure N β Λ R η)
        (fun u_R => f (WilsonDobrushinGap4D.pasteBlock R η u_R)) := by
  unfold blockWilsonEntropy relEntropy
  rw [← integral_blockWilsonMeasure_paste_eq N β Λ R η (fun U => f U * Real.log (f U)),
    ← integral_blockWilsonMeasure_paste_eq N β Λ R η f]

lemma continuous_blockWilsonEntropy (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) :
    Continuous (blockWilsonEntropy N β Λ R f) := by
  unfold blockWilsonEntropy
  exact (WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ R
      (Real.continuous_mul_log.comp hf)).sub
    (Real.continuous_mul_log.comp (WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ R hf))

lemma wilsonBlockCond_pos (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) (hf_pos : ∀ U, 0 < f U)
    (η : FiniteBoxConfig N Λ) :
    0 < WilsonDobrushinGap4D.wilsonBlockCond N β Λ R f η := by
  rw [← integral_blockWilsonMeasure_paste_eq]
  have hc : Continuous (fun u_R => f (WilsonDobrushinGap4D.pasteBlock R η u_R)) :=
    hf.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η)
  obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hle : ∫ _u_R : {l : Λ.boxLinks // l ∈ R} → SUN N,
        f (WilsonDobrushinGap4D.pasteBlock R η u₀) ∂(blockWilsonMeasure N β Λ R η) ≤
      ∫ u_R, f (WilsonDobrushinGap4D.pasteBlock R η u_R) ∂(blockWilsonMeasure N β Λ R η) :=
    integral_mono (integrable_const _)
      (SUNHaarPoincareTensor.integrable_of_continuous_prod hc)
      (fun u_R => hmin (Set.mem_univ u_R))
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (hf_pos _) hle

lemma blockWilsonEntropy_nonneg (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) (hf_pos : ∀ U, 0 < f U)
    (η : FiniteBoxConfig N Λ) :
    0 ≤ blockWilsonEntropy N β Λ R f η := by
  rw [blockWilsonEntropy_eq_relEntropy]
  exact relEntropy_nonneg_of_pos (blockWilsonMeasure N β Λ R η)
    (hf.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η))
    (fun u_R => hf_pos _)

lemma blockWilsonEntropy_empty (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (f : FiniteBoxConfig N Λ → ℝ) (η : FiniteBoxConfig N Λ) :
    blockWilsonEntropy N β Λ ∅ f η = 0 := by
  rw [blockWilsonEntropy_eq_relEntropy]
  unfold relEntropy
  have hpaste : ∀ u_R : {l : Λ.boxLinks // l ∈ (∅ : Finset Λ.boxLinks)} → SUN N,
      WilsonDobrushinGap4D.pasteBlock ∅ η u_R = η := by
    intro u_R; funext l; simp [WilsonDobrushinGap4D.pasteBlock]
  simp_rw [hpaste]
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul, sub_self]

lemma wilsonBlockCond_congr_outside (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (B : Finset Λ.boxLinks)
    (f : FiniteBoxConfig N Λ → ℝ) {U V : FiniteBoxConfig N Λ}
    (h : ∀ l : Λ.boxLinks, l ∉ B → U l = V l) :
    WilsonDobrushinGap4D.wilsonBlockCond N β Λ B f U =
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ B f V := by
  have hp : ∀ u_B, WilsonDobrushinGap4D.pasteBlock B U u_B =
      WilsonDobrushinGap4D.pasteBlock B V u_B :=
    WilsonDobrushinGap4D.pasteBlock_congr_outside B h
  unfold WilsonDobrushinGap4D.wilsonBlockCond WilsonDobrushinGap4D.blockWilsonZ
    WilsonDobrushinGap4D.blockWilsonWeight
  simp_rw [hp]

lemma wilsonBlockCond_mono (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    {f g : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ U, f U ≤ g U) (η : FiniteBoxConfig N Λ) :
    WilsonDobrushinGap4D.wilsonBlockCond N β Λ R f η ≤
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ R g η := by
  rw [← integral_blockWilsonMeasure_paste_eq, ← integral_blockWilsonMeasure_paste_eq]
  exact integral_mono
    (SUNHaarPoincareTensor.integrable_of_continuous_prod
      (hf.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η)))
    (SUNHaarPoincareTensor.integrable_of_continuous_prod
      (hg.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η)))
    (fun u_R => hle _)

lemma wilsonBlockCond_add (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    {f g : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (η : FiniteBoxConfig N Λ) :
    WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (fun U => f U + g U) η =
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ R f η +
        WilsonDobrushinGap4D.wilsonBlockCond N β Λ R g η := by
  rw [← integral_blockWilsonMeasure_paste_eq, ← integral_blockWilsonMeasure_paste_eq,
    ← integral_blockWilsonMeasure_paste_eq]
  exact integral_add
    (SUNHaarPoincareTensor.integrable_of_continuous_prod
      (hf.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η)))
    (SUNHaarPoincareTensor.integrable_of_continuous_prod
      (hg.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η)))

lemma wilsonBlockCond_const_mul (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    (c : ℝ) (f : FiniteBoxConfig N Λ → ℝ) (η : FiniteBoxConfig N Λ) :
    WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (fun U => c * f U) η =
      c * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R f η := by
  rw [← integral_blockWilsonMeasure_paste_eq, ← integral_blockWilsonMeasure_paste_eq]
  exact integral_const_mul c _

lemma wilsonBlockCond_finset_sum {ι : Type*} (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) (s : Finset ι) (f : ι → FiniteBoxConfig N Λ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) (η : FiniteBoxConfig N Λ) :
    WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (fun U => ∑ i ∈ s, f i U) η =
      ∑ i ∈ s, WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (f i) η := by
  simp_rw [← integral_blockWilsonMeasure_paste_eq]
  exact integral_finset_sum s fun i hi =>
    SUNHaarPoincareTensor.integrable_of_continuous_prod
      ((hf i hi).comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η))

/-- Helper: `MeasurePreserving` for `splitPredEquiv.symm` independent of the `Fintype` instance
    chosen on the predicate subtypes. -/
private lemma measurePreserving_splitPred_subtype {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (p : V → Prop) [DecidablePred p]
    [inst1 : Fintype {i : V // p i}] [inst2 : Fintype {i : V // ¬ p i}] :
    MeasurePreserving (PolymerCluster.splitPredEquiv (α := SUN N) p).symm
      ((@Measure.pi {i : V // p i} (fun _ => SUN N) inst1 _ (fun _ => SUNHaar.sunHaarMeasure N)).prod
       (@Measure.pi {i : V // ¬ p i} (fun _ => SUN N) inst2 _ (fun _ => SUNHaar.sunHaarMeasure N)))
      (Measure.pi (fun _ : V => SUNHaar.sunHaarMeasure N)) := by
  have h1 : inst1 = Subtype.fintype p := Subsingleton.elim _ _
  have h2 : inst2 = Subtype.fintype (fun i => ¬ p i) := Subsingleton.elim _ _
  subst h1; subst h2
  exact PolymerCluster.measurePreserving_splitPredEquiv_symm (SUNHaar.sunHaarMeasure N) p

/-- **Exact DLR Tower Identity for Nested Blocks `A ⊆ R`**:
    for any continuous `f` and any continuous `u` depending only on links outside `A`,
    `E_R[E_A[f] * u] = E_R[f * u]` under every exterior boundary condition `η`. -/
theorem wilsonBlockCond_tower (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    {A R : Finset Λ.boxLinks} (hAR : A ⊆ R)
    {f u : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) (hu : Continuous u)
    (hu_loc : ∀ U V : FiniteBoxConfig N Λ, (∀ l : Λ.boxLinks, l ∉ A → U l = V l) → u U = u V)
    (η : FiniteBoxConfig N Λ) :
    WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
        (fun U => WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f U * u U) η =
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (fun U => f U * u U) η := by
  unfold WilsonDobrushinGap4D.wilsonBlockCond
  congr 1
  let V_R := {l : Λ.boxLinks // l ∈ R}
  let p : V_R → Prop := fun l => l.1 ∈ A
  let V_A' := {l : V_R // p l}
  let V_O' := {l : V_R // ¬ p l}
  let V_A := {l : Λ.boxLinks // l ∈ A}
  let eP := PolymerCluster.splitPredEquiv (α := SUN N) p
  let idxA : V_A' ≃ V_A :=
    { toFun := fun l => ⟨l.1.1, l.2⟩
      invFun := fun l => ⟨⟨l.1, hAR l.2⟩, l.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eA := DobrushinUniqueness.reindexPiEquiv (α := SUN N) idxA
  let μA' := Measure.pi (fun _ : V_A' => SUNHaar.sunHaarMeasure N)
  let μA := Measure.pi (fun _ : V_A => SUNHaar.sunHaarMeasure N)
  let μO' := Measure.pi (fun _ : V_O' => SUNHaar.sunHaarMeasure N)
  have hmpP := measurePreserving_splitPred_subtype (N := N) p
  have hmpA := DobrushinUniqueness.measurePreserving_reindexPiEquiv_symm (SUNHaar.sunHaarMeasure N) idxA
  have heP_cont : Continuous eP.symm := DobrushinUniqueness.continuous_splitPredEquiv_symm
  have heA_symm_cont : Continuous eA.symm :=
    continuous_pi fun l => continuous_apply (idxA l)
  let Φ : (V_A' → SUN N) × (V_O' → SUN N) → FiniteBoxConfig N Λ :=
    fun z => WilsonDobrushinGap4D.pasteBlock R η (eP.symm z)
  have hΦ_cont : Continuous Φ :=
    (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η).comp heP_cont
  have hw_cont : Continuous (fun z : (V_A' → SUN N) × (V_O' → SUN N) =>
      WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (eP.symm z)) :=
    (WilsonDobrushinGap4D.continuous_blockWilsonWeight_snd β Λ R η).comp heP_cont
  have hint_lhs : Integrable (fun z : (V_A' → SUN N) × (V_O' → SUN N) =>
      WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (eP.symm z) *
        (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f (Φ z) * u (Φ z))) (μA'.prod μO') :=
    DobrushinUniqueness.integrable_of_cont (hw_cont.mul
      (((WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ A hf).comp hΦ_cont).mul
        (hu.comp hΦ_cont)))
  have hint_rhs : Integrable (fun z : (V_A' → SUN N) × (V_O' → SUN N) =>
      WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (eP.symm z) *
        (f (Φ z) * u (Φ z))) (μA'.prod μO') :=
    DobrushinUniqueness.integrable_of_cont (hw_cont.mul ((hf.comp hΦ_cont).mul (hu.comp hΦ_cont)))
  change (∫ u_R : V_R → SUN N, WilsonDobrushinGap4D.blockWilsonWeight β Λ R η u_R *
        (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f (WilsonDobrushinGap4D.pasteBlock R η u_R) *
          u (WilsonDobrushinGap4D.pasteBlock R η u_R))
        ∂(Measure.pi fun _ : V_R => SUNHaar.sunHaarMeasure N)) =
      ∫ u_R : V_R → SUN N, WilsonDobrushinGap4D.blockWilsonWeight β Λ R η u_R *
        (f (WilsonDobrushinGap4D.pasteBlock R η u_R) * u (WilsonDobrushinGap4D.pasteBlock R η u_R))
        ∂(Measure.pi fun _ : V_R => SUNHaar.sunHaarMeasure N)
  rw [← hmpP.integral_comp' (fun u_R => WilsonDobrushinGap4D.blockWilsonWeight β Λ R η u_R *
        (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f (WilsonDobrushinGap4D.pasteBlock R η u_R) *
          u (WilsonDobrushinGap4D.pasteBlock R η u_R))),
      ← hmpP.integral_comp' (fun u_R => WilsonDobrushinGap4D.blockWilsonWeight β Λ R η u_R *
        (f (WilsonDobrushinGap4D.pasteBlock R η u_R) * u (WilsonDobrushinGap4D.pasteBlock R η u_R))),
      integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs]
  refine integral_congr_ae (Eventually.of_forall fun u_O => ?_)
  change (∫ u_A', WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (eP.symm (u_A', u_O)) *
        (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f (Φ (u_A', u_O)) * u (Φ (u_A', u_O))) ∂μA') =
      ∫ u_A', WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (eP.symm (u_A', u_O)) *
        (f (Φ (u_A', u_O)) * u (Φ (u_A', u_O))) ∂μA'
  rw [← hmpA.integral_comp' (fun u_A' =>
        WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (eP.symm (u_A', u_O)) *
          (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f (Φ (u_A', u_O)) * u (Φ (u_A', u_O)))),
      ← hmpA.integral_comp' (fun u_A' =>
        WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (eP.symm (u_A', u_O)) *
          (f (Φ (u_A', u_O)) * u (Φ (u_A', u_O))))]
  set U₀ : FiniteBoxConfig N Λ := Φ (eA.symm (fun _ => 1), u_O)
  have hpaste_eq : ∀ u_A : V_A → SUN N,
      Φ (eA.symm u_A, u_O) = WilsonDobrushinGap4D.pasteBlock A U₀ u_A := by
    intro u_A; funext l
    dsimp only [Φ, U₀, WilsonDobrushinGap4D.pasteBlock, eP, PolymerCluster.splitPredEquiv,
      eA, DobrushinUniqueness.reindexPiEquiv, idxA, p]
    by_cases hlA : l ∈ A
    · have hlR : l ∈ R := hAR hlA
      simp [hlA, hlR]
    · by_cases hlR : l ∈ R <;> simp [hlA, hlR]
  have hagree_out : ∀ u_A : V_A → SUN N, ∀ l : Λ.boxLinks, l ∉ A →
      Φ (eA.symm u_A, u_O) l = U₀ l := by
    intro u_A l hlA
    rw [hpaste_eq u_A]
    simp [WilsonDobrushinGap4D.pasteBlock, hlA]
  set P_out := (WilsonDobrushinGap4D.blockPlaquettes Λ R).filter
    (fun q => ¬ ∃ l ∈ A, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks q)
  set W_out : ℝ := DobrushinUniqueness.plaqSetWeight β Λ P_out U₀
  have hweight_split : ∀ u_A : V_A → SUN N,
      WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (eP.symm (eA.symm u_A, u_O)) =
        W_out * WilsonDobrushinGap4D.blockWilsonWeight β Λ A U₀ u_A := by
    intro u_A
    unfold WilsonDobrushinGap4D.blockWilsonWeight DobrushinUniqueness.plaqSetWeight wilsonAction
    change Real.exp (-(β * ∑ q ∈ WilsonDobrushinGap4D.blockPlaquettes Λ R,
        wilsonPlaquetteDensity (extendBoxConfig (Φ (eA.symm u_A, u_O))) q)) =
      Real.exp (-(β * ∑ q ∈ P_out, wilsonPlaquetteDensity (extendBoxConfig U₀) q)) *
      Real.exp (-(β * ∑ q ∈ WilsonDobrushinGap4D.blockPlaquettes Λ A,
        wilsonPlaquetteDensity (extendBoxConfig (WilsonDobrushinGap4D.pasteBlock A U₀ u_A)) q))
    rw [← Real.exp_add]
    apply congrArg Real.exp
    have hfilt_eq : (WilsonDobrushinGap4D.blockPlaquettes Λ R).filter
        (fun q => ∃ l ∈ A, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks q) =
        WilsonDobrushinGap4D.blockPlaquettes Λ A := by
      ext q
      simp only [WilsonDobrushinGap4D.blockPlaquettes, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hq, _⟩, hA⟩; exact ⟨hq, hA⟩
      · rintro ⟨hq, ⟨l, hlA, hlp⟩⟩; exact ⟨⟨hq, ⟨l, hAR hlA, hlp⟩⟩, ⟨l, hlA, hlp⟩⟩
    have hsplit_sum := (Finset.sum_filter_add_sum_filter_not
      (WilsonDobrushinGap4D.blockPlaquettes Λ R)
      (fun q => ∃ l ∈ A, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks q)
      (fun q => wilsonPlaquetteDensity (extendBoxConfig (Φ (eA.symm u_A, u_O))) q)).symm
    rw [hfilt_eq] at hsplit_sum
    have hout_eq : ∑ q ∈ P_out, wilsonPlaquetteDensity (extendBoxConfig (Φ (eA.symm u_A, u_O))) q =
        ∑ q ∈ P_out, wilsonPlaquetteDensity (extendBoxConfig U₀) q := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hnot : ¬ ∃ l ∈ A, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks q :=
        (Finset.mem_filter.mp hq).2
      refine DobrushinUniqueness.wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
      unfold extendBoxConfig
      by_cases hlb : l ∈ Λ.boxLinks
      · simp only [hlb, ↓reduceDIte]
        have hlA : (⟨l, hlb⟩ : Λ.boxLinks) ∉ A := fun hmem => hnot ⟨⟨l, hlb⟩, hmem, hl⟩
        exact hagree_out u_A ⟨l, hlb⟩ hlA
      · simp [hlb]
    have hin_eq : ∑ q ∈ WilsonDobrushinGap4D.blockPlaquettes Λ A,
          wilsonPlaquetteDensity (extendBoxConfig (Φ (eA.symm u_A, u_O))) q =
        ∑ q ∈ WilsonDobrushinGap4D.blockPlaquettes Λ A,
          wilsonPlaquetteDensity (extendBoxConfig (WilsonDobrushinGap4D.pasteBlock A U₀ u_A)) q := by
      simp_rw [hpaste_eq u_A]
    rw [hsplit_sum, hout_eq, hin_eq]
    ring
  have h1 : ∀ u_A : V_A → SUN N,
      WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (eP.symm (eA.symm u_A, u_O)) *
        (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f (Φ (eA.symm u_A, u_O)) *
          u (Φ (eA.symm u_A, u_O))) =
      (W_out * WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f U₀ * u U₀) *
        WilsonDobrushinGap4D.blockWilsonWeight β Λ A U₀ u_A := by
    intro u_A
    rw [hweight_split u_A,
      wilsonBlockCond_congr_outside N β Λ A f (hagree_out u_A),
      hu_loc _ _ (hagree_out u_A)]
    ring
  have h2 : ∀ u_A : V_A → SUN N,
      WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (eP.symm (eA.symm u_A, u_O)) *
        (f (Φ (eA.symm u_A, u_O)) * u (Φ (eA.symm u_A, u_O))) =
      (W_out * u U₀) *
        (WilsonDobrushinGap4D.blockWilsonWeight β Λ A U₀ u_A *
          f (WilsonDobrushinGap4D.pasteBlock A U₀ u_A)) := by
    intro u_A
    rw [hweight_split u_A, hu_loc _ _ (hagree_out u_A), hpaste_eq u_A]
    ring
  trans ∫ u_A : V_A → SUN N,
      (W_out * WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f U₀ * u U₀) *
        WilsonDobrushinGap4D.blockWilsonWeight β Λ A U₀ u_A ∂μA
  · exact integral_congr_ae (Eventually.of_forall h1)
  symm
  trans ∫ u_A : V_A → SUN N,
      (W_out * u U₀) *
        (WilsonDobrushinGap4D.blockWilsonWeight β Λ A U₀ u_A *
          f (WilsonDobrushinGap4D.pasteBlock A U₀ u_A)) ∂μA
  · exact integral_congr_ae (Eventually.of_forall h2)
  symm
  rw [integral_const_mul, integral_const_mul]
  change (W_out * WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f U₀ * u U₀) *
      WilsonDobrushinGap4D.blockWilsonZ β Λ A U₀ = _
  unfold WilsonDobrushinGap4D.wilsonBlockCond
  have hZne : WilsonDobrushinGap4D.blockWilsonZ β Λ A U₀ ≠ 0 :=
    (WilsonDobrushinGap4D.blockWilsonZ_pos β Λ A U₀).ne'
  dsimp only [μA, V_A]
  field_simp [hZne]

/-- Specialization of the DLR tower identity: `E_R[E_A[f]] = E_R[f]` for `A ⊆ R`. -/
lemma wilsonBlockCond_tower_one (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    {A R : Finset Λ.boxLinks} (hAR : A ⊆ R)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) (η : FiniteBoxConfig N Λ) :
    WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
        (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f) η =
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ R f η := by
  have h := wilsonBlockCond_tower N β Λ hAR hf (u := fun _ => (1 : ℝ)) continuous_const (fun _ _ _ => rfl) η
  simpa only [mul_one] using h

/-- **Exact Conditional Entropy Chain Rule**: for `A ⊆ R` and continuous `f`,
    `Ent_R(f) - Ent_R(E_A f) = E_R[Ent_A(f)]`. -/
theorem blockWilsonEntropy_sub_eq_cond (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    {A R : Finset Λ.boxLinks} (hAR : A ⊆ R)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) (η : FiniteBoxConfig N Λ) :
    blockWilsonEntropy N β Λ R f η -
        blockWilsonEntropy N β Λ R (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f) η =
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ A f) η := by
  unfold blockWilsonEntropy
  have h1 := wilsonBlockCond_tower_one N β Λ hAR hf η
  have h2 := wilsonBlockCond_tower_one N β Λ hAR (f := fun V => f V * Real.log (f V))
    (Real.continuous_mul_log.comp hf) η
  have hc1 := WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ A (Real.continuous_mul_log.comp hf)
  have hc2 := Real.continuous_mul_log.comp (WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ A hf)
  have hsub : WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
      (fun U => WilsonDobrushinGap4D.wilsonBlockCond N β Λ A (fun V => f V * Real.log (f V)) U -
        WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f U *
          Real.log (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f U)) η =
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
        (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A (fun V => f V * Real.log (f V))) η -
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
        (fun U => WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f U *
          Real.log (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f U)) η := by
    rw [← integral_blockWilsonMeasure_paste_eq, ← integral_blockWilsonMeasure_paste_eq,
      ← integral_blockWilsonMeasure_paste_eq]
    exact integral_sub
      (SUNHaarPoincareTensor.integrable_of_continuous_prod
        (hc1.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η)))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod
        (hc2.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η)))
  rw [hsub, h1, h2]
  ring

/-- At the full box `R = Finset.univ`, `blockPlaquettes Λ Finset.univ = Λ.boxPlaquettes`. -/
lemma blockPlaquettes_univ (Λ : SymmetricBox) :
    WilsonDobrushinGap4D.blockPlaquettes Λ Finset.univ = Λ.boxPlaquettes := by
  ext p
  simp only [WilsonDobrushinGap4D.blockPlaquettes, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.1
  · intro hp
    refine ⟨hp, ?_⟩
    have hl : (⟨p.site, p.dir1⟩ : Link) ∈ LatticeAnimals.plaquetteBoundaryLinks p := by
      simp [LatticeAnimals.plaquetteBoundaryLinks]
    have hl_box : (⟨p.site, p.dir1⟩ : Link) ∈ Λ.boxLinks :=
      DobrushinUniqueness.plaquetteBoundaryLinks_subset_boxLinks Λ hp hl
    exact ⟨⟨⟨p.site, p.dir1⟩, hl_box⟩, hl⟩

/-- At the full box `R = Finset.univ`, `wilsonBlockCond` equals the global `boxWilsonMeasure` integral. -/
theorem wilsonBlockCond_univ_eq (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (f : FiniteBoxConfig N Λ → ℝ) (η : FiniteBoxConfig N Λ) :
    WilsonDobrushinGap4D.wilsonBlockCond N β Λ Finset.univ f η =
      ∫ U : FiniteBoxConfig N Λ, f U ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) := by
  rw [ZegarlinskiDobrushinLSI.integral_boxWilsonMeasure_eq]
  unfold WilsonDobrushinGap4D.wilsonBlockCond WilsonDobrushinGap4D.blockWilsonZ
    ZegarlinskiDobrushinLSI.boxHaarMeasure boxWilsonPartitionFn
  let eIdx : {l : Λ.boxLinks // l ∈ (Finset.univ : Finset Λ.boxLinks)} ≃ Λ.boxLinks :=
    { toFun := Subtype.val
      invFun := fun l => ⟨l, Finset.mem_univ l⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  let ep := DobrushinUniqueness.reindexPiEquiv (α := SUN N) eIdx
  have hmp := DobrushinUniqueness.measurePreserving_reindexPiEquiv_symm (SUNHaar.sunHaarMeasure N) eIdx
  have hpaste_eq : ∀ U : FiniteBoxConfig N Λ,
      WilsonDobrushinGap4D.pasteBlock Finset.univ η (ep.symm U) = U := by
    intro U; funext l; simp [WilsonDobrushinGap4D.pasteBlock]; rfl
  have hw_eq : ∀ U : FiniteBoxConfig N Λ,
      WilsonDobrushinGap4D.blockWilsonWeight β Λ Finset.univ η (ep.symm U) =
        boxWilsonWeight β Λ U := by
    intro U
    unfold WilsonDobrushinGap4D.blockWilsonWeight DobrushinUniqueness.plaqSetWeight boxWilsonWeight
    rw [blockPlaquettes_univ Λ, hpaste_eq U]
  have hZ : ∫ u_B : {l : Λ.boxLinks // l ∈ (Finset.univ : Finset Λ.boxLinks)} → SUN N,
      WilsonDobrushinGap4D.blockWilsonWeight β Λ Finset.univ η u_B
        ∂(Measure.pi (fun _ => SUNHaar.sunHaarMeasure N)) =
      ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
    rw [← hmp.integral_comp']
    exact integral_congr_ae (Eventually.of_forall hw_eq)
  have hnum : ∫ u_B : {l : Λ.boxLinks // l ∈ (Finset.univ : Finset Λ.boxLinks)} → SUN N,
      WilsonDobrushinGap4D.blockWilsonWeight β Λ Finset.univ η u_B *
        f (WilsonDobrushinGap4D.pasteBlock Finset.univ η u_B)
        ∂(Measure.pi (fun _ => SUNHaar.sunHaarMeasure N)) =
      ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * f U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
    rw [← hmp.integral_comp']
    exact integral_congr_ae (Eventually.of_forall fun U => by dsimp only; rw [hw_eq U, hpaste_eq U])
  rw [hZ, hnum]

/-- At the full box `R = Finset.univ`, `blockWilsonEntropy` equals `SUNHaarPoincareTensor.boxEntropy`. -/
theorem blockWilsonEntropy_univ_eq (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (f : FiniteBoxConfig N Λ → ℝ) (η : FiniteBoxConfig N Λ) :
    blockWilsonEntropy N β Λ Finset.univ f η =
      SUNHaarPoincareTensor.boxEntropy N Λ (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) f := by
  unfold blockWilsonEntropy SUNHaarPoincareTensor.boxEntropy
  rw [wilsonBlockCond_univ_eq, wilsonBlockCond_univ_eq]

/-- Block carré du champ `Γ_R(g)(U) = ∑_{l ∈ R} ∑_a (D_{l,a} g(U))²`. -/
def blockGamma (N : ℕ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    (g : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  ∑ l ∈ R, ∑ a : ChatterjeeRecursion.GellMannIndex N,
    (SUNHaarPoincareTensor.boxDeriv N Λ l a g U) ^ 2

lemma blockGamma_nonneg (N : ℕ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    (g : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) :
    0 ≤ blockGamma N Λ R g U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_blockGamma (N : ℕ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks)
    {g : FiniteBoxConfig N Λ → ℝ} (hg : SUNHaarPoincareTensor.IsBoxC1 N Λ g) :
    Continuous (blockGamma N Λ R g) :=
  continuous_finset_sum R fun l _ =>
    continuous_finset_sum Finset.univ fun a _ => (hg.2 l a).1.pow 2

lemma blockGamma_univ_eq (N : ℕ) (Λ : SymmetricBox)
    (g : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) :
    blockGamma N Λ Finset.univ g U = SUNHaarPoincareTensor.boxGamma N Λ g U := rfl

/-- Uniform conditional block Log-Sobolev Inequality on block `R ⊆ Λ.boxLinks` with constant `ρ > 0`
    (holding uniformly over all exterior boundary conditions `η : FiniteBoxConfig N Λ`). -/
def SatisfiesBlockWilsonLSI (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) (ρ : ℝ) : Prop :=
  ∀ (η : FiniteBoxConfig N Λ) (g : FiniteBoxConfig N Λ → ℝ),
    SUNHaarPoincareTensor.IsBoxC1 N Λ g →
    blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2) η ≤
      (2 / ρ) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ R g) η

/-- Full-box `SatisfiesBlockWilsonLSI N β Λ Finset.univ ρ` immediately yields
    `SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) ρ`. -/
theorem satisfiesBoxLSI_of_blockWilsonLSI_univ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) {ρ : ℝ}
    (h : SatisfiesBlockWilsonLSI N β Λ Finset.univ ρ) :
    SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) ρ := by
  intro g hg
  have h1 := h (fun _ => 1) g hg
  rw [blockWilsonEntropy_univ_eq, wilsonBlockCond_univ_eq] at h1
  simpa only [blockGamma_univ_eq] using h1

/-- Smooth strictly positive regularization `g_δ = √(g² + δ²)` preserves `IsBoxC1` and never
    increases `blockGamma` on ANY block `R ⊆ Λ.boxLinks`. -/
lemma isBoxC1_sqrt_sq_add_sq_blockGamma {N : ℕ} {Λ : SymmetricBox}
    {g : FiniteBoxConfig N Λ → ℝ} (hg : SUNHaarPoincareTensor.IsBoxC1 N Λ g)
    {δ : ℝ} (hδ : 0 < δ) :
    SUNHaarPoincareTensor.IsBoxC1 N Λ (fun U => Real.sqrt ((g U) ^ 2 + δ ^ 2)) ∧
    ∀ (R : Finset Λ.boxLinks) (U : FiniteBoxConfig N Λ),
      blockGamma N Λ R (fun V => Real.sqrt ((g V) ^ 2 + δ ^ 2)) U ≤ blockGamma N Λ R g U := by
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + δ ^ 2 := fun x =>
    add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hδ)
  have hcd : ContDiff ℝ 1 (fun x : ℝ => Real.sqrt (x ^ 2 + δ ^ 2)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun x => (hpos x).ne'
  have hcomp := SUNHaarPoincareTensor.isBoxC1_comp_contDiff hg hcd
  refine ⟨hcomp.1, fun R U => ?_⟩
  have hder_sq : (deriv (fun x : ℝ => Real.sqrt (x ^ 2 + δ ^ 2)) (g U)) ^ 2 ≤ 1 := by
    have hd : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + δ ^ 2))
        (g U / Real.sqrt ((g U) ^ 2 + δ ^ 2)) (g U) := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + δ ^ 2) (2 * g U) (g U) := by
        have hm : HasDerivAt (fun x : ℝ => x * x) (1 * g U + g U * 1) (g U) :=
          (hasDerivAt_id (g U)).mul (hasDerivAt_id (g U))
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * g U) (g U) := by
          have heq : (fun x : ℝ => x ^ 2) = fun x => x * x := funext fun x => sq x
          rw [heq]; convert hm using 1; ring
        exact hsq.add_const (δ ^ 2)
      have h2 := h1.sqrt (hpos (g U)).ne'
      convert h2 using 1
      have hne : Real.sqrt ((g U) ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos (g U))).ne'
      field_simp [hne]
    rw [hd.deriv, div_pow, Real.sq_sqrt (hpos (g U)).le]
    exact (div_le_one (hpos (g U))).mpr (by linarith [sq_pos_of_pos hδ])
  unfold blockGamma
  refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => ?_
  rw [hcomp.2.1 l a U, mul_pow]
  calc (deriv (fun x : ℝ => Real.sqrt (x ^ 2 + δ ^ 2)) (g U)) ^ 2 *
        (SUNHaarPoincareTensor.boxDeriv N Λ l a g U) ^ 2
      ≤ 1 * (SUNHaarPoincareTensor.boxDeriv N Λ l a g U) ^ 2 :=
        mul_le_mul_of_nonneg_right hder_sq (sq_nonneg _)
    _ = (SUNHaarPoincareTensor.boxDeriv N Λ l a g U) ^ 2 := one_mul _

/-- Every link in `R` belongs to at most `6` box plaquettes, so `|blockPlaquettes Λ R| ≤ 6 * |R|`. -/
lemma blockPlaquettes_card_le_six_mul (Λ : SymmetricBox) (R : Finset Λ.boxLinks) :
    (WilsonDobrushinGap4D.blockPlaquettes Λ R).card ≤ 6 * R.card := by
  have hsub : WilsonDobrushinGap4D.blockPlaquettes Λ R ⊆
      R.biUnion (fun l => LatticeAnimals.linkCoplaquettes l.1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_box, ⟨l, hlR, hlp⟩⟩
    exact Finset.mem_biUnion.mpr ⟨l, hlR, (LatticeAnimals.mem_linkCoplaquettes l.1 p).mpr
      ⟨PolymerCluster.isOrderedPlaquette_of_mem_boxPlaquettes Λ hp_box, hlp⟩⟩
  calc (WilsonDobrushinGap4D.blockPlaquettes Λ R).card
      ≤ (R.biUnion (fun l => LatticeAnimals.linkCoplaquettes l.1)).card := Finset.card_le_card hsub
    _ ≤ ∑ l ∈ R, (LatticeAnimals.linkCoplaquettes l.1).card := Finset.card_biUnion_le
    _ = ∑ _l ∈ R, 6 := Finset.sum_congr rfl fun l _ => LatticeAnimals.linkCoplaquettes_card l.1
    _ = 6 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Product-space variational entropy comparison (Holley–Stroock) on any `ι → SUN N`. -/
private lemma prod_holley_stroock_entropy_le {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ ν : Measure (ι → SUN N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w : (ι → SUN N) → ℝ) (hw_cont : Continuous w) {K : ℝ} (hw_le : ∀ U, w U ≤ K)
    (hν_eq : ∀ f : (ι → SUN N) → ℝ, Continuous f → ∫ U, f U ∂ν = ∫ U, w U * f U ∂μ)
    {h : (ι → SUN N) → ℝ} (hh_cont : Continuous h) (hh_pos : ∀ U, 0 < h U) :
    ZegarlinskiDobrushinLSI.prodEntropy N ι ν h ≤ K * ZegarlinskiDobrushinLSI.prodEntropy N ι μ h := by
  set c := ∫ V, h V ∂μ
  have hh_int : Integrable h μ := SUNHaarPoincareTensor.integrable_of_continuous_prod hh_cont
  have hc_pos : 0 < c := by
    obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨fun _ => 1, Set.mem_univ _⟩ hh_cont.continuousOn
    have hle : ∫ _U : ι → SUN N, h U₀ ∂μ ≤ c :=
      integral_mono (integrable_const _) hh_int fun U => hmin (Set.mem_univ U)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hh_pos U₀) hle
  let φ : (ι → SUN N) → ℝ := fun U => h U * Real.log (h U / c) - h U + c
  have hφ_cont : Continuous φ :=
    ((hh_cont.mul ((hh_cont.div_const c).log fun U => (div_pos (hh_pos U) hc_pos).ne')).sub
      hh_cont).add continuous_const
  have hφ_nn : ∀ U, 0 ≤ φ U := fun U =>
    SUNHaarPoincareTensor.mul_log_div_sub_add_nonneg (hh_pos U) hc_pos
  have hvar_eq : ∀ (σ : Measure (ι → SUN N)) [IsProbabilityMeasure σ],
      ∫ U, φ U ∂σ = ZegarlinskiDobrushinLSI.prodEntropy N ι σ h +
        ((∫ U, h U ∂σ) * Real.log ((∫ U, h U ∂σ) / c) - (∫ U, h U ∂σ) + c) := by
    intro σ _
    have h_int : Integrable h σ := SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := σ) hh_cont
    have hlog_int : Integrable (fun U => h U * Real.log (h U)) σ :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := σ)
        (hh_cont.mul (Continuous.log hh_cont fun U => (hh_pos U).ne'))
    have hA_pos : 0 < ∫ U, h U ∂σ := by
      obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨fun _ => 1, Set.mem_univ _⟩ hh_cont.continuousOn
      have hle : ∫ _U : ι → SUN N, h U₀ ∂σ ≤ ∫ U, h U ∂σ :=
        integral_mono (integrable_const _) h_int fun U => hmin (Set.mem_univ U)
      rw [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (hh_pos U₀) hle
    have hpt : φ = fun U => (h U * Real.log (h U) - (Real.log c + 1) * h U) + c := by
      funext U; dsimp only [φ]; rw [Real.log_div (hh_pos U).ne' hc_pos.ne']; ring
    have hsub_int : Integrable (fun U => h U * Real.log (h U) - (Real.log c + 1) * h U) σ :=
      hlog_int.sub (h_int.const_mul _)
    rw [hpt]
    dsimp only
    rw [integral_add hsub_int (integrable_const c),
      integral_sub hlog_int (h_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    unfold ZegarlinskiDobrushinLSI.prodEntropy
    rw [Real.log_div hA_pos.ne' hc_pos.ne']
    ring
  have hν_le : ZegarlinskiDobrushinLSI.prodEntropy N ι ν h ≤ ∫ U, φ U ∂ν := by
    rw [hvar_eq ν]
    have hA_pos : 0 < ∫ U, h U ∂ν := by
      obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨fun _ => 1, Set.mem_univ _⟩ hh_cont.continuousOn
      have hle : ∫ _U : ι → SUN N, h U₀ ∂ν ≤ ∫ U, h U ∂ν :=
        integral_mono (integrable_const _)
          (SUNHaarPoincareTensor.integrable_of_continuous_prod hh_cont)
          fun U => hmin (Set.mem_univ U)
      rw [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le (hh_pos U₀) hle
    linarith [SUNHaarPoincareTensor.mul_log_div_sub_add_nonneg hA_pos hc_pos]
  have hμ_eq : ∫ U, φ U ∂μ = ZegarlinskiDobrushinLSI.prodEntropy N ι μ h := by
    rw [hvar_eq μ]
    change _ + (c * Real.log (c / c) - c + c) = _
    rw [div_self hc_pos.ne', Real.log_one]
    ring
  calc ZegarlinskiDobrushinLSI.prodEntropy N ι ν h
      ≤ ∫ U, φ U ∂ν := hν_le
    _ = ∫ U, w U * φ U ∂μ := hν_eq φ hφ_cont
    _ ≤ ∫ U, K * φ U ∂μ :=
        integral_mono (SUNHaarPoincareTensor.integrable_of_continuous_prod (hw_cont.mul hφ_cont))
          (SUNHaarPoincareTensor.integrable_of_continuous_prod (continuous_const.mul hφ_cont))
          fun U => mul_le_mul_of_nonneg_right (hw_le U) (hφ_nn U)
    _ = K * ∫ U, φ U ∂μ := integral_const_mul _ _
    _ = K * ZegarlinskiDobrushinLSI.prodEntropy N ι μ h := by rw [hμ_eq]

/-- **Uniform Base-Scale Holley–Stroock Block LSI**:
    Given single-link `SU(N)` Haar LSI `SatisfiesSingleLinkLSI N ρ₀` (`ρ₀ > 0`), every finite
    block `R ⊆ Λ.boxLinks` obeys uniform conditional block LSI with constant
    `ρ₀ * Real.exp (-12 * β * R.card)` (independent of exterior boundary condition `η` and
    independent of the ambient box volume `|Λ|`)! -/
theorem blockWilson_holley_stroock_lsi {N : ℕ} (hN : 1 ≤ N) {β ρ₀ : ℝ}
    (hβ : 0 ≤ β) (hρ₀ : 0 < ρ₀)
    (h1 : ZegarlinskiDobrushinLSI.SatisfiesSingleLinkLSI N ρ₀)
    (Λ : SymmetricBox) (R : Finset Λ.boxLinks) :
    SatisfiesBlockWilsonLSI N β Λ R (ρ₀ * Real.exp (-12 * β * (R.card : ℝ))) := by
  intro η g hg
  let ι := {l : Λ.boxLinks // l ∈ R}
  let μ0 := blockHaarMeasure N Λ R
  let ν := blockWilsonMeasure N β Λ R η
  let g_R : (ι → SUN N) → ℝ := fun u_R => g (WilsonDobrushinGap4D.pasteBlock R η u_R)
  have hHaarLSI : ZegarlinskiDobrushinLSI.SatisfiesProdLSI N ι μ0 ρ₀ :=
    ZegarlinskiDobrushinLSI.prodHaar_lsi_tensorize hρ₀ h1 (Fintype.card ι) rfl
  -- Verify `IsProdC1 N ι g_R` and exact derivative equality `prodDeriv l a g_R = boxDeriv l.1 a g`.
  have hupd_paste : ∀ (u_R : ι → SUN N) (l : ι) (u : SUN N),
      WilsonDobrushinGap4D.pasteBlock R η (Function.update u_R l u) =
        Function.update (WilsonDobrushinGap4D.pasteBlock R η u_R) l.1 u := by
    intro u_R l u; funext k
    unfold WilsonDobrushinGap4D.pasteBlock
    by_cases hk : k = l.1
    · subst hk; simp [l.2]
    · by_cases hkR : k ∈ R
      · have hne : (⟨k, hkR⟩ : ι) ≠ l := fun h => hk (congrArg Subtype.val h)
        simp [hk, hkR, hne]
      · simp [hk, hkR]
  have hderiv_eq : ∀ (l : ι) (a : ChatterjeeRecursion.GellMannIndex N) (u_R : ι → SUN N),
      SUNHaarPoincareTensor.prodDeriv l a g_R u_R =
        SUNHaarPoincareTensor.boxDeriv N Λ l.1 a g (WilsonDobrushinGap4D.pasteBlock R η u_R) := by
    intro l a u_R
    unfold SUNHaarPoincareTensor.prodDeriv SUNHaarPoincareTensor.boxDeriv
      SUNHaarPoincareTensor.prodDeriv
    congr 1; funext t
    dsimp only [g_R]
    rw [hupd_paste]
    have hval : WilsonDobrushinGap4D.pasteBlock R η u_R l.1 = u_R l := by
      simp [WilsonDobrushinGap4D.pasteBlock, l.2]
    rw [hval]
  have hgR_C1 : ZegarlinskiDobrushinLSI.IsProdC1 N ι g_R := by
    refine ⟨hg.1.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η), fun l a => ⟨?_, fun u_R => ?_⟩⟩
    · have heq : SUNHaarPoincareTensor.prodDeriv l a g_R = fun u_R =>
          SUNHaarPoincareTensor.boxDeriv N Λ l.1 a g (WilsonDobrushinGap4D.pasteBlock R η u_R) :=
        funext (hderiv_eq l a)
      rw [heq]
      exact (hg.2 l.1 a).1.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η)
    · rw [hderiv_eq l a u_R]
      have hd := (hg.2 l.1 a).2 (WilsonDobrushinGap4D.pasteBlock R η u_R)
      have hfun : (fun t : ℝ => g (Function.update (WilsonDobrushinGap4D.pasteBlock R η u_R) l.1
          (LatticeSchwingerDyson.expSU (ChatterjeeRecursion.gellMann N a)
            (ChatterjeeRecursion.gellMann_isInsuN N a) t *
            WilsonDobrushinGap4D.pasteBlock R η u_R l.1))) =
          fun t => g_R (Function.update u_R l
            (LatticeSchwingerDyson.expSU (ChatterjeeRecursion.gellMann N a)
              (ChatterjeeRecursion.gellMann_isInsuN N a) t * u_R l)) := by
        funext t; dsimp only [g_R]; rw [hupd_paste]; simp [WilsonDobrushinGap4D.pasteBlock, l.2]
      rw [hfun] at hd
      exact hd
  -- Bound `blockWilsonWeight ∈ [exp(-12 β |R|), 1]` and hence `blockWilsonDensity ∈ [Z⁻¹ exp(-12 β |R|), Z⁻¹]`.
  set Z := WilsonDobrushinGap4D.blockWilsonZ β Λ R η
  have hZpos : 0 < Z := WilsonDobrushinGap4D.blockWilsonZ_pos β Λ R η
  have hcard : ((WilsonDobrushinGap4D.blockPlaquettes Λ R).card : ℝ) ≤ 6 * (R.card : ℝ) := by
    exact_mod_cast blockPlaquettes_card_le_six_mul Λ R
  have hw_bounds : ∀ u_R : ι → SUN N,
      Real.exp (-12 * β * (R.card : ℝ)) ≤ WilsonDobrushinGap4D.blockWilsonWeight β Λ R η u_R ∧
      WilsonDobrushinGap4D.blockWilsonWeight β Λ R η u_R ≤ 1 := by
    intro u_R
    unfold WilsonDobrushinGap4D.blockWilsonWeight DobrushinUniqueness.plaqSetWeight wilsonAction
    set S_R := ∑ p ∈ WilsonDobrushinGap4D.blockPlaquettes Λ R,
      wilsonPlaquetteDensity (extendBoxConfig (WilsonDobrushinGap4D.pasteBlock R η u_R)) p
    have hS_nn : 0 ≤ S_R := Finset.sum_nonneg fun p _ =>
      (ZegarlinskiDobrushinLSI.wilsonPlaquetteDensity_bounds hN _ p).1
    have hS_le : S_R ≤ 12 * (R.card : ℝ) := by
      calc S_R ≤ ∑ _p ∈ WilsonDobrushinGap4D.blockPlaquettes Λ R, (2 : ℝ) :=
            Finset.sum_le_sum fun p _ =>
              (ZegarlinskiDobrushinLSI.wilsonPlaquetteDensity_bounds hN _ p).2
        _ = 2 * ((WilsonDobrushinGap4D.blockPlaquettes Λ R).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 12 * (R.card : ℝ) := by linarith
    constructor
    · exact Real.exp_le_exp.mpr (by nlinarith)
    · calc Real.exp (-(β * S_R)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
        _ = 1 := Real.exp_zero
  set c_min : ℝ := Z⁻¹ * Real.exp (-12 * β * (R.card : ℝ))
  set c_max : ℝ := Z⁻¹
  have hc_min : 0 < c_min := mul_pos (inv_pos.mpr hZpos) (Real.exp_pos _)
  have hc_max : 0 < c_max := inv_pos.mpr hZpos
  -- Regularize `g_R² + ε² → g_R²` and apply `prod_holley_stroock_entropy_le`.
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      ZegarlinskiDobrushinLSI.prodEntropy N ι ν (fun u_R => (g_R u_R) ^ 2 + ε ^ 2) ≤
        (2 / (ρ₀ * Real.exp (-12 * β * (R.card : ℝ)))) *
          ∫ u_R, SUNHaarPoincareTensor.prodGamma g_R u_R ∂ν := by
    intro ε hε
    obtain ⟨hgε_C1, hgε_gam⟩ := ZegarlinskiDobrushinLSI.isProdC1_sqrt_sq_add_sq hgR_C1 hε
    have hh_cont : Continuous (fun u_R => (g_R u_R) ^ 2 + ε ^ 2) := (hgR_C1.1.pow 2).add continuous_const
    have hh_pos : ∀ u_R, 0 < (g_R u_R) ^ 2 + ε ^ 2 :=
      fun u_R => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
    have hhs := prod_holley_stroock_entropy_le μ0 ν (blockWilsonDensity N β Λ R η)
      (continuous_blockWilsonDensity N β Λ R η)
      (fun u_R => by
        unfold blockWilsonDensity
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw_bounds u_R).2 (inv_nonneg.mpr hZpos.le))
      (fun f _ => integral_blockWilsonMeasure_eq_density N β Λ R η f)
      hh_cont hh_pos
    have hlsi := hHaarLSI (fun u_R => Real.sqrt ((g_R u_R) ^ 2 + ε ^ 2)) hgε_C1
    have hsq : (fun u_R => (Real.sqrt ((g_R u_R) ^ 2 + ε ^ 2)) ^ 2) = fun u_R => (g_R u_R) ^ 2 + ε ^ 2 :=
      funext fun u_R => Real.sq_sqrt (hh_pos u_R).le
    rw [hsq] at hlsi
    have hgam_cont : Continuous (SUNHaarPoincareTensor.prodGamma g_R) :=
      continuous_finset_sum _ fun l _ => continuous_finset_sum _ fun a _ => (hgR_C1.2 l a).1.pow 2
    have hgamε_cont : Continuous (SUNHaarPoincareTensor.prodGamma
        (fun u_R => Real.sqrt ((g_R u_R) ^ 2 + ε ^ 2))) :=
      continuous_finset_sum _ fun l _ => continuous_finset_sum _ fun a _ => (hgε_C1.2 l a).1.pow 2
    have hdir : ∫ u_R, SUNHaarPoincareTensor.prodGamma
        (fun v_R => Real.sqrt ((g_R v_R) ^ 2 + ε ^ 2)) u_R ∂μ0 ≤
        c_min⁻¹ * ∫ u_R, SUNHaarPoincareTensor.prodGamma g_R u_R ∂ν := by
      rw [integral_blockWilsonMeasure_eq_density, ← integral_const_mul]
      refine integral_mono (SUNHaarPoincareTensor.integrable_of_continuous_prod hgamε_cont)
        (SUNHaarPoincareTensor.integrable_of_continuous_prod
          (continuous_const.mul ((continuous_blockWilsonDensity N β Λ R η).mul hgam_cont))) fun u_R => ?_
      have h1 : (1 : ℝ) ≤ c_min⁻¹ * blockWilsonDensity N β Λ R η u_R := by
        have hlo : c_min ≤ blockWilsonDensity N β Λ R η u_R :=
          mul_le_mul_of_nonneg_left (hw_bounds u_R).1 (inv_nonneg.mpr hZpos.le)
        have hm := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc_min.le)
        rw [inv_mul_cancel₀ hc_min.ne'] at hm
        exact hm
      have hgam_nn : 0 ≤ SUNHaarPoincareTensor.prodGamma g_R u_R :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc SUNHaarPoincareTensor.prodGamma (fun v_R => Real.sqrt ((g_R v_R) ^ 2 + ε ^ 2)) u_R
          ≤ SUNHaarPoincareTensor.prodGamma g_R u_R := hgε_gam u_R
        _ = 1 * SUNHaarPoincareTensor.prodGamma g_R u_R := (one_mul _).symm
        _ ≤ (c_min⁻¹ * blockWilsonDensity N β Λ R η u_R) * SUNHaarPoincareTensor.prodGamma g_R u_R :=
            mul_le_mul_of_nonneg_right h1 hgam_nn
        _ = c_min⁻¹ * (blockWilsonDensity N β Λ R η u_R * SUNHaarPoincareTensor.prodGamma g_R u_R) := by
            ring
    have hcoeff : c_max * ((2 / ρ₀) * c_min⁻¹) = 2 / (ρ₀ * Real.exp (-12 * β * (R.card : ℝ))) := by
      dsimp only [c_min, c_max]
      have hexp_ne : Real.exp (-12 * β * (R.card : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hZpos.ne', hρ₀.ne', hexp_ne]
    calc ZegarlinskiDobrushinLSI.prodEntropy N ι ν (fun u_R => (g_R u_R) ^ 2 + ε ^ 2)
        ≤ c_max * ZegarlinskiDobrushinLSI.prodEntropy N ι μ0 (fun u_R => (g_R u_R) ^ 2 + ε ^ 2) := hhs
      _ ≤ c_max * ((2 / ρ₀) * ∫ u_R, SUNHaarPoincareTensor.prodGamma
            (fun v_R => Real.sqrt ((g_R v_R) ^ 2 + ε ^ 2)) u_R ∂μ0) :=
          mul_le_mul_of_nonneg_left hlsi hc_max.le
      _ ≤ c_max * ((2 / ρ₀) * (c_min⁻¹ * ∫ u_R, SUNHaarPoincareTensor.prodGamma g_R u_R ∂ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdir (by positivity)) hc_max.le
      _ = (c_max * ((2 / ρ₀) * c_min⁻¹)) * ∫ u_R, SUNHaarPoincareTensor.prodGamma g_R u_R ∂ν := by
          ring
      _ = (2 / (ρ₀ * Real.exp (-12 * β * (R.card : ℝ)))) *
            ∫ u_R, SUNHaarPoincareTensor.prodGamma g_R u_R ∂ν := by rw [hcoeff]
  have hlim := le_of_tendsto (ZegarlinskiDobrushinLSI.prodEntropy_tendsto_add_sq ν hgR_C1.1)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => hε_bound ε hε)
  rw [blockWilsonEntropy_eq_relEntropy, ← integral_blockWilsonMeasure_paste_eq]
  have hgam_eq : ∀ u_R : ι → SUN N,
      SUNHaarPoincareTensor.prodGamma g_R u_R =
        blockGamma N Λ R g (WilsonDobrushinGap4D.pasteBlock R η u_R) := by
    intro u_R
    unfold SUNHaarPoincareTensor.prodGamma blockGamma
    rw [← Finset.sum_coe_sort R (fun l => ∑ a : ChatterjeeRecursion.GellMannIndex N,
      (SUNHaarPoincareTensor.boxDeriv N Λ l a g (WilsonDobrushinGap4D.pasteBlock R η u_R)) ^ 2)]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hderiv_eq l a u_R]
  simp_rw [hgam_eq] at hlim
  exact hlim

/-- Block `L¹ × L¹` covariance mixing under the conditional Wilson measure `blockWilsonMeasure N β Λ R η`. -/
def SatisfiesBlockL1CovMixing (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) (η : FiniteBoxConfig N Λ)
    (A B : Finset Λ.boxLinks) (ε : ℝ) : Prop :=
  SatisfiesL1CovMixing (blockWilsonMeasure N β Λ R η)
    (Finset.univ.filter fun l : {l : Λ.boxLinks // l ∈ R} => l.1 ∈ A)
    (Finset.univ.filter fun l : {l : Λ.boxLinks // l ∈ R} => l.1 ∈ B) ε

/-- **Cesi Two-Set Quasi-Factorization for 4D Wilson Block Conditional Entropy**:
    for `A ⊆ R`, `B ⊆ R`, mixing `0 ≤ ε < 1 / 2`, and positive continuous `f`:
    `Ent_R(f) ≤ ((1 - ε) / (1 - 2 ε)) * (E_R[Ent_A(f)] + E_R[Ent_B(f)])`. -/
theorem blockWilson_cesi_two_set (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    {A B R : Finset Λ.boxLinks} (hAR : A ⊆ R) (hBR : B ⊆ R)
    (η : FiniteBoxConfig N Λ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    (hmix : SatisfiesBlockL1CovMixing N β Λ R η A B ε)
    {f : FiniteBoxConfig N Λ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ U, 0 < f U) :
    blockWilsonEntropy N β Λ R f η ≤
      ((1 - ε) / (1 - 2 * ε)) *
        (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ A f) η +
         WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ B f) η) := by
  let V_R := {l : Λ.boxLinks // l ∈ R}
  let μR := blockWilsonMeasure N β Λ R η
  let A_sub : Finset V_R := Finset.univ.filter fun l : V_R => l.1 ∈ A
  let B_sub : Finset V_R := Finset.univ.filter fun l : V_R => l.1 ∈ B
  let lift : ((V_R → SUN N) → ℝ) → (FiniteBoxConfig N Λ → ℝ) :=
    fun g U => g (fun l : V_R => U l.1)
  have hlift_paste : ∀ (g : (V_R → SUN N) → ℝ) (u_R : V_R → SUN N),
      lift g (WilsonDobrushinGap4D.pasteBlock R η u_R) = g u_R := by
    intro g u_R
    dsimp only [lift]
    congr 1; funext l; simp [WilsonDobrushinGap4D.pasteBlock, l.2]
  have hlift_cont : ∀ {g : (V_R → SUN N) → ℝ}, Continuous g → Continuous (lift g) := fun hg =>
    hg.comp (continuous_pi fun l => continuous_apply l.1)
  let EA : ((V_R → SUN N) → ℝ) → ((V_R → SUN N) → ℝ) :=
    fun g u_R => WilsonDobrushinGap4D.wilsonBlockCond N β Λ A (lift g)
      (WilsonDobrushinGap4D.pasteBlock R η u_R)
  let EB : ((V_R → SUN N) → ℝ) → ((V_R → SUN N) → ℝ) :=
    fun g u_R => WilsonDobrushinGap4D.wilsonBlockCond N β Λ B (lift g)
      (WilsonDobrushinGap4D.pasteBlock R η u_R)
  have hE_props : ∀ (S : Finset Λ.boxLinks) (hSR : S ⊆ R),
      let S_sub : Finset V_R := Finset.univ.filter fun l : V_R => l.1 ∈ S
      let ES : ((V_R → SUN N) → ℝ) → ((V_R → SUN N) → ℝ) :=
        fun g u_R => WilsonDobrushinGap4D.wilsonBlockCond N β Λ S (lift g)
          (WilsonDobrushinGap4D.pasteBlock R η u_R)
      ∀ g : (V_R → SUN N) → ℝ, Continuous g →
        Continuous (ES g) ∧
        ((∀ x, 0 < g x) → ∀ x, 0 < ES g x) ∧
        (∀ x y, (∀ i ∉ S_sub, x i = y i) → ES g x = ES g y) ∧
        (∫ x, ES g x ∂μR = ∫ x, g x ∂μR) ∧
        (∀ u, Continuous u → (∀ x y, (∀ i ∉ S_sub, x i = y i) → u x = u y) →
          ∫ x, ES g x * u x ∂μR = ∫ x, g x * u x ∂μR) := by
    intro S hSR S_sub ES g hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ S (hlift_cont hg)).comp
        (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η)
    · intro hg_pos x
      exact wilsonBlockCond_pos N β Λ S (hlift_cont hg) (fun U => hg_pos _) _
    · intro x y hxy
      refine wilsonBlockCond_congr_outside N β Λ S (lift g) fun l hlS => ?_
      unfold WilsonDobrushinGap4D.pasteBlock
      by_cases hlR : l ∈ R
      · simp only [hlR, ↓reduceDIte]
        have hnot : (⟨l, hlR⟩ : V_R) ∉ S_sub := by simp [S_sub, hlS]
        exact hxy ⟨l, hlR⟩ hnot
      · simp [hlR]
    · have h1 := integral_blockWilsonMeasure_paste_eq N β Λ R η
        (WilsonDobrushinGap4D.wilsonBlockCond N β Λ S (lift g))
      have h2 := integral_blockWilsonMeasure_paste_eq N β Λ R η (lift g)
      simp_rw [hlift_paste] at h2
      rw [h1, wilsonBlockCond_tower_one N β Λ hSR (hlift_cont hg) η, ← h2]
    · intro u hu hu_loc
      have hlift_loc : ∀ U V : FiniteBoxConfig N Λ,
          (∀ l : Λ.boxLinks, l ∉ S → U l = V l) → lift u U = lift u V := by
        intro U V hUV
        refine hu_loc _ _ fun i hi => ?_
        have hiS : i.1 ∉ S := by
          intro hmem; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
        exact hUV i.1 hiS
      have h1 := integral_blockWilsonMeasure_paste_eq N β Λ R η
        (fun U => WilsonDobrushinGap4D.wilsonBlockCond N β Λ S (lift g) U * lift u U)
      have h2 := integral_blockWilsonMeasure_paste_eq N β Λ R η (fun U => lift g U * lift u U)
      simp_rw [hlift_paste] at h1 h2
      rw [h1, wilsonBlockCond_tower N β Λ hSR (hlift_cont hg) (hlift_cont hu) hlift_loc η, ← h2]
  have hEA := hE_props A hAR
  have hEB := hE_props B hBR
  let f_R : (V_R → SUN N) → ℝ := fun u_R => f (WilsonDobrushinGap4D.pasteBlock R η u_R)
  have hfR_cont : Continuous f_R := hf_cont.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η)
  have hfR_pos : ∀ x, 0 < f_R x := fun x => hf_pos _
  have hcesi := cesi_two_set_quasi_factorization μR A_sub B_sub EA EB ε hε0 hε_half hmix
    (fun g hg => by
      obtain ⟨cA, pA, lA, mA, sA⟩ := hEA g hg
      obtain ⟨cB, pB, lB, mB, sB⟩ := hEB g hg
      exact ⟨cA, cB, fun hgp => ⟨pA hgp, pB hgp⟩, lA, lB, mA, mB, sA, sB⟩)
    f_R hfR_cont hfR_pos
  -- Rewrite `relEntropy μR f_R` and `relEntropy μR (EA f_R)` back to `blockWilsonEntropy`.
  have hlift_fR : ∀ (S : Finset Λ.boxLinks) (hSR : S ⊆ R) (u_R : V_R → SUN N),
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ S (lift f_R) (WilsonDobrushinGap4D.pasteBlock R η u_R) =
        WilsonDobrushinGap4D.wilsonBlockCond N β Λ S f (WilsonDobrushinGap4D.pasteBlock R η u_R) := by
    intro S hSR u_R
    unfold WilsonDobrushinGap4D.wilsonBlockCond
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u_S => ?_)
    dsimp only [lift, f_R]
    apply congrArg (fun x =>
      WilsonDobrushinGap4D.blockWilsonWeight β Λ S (WilsonDobrushinGap4D.pasteBlock R η u_R) u_S * f x)
    funext l
    unfold WilsonDobrushinGap4D.pasteBlock
    by_cases hlS : l ∈ S
    · have hlR : l ∈ R := hSR hlS
      simp [hlS, hlR]
    · by_cases hlR : l ∈ R <;> simp [hlS, hlR]
  have hEA_eq : EA f_R = fun u_R =>
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f (WilsonDobrushinGap4D.pasteBlock R η u_R) :=
    funext (hlift_fR A hAR)
  have hEB_eq : EB f_R = fun u_R =>
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ B f (WilsonDobrushinGap4D.pasteBlock R η u_R) :=
    funext (hlift_fR B hBR)
  rw [hEA_eq, hEB_eq] at hcesi
  rw [← blockWilsonEntropy_eq_relEntropy N β Λ R f η,
    ← blockWilsonEntropy_eq_relEntropy N β Λ R (WilsonDobrushinGap4D.wilsonBlockCond N β Λ A f) η,
    ← blockWilsonEntropy_eq_relEntropy N β Λ R (WilsonDobrushinGap4D.wilsonBlockCond N β Λ B f) η,
    blockWilsonEntropy_sub_eq_cond N β Λ hAR hf_cont η,
    blockWilsonEntropy_sub_eq_cond N β Λ hBR hf_cont η] at hcesi
  exact hcesi

/-- **Disjoint-Overlap `s`-Cut Averaging for Conditional Block Entropy**:
    averaging `s ≥ 1` covers `(A r, B r)` of `R` yields the exact weighted sum
    `Ent_R(f) ≤ ((1 - ε) / (1 - 2 ε)) * (1 / s) * ∑ r, (E_R[Ent_{A r}(f)] + E_R[Ent_{B r}(f)])`. -/
theorem blockWilson_cut_averaging_entropy (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) (s : ℕ) (hs : 1 ≤ s)
    (A B : Fin s → Finset Λ.boxLinks)
    (hAR : ∀ r : Fin s, A r ⊆ R) (hBR : ∀ r : Fin s, B r ⊆ R)
    (η : FiniteBoxConfig N Λ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    (hmix : ∀ r : Fin s, SatisfiesBlockL1CovMixing N β Λ R η (A r) (B r) ε)
    {f : FiniteBoxConfig N Λ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ U, 0 < f U) :
    blockWilsonEntropy N β Λ R f η ≤
      ((1 - ε) / (1 - 2 * ε)) * ((1 : ℝ) / (s : ℝ)) *
        ∑ r : Fin s,
          (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (A r) f) η +
           WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (B r) f) η) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hsum : (s : ℝ) * blockWilsonEntropy N β Λ R f η ≤
      ((1 - ε) / (1 - 2 * ε)) *
        ∑ r : Fin s,
          (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (A r) f) η +
           WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (B r) f) η) := by
    calc (s : ℝ) * blockWilsonEntropy N β Λ R f η
        = ∑ _r : Fin s, blockWilsonEntropy N β Λ R f η := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ r : Fin s, ((1 - ε) / (1 - 2 * ε)) *
            (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (A r) f) η +
             WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (B r) f) η) :=
          Finset.sum_le_sum fun r _ =>
            blockWilson_cesi_two_set N β Λ (hAR r) (hBR r) η hε0 hε_half (hmix r) hf_cont hf_pos
      _ = ((1 - ε) / (1 - 2 * ε)) * ∑ r : Fin s,
            (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (A r) f) η +
             WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (B r) f) η) := by
          rw [← Finset.mul_sum]
  have hdiv := (le_div_iff₀' hs_pos).mpr hsum
  calc blockWilsonEntropy N β Λ R f η
      ≤ (((1 - ε) / (1 - 2 * ε)) * ∑ r : Fin s,
          (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (A r) f) η +
           WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (B r) f) η)) /
          (s : ℝ) := hdiv
    _ = ((1 - ε) / (1 - 2 * ε)) * ((1 : ℝ) / (s : ℝ)) * ∑ r : Fin s,
          (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (A r) f) η +
           WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (B r) f) η) := by
        field_simp [hs_pos.ne']

/-- **Disjoint-Overlap `s`-Cut Averaging for Conditional Block LSI**:
    if `(A r, B r)` (`r : Fin s`, `s ≥ 1`) are covers of `R` with pairwise-disjoint overlaps
    `O r = A r ∩ B r`, mixing `0 ≤ ε < 1 / 2`, and uniform sub-block LSI constant `ρ_sub > 0`
    on every `A r` and `B r`, then `R` satisfies conditional block LSI with constant
    `((1 - 2 ε) / ((1 - ε) * (1 + 1 / s))) * ρ_sub`! -/
theorem blockWilson_cut_averaging_lsi (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) (s : ℕ) (hs : 1 ≤ s)
    (A B : Fin s → Finset Λ.boxLinks)
    (hcov : ∀ r : Fin s, A r ∪ B r = R)
    (hdisj : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (A r₁ ∩ B r₁) (A r₂ ∩ B r₂))
    {ε ρ_sub : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2) (hρ : 0 < ρ_sub)
    (hmix : ∀ (η : FiniteBoxConfig N Λ) (r : Fin s),
      SatisfiesBlockL1CovMixing N β Λ R η (A r) (B r) ε)
    (hLSI_A : ∀ r : Fin s, SatisfiesBlockWilsonLSI N β Λ (A r) ρ_sub)
    (hLSI_B : ∀ r : Fin s, SatisfiesBlockWilsonLSI N β Λ (B r) ρ_sub) :
    SatisfiesBlockWilsonLSI N β Λ R
      (((1 - 2 * ε) / ((1 - ε) * (1 + 1 / (s : ℝ)))) * ρ_sub) := by
  have hAR : ∀ r : Fin s, A r ⊆ R := fun r => (hcov r) ▸ Finset.subset_union_left
  have hBR : ∀ r : Fin s, B r ⊆ R := fun r => (hcov r) ▸ Finset.subset_union_right
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h1e_pos : 0 < 1 - ε := by linarith
  have h12e_pos : 0 < 1 - 2 * ε := by linarith
  have h1s_pos : 0 < 1 + 1 / (s : ℝ) := by positivity
  intro η g hg
  -- Regularize `g² + δ² → g²` as `δ → 0⁺`.
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2 + δ ^ 2) η ≤
        (2 / (((1 - 2 * ε) / ((1 - ε) * (1 + 1 / (s : ℝ)))) * ρ_sub)) *
          WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ R g) η := by
    intro δ hδ
    obtain ⟨hgδ_C1, hgδ_gam⟩ := isBoxC1_sqrt_sq_add_sq_blockGamma hg hδ
    let gδ : FiniteBoxConfig N Λ → ℝ := fun U => Real.sqrt ((g U) ^ 2 + δ ^ 2)
    have hf_eq : (fun U => (gδ U) ^ 2) = fun U => (g U) ^ 2 + δ ^ 2 :=
      funext fun U => Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hf_cont : Continuous (fun U => (g U) ^ 2 + δ ^ 2) := (hg.1.pow 2).add continuous_const
    have hf_pos : ∀ U, 0 < (g U) ^ 2 + δ ^ 2 :=
      fun U => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ)
    have havg := blockWilson_cut_averaging_entropy N β Λ R s hs A B hAR hBR η hε0 hε_half
      (hmix η) hf_cont hf_pos
    -- Bound each sub-block conditional entropy via `hLSI_A`, `hLSI_B`, `hgδ_gam`, and DLR tower.
    have hsub_le : ∀ (S : Finset Λ.boxLinks) (hSR : S ⊆ R),
        SatisfiesBlockWilsonLSI N β Λ S ρ_sub →
        WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
            (blockWilsonEntropy N β Λ S (fun U => (g U) ^ 2 + δ ^ 2)) η ≤
          (2 / ρ_sub) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ S g) η := by
      intro S hSR hLS
      have hpt : ∀ U, blockWilsonEntropy N β Λ S (fun V => (g V) ^ 2 + δ ^ 2) U ≤
          (2 / ρ_sub) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ S (blockGamma N Λ S g) U := by
        intro U
        have hl := hLS U gδ hgδ_C1
        rw [hf_eq] at hl
        exact hl.trans (mul_le_mul_of_nonneg_left
          (wilsonBlockCond_mono N β Λ S (continuous_blockGamma N Λ S hgδ_C1)
            (continuous_blockGamma N Λ S hg) (hgδ_gam S) U) (by positivity))
      calc WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
              (blockWilsonEntropy N β Λ S (fun V => (g V) ^ 2 + δ ^ 2)) η
          ≤ WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
              (fun U => (2 / ρ_sub) *
                WilsonDobrushinGap4D.wilsonBlockCond N β Λ S (blockGamma N Λ S g) U) η :=
            wilsonBlockCond_mono N β Λ R
              (continuous_blockWilsonEntropy N β Λ S hf_cont)
              (continuous_const.mul (WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ S
                (continuous_blockGamma N Λ S hg))) hpt η
        _ = (2 / ρ_sub) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
              (WilsonDobrushinGap4D.wilsonBlockCond N β Λ S (blockGamma N Λ S g)) η :=
            wilsonBlockCond_const_mul N β Λ R (2 / ρ_sub) _ η
        _ = (2 / ρ_sub) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ S g) η := by
            rw [wilsonBlockCond_tower_one N β Λ hSR (continuous_blockGamma N Λ S hg) η]
    -- Combine `blockGamma (A r) + blockGamma (B r) = blockGamma R + blockGamma (A r ∩ B r)`.
    have hsum_gam :
        ∑ r : Fin s,
          (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ (A r) g) η +
           WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ (B r) g) η) ≤
        ((s : ℝ) + 1) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ R g) η := by
      let γ : Λ.boxLinks → ℝ := fun l =>
        WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
          (fun U => ∑ a : ChatterjeeRecursion.GellMannIndex N,
            (SUNHaarPoincareTensor.boxDeriv N Λ l a g U) ^ 2) η
      have hγ_nn : ∀ l : Λ.boxLinks, 0 ≤ γ l := fun l => by
        dsimp only [γ]
        rw [← integral_blockWilsonMeasure_paste_eq]
        exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hbg_eq : ∀ S : Finset Λ.boxLinks,
          WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ S g) η = ∑ l ∈ S, γ l := by
        intro S
        exact wilsonBlockCond_finset_sum N β Λ R S _ (fun l _ =>
          continuous_finset_sum Finset.univ fun a _ => (hg.2 l a).1.pow 2) η
      simp_rw [hbg_eq]
      have hstep : ∀ r : Fin s,
          (∑ l ∈ A r, γ l) + (∑ l ∈ B r, γ l) = (∑ l ∈ R, γ l) + (∑ l ∈ A r ∩ B r, γ l) := by
        intro r
        have hu := Finset.sum_union_inter (s₁ := A r) (s₂ := B r) (f := γ)
        rw [hcov r] at hu
        linarith
      simp_rw [hstep, Finset.sum_add_distrib]
      have hdisj_sum : ∑ r : Fin s, ∑ l ∈ A r ∩ B r, γ l ≤ ∑ l ∈ R, γ l := by
        rw [← Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj r₁ r₂ hne)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => hγ_nn l)
        intro l hl
        rcases Finset.mem_biUnion.mp hl with ⟨r, _, hlr⟩
        exact hAR r (Finset.mem_inter.mp hlr).1
      have hconst_sum : ∑ _r : Fin s, ∑ l ∈ R, γ l = (s : ℝ) * ∑ l ∈ R, γ l := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hconst_sum]
      linarith
    have hcoeff_eq : ((1 - ε) / (1 - 2 * ε)) * ((1 : ℝ) / (s : ℝ)) *
        ((2 / ρ_sub) * ((s : ℝ) + 1)) =
        2 / (((1 - 2 * ε) / ((1 - ε) * (1 + 1 / (s : ℝ)))) * ρ_sub) := by
      field_simp [hs_pos.ne', h1e_pos.ne', h12e_pos.ne', h1s_pos.ne', hρ.ne']
    calc blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2 + δ ^ 2) η
        ≤ ((1 - ε) / (1 - 2 * ε)) * ((1 : ℝ) / (s : ℝ)) *
            ∑ r : Fin s,
              ((2 / ρ_sub) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ (A r) g) η +
               (2 / ρ_sub) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ (B r) g) η) :=
          havg.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r _ => add_le_add (hsub_le (A r) (hAR r) (hLSI_A r))
              (hsub_le (B r) (hBR r) (hLSI_B r))) (by positivity))
      _ = ((1 - ε) / (1 - 2 * ε)) * ((1 : ℝ) / (s : ℝ)) *
            ((2 / ρ_sub) * ∑ r : Fin s,
              (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ (A r) g) η +
               WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ (B r) g) η)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ((1 - ε) / (1 - 2 * ε)) * ((1 : ℝ) / (s : ℝ)) *
            ((2 / ρ_sub) * (((s : ℝ) + 1) *
              WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ R g) η)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_gam (by positivity)) (by positivity)
      _ = (((1 - ε) / (1 - 2 * ε)) * ((1 : ℝ) / (s : ℝ)) * ((2 / ρ_sub) * ((s : ℝ) + 1))) *
            WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ R g) η := by ring
      _ = (2 / (((1 - 2 * ε) / ((1 - ε) * (1 + 1 / (s : ℝ)))) * ρ_sub)) *
            WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ R g) η := by
          rw [hcoeff_eq]
  -- Pass `δ → 0⁺` via `prodEntropy_tendsto_add_sq` on `blockWilsonMeasure N β Λ R η`.
  have htend := ZegarlinskiDobrushinLSI.prodEntropy_tendsto_add_sq
    (blockWilsonMeasure N β Λ R η) (hg.1.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η))
  have htend' : Tendsto (fun δ : ℝ => blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2 + δ ^ 2) η)
      (𝓝[>] (0 : ℝ)) (𝓝 (blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2) η)) := by
    have hfun : (fun δ : ℝ => blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2 + δ ^ 2) η) =
        fun δ : ℝ => ZegarlinskiDobrushinLSI.prodEntropy N {l : Λ.boxLinks // l ∈ R}
          (blockWilsonMeasure N β Λ R η)
          (fun u_R => (g (WilsonDobrushinGap4D.pasteBlock R η u_R)) ^ 2 + δ ^ 2) := by
      funext δ; exact blockWilsonEntropy_eq_relEntropy N β Λ R _ η
    rw [hfun, blockWilsonEntropy_eq_relEntropy]
    exact htend
  exact le_of_tendsto htend' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) => hδ_bound δ hδ)

/-! ## 4. 4D Hypercube Multiscale Geometry, Scale Schedule & Exact Cesi Quasi-Factorization -/

/-- A 4D axis-aligned rectangular integer region `∏_{μ : Fin 4} [lo μ, hi μ]` in `ℤ⁴`. -/
structure Rect4D where
  lo : Fin 4 → ℤ
  hi : Fin 4 → ℤ
  hle : ∀ μ : Fin 4, lo μ ≤ hi μ

/-- Side length `(hi μ - lo μ).toNat` of a 4D rectangular region along axis `μ`. -/
def Rect4D.sideLen (Q : Rect4D) (μ : Fin 4) : ℕ :=
  (Q.hi μ - Q.lo μ).toNat

/-- Maximum side length of `Q` across all 4 Euclidean axes. -/
def Rect4D.maxSideLen (Q : Rect4D) : ℕ :=
  max (max (Q.sideLen 0) (Q.sideLen 1)) (max (Q.sideLen 2) (Q.sideLen 3))

lemma Rect4D.sideLen_le_maxSideLen (Q : Rect4D) (μ : Fin 4) :
    Q.sideLen μ ≤ Q.maxSideLen := by
  unfold Rect4D.maxSideLen
  fin_cases μ <;> simp [le_max_iff]

lemma Rect4D.maxSideLen_le_iff (Q : Rect4D) (L : ℕ) :
    Q.maxSideLen ≤ L ↔ ∀ μ : Fin 4, Q.sideLen μ ≤ L := by
  constructor
  · intro h μ; exact (Q.sideLen_le_maxSideLen μ).trans h
  · intro h
    unfold Rect4D.maxSideLen
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

/-- All box links of `Λ` lying inside the 4D rectangular region `Q`. -/
def rectLinks (Λ : SymmetricBox) (Q : Rect4D) : Finset Λ.boxLinks :=
  Finset.univ.filter fun l : Λ.boxLinks =>
    ∀ μ : Fin 4, Q.lo μ ≤ l.1.site μ ∧ l.1.site μ + unitStep l.1.dir μ ≤ Q.hi μ

/-- Canonical embedding of `Λ : SymmetricBox` as a 4D rectangular region `[-Lt, Lt] × [-Ls, Ls]³`. -/
def boxToRect4D (Λ : SymmetricBox) : Rect4D where
  lo := fun μ => -DobrushinUniqueness.boxBound Λ μ
  hi := fun μ => DobrushinUniqueness.boxBound Λ μ
  hle := fun μ => by
    unfold DobrushinUniqueness.boxBound
    have h1 := Λ.hLt; have h2 := Λ.hLs
    split_ifs <;> omega

/-- The box links in `boxToRect4D Λ` are all of `Λ.boxLinks`. -/
lemma rectLinks_boxToRect4D (Λ : SymmetricBox) :
    rectLinks Λ (boxToRect4D Λ) = Finset.univ := by
  ext l
  simp only [rectLinks, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro μ
  have hl := (DobrushinUniqueness.mem_boxLinks_iff Λ l.1).mp l.2
  have h1 := (DobrushinUniqueness.mem_boxSites_iff Λ l.1.site).mp hl.1 μ
  have h2 := (DobrushinUniqueness.mem_boxSites_iff Λ (shiftSite l.1.site l.1.dir)).mp hl.2 μ
  exact ⟨h1.1, h2.2⟩

/-- Volume bound on base-scale blocks: any `Q : Rect4D` with `Q.maxSideLen ≤ L₀` contains
    at most `4 * (L₀ + 1) ^ 4` links inside `Λ`. -/
lemma rectLinks_card_le (Λ : SymmetricBox) (Q : Rect4D) {L₀ : ℕ} (hQ : Q.maxSideLen ≤ L₀) :
    (rectLinks Λ Q).card ≤ 4 * (L₀ + 1) ^ 4 := by
  let f : {l : Λ.boxLinks // l ∈ rectLinks Λ Q} → (Fin 4 → Fin (L₀ + 1)) × Fin 4 :=
    fun l =>
      (fun μ => ⟨(l.1.1.site μ - Q.lo μ).toNat, by
        have hmem := (Finset.mem_filter.mp l.2).2 μ
        have hside : Q.sideLen μ ≤ L₀ := (Q.sideLen_le_maxSideLen μ).trans hQ
        have hu : 0 ≤ unitStep l.1.1.dir μ := by unfold unitStep; split_ifs <;> omega
        unfold Rect4D.sideLen at hside
        have hle := Q.hle μ
        omega⟩,
       l.1.1.dir)
  have hf_inj : Function.Injective f := by
    intro l₁ l₂ heq
    have hdir : l₁.1.1.dir = l₂.1.1.dir := congrArg Prod.snd heq
    have hsite : l₁.1.1.site = l₂.1.1.site := by
      funext μ
      have hμ := congrArg (fun p => (p.1 μ).val) heq
      dsimp only [f] at hμ
      have h1 := (Finset.mem_filter.mp l₁.2).2 μ
      have h2 := (Finset.mem_filter.mp l₂.2).2 μ
      omega
    apply Subtype.ext; apply Subtype.ext
    cases h1 : l₁.1.1; cases h2 : l₂.1.1
    simp only [h1, h2] at hdir hsite
    subst hdir; subst hsite; rfl
  calc (rectLinks Λ Q).card
      = Fintype.card {l : Λ.boxLinks // l ∈ rectLinks Λ Q} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card ((Fin 4 → Fin (L₀ + 1)) × Fin 4) := Fintype.card_le_of_injective f hf_inj
    _ = 4 * (L₀ + 1) ^ 4 := by
        simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
        ring

/-- Left sub-box of `Q` obtained by capping axis `ν` at `c₂`. -/
def Rect4D.cutLeft (Q : Rect4D) (ν : Fin 4) (c₂ : ℤ) (hc : Q.lo ν ≤ c₂) : Rect4D where
  lo := Q.lo
  hi := Function.update Q.hi ν c₂
  hle := fun μ => by
    by_cases h : μ = ν
    · subst h; simp [hc]
    · simp [h, Q.hle μ]

/-- Right sub-box of `Q` obtained by raising the lower face along axis `ν` to `c₁`. -/
def Rect4D.cutRight (Q : Rect4D) (ν : Fin 4) (c₁ : ℤ) (hc : c₁ ≤ Q.hi ν) : Rect4D where
  lo := Function.update Q.lo ν c₁
  hi := Q.hi
  hle := fun μ => by
    by_cases h : μ = ν
    · subst h; simp [hc]
    · simp [h, Q.hle μ]

/-- Overlap slab of `Q` along axis `ν` between `c₁` and `c₂`. -/
def Rect4D.cutSlab (Q : Rect4D) (ν : Fin 4) (c₁ c₂ : ℤ) (hc : c₁ ≤ c₂) : Rect4D where
  lo := Function.update Q.lo ν c₁
  hi := Function.update Q.hi ν c₂
  hle := fun μ => by
    by_cases h : μ = ν
    · subst h; simp [hc]
    · simp [h, Q.hle μ]

lemma Rect4D.cutLeft_sideLen (Q : Rect4D) (ν : Fin 4) (c₂ : ℤ) (hc : Q.lo ν ≤ c₂) (μ : Fin 4) :
    (Q.cutLeft ν c₂ hc).sideLen μ = if μ = ν then (c₂ - Q.lo ν).toNat else Q.sideLen μ := by
  unfold Rect4D.sideLen Rect4D.cutLeft
  by_cases h : μ = ν
  · subst h; simp
  · simp [h]

lemma Rect4D.cutRight_sideLen (Q : Rect4D) (ν : Fin 4) (c₁ : ℤ) (hc : c₁ ≤ Q.hi ν) (μ : Fin 4) :
    (Q.cutRight ν c₁ hc).sideLen μ = if μ = ν then (Q.hi ν - c₁).toNat else Q.sideLen μ := by
  unfold Rect4D.sideLen Rect4D.cutRight
  by_cases h : μ = ν
  · subst h; simp
  · simp [h]

lemma rectLinks_cutLeft_subset (Λ : SymmetricBox) (Q : Rect4D) (ν : Fin 4) (c₂ : ℤ)
    (hc1 : Q.lo ν ≤ c₂) (hc2 : c₂ ≤ Q.hi ν) :
    rectLinks Λ (Q.cutLeft ν c₂ hc1) ⊆ rectLinks Λ Q := by
  intro l hl
  simp only [rectLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  intro μ
  have hμ := hl μ
  dsimp only [Rect4D.cutLeft] at hμ
  by_cases h : μ = ν
  · subst h; simp only [Function.update_self] at hμ; exact ⟨hμ.1, hμ.2.trans hc2⟩
  · simp only [Function.update_of_ne h] at hμ; exact hμ

lemma rectLinks_cutRight_subset (Λ : SymmetricBox) (Q : Rect4D) (ν : Fin 4) (c₁ : ℤ)
    (hc1 : Q.lo ν ≤ c₁) (hc2 : c₁ ≤ Q.hi ν) :
    rectLinks Λ (Q.cutRight ν c₁ hc2) ⊆ rectLinks Λ Q := by
  intro l hl
  simp only [rectLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  intro μ
  have hμ := hl μ
  dsimp only [Rect4D.cutRight] at hμ
  by_cases h : μ = ν
  · subst h; simp only [Function.update_self] at hμ; exact ⟨hc1.trans hμ.1, hμ.2⟩
  · simp only [Function.update_of_ne h] at hμ; exact hμ

lemma rectLinks_cut_union (Λ : SymmetricBox) (Q : Rect4D) (ν : Fin 4) (c₁ c₂ : ℤ)
    (hc1 : Q.lo ν ≤ c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ ≤ Q.hi ν) :
    rectLinks Λ (Q.cutLeft ν c₂ (hc1.trans hc12)) ∪
        rectLinks Λ (Q.cutRight ν c₁ (hc12.trans hc2)) = rectLinks Λ Q := by
  refine Finset.Subset.antisymm
    (Finset.union_subset (rectLinks_cutLeft_subset Λ Q ν c₂ _ hc2)
      (rectLinks_cutRight_subset Λ Q ν c₁ hc1 _)) ?_
  intro l hl
  rw [Finset.mem_union]
  simp only [rectLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  by_cases hle : l.1.site ν + unitStep l.1.dir ν ≤ c₂
  · left
    intro μ
    dsimp only [Rect4D.cutLeft]
    by_cases h : μ = ν
    · subst h; simp [hl μ, hle]
    · simp [h, hl μ]
  · right
    intro μ
    dsimp only [Rect4D.cutRight]
    by_cases h : μ = ν
    · subst h
      have hu : unitStep l.1.dir μ ≤ 1 := by unfold unitStep; split_ifs <;> omega
      simp only [Function.update_self]
      exact ⟨by omega, (hl μ).2⟩
    · simp [h, hl μ]

lemma rectLinks_cut_inter (Λ : SymmetricBox) (Q : Rect4D) (ν : Fin 4) (c₁ c₂ : ℤ)
    (hc1 : Q.lo ν ≤ c₁) (hc12 : c₁ ≤ c₂) (hc2 : c₂ ≤ Q.hi ν) :
    rectLinks Λ (Q.cutLeft ν c₂ (hc1.trans hc12)) ∩
        rectLinks Λ (Q.cutRight ν c₁ (hc12.trans hc2)) =
      rectLinks Λ (Q.cutSlab ν c₁ c₂ hc12) := by
  ext l
  simp only [Finset.mem_inter, rectLinks, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hL, hR⟩ μ
    dsimp only [Rect4D.cutSlab]
    by_cases h : μ = ν
    · subst h
      have h1 := hL μ; have h2 := hR μ
      simp only [Rect4D.cutLeft, Rect4D.cutRight, Function.update_self] at h1 h2 ⊢
      exact ⟨h2.1, h1.2⟩
    · have h1 := hL μ
      simp only [Rect4D.cutLeft, Function.update_of_ne h] at h1 ⊢
      exact h1
  · intro hS
    constructor <;> intro μ
    · have hμ := hS μ
      dsimp only [Rect4D.cutLeft, Rect4D.cutSlab] at hμ ⊢
      by_cases h : μ = ν
      · subst h; simp only [Function.update_self] at hμ ⊢; exact ⟨hc1.trans hμ.1, hμ.2⟩
      · simp only [Function.update_of_ne h] at hμ ⊢; exact hμ
    · have hμ := hS μ
      dsimp only [Rect4D.cutRight, Rect4D.cutSlab] at hμ ⊢
      by_cases h : μ = ν
      · subst h; simp only [Function.update_self] at hμ ⊢; exact ⟨hμ.1, hμ.2.trans hc2⟩
      · simp only [Function.update_of_ne h] at hμ ⊢; exact hμ

lemma rectLinks_cutSlab_disjoint (Λ : SymmetricBox) (Q : Rect4D) (ν : Fin 4)
    {c₁ c₂ c₁' c₂' : ℤ} (h12 : c₁ ≤ c₂) (h12' : c₁' ≤ c₂') (hlt : c₂ < c₁') :
    Disjoint (rectLinks Λ (Q.cutSlab ν c₁ c₂ h12)) (rectLinks Λ (Q.cutSlab ν c₁' c₂' h12')) := by
  rw [Finset.disjoint_left]
  intro l hl1 hl2
  have h1 := (Finset.mem_filter.mp hl1).2 ν
  have h2 := (Finset.mem_filter.mp hl2).2 ν
  simp only [Rect4D.cutSlab, Function.update_self] at h1 h2
  have hu : 0 ≤ unitStep l.1.dir ν := by unfold unitStep; split_ifs <;> omega
  omega

/-- **Dobrushin–Shlosman Exponential Slab-Mixing Condition (`DS` for 4D Wilson Gibbs measures)**:
    constants `C_mix ≥ 0`, `m > 0` such that across every finite box `Λ`, every rectangular sub-box
    `Q`, every axis `ν`, every boundary condition `η`, and every slab cut `c₁ < c₂` of thickness
    `d = (c₂ - c₁).toNat` where `ε = C_mix * (Q.maxSideLen + 2)³ * exp(-m d) < 1 / 2`, the
    conditional Wilson measure on `rectLinks Λ Q` obeys `L¹ × L¹` covariance mixing with constant `ε`. -/
def SatisfiesWilsonDSSlabMixing (N : ℕ) (β C_mix m : ℝ) : Prop :=
  0 ≤ C_mix ∧ 0 < m ∧
  ∀ (Λ : SymmetricBox) (Q : Rect4D) (ν : Fin 4) (c₁ c₂ : ℤ)
    (hc1 : Q.lo ν ≤ c₁) (hc12 : c₁ < c₂) (hc2 : c₂ ≤ Q.hi ν),
    let d : ℕ := (c₂ - c₁).toNat
    let ε : ℝ := C_mix * ((Q.maxSideLen + 2 : ℝ) ^ 3) * Real.exp (-m * (d : ℝ))
    ε < 1 / 2 →
    ∀ η : FiniteBoxConfig N Λ,
      SatisfiesBlockL1CovMixing N β Λ (rectLinks Λ Q) η
        (rectLinks Λ (Q.cutLeft ν c₂ (hc1.trans hc12.le)))
        (rectLinks Λ (Q.cutRight ν c₁ (hc12.le.trans hc2))) ε

/-- Monotonicity of `SatisfiesBlockL1CovMixing` in the mixing constant `ε`. -/
lemma satisfiesBlockL1CovMixing_mono {N : ℕ} {β : ℝ} {Λ : SymmetricBox}
    {R A B : Finset Λ.boxLinks} {η : FiniteBoxConfig N Λ} {ε₁ ε₂ : ℝ}
    (hle : ε₁ ≤ ε₂) (h : SatisfiesBlockL1CovMixing N β Λ R η A B ε₁) :
    SatisfiesBlockL1CovMixing N β Λ R η A B ε₂ := by
  intro u v hu hv hui hvi hu0 hv0
  refine (h u v hu hv hui hvi hu0 hv0).trans ?_
  have ha : 0 ≤ ∫ x, |u x| ∂(blockWilsonMeasure N β Λ R η) := integral_nonneg fun _ => abs_nonneg _
  have hb : 0 ≤ ∫ x, |v x| ∂(blockWilsonMeasure N β Λ R η) := integral_nonneg fun _ => abs_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle ha) hb

/-- **Weighted Cesi Relative-Entropy Quasi-Factorization Predicate**:
    existence of a finite family `ℬ` of base-scale (`≤ L₀`) rectangular sub-blocks of `R` and
    nonnegative weights `w` (independent of observable `f` and boundary condition `η`) with
    uniform link multiplicity `∑_{B ∋ l} w B ≤ C` and exact conditional-entropy quasi-factorization
    `Ent_R(f) ≤ ∑ B ∈ ℬ, w B * E_R[Ent_B(f)]` for every positive continuous `f`. -/
def HasWeightedBlockQF (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (R : Finset Λ.boxLinks) (L₀ : ℕ) (C : ℝ) : Prop :=
  ∃ (ℬ : Finset (Finset Λ.boxLinks)) (w : Finset Λ.boxLinks → ℝ),
    (∀ B ∈ ℬ, B ⊆ R ∧ ∃ Q' : Rect4D, Q'.maxSideLen ≤ L₀ ∧ B = rectLinks Λ Q') ∧
    (∀ B ∈ ℬ, 0 ≤ w B) ∧
    (∀ l : Λ.boxLinks, l ∈ R → ∑ B ∈ ℬ.filter (fun B => l ∈ B), w B ≤ C) ∧
    (∀ (η : FiniteBoxConfig N Λ) (f : FiniteBoxConfig N Λ → ℝ),
      Continuous f → (∀ U, 0 < f U) →
      blockWilsonEntropy N β Λ R f η ≤
        ∑ B ∈ ℬ, w B * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
          (blockWilsonEntropy N β Λ B f) η)

/-- Geometric `3/2`-ratio Cesi scale sequence `L_0 = 8 * M`, `L_{k+1} = L_k + ⌊L_k / 2⌋`. -/
def cesiScaleLen (M : ℕ) : ℕ → ℕ
  | 0 => 8 * M
  | k + 1 => cesiScaleLen M k + cesiScaleLen M k / 2

/-- Number of disjoint overlap cuts at scale `k`: `s_k = 2^{⌊k / 6⌋}`. -/
def cesiCutCount (k : ℕ) : ℕ := 2 ^ (k / 6)

/-- Overlap slab thickness at scale `k`: `d_k = 2 * M * 2^{⌊k / 6⌋}`. -/
def cesiSlabThick (M k : ℕ) : ℕ := 2 * M * cesiCutCount k

/-- One-step Cesi degradation factor `((1 - ε) / (1 - 2 ε)) * (1 + 1 / s)`. -/
def cesiStepFactor (ε : ℝ) (s : ℕ) : ℝ :=
  ((1 - ε) / (1 - 2 * ε)) * (1 + 1 / (s : ℝ))

lemma cesiScaleLen_ge_eight {M : ℕ} (hM : 1 ≤ M) : ∀ k : ℕ, 8 ≤ cesiScaleLen M k
  | 0 => by simp [cesiScaleLen]; omega
  | k + 1 => by
      have ih := cesiScaleLen_ge_eight hM k
      simp only [cesiScaleLen]; omega

lemma cesiScaleLen_mono (M : ℕ) (k : ℕ) : cesiScaleLen M k ≤ cesiScaleLen M (k + 1) := by
  simp only [cesiScaleLen]; omega

lemma cesiScaleLen_ge_add {M : ℕ} (hM : 1 ≤ M) : ∀ k : ℕ, 8 * M + k ≤ cesiScaleLen M k
  | 0 => by simp [cesiScaleLen]
  | k + 1 => by
      have ih := cesiScaleLen_ge_add hM k
      have h8 := cesiScaleLen_ge_eight hM k
      simp only [cesiScaleLen]; omega

lemma cesiScaleLen_lower_geom {M : ℕ} (hM : 1 ≤ M) :
    ∀ k : ℕ, ((8 * M : ℕ) : ℝ) * ((4 / 3 : ℝ) ^ k) ≤ (cesiScaleLen M k : ℝ)
  | 0 => by simp [cesiScaleLen]
  | k + 1 => by
      have ih := cesiScaleLen_lower_geom hM k
      have h8 := cesiScaleLen_ge_eight hM k
      have hnat : 4 * cesiScaleLen M k ≤ 3 * cesiScaleLen M (k + 1) := by
        simp only [cesiScaleLen]; omega
      have hreal : (4 : ℝ) * (cesiScaleLen M k : ℝ) ≤ 3 * (cesiScaleLen M (k + 1) : ℝ) := by
        exact_mod_cast hnat
      rw [pow_succ]
      nlinarith

lemma cesiScaleLen_upper_geom (M : ℕ) :
    ∀ k : ℕ, (cesiScaleLen M k : ℝ) ≤ ((8 * M : ℕ) : ℝ) * ((3 / 2 : ℝ) ^ k)
  | 0 => by simp [cesiScaleLen]
  | k + 1 => by
      have ih := cesiScaleLen_upper_geom M k
      have hnat : 2 * cesiScaleLen M (k + 1) ≤ 3 * cesiScaleLen M k := by
        simp only [cesiScaleLen]; omega
      have hreal : (2 : ℝ) * (cesiScaleLen M (k + 1) : ℝ) ≤ 3 * (cesiScaleLen M k : ℝ) := by
        exact_mod_cast hnat
      rw [pow_succ]
      nlinarith

lemma cesiCutCount_pos (k : ℕ) : 1 ≤ cesiCutCount k :=
  Nat.one_le_pow _ _ (by omega)

lemma cesiCutCount_sq_le_geom (k : ℕ) :
    ((cesiCutCount k : ℝ) ^ 2) ≤ (4 / 3 : ℝ) ^ k := by
  have h4 : (4 : ℝ) ≤ (4 / 3 : ℝ) ^ 6 := by norm_num
  have h1 : ((cesiCutCount k : ℝ) ^ 2) = (4 : ℝ) ^ (k / 6) := by
    unfold cesiCutCount
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h1]
  calc (4 : ℝ) ^ (k / 6)
      ≤ ((4 / 3 : ℝ) ^ 6) ^ (k / 6) := pow_le_pow_left₀ (by norm_num) h4 (k / 6)
    _ = (4 / 3 : ℝ) ^ (6 * (k / 6)) := (pow_mul _ _ _).symm
    _ ≤ (4 / 3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le k 6)

/-- Exact slab-packing feasibility: `s_k * (d_k + 1) ≤ ⌊L_k / 2⌋ ≤ 2 L_k - L_{k+1}`. -/
lemma cesi_slab_packing_fits {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    cesiCutCount k * (cesiSlabThick M k + 1) ≤ cesiScaleLen M k / 2 := by
  have hgeom := cesiScaleLen_lower_geom hM k
  have hq2 := cesiCutCount_sq_le_geom k
  have h8r : ((8 * M * (cesiCutCount k) ^ 2 : ℕ) : ℝ) ≤ (cesiScaleLen M k : ℝ) := by
    have hmul : ((8 * M : ℕ) : ℝ) * ((cesiCutCount k : ℝ) ^ 2) ≤ (cesiScaleLen M k : ℝ) :=
      (mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg _)).trans hgeom
    simpa [Nat.cast_mul, Nat.cast_pow] using hmul
  have h8n : 8 * M * (cesiCutCount k) ^ 2 ≤ cesiScaleLen M k := by exact_mod_cast h8r
  have hq1 : 1 ≤ cesiCutCount k := cesiCutCount_pos k
  have hle_q : cesiCutCount k ≤ M * (cesiCutCount k) ^ 2 := by
    have : 1 ≤ M * cesiCutCount k := Nat.mul_le_mul hM hq1
    calc cesiCutCount k = 1 * cesiCutCount k := (one_mul _).symm
      _ ≤ (M * cesiCutCount k) * cesiCutCount k := Nat.mul_le_mul_right _ this
      _ = M * (cesiCutCount k) ^ 2 := by ring
  unfold cesiSlabThick
  have h1 : cesiCutCount k * (2 * M * cesiCutCount k + 1) =
      2 * (M * (cesiCutCount k) ^ 2) + cesiCutCount k := by ring
  have h8m : 8 * (M * (cesiCutCount k) ^ 2) = 8 * M * (cesiCutCount k) ^ 2 := by ring
  rw [h1]
  omega

/-- Elementary linear lower bound `n + 1 ≤ 2 ^ n` for all `n : ℕ`. -/
lemma nat_succ_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := nat_succ_le_two_pow n
      rw [pow_succ]; omega

/-- Linear lower bound on slab thickness: `(M : ℝ) / 3 * (k + 1) ≤ cesiSlabThick M k`. -/
lemma cesiSlabThick_ge_linear (M k : ℕ) :
    ((M : ℝ) / 3) * ((k : ℝ) + 1) ≤ (cesiSlabThick M k : ℝ) := by
  have h1 : k / 6 + 1 ≤ cesiCutCount k := nat_succ_le_two_pow (k / 6)
  have h2 : k + 1 ≤ 6 * cesiCutCount k := by omega
  have h3 : M * (k + 1) ≤ 3 * cesiSlabThick M k := by
    unfold cesiSlabThick
    calc M * (k + 1) ≤ M * (6 * cesiCutCount k) := Nat.mul_le_mul_left M h2
      _ = 3 * (2 * M * cesiCutCount k) := by ring
  have h3r : (M : ℝ) * ((k : ℝ) + 1) ≤ 3 * (cesiSlabThick M k : ℝ) := by exact_mod_cast h3
  linarith

/-- Uniform geometric bound on the inverse cut-count series: `∑_{k < K} 1 / s_k ≤ 12` for ALL `K`. -/
lemma sum_inv_cesiCutCount_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 : ℝ) / (cesiCutCount k : ℝ)) ≤ 12 := by
  have hle_6K : ∑ k ∈ Finset.range K, ((1 : ℝ) / (cesiCutCount k : ℝ)) ≤
      ∑ k ∈ Finset.range (6 * K), ((1 : ℝ) / (cesiCutCount k : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => by positivity)
  have hgroup : ∀ n : ℕ,
      ∑ k ∈ Finset.range (6 * n), ((1 : ℝ) / (cesiCutCount k : ℝ)) =
        6 * ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : 6 * (n + 1) = 6 * n + 6 := by omega
      rw [hsplit, Finset.sum_range_add, ih, Finset.sum_range_succ (fun j => (1 / 2 : ℝ) ^ j) n, mul_add]
      congr 1
      have hterm : ∀ r ∈ Finset.range 6,
          (1 : ℝ) / (cesiCutCount (6 * n + r) : ℝ) = (1 / 2 : ℝ) ^ n := by
        intro r hr
        have hr6 : r < 6 := Finset.mem_range.mp hr
        have hdiv : (6 * n + r) / 6 = n := by omega
        unfold cesiCutCount
        rw [hdiv]
        push_cast
        rw [one_div_pow, one_div]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
  have hgeom : ∑ j ∈ Finset.range K, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    have h1 : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K) := by ring
    rw [h1]
    linarith
  calc ∑ k ∈ Finset.range K, ((1 : ℝ) / (cesiCutCount k : ℝ))
      ≤ ∑ k ∈ Finset.range (6 * K), ((1 : ℝ) / (cesiCutCount k : ℝ)) := hle_6K
    _ = 6 * ∑ j ∈ Finset.range K, ((1 / 2 : ℝ) ^ j) := hgroup K
    _ ≤ 6 * 2 := by linarith
    _ = 12 := by norm_num

/-- Choice of base-scale integer parameter `M` for given mixing constants `C_mix ≥ 0`, `m > 0`,
    ensuring `ε_k ≤ (1 / 4) * (1 / 2)^k` at EVERY scale `k : ℕ`. -/
lemma exists_cesi_base_param {C_mix m : ℝ} (hC : 0 ≤ C_mix) (hm : 0 < m) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ k : ℕ,
        C_mix * (((cesiScaleLen M (k + 1) : ℝ) + 2) ^ 3) *
          Real.exp (-m * (cesiSlabThick M k : ℝ)) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
  set B : ℝ := max (max 1 (21 / m)) (4 * C_mix * (24 : ℝ) ^ 3 * 24 * 81 / m ^ 4)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt B
  have hM1r : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hM_gt
  have hM1 : 1 ≤ M := by exact_mod_cast hM1r.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_21 : 21 / m ≤ (M : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hM_gt.le
  have hM_C : 4 * C_mix * (24 : ℝ) ^ 3 * 24 * 81 / m ^ 4 ≤ (M : ℝ) :=
    (le_max_right _ _).trans hM_gt.le
  refine ⟨M, hM1, fun k => ?_⟩
  set x : ℝ := m * (M : ℝ) / 3
  have hx_ge7 : 7 ≤ x := by
    have h1 : 21 ≤ (M : ℝ) * m := (div_le_iff₀ hm).mp hM_21
    dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  -- Bound `exp(-x) ≤ 1 / 8`.
  have hexp_18 : Real.exp (-x) ≤ 1 / 8 := by
    have h1 : x + 1 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h8 : (8 : ℝ) ≤ Real.exp x := by linarith
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8) h8
    simpa only [one_div] using hinv
  -- Bound `exp(-x) ≤ 24 / x⁴` via Taylor series `Real.sum_le_exp_of_nonneg hx 5`.
  have hexp_x4 : Real.exp (-x) ≤ 24 / x ^ 4 := by
    have htay := Real.sum_le_exp_of_nonneg hx_pos.le 5
    have hsum_ge : x ^ 4 / 24 ≤ ∑ i ∈ Finset.range 5, x ^ i / (i.factorial : ℝ) := by
      have hterm : x ^ 4 / (Nat.factorial 4 : ℝ) ≤
          ∑ i ∈ Finset.range 5, x ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
      simpa [Nat.factorial] using hterm
    have hge : x ^ 4 / 24 ≤ Real.exp x := hsum_ge.trans htay
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos 4)]
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (Real.exp_pos x).le)
    rw [inv_mul_cancel₀ (Real.exp_pos x).ne'] at hmul
    linarith
  -- Bound `((L_{k+1} + 2)³) ≤ 24³ M³ * 4^k`.
  have hL_ub : ((cesiScaleLen M (k + 1) : ℝ) + 2) ^ 3 ≤
      (24 : ℝ) ^ 3 * (M : ℝ) ^ 3 * (4 : ℝ) ^ k := by
    have h8 : (8 : ℝ) ≤ (cesiScaleLen M (k + 1) : ℝ) := by
      exact_mod_cast cesiScaleLen_ge_eight hM1 (k + 1)
    have hgeom := cesiScaleLen_upper_geom M (k + 1)
    have h1 : (cesiScaleLen M (k + 1) : ℝ) + 2 ≤ 24 * (M : ℝ) * (3 / 2 : ℝ) ^ k := by
      rw [pow_succ] at hgeom
      push_cast at hgeom
      linarith
    have h3 : ((cesiScaleLen M (k + 1) : ℝ) + 2) ^ 3 ≤
        (24 * (M : ℝ) * (3 / 2 : ℝ) ^ k) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have h32 : ((3 / 2 : ℝ) ^ k) ^ 3 ≤ (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      refine pow_le_pow_left₀ (by positivity) (by norm_num) k
    calc ((cesiScaleLen M (k + 1) : ℝ) + 2) ^ 3
        ≤ (24 * (M : ℝ) * (3 / 2 : ℝ) ^ k) ^ 3 := h3
      _ = (24 : ℝ) ^ 3 * (M : ℝ) ^ 3 * ((3 / 2 : ℝ) ^ k) ^ 3 := by ring
      _ ≤ (24 : ℝ) ^ 3 * (M : ℝ) ^ 3 * (4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left h32 (by positivity)
  -- Bound `exp(-m * d_k) ≤ exp(-x) * (exp(-x))^k`.
  have hexp_dk : Real.exp (-m * (cesiSlabThick M k : ℝ)) ≤
      Real.exp (-x) * (Real.exp (-x)) ^ k := by
    have hlin := cesiSlabThick_ge_linear M k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmx : x + (k : ℝ) * x = m * (((M : ℝ) / 3) * ((k : ℝ) + 1)) := by
      dsimp only [x]; ring
    nlinarith
  -- Bound prefactor `C_mix * 24³ M³ * exp(-x) ≤ 1 / 4`.
  have hpref : C_mix * (24 : ℝ) ^ 3 * (M : ℝ) ^ 3 * Real.exp (-x) ≤ 1 / 4 := by
    have hdiv : 4 * C_mix * (24 : ℝ) ^ 3 * 24 * 81 ≤ m ^ 4 * (M : ℝ) := by
      have h := (div_le_iff₀ (pow_pos hm 4)).mp hM_C
      linarith
    have h1 : (24 : ℝ) / x ^ 4 = 24 * 81 / (m ^ 4 * (M : ℝ) ^ 4) := by
      dsimp only [x]
      field_simp [hm.ne', hM_pos.ne']
      ring
    have h2 : C_mix * (24 : ℝ) ^ 3 * (M : ℝ) ^ 3 * (24 / x ^ 4) ≤ 1 / 4 := by
      rw [h1]
      have hden_pos : 0 < m ^ 4 * (M : ℝ) ^ 4 := by positivity
      have hlhs_eq : C_mix * (24 : ℝ) ^ 3 * (M : ℝ) ^ 3 * (24 * 81 / (m ^ 4 * (M : ℝ) ^ 4)) =
          (C_mix * (24 : ℝ) ^ 3 * 24 * 81) / (m ^ 4 * (M : ℝ)) := by
        field_simp [hm.ne', hM_pos.ne']
      rw [hlhs_eq, div_le_iff₀ (mul_pos (pow_pos hm 4) hM_pos)]
      linarith
    exact (mul_le_mul_of_nonneg_left hexp_x4 (by positivity)).trans h2
  -- Combine prefactor and geometric factor `4^k * (1/8)^k = (1/2)^k`.
  calc C_mix * (((cesiScaleLen M (k + 1) : ℝ) + 2) ^ 3) *
          Real.exp (-m * (cesiSlabThick M k : ℝ))
      ≤ C_mix * ((24 : ℝ) ^ 3 * (M : ℝ) ^ 3 * (4 : ℝ) ^ k) *
          (Real.exp (-x) * (Real.exp (-x)) ^ k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL_ub hC) hexp_dk
          (Real.exp_pos _).le (by positivity)
    _ = (C_mix * (24 : ℝ) ^ 3 * (M : ℝ) ^ 3 * Real.exp (-x)) *
          ((4 : ℝ) ^ k * (Real.exp (-x)) ^ k) := by ring
    _ ≤ (1 / 4 : ℝ) * ((4 : ℝ) ^ k * (1 / 8 : ℝ) ^ k) :=
        mul_le_mul hpref
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hexp_18 k) (by positivity))
          (by positivity) (by norm_num)
    _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num

/-- Uniform upper bound on the cumulative 4D Cesi multiscale degradation product:
    whenever `0 ≤ ε k ≤ (1 / 4) * (1 / 2)^k`, the product up to scale `(k, j)` (`j ≤ 4`)
    never exceeds `Real.exp 52`. -/
lemma cesi_cumul_factor_le_exp52 (ε : ℕ → ℝ)
    (hε0 : ∀ t, 0 ≤ ε t) (hε_ub : ∀ t, ε t ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t)
    (k j : ℕ) (hj : j ≤ 4) :
    (∏ t ∈ Finset.range k, (cesiStepFactor (ε t) (cesiCutCount t)) ^ 4) *
      (cesiStepFactor (ε k) (cesiCutCount k)) ^ j ≤ Real.exp 52 := by
  have hε_lt : ∀ t, ε t < 1 / 2 := fun t => by
    have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [hε_ub t]
  have hstep_ge1 : ∀ t, 1 ≤ cesiStepFactor (ε t) (cesiCutCount t) := fun t => by
    unfold cesiStepFactor
    have h12 : 0 < 1 - 2 * ε t := by linarith [hε_lt t]
    have h1 : 1 ≤ (1 - ε t) / (1 - 2 * ε t) := by
      rw [one_le_div h12]; linarith [hε0 t]
    have h2 : 1 ≤ 1 + 1 / (cesiCutCount t : ℝ) := le_add_of_nonneg_right (by positivity)
    nlinarith
  have hstep_le_exp : ∀ t, cesiStepFactor (ε t) (cesiCutCount t) ≤
      Real.exp (2 * ε t + 1 / (cesiCutCount t : ℝ)) := fun t => by
    unfold cesiStepFactor
    have h12 : 1 / 2 ≤ 1 - 2 * ε t := by
      have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [hε_ub t]
    have h12_pos : 0 < 1 - 2 * ε t := by linarith
    have hfrac : (1 - ε t) / (1 - 2 * ε t) ≤ 1 + 2 * ε t := by
      rw [div_le_iff₀ h12_pos]
      nlinarith [hε0 t]
    have he1 : (1 - ε t) / (1 - 2 * ε t) ≤ Real.exp (2 * ε t) :=
      hfrac.trans (by linarith [Real.add_one_le_exp (2 * ε t)])
    have he2 : 1 + 1 / (cesiCutCount t : ℝ) ≤ Real.exp (1 / (cesiCutCount t : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (cesiCutCount t : ℝ))]
    rw [Real.exp_add]
    exact mul_le_mul he1 he2 (by positivity) (Real.exp_pos _).le
  have hpow_j : (cesiStepFactor (ε k) (cesiCutCount k)) ^ j ≤
      (cesiStepFactor (ε k) (cesiCutCount k)) ^ 4 :=
    pow_le_pow_right₀ (hstep_ge1 k) hj
  have hprod_le :
      (∏ t ∈ Finset.range k, (cesiStepFactor (ε t) (cesiCutCount t)) ^ 4) *
        (cesiStepFactor (ε k) (cesiCutCount k)) ^ j ≤
      ∏ t ∈ Finset.range (k + 1), Real.exp (4 * (2 * ε t + 1 / (cesiCutCount t : ℝ))) := by
    calc (∏ t ∈ Finset.range k, (cesiStepFactor (ε t) (cesiCutCount t)) ^ 4) *
            (cesiStepFactor (ε k) (cesiCutCount k)) ^ j
        ≤ (∏ t ∈ Finset.range k, (cesiStepFactor (ε t) (cesiCutCount t)) ^ 4) *
            (cesiStepFactor (ε k) (cesiCutCount k)) ^ 4 :=
          mul_le_mul_of_nonneg_left hpow_j
            (Finset.prod_nonneg fun t _ => pow_nonneg (by linarith [hstep_ge1 t]) 4)
      _ = ∏ t ∈ Finset.range (k + 1), (cesiStepFactor (ε t) (cesiCutCount t)) ^ 4 :=
          (Finset.prod_range_succ _ k).symm
      _ ≤ ∏ t ∈ Finset.range (k + 1), Real.exp (4 * (2 * ε t + 1 / (cesiCutCount t : ℝ))) := by
          refine prod_le_prod_of_nonneg (Finset.range (k + 1))
            (fun t _ => pow_nonneg (by linarith [hstep_ge1 t]) 4) fun t _ => ?_
          have h4 := pow_le_pow_left₀ (by linarith [hstep_ge1 t]) (hstep_le_exp t) 4
          simpa [← Real.exp_nat_mul] using h4
  have hsum_eps : ∑ t ∈ Finset.range (k + 1), (2 * ε t) ≤ 1 := by
    calc ∑ t ∈ Finset.range (k + 1), (2 * ε t)
        ≤ ∑ t ∈ Finset.range (k + 1), ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) :=
          Finset.sum_le_sum fun t _ => by linarith [hε_ub t]
      _ = (1 / 2 : ℝ) * ∑ t ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ t) := by rw [← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * 2 := by
          have hg : ∑ t ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ t) ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
            have h1 : ((1 / 2 : ℝ) ^ (k + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by ring
            rw [h1]
            linarith
          linarith
      _ = 1 := by norm_num
  have hsum_tot : ∑ t ∈ Finset.range (k + 1), 4 * (2 * ε t + 1 / (cesiCutCount t : ℝ)) ≤ 52 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hs := sum_inv_cesiCutCount_le (k + 1)
    linarith
  calc (∏ t ∈ Finset.range k, (cesiStepFactor (ε t) (cesiCutCount t)) ^ 4) *
          (cesiStepFactor (ε k) (cesiCutCount k)) ^ j
      ≤ ∏ t ∈ Finset.range (k + 1), Real.exp (4 * (2 * ε t + 1 / (cesiCutCount t : ℝ))) := hprod_le
    _ = Real.exp (∑ t ∈ Finset.range (k + 1), 4 * (2 * ε t + 1 / (cesiCutCount t : ℝ))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp 52 := Real.exp_le_exp.mpr hsum_tot

/-- Single-axis step for `HasWeightedBlockQF`: combining `s ≥ 1` disjoint-overlap covers
    `(A r, B r)` with mixing `ε < 1 / 2` and sub-block weight bound `C_sub` yields a weighted
    quasi-factorization of `R` with weight bound `cesiStepFactor ε s * C_sub`. -/
lemma hasWeightedBlockQF_cut_step {N : ℕ} {β : ℝ} {Λ : SymmetricBox}
    {R : Finset Λ.boxLinks} {L₀ s : ℕ} (hs : 1 ≤ s)
    (A B : Fin s → Finset Λ.boxLinks)
    (hcov : ∀ r : Fin s, A r ∪ B r = R)
    (hdisj : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (A r₁ ∩ B r₁) (A r₂ ∩ B r₂))
    {ε C_sub : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2) (hC : 0 ≤ C_sub)
    (hmix : ∀ (η : FiniteBoxConfig N Λ) (r : Fin s),
      SatisfiesBlockL1CovMixing N β Λ R η (A r) (B r) ε)
    (hA : ∀ r : Fin s, HasWeightedBlockQF N β Λ (A r) L₀ C_sub)
    (hB : ∀ r : Fin s, HasWeightedBlockQF N β Λ (B r) L₀ C_sub) :
    HasWeightedBlockQF N β Λ R L₀ (cesiStepFactor ε s * C_sub) := by
  classical
  have hAR : ∀ r : Fin s, A r ⊆ R := fun r => (hcov r) ▸ Finset.subset_union_left
  have hBR : ∀ r : Fin s, B r ⊆ R := fun r => (hcov r) ▸ Finset.subset_union_right
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h1e_pos : 0 < 1 - ε := by linarith
  have h12e_pos : 0 < 1 - 2 * ε := by linarith
  -- Choose the sub-block decompositions for each `r : Fin s`.
  let ℬA : Fin s → Finset (Finset Λ.boxLinks) := fun r => (hA r).choose
  let wA : Fin s → Finset Λ.boxLinks → ℝ := fun r => (hA r).choose_spec.choose
  have hwA_spec : ∀ r,
      (∀ X ∈ ℬA r, X ⊆ A r ∧ ∃ Q' : Rect4D, Q'.maxSideLen ≤ L₀ ∧ X = rectLinks Λ Q') ∧
      (∀ X ∈ ℬA r, 0 ≤ wA r X) ∧
      (∀ l : Λ.boxLinks, l ∈ A r → ∑ X ∈ (ℬA r).filter (fun X => l ∈ X), wA r X ≤ C_sub) ∧
      (∀ (η : FiniteBoxConfig N Λ) (f : FiniteBoxConfig N Λ → ℝ), Continuous f → (∀ U, 0 < f U) →
        blockWilsonEntropy N β Λ (A r) f η ≤
          ∑ X ∈ ℬA r, wA r X * WilsonDobrushinGap4D.wilsonBlockCond N β Λ (A r)
            (blockWilsonEntropy N β Λ X f) η) :=
    fun r => (hA r).choose_spec.choose_spec
  let ℬB : Fin s → Finset (Finset Λ.boxLinks) := fun r => (hB r).choose
  let wB : Fin s → Finset Λ.boxLinks → ℝ := fun r => (hB r).choose_spec.choose
  have hwB_spec : ∀ r,
      (∀ X ∈ ℬB r, X ⊆ B r ∧ ∃ Q' : Rect4D, Q'.maxSideLen ≤ L₀ ∧ X = rectLinks Λ Q') ∧
      (∀ X ∈ ℬB r, 0 ≤ wB r X) ∧
      (∀ l : Λ.boxLinks, l ∈ B r → ∑ X ∈ (ℬB r).filter (fun X => l ∈ X), wB r X ≤ C_sub) ∧
      (∀ (η : FiniteBoxConfig N Λ) (f : FiniteBoxConfig N Λ → ℝ), Continuous f → (∀ U, 0 < f U) →
        blockWilsonEntropy N β Λ (B r) f η ≤
          ∑ X ∈ ℬB r, wB r X * WilsonDobrushinGap4D.wilsonBlockCond N β Λ (B r)
            (blockWilsonEntropy N β Λ X f) η) :=
    fun r => (hB r).choose_spec.choose_spec
  let ℬR : Finset (Finset Λ.boxLinks) := Finset.univ.biUnion fun r : Fin s => ℬA r ∪ ℬB r
  set α : ℝ := ((1 - ε) / (1 - 2 * ε)) * ((1 : ℝ) / (s : ℝ))
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  let wR : Finset Λ.boxLinks → ℝ := fun X =>
    α * ∑ r : Fin s, ((if X ∈ ℬA r then wA r X else 0) + (if X ∈ ℬB r then wB r X else 0))
  have hℬA_sub : ∀ r, ℬA r ⊆ ℬR := fun r X hX =>
    Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_left _ hX⟩
  have hℬB_sub : ∀ r, ℬB r ⊆ ℬR := fun r X hX =>
    Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_union_right _ hX⟩
  refine ⟨ℬR, wR, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_biUnion.mp hX with ⟨r, _, hXr⟩
    rcases Finset.mem_union.mp hXr with hXA | hXB
    · obtain ⟨hsub, hQ⟩ := (hwA_spec r).1 X hXA
      exact ⟨hsub.trans (hAR r), hQ⟩
    · obtain ⟨hsub, hQ⟩ := (hwB_spec r).1 X hXB
      exact ⟨hsub.trans (hBR r), hQ⟩
  · intro X _
    refine mul_nonneg hα_nn (Finset.sum_nonneg fun r _ => add_nonneg ?_ ?_)
    · split_ifs with h
      · exact (hwA_spec r).2.1 X h
      · exact le_rfl
    · split_ifs with h
      · exact (hwB_spec r).2.1 X h
      · exact le_rfl
  · -- Link-multiplicity bound `∑_{X ∈ ℬR, l ∈ X} wR X ≤ cesiStepFactor ε s * C_sub`.
    intro l hlR
    dsimp only [wR]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hterm_r : ∀ r : Fin s,
        ∑ X ∈ ℬR.filter (fun X => l ∈ X),
            ((if X ∈ ℬA r then wA r X else 0) + (if X ∈ ℬB r then wB r X else 0)) ≤
          (if l ∈ A r then C_sub else 0) + (if l ∈ B r then C_sub else 0) := by
      intro r
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · have hrew : ∑ X ∈ ℬR.filter (fun X => l ∈ X), (if X ∈ ℬA r then wA r X else 0) =
            ∑ X ∈ (ℬA r).filter (fun X => l ∈ X), wA r X := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext X; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨_, hlX⟩, hXA⟩ => ⟨hXA, hlX⟩, fun ⟨hXA, hlX⟩ => ⟨⟨hℬA_sub r hXA, hlX⟩, hXA⟩⟩
        rw [hrew]
        by_cases hlA : l ∈ A r
        · simp only [hlA, ↓reduceIte]; exact (hwA_spec r).2.2.1 l hlA
        · simp only [hlA, ↓reduceIte]
          have hemp : (ℬA r).filter (fun X => l ∈ X) = ∅ := by
            ext X; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hXA hlX; exact hlA (((hwA_spec r).1 X hXA).1 hlX)
          rw [hemp, Finset.sum_empty]
      · have hrew : ∑ X ∈ ℬR.filter (fun X => l ∈ X), (if X ∈ ℬB r then wB r X else 0) =
            ∑ X ∈ (ℬB r).filter (fun X => l ∈ X), wB r X := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext X; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨_, hlX⟩, hXB⟩ => ⟨hXB, hlX⟩, fun ⟨hXB, hlX⟩ => ⟨⟨hℬB_sub r hXB, hlX⟩, hXB⟩⟩
        rw [hrew]
        by_cases hlB : l ∈ B r
        · simp only [hlB, ↓reduceIte]; exact (hwB_spec r).2.2.1 l hlB
        · simp only [hlB, ↓reduceIte]
          have hemp : (ℬB r).filter (fun X => l ∈ X) = ∅ := by
            ext X; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hXB hlX; exact hlB (((hwB_spec r).1 X hXB).1 hlX)
          rw [hemp, Finset.sum_empty]
    have hsum_r : ∑ r : Fin s, ((if l ∈ A r then C_sub else 0) + (if l ∈ B r then C_sub else 0)) ≤
        ((s : ℝ) + 1) * C_sub := by
      have hind : ∀ r : Fin s,
          (if l ∈ A r then C_sub else 0) + (if l ∈ B r then C_sub else 0) =
            C_sub + (if l ∈ A r ∩ B r then C_sub else 0) := by
        intro r
        have hmem : l ∈ A r ∨ l ∈ B r := Finset.mem_union.mp ((hcov r).symm ▸ hlR)
        rcases hmem with h1 | h2
        · by_cases h2 : l ∈ B r <;> simp [h1, h2]
        · by_cases h1 : l ∈ A r <;> simp [h1, h2]
      simp_rw [hind, Finset.sum_add_distrib]
      have hconst : ∑ _r : Fin s, C_sub = (s : ℝ) * C_sub := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hover : ∑ r : Fin s, (if l ∈ A r ∩ B r then C_sub else 0) ≤ C_sub := by
        by_cases hex : ∃ r₀ : Fin s, l ∈ A r₀ ∩ B r₀
        · obtain ⟨r₀, hr₀⟩ := hex
          rw [Finset.sum_eq_single r₀]
          · simp [hr₀]
          · intro r _ hne
            have hnot : l ∉ A r ∩ B r :=
              Finset.disjoint_left.mp (hdisj r₀ r hne.symm) hr₀
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ r₀)).elim
        · push Not at hex
          have hzero : ∑ r : Fin s, (if l ∈ A r ∩ B r then C_sub else 0) = 0 :=
            Finset.sum_eq_zero fun r _ => by simp [hex r]
          rw [hzero]; exact hC
      rw [hconst]; linarith
    have hcoeff : α * (((s : ℝ) + 1) * C_sub) = cesiStepFactor ε s * C_sub := by
      dsimp only [α, cesiStepFactor]
      field_simp [hs_pos.ne', h12e_pos.ne']
    calc α * ∑ r : Fin s, ∑ X ∈ ℬR.filter (fun X => l ∈ X),
            ((if X ∈ ℬA r then wA r X else 0) + (if X ∈ ℬB r then wB r X else 0))
        ≤ α * ∑ r : Fin s, ((if l ∈ A r then C_sub else 0) + (if l ∈ B r then C_sub else 0)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hterm_r r) hα_nn
      _ ≤ α * (((s : ℝ) + 1) * C_sub) := mul_le_mul_of_nonneg_left hsum_r hα_nn
      _ = cesiStepFactor ε s * C_sub := hcoeff
  · -- Relative-entropy quasi-factorization via `blockWilson_cut_averaging_entropy` + DLR tower.
    intro η f hf_cont hf_pos
    have havg := blockWilson_cut_averaging_entropy N β Λ R s hs A B hAR hBR η hε0 hε_half
      (hmix η) hf_cont hf_pos
    have hsub_A : ∀ r : Fin s,
        WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (A r) f) η ≤
          ∑ X ∈ ℬR, (if X ∈ ℬA r then wA r X else 0) *
            WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ X f) η := by
      intro r
      have h1 : WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (A r) f) η ≤
          WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
            (fun U => ∑ X ∈ ℬA r, wA r X *
              WilsonDobrushinGap4D.wilsonBlockCond N β Λ (A r) (blockWilsonEntropy N β Λ X f) U) η :=
        wilsonBlockCond_mono N β Λ R (continuous_blockWilsonEntropy N β Λ (A r) hf_cont)
          (continuous_finset_sum (ℬA r) fun X _ => continuous_const.mul
            (WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ (A r)
              (continuous_blockWilsonEntropy N β Λ X hf_cont)))
          (fun U => (hwA_spec r).2.2.2 U f hf_cont hf_pos) η
      rw [wilsonBlockCond_finset_sum N β Λ R (ℬA r)
        (fun X U => wA r X * WilsonDobrushinGap4D.wilsonBlockCond N β Λ (A r)
          (blockWilsonEntropy N β Λ X f) U)
        (fun X _ => continuous_const.mul (WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ (A r)
          (continuous_blockWilsonEntropy N β Λ X hf_cont))) η] at h1
      have h2 : ∑ X ∈ ℬA r, WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
            (fun U => wA r X * WilsonDobrushinGap4D.wilsonBlockCond N β Λ (A r)
              (blockWilsonEntropy N β Λ X f) U) η =
          ∑ X ∈ ℬA r, wA r X *
            WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ X f) η := by
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [wilsonBlockCond_const_mul,
          wilsonBlockCond_tower_one N β Λ (hAR r) (continuous_blockWilsonEntropy N β Λ X hf_cont) η]
      rw [h2] at h1
      refine h1.trans_eq ?_
      rw [← Finset.sum_subset (hℬA_sub r) (fun X _ hnot => by simp [hnot])]
      refine Finset.sum_congr rfl fun X hX => by simp [hX]
    have hsub_B : ∀ r : Fin s,
        WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (B r) f) η ≤
          ∑ X ∈ ℬR, (if X ∈ ℬB r then wB r X else 0) *
            WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ X f) η := by
      intro r
      have h1 : WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (B r) f) η ≤
          WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
            (fun U => ∑ X ∈ ℬB r, wB r X *
              WilsonDobrushinGap4D.wilsonBlockCond N β Λ (B r) (blockWilsonEntropy N β Λ X f) U) η :=
        wilsonBlockCond_mono N β Λ R (continuous_blockWilsonEntropy N β Λ (B r) hf_cont)
          (continuous_finset_sum (ℬB r) fun X _ => continuous_const.mul
            (WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ (B r)
              (continuous_blockWilsonEntropy N β Λ X hf_cont)))
          (fun U => (hwB_spec r).2.2.2 U f hf_cont hf_pos) η
      rw [wilsonBlockCond_finset_sum N β Λ R (ℬB r)
        (fun X U => wB r X * WilsonDobrushinGap4D.wilsonBlockCond N β Λ (B r)
          (blockWilsonEntropy N β Λ X f) U)
        (fun X _ => continuous_const.mul (WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ (B r)
          (continuous_blockWilsonEntropy N β Λ X hf_cont))) η] at h1
      have h2 : ∑ X ∈ ℬB r, WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
            (fun U => wB r X * WilsonDobrushinGap4D.wilsonBlockCond N β Λ (B r)
              (blockWilsonEntropy N β Λ X f) U) η =
          ∑ X ∈ ℬB r, wB r X *
            WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ X f) η := by
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [wilsonBlockCond_const_mul,
          wilsonBlockCond_tower_one N β Λ (hBR r) (continuous_blockWilsonEntropy N β Λ X hf_cont) η]
      rw [h2] at h1
      refine h1.trans_eq ?_
      rw [← Finset.sum_subset (hℬB_sub r) (fun X _ hnot => by simp [hnot])]
      refine Finset.sum_congr rfl fun X hX => by simp [hX]
    calc blockWilsonEntropy N β Λ R f η
        ≤ α * ∑ r : Fin s,
            (WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (A r) f) η +
             WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ (B r) f) η) := havg
      _ ≤ α * ∑ r : Fin s,
            ((∑ X ∈ ℬR, (if X ∈ ℬA r then wA r X else 0) *
                WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ X f) η) +
             (∑ X ∈ ℬR, (if X ∈ ℬB r then wB r X else 0) *
                WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ X f) η)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => add_le_add (hsub_A r) (hsub_B r)) hα_nn
      _ = α * ∑ r : Fin s, ∑ X ∈ ℬR,
            ((if X ∈ ℬA r then wA r X else 0) + (if X ∈ ℬB r then wB r X else 0)) *
              WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ X f) η := by
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun X _ => by ring
      _ = ∑ X ∈ ℬR, wR X *
            WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ X f) η := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun X _ => ?_
          dsimp only [wR, α]
          rw [← Finset.sum_mul]
          ring

/-- Monotonicity of `HasWeightedBlockQF` in the covering multiplicity bound `C`. -/
lemma hasWeightedBlockQF_mono_C {N : ℕ} {β : ℝ} {Λ : SymmetricBox} {R : Finset Λ.boxLinks}
    {L₀ : ℕ} {C₁ C₂ : ℝ} (hle : C₁ ≤ C₂) (h : HasWeightedBlockQF N β Λ R L₀ C₁) :
    HasWeightedBlockQF N β Λ R L₀ C₂ := by
  rcases h with ⟨ℬ, w, h1, h2, h3, h4⟩
  exact ⟨ℬ, w, h1, h2, fun l hl => (h3 l hl).trans hle, h4⟩

/-- **Cesi (2001) Multiscale Weighted Quasi-Factorization on ALL 4D Rectangular Regions**:
    under `SatisfiesWilsonDSSlabMixing N β C_mix m` (at ANY `β ≥ 0`), there exists a
    volume-independent base scale `L₀ ≥ 1` such that EVERY rectangular sub-box `Q : Rect4D` inside
    EVERY `Λ : SymmetricBox` admits a weighted base-scale (`≤ L₀`) conditional-entropy
    quasi-factorization with uniform link-multiplicity constant `≤ Real.exp 52`! -/
theorem cesi_multiscale_weighted_qf {N : ℕ} {β C_mix m : ℝ}
    (hmix : SatisfiesWilsonDSSlabMixing N β C_mix m) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ (Λ : SymmetricBox) (Q : Rect4D),
        HasWeightedBlockQF N β Λ (rectLinks Λ Q) L₀ (Real.exp 52) := by
  rcases hmix with ⟨hC0, hm0, hslab⟩
  obtain ⟨M, hM1, hM_eps⟩ := exists_cesi_base_param hC0 hm0
  let L₀ : ℕ := cesiScaleLen M 0
  have hL₀_ge1 : 1 ≤ L₀ := by dsimp only [L₀, cesiScaleLen]; omega
  let ε : ℕ → ℝ := fun k =>
    C_mix * (((cesiScaleLen M (k + 1) : ℝ) + 2) ^ 3) * Real.exp (-m * (cesiSlabThick M k : ℝ))
  have hε0 : ∀ k, 0 ≤ ε k := fun k => by dsimp only [ε]; positivity
  have hε_half : ∀ k, ε k < 1 / 2 := fun k => by
    have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [hM_eps k]
  let cumul : ℕ → ℕ → ℝ := fun k j =>
    (∏ t ∈ Finset.range k, (cesiStepFactor (ε t) (cesiCutCount t)) ^ 4) *
      (cesiStepFactor (ε k) (cesiCutCount k)) ^ j
  have hstep_ge1 : ∀ t, 1 ≤ cesiStepFactor (ε t) (cesiCutCount t) := fun t => by
    unfold cesiStepFactor
    have h12 : 0 < 1 - 2 * ε t := by linarith [hε_half t]
    have h1 : 1 ≤ (1 - ε t) / (1 - 2 * ε t) := by rw [one_le_div h12]; linarith [hε0 t]
    have h2 : 1 ≤ 1 + 1 / (cesiCutCount t : ℝ) := le_add_of_nonneg_right (by positivity)
    nlinarith
  have hcumul_nn : ∀ k j, 0 ≤ cumul k j := fun k j =>
    mul_nonneg (Finset.prod_nonneg fun t _ => pow_nonneg (by linarith [hstep_ge1 t]) 4)
      (pow_nonneg (by linarith [hstep_ge1 k]) j)
  -- Core induction on scale `k : ℕ`: every `Q` with `Q.maxSideLen ≤ cesiScaleLen M k` has
  -- `HasWeightedBlockQF ... L₀ (cumul k 0)`.
  have hind : ∀ (Λ : SymmetricBox) (k : ℕ) (Q : Rect4D),
      Q.maxSideLen ≤ cesiScaleLen M k →
      HasWeightedBlockQF N β Λ (rectLinks Λ Q) L₀ (cumul k 0) := by
    intro Λ k
    induction k with
    | zero =>
      intro Q hQ
      have hc0 : cumul 0 0 = 1 := by simp [cumul]
      rw [hc0]
      refine ⟨{rectLinks Λ Q}, fun _ => 1, ?_, ?_, ?_, ?_⟩
      · intro B hB
        rw [Finset.mem_singleton.mp hB]
        exact ⟨Finset.Subset.refl _, Q, hQ, rfl⟩
      · intro _ _; norm_num
      · intro l hl
        have hfilt : ({rectLinks Λ Q} : Finset (Finset Λ.boxLinks)).filter (fun B => l ∈ B) =
            {rectLinks Λ Q} := by
          ext B; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ hl⟩⟩
        rw [hfilt, Finset.sum_singleton]
      · intro η f hf_cont _
        rw [Finset.sum_singleton, one_mul]
        have hself : WilsonDobrushinGap4D.wilsonBlockCond N β Λ (rectLinks Λ Q)
            (blockWilsonEntropy N β Λ (rectLinks Λ Q) f) η =
            blockWilsonEntropy N β Λ (rectLinks Λ Q) f η := by
          have hconst : ∀ u_R, blockWilsonEntropy N β Λ (rectLinks Λ Q) f
              (WilsonDobrushinGap4D.pasteBlock (rectLinks Λ Q) η u_R) =
              blockWilsonEntropy N β Λ (rectLinks Λ Q) f η := fun u_R => by
            have hpaste : ∀ l : Λ.boxLinks, l ∉ rectLinks Λ Q →
                WilsonDobrushinGap4D.pasteBlock (rectLinks Λ Q) η u_R l = η l :=
              fun l hl => by simp [WilsonDobrushinGap4D.pasteBlock, hl]
            unfold blockWilsonEntropy
            rw [wilsonBlockCond_congr_outside N β Λ (rectLinks Λ Q) (fun U => f U * Real.log (f U)) hpaste,
              wilsonBlockCond_congr_outside N β Λ (rectLinks Λ Q) f hpaste]
          rw [← integral_blockWilsonMeasure_paste_eq]
          simp_rw [hconst]
          rw [integral_const, probReal_univ, one_smul]
        rw [hself]
    | succ k ih =>
      -- Inner 4-axis induction: `j ≤ 4` axes allowed up to `L_{k+1}`, remaining `4 - j` axes `≤ L_k`.
      have hinner : ∀ j : ℕ, j ≤ 4 → ∀ Q : Rect4D,
          (∀ μ : Fin 4, Q.sideLen μ ≤ if μ.val < j then cesiScaleLen M (k + 1) else cesiScaleLen M k) →
          HasWeightedBlockQF N β Λ (rectLinks Λ Q) L₀ (cumul k j) := by
        intro j
        induction j with
        | zero =>
          intro _ Q hQ
          have hmax : Q.maxSideLen ≤ cesiScaleLen M k :=
            (Q.maxSideLen_le_iff _).mpr fun μ => by simpa using hQ μ
          exact ih Q hmax
        | succ j ihj =>
          intro hj4 Q hQ
          let ν : Fin 4 := ⟨j, by omega⟩
          have hstep_cumul : cumul k (j + 1) = cesiStepFactor (ε k) (cesiCutCount k) * cumul k j := by
            dsimp only [cumul]; rw [pow_succ]; ring
          -- Case 1: axis `ν` already has length `≤ cesiScaleLen M k`.
          by_cases hshort : Q.sideLen ν ≤ cesiScaleLen M k
          · have hQ' : ∀ μ : Fin 4, Q.sideLen μ ≤
                if μ.val < j then cesiScaleLen M (k + 1) else cesiScaleLen M k := by
              intro μ
              have hμ := hQ μ
              by_cases hlt : μ.val < j
              · simp only [hlt, ↓reduceIte]
                have hlt' : μ.val < j + 1 := by omega
                simpa [hlt'] using hμ
              · simp only [hlt, ↓reduceIte]
                by_cases heq : μ.val = j
                · have hμν : μ = ν := Fin.ext heq
                  rw [hμν]; exact hshort
                · have hnot : ¬ μ.val < j + 1 := by omega
                  simpa [hnot] using hμ
            have hle_c : cumul k j ≤ cumul k (j + 1) := by
              rw [hstep_cumul]
              nlinarith [hstep_ge1 k, hcumul_nn k j]
            exact hasWeightedBlockQF_mono_C hle_c (ihj (by omega) Q hQ')
          -- Case 2: `cesiScaleLen M k < Q.sideLen ν ≤ cesiScaleLen M (k + 1)`.
          · push Not at hshort
            have hQν_le : Q.sideLen ν ≤ cesiScaleLen M (k + 1) := by
              have h := hQ ν; simp [ν] at h; exact h
            have hQ_max : Q.maxSideLen ≤ cesiScaleLen M (k + 1) :=
              (Q.maxSideLen_le_iff _).mpr fun μ => by
                have hμ := hQ μ
                split_ifs at hμ
                · exact hμ
                · exact hμ.trans (cesiScaleLen_mono M k)
            set Lk := cesiScaleLen M k
            set Lk1 := cesiScaleLen M (k + 1)
            set s := cesiCutCount k
            set d := cesiSlabThick M k
            have hs1 : 1 ≤ s := cesiCutCount_pos k
            have hd1 : 1 ≤ d := by
              dsimp only [d, cesiSlabThick]; have hq := cesiCutCount_pos k; nlinarith
            have hpack : s * (d + 1) ≤ Lk / 2 := cesi_slab_packing_fits hM1 k
            have hzone : s * (d + 1) ≤ 2 * Lk - Lk1 := by
              have hLk1 : Lk1 = Lk + Lk / 2 := rfl
              omega
            let c1 : Fin s → ℤ := fun r =>
              (Q.hi ν - (Lk : ℤ)) + (r.val : ℤ) * ((d : ℤ) + 1)
            let c2 : Fin s → ℤ := fun r => c1 r + (d : ℤ)
            have hc_bounds : ∀ r : Fin s,
                Q.lo ν ≤ c1 r ∧ c1 r < c2 r ∧ c2 r ≤ Q.lo ν + (Lk : ℤ) ∧ c2 r ≤ Q.hi ν := by
              intro r
              have hle_Q := Q.hle ν
              have hside_eq : Q.hi ν - Q.lo ν = (Q.sideLen ν : ℤ) := by
                unfold Rect4D.sideLen; omega
              have hr_lt : r.val + 1 ≤ s := r.isLt
              have hprod : (r.val + 1) * (d + 1) ≤ 2 * Lk - Lk1 :=
                (Nat.mul_le_mul_right (d + 1) hr_lt).trans hzone
              have hprod_z : ((r.val : ℤ) + 1) * ((d : ℤ) + 1) ≤ 2 * (Lk : ℤ) - (Lk1 : ℤ) := by
                have hLk_le : Lk1 ≤ 2 * Lk := by dsimp only [Lk1, Lk, cesiScaleLen]; omega
                exact_mod_cast hprod
              dsimp only [c1, c2]
              have hr_nn : (0 : ℤ) ≤ (r.val : ℤ) * ((d : ℤ) + 1) := by positivity
              refine ⟨by linarith, by omega, by nlinarith, by nlinarith⟩
            let Q_A : Fin s → Rect4D := fun r =>
              Q.cutLeft ν (c2 r) ((hc_bounds r).1.trans (hc_bounds r).2.1.le)
            let Q_B : Fin s → Rect4D := fun r =>
              Q.cutRight ν (c1 r) ((hc_bounds r).2.1.le.trans (hc_bounds r).2.2.2)
            let A : Fin s → Finset Λ.boxLinks := fun r => rectLinks Λ (Q_A r)
            let B : Fin s → Finset Λ.boxLinks := fun r => rectLinks Λ (Q_B r)
            have hcov : ∀ r : Fin s, A r ∪ B r = rectLinks Λ Q := fun r =>
              rectLinks_cut_union Λ Q ν (c1 r) (c2 r)
                (hc_bounds r).1 (hc_bounds r).2.1.le (hc_bounds r).2.2.2
            have hdisj : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (A r₁ ∩ B r₁) (A r₂ ∩ B r₂) := by
              intro r₁ r₂ hne
              rw [rectLinks_cut_inter Λ Q ν (c1 r₁) (c2 r₁)
                  (hc_bounds r₁).1 (hc_bounds r₁).2.1.le (hc_bounds r₁).2.2.2,
                rectLinks_cut_inter Λ Q ν (c1 r₂) (c2 r₂)
                  (hc_bounds r₂).1 (hc_bounds r₂).2.1.le (hc_bounds r₂).2.2.2]
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · refine rectLinks_cutSlab_disjoint Λ Q ν _ _ ?_
                dsimp only [c1, c2]
                have hstep_z : ((r₁.val : ℤ) + 1) * ((d : ℤ) + 1) ≤ (r₂.val : ℤ) * ((d : ℤ) + 1) := by
                  have h1 : (r₁.val : ℤ) + 1 ≤ (r₂.val : ℤ) := by omega
                  nlinarith
                linarith
              · refine (rectLinks_cutSlab_disjoint Λ Q ν _ _ ?_).symm
                dsimp only [c1, c2]
                have hstep_z : ((r₂.val : ℤ) + 1) * ((d : ℤ) + 1) ≤ (r₁.val : ℤ) * ((d : ℤ) + 1) := by
                  have h1 : (r₂.val : ℤ) + 1 ≤ (r₁.val : ℤ) := by omega
                  nlinarith
                linarith
            have hmix_r : ∀ (η : FiniteBoxConfig N Λ) (r : Fin s),
                SatisfiesBlockL1CovMixing N β Λ (rectLinks Λ Q) η (A r) (B r) (ε k) := by
              intro η r
              have hd_eq : (c2 r - c1 r).toNat = d := by dsimp only [c1, c2]; omega
              have hε_le : C_mix * ((Q.maxSideLen + 2 : ℝ) ^ 3) *
                  Real.exp (-m * ((c2 r - c1 r).toNat : ℝ)) ≤ ε k := by
                rw [hd_eq]
                dsimp only [ε]
                have hq : (Q.maxSideLen : ℝ) + 2 ≤ (cesiScaleLen M (k + 1) : ℝ) + 2 := by
                  have : (Q.maxSideLen : ℝ) ≤ (cesiScaleLen M (k + 1) : ℝ) := by exact_mod_cast hQ_max
                  linarith
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 3) hC0)
                  (Real.exp_pos _).le
              have hraw := hslab Λ Q ν (c1 r) (c2 r)
                (hc_bounds r).1 (hc_bounds r).2.1 (hc_bounds r).2.2.2
                (lt_of_le_of_lt hε_le (hε_half k)) η
              exact satisfiesBlockL1CovMixing_mono hε_le hraw
            have hA_qf : ∀ r : Fin s, HasWeightedBlockQF N β Λ (A r) L₀ (cumul k j) := by
              intro r
              refine ihj (by omega) (Q_A r) fun μ => ?_
              rw [Rect4D.cutLeft_sideLen]
              by_cases hμν : μ = ν
              · subst hμν
                simp only [↓reduceIte, ν, lt_irrefl]
                have h := (hc_bounds r).2.2.1
                have h1 := (hc_bounds r).1
                have h2 := (hc_bounds r).2.1
                dsimp only [ν] at h h1 h2
                omega
              · simp only [hμν, ↓reduceIte]
                have hμ := hQ μ
                have hne : μ.val ≠ j := fun he => hμν (Fin.ext he)
                by_cases hlt : μ.val < j
                · simp only [hlt, ↓reduceIte]
                  have hlt' : μ.val < j + 1 := by omega
                  simpa [hlt'] using hμ
                · simp only [hlt, ↓reduceIte]
                  have hnot : ¬ μ.val < j + 1 := by omega
                  simpa [hnot] using hμ
            have hB_qf : ∀ r : Fin s, HasWeightedBlockQF N β Λ (B r) L₀ (cumul k j) := by
              intro r
              refine ihj (by omega) (Q_B r) fun μ => ?_
              rw [Rect4D.cutRight_sideLen]
              by_cases hμν : μ = ν
              · subst hμν
                simp only [↓reduceIte, ν, lt_irrefl]
                have hc1_ge : Q.hi ν - (Lk : ℤ) ≤ c1 r := by
                  dsimp only [c1]
                  have hr_nn : (0 : ℤ) ≤ (r.val : ℤ) * ((d : ℤ) + 1) := by positivity
                  linarith
                have hc1_le : c1 r ≤ Q.hi ν := (hc_bounds r).2.1.le.trans (hc_bounds r).2.2.2
                dsimp only [ν] at hc1_ge hc1_le
                omega
              · simp only [hμν, ↓reduceIte]
                have hμ := hQ μ
                have hne : μ.val ≠ j := fun he => hμν (Fin.ext he)
                by_cases hlt : μ.val < j
                · simp only [hlt, ↓reduceIte]
                  have hlt' : μ.val < j + 1 := by omega
                  simpa [hlt'] using hμ
                · simp only [hlt, ↓reduceIte]
                  have hnot : ¬ μ.val < j + 1 := by omega
                  simpa [hnot] using hμ
            rw [hstep_cumul]
            exact hasWeightedBlockQF_cut_step hs1 A B hcov hdisj (hε0 k) (hε_half k)
              (hcumul_nn k j) hmix_r hA_qf hB_qf
      intro Q hQ
      have hc_eq : cumul (k + 1) 0 = cumul k 4 := by
        dsimp only [cumul]; rw [Finset.prod_range_succ, pow_zero, mul_one]
      rw [hc_eq]
      exact hinner 4 le_rfl Q fun μ => by
        have hlt : μ.val < 4 := μ.isLt
        simp only [hlt, ↓reduceIte]
        exact (Q.sideLen_le_maxSideLen μ).trans hQ
  refine ⟨L₀, hL₀_ge1, fun Λ Q => ?_⟩
  let k := Q.maxSideLen
  have hQ_le : Q.maxSideLen ≤ cesiScaleLen M k := by
    have := cesiScaleLen_ge_add hM1 k; omega
  have hqf := hind Λ k Q hQ_le
  have hbound : cumul k 0 ≤ Real.exp 52 := cesi_cumul_factor_le_exp52 ε hε0 hM_eps k 0 (by omega)
  exact hasWeightedBlockQF_mono_C hbound hqf

/-- Unweighted quasi-factorization immediately follows from `HasWeightedBlockQF`:
    `Ent_R(f) ≤ ∑ B ∈ ℬ, w B * E_R[Ent_B(f)] ≤ C * ∑ B ∈ ℬ, E_R[Ent_B(f)]`. -/
theorem unweighted_block_qf_of_weighted {N : ℕ} {β : ℝ} {Λ : SymmetricBox}
    {R : Finset Λ.boxLinks} {C : ℝ}
    {ℬ : Finset (Finset Λ.boxLinks)} {w : Finset Λ.boxLinks → ℝ}
    (hsub : ∀ B ∈ ℬ, B ⊆ R)
    (hmult : ∀ l : Λ.boxLinks, l ∈ R → ∑ B ∈ ℬ.filter (fun B => l ∈ B), w B ≤ C)
    (hw_nn : ∀ B ∈ ℬ, 0 ≤ w B)
    (η : FiniteBoxConfig N Λ) {f : FiniteBoxConfig N Λ → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ U, 0 < f U) :
    ∑ B ∈ ℬ, w B * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ B f) η ≤
      C * ∑ B ∈ ℬ, WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ B f) η := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B hB => ?_
  by_cases hne : B.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hne
    have hw_le : w B ≤ C := by
      have hsingle : w B ≤ ∑ B' ∈ ℬ.filter (fun B' => l₀ ∈ B'), w B' :=
        Finset.single_le_sum (fun B' hB' => hw_nn B' (Finset.mem_filter.mp hB').1)
          (Finset.mem_filter.mpr ⟨hB, hl₀⟩)
      exact hsingle.trans (hmult l₀ (hsub B hB hl₀))
    have hEnt_nn : 0 ≤ WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ B f) η := by
      rw [← integral_blockWilsonMeasure_paste_eq]
      exact integral_nonneg fun _ => blockWilsonEntropy_nonneg N β Λ B hf_cont hf_pos _
    exact mul_le_mul_of_nonneg_right hw_le hEnt_nn
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hzero : WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockWilsonEntropy N β Λ ∅ f) η = 0 := by
      rw [← integral_blockWilsonMeasure_paste_eq]
      simp_rw [blockWilsonEntropy_empty]
      exact integral_zero _ _
    rw [hzero, mul_zero, mul_zero]

/-- **Lifting Weighted Block Quasi-Factorization + Uniform Base-Scale Block LSI to Global LSI**:
    if `HasWeightedBlockQF N β Λ R L₀ C` (`C > 0`) and every `≤ L₀`-block satisfies uniform block
    LSI with constant `ρ₀ > 0`, then `R` satisfies `SatisfiesBlockWilsonLSI N β Λ R (ρ₀ / C)`! -/
theorem blockWilsonLSI_of_weightedQF {N : ℕ} {β : ℝ} {Λ : SymmetricBox}
    {R : Finset Λ.boxLinks} {L₀ : ℕ} {C ρ₀ : ℝ} (hC : 0 < C) (hρ₀ : 0 < ρ₀)
    (hqf : HasWeightedBlockQF N β Λ R L₀ C)
    (hbase : ∀ Q' : Rect4D, Q'.maxSideLen ≤ L₀ →
      SatisfiesBlockWilsonLSI N β Λ (rectLinks Λ Q') ρ₀) :
    SatisfiesBlockWilsonLSI N β Λ R (ρ₀ / C) := by
  rcases hqf with ⟨ℬ, w, hℬ_spec, hw_nn, hmult, hEnt_qf⟩
  intro η g hg
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2 + δ ^ 2) η ≤
        (2 / (ρ₀ / C)) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ R g) η := by
    intro δ hδ
    obtain ⟨hgδ_C1, hgδ_gam⟩ := isBoxC1_sqrt_sq_add_sq_blockGamma hg hδ
    let gδ : FiniteBoxConfig N Λ → ℝ := fun U => Real.sqrt ((g U) ^ 2 + δ ^ 2)
    have hf_eq : (fun U => (gδ U) ^ 2) = fun U => (g U) ^ 2 + δ ^ 2 :=
      funext fun U => Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hf_cont : Continuous (fun U => (g U) ^ 2 + δ ^ 2) := (hg.1.pow 2).add continuous_const
    have hf_pos : ∀ U, 0 < (g U) ^ 2 + δ ^ 2 :=
      fun U => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ)
    have h1 := hEnt_qf η (fun U => (g U) ^ 2 + δ ^ 2) hf_cont hf_pos
    let γ : Λ.boxLinks → ℝ := fun l =>
      WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
        (fun U => ∑ a : ChatterjeeRecursion.GellMannIndex N,
          (SUNHaarPoincareTensor.boxDeriv N Λ l a g U) ^ 2) η
    have hγ_nn : ∀ l : Λ.boxLinks, 0 ≤ γ l := fun l => by
      dsimp only [γ]
      rw [← integral_blockWilsonMeasure_paste_eq]
      exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbg_eq : ∀ S : Finset Λ.boxLinks,
        WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ S g) η = ∑ l ∈ S, γ l := by
      intro S
      exact wilsonBlockCond_finset_sum N β Λ R S _ (fun l _ =>
        continuous_finset_sum Finset.univ fun a _ => (hg.2 l a).1.pow 2) η
    have hB_le : ∀ B ∈ ℬ,
        WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
            (blockWilsonEntropy N β Λ B (fun U => (g U) ^ 2 + δ ^ 2)) η ≤
          (2 / ρ₀) * ∑ l ∈ B, γ l := by
      intro B hB
      rcases hℬ_spec B hB with ⟨hBR, Q', hQ', rfl⟩
      have hLSI_B := hbase Q' hQ'
      have hpt : ∀ U, blockWilsonEntropy N β Λ (rectLinks Λ Q') (fun V => (g V) ^ 2 + δ ^ 2) U ≤
          (2 / ρ₀) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ (rectLinks Λ Q')
            (blockGamma N Λ (rectLinks Λ Q') g) U := by
        intro U
        have hl := hLSI_B U gδ hgδ_C1
        rw [hf_eq] at hl
        exact hl.trans (mul_le_mul_of_nonneg_left
          (wilsonBlockCond_mono N β Λ (rectLinks Λ Q')
            (continuous_blockGamma N Λ (rectLinks Λ Q') hgδ_C1)
            (continuous_blockGamma N Λ (rectLinks Λ Q') hg) (hgδ_gam _) U) (by positivity))
      calc WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
              (blockWilsonEntropy N β Λ (rectLinks Λ Q') (fun V => (g V) ^ 2 + δ ^ 2)) η
          ≤ WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
              (fun U => (2 / ρ₀) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ (rectLinks Λ Q')
                (blockGamma N Λ (rectLinks Λ Q') g) U) η :=
            wilsonBlockCond_mono N β Λ R
              (continuous_blockWilsonEntropy N β Λ (rectLinks Λ Q') hf_cont)
              (continuous_const.mul (WilsonDobrushinGap4D.continuous_wilsonBlockCond N β Λ _
                (continuous_blockGamma N Λ _ hg))) hpt η
        _ = (2 / ρ₀) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
              (WilsonDobrushinGap4D.wilsonBlockCond N β Λ (rectLinks Λ Q')
                (blockGamma N Λ (rectLinks Λ Q') g)) η :=
            wilsonBlockCond_const_mul N β Λ R (2 / ρ₀) _ η
        _ = (2 / ρ₀) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R
              (blockGamma N Λ (rectLinks Λ Q') g) η := by
            rw [wilsonBlockCond_tower_one N β Λ hBR (continuous_blockGamma N Λ _ hg) η]
        _ = (2 / ρ₀) * ∑ l ∈ rectLinks Λ Q', γ l := by rw [hbg_eq]
    have hsum_swap :
        ∑ B ∈ ℬ, w B * ∑ l ∈ B, γ l =
          ∑ l ∈ R, (∑ B ∈ ℬ.filter (fun B => l ∈ B), w B) * γ l := by
      have h1 : ∀ B ∈ ℬ, w B * ∑ l ∈ B, γ l =
          ∑ l ∈ R, (if l ∈ B then w B * γ l else 0) := by
        intro B hB
        rw [Finset.mul_sum, ← Finset.sum_subset (hℬ_spec B hB).1 (fun l _ hnot => by simp [hnot])]
        refine Finset.sum_congr rfl fun l hl => by simp [hl]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, Finset.sum_filter]
    have hcoeff : (2 / ρ₀) * C = 2 / (ρ₀ / C) := by
      field_simp [hρ₀.ne', hC.ne']
    calc blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2 + δ ^ 2) η
        ≤ ∑ B ∈ ℬ, w B * ((2 / ρ₀) * ∑ l ∈ B, γ l) :=
          h1.trans (Finset.sum_le_sum fun B hB =>
            mul_le_mul_of_nonneg_left (hB_le B hB) (hw_nn B hB))
      _ = (2 / ρ₀) * ∑ B ∈ ℬ, w B * ∑ l ∈ B, γ l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by ring
      _ = (2 / ρ₀) * ∑ l ∈ R, (∑ B ∈ ℬ.filter (fun B => l ∈ B), w B) * γ l := by
          rw [hsum_swap]
      _ ≤ (2 / ρ₀) * ∑ l ∈ R, C * γ l :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right (hmult l hl) (hγ_nn l))
            (by positivity)
      _ = ((2 / ρ₀) * C) * ∑ l ∈ R, γ l := by rw [← Finset.mul_sum]; ring
      _ = (2 / (ρ₀ / C)) * WilsonDobrushinGap4D.wilsonBlockCond N β Λ R (blockGamma N Λ R g) η := by
          rw [hcoeff, hbg_eq R]
  have htend := ZegarlinskiDobrushinLSI.prodEntropy_tendsto_add_sq
    (blockWilsonMeasure N β Λ R η) (hg.1.comp (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η))
  have htend' : Tendsto (fun δ : ℝ => blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2 + δ ^ 2) η)
      (𝓝[>] (0 : ℝ)) (𝓝 (blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2) η)) := by
    have hfun : (fun δ : ℝ => blockWilsonEntropy N β Λ R (fun U => (g U) ^ 2 + δ ^ 2) η) =
        fun δ : ℝ => ZegarlinskiDobrushinLSI.prodEntropy N {l : Λ.boxLinks // l ∈ R}
          (blockWilsonMeasure N β Λ R η)
          (fun u_R => (g (WilsonDobrushinGap4D.pasteBlock R η u_R)) ^ 2 + δ ^ 2) := by
      funext δ; exact blockWilsonEntropy_eq_relEntropy N β Λ R _ η
    rw [hfun, blockWilsonEntropy_eq_relEntropy]
    exact htend
  exact le_of_tendsto htend' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) => hδ_bound δ hδ)

/-- **Master General Cesi Multiscale Block-to-Global LSI Theorem (Works at ANY `β ≥ 0`!)**:
    Under `SatisfiesWilsonDSSlabMixing N β C_mix m`, there exists a volume-independent base scale
    `L₀ ≥ 1` such that:
    1. On EVERY finite 4D box `Λ : SymmetricBox`, relative entropy quasi-factorizes over base-scale
       `≤ L₀`-blocks (both weighted with link multiplicity `≤ exp(52)` and unweighted with factor `exp(52)`).
    2. Uniform base-scale block LSI(`ρ₀`) lifts to volume-uniform global LSI `ρ₀ * exp(-52)`
       (plus volume-uniform Poincaré spectral gap and Herbst concentration) on ALL `Λ : SymmetricBox`.
    3. Single-link LSI(`ρ₁`) + Holley–Stroock automatically supplies the base-scale block LSI,
       yielding volume-uniform global LSI `ρ₁ * exp(-48 β (L₀ + 1)⁴ - 52)` on ALL `Λ : SymmetricBox`. -/
theorem cesi_ds_lifts_to_volume_uniform_lsi {N : ℕ} (hN : 1 ≤ N) {β C_mix m : ℝ}
    (hβ : 0 ≤ β) (hmix : SatisfiesWilsonDSSlabMixing N β C_mix m) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      (∀ Λ : SymmetricBox,
        ∃ (ℬ : Finset (Finset Λ.boxLinks)) (w : Finset Λ.boxLinks → ℝ),
          (∀ B ∈ ℬ, ∃ Q' : Rect4D, Q'.maxSideLen ≤ L₀ ∧ B = rectLinks Λ Q') ∧
          (∀ B ∈ ℬ, 0 ≤ w B) ∧
          (∀ l : Λ.boxLinks, ∑ B ∈ ℬ.filter (fun B => l ∈ B), w B ≤ Real.exp 52) ∧
          (∀ f : FiniteBoxConfig N Λ → ℝ, Continuous f → (∀ U, 0 < f U) →
            SUNHaarPoincareTensor.boxEntropy N Λ (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) f ≤
              ∑ B ∈ ℬ, w B * ∫ U, blockWilsonEntropy N β Λ B f U
                ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) ∧
            SUNHaarPoincareTensor.boxEntropy N Λ (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) f ≤
              Real.exp 52 * ∑ B ∈ ℬ, ∫ U, blockWilsonEntropy N β Λ B f U
                ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ))) ∧
      (∀ ρ₀ : ℝ, 0 < ρ₀ →
        (∀ (Λ : SymmetricBox) (Q' : Rect4D), Q'.maxSideLen ≤ L₀ →
          SatisfiesBlockWilsonLSI N β Λ (rectLinks Λ Q') ρ₀) →
        ∀ Λ : SymmetricBox,
          SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ
            (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) (ρ₀ * Real.exp (-52))) ∧
      (∀ ρ₁ : ℝ, 0 < ρ₁ → ZegarlinskiDobrushinLSI.SatisfiesSingleLinkLSI N ρ₁ →
        ∀ Λ : SymmetricBox,
          SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ
            (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ)
            (ρ₁ * Real.exp (-48 * β * ((L₀ + 1 : ℝ) ^ 4)) * Real.exp (-52))) := by
  obtain ⟨L₀, hL₀, hqf_all⟩ := cesi_multiscale_weighted_qf hmix
  refine ⟨L₀, hL₀, ?_, ?_, ?_⟩
  · intro Λ
    have hqf := hqf_all Λ (boxToRect4D Λ)
    rw [rectLinks_boxToRect4D Λ] at hqf
    rcases hqf with ⟨ℬ, w, hℬ, hw_nn, hmult, hEnt⟩
    refine ⟨ℬ, w, fun B hB => (hℬ B hB).2, hw_nn, fun l => hmult l (Finset.mem_univ l),
      fun f hf_cont hf_pos => ?_⟩
    have h1 := hEnt (fun _ => 1) f hf_cont hf_pos
    rw [blockWilsonEntropy_univ_eq] at h1
    simp_rw [wilsonBlockCond_univ_eq] at h1
    have h2 := unweighted_block_qf_of_weighted (β := β) (fun B hB => (hℬ B hB).1) hmult hw_nn
      (fun _ => 1) hf_cont hf_pos
    simp_rw [wilsonBlockCond_univ_eq] at h2
    exact ⟨h1, h1.trans h2⟩
  · intro ρ₀ hρ₀ hbase Λ
    have hqf := hqf_all Λ (boxToRect4D Λ)
    rw [rectLinks_boxToRect4D Λ] at hqf
    have hlsi := blockWilsonLSI_of_weightedQF (Real.exp_pos 52) hρ₀ hqf (hbase Λ)
    have hrew : ρ₀ / Real.exp 52 = ρ₀ * Real.exp (-52) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [hrew] at hlsi
    exact satisfiesBoxLSI_of_blockWilsonLSI_univ N β Λ hlsi
  · intro ρ₁ hρ₁ h1 Λ
    have hρ₀_pos : 0 < ρ₁ * Real.exp (-48 * β * ((L₀ + 1 : ℝ) ^ 4)) :=
      mul_pos hρ₁ (Real.exp_pos _)
    have hbase : ∀ (Λ' : SymmetricBox) (Q' : Rect4D), Q'.maxSideLen ≤ L₀ →
        SatisfiesBlockWilsonLSI N β Λ' (rectLinks Λ' Q')
          (ρ₁ * Real.exp (-48 * β * ((L₀ + 1 : ℝ) ^ 4))) := by
      intro Λ' Q' hQ'
      have hhs := blockWilson_holley_stroock_lsi hN hβ hρ₁ h1 Λ' (rectLinks Λ' Q')
      have hcard : ((rectLinks Λ' Q').card : ℝ) ≤ 4 * ((L₀ + 1 : ℝ) ^ 4) := by
        exact_mod_cast rectLinks_card_le Λ' Q' hQ'
      have hρ_le : ρ₁ * Real.exp (-48 * β * ((L₀ + 1 : ℝ) ^ 4)) ≤
          ρ₁ * Real.exp (-12 * β * ((rectLinks Λ' Q').card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hρ₁.le
        nlinarith
      intro η g hg
      have hgam_nn : 0 ≤ WilsonDobrushinGap4D.wilsonBlockCond N β Λ' (rectLinks Λ' Q')
          (blockGamma N Λ' (rectLinks Λ' Q') g) η := by
        rw [← integral_blockWilsonMeasure_paste_eq]
        exact integral_nonneg fun _ => blockGamma_nonneg N Λ' _ g _
      have hinv : 2 / (ρ₁ * Real.exp (-12 * β * ((rectLinks Λ' Q').card : ℝ))) ≤
          2 / (ρ₁ * Real.exp (-48 * β * ((L₀ + 1 : ℝ) ^ 4))) :=
        div_le_div_of_nonneg_left (by norm_num) hρ₀_pos hρ_le
      exact (hhs η g hg).trans (mul_le_mul_of_nonneg_right hinv hgam_nn)
    have hqf := hqf_all Λ (boxToRect4D Λ)
    rw [rectLinks_boxToRect4D Λ] at hqf
    have hlsi := blockWilsonLSI_of_weightedQF (Real.exp_pos 52) hρ₀_pos hqf (hbase Λ)
    have hrew : (ρ₁ * Real.exp (-48 * β * ((L₀ + 1 : ℝ) ^ 4))) / Real.exp 52 =
        ρ₁ * Real.exp (-48 * β * ((L₀ + 1 : ℝ) ^ 4)) * Real.exp (-52) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [hrew] at hlsi
    exact satisfiesBoxLSI_of_blockWilsonLSI_univ N β Λ hlsi

/-! ## 5. Unconditional 4D Dobrushin-to-Radon–Nikodym Slab-Mixing Bridge (`18 * tanh β < 1`) -/

/-- Elementary exponential perturbation bound: for `0 ≤ δ ≤ 1 / 2`,
    `exp δ - 1 ≤ 2 * δ` and `1 - exp (-δ) ≤ 2 * δ`. -/
lemma exp_sub_one_le_two_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    Real.exp δ - 1 ≤ 2 * δ ∧ 1 - Real.exp (-δ) ≤ 2 * δ := by
  constructor
  · have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    let g : ℝ → ℝ := fun t => 1 + 2 * t - Real.exp t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (2 - Real.exp t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
      exact h1.sub (Real.hasDerivAt_exp t)
    have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [(hg_deriv t).deriv]
      have ht_le : t ≤ 1 / 2 := (interior_subset ht).2
      have he : Real.exp t ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr ht_le
      linarith
    have hge := hg_mono ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
    simp only [g, mul_zero, add_zero, Real.exp_zero, sub_self] at hge
    linarith
  · have h := Real.add_one_le_exp (-δ)
    linarith

lemma abs_sub_one_le_two_mul_of_exp_bounds {r δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (hlo : Real.exp (-δ) ≤ r) (hhi : r ≤ Real.exp δ) :
    |r - 1| ≤ 2 * δ := by
  obtain ⟨ha, hb⟩ := exp_sub_one_le_two_mul h0 h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Coordinate separation of the left and right complements of an axis cut `c₁ < c₂`. -/
lemma rectLinks_cut_compl_coords (Λ : SymmetricBox) (Q : Rect4D) (ν : Fin 4) (c₁ c₂ : ℤ)
    (hc1 : Q.lo ν ≤ c₁) (hc12 : c₁ < c₂) (hc2 : c₂ ≤ Q.hi ν) :
    (∀ l ∈ rectLinks Λ Q \ rectLinks Λ (Q.cutRight ν c₁ (hc12.le.trans hc2)),
      l.1.site ν ≤ c₁ - 1) ∧
    (∀ l ∈ rectLinks Λ Q \ rectLinks Λ (Q.cutLeft ν c₂ (hc1.trans hc12.le)),
      c₂ ≤ l.1.site ν) := by
  constructor
  · intro l hl
    rcases Finset.mem_sdiff.mp hl with ⟨hlQ, hnotR⟩
    have hlQ' := (Finset.mem_filter.mp hlQ).2
    by_contra hgt
    push Not at hgt
    apply hnotR
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, fun μ => ?_⟩
    dsimp only [Rect4D.cutRight]
    by_cases h : μ = ν
    · subst h; simp only [Function.update_self]; exact ⟨by omega, (hlQ' μ).2⟩
    · simp only [Function.update_of_ne h]; exact hlQ' μ
  · intro l hl
    rcases Finset.mem_sdiff.mp hl with ⟨hlQ, hnotL⟩
    have hlQ' := (Finset.mem_filter.mp hlQ).2
    have hu : unitStep l.1.dir ν ≤ 1 := by unfold unitStep; split_ifs <;> omega
    by_contra hlt
    push Not at hlt
    apply hnotL
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, fun μ => ?_⟩
    dsimp only [Rect4D.cutLeft]
    by_cases h : μ = ν
    · subst h; simp only [Function.update_self]; exact ⟨(hlQ' μ).1, by omega⟩
    · simp only [Function.update_of_ne h]; exact hlQ' μ

/-- When `c₁ < c₂`, no plaquette can touch both `R \ A` and `R \ B`. -/
lemma no_plaquette_touches_both_sides (Λ : SymmetricBox) (Q : Rect4D) (ν : Fin 4) (c₁ c₂ : ℤ)
    (hc1 : Q.lo ν ≤ c₁) (hc12 : c₁ < c₂) (hc2 : c₂ ≤ Q.hi ν) (p : Plaquette) :
    ¬ ((∃ l₁ ∈ rectLinks Λ Q \ rectLinks Λ (Q.cutLeft ν c₂ (hc1.trans hc12.le)),
          l₁.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p) ∧
       (∃ l₂ ∈ rectLinks Λ Q \ rectLinks Λ (Q.cutRight ν c₁ (hc12.le.trans hc2)),
          l₂.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p)) := by
  rintro ⟨⟨l₁, hl₁, hp₁⟩, ⟨l₂, hl₂, hp₂⟩⟩
  have hcoords := rectLinks_cut_compl_coords Λ Q ν c₁ c₂ hc1 hc12 hc2
  have h1 := hcoords.2 l₁ hl₁
  have h2 := hcoords.1 l₂ hl₂
  have hb1 := (DobrushinUniqueness.plaquetteBoundaryLinks_coord_bounds hp₁ ν).1
  have hb2 := (DobrushinUniqueness.plaquetteBoundaryLinks_coord_bounds hp₂ ν).1
  omega

/-- Cardinality bound on boundary plaquettes crossing between `O = A ∩ B` and `R \ B`:
    every crossing plaquette has `p.site ν = c₁ - 1` and other coordinates in `[Q.lo μ - 1, Q.hi μ]`,
    giving at most `6 * (Q.maxSideLen + 2) ^ 3` crossing plaquettes. -/
lemma boundary_plaquettes_card_le (Λ : SymmetricBox) (Q : Rect4D) (ν : Fin 4) (c₁ c₂ : ℤ)
    (hc1 : Q.lo ν ≤ c₁) (hc12 : c₁ < c₂) (hc2 : c₂ ≤ Q.hi ν) :
    let R := rectLinks Λ Q
    let A := rectLinks Λ (Q.cutLeft ν c₂ (hc1.trans hc12.le))
    let B := rectLinks Λ (Q.cutRight ν c₁ (hc12.le.trans hc2))
    let O := A ∩ B
    let P_bdry := (WilsonDobrushinGap4D.blockPlaquettes Λ O).filter
      (fun p => ∃ l ∈ R \ B, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p)
    P_bdry.card ≤ 6 * (Q.maxSideLen + 2) ^ 3 := by
  intro R A B O P_bdry
  have hcoords := rectLinks_cut_compl_coords Λ Q ν c₁ c₂ hc1 hc12 hc2
  -- Every `p ∈ P_bdry` satisfies `p.site ν = c₁ - 1`, `∀ μ ≠ ν, Q.lo μ - 1 ≤ p.site μ ≤ Q.hi μ`,
  -- and `p.dir1 < p.dir2`.
  have hp_props : ∀ p ∈ P_bdry,
      p.dir1 < p.dir2 ∧ p.site ν = c₁ - 1 ∧
      ∀ μ : Fin 4, μ ≠ ν → Q.lo μ - 1 ≤ p.site μ ∧ p.site μ ≤ Q.hi μ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpO, ⟨lB, hlB, hlpB⟩⟩
    rcases Finset.mem_filter.mp hpO with ⟨hp_box, ⟨lO, hlO, hlpO⟩⟩
    have hord : p.dir1 < p.dir2 :=
      PolymerCluster.isOrderedPlaquette_of_mem_boxPlaquettes Λ hp_box
    have hlO_R : lO ∈ R := rectLinks_cutLeft_subset Λ Q ν c₂ _ hc2 (Finset.mem_inter.mp hlO).1
    have hlO_B : lO ∈ B := (Finset.mem_inter.mp hlO).2
    have h1 := hcoords.1 lB hlB
    have h2 : c₁ ≤ lO.1.site ν := by
      have h := (Finset.mem_filter.mp hlO_B).2 ν
      simp only [Rect4D.cutRight, Function.update_self] at h
      exact h.1
    have hbB := (DobrushinUniqueness.plaquetteBoundaryLinks_coord_bounds hlpB ν).1
    have hbO := (DobrushinUniqueness.plaquetteBoundaryLinks_coord_bounds hlpO ν).1
    refine ⟨hord, by omega, fun μ _ => ?_⟩
    have hbμ := (DobrushinUniqueness.plaquetteBoundaryLinks_coord_bounds hlpO μ).1
    have hlOμ := (Finset.mem_filter.mp hlO_R).2 μ
    have hu : 0 ≤ unitStep lO.1.dir μ := by unfold unitStep; split_ifs <;> omega
    omega
  let T := ({μ : Fin 4 // μ ≠ ν} → Fin (Q.maxSideLen + 2)) × {q : Fin 4 × Fin 4 // q.1 < q.2}
  let φ : {p : Plaquette // p ∈ P_bdry} → T := fun p =>
    (fun μ => ⟨(p.1.site μ.1 - (Q.lo μ.1 - 1)).toNat, by
      have hμ := (hp_props p.1 p.2).2.2 μ.1 μ.2
      have hside : Q.sideLen μ.1 ≤ Q.maxSideLen := Q.sideLen_le_maxSideLen μ.1
      unfold Rect4D.sideLen at hside
      have hle := Q.hle μ.1
      omega⟩,
     ⟨(p.1.dir1, p.1.dir2), (hp_props p.1 p.2).1⟩)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    have hd1 : p₁.1.dir1 = p₂.1.dir1 := congrArg (fun x => x.2.1.1) heq
    have hd2 : p₁.1.dir2 = p₂.1.dir2 := congrArg (fun x => x.2.1.2) heq
    have hsite : p₁.1.site = p₂.1.site := by
      funext μ
      by_cases hμν : μ = ν
      · subst hμν
        rw [(hp_props p₁.1 p₁.2).2.1, (hp_props p₂.1 p₂.2).2.1]
      · have hval := congrArg (fun x => (x.1 ⟨μ, hμν⟩).val) heq
        dsimp only [φ] at hval
        have h1 := (hp_props p₁.1 p₁.2).2.2 μ hμν
        have h2 := (hp_props p₂.1 p₂.2).2.2 μ hμν
        omega
    apply Subtype.ext
    cases h1 : p₁.1; cases h2 : p₂.1
    simp only [h1, h2] at hd1 hd2 hsite
    subst hd1; subst hd2; subst hsite; rfl
  have hcard_other : Fintype.card {μ : Fin 4 // μ ≠ ν} = 3 := by
    have h := Fintype.card_subtype_compl (fun μ : Fin 4 => μ = ν)
    simp only [Fintype.card_unique, Fintype.card_fin] at h
    exact h
  have hcard_pairs : Fintype.card {q : Fin 4 × Fin 4 // q.1 < q.2} = 6 := by decide
  calc P_bdry.card
      = Fintype.card {p : Plaquette // p ∈ P_bdry} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card T := Fintype.card_le_of_injective φ hφ_inj
    _ = (Q.maxSideLen + 2) ^ 3 * 6 := by
        simp [T, Fintype.card_prod, Fintype.card_pi, hcard_other, hcard_pairs]
    _ = 6 * (Q.maxSideLen + 2) ^ 3 := by ring

private lemma continuous_wilsonPlaquetteDensity_box {N : ℕ} (Λ : SymmetricBox) (p : Plaquette) :
    Continuous (fun U : FiniteBoxConfig N Λ => wilsonPlaquetteDensity (extendBoxConfig U) p) :=
  continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
    (StrongCouplingGap.continuous_boxPlaquetteTrace Λ p)))

/-- Interpolated two-set Boltzmann weight `exp(-β S_{P_rest} - s β S_{P_bdry})`. -/
def interpPlaqWeight {N : ℕ} (β s : ℝ) (Λ : SymmetricBox)
    (P_rest P_bdry : Finset Plaquette) (U : FiniteBoxConfig N Λ) : ℝ :=
  DobrushinUniqueness.plaqSetWeight β Λ P_rest U *
    DobrushinUniqueness.plaqSetWeight (s * β) Λ P_bdry U

lemma interpPlaqWeight_pos {N : ℕ} (β s : ℝ) (Λ : SymmetricBox)
    (P_rest P_bdry : Finset Plaquette) (U : FiniteBoxConfig N Λ) :
    0 < interpPlaqWeight β s Λ P_rest P_bdry U :=
  mul_pos (DobrushinUniqueness.plaqSetWeight_pos _ _ _ _)
    (DobrushinUniqueness.plaqSetWeight_pos _ _ _ _)

lemma continuous_interpPlaqWeight {N : ℕ} (β s : ℝ) (Λ : SymmetricBox)
    (P_rest P_bdry : Finset Plaquette) :
    Continuous (interpPlaqWeight (N := N) β s Λ P_rest P_bdry) :=
  (DobrushinUniqueness.continuous_plaqSetWeight β Λ P_rest).mul
    (DobrushinUniqueness.continuous_plaqSetWeight (s * β) Λ P_bdry)

set_option maxHeartbeats 800000 in
/-- **Uniform `s`-Interpolated Dobrushin Oscillation Contraction on the Overlap Strip**:
    for `N ≥ 2`, `0 < β` with `18 * Real.tanh β < 1`, any `s ∈ [0, 1]`, any boundary plaquette
    `p ∈ P_bdry`, and any two configurations `x₁, x₂` on `B \ A = R \ A`, the difference of
    `s`-interpolated overlap expectations of `s_p` is bounded by `8 * exp(-m * d)`! -/
private lemma interp_overlap_plaquette_diff_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    (Λ : SymmetricBox) (Q : Rect4D) (ν : Fin 4) (c₁ c₂ : ℤ)
    (hc1 : Q.lo ν ≤ c₁) (hc12 : c₁ < c₂) (hc2 : c₂ ≤ Q.hi ν)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (R A B O : Finset Λ.boxLinks)
    (hR : R = rectLinks Λ Q)
    (hA : A = rectLinks Λ (Q.cutLeft ν c₂ (hc1.trans hc12.le)))
    (hB : B = rectLinks Λ (Q.cutRight ν c₁ (hc12.le.trans hc2)))
    (hO : O = A ∩ B)
    (P_O P_bdry P_rest : Finset Plaquette)
    (hPO : P_O = WilsonDobrushinGap4D.blockPlaquettes Λ O)
    (hPbdry : P_bdry = P_O.filter (fun p => ∃ l ∈ R \ B, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p))
    (hPrest : P_rest = P_O.filter (fun p => ¬ ∃ l ∈ R \ B, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p))
    (U_y : FiniteBoxConfig N Λ)
    (combine : ({l : Λ.boxLinks // l ∈ O} → SUN N) →
      ({l : Λ.boxLinks // l ∈ B \ A} → SUN N) → FiniteBoxConfig N Λ)
    (hcomb : ∀ u_O x, combine u_O x = WilsonDobrushinGap4D.pasteBlock B U_y fun l =>
      if hA' : l.1 ∈ A then u_O ⟨l.1, hO ▸ Finset.mem_inter.mpr ⟨hA', l.2⟩⟩
      else x ⟨l.1, Finset.mem_sdiff.mpr ⟨l.2, hA'⟩⟩)
    (x₁ x₂ : {l : Λ.boxLinks // l ∈ B \ A} → SUN N)
    {p₀ : Plaquette} (hp₀ : p₀ ∈ P_bdry) :
    |(∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁)
        ∂(Measure.pi fun _ : {l : Λ.boxLinks // l ∈ O} => SUNHaar.sunHaarMeasure N))⁻¹ *
      (∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) *
        wilsonPlaquetteDensity (extendBoxConfig (combine u_O x₁)) p₀
        ∂(Measure.pi fun _ : {l : Λ.boxLinks // l ∈ O} => SUNHaar.sunHaarMeasure N)) -
     (∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂)
        ∂(Measure.pi fun _ : {l : Λ.boxLinks // l ∈ O} => SUNHaar.sunHaarMeasure N))⁻¹ *
      (∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) *
        wilsonPlaquetteDensity (extendBoxConfig (combine u_O x₂)) p₀
        ∂(Measure.pi fun _ : {l : Λ.boxLinks // l ∈ O} => SUNHaar.sunHaarMeasure N))| ≤
      8 * Real.exp (-Real.log (1 / (18 * Real.tanh β)) * ((c₂ - c₁).toNat : ℝ)) := by
  let μO := Measure.pi (fun _ : {l : Λ.boxLinks // l ∈ O} => SUNHaar.sunHaarMeasure N)
  let Z : ({l : Λ.boxLinks // l ∈ B \ A} → SUN N) → ℝ :=
    fun x => ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x) ∂μO
  set m : ℝ := Real.log (1 / (18 * Real.tanh β))
  have htanh_pos : 0 < Real.tanh β := DobrushinUniqueness.tanh_pos_of_pos hβ
  have h18t_pos : 0 < 18 * Real.tanh β := by linarith
  have hm_pos : 0 < m := Real.log_pos (by rw [one_lt_div h18t_pos]; exact hβ_dob)
  let V_B := {l : Λ.boxLinks // l ∈ B}
  let I : Finset V_B := Finset.univ.filter (fun l : V_B => l.1 ∈ A)
  let pasteB : (V_B → SUN N) → FiniteBoxConfig N Λ := WilsonDobrushinGap4D.pasteBlock B U_y
  have hpasteB_cont : Continuous pasteB := WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ B U_y
  -- Define single-link `s`-interpolated Gibbs kernel on `V_B` for active links `i ∈ I` (`i.1 ∈ O`).
  let locW : V_B → (V_B → SUN N) → SUN N → ℝ := fun i u_B u =>
    interpPlaqWeight β s Λ
      (P_rest.filter (fun p => i.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p))
      (P_bdry.filter (fun p => i.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p))
      (pasteB (Function.update u_B i u))
  let locZ : V_B → (V_B → SUN N) → ℝ := fun i u_B =>
    ∫ u : SUN N, locW i u_B u ∂(SUNHaar.sunHaarMeasure N)
  let K : V_B → ((V_B → SUN N) → ℝ) → ((V_B → SUN N) → ℝ) := fun i g u_B =>
    (locZ i u_B)⁻¹ * ∫ u : SUN N, locW i u_B u * g (Function.update u_B i u) ∂(SUNHaar.sunHaarMeasure N)
  have hlocW_pos : ∀ i u_B u, 0 < locW i u_B u := fun i u_B u => interpPlaqWeight_pos _ _ _ _ _ _
  have hlocW_cont_pair : ∀ i, Continuous (fun q : (V_B → SUN N) × SUN N => locW i q.1 q.2) := fun i =>
    (continuous_interpPlaqWeight β s Λ _ _).comp (hpasteB_cont.comp (DobrushinUniqueness.continuous_update_pair i))
  have hlocW_cont_snd : ∀ i u_B, Continuous (fun u : SUN N => locW i u_B u) := fun i u_B => by
    have hpair : Continuous (fun u : SUN N => (u_B, u)) :=
      (continuous_const (y := u_B)).prodMk continuous_id
    have h := (hlocW_cont_pair i).comp hpair
    exact h
  have hlocZ_pos : ∀ i u_B, 0 < locZ i u_B := fun i u_B => by
    have hc := hlocW_cont_snd i u_B
    obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    have hle := integral_mono (integrable_const (μ := SUNHaar.sunHaarMeasure N) _)
      (DobrushinUniqueness.integrable_of_cont hc)
      (fun u => hmin (Set.mem_univ u))
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hlocW_pos i u_B u₀) hle
  have hK_cont : ∀ i (g : (V_B → SUN N) → ℝ), Continuous g → Continuous (K i g) := fun i g hg => by
    unfold K
    have hZ_cont : Continuous (locZ i) :=
      DobrushinUniqueness.continuous_integral_compact_param (SUNHaar.sunHaarMeasure N) (hlocW_cont_pair i)
    have hnum_cont : Continuous (fun u_B => ∫ u : SUN N, locW i u_B u * g (Function.update u_B i u)
        ∂(SUNHaar.sunHaarMeasure N)) :=
      DobrushinUniqueness.continuous_integral_compact_param (SUNHaar.sunHaarMeasure N)
        ((hlocW_cont_pair i).mul (hg.comp (DobrushinUniqueness.continuous_update_pair i)))
    exact (hZ_cont.inv₀ fun u_B => (hlocZ_pos i u_B).ne').mul hnum_cont
  have hK_self : ∀ i (g : (V_B → SUN N) → ℝ), Continuous g → DobrushinUniqueness.oscAt i (K i g) = 0 := by
    intro i g hg
    refine DobrushinUniqueness.oscAt_eq_zero_of_indep i
      (DobrushinUniqueness.bounded_of_continuous_compact (hK_cont i g hg)) fun u_B v => ?_
    dsimp only [K, locZ, locW]
    simp_rw [Function.update_idem]
  -- Dobrushin interdependence matrix on `V_B`.
  let C_B : V_B → V_B → ℝ := fun i j =>
    if j.1.1 ∈ DobrushinUniqueness.linkNeighbors i.1.1 then Real.tanh β else 0
  -- Single-link weight ratio when updating `j ≠ i` lies in `[exp(-2 β), exp(2 β)]` uniformly in `s ∈ [0, 1]`.
  have hK_other : ∀ i ∈ I, ∀ j : V_B, j ≠ i → ∀ g : (V_B → SUN N) → ℝ, Continuous g →
      DobrushinUniqueness.oscAt j (K i g) ≤
        DobrushinUniqueness.oscAt j g + C_B i j * DobrushinUniqueness.oscAt i g := by
    intro i hi j hne g hg
    have hg_bdd := DobrushinUniqueness.bounded_of_continuous_compact hg
    refine DobrushinUniqueness.oscAt_le j fun u_B v => ?_
    set u_B' := Function.update u_B j v
    let w₁ : SUN N → ℝ := fun u => locW i u_B u
    let w₂ : SUN N → ℝ := fun u => locW i u_B' u
    let h₁ : SUN N → ℝ := fun u => g (Function.update u_B i u)
    let h₂ : SUN N → ℝ := fun u => g (Function.update u_B' i u)
    have hh₁_cont : Continuous h₁ := by
      have hpair : Continuous (fun u : SUN N => (u_B, u)) :=
        (continuous_const (y := u_B)).prodMk continuous_id
      have h := hg.comp ((DobrushinUniqueness.continuous_update_pair i).comp hpair)
      exact h
    have hh₂_cont : Continuous h₂ := by
      have hpair : Continuous (fun u : SUN N => (u_B', u)) :=
        (continuous_const (y := u_B')).prodMk continuous_id
      have h := hg.comp ((DobrushinUniqueness.continuous_update_pair i).comp hpair)
      exact h
    have hsplit : K i g u_B - K i g u_B' =
        ((locZ i u_B)⁻¹ * ∫ u, w₁ u * (h₁ u - h₂ u) ∂(SUNHaar.sunHaarMeasure N)) +
        ((locZ i u_B)⁻¹ * (∫ u, w₁ u * h₂ u ∂(SUNHaar.sunHaarMeasure N)) -
         (locZ i u_B')⁻¹ * (∫ u, w₂ u * h₂ u ∂(SUNHaar.sunHaarMeasure N))) := by
      dsimp only [K]
      have hsub : ∫ u, w₁ u * (h₁ u - h₂ u) ∂(SUNHaar.sunHaarMeasure N) =
          (∫ u, w₁ u * h₁ u ∂(SUNHaar.sunHaarMeasure N)) -
          (∫ u, w₁ u * h₂ u ∂(SUNHaar.sunHaarMeasure N)) := by
        have hfun : (fun u => w₁ u * (h₁ u - h₂ u)) = fun u => w₁ u * h₁ u - w₁ u * h₂ u := by
          funext u; ring
        rw [hfun]
        exact integral_sub (DobrushinUniqueness.integrable_of_cont ((hlocW_cont_snd i u_B).mul hh₁_cont))
          (DobrushinUniqueness.integrable_of_cont ((hlocW_cont_snd i u_B).mul hh₂_cont))
      rw [hsub]; ring
    have hterm1 : |(locZ i u_B)⁻¹ * ∫ u, w₁ u * (h₁ u - h₂ u) ∂(SUNHaar.sunHaarMeasure N)| ≤
        DobrushinUniqueness.oscAt j g := by
      have hZ1 := hlocZ_pos i u_B
      rw [abs_mul, abs_of_pos (inv_pos.mpr hZ1)]
      have hcomm : ∀ u, Function.update u_B' i u = Function.update (Function.update u_B i u) j v :=
        fun u => (Function.update_comm hne.symm u v u_B).symm
      have hnum : |∫ u, w₁ u * (h₁ u - h₂ u) ∂(SUNHaar.sunHaarMeasure N)| ≤
          locZ i u_B * DobrushinUniqueness.oscAt j g := by
        calc |∫ u, w₁ u * (h₁ u - h₂ u) ∂(SUNHaar.sunHaarMeasure N)|
            ≤ ∫ u, |w₁ u * (h₁ u - h₂ u)| ∂(SUNHaar.sunHaarMeasure N) := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun u => w₁ u * (h₁ u - h₂ u))
          _ ≤ ∫ u, w₁ u * DobrushinUniqueness.oscAt j g ∂(SUNHaar.sunHaarMeasure N) := by
              refine integral_mono
                (DobrushinUniqueness.integrable_of_cont ((hlocW_cont_snd i u_B).mul (hh₁_cont.sub hh₂_cont)).abs)
                (DobrushinUniqueness.integrable_of_cont
                  ((hlocW_cont_snd i u_B).mul (continuous_const (y := DobrushinUniqueness.oscAt j g)))) fun u => ?_
              rw [abs_mul, abs_of_pos (hlocW_pos i u_B u)]
              refine mul_le_mul_of_nonneg_left ?_ (hlocW_pos i u_B u).le
              simp only [h₁, h₂, hcomm u]
              exact DobrushinUniqueness.abs_sub_update_le_oscAt j hg_bdd (Function.update u_B i u) v
          _ = locZ i u_B * DobrushinUniqueness.oscAt j g := by rw [integral_mul_const]
      calc (locZ i u_B)⁻¹ * |∫ u, w₁ u * (h₁ u - h₂ u) ∂(SUNHaar.sunHaarMeasure N)|
          ≤ (locZ i u_B)⁻¹ * (locZ i u_B * DobrushinUniqueness.oscAt j g) :=
            mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZ1.le)
        _ = DobrushinUniqueness.oscAt j g := by field_simp [hZ1.ne']
    have hterm2 :
        |(locZ i u_B)⁻¹ * (∫ u, w₁ u * h₂ u ∂(SUNHaar.sunHaarMeasure N)) -
         (locZ i u_B')⁻¹ * (∫ u, w₂ u * h₂ u ∂(SUNHaar.sunHaarMeasure N))| ≤
          C_B i j * DobrushinUniqueness.oscAt i g := by
      dsimp only [C_B]
      have hagree_p : ∀ (p : Plaquette) (u : SUN N),
          j.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p →
          wilsonPlaquetteDensity (extendBoxConfig (pasteB (Function.update u_B' i u))) p =
            wilsonPlaquetteDensity (extendBoxConfig (pasteB (Function.update u_B i u))) p := by
        intro p u hjp
        refine DobrushinUniqueness.wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
        unfold extendBoxConfig
        by_cases hlb : l ∈ Λ.boxLinks
        · simp only [hlb, ↓reduceDIte]
          dsimp only [pasteB, WilsonDobrushinGap4D.pasteBlock]
          by_cases hlB : (⟨l, hlb⟩ : Λ.boxLinks) ∈ B
          · simp only [hlB, ↓reduceDIte]
            by_cases hli : (⟨⟨l, hlb⟩, hlB⟩ : V_B) = i
            · rw [hli]; simp
            · have hlj : (⟨⟨l, hlb⟩, hlB⟩ : V_B) ≠ j := fun h => hjp (congrArg (fun z => z.1.1) h ▸ hl)
              simp [u_B', Function.update_of_ne hli, Function.update_of_ne hlj]
          · simp [hlB]
        · simp [hlb]
      by_cases hnbr : j.1.1 ∈ DobrushinUniqueness.linkNeighbors i.1.1
      · simp only [hnbr, ↓reduceIte]
        have hosc_h₂ : ∀ u₁ u₂ : SUN N, |h₂ u₁ - h₂ u₂| ≤ DobrushinUniqueness.oscAt i g := fun u₁ u₂ => by
          have hupd : Function.update u_B' i u₂ = Function.update (Function.update u_B' i u₁) i u₂ := by
            rw [Function.update_idem]
          simp only [h₂, hupd]
          exact DobrushinUniqueness.abs_sub_update_le_oscAt i hg_bdd (Function.update u_B' i u₁) u₂
        have hratio : ∀ u : SUN N,
            Real.exp (-2 * β) ≤ w₂ u / w₁ u ∧ w₂ u / w₁ u ≤ Real.exp (2 * β) := by
          intro u
          set Pr_i := P_rest.filter (fun p => i.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p)
          set Pb_i := P_bdry.filter (fun p => i.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p)
          let U₁ := pasteB (Function.update u_B i u)
          let U₂ := pasteB (Function.update u_B' i u)
          have hdiv : w₂ u / w₁ u =
              Real.exp (-(β * ∑ p ∈ Pr_i, (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
                  wilsonPlaquetteDensity (extendBoxConfig U₁) p) +
                (s * β) * ∑ p ∈ Pb_i, (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
                  wilsonPlaquetteDensity (extendBoxConfig U₁) p))) := by
            dsimp only [w₁, w₂, locW, interpPlaqWeight, DobrushinUniqueness.plaqSetWeight, wilsonAction,
              Pr_i, Pb_i, U₁, U₂]
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
            apply congrArg Real.exp
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            ring
          rw [hdiv]
          have hdiff_zero : ∀ p ∈ Pr_i ∪ Pb_i, j.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p →
              wilsonPlaquetteDensity (extendBoxConfig U₂) p -
                wilsonPlaquetteDensity (extendBoxConfig U₁) p = 0 := fun p _ hjp => by
            rw [hagree_p p u hjp, sub_self]
          have hdisj_rb : Disjoint Pr_i Pb_i := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            have hp1' := (Finset.mem_filter.mp hp1).1
            have hp2' := (Finset.mem_filter.mp hp2).1
            rw [hPrest] at hp1'; rw [hPbdry] at hp2'
            exact (Finset.mem_filter.mp hp1').2 (Finset.mem_filter.mp hp2').2
          have hord_of : ∀ p ∈ Pr_i ∪ Pb_i,
              LatticeAnimals.IsOrderedPlaquette p ∧ i.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p := by
            intro p hp
            rcases Finset.mem_union.mp hp with hp1 | hp2
            · have hp1' := (Finset.mem_filter.mp hp1).1
              rw [hPrest] at hp1'
              have hpO := (Finset.mem_filter.mp hp1').1
              rw [hPO] at hpO
              exact ⟨PolymerCluster.isOrderedPlaquette_of_mem_boxPlaquettes Λ
                (Finset.mem_filter.mp hpO).1, (Finset.mem_filter.mp hp1).2⟩
            · have hp2' := (Finset.mem_filter.mp hp2).1
              rw [hPbdry] at hp2'
              have hpO := (Finset.mem_filter.mp hp2').1
              rw [hPO] at hpO
              exact ⟨PolymerCluster.isOrderedPlaquette_of_mem_boxPlaquettes Λ
                (Finset.mem_filter.mp hpO).1, (Finset.mem_filter.mp hp2).2⟩
          by_cases hex : ∃ p₁ ∈ Pr_i ∪ Pb_i, j.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p₁
          · obtain ⟨p₁, hp₁_mem, hjp₁⟩ := hex
            have huniq : ∀ p ∈ Pr_i ∪ Pb_i, p ≠ p₁ →
                wilsonPlaquetteDensity (extendBoxConfig U₂) p -
                  wilsonPlaquetteDensity (extendBoxConfig U₁) p = 0 := by
              intro p hp hnep
              apply hdiff_zero p hp
              intro hjp
              exact hnep (LatticeAnimals.plaquette_eq_of_two_shared_links p p₁
                (hord_of p hp).1 (hord_of p₁ hp₁_mem).1 i.1.1 j.1.1
                (fun h => hne (Subtype.ext (Subtype.ext h.symm)))
                (hord_of p hp).2 hjp (hord_of p₁ hp₁_mem).2 hjp₁)
            have hd1 := ZegarlinskiDobrushinLSI.wilsonPlaquetteDensity_bounds (by omega : 1 ≤ N)
              (extendBoxConfig U₁) p₁
            have hd2 := ZegarlinskiDobrushinLSI.wilsonPlaquetteDensity_bounds (by omega : 1 ≤ N)
              (extendBoxConfig U₂) p₁
            rcases Finset.mem_union.mp hp₁_mem with hp1r | hp1b
            · have hsum_r : ∑ p ∈ Pr_i, (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
                    wilsonPlaquetteDensity (extendBoxConfig U₁) p) =
                  wilsonPlaquetteDensity (extendBoxConfig U₂) p₁ -
                    wilsonPlaquetteDensity (extendBoxConfig U₁) p₁ :=
                Finset.sum_eq_single p₁
                  (fun p hp hnep => huniq p (Finset.mem_union_left _ hp) hnep)
                  (fun h => (h hp1r).elim)
              have hsum_b : ∑ p ∈ Pb_i, (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
                    wilsonPlaquetteDensity (extendBoxConfig U₁) p) = 0 :=
                Finset.sum_eq_zero fun p hp =>
                  huniq p (Finset.mem_union_right _ hp) fun heq =>
                    Finset.disjoint_left.mp hdisj_rb hp1r (heq ▸ hp)
              rw [hsum_r, hsum_b]
              constructor <;> refine Real.exp_le_exp.mpr ?_ <;> nlinarith only [hd1.1, hd1.2, hd2.1, hd2.2, hβ]
            · have hsum_b : ∑ p ∈ Pb_i, (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
                    wilsonPlaquetteDensity (extendBoxConfig U₁) p) =
                  wilsonPlaquetteDensity (extendBoxConfig U₂) p₁ -
                    wilsonPlaquetteDensity (extendBoxConfig U₁) p₁ :=
                Finset.sum_eq_single p₁
                  (fun p hp hnep => huniq p (Finset.mem_union_right _ hp) hnep)
                  (fun h => (h hp1b).elim)
              have hsum_r : ∑ p ∈ Pr_i, (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
                    wilsonPlaquetteDensity (extendBoxConfig U₁) p) = 0 :=
                Finset.sum_eq_zero fun p hp =>
                  huniq p (Finset.mem_union_left _ hp) fun heq =>
                    Finset.disjoint_left.mp hdisj_rb (heq ▸ hp) hp1b
              rw [hsum_r, hsum_b]
              have hsb_nn : 0 ≤ s * β := mul_nonneg hs0 hβ.le
              have hsb_le : s * β ≤ β := by nlinarith only [hs1, hβ]
              constructor <;> refine Real.exp_le_exp.mpr ?_ <;>
                nlinarith only [hd1.1, hd1.2, hd2.1, hd2.2, hβ, hsb_nn, hsb_le]
          · push Not at hex
            have hsum_r : ∑ p ∈ Pr_i, (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
                  wilsonPlaquetteDensity (extendBoxConfig U₁) p) = 0 :=
              Finset.sum_eq_zero fun p hp => hdiff_zero p (Finset.mem_union_left _ hp)
                (hex p (Finset.mem_union_left _ hp))
            have hsum_b : ∑ p ∈ Pb_i, (wilsonPlaquetteDensity (extendBoxConfig U₂) p -
                  wilsonPlaquetteDensity (extendBoxConfig U₁) p) = 0 :=
              Finset.sum_eq_zero fun p hp => hdiff_zero p (Finset.mem_union_right _ hp)
                (hex p (Finset.mem_union_right _ hp))
            rw [hsum_r, hsum_b]
            constructor <;> refine Real.exp_le_exp.mpr ?_ <;> linarith only [hβ]
        exact DobrushinUniqueness.abs_tilted_expectation_diff_le_tanh
          (hlocW_cont_snd i u_B) (hlocW_cont_snd i u_B') hh₂_cont
          (hlocW_pos i u_B) (hlocW_pos i u_B') hβ.le
          (DobrushinUniqueness.oscAt_nonneg i hg_bdd) hratio hosc_h₂
      · simp only [hnbr, ↓reduceIte, zero_mul]
        have hw_eq : ∀ u, w₂ u = w₁ u := fun u => by
          have hno_j : ∀ p ∈ P_O, i.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p →
              j.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p := by
            intro p hpO hip hjp
            rw [hPO] at hpO
            apply hnbr
            rw [DobrushinUniqueness.mem_linkNeighbors]
            exact ⟨fun h => hne (Subtype.ext (Subtype.ext h)), p,
              PolymerCluster.isOrderedPlaquette_of_mem_boxPlaquettes Λ (Finset.mem_filter.mp hpO).1,
              hip, hjp⟩
          dsimp only [w₁, w₂, locW, interpPlaqWeight, DobrushinUniqueness.plaqSetWeight, wilsonAction]
          apply congrArg₂ (· * ·)
          · apply congrArg Real.exp
            apply congrArg Neg.neg
            apply congrArg (β * ·)
            exact Finset.sum_congr rfl fun p hp => hagree_p p u
              (hno_j p (Finset.mem_filter.mp (hPrest ▸ (Finset.mem_filter.mp hp).1)).1 (Finset.mem_filter.mp hp).2)
          · apply congrArg Real.exp
            apply congrArg Neg.neg
            apply congrArg ((s * β) * ·)
            exact Finset.sum_congr rfl fun p hp => hagree_p p u
              (hno_j p (Finset.mem_filter.mp (hPbdry ▸ (Finset.mem_filter.mp hp).1)).1 (Finset.mem_filter.mp hp).2)
        have hZ_eq : locZ i u_B' = locZ i u_B :=
          integral_congr_ae (Eventually.of_forall hw_eq)
        have hnum_eq : ∫ u, w₂ u * h₂ u ∂(SUNHaar.sunHaarMeasure N) =
            ∫ u, w₁ u * h₂ u ∂(SUNHaar.sunHaarMeasure N) :=
          integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [hw_eq u])
        rw [hZ_eq, hnum_eq, sub_self, abs_zero]
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  -- Lift `E x` to functionals on `V_B → SUN N` and prove invariance under `K i` (`i ∈ I`).
  let liftB : ({l : Λ.boxLinks // l ∈ B \ A} → SUN N) →
      ({l : Λ.boxLinks // l ∈ O} → SUN N) → (V_B → SUN N) :=
    fun x u_O l =>
      if hA' : l.1 ∈ A then u_O ⟨l.1, hO ▸ Finset.mem_inter.mpr ⟨hA', l.2⟩⟩
      else x ⟨l.1, Finset.mem_sdiff.mpr ⟨l.2, hA'⟩⟩
  have hcomb_lift : ∀ u_O x, combine u_O x = pasteB (liftB x u_O) := hcomb
  have hliftB_cont : ∀ x, Continuous (liftB x) := fun x =>
    continuous_pi fun l => by
      dsimp only [liftB]
      by_cases hA' : l.1 ∈ A
      · simp only [hA', ↓reduceDIte]; exact continuous_apply _
      · simp only [hA', ↓reduceDIte]; exact continuous_const
  have hZ_pos : ∀ x, 0 < Z x := fun x => by
    have hc : Continuous (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x)) := by
      simp_rw [hcomb_lift]
      exact (continuous_interpPlaqWeight β s Λ P_rest P_bdry).comp (hpasteB_cont.comp (hliftB_cont x))
    obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    have hle := integral_mono (integrable_const (μ := μO) _) (DobrushinUniqueness.integrable_of_cont hc)
      (fun u_O => hmin (Set.mem_univ u_O))
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (interpPlaqWeight_pos _ _ _ _ _ _) hle
  let EB : ({l : Λ.boxLinks // l ∈ B \ A} → SUN N) → ((V_B → SUN N) → ℝ) → ℝ :=
    fun x g => (Z x)⁻¹ *
      ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x) * g (liftB x u_O) ∂μO
  have hEB_inv : ∀ x (i : V_B) (hi : i ∈ I) (g : (V_B → SUN N) → ℝ), Continuous g →
      EB x (K i g) = EB x g := by
    intro x i hi g hg
    have hiA : i.1 ∈ A := (Finset.mem_filter.mp hi).2
    let iO : {l : Λ.boxLinks // l ∈ O} := ⟨i.1, hO ▸ Finset.mem_inter.mpr ⟨hiA, i.2⟩⟩
    let e := CharacterExpansion.splitCoordEquiv (α := SUN N) iO
    have hmp := CharacterExpansion.measurePreserving_splitCoordEquiv_symm (SUNHaar.sunHaarMeasure N) iO
    let μrest := Measure.pi (fun _ : {k : {l : Λ.boxLinks // l ∈ O} // k ≠ iO} => SUNHaar.sunHaarMeasure N)
    have he_cont : Continuous e.symm := continuous_pi fun k => by
      change Continuous (fun p : SUN N × ({k : {l : Λ.boxLinks // l ∈ O} // k ≠ iO} → SUN N) =>
        if hk : k = iO then p.1 else p.2 ⟨k, hk⟩)
      by_cases hk : k = iO
      · simp only [hk, ↓reduceDIte]; exact continuous_fst
      · simp only [hk, ↓reduceDIte]; exact (continuous_apply _).comp continuous_snd
    dsimp only [EB]
    congr 1
    have hw_c : Continuous (fun z : SUN N × ({k : {l : Λ.boxLinks // l ∈ O} // k ≠ iO} → SUN N) =>
        interpPlaqWeight β s Λ P_rest P_bdry (combine (e.symm z) x)) := by
      simp_rw [hcomb_lift]
      exact (continuous_interpPlaqWeight β s Λ P_rest P_bdry).comp (hpasteB_cont.comp ((hliftB_cont x).comp he_cont))
    have hint1 : Integrable (fun z : SUN N × _ =>
        interpPlaqWeight β s Λ P_rest P_bdry (combine (e.symm z) x) * K i g (liftB x (e.symm z)))
        ((SUNHaar.sunHaarMeasure N).prod μrest) :=
      DobrushinUniqueness.integrable_of_cont
        (hw_c.mul ((hK_cont i g hg).comp ((hliftB_cont x).comp he_cont)))
    have hint2 : Integrable (fun z : SUN N × _ =>
        interpPlaqWeight β s Λ P_rest P_bdry (combine (e.symm z) x) * g (liftB x (e.symm z)))
        ((SUNHaar.sunHaarMeasure N).prod μrest) :=
      DobrushinUniqueness.integrable_of_cont (hw_c.mul (hg.comp ((hliftB_cont x).comp he_cont)))
    change ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x) * K i g (liftB x u_O) ∂μO =
      ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x) * g (liftB x u_O) ∂μO
    rw [← hmp.integral_comp' (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x) * K i g (liftB x u_O)),
      ← hmp.integral_comp' (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x) * g (liftB x u_O)),
      integral_prod_symm _ hint1, integral_prod_symm _ hint2]
    refine integral_congr_ae (Eventually.of_forall fun rest => ?_)
    let uB₀ : V_B → SUN N := liftB x (e.symm (1, rest))
    have hupd_eq : ∀ u : SUN N, liftB x (e.symm (u, rest)) = Function.update uB₀ i u := by
      intro u; funext k
      by_cases hk : k = i
      · subst hk; simp [liftB, hiA, e, CharacterExpansion.splitCoordEquiv, iO]
      · dsimp only [uB₀, liftB]
        by_cases hkA : k.1 ∈ A
        · simp only [hkA, ↓reduceDIte]
          have hneO : (⟨k.1, hO ▸ Finset.mem_inter.mpr ⟨hkA, k.2⟩⟩ : {l : Λ.boxLinks // l ∈ O}) ≠ iO :=
            fun h => hk (Subtype.ext (congrArg (fun z : {l : Λ.boxLinks // l ∈ O} => z.1) h))
          simp [e, CharacterExpansion.splitCoordEquiv, hneO, hk, hkA]
        · simp [hkA, hk]
    set W_out : ℝ := interpPlaqWeight β s Λ
      (P_rest.filter (fun p => i.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p))
      (P_bdry.filter (fun p => i.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p))
      (pasteB uB₀)
    have hsplit_w : ∀ u : SUN N,
        interpPlaqWeight β s Λ P_rest P_bdry (combine (e.symm (u, rest)) x) =
          W_out * locW i uB₀ u := by
      intro u
      have hcomb_u : combine (e.symm (u, rest)) x = pasteB (Function.update uB₀ i u) := by
        rw [hcomb_lift, hupd_eq u]
      rw [hcomb_u]
      have hfac : ∀ (β' : ℝ) (P : Finset Plaquette),
          DobrushinUniqueness.plaqSetWeight β' Λ P (pasteB (Function.update uB₀ i u)) =
            DobrushinUniqueness.plaqSetWeight β' Λ
              (P.filter (fun p => i.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p)) (pasteB uB₀) *
            DobrushinUniqueness.plaqSetWeight β' Λ
              (P.filter (fun p => i.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p))
              (pasteB (Function.update uB₀ i u)) := by
        intro β' P
        unfold DobrushinUniqueness.plaqSetWeight wilsonAction
        rw [← Real.exp_add]
        apply congrArg Real.exp
        have hs' := (Finset.sum_filter_add_sum_filter_not P
          (fun p => i.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p)
          (fun p => wilsonPlaquetteDensity (extendBoxConfig (pasteB (Function.update uB₀ i u))) p)).symm
        have hout : ∑ p ∈ P.filter (fun p => i.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p),
              wilsonPlaquetteDensity (extendBoxConfig (pasteB (Function.update uB₀ i u))) p =
            ∑ p ∈ P.filter (fun p => i.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p),
              wilsonPlaquetteDensity (extendBoxConfig (pasteB uB₀)) p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hnot : i.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p := (Finset.mem_filter.mp hp).2
          refine DobrushinUniqueness.wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
          unfold extendBoxConfig
          by_cases hlb : l ∈ Λ.boxLinks
          · simp only [hlb, ↓reduceDIte]
            dsimp only [pasteB, WilsonDobrushinGap4D.pasteBlock]
            by_cases hlB : (⟨l, hlb⟩ : Λ.boxLinks) ∈ B
            · simp only [hlB, ↓reduceDIte]
              have hne : (⟨⟨l, hlb⟩, hlB⟩ : V_B) ≠ i := fun h => hnot (congrArg (fun z => z.1.1) h ▸ hl)
              exact Function.update_of_ne hne u uB₀
            · simp [hlB]
          · simp [hlb]
        rw [hs', hout]; ring
      dsimp only [interpPlaqWeight, W_out, locW]
      rw [hfac β P_rest, hfac (s * β) P_bdry]
      ring
    have hK_upd : ∀ u : SUN N, K i g (Function.update uB₀ i u) = K i g uB₀ := fun u => by
      dsimp only [K, locZ, locW]; simp_rw [Function.update_idem]
    have h1 : ∀ u : SUN N,
        interpPlaqWeight β s Λ P_rest P_bdry (combine (e.symm (u, rest)) x) *
          K i g (liftB x (e.symm (u, rest))) =
        (W_out * K i g uB₀) * locW i uB₀ u := fun u => by
      rw [hsplit_w u, hupd_eq u, hK_upd u]; ring
    have h2 : ∀ u : SUN N,
        interpPlaqWeight β s Λ P_rest P_bdry (combine (e.symm (u, rest)) x) *
          g (liftB x (e.symm (u, rest))) =
        W_out * (locW i uB₀ u * g (Function.update uB₀ i u)) := fun u => by
      rw [hsplit_w u, hupd_eq u]; ring
    simp_rw [h1, h2]
    rw [integral_const_mul, integral_const_mul]
    change (W_out * K i g uB₀) * locZ i uB₀ = _
    dsimp only [K]
    have hZne : locZ i uB₀ ≠ 0 := (hlocZ_pos i uB₀).ne'
    field_simp [hZne]
  -- Oscillation bound `|EB x₁ g - EB x₂ g| ≤ R_osc` when `|g u - g u'| ≤ R_osc`.
  have hEB_osc : ∀ g : (V_B → SUN N) → ℝ, Continuous g → ∀ R_osc : ℝ,
      (∀ u u' : V_B → SUN N, |g u - g u'| ≤ R_osc) → |EB x₁ g - EB x₂ g| ≤ R_osc := by
    intro g hg R_osc hR
    have hpt : ∀ u : V_B → SUN N, |g u - EB x₂ g| ≤ R_osc := by
      intro u
      have hZ2 := hZ_pos x₂
      have hw2 : Continuous (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂)) := by
        simp_rw [hcomb_lift]
        exact (continuous_interpPlaqWeight β s Λ P_rest P_bdry).comp (hpasteB_cont.comp (hliftB_cont x₂))
      have hg2 : Continuous (fun u_O => g (liftB x₂ u_O)) := hg.comp (hliftB_cont x₂)
      have hrew : g u - EB x₂ g = (Z x₂)⁻¹ * ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) *
          (g u - g (liftB x₂ u_O)) ∂μO := by
        dsimp only [EB]
        have hfun : (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) *
              (g u - g (liftB x₂ u_O))) =
            fun u_O => g u * interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) -
              interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) * g (liftB x₂ u_O) := by
          funext u_O; ring
        have hint_a : Integrable (fun u_O => g u * interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂)) μO :=
          (DobrushinUniqueness.integrable_of_cont hw2).const_mul (g u)
        have hint_b : Integrable (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) * g (liftB x₂ u_O)) μO :=
          DobrushinUniqueness.integrable_of_cont (hw2.mul hg2)
        rw [hfun, integral_sub hint_a hint_b, integral_const_mul]
        change g u - (Z x₂)⁻¹ * _ = (Z x₂)⁻¹ * (g u * Z x₂ - _)
        field_simp [hZ2.ne']
      rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hZ2)]
      have hnum : |∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) *
          (g u - g (liftB x₂ u_O)) ∂μO| ≤ Z x₂ * R_osc := by
        calc |∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) * (g u - g (liftB x₂ u_O)) ∂μO|
            ≤ ∫ u_O, |interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) * (g u - g (liftB x₂ u_O))| ∂μO := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) * (g u - g (liftB x₂ u_O)))
          _ ≤ ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) * R_osc ∂μO := by
              refine integral_mono
                (DobrushinUniqueness.integrable_of_cont (hw2.mul ((continuous_const (y := g u)).sub hg2)).abs)
                (DobrushinUniqueness.integrable_of_cont (hw2.mul (continuous_const (y := R_osc)))) fun u_O => ?_
              rw [abs_mul, abs_of_pos (interpPlaqWeight_pos _ _ _ _ _ _)]
              exact mul_le_mul_of_nonneg_left (hR u _) (interpPlaqWeight_pos _ _ _ _ _ _).le
          _ = Z x₂ * R_osc := by rw [integral_mul_const]
      calc (Z x₂)⁻¹ * |∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) * (g u - g (liftB x₂ u_O)) ∂μO|
          ≤ (Z x₂)⁻¹ * (Z x₂ * R_osc) := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZ2.le)
        _ = R_osc := by field_simp [hZ2.ne']
    have hZ1 := hZ_pos x₁
    have hw1 : Continuous (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁)) := by
      simp_rw [hcomb_lift]
      exact (continuous_interpPlaqWeight β s Λ P_rest P_bdry).comp (hpasteB_cont.comp (hliftB_cont x₁))
    have hg1 : Continuous (fun u_O => g (liftB x₁ u_O)) := hg.comp (hliftB_cont x₁)
    have hrew1 : EB x₁ g - EB x₂ g = (Z x₁)⁻¹ * ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) *
        (g (liftB x₁ u_O) - EB x₂ g) ∂μO := by
      have hfun : (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) *
            (g (liftB x₁ u_O) - EB x₂ g)) =
          fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) * g (liftB x₁ u_O) -
            EB x₂ g * interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) := by
        funext u_O; ring
      have hint_a : Integrable (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) * g (liftB x₁ u_O)) μO :=
        DobrushinUniqueness.integrable_of_cont (hw1.mul hg1)
      have hint_b : Integrable (fun u_O => EB x₂ g * interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁)) μO :=
        (DobrushinUniqueness.integrable_of_cont hw1).const_mul (EB x₂ g)
      rw [hfun, integral_sub hint_a hint_b, integral_const_mul]
      change (Z x₁)⁻¹ * _ - EB x₂ g = (Z x₁)⁻¹ * (_ - EB x₂ g * Z x₁)
      rw [mul_sub, mul_comm (EB x₂ g) (Z x₁), ← mul_assoc, inv_mul_cancel₀ hZ1.ne', one_mul]
    rw [hrew1, abs_mul, abs_of_pos (inv_pos.mpr hZ1)]
    have hnum1 : |∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) *
        (g (liftB x₁ u_O) - EB x₂ g) ∂μO| ≤ Z x₁ * R_osc := by
      calc |∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) * (g (liftB x₁ u_O) - EB x₂ g) ∂μO|
          ≤ ∫ u_O, |interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) * (g (liftB x₁ u_O) - EB x₂ g)| ∂μO := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) * (g (liftB x₁ u_O) - EB x₂ g))
        _ ≤ ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) * R_osc ∂μO := by
            refine integral_mono
              (DobrushinUniqueness.integrable_of_cont (hw1.mul (hg1.sub (continuous_const (y := EB x₂ g)))).abs)
              (DobrushinUniqueness.integrable_of_cont (hw1.mul (continuous_const (y := R_osc)))) fun u_O => ?_
            rw [abs_mul, abs_of_pos (interpPlaqWeight_pos _ _ _ _ _ _)]
            exact mul_le_mul_of_nonneg_left (hpt _) (interpPlaqWeight_pos _ _ _ _ _ _).le
        _ = Z x₁ * R_osc := by rw [integral_mul_const]
    calc (Z x₁)⁻¹ * |∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) * (g (liftB x₁ u_O) - EB x₂ g) ∂μO|
        ≤ (Z x₁)⁻¹ * (Z x₁ * R_osc) := mul_le_mul_of_nonneg_left hnum1 (inv_nonneg.mpr hZ1.le)
      _ = R_osc := by field_simp [hZ1.ne']
  -- Now apply `greedy_weighted_oscillation_contraction` for every `0 ≤ m' < m` and pass `m' ↑ m`!
  let fp : (V_B → SUN N) → ℝ := fun u_B => wilsonPlaquetteDensity (extendBoxConfig (pasteB u_B)) p₀
  have hfp_cont : Continuous fp :=
    (continuous_wilsonPlaquetteDensity_box Λ p₀).comp hpasteB_cont
  have hEB_fp : ∀ x, EB x fp =
      (Z x)⁻¹ * ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x) *
        wilsonPlaquetteDensity (extendBoxConfig (combine u_O x)) p₀ ∂μO := fun x => by
    dsimp only [EB, fp]
    simp_rw [hcomb_lift]
  change |((Z x₁)⁻¹ * ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₁) *
      wilsonPlaquetteDensity (extendBoxConfig (combine u_O x₁)) p₀ ∂μO) -
    ((Z x₂)⁻¹ * ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (combine u_O x₂) *
      wilsonPlaquetteDensity (extendBoxConfig (combine u_O x₂)) p₀ ∂μO)| ≤
    8 * Real.exp (-m * ((c₂ - c₁).toNat : ℝ))
  rw [← hEB_fp x₁, ← hEB_fp x₂]
  refine DobrushinUniqueness.le_mul_exp_of_forall_lt hm_pos fun m' hm'_nn hm'_lt => ?_
  let ψ : Link → ℕ := fun l => (c₂ - l.site ν).toNat
  have hψ_lip : ∀ l l' : Link, l' ∈ DobrushinUniqueness.linkNeighbors l → ψ l ≤ ψ l' + 1 := by
    intro l l' hnbr
    have hdiff := (DobrushinUniqueness.linkNeighbors_coord_diff_le_one hnbr ν).1
    rw [abs_le] at hdiff
    dsimp only [ψ]; omega
  let w : V_B → ℝ := fun l => Real.exp (-m' * (ψ l.1.1 : ℝ))
  set θ : ℝ := 18 * Real.tanh β * Real.exp m'
  have hθ_lt : θ < 1 := by
    have hexp_lt : Real.exp m' < Real.exp m := Real.exp_lt_exp.mpr hm'_lt
    have hexp_m : Real.exp m = 1 / (18 * Real.tanh β) := Real.exp_log (div_pos zero_lt_one h18t_pos)
    rw [hexp_m] at hexp_lt
    calc θ = 18 * Real.tanh β * Real.exp m' := rfl
      _ < 18 * Real.tanh β * (1 / (18 * Real.tanh β)) := mul_lt_mul_of_pos_left hexp_lt h18t_pos
      _ = 1 := by field_simp [h18t_pos.ne']
  have hcoords := rectLinks_cut_compl_coords Λ Q ν c₁ c₂ hc1 hc12 hc2
  have hcontr := DobrushinUniqueness.greedy_weighted_oscillation_contraction
    I K C_B w θ
    (fun _ => Real.exp_pos _)
    (fun j hjOut => by
      have hj_notA : j.1 ∉ A := fun hA' => hjOut (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA'⟩)
      have hj_R : j.1 ∈ rectLinks Λ Q :=
        rectLinks_cutRight_subset Λ Q ν c₁ hc1 (hc12.le.trans hc2) (hB ▸ j.2)
      have hge := hcoords.2 j.1 (Finset.mem_sdiff.mpr ⟨hj_R, fun h => hj_notA (hA.symm ▸ h)⟩)
      have hψ0 : ψ j.1.1 = 0 := by dsimp only [ψ]; omega
      simp [w, hψ0])
    hθ_lt
    (fun i _ => by
      have hfull := DobrushinUniqueness.dobrushinMatrix_weighted_sum_le hβ.le hm'_nn Λ ψ hψ_lip i.1
      calc ∑ j : V_B, C_B i j * w j
          = ∑ j ∈ B, DobrushinUniqueness.dobrushinMatrix β Λ i.1 j * Real.exp (-m' * (ψ j.1 : ℝ)) := by
            rw [← Finset.sum_coe_sort B (fun j => DobrushinUniqueness.dobrushinMatrix β Λ i.1 j *
              Real.exp (-m' * (ψ j.1 : ℝ)))]
            rfl
        _ ≤ ∑ j : Λ.boxLinks, DobrushinUniqueness.dobrushinMatrix β Λ i.1 j *
              Real.exp (-m' * (ψ j.1 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun j _ _ => by
              unfold DobrushinUniqueness.dobrushinMatrix
              split_ifs
              · exact mul_nonneg htanh_pos.le (Real.exp_pos _).le
              · simp
        _ ≤ θ * w i := hfull)
    (fun i _ g hg => hK_cont i g hg)
    (fun i _ g hg => hK_self i g hg)
    hK_other
    (fun i j => by dsimp only [C_B]; split_ifs; exact htanh_pos.le; exact le_rfl)
    (EB x₁) (EB x₂)
    (fun i hi g hg => hEB_inv x₁ i hi g hg)
    (fun i hi g hg => hEB_inv x₂ i hi g hg)
    hEB_osc fp hfp_cont
  -- Bound `∑ j : V_B, w j * oscAt j fp ≤ 8 * exp(-m' * d)`.
  set Sp : Finset V_B := Finset.univ.filter (fun j : V_B => j.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p₀)
  have hsum_restrict : ∑ j : V_B, w j * DobrushinUniqueness.oscAt j fp =
      ∑ j ∈ Sp, w j * DobrushinUniqueness.oscAt j fp := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : V_B => j.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p₀)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : V_B => j.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p₀),
        w j * DobrushinUniqueness.oscAt j fp = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot : j.1.1 ∉ LatticeAnimals.plaquetteBoundaryLinks p₀ := (Finset.mem_filter.mp hj).2
        have hosc0 : DobrushinUniqueness.oscAt j fp = 0 := by
          refine DobrushinUniqueness.oscAt_eq_zero_of_indep j
            (DobrushinUniqueness.bounded_of_continuous_compact hfp_cont) fun u_B u => ?_
          refine DobrushinUniqueness.wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
          unfold extendBoxConfig
          by_cases hlb : l ∈ Λ.boxLinks
          · simp only [hlb, ↓reduceDIte]
            dsimp only [pasteB, WilsonDobrushinGap4D.pasteBlock]
            by_cases hlB : (⟨l, hlb⟩ : Λ.boxLinks) ∈ B
            · simp only [hlB, ↓reduceDIte]
              have hne : (⟨⟨l, hlb⟩, hlB⟩ : V_B) ≠ j := fun h => hnot (congrArg (fun z => z.1.1) h ▸ hl)
              exact Function.update_of_ne hne u u_B
            · simp [hlB]
          · simp [hlb]
        rw [hosc0, mul_zero]
    rw [h0, add_zero]
  have hSp_card : Sp.card ≤ 4 := by
    have hinj : (Sp.image (fun j : V_B => j.1.1)).card = Sp.card :=
      Finset.card_image_of_injective Sp fun j₁ j₂ h => Subtype.ext (Subtype.ext h)
    have hsub : Sp.image (fun j : V_B => j.1.1) ⊆ LatticeAnimals.plaquetteBoundaryLinks p₀ := by
      intro l hl; rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
    calc Sp.card = (Sp.image (fun j : V_B => j.1.1)).card := hinj.symm
      _ ≤ (LatticeAnimals.plaquetteBoundaryLinks p₀).card := Finset.card_le_card hsub
      _ = 4 := LatticeAnimals.plaquetteBoundaryLinks_card p₀
  -- Every `l ∈ plaquetteBoundaryLinks p₀` has `l.site ν ≤ c₁`, hence `ψ l ≥ (c₂ - c₁).toNat`.
  have hp₀_site_le : p₀.site ν ≤ c₁ - 1 := by
    have hp₀' : p₀ ∈ P_O.filter (fun p => ∃ l ∈ R \ B, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p) :=
      hPbdry ▸ hp₀
    rcases (Finset.mem_filter.mp hp₀').2 with ⟨lB, hlB, hlpB⟩
    have hlB' : lB ∈ rectLinks Λ Q \ rectLinks Λ (Q.cutRight ν c₁ (hc12.le.trans hc2)) := by
      rwa [← hR, ← hB]
    have h1 := hcoords.1 lB hlB'
    have h2 := (DobrushinUniqueness.plaquetteBoundaryLinks_coord_bounds hlpB ν).1.1
    omega
  have hsum_le : ∑ j ∈ Sp, w j * DobrushinUniqueness.oscAt j fp ≤
      8 * Real.exp (-m' * ((c₂ - c₁).toNat : ℝ)) := by
    calc ∑ j ∈ Sp, w j * DobrushinUniqueness.oscAt j fp
        ≤ ∑ _j ∈ Sp, Real.exp (-m' * ((c₂ - c₁).toNat : ℝ)) * 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjp : j.1.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p₀ := (Finset.mem_filter.mp hj).2
          have hj_le : j.1.1.site ν ≤ c₁ := by
            have h2 := (DobrushinUniqueness.plaquetteBoundaryLinks_coord_bounds hjp ν).1.2
            omega
          have hd_le : (c₂ - c₁).toNat ≤ ψ j.1.1 := by dsimp only [ψ]; omega
          have hw_le : w j ≤ Real.exp (-m' * ((c₂ - c₁).toNat : ℝ)) := by
            dsimp only [w]
            refine Real.exp_le_exp.mpr ?_
            have hcast : ((c₂ - c₁).toNat : ℝ) ≤ (ψ j.1.1 : ℝ) := by exact_mod_cast hd_le
            nlinarith
          have hosc_le : DobrushinUniqueness.oscAt j fp ≤ 2 :=
            DobrushinUniqueness.oscAt_le j fun u_B u => by
              have h1 := ZegarlinskiDobrushinLSI.wilsonPlaquetteDensity_bounds (by omega : 1 ≤ N)
                (extendBoxConfig (pasteB u_B)) p₀
              have h2 := ZegarlinskiDobrushinLSI.wilsonPlaquetteDensity_bounds (by omega : 1 ≤ N)
                (extendBoxConfig (pasteB (Function.update u_B j u))) p₀
              exact abs_le.mpr ⟨by linarith, by linarith⟩
          exact mul_le_mul hw_le hosc_le
            (DobrushinUniqueness.oscAt_nonneg j (DobrushinUniqueness.bounded_of_continuous_compact hfp_cont))
            (Real.exp_pos _).le
      _ = (Sp.card : ℝ) * (Real.exp (-m' * ((c₂ - c₁).toNat : ℝ)) * 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (Real.exp (-m' * ((c₂ - c₁).toNat : ℝ)) * 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSp_card) (by positivity)
      _ = 8 * Real.exp (-m' * ((c₂ - c₁).toNat : ℝ)) := by ring
  exact hcontr.trans (hsum_restrict ▸ hsum_le)

set_option maxHeartbeats 2500000 in
/-- **Unconditional 4D Dobrushin-to-Radon–Nikodym Exponential Slab-Mixing Bridge**:
    Across the ENTIRE 4D Dobrushin strong-coupling regime `0 < β` with `18 * Real.tanh β < 1`
    (`0 < β < arctanh (1 / 18)`) and for EVERY `N ≥ 2`, the 4D `SU(N)` Wilson lattice Gibbs
    measures unconditionally satisfy `SatisfiesWilsonDSSlabMixing N β (192 * β) (Real.log (1 / (18 * Real.tanh β)))`! -/
theorem wilson_dobrushin_slab_mixing {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1) :
    SatisfiesWilsonDSSlabMixing N β (192 * β) (Real.log (1 / (18 * Real.tanh β))) := by
  set m : ℝ := Real.log (1 / (18 * Real.tanh β))
  have htanh_pos : 0 < Real.tanh β := DobrushinUniqueness.tanh_pos_of_pos hβ
  have h18t_pos : 0 < 18 * Real.tanh β := by linarith
  have hm_pos : 0 < m := Real.log_pos (by rw [one_lt_div h18t_pos]; exact hβ_dob)
  refine ⟨by linarith, hm_pos, fun Λ Q ν c₁ c₂ hc1 hc12 hc2 hε_lt η => ?_⟩
  set R := rectLinks Λ Q
  set A := rectLinks Λ (Q.cutLeft ν c₂ (hc1.trans hc12.le))
  set B := rectLinks Λ (Q.cutRight ν c₁ (hc12.le.trans hc2))
  set O := A ∩ B
  set d : ℕ := (c₂ - c₁).toNat
  set ε : ℝ := 192 * β * ((Q.maxSideLen + 2 : ℝ) ^ 3) * Real.exp (-m * (d : ℝ))
  have hAR : A ⊆ R := rectLinks_cutLeft_subset Λ Q ν c₂ _ hc2
  have hBR : B ⊆ R := rectLinks_cutRight_subset Λ Q ν c₁ hc1 _
  have hcov : A ∪ B = R := rectLinks_cut_union Λ Q ν c₁ c₂ hc1 hc12.le hc2
  have hBA_eq : B \ A = R \ A := by
    ext l; simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hlB, hnotA⟩; exact ⟨hBR hlB, hnotA⟩
    · rintro ⟨hlR, hnotA⟩
      have hu := Finset.mem_union.mp (hcov.symm ▸ hlR)
      exact ⟨hu.resolve_left hnotA, hnotA⟩
  -- 3-way measure-preserving split of `V_R` into `(V_O, (V₁, V₂))`.
  let V_R := {l : Λ.boxLinks // l ∈ R}
  let V_O := {l : Λ.boxLinks // l ∈ O}
  let V₁ := {l : Λ.boxLinks // l ∈ B \ A}
  let V₂ := {l : Λ.boxLinks // l ∈ R \ B}
  let pO : V_R → Prop := fun l => l.1 ∈ O
  let e1 := PolymerCluster.splitPredEquiv (α := SUN N) pO
  let V_O' := {l : V_R // pO l}
  let V_Oc := {l : V_R // ¬ pO l}
  let p1 : V_Oc → Prop := fun l => l.1.1 ∉ A
  let e2 := PolymerCluster.splitPredEquiv (α := SUN N) p1
  let V₁' := {l : V_Oc // p1 l}
  let V₂' := {l : V_Oc // ¬ p1 l}
  let idxO : V_O' ≃ V_O :=
    { toFun := fun l => ⟨l.1.1, l.2⟩
      invFun := fun l => ⟨⟨l.1, hAR (Finset.mem_inter.mp l.2).1⟩, l.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let idx1 : V₁' ≃ V₁ :=
    { toFun := fun l => ⟨l.1.1.1, hBA_eq.symm ▸ Finset.mem_sdiff.mpr ⟨l.1.1.2, l.2⟩⟩
      invFun := fun l => ⟨⟨⟨l.1, hBR (Finset.mem_sdiff.mp l.2).1⟩,
        fun hO => (Finset.mem_sdiff.mp l.2).2 (Finset.mem_inter.mp hO).1⟩,
        (Finset.mem_sdiff.mp l.2).2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let idx2 : V₂' ≃ V₂ :=
    { toFun := fun l => ⟨l.1.1.1, Finset.mem_sdiff.mpr ⟨l.1.1.2, fun hB => by
        have hA : l.1.1.1 ∈ A := by by_contra hnot; exact l.2 hnot
        exact l.1.2 (Finset.mem_inter.mpr ⟨hA, hB⟩)⟩⟩
      invFun := fun l => ⟨⟨⟨l.1, (Finset.mem_sdiff.mp l.2).1⟩,
        fun hO => (Finset.mem_sdiff.mp l.2).2 (Finset.mem_inter.mp hO).2⟩,
        fun hnotA => (Finset.mem_sdiff.mp l.2).2
          ((Finset.mem_union.mp (hcov.symm ▸ (Finset.mem_sdiff.mp l.2).1)).resolve_left hnotA)⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eO := DobrushinUniqueness.reindexPiEquiv (α := SUN N) idxO
  let eV1 := DobrushinUniqueness.reindexPiEquiv (α := SUN N) idx1
  let eV2 := DobrushinUniqueness.reindexPiEquiv (α := SUN N) idx2
  let glueR : (V_O → SUN N) → (V₁ → SUN N) → (V₂ → SUN N) → (V_R → SUN N) :=
    fun u_O x y => e1.symm (eO.symm u_O, e2.symm (eV1.symm x, eV2.symm y))
  let glueCfg : (V_O → SUN N) → (V₁ → SUN N) → (V₂ → SUN N) → FiniteBoxConfig N Λ :=
    fun u_O x y => WilsonDobrushinGap4D.pasteBlock R η (glueR u_O x y)
  let μO := Measure.pi (fun _ : V_O => SUNHaar.sunHaarMeasure N)
  let μ1 := Measure.pi (fun _ : V₁ => SUNHaar.sunHaarMeasure N)
  let μ2 := Measure.pi (fun _ : V₂ => SUNHaar.sunHaarMeasure N)
  -- Measure-preserving equivalence `(V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) ≃ᵐ (V_R → SUN N)`.
  let eGlue : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) ≃ᵐ (V_R → SUN N) :=
    (eO.symm.prodCongr ((eV1.symm.prodCongr eV2.symm).trans e2.symm)).trans e1.symm
  have heGlue_apply : ∀ z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)),
      eGlue z = glueR z.1 z.2.1 z.2.2 := fun _ => rfl
  have hmp_glue : MeasurePreserving eGlue (μO.prod (μ1.prod μ2)) (blockHaarMeasure N Λ R) := by
    have hmp1 := measurePreserving_splitPred_subtype (N := N) pO
    have hmp2 := measurePreserving_splitPred_subtype (N := N) p1
    have hmpO := DobrushinUniqueness.measurePreserving_reindexPiEquiv_symm (SUNHaar.sunHaarMeasure N) idxO
    have hmpV1 := DobrushinUniqueness.measurePreserving_reindexPiEquiv_symm (SUNHaar.sunHaarMeasure N) idx1
    have hmpV2 := DobrushinUniqueness.measurePreserving_reindexPiEquiv_symm (SUNHaar.sunHaarMeasure N) idx2
    exact hmp1.comp (hmpO.prod (hmp2.comp (hmpV1.prod hmpV2)))
  have hglueR_cont : Continuous
      (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) => glueR z.1 z.2.1 z.2.2) := by
    have hO_c : Continuous eO.symm := continuous_pi fun l => continuous_apply (idxO l)
    have h1_c : Continuous eV1.symm := continuous_pi fun l => continuous_apply (idx1 l)
    have h2_c : Continuous eV2.symm := continuous_pi fun l => continuous_apply (idx2 l)
    exact DobrushinUniqueness.continuous_splitPredEquiv_symm.comp
      ((hO_c.comp continuous_fst).prodMk
        (DobrushinUniqueness.continuous_splitPredEquiv_symm.comp
          (((h1_c.comp continuous_fst).prodMk (h2_c.comp continuous_snd)).comp continuous_snd)))
  have hglueCfg_cont : Continuous
      (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) => glueCfg z.1 z.2.1 z.2.2) :=
    (WilsonDobrushinGap4D.continuous_pasteBlock_snd Λ R η).comp hglueR_cont
  -- Explicit coordinate evaluation of `glueCfg u_O x y`.
  have hglueCfg_eval : ∀ u_O x y (l : Λ.boxLinks),
      glueCfg u_O x y l =
        if hO : l ∈ O then u_O ⟨l, hO⟩
        else if h1 : l ∈ B \ A then x ⟨l, h1⟩
        else if h2 : l ∈ R \ B then y ⟨l, h2⟩
        else η l := by
    intro u_O x y l
    dsimp only [glueCfg, glueR, WilsonDobrushinGap4D.pasteBlock, e1, e2, eO, eV1, eV2,
      PolymerCluster.splitPredEquiv, DobrushinUniqueness.reindexPiEquiv, idxO, idx1, idx2, pO, p1]
    by_cases hO : l ∈ O
    · have hlR : l ∈ R := hAR (Finset.mem_inter.mp hO).1
      simp [hO, hlR]
    · by_cases h1 : l ∈ B \ A
      · have hlR : l ∈ R := hBR (Finset.mem_sdiff.mp h1).1
        have hnotA : l ∉ A := (Finset.mem_sdiff.mp h1).2
        simp [hO, h1, hlR, hnotA]
      · by_cases h2 : l ∈ R \ B
        · have hlR : l ∈ R := (Finset.mem_sdiff.mp h2).1
          have hnotB : l ∉ B := (Finset.mem_sdiff.mp h2).2
          have hlA : l ∈ A := (Finset.mem_union.mp (hcov.symm ▸ hlR)).resolve_right hnotB
          simp [hO, h1, h2, hlR, hlA]
        · have hnotR : l ∉ R := by
            intro hlR
            by_cases hlB : l ∈ B
            · by_cases hlA : l ∈ A
              · exact hO (Finset.mem_inter.mpr ⟨hlA, hlB⟩)
              · exact h1 (Finset.mem_sdiff.mpr ⟨hlB, hlA⟩)
            · exact h2 (Finset.mem_sdiff.mpr ⟨hlR, hlB⟩)
          simp [hO, h1, h2, hnotR]
  -- Partition `blockPlaquettes Λ R` into `P_O`, `P_1`, `P_2`, and `P_O` into `P_rest`, `P_bdry`.
  set P_R := WilsonDobrushinGap4D.blockPlaquettes Λ R
  set P_O := WilsonDobrushinGap4D.blockPlaquettes Λ O
  set P_bdry := P_O.filter (fun p => ∃ l ∈ R \ B, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p)
  set P_rest := P_O.filter (fun p => ¬ ∃ l ∈ R \ B, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p)
  set P_1 := (P_R \ P_O).filter (fun p => ∃ l ∈ B \ A, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p)
  set P_2 := (P_R \ P_O).filter (fun p => ∃ l ∈ R \ B, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p)
  have hPO_sub : P_O ⊆ P_R := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_box, ⟨l, hlO, hlp⟩⟩
    exact Finset.mem_filter.mpr ⟨hp_box, ⟨l, hAR (Finset.mem_inter.mp hlO).1, hlp⟩⟩
  have hdisj_12 : Disjoint P_1 P_2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    rw [hBA_eq] at h1
    exact no_plaquette_touches_both_sides Λ Q ν c₁ c₂ hc1 hc12 hc2 p ⟨h1, h2⟩
  have hP12_union : P_1 ∪ P_2 = P_R \ P_O := by
    refine Finset.Subset.antisymm
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpR, hnotO⟩
    rcases (Finset.mem_filter.mp hpR).2 with ⟨l, hlR, hlp⟩
    have hl_notO : l ∉ O := fun hlO => hnotO (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpR).1, ⟨l, hlO, hlp⟩⟩)
    rw [Finset.mem_union]
    by_cases hlB : l ∈ B
    · left
      have hl_notA : l ∉ A := fun hlA => hl_notO (Finset.mem_inter.mpr ⟨hlA, hlB⟩)
      exact Finset.mem_filter.mpr ⟨hp, ⟨l, Finset.mem_sdiff.mpr ⟨hlB, hl_notA⟩, hlp⟩⟩
    · right
      exact Finset.mem_filter.mpr ⟨hp, ⟨l, Finset.mem_sdiff.mpr ⟨hlR, hlB⟩, hlp⟩⟩
  -- Factor `blockWilsonWeight β Λ R η (glueR u_O x y) = W₁ x * W₂ y * W_O u_O x y`.
  let W₁ : (V₁ → SUN N) → ℝ := fun x =>
    DobrushinUniqueness.plaqSetWeight β Λ P_1 (glueCfg (fun _ => 1) x (fun _ => 1))
  let W₂ : (V₂ → SUN N) → ℝ := fun y =>
    DobrushinUniqueness.plaqSetWeight β Λ P_2 (glueCfg (fun _ => 1) (fun _ => 1) y)
  let Z_s : ℝ → (V₁ → SUN N) → (V₂ → SUN N) → ℝ := fun s x y =>
    ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (glueCfg u_O x y) ∂μO
  let Z_O : (V₁ → SUN N) → (V₂ → SUN N) → ℝ := fun x y => Z_s 1 x y
  have hWO_eq : ∀ u_O x y,
      DobrushinUniqueness.plaqSetWeight β Λ P_O (glueCfg u_O x y) =
        interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg u_O x y) := by
    intro u_O x y
    unfold interpPlaqWeight DobrushinUniqueness.plaqSetWeight wilsonAction
    rw [one_mul, ← Real.exp_add]
    apply congrArg Real.exp
    have hs := (Finset.sum_filter_add_sum_filter_not P_O
      (fun p => ∃ l ∈ R \ B, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p)
      (fun p => wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p)).symm
    change -(β * ∑ p ∈ P_O, _) = -(β * ∑ p ∈ P_rest, _) + -(β * ∑ p ∈ P_bdry, _)
    rw [hs]; ring
  have hweight_factor : ∀ u_O x y,
      WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (glueR u_O x y) =
        W₁ x * W₂ y * interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg u_O x y) := by
    intro u_O x y
    rw [← hWO_eq u_O x y]
    unfold WilsonDobrushinGap4D.blockWilsonWeight DobrushinUniqueness.plaqSetWeight wilsonAction
    change Real.exp (-(β * ∑ p ∈ P_R, wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p)) =
      Real.exp (-(β * ∑ p ∈ P_1, wilsonPlaquetteDensity (extendBoxConfig (glueCfg (fun _ => 1) x (fun _ => 1))) p)) *
      Real.exp (-(β * ∑ p ∈ P_2, wilsonPlaquetteDensity (extendBoxConfig (glueCfg (fun _ => 1) (fun _ => 1) y)) p)) *
      Real.exp (-(β * ∑ p ∈ P_O, wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p))
    rw [← Real.exp_add, ← Real.exp_add]
    apply congrArg Real.exp
    have hsplit : ∑ p ∈ P_R, wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p =
        (∑ p ∈ P_1, wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p) +
        (∑ p ∈ P_2, wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p) +
        (∑ p ∈ P_O, wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p) := by
      rw [← Finset.sum_union hdisj_12, hP12_union, Finset.sum_sdiff hPO_sub]
    have hP1_eq : ∑ p ∈ P_1, wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p =
        ∑ p ∈ P_1, wilsonPlaquetteDensity (extendBoxConfig (glueCfg (fun _ => 1) x (fun _ => 1))) p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hnotO : p ∉ P_O := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
      have hnot2 : p ∉ P_2 := Finset.disjoint_left.mp hdisj_12 hp
      have hp_box : p ∈ Λ.boxPlaquettes := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).1
      refine DobrushinUniqueness.wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
      unfold extendBoxConfig
      by_cases hlb : l ∈ Λ.boxLinks
      · simp only [hlb, ↓reduceDIte]
        rw [hglueCfg_eval, hglueCfg_eval]
        have hl_notO : (⟨l, hlb⟩ : Λ.boxLinks) ∉ O := fun hmem =>
          hnotO (Finset.mem_filter.mpr ⟨hp_box, ⟨⟨l, hlb⟩, hmem, hl⟩⟩)
        have hl_not2 : (⟨l, hlb⟩ : Λ.boxLinks) ∉ R \ B := fun hmem =>
          hnot2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, ⟨⟨l, hlb⟩, hmem, hl⟩⟩)
        simp [hl_notO, hl_not2]
      · simp [hlb]
    have hP2_eq : ∑ p ∈ P_2, wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p =
        ∑ p ∈ P_2, wilsonPlaquetteDensity (extendBoxConfig (glueCfg (fun _ => 1) (fun _ => 1) y)) p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hnotO : p ∉ P_O := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
      have hnot1 : p ∉ P_1 := Finset.disjoint_right.mp hdisj_12 hp
      have hp_box : p ∈ Λ.boxPlaquettes := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).1
      refine DobrushinUniqueness.wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
      unfold extendBoxConfig
      by_cases hlb : l ∈ Λ.boxLinks
      · simp only [hlb, ↓reduceDIte]
        rw [hglueCfg_eval, hglueCfg_eval]
        have hl_notO : (⟨l, hlb⟩ : Λ.boxLinks) ∉ O := fun hmem =>
          hnotO (Finset.mem_filter.mpr ⟨hp_box, ⟨⟨l, hlb⟩, hmem, hl⟩⟩)
        have hl_not1 : (⟨l, hlb⟩ : Λ.boxLinks) ∉ B \ A := fun hmem =>
          hnot1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, ⟨⟨l, hlb⟩, hmem, hl⟩⟩)
        simp [hl_notO, hl_not1]
      · simp [hlb]
    rw [hsplit, hP1_eq, hP2_eq]; ring
  -- Step A: Bound `|log ((Z_O x y * Z_O x' y') / (Z_O x y' * Z_O x' y))| ≤ 16 * β * P_bdry.card * exp(-m * d)`.
  have hglueCfg_uO : ∀ x y, Continuous (fun u_O : V_O → SUN N => glueCfg u_O x y) := fun x y => by
    have hpair : Continuous (fun u_O : V_O → SUN N => (u_O, (x, y))) :=
      continuous_id.prodMk (continuous_const (y := (x, y)))
    have h := hglueCfg_cont.comp hpair
    exact h
  have hZs_pos : ∀ s x y, 0 < Z_s s x y := fun s x y => by
    have hc : Continuous (fun u_O => interpPlaqWeight β s Λ P_rest P_bdry (glueCfg u_O x y)) :=
      (continuous_interpPlaqWeight β s Λ P_rest P_bdry).comp (hglueCfg_uO x y)
    obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    have hle := integral_mono (integrable_const (μ := μO) _) (DobrushinUniqueness.integrable_of_cont hc)
      (fun u_O => hmin (Set.mem_univ u_O))
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (interpPlaqWeight_pos _ _ _ _ _ _) hle
  -- `Z_s 0 x y` is independent of `y`!
  have hZs0_indep : ∀ x y y', Z_s 0 x y = Z_s 0 x y' := by
    intro x y y'
    refine integral_congr_ae (Eventually.of_forall fun u_O => ?_)
    unfold interpPlaqWeight DobrushinUniqueness.plaqSetWeight wilsonAction
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
    apply congrArg Real.exp; apply congrArg Neg.neg; apply congrArg (β * ·)
    refine Finset.sum_congr rfl fun p hp => ?_
    have hnot : ¬ ∃ l ∈ R \ B, l.1 ∈ LatticeAnimals.plaquetteBoundaryLinks p := (Finset.mem_filter.mp hp).2
    refine DobrushinUniqueness.wilsonPlaquetteDensity_congr_boundary fun l hl => ?_
    unfold extendBoxConfig
    by_cases hlb : l ∈ Λ.boxLinks
    · simp only [hlb, ↓reduceDIte]
      rw [hglueCfg_eval, hglueCfg_eval]
      have hl_not2 : (⟨l, hlb⟩ : Λ.boxLinks) ∉ R \ B := fun hmem => hnot ⟨⟨l, hlb⟩, hmem, hl⟩
      simp [hl_not2]
    · simp [hlb]
  -- Differentiate `s ↦ Real.log (Z_s s x y)` for `s ∈ [0, 1]`.
  have hlogZs_deriv : ∀ x y (s : ℝ),
      HasDerivAt (fun t => Real.log (Z_s t x y))
        (-(Z_s s x y)⁻¹ * ∫ u_O, interpPlaqWeight β s Λ P_rest P_bdry (glueCfg u_O x y) *
          wilsonAction β P_bdry (extendBoxConfig (glueCfg u_O x y)) ∂μO) s := by
    intro x y s
    let A_act : (V_O → SUN N) → ℝ := fun u_O =>
      wilsonAction β P_rest (extendBoxConfig (glueCfg u_O x y))
    let B_act : (V_O → SUN N) → ℝ := fun u_O =>
      wilsonAction β P_bdry (extendBoxConfig (glueCfg u_O x y))
    have hA_cont : Continuous A_act :=
      continuous_const.mul (continuous_finset_sum P_rest fun p _ =>
        (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
          (StrongCouplingGap.continuous_boxPlaquetteTrace Λ p)))).comp (hglueCfg_uO x y))
    have hB_cont : Continuous B_act :=
      continuous_const.mul (continuous_finset_sum P_bdry fun p _ =>
        (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
          (StrongCouplingGap.continuous_boxPlaquetteTrace Λ p)))).comp (hglueCfg_uO x y))
    have hF_eq : ∀ t u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x y) =
        Real.exp (-A_act u_O) * Real.exp (-t * B_act u_O) := fun t u_O => by
      dsimp only [interpPlaqWeight, DobrushinUniqueness.plaqSetWeight, wilsonAction, A_act, B_act]
      congr 2; ring
    have hcomp : IsCompact (Set.Icc (s - 1) (s + 1) ×ˢ (Set.univ : Set (V_O → SUN N))) :=
      isCompact_Icc.prod isCompact_univ
    have hd_cont : Continuous (fun q : ℝ × (V_O → SUN N) =>
        -(Real.exp (-A_act q.2) * Real.exp (-q.1 * B_act q.2) * B_act q.2)) :=
      (((Real.continuous_exp.comp (hA_cont.comp continuous_snd).neg).mul
        (Real.continuous_exp.comp (continuous_fst.neg.mul (hB_cont.comp continuous_snd)))).mul
        (hB_cont.comp continuous_snd)).neg
    obtain ⟨Md, hMd⟩ := hcomp.exists_bound_of_continuousOn hd_cont.continuousOn
    have hZ_d : HasDerivAt (fun t => Z_s t x y)
        (∫ u_O, -(interpPlaqWeight β s Λ P_rest P_bdry (glueCfg u_O x y) * B_act u_O) ∂μO) s := by
      have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μO)
        (F := fun t u_O => interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x y))
        (F' := fun t u_O => -(interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x y) * B_act u_O))
        (x₀ := s) (bound := fun _ => Md) (s := Metric.ball s 1) (Metric.ball_mem_nhds s one_pos)
        (Eventually.of_forall fun t =>
          ((continuous_interpPlaqWeight β t Λ P_rest P_bdry).comp (hglueCfg_uO x y)).aestronglyMeasurable)
        (DobrushinUniqueness.integrable_of_cont
          ((continuous_interpPlaqWeight β s Λ P_rest P_bdry).comp (hglueCfg_uO x y)))
        (((continuous_interpPlaqWeight β s Λ P_rest P_bdry).comp (hglueCfg_uO x y)).mul hB_cont).neg.aestronglyMeasurable
        (ae_of_all _ fun u_O t ht => by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          have hmem : (t, u_O) ∈ Set.Icc (s - 1) (s + 1) ×ˢ (Set.univ : Set (V_O → SUN N)) :=
            ⟨⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩, Set.mem_univ _⟩
          simpa only [hF_eq t u_O] using hMd (t, u_O) hmem)
        (integrable_const Md)
        (ae_of_all _ fun u_O t _ => by
          have hfun : (fun r => interpPlaqWeight β r Λ P_rest P_bdry (glueCfg u_O x y)) =
              fun r => Real.exp (-A_act u_O) * Real.exp (-r * B_act u_O) :=
            funext fun r => hF_eq r u_O
          rw [hfun, hF_eq t u_O]
          have h1 : HasDerivAt (fun r => -r * B_act u_O) (-B_act u_O) t := by
            simpa using (hasDerivAt_id t).neg.mul_const (B_act u_O)
          have h2 := h1.exp.const_mul (Real.exp (-A_act u_O))
          convert h2 using 1; ring)
      exact key.2
    have hlog := hZ_d.log (hZs_pos s x y).ne'
    rw [integral_neg] at hlog
    convert hlog using 1
    ring
  -- Bound `|log (Z_s 1 x y) - log (Z_s 1 x' y) - (log (Z_s 0 x y) - log (Z_s 0 x' y))|` via MVT.
  have hdiff_y : ∀ x x' y,
      |(Real.log (Z_s 1 x y) - Real.log (Z_s 1 x' y)) -
       (Real.log (Z_s 0 x y) - Real.log (Z_s 0 x' y))| ≤
        8 * β * (P_bdry.card : ℝ) * Real.exp (-m * (d : ℝ)) := by
    intro x x' y
    let g : ℝ → ℝ := fun t => Real.log (Z_s t x y) - Real.log (Z_s t x' y)
    let U_y : FiniteBoxConfig N Λ := glueCfg (fun _ => 1) (fun _ => 1) y
    have hcomb_eq : ∀ (u_O : V_O → SUN N) (z : V₁ → SUN N),
        glueCfg u_O z y = WilsonDobrushinGap4D.pasteBlock B U_y fun l =>
          if hA : l.1 ∈ A then u_O ⟨l.1, Finset.mem_inter.mpr ⟨hA, l.2⟩⟩
          else z ⟨l.1, Finset.mem_sdiff.mpr ⟨l.2, hA⟩⟩ := by
      intro u_O z; funext l
      rw [hglueCfg_eval]
      unfold WilsonDobrushinGap4D.pasteBlock
      by_cases hlB : l ∈ B
      · simp only [hlB, ↓reduceDIte]
        by_cases hlA : l ∈ A
        · have hlO : l ∈ O := Finset.mem_inter.mpr ⟨hlA, hlB⟩
          simp [hlA, hlO]
        · have hnotO : l ∉ O := fun h => hlA (Finset.mem_inter.mp h).1
          have h1 : l ∈ B \ A := Finset.mem_sdiff.mpr ⟨hlB, hlA⟩
          simp [hlA, hnotO, h1]
      · simp only [hlB, ↓reduceDIte, U_y]
        rw [hglueCfg_eval]
        have hnotO : l ∉ O := fun h => hlB (Finset.mem_inter.mp h).2
        have hnot1 : l ∉ B \ A := fun h => hlB (Finset.mem_sdiff.mp h).1
        simp [hnotO, hnot1]
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ g', HasDerivAt g g' t ∧ |g'| ≤ 8 * β * (P_bdry.card : ℝ) * Real.exp (-m * (d : ℝ)) := by
      intro t ht
      refine ⟨(-(Z_s t x y)⁻¹ * ∫ u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x y) *
            wilsonAction β P_bdry (extendBoxConfig (glueCfg u_O x y)) ∂μO) -
          (-(Z_s t x' y)⁻¹ * ∫ u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x' y) *
            wilsonAction β P_bdry (extendBoxConfig (glueCfg u_O x' y)) ∂μO),
        (hlogZs_deriv x y t).sub (hlogZs_deriv x' y t), ?_⟩
      -- Expand `wilsonAction β P_bdry = β * ∑ p ∈ P_bdry, s_p` and apply `interp_overlap_plaquette_diff_le`.
      have hexp_int : ∀ z : V₁ → SUN N,
          (Z_s t z y)⁻¹ * ∫ u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O z y) *
            wilsonAction β P_bdry (extendBoxConfig (glueCfg u_O z y)) ∂μO =
          β * ∑ p ∈ P_bdry, (Z_s t z y)⁻¹ * ∫ u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O z y) *
            wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O z y)) p ∂μO := by
        intro z
        have hpt : (fun u_O => interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O z y) *
              wilsonAction β P_bdry (extendBoxConfig (glueCfg u_O z y))) =
            fun u_O => β * ∑ p ∈ P_bdry, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O z y) *
              wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O z y)) p := by
          funext u_O; unfold wilsonAction; rw [mul_left_comm, Finset.mul_sum]
        have hint_p : ∀ p ∈ P_bdry, Integrable (fun u_O =>
            interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O z y) *
              wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O z y)) p) μO := fun p _ =>
          DobrushinUniqueness.integrable_of_cont
            (((continuous_interpPlaqWeight β t Λ P_rest P_bdry).comp (hglueCfg_uO z y)).mul
              ((continuous_wilsonPlaquetteDensity_box Λ p).comp (hglueCfg_uO z y)))
        rw [hpt, integral_const_mul, integral_finset_sum P_bdry hint_p]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      have hrew : (-(Z_s t x y)⁻¹ * ∫ u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x y) *
            wilsonAction β P_bdry (extendBoxConfig (glueCfg u_O x y)) ∂μO) -
          (-(Z_s t x' y)⁻¹ * ∫ u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x' y) *
            wilsonAction β P_bdry (extendBoxConfig (glueCfg u_O x' y)) ∂μO) =
          -(β * ∑ p ∈ P_bdry,
            ((Z_s t x y)⁻¹ * ∫ u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x y) *
                wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p ∂μO -
             (Z_s t x' y)⁻¹ * ∫ u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x' y) *
                wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x' y)) p ∂μO)) := by
        have h1 := hexp_int x; have h2 := hexp_int x'
        rw [Finset.sum_sub_distrib]
        linarith
      rw [hrew, abs_neg, abs_mul, abs_of_pos hβ]
      calc β * |∑ p ∈ P_bdry, _|
          ≤ β * ∑ p ∈ P_bdry,
              |(Z_s t x y)⁻¹ * ∫ u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x y) *
                  wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x y)) p ∂μO -
               (Z_s t x' y)⁻¹ * ∫ u_O, interpPlaqWeight β t Λ P_rest P_bdry (glueCfg u_O x' y) *
                  wilsonPlaquetteDensity (extendBoxConfig (glueCfg u_O x' y)) p ∂μO| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ.le
        _ ≤ β * ∑ _p ∈ P_bdry, (8 * Real.exp (-m * (d : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) hβ.le
            exact interp_overlap_plaquette_diff_le hN hβ hβ_dob Λ Q ν c₁ c₂ hc1 hc12 hc2
              ht.1 ht.2 R A B O rfl rfl rfl rfl P_O P_bdry P_rest rfl rfl rfl U_y
              (fun u_O z => glueCfg u_O z y) hcomb_eq x x' hp
        _ = 8 * β * (P_bdry.card : ℝ) * Real.exp (-m * (d : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
      fun t ht => (hg_deriv t ht).choose_spec.1.continuousAt.continuousWithinAt
    have hg_diff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g t) t := fun t ht => by
      obtain ⟨g', hd, _⟩ := hg_deriv t ⟨ht.1.le, ht.2.le⟩
      rwa [hd.deriv]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) zero_lt_one hg_cont hg_diff
    rw [sub_zero, div_one] at hc_eq
    obtain ⟨g', hd, hbd⟩ := hg_deriv c ⟨hc_mem.1.le, hc_mem.2.le⟩
    rw [← hc_eq, hd.deriv]
    exact hbd
  -- Cross-ratio bound `|log ((Z_O x y * Z_O x' y') / (Z_O x y' * Z_O x' y))| ≤ δ`.
  set δ : ℝ := 96 * β * ((Q.maxSideLen + 2 : ℝ) ^ 3) * Real.exp (-m * (d : ℝ))
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hδ_half : δ ≤ 1 / 2 := by
    have h2 : 2 * δ = ε := by dsimp only [δ, ε]; ring
    linarith
  have hcross_bounds : ∀ x x' y y',
      Real.exp (-δ) * (Z_O x y' * Z_O x' y) ≤ Z_O x y * Z_O x' y' ∧
      Z_O x y * Z_O x' y' ≤ Real.exp δ * (Z_O x y' * Z_O x' y) := by
    intro x x' y y'
    have hcard_r : (P_bdry.card : ℝ) ≤ 6 * ((Q.maxSideLen + 2 : ℝ) ^ 3) := by
      exact_mod_cast boundary_plaquettes_card_le Λ Q ν c₁ c₂ hc1 hc12 hc2
    have hlog_bd : |Real.log ((Z_O x y * Z_O x' y') / (Z_O x y' * Z_O x' y))| ≤ δ := by
      have hrew : Real.log ((Z_O x y * Z_O x' y') / (Z_O x y' * Z_O x' y)) =
          ((Real.log (Z_s 1 x y) - Real.log (Z_s 1 x' y)) -
            (Real.log (Z_s 0 x y) - Real.log (Z_s 0 x' y))) -
          ((Real.log (Z_s 1 x y') - Real.log (Z_s 1 x' y')) -
            (Real.log (Z_s 0 x y') - Real.log (Z_s 0 x' y'))) := by
        rw [Real.log_div (mul_pos (hZs_pos 1 x y) (hZs_pos 1 x' y')).ne'
              (mul_pos (hZs_pos 1 x y') (hZs_pos 1 x' y)).ne',
          Real.log_mul (hZs_pos 1 x y).ne' (hZs_pos 1 x' y').ne',
          Real.log_mul (hZs_pos 1 x y').ne' (hZs_pos 1 x' y).ne',
          hZs0_indep x y y', hZs0_indep x' y y']
        ring
      rw [hrew]
      calc |_ - _| ≤ |Real.log (Z_s 1 x y) - Real.log (Z_s 1 x' y) -
              (Real.log (Z_s 0 x y) - Real.log (Z_s 0 x' y))| +
            |Real.log (Z_s 1 x y') - Real.log (Z_s 1 x' y') -
              (Real.log (Z_s 0 x y') - Real.log (Z_s 0 x' y'))| := abs_sub _ _
        _ ≤ 8 * β * (P_bdry.card : ℝ) * Real.exp (-m * (d : ℝ)) +
            8 * β * (P_bdry.card : ℝ) * Real.exp (-m * (d : ℝ)) :=
            add_le_add (hdiff_y x x' y) (hdiff_y x x' y')
        _ = 16 * β * (P_bdry.card : ℝ) * Real.exp (-m * (d : ℝ)) := by ring
        _ ≤ 16 * β * (6 * ((Q.maxSideLen + 2 : ℝ) ^ 3)) * Real.exp (-m * (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_r (by positivity))
              (Real.exp_pos _).le
        _ = δ := by dsimp only [δ]; ring
    have hpos_num : 0 < Z_O x y * Z_O x' y' := mul_pos (hZs_pos 1 x y) (hZs_pos 1 x' y')
    have hpos_den : 0 < Z_O x y' * Z_O x' y := mul_pos (hZs_pos 1 x y') (hZs_pos 1 x' y)
    have habs := abs_le.mp hlog_bd
    have hlo := Real.exp_le_exp.mpr habs.1
    have hhi := Real.exp_le_exp.mpr habs.2
    rw [Real.exp_log (div_pos hpos_num hpos_den)] at hlo hhi
    exact ⟨(le_div_iff₀ hpos_den).mp hlo, (div_le_iff₀ hpos_den).mp hhi⟩
  -- Define marginal densities `p`, `p₁`, `p₂` on `V₁ × V₂` and verify the Radon–Nikodym bound `|p/(p₁ p₂) - 1| ≤ ε`.
  set Z_R : ℝ := WilsonDobrushinGap4D.blockWilsonZ β Λ R η
  have hZR_pos : 0 < Z_R := WilsonDobrushinGap4D.blockWilsonZ_pos β Λ R η
  let p : (V₁ → SUN N) × (V₂ → SUN N) → ℝ := fun z => Z_R⁻¹ * (W₁ z.1 * W₂ z.2 * Z_O z.1 z.2)
  let p₁ : (V₁ → SUN N) → ℝ := fun x => ∫ y, p (x, y) ∂μ2
  let p₂ : (V₂ → SUN N) → ℝ := fun y => ∫ x, p (x, y) ∂μ1
  have hW1_cont : Continuous W₁ := by
    have h1 : Continuous (fun x : V₁ → SUN N =>
        ((fun _ : V_O => (1 : SUN N)), (x, (fun _ : V₂ => (1 : SUN N))))) :=
      (continuous_const (y := (fun _ : V_O => (1 : SUN N)))).prodMk
        (continuous_id.prodMk (continuous_const (y := (fun _ : V₂ => (1 : SUN N)))))
    have h := (DobrushinUniqueness.continuous_plaqSetWeight β Λ P_1).comp (hglueCfg_cont.comp h1)
    exact h.congr fun _ => rfl
  have hW2_cont : Continuous W₂ := by
    have h2 : Continuous (fun y : V₂ → SUN N =>
        ((fun _ : V_O => (1 : SUN N)), ((fun _ : V₁ => (1 : SUN N)), y))) :=
      (continuous_const (y := (fun _ : V_O => (1 : SUN N)))).prodMk
        ((continuous_const (y := (fun _ : V₁ => (1 : SUN N)))).prodMk continuous_id)
    have h := (DobrushinUniqueness.continuous_plaqSetWeight β Λ P_2).comp (hglueCfg_cont.comp h2)
    exact h.congr fun _ => rfl
  have hZO_cont : Continuous (fun z : (V₁ → SUN N) × (V₂ → SUN N) => Z_O z.1 z.2) := by
    have hsw : Continuous (fun q : ((V₁ → SUN N) × (V₂ → SUN N)) × (V_O → SUN N) => (q.2, q.1)) :=
      continuous_swap
    have hF : Continuous (fun q : ((V₁ → SUN N) × (V₂ → SUN N)) × (V_O → SUN N) =>
        interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg q.2 q.1.1 q.1.2)) := by
      have h := ((continuous_interpPlaqWeight β 1 Λ P_rest P_bdry).comp hglueCfg_cont).comp hsw
      exact h.congr fun _ => rfl
    exact DobrushinUniqueness.continuous_integral_compact_param μO hF
  have hp_cont : Continuous p :=
    continuous_const.mul (((hW1_cont.comp continuous_fst).mul (hW2_cont.comp continuous_snd)).mul hZO_cont)
  have hp_pos : ∀ z, 0 < p z := fun z =>
    mul_pos (inv_pos.mpr hZR_pos) (mul_pos (mul_pos (DobrushinUniqueness.plaqSetWeight_pos _ _ _ _)
      (DobrushinUniqueness.plaqSetWeight_pos _ _ _ _)) (hZs_pos 1 z.1 z.2))
  have hp₁_cont : Continuous p₁ := DobrushinUniqueness.continuous_integral_compact_param μ2 hp_cont
  have hp₂_cont : Continuous p₂ :=
    DobrushinUniqueness.continuous_integral_compact_param μ1 (hp_cont.comp continuous_swap)
  have hp₁_pos : ∀ x, 0 < p₁ x := fun x => by
    have hc := hp_cont.comp ((continuous_const (y := x)).prodMk continuous_id)
    obtain ⟨y₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    have hle := integral_mono (integrable_const (μ := μ2) _) (DobrushinUniqueness.integrable_of_cont hc)
      (fun y => hmin (Set.mem_univ y))
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hp_pos (x, y₀)) hle
  have hp₂_pos : ∀ y, 0 < p₂ y := fun y => by
    have hc := hp_cont.comp (continuous_id.prodMk (continuous_const (y := y)))
    obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    have hle := integral_mono (integrable_const (μ := μ1) _) (DobrushinUniqueness.integrable_of_cont hc)
      (fun x => hmin (Set.mem_univ x))
    simp only [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hp_pos (x₀, y)) hle
  -- `∫ z, p z ∂(μ1.prod μ2) = 1`.
  have hp_int1 : ∫ z : (V₁ → SUN N) × (V₂ → SUN N), p z ∂(μ1.prod μ2) = 1 := by
    have hZR_eq : Z_R = ∫ z : (V₁ → SUN N) × (V₂ → SUN N), W₁ z.1 * W₂ z.2 * Z_O z.1 z.2 ∂(μ1.prod μ2) := by
      change ∫ u_R, WilsonDobrushinGap4D.blockWilsonWeight β Λ R η u_R ∂(blockHaarMeasure N Λ R) = _
      rw [← hmp_glue.integral_comp']
      simp_rw [heGlue_apply]
      have hint_w : Integrable (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) =>
          WilsonDobrushinGap4D.blockWilsonWeight β Λ R η (glueR z.1 z.2.1 z.2.2)) (μO.prod (μ1.prod μ2)) :=
        DobrushinUniqueness.integrable_of_cont
          ((WilsonDobrushinGap4D.continuous_blockWilsonWeight_snd β Λ R η).comp hglueR_cont)
      rw [integral_prod_symm _ hint_w]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp_rw [hweight_factor _ z.1 z.2]
      rw [integral_const_mul]
    dsimp only [p]
    rw [integral_const_mul, ← hZR_eq, inv_mul_cancel₀ hZR_pos.ne']
  -- Cross-ratio identity implies `exp(-δ) ≤ p(x, y) / (p₁ x * p₂ y) ≤ exp(δ)`, hence `|· - 1| ≤ ε`.
  have hratio : ∀ x y, |p (x, y) / (p₁ x * p₂ y) - 1| ≤ ε := by
    intro x y
    have hden_eq : p₁ x * p₂ y =
        ∫ z : (V₁ → SUN N) × (V₂ → SUN N),
          (Z_R⁻¹ * Z_R⁻¹) * (W₁ x * W₂ y * W₁ z.1 * W₂ z.2) * (Z_O x z.2 * Z_O z.1 y) ∂(μ1.prod μ2) := by
      have hmul : p₁ x * p₂ y = ∫ z : (V₁ → SUN N) × (V₂ → SUN N), p (z.1, y) * p (x, z.2) ∂(μ1.prod μ2) := by
        rw [MeasureTheory.integral_prod_mul (f := fun x' => p (x', y)) (g := fun y' => p (x, y'))]
        dsimp only [p₁, p₂]; ring
      rw [hmul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [p]; ring
    have hnum_eq : p (x, y) =
        ∫ z : (V₁ → SUN N) × (V₂ → SUN N),
          (Z_R⁻¹ * Z_R⁻¹) * (W₁ x * W₂ y * W₁ z.1 * W₂ z.2) * (Z_O x y * Z_O z.1 z.2) ∂(μ1.prod μ2) := by
      have h1 : p (x, y) = p (x, y) * ∫ z : (V₁ → SUN N) × (V₂ → SUN N), p z ∂(μ1.prod μ2) := by
        rw [hp_int1, mul_one]
      rw [h1, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [p]; ring
    have hW_pos : ∀ z : (V₁ → SUN N) × (V₂ → SUN N),
        0 ≤ (Z_R⁻¹ * Z_R⁻¹) * (W₁ x * W₂ y * W₁ z.1 * W₂ z.2) := fun z =>
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hZR_pos.le) (inv_nonneg.mpr hZR_pos.le))
        (mul_nonneg (mul_nonneg (mul_nonneg (DobrushinUniqueness.plaqSetWeight_pos _ _ _ _).le
          (DobrushinUniqueness.plaqSetWeight_pos _ _ _ _).le)
          (DobrushinUniqueness.plaqSetWeight_pos _ _ _ _).le)
          (DobrushinUniqueness.plaqSetWeight_pos _ _ _ _).le)
    have hnum_c : Continuous (fun z : (V₁ → SUN N) × (V₂ → SUN N) =>
        (Z_R⁻¹ * Z_R⁻¹) * (W₁ x * W₂ y * W₁ z.1 * W₂ z.2) * (Z_O x y * Z_O z.1 z.2)) :=
      ((continuous_const.mul (((continuous_const.mul (hW1_cont.comp continuous_fst)).mul
        (hW2_cont.comp continuous_snd)))).mul (continuous_const.mul hZO_cont))
    have hden_c : Continuous (fun z : (V₁ → SUN N) × (V₂ → SUN N) =>
        (Z_R⁻¹ * Z_R⁻¹) * (W₁ x * W₂ y * W₁ z.1 * W₂ z.2) * (Z_O x z.2 * Z_O z.1 y)) := by
      have h1 : Continuous (fun z : (V₁ → SUN N) × (V₂ → SUN N) => (x, z.2)) :=
        (continuous_const (y := x)).prodMk continuous_snd
      have h2 : Continuous (fun z : (V₁ → SUN N) × (V₂ → SUN N) => (z.1, y)) :=
        continuous_fst.prodMk (continuous_const (y := y))
      have hz1_raw := hZO_cont.comp h1
      have hz2_raw := hZO_cont.comp h2
      have hz1 : Continuous (fun z : (V₁ → SUN N) × (V₂ → SUN N) => Z_O x z.2) :=
        hz1_raw.congr fun _ => rfl
      have hz2 : Continuous (fun z : (V₁ → SUN N) × (V₂ → SUN N) => Z_O z.1 y) :=
        hz2_raw.congr fun _ => rfl
      exact ((continuous_const.mul (((continuous_const.mul (hW1_cont.comp continuous_fst)).mul
        (hW2_cont.comp continuous_snd)))).mul (hz1.mul hz2))
    have hlo_int : Real.exp (-δ) * (p₁ x * p₂ y) ≤ p (x, y) := by
      rw [hden_eq, hnum_eq, ← integral_const_mul]
      refine integral_mono (DobrushinUniqueness.integrable_of_cont (continuous_const.mul hden_c))
        (DobrushinUniqueness.integrable_of_cont hnum_c) fun z => ?_
      have hcr := (hcross_bounds x z.1 y z.2).1
      have hmul := mul_le_mul_of_nonneg_left hcr (hW_pos z)
      linarith
    have hhi_int : p (x, y) ≤ Real.exp δ * (p₁ x * p₂ y) := by
      rw [hden_eq, hnum_eq, ← integral_const_mul]
      refine integral_mono (DobrushinUniqueness.integrable_of_cont hnum_c)
        (DobrushinUniqueness.integrable_of_cont (continuous_const.mul hden_c)) fun z => ?_
      have hcr := (hcross_bounds x z.1 y z.2).2
      have hmul := mul_le_mul_of_nonneg_left hcr (hW_pos z)
      linarith
    have hden_pos : 0 < p₁ x * p₂ y := mul_pos (hp₁_pos x) (hp₂_pos y)
    have h2δ : 2 * δ = ε := by dsimp only [δ, ε]; ring
    rw [← h2δ]
    exact abs_sub_one_le_two_mul_of_exp_bounds hδ0 hδ_half
      ((le_div_iff₀ hden_pos).mpr hlo_int) ((div_le_iff₀ hden_pos).mpr hhi_int)
  -- Finally, push `SatisfiesBlockL1CovMixing` through the 3-way split and invoke `l1_cov_mixing_of_radon_nikodym_ratio`!
  intro u v hu_loc hv_loc hu_int hv_int hu_zero hv_zero
  let u₁ : (V₁ → SUN N) → ℝ := fun x => u (glueR (fun _ => 1) x (fun _ => 1))
  let v₂ : (V₂ → SUN N) → ℝ := fun y => v (glueR (fun _ => 1) (fun _ => 1) y)
  have hu_eq : ∀ u_O x y, u (glueR u_O x y) = u₁ x := fun u_O x y => by
    refine hu_loc _ _ fun l hl => ?_
    have hl_notA : l.1 ∉ A := fun hA => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hA⟩)
    have hl_notO : l.1 ∉ O := fun hO => hl_notA (Finset.mem_inter.mp hO).1
    have hl_1 : l.1 ∈ B \ A := hBA_eq.symm ▸ Finset.mem_sdiff.mpr ⟨l.2, hl_notA⟩
    have h1 := hglueCfg_eval u_O x y l.1
    have h2 := hglueCfg_eval (fun _ => 1) x (fun _ => 1) l.1
    dsimp only [glueCfg, WilsonDobrushinGap4D.pasteBlock] at h1 h2
    simp only [l.2, ↓reduceDIte, hl_notO, hl_1] at h1 h2
    exact h1.trans h2.symm
  have hv_eq : ∀ u_O x y, v (glueR u_O x y) = v₂ y := fun u_O x y => by
    refine hv_loc _ _ fun l hl => ?_
    have hl_notB : l.1 ∉ B := fun hB => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hB⟩)
    have hl_notO : l.1 ∉ O := fun hO => hl_notB (Finset.mem_inter.mp hO).2
    have hl_not1 : l.1 ∉ B \ A := fun h1 => hl_notB (Finset.mem_sdiff.mp h1).1
    have hl_2 : l.1 ∈ R \ B := Finset.mem_sdiff.mpr ⟨l.2, hl_notB⟩
    have h1 := hglueCfg_eval u_O x y l.1
    have h2 := hglueCfg_eval (fun _ => 1) (fun _ => 1) y l.1
    dsimp only [glueCfg, WilsonDobrushinGap4D.pasteBlock] at h1 h2
    simp only [l.2, ↓reduceDIte, hl_notO, hl_not1, hl_2] at h1 h2
    exact h1.trans h2.symm
  -- Helper converting `Integrable g (blockWilsonMeasure N β Λ R η)` to `Integrable (density * g) (blockHaarMeasure)`.
  have hint_dens : ∀ g : (V_R → SUN N) → ℝ, Integrable g (blockWilsonMeasure N β Λ R η) →
      Integrable (fun u_R => blockWilsonDensity N β Λ R η u_R * g u_R) (blockHaarMeasure N Λ R) := by
    intro g hg
    unfold blockWilsonMeasure at hg
    have hiff := (integrable_withDensity_iff_integrable_smul₀'
      (f := fun u_R => ENNReal.ofReal (blockWilsonDensity N β Λ R η u_R))
      (ENNReal.continuous_ofReal.comp (continuous_blockWilsonDensity N β Λ R η)).measurable.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hg
    refine hiff.congr (Eventually.of_forall fun u_R => ?_)
    simp [ENNReal.toReal_ofReal (blockWilsonDensity_nonneg N β Λ R η u_R)]
  -- Marginal integral identities for `u`, `v`, `|u|`, `|v|`.
  have hu_prod_int : Integrable (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) =>
      blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * u₁ z.2.1) (μO.prod (μ1.prod μ2)) := by
    have h1 := hmp_glue.integrable_comp_of_integrable (hint_dens u hu_int)
    refine h1.congr (Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_apply]; rw [heGlue_apply, hu_eq]
  have hv_prod_int : Integrable (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) =>
      blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * v₂ z.2.2) (μO.prod (μ1.prod μ2)) := by
    have h1 := hmp_glue.integrable_comp_of_integrable (hint_dens v hv_int)
    refine h1.congr (Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_apply]; rw [heGlue_apply, hv_eq]
  have hinner_u : ∀ z : (V₁ → SUN N) × (V₂ → SUN N),
      ∫ u_O, blockWilsonDensity N β Λ R η (glueR u_O z.1 z.2) * u₁ z.1 ∂μO = p z * u₁ z.1 := by
    intro z
    have hpt : (fun u_O => blockWilsonDensity N β Λ R η (glueR u_O z.1 z.2) * u₁ z.1) =
        fun u_O => (Z_R⁻¹ * (W₁ z.1 * W₂ z.2) * u₁ z.1) *
          interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg u_O z.1 z.2) := by
      funext u_O; unfold blockWilsonDensity; rw [hweight_factor]; ring
    rw [hpt, integral_const_mul]; dsimp only [p, Z_O, Z_s]; ring
  have hinner_v : ∀ z : (V₁ → SUN N) × (V₂ → SUN N),
      ∫ u_O, blockWilsonDensity N β Λ R η (glueR u_O z.1 z.2) * v₂ z.2 ∂μO = p z * v₂ z.2 := by
    intro z
    have hpt : (fun u_O => blockWilsonDensity N β Λ R η (glueR u_O z.1 z.2) * v₂ z.2) =
        fun u_O => (Z_R⁻¹ * (W₁ z.1 * W₂ z.2) * v₂ z.2) *
          interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg u_O z.1 z.2) := by
      funext u_O; unfold blockWilsonDensity; rw [hweight_factor]; ring
    rw [hpt, integral_const_mul]; dsimp only [p, Z_O, Z_s]; ring
  have hpu_int : Integrable (fun z : (V₁ → SUN N) × (V₂ → SUN N) => p z * u₁ z.1) (μ1.prod μ2) := by
    have h := hu_prod_int.integral_prod_right
    exact h.congr (Eventually.of_forall hinner_u)
  have hpv_int : Integrable (fun z : (V₁ → SUN N) × (V₂ → SUN N) => p z * v₂ z.2) (μ1.prod μ2) := by
    have h := hv_prod_int.integral_prod_right
    exact h.congr (Eventually.of_forall hinner_v)
  have hu₁_int : Integrable (fun x => p₁ x * u₁ x) μ1 := by
    have h := hpu_int.integral_prod_left
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp only [p₁]; rw [integral_mul_const]
  have hv₂_int : Integrable (fun y => p₂ y * v₂ y) μ2 := by
    have h := hpv_int.integral_prod_right
    refine h.congr (Eventually.of_forall fun y => ?_)
    dsimp only [p₂]; rw [integral_mul_const]
  have hu₁_zero : ∫ x, p₁ x * u₁ x ∂μ1 = 0 := by
    rw [← hu_zero, integral_blockWilsonMeasure_eq_density]
    symm
    rw [← hmp_glue.integral_comp']
    simp_rw [heGlue_apply]
    have hcongr : (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) =>
        blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * u (glueR z.1 z.2.1 z.2.2)) =
        fun z => blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * u₁ z.2.1 :=
      funext fun z => by rw [hu_eq]
    rw [hcongr, integral_prod_symm _ hu_prod_int]
    simp_rw [hinner_u]
    rw [integral_prod _ hpu_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [p₁]; rw [integral_mul_const]
  have hv₂_zero : ∫ y, p₂ y * v₂ y ∂μ2 = 0 := by
    rw [← hv_zero, integral_blockWilsonMeasure_eq_density]
    symm
    rw [← hmp_glue.integral_comp']
    simp_rw [heGlue_apply]
    have hcongr : (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) =>
        blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * v (glueR z.1 z.2.1 z.2.2)) =
        fun z => blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * v₂ z.2.2 :=
      funext fun z => by rw [hv_eq]
    rw [hcongr, integral_prod_symm _ hv_prod_int]
    simp_rw [hinner_v]
    rw [integral_prod_symm _ hpv_int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [p₂]; rw [integral_mul_const]
  have hu₁_abs_eq : ∫ x, |u x| ∂(blockWilsonMeasure N β Λ R η) = ∫ x, p₁ x * |u₁ x| ∂μ1 := by
    rw [integral_blockWilsonMeasure_eq_density, ← hmp_glue.integral_comp']
    simp_rw [heGlue_apply]
    have hcongr : (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) =>
        blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * |u (glueR z.1 z.2.1 z.2.2)|) =
        fun z => |blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * u₁ z.2.1| :=
      funext fun z => by rw [hu_eq, abs_mul, abs_of_pos (blockWilsonDensity_pos _ _ _ _ _ _)]
    rw [hcongr, integral_prod_symm _ hu_prod_int.abs]
    have hinner : ∀ z : (V₁ → SUN N) × (V₂ → SUN N),
        ∫ u_O, |blockWilsonDensity N β Λ R η (glueR u_O z.1 z.2) * u₁ z.1| ∂μO = p z * |u₁ z.1| := by
      intro z
      have hpt : (fun u_O => |blockWilsonDensity N β Λ R η (glueR u_O z.1 z.2) * u₁ z.1|) =
          fun u_O => (Z_R⁻¹ * (W₁ z.1 * W₂ z.2) * |u₁ z.1|) *
            interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg u_O z.1 z.2) := by
        funext u_O
        rw [abs_mul, abs_of_pos (blockWilsonDensity_pos _ _ _ _ _ _)]
        unfold blockWilsonDensity; rw [hweight_factor]; ring
      rw [hpt, integral_const_mul]; dsimp only [p, Z_O, Z_s]; ring
    simp_rw [hinner]
    have hp_abs_int : Integrable (fun z : (V₁ → SUN N) × (V₂ → SUN N) => p z * |u₁ z.1|) (μ1.prod μ2) := by
      refine hpu_int.abs.congr (Eventually.of_forall fun z => ?_)
      dsimp only; rw [abs_mul (p z), abs_of_pos (hp_pos z)]
    rw [integral_prod _ hp_abs_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [p₁]; rw [integral_mul_const]
  have hv₂_abs_eq : ∫ y, |v y| ∂(blockWilsonMeasure N β Λ R η) = ∫ y, p₂ y * |v₂ y| ∂μ2 := by
    rw [integral_blockWilsonMeasure_eq_density, ← hmp_glue.integral_comp']
    simp_rw [heGlue_apply]
    have hcongr : (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) =>
        blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * |v (glueR z.1 z.2.1 z.2.2)|) =
        fun z => |blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * v₂ z.2.2| :=
      funext fun z => by rw [hv_eq, abs_mul, abs_of_pos (blockWilsonDensity_pos _ _ _ _ _ _)]
    rw [hcongr, integral_prod_symm _ hv_prod_int.abs]
    have hinner : ∀ z : (V₁ → SUN N) × (V₂ → SUN N),
        ∫ u_O, |blockWilsonDensity N β Λ R η (glueR u_O z.1 z.2) * v₂ z.2| ∂μO = p z * |v₂ z.2| := by
      intro z
      have hpt : (fun u_O => |blockWilsonDensity N β Λ R η (glueR u_O z.1 z.2) * v₂ z.2|) =
          fun u_O => (Z_R⁻¹ * (W₁ z.1 * W₂ z.2) * |v₂ z.2|) *
            interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg u_O z.1 z.2) := by
        funext u_O
        rw [abs_mul, abs_of_pos (blockWilsonDensity_pos _ _ _ _ _ _)]
        unfold blockWilsonDensity; rw [hweight_factor]; ring
      rw [hpt, integral_const_mul]; dsimp only [p, Z_O, Z_s]; ring
    simp_rw [hinner]
    have hp_abs_int : Integrable (fun z : (V₁ → SUN N) × (V₂ → SUN N) => p z * |v₂ z.2|) (μ1.prod μ2) := by
      refine hpv_int.abs.congr (Eventually.of_forall fun z => ?_)
      dsimp only; rw [abs_mul (p z), abs_of_pos (hp_pos z)]
    rw [integral_prod_symm _ hp_abs_int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [p₂]; rw [integral_mul_const]
  -- Integrability of `p z * (u₁ z.1 * v₂ z.2)` via `p(x, y) ≤ (1 + ε) p₁(x) p₂(y)`.
  have hu₁_meas : AEStronglyMeasurable u₁ μ1 :=
    (hu₁_int.aestronglyMeasurable.mul
      (hp₁_cont.inv₀ fun x => (hp₁_pos x).ne').aestronglyMeasurable).congr
      (Eventually.of_forall fun x => by
        dsimp only [Pi.mul_apply, Pi.inv_apply]; rw [mul_comm (p₁ x), mul_assoc, mul_inv_cancel₀ (hp₁_pos x).ne', mul_one])
  have hv₂_meas : AEStronglyMeasurable v₂ μ2 :=
    (hv₂_int.aestronglyMeasurable.mul
      (hp₂_cont.inv₀ fun y => (hp₂_pos y).ne').aestronglyMeasurable).congr
      (Eventually.of_forall fun y => by
        dsimp only [Pi.mul_apply, Pi.inv_apply]; rw [mul_comm (p₂ y), mul_assoc, mul_inv_cancel₀ (hp₂_pos y).ne', mul_one])
  have huv_int : Integrable (fun z : (V₁ → SUN N) × (V₂ → SUN N) => p z * (u₁ z.1 * v₂ z.2)) (μ1.prod μ2) := by
    have hdom : Integrable (fun z : (V₁ → SUN N) × (V₂ → SUN N) =>
        (1 + ε) * ((p₁ z.1 * |u₁ z.1|) * (p₂ z.2 * |v₂ z.2|))) (μ1.prod μ2) := by
      have ha : Integrable (fun x => p₁ x * |u₁ x|) μ1 :=
        hu₁_int.abs.congr (Eventually.of_forall fun x => by dsimp only; rw [abs_mul (p₁ x), abs_of_pos (hp₁_pos x)])
      have hb : Integrable (fun y => p₂ y * |v₂ y|) μ2 :=
        hv₂_int.abs.congr (Eventually.of_forall fun y => by dsimp only; rw [abs_mul (p₂ y), abs_of_pos (hp₂_pos y)])
      exact (ha.mul_prod hb).const_mul (1 + ε)
    refine hdom.mono' (hp_cont.aestronglyMeasurable.mul
      ((hu₁_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (hv₂_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul (p z), abs_mul (u₁ z.1), abs_of_pos (hp_pos z)]
    have hle_p : p z ≤ (1 + ε) * (p₁ z.1 * p₂ z.2) := by
      have h1 := (abs_le.mp (hratio z.1 z.2)).2
      have hden : 0 < p₁ z.1 * p₂ z.2 := mul_pos (hp₁_pos z.1) (hp₂_pos z.2)
      have h2 : p z / (p₁ z.1 * p₂ z.2) ≤ 1 + ε := by linarith
      exact (div_le_iff₀ hden).mp h2
    calc p z * (|u₁ z.1| * |v₂ z.2|)
        ≤ ((1 + ε) * (p₁ z.1 * p₂ z.2)) * (|u₁ z.1| * |v₂ z.2|) :=
          mul_le_mul_of_nonneg_right hle_p (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (1 + ε) * ((p₁ z.1 * |u₁ z.1|) * (p₂ z.2 * |v₂ z.2|)) := by ring
  have huv_eq : ∫ x, u x * v x ∂(blockWilsonMeasure N β Λ R η) =
      ∫ z : (V₁ → SUN N) × (V₂ → SUN N), p z * (u₁ z.1 * v₂ z.2) ∂(μ1.prod μ2) := by
    rw [integral_blockWilsonMeasure_eq_density, ← hmp_glue.integral_comp']
    simp_rw [heGlue_apply]
    have hcongr : (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) =>
        blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) *
          (u (glueR z.1 z.2.1 z.2.2) * v (glueR z.1 z.2.1 z.2.2))) =
        fun z => blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * (u₁ z.2.1 * v₂ z.2.2) :=
      funext fun z => by rw [hu_eq, hv_eq]
    rw [hcongr]
    have hprod_int : Integrable (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) =>
        blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) * (u₁ z.2.1 * v₂ z.2.2))
        (μO.prod (μ1.prod μ2)) := by
      have hbound : ∃ C : ℝ, ∀ z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)),
          blockWilsonDensity N β Λ R η (glueR z.1 z.2.1 z.2.2) ≤ C * p z.2 := by
        obtain ⟨M_hi, hM_hi⟩ := DobrushinUniqueness.bounded_of_continuous_compact
          ((continuous_interpPlaqWeight β 1 Λ P_rest P_bdry).comp hglueCfg_cont)
        obtain ⟨z₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hZO_cont.continuousOn
        set m_lo := Z_O z₀.1 z₀.2
        have hm_lo_pos : 0 < m_lo := hZs_pos 1 z₀.1 z₀.2
        refine ⟨|M_hi| / m_lo + 1, fun z => ?_⟩
        unfold blockWilsonDensity
        rw [hweight_factor]
        dsimp only [p]
        have hWO_le : interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg z.1 z.2.1 z.2.2) ≤
            (|M_hi| / m_lo + 1) * Z_O z.2.1 z.2.2 := by
          have h1 : interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg z.1 z.2.1 z.2.2) ≤ |M_hi| :=
            (le_abs_self _).trans ((hM_hi z).trans (le_abs_self _))
          have h2 : m_lo ≤ Z_O z.2.1 z.2.2 := hmin (Set.mem_univ z.2)
          have h3 : |M_hi| ≤ (|M_hi| / m_lo) * Z_O z.2.1 z.2.2 := by
            calc |M_hi| = (|M_hi| / m_lo) * m_lo := by field_simp [hm_lo_pos.ne']
              _ ≤ (|M_hi| / m_lo) * Z_O z.2.1 z.2.2 :=
                  mul_le_mul_of_nonneg_left h2 (div_nonneg (abs_nonneg _) hm_lo_pos.le)
          nlinarith [hZs_pos 1 z.2.1 z.2.2]
        have hW_nn : 0 ≤ Z_R⁻¹ * (W₁ z.2.1 * W₂ z.2.2) :=
          mul_nonneg (inv_nonneg.mpr hZR_pos.le)
            (mul_nonneg (DobrushinUniqueness.plaqSetWeight_pos _ _ _ _).le
              (DobrushinUniqueness.plaqSetWeight_pos _ _ _ _).le)
        calc Z_R⁻¹ * (W₁ z.2.1 * W₂ z.2.2 * interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg z.1 z.2.1 z.2.2))
            = (Z_R⁻¹ * (W₁ z.2.1 * W₂ z.2.2)) *
                interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg z.1 z.2.1 z.2.2) := by ring
          _ ≤ (Z_R⁻¹ * (W₁ z.2.1 * W₂ z.2.2)) * ((|M_hi| / m_lo + 1) * Z_O z.2.1 z.2.2) :=
              mul_le_mul_of_nonneg_left hWO_le hW_nn
          _ = (|M_hi| / m_lo + 1) * (Z_R⁻¹ * (W₁ z.2.1 * W₂ z.2.2 * Z_O z.2.1 z.2.2)) := by ring
      obtain ⟨C, hC⟩ := hbound
      have hdom : Integrable (fun z : (V_O → SUN N) × ((V₁ → SUN N) × (V₂ → SUN N)) =>
          (1 : ℝ) * (C * |p z.2 * (u₁ z.2.1 * v₂ z.2.2)|)) (μO.prod (μ1.prod μ2)) :=
        (integrable_const (1 : ℝ)).mul_prod (huv_int.abs.const_mul C)
      refine hdom.mono'
        ((((continuous_blockWilsonDensity N β Λ R η).comp hglueR_cont).aestronglyMeasurable).mul
          (((hu₁_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
            (hv₂_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd))
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, one_mul, abs_mul (blockWilsonDensity N β Λ R η _),
        abs_of_pos (blockWilsonDensity_pos _ _ _ _ _ _),
        abs_mul (p z.2), abs_of_pos (hp_pos z.2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg _)
    rw [integral_prod_symm _ hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hpt : (fun u_O => blockWilsonDensity N β Λ R η (glueR u_O z.1 z.2) * (u₁ z.1 * v₂ z.2)) =
        fun u_O => (Z_R⁻¹ * (W₁ z.1 * W₂ z.2) * (u₁ z.1 * v₂ z.2)) *
          interpPlaqWeight β 1 Λ P_rest P_bdry (glueCfg u_O z.1 z.2) := by
      funext u_O; unfold blockWilsonDensity; rw [hweight_factor]; ring
    dsimp only; rw [hpt, integral_const_mul]; dsimp only [p, Z_O, Z_s]; ring
  rw [huv_eq, hu₁_abs_eq, hv₂_abs_eq]
  exact l1_cov_mixing_of_radon_nikodym_ratio μ1 μ2 p hp_cont hp_pos p₁ hp₁_cont hp₁_pos
    (fun _ => rfl) p₂ hp₂_cont hp₂_pos (fun _ => rfl) (by dsimp only [ε]; positivity)
    hratio u₁ v₂ hu₁_int hv₂_int hu₁_zero hv₂_zero huv_int

/-! ## 6. Unconditional Strong-Coupling Global LSI & Infinite-Volume `ℤ⁴` Cylinder LSI -/

/-- Local Gell-Mann directional derivative of a `ℤ⁴` gauge observable along link `l`. -/
def localDeriv (N : ℕ) (l : Link) (a : ChatterjeeRecursion.GellMannIndex N)
    (F : GaugeConfig N → ℝ) (U : GaugeConfig N) : ℝ :=
  deriv (fun t : ℝ => F (Function.update U l
    (LatticeSchwingerDyson.expSU (ChatterjeeRecursion.gellMann N a)
      (ChatterjeeRecursion.gellMann_isInsuN N a) t * U l))) 0

/-- Local carré du champ `Γ_S(F)(U) = ∑_{l ∈ S} ∑_a (D_{l,a} F(U))²` on `GaugeConfig N`. -/
def localGamma (N : ℕ) (S : Finset Link) (F : GaugeConfig N → ℝ) (U : GaugeConfig N) : ℝ :=
  ∑ l ∈ S, ∑ a : ChatterjeeRecursion.GellMannIndex N, (localDeriv N l a F U) ^ 2

/-- Finite-support `C¹` local cylinder observable on `ℤ⁴` gauge configurations. -/
def IsLocalC1 (N : ℕ) (S : Finset Link) (F : GaugeConfig N → ℝ) : Prop :=
  (∀ U V : GaugeConfig N, (∀ l ∈ S, U l = V l) → F U = F V) ∧
  ∀ Λ : SymmetricBox, S ⊆ Λ.boxLinks →
    SUNHaarPoincareTensor.IsBoxC1 N Λ (fun U => F (extendBoxConfig U))

/-- Every finite link set `S : Finset Link` is contained in `cubeBox R` for a sufficiently large `R`. -/
lemma exists_cubeBox_containing (S : Finset Link) :
    ∃ R : ℕ, ∀ k : ℕ, R ≤ k → S ⊆ (DobrushinUniqueness.cubeBox k).boxLinks := by
  let rad : Link → ℕ := fun l =>
    max (max ((l.site 0).natAbs + 1) ((l.site 1).natAbs + 1))
        (max ((l.site 2).natAbs + 1) ((l.site 3).natAbs + 1))
  refine ⟨S.sup rad, fun k hk l hl => ?_⟩
  have hle : rad l ≤ S.sup rad := Finset.le_sup (f := rad) hl
  rw [DobrushinUniqueness.mem_boxLinks_iff, DobrushinUniqueness.mem_boxSites_iff,
    DobrushinUniqueness.mem_boxSites_iff]
  constructor <;> intro ν
  · have hcoord : (l.site ν).natAbs + 1 ≤ rad l := by
      dsimp only [rad]; fin_cases ν <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    dsimp only [DobrushinUniqueness.boxBound, DobrushinUniqueness.cubeBox]
    split_ifs <;> omega
  · have hcoord : (l.site ν).natAbs + 1 ≤ rad l := by
      dsimp only [rad]; fin_cases ν <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    have hu : 0 ≤ unitStep l.dir ν ∧ unitStep l.dir ν ≤ 1 := by unfold unitStep; split_ifs <;> omega
    dsimp only [DobrushinUniqueness.boxBound, DobrushinUniqueness.cubeBox, shiftSite]
    split_ifs <;> omega

/-- Continuity and global boundedness of a local observable on ALL `SymmetricBox`es from continuity
    on one box `Λ₀` containing its support `S`. -/
private lemma local_cont_and_bdd {N : ℕ} {S : Finset Link} {G : GaugeConfig N → ℝ}
    (hG_loc : ∀ U V : GaugeConfig N, (∀ l ∈ S, U l = V l) → G U = G V)
    {Λ₀ : SymmetricBox} (hS : S ⊆ Λ₀.boxLinks)
    (hG_cont₀ : Continuous (fun U : FiniteBoxConfig N Λ₀ => G (extendBoxConfig U))) :
    (∀ Λ : SymmetricBox, Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U))) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ U : GaugeConfig N, |G U| ≤ M := by
  constructor
  · intro Λ
    let transfer : FiniteBoxConfig N Λ → FiniteBoxConfig N Λ₀ := fun U l => extendBoxConfig U l.1
    have htr_cont : Continuous transfer := continuous_pi fun l => by
      dsimp only [transfer, extendBoxConfig]
      by_cases h : l.1 ∈ Λ.boxLinks
      · simp only [h, ↓reduceDIte]; exact continuous_apply (⟨l.1, h⟩ : Λ.boxLinks)
      · simp only [h, ↓reduceDIte]; exact continuous_const
    have hfun : (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)) =
        fun U => G (extendBoxConfig (transfer U)) := by
      funext U
      refine hG_loc _ _ fun l hlS => ?_
      have hl0 : l ∈ Λ₀.boxLinks := hS hlS
      simp [transfer, extendBoxConfig, hl0]
    rw [hfun]
    exact hG_cont₀.comp htr_cont
  · obtain ⟨M, hM⟩ := DobrushinUniqueness.bounded_of_continuous_compact hG_cont₀
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM (fun _ => 1))
    refine ⟨M, hM_nn, fun U => ?_⟩
    let U₀ : FiniteBoxConfig N Λ₀ := fun l => U l.1
    have heq : G U = G (extendBoxConfig U₀) := hG_loc U _ fun l hlS => by
      simp [U₀, extendBoxConfig, hS hlS]
    rw [heq]
    exact hM U₀

/-- When `S ⊆ Λ.boxLinks` and `F` is supported on `S`, `boxGamma` on `Λ` equals `localGamma N S F`. -/
lemma boxGamma_eq_localGamma {N : ℕ} {Λ : SymmetricBox} {S : Finset Link} (hS : S ⊆ Λ.boxLinks)
    {F : GaugeConfig N → ℝ} (hF_loc : ∀ U V, (∀ l ∈ S, U l = V l) → F U = F V)
    (U : FiniteBoxConfig N Λ) :
    SUNHaarPoincareTensor.boxGamma N Λ (fun V => F (extendBoxConfig V)) U =
      localGamma N S F (extendBoxConfig U) := by
  have hder_in : ∀ (l : Λ.boxLinks) (a : ChatterjeeRecursion.GellMannIndex N),
      SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => F (extendBoxConfig V)) U =
        localDeriv N l.1 a F (extendBoxConfig U) := by
    intro l a
    unfold SUNHaarPoincareTensor.boxDeriv SUNHaarPoincareTensor.prodDeriv localDeriv
    congr 1; funext t
    dsimp only
    apply congrArg F
    funext k
    unfold extendBoxConfig
    by_cases hk : k = l.1
    · subst hk; simp [l.2]
    · by_cases hkb : k ∈ Λ.boxLinks
      · have hne : (⟨k, hkb⟩ : Λ.boxLinks) ≠ l := fun h => hk (congrArg Subtype.val h)
        simp [hk, hkb, hne]
      · simp [hk, hkb]
  have hder_out : ∀ (l : Λ.boxLinks) (a : ChatterjeeRecursion.GellMannIndex N), l.1 ∉ S →
      SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => F (extendBoxConfig V)) U = 0 := by
    intro l a hnot
    unfold SUNHaarPoincareTensor.boxDeriv SUNHaarPoincareTensor.prodDeriv
    have hconst : (fun t : ℝ => F (extendBoxConfig (Function.update U l
        (LatticeSchwingerDyson.expSU (ChatterjeeRecursion.gellMann N a)
          (ChatterjeeRecursion.gellMann_isInsuN N a) t * U l)))) = fun _ => F (extendBoxConfig U) := by
      funext t
      refine hF_loc _ _ fun k hkS => ?_
      have hkb : k ∈ Λ.boxLinks := hS hkS
      have hne : (⟨k, hkb⟩ : Λ.boxLinks) ≠ l := fun h => hnot (congrArg Subtype.val h ▸ hkS)
      simp [extendBoxConfig, hkb, hne]
    rw [hconst, deriv_const]
  unfold SUNHaarPoincareTensor.boxGamma SUNHaarPoincareTensor.prodGamma localGamma
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Λ.boxLinks => l.1 ∈ S)]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : Λ.boxLinks => l.1 ∉ S),
      ∑ a : ChatterjeeRecursion.GellMannIndex N,
        (SUNHaarPoincareTensor.prodDeriv l a (fun V => F (extendBoxConfig V)) U) ^ 2 = 0 :=
    Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun a _ => by
      change (SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => F (extendBoxConfig V)) U) ^ 2 = 0
      rw [hder_out l a (Finset.mem_filter.mp hl).2, zero_pow two_ne_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun l _ => l.1)
    (fun l hl => (Finset.mem_filter.mp hl).2)
    (fun l₁ _ l₂ _ h => Subtype.ext h)
    (fun l hlS => ⟨⟨l, hS hlS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlS⟩, rfl⟩)
    (fun l _ => Finset.sum_congr rfl fun a _ => by
      change (SUNHaarPoincareTensor.boxDeriv N Λ l a (fun V => F (extendBoxConfig V)) U) ^ 2 = _
      rw [hder_in l a])

/-- **Infinite-Volume (`ℤ⁴`) Global Log-Sobolev Inequality on Local Cylinder Observables**:
    from volume-uniform finite-box LSI (`SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) ρ_unif`)
    across the Dobrushin regime `18 * Real.tanh β < 1`, every finite-support `IsLocalC1 N S F`
    observable has unique infinite-volume Gibbs expectations `E_inf(F²)`, `E_inf(F² log(F²))`,
    and `E_inf(Γ_S(F))` obeying the exact infinite-volume `ℤ⁴` Log-Sobolev Inequality! -/
theorem infinite_volume_lsi_of_uniform_box_lsi {N : ℕ} (hN : 2 ≤ N)
    {β ρ_unif : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1) (hρ : 0 < ρ_unif)
    (hLSI : ∀ Λ : SymmetricBox,
      SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) ρ_unif)
    (S : Finset Link) (F : GaugeConfig N → ℝ) (hF : IsLocalC1 N S F) :
    ∃ (E_sq E_ent E_gam : ℝ),
      Filter.Tendsto
        (fun k => ∫ U, (F (extendBoxConfig U)) ^ 2
          ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k)))
        Filter.atTop (nhds E_sq) ∧
      Filter.Tendsto
        (fun k => ∫ U, (F (extendBoxConfig U)) ^ 2 * Real.log ((F (extendBoxConfig U)) ^ 2)
          ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k)))
        Filter.atTop (nhds E_ent) ∧
      Filter.Tendsto
        (fun k => ∫ U, localGamma N S F (extendBoxConfig U)
          ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k)))
        Filter.atTop (nhds E_gam) ∧
      E_ent - E_sq * Real.log E_sq ≤ (2 / ρ_unif) * E_gam := by
  obtain ⟨R₀, hR₀⟩ := exists_cubeBox_containing S
  let Λ₀ := DobrushinUniqueness.cubeBox R₀
  have hS₀ : S ⊆ Λ₀.boxLinks := hR₀ R₀ le_rfl
  have hC1₀ := hF.2 Λ₀ hS₀
  -- Locality, continuity, and global boundedness of `F²`, `F² log(F²)`, and `localGamma N S F`.
  let G_sq : GaugeConfig N → ℝ := fun U => (F U) ^ 2
  let G_ent : GaugeConfig N → ℝ := fun U => (F U) ^ 2 * Real.log ((F U) ^ 2)
  let G_gam : GaugeConfig N → ℝ := fun U => localGamma N S F U
  have hGsq_loc : ∀ U V, (∀ l ∈ S, U l = V l) → G_sq U = G_sq V := fun U V h => by
    dsimp only [G_sq]; rw [hF.1 U V h]
  have hGent_loc : ∀ U V, (∀ l ∈ S, U l = V l) → G_ent U = G_ent V := fun U V h => by
    dsimp only [G_ent]; rw [hF.1 U V h]
  have hGgam_loc : ∀ U V, (∀ l ∈ S, U l = V l) → G_gam U = G_gam V := fun U V h => by
    dsimp only [G_gam, localGamma]
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    unfold localDeriv
    congr 1; funext t
    refine hF.1 _ _ fun k hk => ?_
    by_cases hkl : k = l
    · subst hkl; simp [h k hk]
    · simp [hkl, h k hk]
  have hGgam_cont₀ : Continuous (fun U : FiniteBoxConfig N Λ₀ => G_gam (extendBoxConfig U)) := by
    have heq : (fun U : FiniteBoxConfig N Λ₀ => G_gam (extendBoxConfig U)) =
        SUNHaarPoincareTensor.boxGamma N Λ₀ (fun U => F (extendBoxConfig U)) :=
      funext fun U => (boxGamma_eq_localGamma hS₀ hF.1 U).symm
    rw [heq]
    exact continuous_finset_sum Finset.univ fun l _ =>
      continuous_finset_sum Finset.univ fun a _ => (hC1₀.2 l a).1.pow 2
  obtain ⟨hGsq_cont, M_sq, hMsq_nn, hGsq_bdd⟩ := local_cont_and_bdd hGsq_loc hS₀ (hC1₀.1.pow 2)
  obtain ⟨hGent_cont, M_ent, hMent_nn, hGent_bdd⟩ :=
    local_cont_and_bdd hGent_loc hS₀ (Real.continuous_mul_log.comp (hC1₀.1.pow 2))
  obtain ⟨hGgam_cont, M_gam, hMgam_nn, hGgam_bdd⟩ := local_cont_and_bdd hGgam_loc hS₀ hGgam_cont₀
  -- Extract infinite-volume limits along `cubeBox k` from `DobrushinUniqueness.dobrushin_infinite_volume_gibbs_limit_4D`.
  have hlim_of : ∀ (G : GaugeConfig N → ℝ) (M : ℝ), 0 ≤ M → (∀ U, |G U| ≤ M) →
      (∀ U V, (∀ l ∈ S, U l = V l) → G U = G V) →
      (∀ Λ : SymmetricBox, Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U))) →
      ∃ E_inf : ℝ, Filter.Tendsto
        (fun k => ∫ U, G (extendBoxConfig U)
          ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k)))
        Filter.atTop (nhds E_inf) := by
    intro G M hM hGbdd hGloc hGcont
    obtain ⟨E_c, hE_c⟩ := DobrushinUniqueness.dobrushin_infinite_volume_gibbs_limit_4D
      hN hβ hβ_dob S G M hM hGbdd hGloc hGcont
    refine ⟨E_c.re, ?_⟩
    set m := Real.log (1 / (18 * Real.tanh β))
    have htanh_pos : 0 < Real.tanh β := DobrushinUniqueness.tanh_pos_of_pos hβ
    have hm_pos : 0 < m := Real.log_pos (by rw [one_lt_div (by linarith)]; exact hβ_dob)
    have hbound : ∀ k : ℕ, R₀ ≤ k →
        |(∫ U, G (extendBoxConfig U)
            ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k))) - E_c.re| ≤
          2 * (S.card : ℝ) * M * Real.exp (-m * ((k - R₀ : ℕ) : ℝ)) := by
      intro k hk
      have hD : ∀ l ∈ S, ∀ ν : Fin 4,
          let Lν : ℤ := if ν = 0 then (DobrushinUniqueness.cubeBox k).Lt else (DobrushinUniqueness.cubeBox k).Ls;
          -Lν + ((k - R₀ : ℕ) : ℤ) ≤ l.site ν ∧ l.site ν + unitStep l.dir ν ≤ Lν - ((k - R₀ : ℕ) : ℤ) := by
        intro l hl ν
        have hl0 := (DobrushinUniqueness.mem_boxLinks_iff Λ₀ l).mp (hS₀ hl)
        have h1 := (DobrushinUniqueness.mem_boxSites_iff Λ₀ l.site).mp hl0.1 ν
        have h2 := (DobrushinUniqueness.mem_boxSites_iff Λ₀ (shiftSite l.site l.dir)).mp hl0.2 ν
        dsimp only [Λ₀, DobrushinUniqueness.boxBound, DobrushinUniqueness.cubeBox, shiftSite] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> omega
      have hspec := hE_c (DobrushinUniqueness.cubeBox k) (k - R₀) hD
      have hre_eq : ∫ U, G (extendBoxConfig U)
          ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k)) =
          (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (DobrushinUniqueness.cubeBox k)
            (fun U => (G U : ℂ))).re := by
        rw [DobrushinUniqueness.boxWilsonExpectation_ofReal, Complex.ofReal_re,
          ZegarlinskiDobrushinLSI.integral_boxWilsonMeasure_eq]
        rfl
      rw [hre_eq]
      have hle_norm : |(boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (DobrushinUniqueness.cubeBox k)
            (fun U => (G U : ℂ))).re - E_c.re| ≤
          ‖boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (DobrushinUniqueness.cubeBox k)
            (fun U => (G U : ℂ)) - E_c‖ := by
        have h := Complex.abs_re_le_norm
          (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (DobrushinUniqueness.cubeBox k)
            (fun U => (G U : ℂ)) - E_c)
        rwa [Complex.sub_re] at h
      exact hle_norm.trans hspec
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hexp_lim : Filter.Tendsto
        (fun k : ℕ => 2 * (S.card : ℝ) * M * Real.exp (-m * ((k - R₀ : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun k : ℕ => ((k - R₀ : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        obtain ⟨K, hK⟩ := exists_nat_gt b
        refine ⟨K + R₀, fun k hk => ?_⟩
        have : (K : ℝ) ≤ ((k - R₀ : ℕ) : ℝ) := by exact_mod_cast (show K ≤ k - R₀ by omega)
        linarith
      have h1 : Filter.Tendsto (fun k : ℕ => -m * ((k - R₀ : ℕ) : ℝ)) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hm_pos) hsub
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * (S.card : ℝ) * M)
    rw [Metric.tendsto_atTop] at hexp_lim
    obtain ⟨N₁, hN₁⟩ := hexp_lim ε hε
    refine ⟨max R₀ N₁, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hsm := hN₁ k ((le_max_right R₀ N₁).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsm
    exact lt_of_le_of_lt (hbound k ((le_max_left R₀ N₁).trans hk)) hsm
  obtain ⟨E_sq, hlim_sq⟩ := hlim_of G_sq M_sq hMsq_nn hGsq_bdd hGsq_loc hGsq_cont
  obtain ⟨E_ent, hlim_ent⟩ := hlim_of G_ent M_ent hMent_nn hGent_bdd hGent_loc hGent_cont
  obtain ⟨E_gam, hlim_gam⟩ := hlim_of G_gam M_gam hMgam_nn hGgam_bdd hGgam_loc hGgam_cont
  refine ⟨E_sq, E_ent, E_gam, hlim_sq, hlim_ent, hlim_gam, ?_⟩
  have hlim_lhs : Filter.Tendsto
      (fun k => SUNHaarPoincareTensor.boxEntropy N (DobrushinUniqueness.cubeBox k)
        (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k))
        (fun U => (F (extendBoxConfig U)) ^ 2))
      Filter.atTop (nhds (E_ent - E_sq * Real.log E_sq)) := by
    unfold SUNHaarPoincareTensor.boxEntropy
    exact hlim_ent.sub (Real.continuous_mul_log.continuousAt.tendsto.comp hlim_sq)
  have hlim_rhs : Filter.Tendsto
      (fun k => (2 / ρ_unif) * ∫ U, localGamma N S F (extendBoxConfig U)
        ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k)))
      Filter.atTop (nhds ((2 / ρ_unif) * E_gam)) :=
    hlim_gam.const_mul (2 / ρ_unif)
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop R₀] with k hk
  have hSk : S ⊆ (DobrushinUniqueness.cubeBox k).boxLinks := hR₀ k hk
  have hbox := hLSI (DobrushinUniqueness.cubeBox k) (fun U => F (extendBoxConfig U)) (hF.2 _ hSk)
  refine hbox.trans_eq ?_
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun U => boxGamma_eq_localGamma hSk hF.1 U)

/-! ## 7. Canonical Gap Statement (`YM-W817`) & Master Proof -/

/-- **Gap `YM-W817` (`Stmt_CesiMultiscaleBlockQuasiFactorizationLSI`)**:
    Complete formalization of **Cesi's (2001) multiscale conditional-entropy quasi-factorization
    theorem** on 4D hypercube blocks for `SU(N)` Wilson lattice gauge theory:
    1. **Sharp Pinsker Inequality & General Cesi Two-Set Conditional-Entropy Quasi-Factorization**
       under `L¹ × L¹` covariance mixing with constant `0 ≤ ε < 1 / 2`.
    2. **Disjoint-Overlap `s`-Cut Averaging** for 4D Wilson conditional block LSI.
    3. **General Multiscale Block Quasi-Factorization & Volume-Uniform Global LSI Lift (ANY `β ≥ 0`)**:
       under `SatisfiesWilsonDSSlabMixing N β C_mix m`, there exists a volume-independent base scale
       `L₀ ≥ 1` such that across ALL finite 4D boxes `Λ : SymmetricBox`, relative entropy
       quasi-factorizes over base-scale `≤ L₀`-blocks (weighted with link multiplicity `≤ exp 52`
       and unweighted with factor `exp 52`), lifting uniform base-scale block LSI(`ρ₀`) to
       volume-uniform global LSI `ρ₀ * exp(-52)` (and from `SatisfiesSingleLinkLSI N ρ₁` via
       base-scale Holley–Stroock to volume-uniform global LSI, Poincaré spectral gap, and Herbst
       concentration on all `Λ`).
    4. **Unconditional 4D Dobrushin-to-Radon–Nikodym Slab-Mixing Bridge (`0 < β < arctanh(1/18)`)**:
       for all `N ≥ 2` and `0 < β` with `18 * Real.tanh β < 1`, proves
       `SatisfiesWilsonDSSlabMixing N β (192 * β) (Real.log (1 / (18 * Real.tanh β)))`
       unconditionally via `s`-interpolation and greedy weighted oscillation contraction.
    5. **Unconditional Strong-Coupling Quasi-Factorization, Volume-Uniform Global LSI &
       Infinite-Volume `ℤ⁴` Cylinder LSI (`0 < β < arctanh(1/18)`)**:
       combines (3) and (4) to yield unconditional Cesi relative-entropy quasi-factorization on
       every `Λ : SymmetricBox`, volume-uniform global LSI on all `Λ`, and the exact infinite-volume
       `ℤ⁴` global Log-Sobolev Inequality on every finite-support `IsLocalC1` cylinder observable! -/
def Stmt_CesiMultiscaleBlockQuasiFactorizationLSI : Prop :=
  -- (1) Sharp Pinsker Inequality & General Cesi Two-Set Quasi-Factorization of Entropy
  (∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (h : X → ℝ),
    (∀ x, 0 ≤ h x) → Integrable h μ →
    Integrable (fun x => h x * Real.log (h x)) μ →
    ∫ x, h x ∂μ = 1 →
    (∫ x, |h x - 1| ∂μ) ^ 2 ≤ 2 * ∫ x, h x * Real.log (h x) ∂μ) ∧
  (∀ {V S : Type} [Fintype V] [DecidableEq V]
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [MeasurableSpace (V → S)] [BorelSpace (V → S)]
    (μ : Measure (V → S)) [IsProbabilityMeasure μ]
    (A B : Finset V) (EA EB : ((V → S) → ℝ) → ((V → S) → ℝ)) (ε : ℝ),
    0 ≤ ε → ε < 1 / 2 →
    SatisfiesL1CovMixing μ A B ε →
    (∀ f : (V → S) → ℝ, Continuous f →
      Continuous (EA f) ∧ Continuous (EB f) ∧
      ((∀ x, 0 < f x) → (∀ x, 0 < EA f x) ∧ (∀ x, 0 < EB f x)) ∧
      (∀ x y, (∀ i ∉ A, x i = y i) → EA f x = EA f y) ∧
      (∀ x y, (∀ i ∉ B, x i = y i) → EB f x = EB f y) ∧
      (∫ x, EA f x ∂μ = ∫ x, f x ∂μ) ∧ (∫ x, EB f x ∂μ = ∫ x, f x ∂μ) ∧
      (∀ u, Continuous u → (∀ x y, (∀ i ∉ A, x i = y i) → u x = u y) →
        ∫ x, EA f x * u x ∂μ = ∫ x, f x * u x ∂μ) ∧
      (∀ v, Continuous v → (∀ x y, (∀ i ∉ B, x i = y i) → v x = v y) →
        ∫ x, EB f x * v x ∂μ = ∫ x, f x * v x ∂μ)) →
    ∀ f : (V → S) → ℝ, Continuous f → (∀ x, 0 < f x) →
      relEntropy μ f ≤
        ((1 - ε) / (1 - 2 * ε)) *
          ((relEntropy μ f - relEntropy μ (EA f)) + (relEntropy μ f - relEntropy μ (EB f)))) ∧
  -- (2) Disjoint-Overlap s-Cut Averaging for 4D Wilson Block LSI
  (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (R : Finset Λ.boxLinks) (s : ℕ), 1 ≤ s →
    ∀ (A B : Fin s → Finset Λ.boxLinks),
      (∀ r : Fin s, A r ∪ B r = R) →
      (∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (A r₁ ∩ B r₁) (A r₂ ∩ B r₂)) →
      ∀ (ε ρ_sub : ℝ), 0 ≤ ε → ε < 1 / 2 → 0 < ρ_sub →
        (∀ (η : FiniteBoxConfig N Λ) (r : Fin s),
          SatisfiesBlockL1CovMixing N β Λ R η (A r) (B r) ε) →
        (∀ r : Fin s, SatisfiesBlockWilsonLSI N β Λ (A r) ρ_sub) →
        (∀ r : Fin s, SatisfiesBlockWilsonLSI N β Λ (B r) ρ_sub) →
        SatisfiesBlockWilsonLSI N β Λ R
          (((1 - 2 * ε) / ((1 - ε) * (1 + 1 / (s : ℝ)))) * ρ_sub)) ∧
  -- (3) General Cesi Multiscale Block Quasi-Factorization & Volume-Uniform Global LSI Lift (ANY β ≥ 0)
  (∀ (N : ℕ), 1 ≤ N → ∀ (β C_mix m : ℝ), 0 ≤ β →
    SatisfiesWilsonDSSlabMixing N β C_mix m →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      (∀ Λ : SymmetricBox,
        ∃ (ℬ : Finset (Finset Λ.boxLinks)) (w : Finset Λ.boxLinks → ℝ),
          (∀ B ∈ ℬ, ∃ Q' : Rect4D, Q'.maxSideLen ≤ L₀ ∧ B = rectLinks Λ Q') ∧
          (∀ B ∈ ℬ, 0 ≤ w B) ∧
          (∀ l : Λ.boxLinks, ∑ B ∈ ℬ.filter (fun B => l ∈ B), w B ≤ Real.exp 52) ∧
          (∀ f : FiniteBoxConfig N Λ → ℝ, Continuous f → (∀ U, 0 < f U) →
            SUNHaarPoincareTensor.boxEntropy N Λ (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) f ≤
              ∑ B ∈ ℬ, w B * ∫ U, blockWilsonEntropy N β Λ B f U
                ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) ∧
            SUNHaarPoincareTensor.boxEntropy N Λ (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) f ≤
              Real.exp 52 * ∑ B ∈ ℬ, ∫ U, blockWilsonEntropy N β Λ B f U
                ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ))) ∧
      (∀ ρ₀ : ℝ, 0 < ρ₀ →
        (∀ (Λ : SymmetricBox) (Q' : Rect4D), Q'.maxSideLen ≤ L₀ →
          SatisfiesBlockWilsonLSI N β Λ (rectLinks Λ Q') ρ₀) →
        ∀ Λ : SymmetricBox,
          SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ
            (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) (ρ₀ * Real.exp (-52))) ∧
      (∀ ρ₁ : ℝ, 0 < ρ₁ → ZegarlinskiDobrushinLSI.SatisfiesSingleLinkLSI N ρ₁ →
        ∀ Λ : SymmetricBox,
          SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ
            (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ)
            (ρ₁ * Real.exp (-48 * β * ((L₀ + 1 : ℝ) ^ 4)) * Real.exp (-52)))) ∧
  -- (4) Unconditional 4D Dobrushin-to-Radon-Nikodym Slab-Mixing Bridge (0 < β < arctanh(1/18))
  (∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ), 0 < β → 18 * Real.tanh β < 1 →
    SatisfiesWilsonDSSlabMixing N β (192 * β) (Real.log (1 / (18 * Real.tanh β)))) ∧
  -- (5) End-to-End Unconditional Strong-Coupling Quasi-Factorization + Global & Infinite-Volume ℤ⁴ LSI
  (∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ), 0 < β → 18 * Real.tanh β < 1 →
    (∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ Λ : SymmetricBox,
        ∃ (ℬ : Finset (Finset Λ.boxLinks)) (w : Finset Λ.boxLinks → ℝ),
          (∀ B ∈ ℬ, ∃ Q' : Rect4D, Q'.maxSideLen ≤ L₀ ∧ B = rectLinks Λ Q') ∧
          (∀ B ∈ ℬ, 0 ≤ w B) ∧
          (∀ l : Λ.boxLinks, ∑ B ∈ ℬ.filter (fun B => l ∈ B), w B ≤ Real.exp 52) ∧
          (∀ f : FiniteBoxConfig N Λ → ℝ, Continuous f → (∀ U, 0 < f U) →
            SUNHaarPoincareTensor.boxEntropy N Λ (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) f ≤
              Real.exp 52 * ∑ B ∈ ℬ, ∫ U, blockWilsonEntropy N β Λ B f U
                ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ))) ∧
    (∀ ρ₁ : ℝ, 0 < ρ₁ → ZegarlinskiDobrushinLSI.SatisfiesSingleLinkLSI N ρ₁ →
      ∃ ρ_unif : ℝ, 0 < ρ_unif ∧
        (∀ Λ : SymmetricBox,
          SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ
            (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) ρ_unif) ∧
        (∀ (S : Finset Link) (F : GaugeConfig N → ℝ), IsLocalC1 N S F →
          ∃ (E_sq E_ent E_gam : ℝ),
            Filter.Tendsto
              (fun k => ∫ U, (F (extendBoxConfig U)) ^ 2
                ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k)))
              Filter.atTop (nhds E_sq) ∧
            Filter.Tendsto
              (fun k => ∫ U, (F (extendBoxConfig U)) ^ 2 * Real.log ((F (extendBoxConfig U)) ^ 2)
                ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k)))
              Filter.atTop (nhds E_ent) ∧
            Filter.Tendsto
              (fun k => ∫ U, localGamma N S F (extendBoxConfig U)
                ∂(ZegarlinskiDobrushinLSI.boxWilsonMeasure N β (DobrushinUniqueness.cubeBox k)))
              Filter.atTop (nhds E_gam) ∧
            E_ent - E_sq * Real.log E_sq ≤ (2 / ρ_unif) * E_gam)))

/-- Master proof of **Gap `YM-W817` (`Stmt_CesiMultiscaleBlockQuasiFactorizationLSI`)**. -/
theorem cesi_multiscale_block_quasi_factorization_lsi :
    Stmt_CesiMultiscaleBlockQuasiFactorizationLSI := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ μ _ h h1 h2 h3 h4
    exact sharp_pinsker μ h h1 h2 h3 h4
  · intro V S _ _ _ _ _ _ _ μ _ A B EA EB ε hε0 hε1 hmix hE f hf hfpos
    exact cesi_two_set_quasi_factorization μ A B EA EB ε hε0 hε1 hmix hE f hf hfpos
  · intro N β Λ R s hs A B hcov hdisj ε ρ_sub hε0 hε1 hρ hmix hA hB
    exact blockWilson_cut_averaging_lsi N β Λ R s hs A B hcov hdisj hε0 hε1 hρ hmix hA hB
  · intro N hN β C_mix m hβ hmix
    exact cesi_ds_lifts_to_volume_uniform_lsi hN hβ hmix
  · intro N hN β hβ hdob
    exact wilson_dobrushin_slab_mixing hN hβ hdob
  · intro N hN β hβ hdob
    have hmix := wilson_dobrushin_slab_mixing hN hβ hdob
    obtain ⟨L₀, hL₀, hqf, _, hsingle⟩ := cesi_ds_lifts_to_volume_uniform_lsi (by omega : 1 ≤ N) hβ.le hmix
    refine ⟨⟨L₀, hL₀, fun Λ => ?_⟩, fun ρ₁ hρ₁ h1 => ?_⟩
    · obtain ⟨ℬ, w, hB, hw, hmult, hEnt⟩ := hqf Λ
      exact ⟨ℬ, w, hB, hw, hmult, fun f hf hfpos => (hEnt f hf hfpos).2⟩
    · set ρ_unif := ρ₁ * Real.exp (-48 * β * ((L₀ + 1 : ℝ) ^ 4)) * Real.exp (-52)
      have hρ_pos : 0 < ρ_unif := mul_pos (mul_pos hρ₁ (Real.exp_pos _)) (Real.exp_pos _)
      have hbox_lsi : ∀ Λ : SymmetricBox,
          SUNHaarPoincareTensor.SatisfiesBoxLSI N Λ
            (ZegarlinskiDobrushinLSI.boxWilsonMeasure N β Λ) ρ_unif := hsingle ρ₁ hρ₁ h1
      exact ⟨ρ_unif, hρ_pos, hbox_lsi, fun S F hF =>
        infinite_volume_lsi_of_uniform_box_lsi hN hβ hdob hρ_pos hbox_lsi S F hF⟩

end YangMillsMassGap.Research.CesiMultiscaleQuasiFactorization
