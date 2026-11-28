import YangMillsMassGap.Defs
import YangMillsMassGap.Research.EffectiveMass
import YangMillsMassGap.Research.SpectralMeasureOS
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.WeingartenSUN
import YangMillsMassGap.Research.AbelianObstruction
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.LatticeAnimals
import YangMillsMassGap.Research.PolymerCluster
import YangMillsMassGap.Research.StrongCouplingGap
import YangMillsMassGap.Research.MultiLinkLoopEq
import YangMillsMassGap.Research.DobrushinUniqueness
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# OS Susceptibility & Moment Mass-Gap Criteria, Overlapping-Block Dobrushin–Shlosman
# Decay, and Haar-`L²` Dobrushin Sharpening for 4D `SU(N)` Lattice Yang–Mills

This research module proves `Stmt_OSSusceptibilityAndBlockDobrushin` (`YM-W529`),
establishing three foundational theorems:

1. **Exact OS Susceptibility & Moment Mass-Gap Criteria**:
   - Sharp equivalence between uniform discrete temporal susceptibility
     `∑_{n < K} S₂ᶜ(φ, n s) ≤ M S₂ᶜ(φ, 0)` and `HasMassGap Q ((1 / s) log (M / (M - 1)))`
     for every `Q : QuantumTheory.{0}`, `s > 0`, `M > 1`.
   - Sharp equivalence for rising-factorial temporal moments
     `∑_{n < K} C(n + p, p) S₂ᶜ(φ, n s) ≤ M S₂ᶜ(φ, 0)` with exact gap
     `-(1 / s) log (1 - M ^ (-1 / (p + 1)))`.
   - Single-observable spectral localization near `λ = 1` and geometric moment growth
     implying exact exponential decay for finite Borel measures on `[0, 1]`.
   - Explicit non-trivial gapless `QuantumTheoryV2` on `ℓ²(ℕ)` where a dense subspace
     has all polynomial moments finite yet `∀ Δ, ¬ HasMassGap`.

2. **Overlapping-Block Dobrushin–Shlosman Constructive Criterion**:
   - Volume-uniform exponential covariance decay on any finite index set `E` and compact
     state space `S` under an overlapping block family `ℱ` with block heat-bath conditional
     expectations `P B` and contraction parameter `α * exp (m * R) < 1`.

3. **Haar-`L²` Dobrushin Sharpening for 4D `SU(N)` Wilson Lattice Gauge Theory**:
   - Using `WeingartenSUN`, `AbelianObstruction.sun_holo_second_moment_zero`, and Jensen
     (`Z_t ≥ 1`), sharpens the single-link Dobrushin matrix to `(1 / 2) c_N β exp (3 β)`
     (`c_2 = 1`, `c_N = √2 / N` for `N ≥ 3`), proving uniform exponential decay of
     4D spatial plaquette covariances for all `9 * c_N * β * exp (3 * β) < 1`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory
  YangMillsMassGap.Research.EffectiveMass
  YangMillsMassGap.Research.SpectralMeasureOS
  YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.WeingartenSUN
  YangMillsMassGap.Research.AbelianObstruction
  YangMillsMassGap.Research.CharacterExpansion
  YangMillsMassGap.Research.LatticeAnimals
  YangMillsMassGap.Research.PolymerCluster
  YangMillsMassGap.Research.StrongCouplingGap
  YangMillsMassGap.Research.MultiLinkLoopEq
  YangMillsMassGap.Research.DobrushinUniqueness

namespace YangMillsMassGap.Research.SusceptibilityDobrushin

/-! ## Canonical Coordinate Oscillation Seminorm & Main Statement -/

/-- Single-coordinate oscillation seminorm on `C(E → S, ℝ)`:
    `coordOsc j g = sup_{η, u} |g η - g (update η j u)|`. -/
def coordOsc {E S : Type*} [DecidableEq E] [TopologicalSpace S] (j : E) (g : C(E → S, ℝ)) : ℝ :=
  oscAt j (fun η => g η)

/-- **Gap `YM-W529`**: Combined OS Susceptibility & Moment Mass-Gap Criterion,
    Overlapping-Block Dobrushin–Shlosman Exponential Decay, and 4D `SU(N)`
    Haar-`L²` Dobrushin Sharpening. -/
def Stmt_OSSusceptibilityAndBlockDobrushin : Prop :=
  -- Part 1(a): Exact sharp uniform discrete temporal susceptibility <-> HasMassGap
  (∀ (Q : QuantumTheory.{0}) (s M : ℝ), 0 < s → 1 < M →
    (HasMassGap Q ((1 / s) * Real.log (M / (M - 1))) ↔
      ∀ (φ : Q.H) (K : ℕ),
        ∑ n ∈ Finset.range K, connectedTwoPoint Q φ ((n : ℝ) * s) ≤
          M * connectedTwoPoint Q φ 0)) ∧
  -- Part 1(b): Exact sharp uniform p-th rising-factorial moment <-> HasMassGap
  (∀ (Q : QuantumTheory.{0}) (p : ℕ) (s M : ℝ), 0 < s → 1 < M →
    (HasMassGap Q (-(1 / s) * Real.log (1 - M ^ (-(1 : ℝ) / ((p : ℝ) + 1)))) ↔
      ∀ (φ : Q.H) (K : ℕ),
        ∑ n ∈ Finset.range K,
          (Nat.choose (n + p) p : ℝ) * connectedTwoPoint Q φ ((n : ℝ) * s) ≤
          M * connectedTwoPoint Q φ 0)) ∧
  -- Part 1(c): Single-observable spectral localization near λ = 1 & geometric moment growth
  (∀ (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasure ν],
    ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
    let S : ℕ → ℝ := fun n => ∫ lam, lam ^ n ∂ν
    (∀ (p : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * S n) →
      (ν (Set.Icc (1 - ε) 1)).toReal ≤
        ε ^ (p + 1) * (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * S n) ∧
      ν {(1 : ℝ)} = 0) ∧
    (∀ (C R : ℝ), 0 ≤ C → 1 ≤ R →
      (∀ p : ℕ, Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * S n) ∧
        (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * S n) ≤ C * R ^ (p + 1)) →
      ν (Set.Ioc (1 - 1 / R) 1) = 0 ∧ ∀ n : ℕ, S n ≤ (1 - 1 / R) ^ n * S 0)) ∧
  -- Part 1(d): Sharp non-uniform gapless counterexample on ℓ²(ℕ)
  (∃ Q : QuantumTheoryV2,
    NonTrivialTheory Q.toQuantumTheory ∧
    (∀ Δ : ℝ, ¬ HasMassGap Q.toQuantumTheory Δ) ∧
    ∃ D : Set Q.H, Dense D ∧
      ∀ φ ∈ D, ∀ p : ℕ,
        Summable (fun n : ℕ => ((n : ℝ) ^ p) * connectedTwoPoint Q.toQuantumTheory φ (n : ℝ))) ∧
  -- Part 2: Overlapping-Block Dobrushin–Shlosman Constructive Criterion
  (∀ (E S : Type) [Fintype E] [DecidableEq E]
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [MeasurableSpace (E → S)] [BorelSpace (E → S)]
    (μ : MeasureTheory.Measure (E → S)) [MeasureTheory.IsProbabilityMeasure μ]
    (dist : E → E → ℝ),
    (∀ x y, 0 ≤ dist x y) →
    (∀ x, dist x x = 0) →
    (∀ x y, dist x y = dist y x) →
    (∀ x y z, dist x z ≤ dist x y + dist y z) →
    ∀ (ℱ : Finset (Finset E)), ℱ.Nonempty →
      ∀ (P : Finset E → C(E → S, ℝ) → C(E → S, ℝ))
        (K : Finset E → E → E → ℝ) (Nmin Nmax : ℕ) (R DB α : ℝ),
        1 ≤ Nmin → 0 ≤ R → 0 ≤ DB → 0 ≤ α → α < 1 →
        (∀ l : E, Nmin ≤ (ℱ.filter (fun B => l ∈ B)).card ∧
                  (ℱ.filter (fun B => l ∈ B)).card ≤ Nmax) →
        (∀ B ∈ ℱ, ∀ f g : C(E → S, ℝ),
          (∫ η, P B g η ∂μ = ∫ η, g η ∂μ) ∧
          (∫ η, P B f η * (g η - P B g η) ∂μ = 0) ∧
          (∀ η, |g η - P B g η| ≤ ∑ l ∈ B, coordOsc l g)) →
        (∀ B ∈ ℱ, ∀ l j, 0 ≤ K B l j ∧ (0 < K B l j → dist l j ≤ R)) →
        (∀ B ∈ ℱ, ∀ l ∈ B, ∀ l' ∈ B, dist l l' ≤ DB) →
        (∀ B ∈ ℱ, ∀ g : C(E → S, ℝ), ∀ j : E,
          (j ∈ B → coordOsc j (P B g) = 0) ∧
          (j ∉ B → coordOsc j (P B g) ≤ coordOsc j g + ∑ l ∈ B, K B l j * coordOsc l g)) →
        (∀ l : E,
          (∑ B ∈ ℱ.filter (fun B => l ∈ B), ∑ j : E, K B l j) ≤
            α * ((ℱ.filter (fun B => l ∈ B)).card : ℝ)) →
        ∀ (m : ℝ), 0 < m → α * Real.exp (m * R) < 1 →
          ∀ (F G : C(E → S, ℝ)) (suppF suppG : Finset E) (D : ℝ),
            (∀ l ∉ suppF, coordOsc l F = 0) →
            (∀ l ∉ suppG, coordOsc l G = 0) →
            (∀ l ∈ suppF, ∀ l' ∈ suppG, D ≤ dist l l') →
            |∫ η, F η * G η ∂μ - (∫ η, F η ∂μ) * (∫ η, G η ∂μ)| ≤
              ((Nmax : ℝ) / ((Nmin : ℝ) * (1 - α * Real.exp (m * R)))) *
                (∑ l : E, coordOsc l F) * (∑ l : E, coordOsc l G) *
                Real.exp (m * DB) * Real.exp (-m * D)) ∧
  -- Part 3: Haar-L² Dobrushin Sharpening for 4D SU(N) Wilson lattice gauge theory
  (∀ (N : ℕ), 2 ≤ N →
    let cN : ℝ := if N = 2 then 1 else Real.sqrt 2 / (N : ℝ)
    ∀ (β : ℝ), 0 < β → 9 * cN * β * Real.exp (3 * β) < 1 →
      let m : ℝ := Real.log (1 / (9 * cN * β * Real.exp (3 * β)))
      0 < m ∧
      ∀ (Λ : SymmetricBox) (p : Plaquette) (n : ℕ),
        p.dir1 ≠ 0 → p.dir2 ≠ 0 →
        p ∈ Λ.boxPlaquettes → timeShiftPlaquette n p ∈ Λ.boxPlaquettes →
        ‖boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
            (fun U => Matrix.trace (plaquetteHolonomy U p).1)
            (fun U => Matrix.trace (plaquetteHolonomy (timeShiftConfig n U) p).1)‖ ≤
          4 * (N : ℝ) ^ 2 * Real.exp (-m * (n : ℝ)))

/-! ## Section 1: Elementary Series, Rising-Factorial Sums & OS Susceptibility Criteria -/

/-- For `0 ≤ r < 1` and every `p : ℕ`, `n ↦ (n : ℝ) ^ p * r ^ n` is summable. -/
lemma summable_pow_mul_geometric {p : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) ^ p * r ^ n) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · set c : ℝ := -Real.log r
    have hc : 0 < c := by
      have : Real.log r < 0 := Real.log_neg hr_pos hr1
      linarith
    set d : ℝ := c / ((p : ℝ) + 1)
    have hd : 0 < d := div_pos hc (by positivity)
    set q : ℝ := Real.exp (-d)
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hdom : Summable (fun n : ℕ => (1 / d) ^ p * q ^ n) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
    have hdn : 0 ≤ d * (n : ℝ) := mul_nonneg hd.le (Nat.cast_nonneg n)
    have hle1 : d * (n : ℝ) ≤ Real.exp (d * (n : ℝ)) := by
      linarith [Real.add_one_le_exp (d * (n : ℝ))]
    have hpow : (d * (n : ℝ)) ^ p ≤ Real.exp ((p : ℝ) * d * (n : ℝ)) := by
      calc (d * (n : ℝ)) ^ p
          ≤ (Real.exp (d * (n : ℝ))) ^ p := pow_le_pow_left₀ hdn hle1 p
        _ = Real.exp ((p : ℝ) * (d * (n : ℝ))) := (Real.exp_nat_mul _ p).symm
        _ = Real.exp ((p : ℝ) * d * (n : ℝ)) := by ring_nf
    have hrn : r ^ n = Real.exp (-c * (n : ℝ)) := by
      have hr_eq : r = Real.exp (-c) := by simp [c, Real.exp_log hr_pos]
      conv_lhs => rw [hr_eq]
      rw [← Real.exp_nat_mul]
      ring_nf
    have hqn : q ^ n = Real.exp (-d * (n : ℝ)) := by
      simp only [q, ← Real.exp_nat_mul]
      ring_nf
    have hmul : (d * (n : ℝ)) ^ p * r ^ n ≤ q ^ n := by
      rw [hrn, hqn]
      calc (d * (n : ℝ)) ^ p * Real.exp (-c * (n : ℝ))
          ≤ Real.exp ((p : ℝ) * d * (n : ℝ)) * Real.exp (-c * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = Real.exp (((p : ℝ) * d - c) * (n : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ = Real.exp (-d * (n : ℝ)) := by
            congr 1
            have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
            have hcd : (p : ℝ) * d - c = -d := by
              dsimp only [d]; field_simp [hp1]; ring
            rw [hcd]
    have hdp_pos : 0 < d ^ p := pow_pos hd p
    calc (n : ℝ) ^ p * r ^ n
        = (1 / d) ^ p * ((d * (n : ℝ)) ^ p * r ^ n) := by
          rw [mul_pow, one_div, inv_pow]
          field_simp [hdp_pos.ne']
      _ ≤ (1 / d) ^ p * q ^ n := mul_le_mul_of_nonneg_left hmul (by positivity)

/-- For `0 ≤ r < 1` and `p : ℕ`, `(n : ℝ) ^ p * r ^ n → 0` as `n → ∞`. -/
lemma tendsto_pow_mul_geometric_zero {p : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ p * r ^ n) Filter.atTop (nhds 0) :=
  (summable_pow_mul_geometric hr0 hr1).tendsto_atTop_zero

/-- Elementary binomial upper bound: `Nat.choose (K + p) (p + 1) ≤ (K + p) ^ (p + 1)`. -/
lemma choose_add_le_pow (K p : ℕ) :
    (Nat.choose (K + p) (p + 1) : ℝ) ≤ ((K + p : ℕ) : ℝ) ^ (p + 1) := by
  have hnat : Nat.choose (K + p) (p + 1) ≤ (K + p) ^ (p + 1) := by
    calc Nat.choose (K + p) (p + 1)
        ≤ Nat.descFactorial (K + p) (p + 1) := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          exact Nat.div_le_self _ _
      _ ≤ (K + p) ^ (p + 1) := Nat.descFactorial_le_pow (K + p) (p + 1)
  exact_mod_cast hnat

/-- Tail vanishing of `C(K + p, p + 1) * r ^ K → 0` for `0 ≤ r < 1`. -/
lemma tendsto_choose_mul_pow_zero (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun K : ℕ => (Nat.choose (K + p) (p + 1) : ℝ) * r ^ K)
      Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun K : ℕ => ((K + p : ℕ) : ℝ) ^ (p + 1) * r ^ (K + p))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_mul_geometric_zero (p := p + 1) hr0 hr1).comp (Filter.tendsto_add_atTop_nat p)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hK0 : K ≠ 0 := by omega
    simp [zero_pow hK0]
  · have hrp_pos : 0 < r ^ p := pow_pos hr_pos p
    have hdom : Filter.Tendsto (fun K : ℕ => ((r ^ p)⁻¹) * (((K + p : ℕ) : ℝ) ^ (p + 1) * r ^ (K + p)))
        Filter.atTop (nhds 0) := by
      simpa using hshift.const_mul (r ^ p)⁻¹
    refine squeeze_zero (fun K => by positivity) (fun K => ?_) hdom
    have h1 := choose_add_le_pow K p
    have h2 : (Nat.choose (K + p) (p + 1) : ℝ) * r ^ K ≤ ((K + p : ℕ) : ℝ) ^ (p + 1) * r ^ K :=
      mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 K)
    calc (Nat.choose (K + p) (p + 1) : ℝ) * r ^ K
        ≤ ((K + p : ℕ) : ℝ) ^ (p + 1) * r ^ K := h2
      _ = (r ^ p)⁻¹ * (((K + p : ℕ) : ℝ) ^ (p + 1) * r ^ (K + p)) := by
          rw [pow_add r K p]
          field_simp [hrp_pos.ne']

/-- Exact finite-sum telescoping identity for rising-factorial binomial geometric sums:
    `(1 - r) * ∑_{n < K} C(n + p + 1, p + 1) r^n = ∑_{n < K} C(n + p, p) r^n - C(K + p, p + 1) r^K`. -/
lemma rising_binomial_sum_step (p K : ℕ) (r : ℝ) :
    (1 - r) * (∑ n ∈ Finset.range K, (Nat.choose (n + (p + 1)) (p + 1) : ℝ) * r ^ n) =
      (∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * r ^ n) -
        (Nat.choose (K + p) (p + 1) : ℝ) * r ^ K := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    have hpascal : (Nat.choose (K + 1 + p) (p + 1) : ℝ) =
        (Nat.choose (K + p) p : ℝ) + (Nat.choose (K + p) (p + 1) : ℝ) := by
      have hnat : Nat.choose (K + p + 1) (p + 1) =
          Nat.choose (K + p) p + Nat.choose (K + p) (p + 1) :=
        Nat.choose_succ_succ (K + p) p
      have hidx : K + 1 + p = K + p + 1 := by omega
      rw [hidx, hnat]
      push_cast
      ring
    have hidx2 : K + (p + 1) = K + 1 + p := by omega
    rw [hidx2, hpascal, pow_succ]
    ring

/-- Finite prefix sum upper bound:
    for `0 ≤ r < 1`, `∑_{n < K} C(n + p, p) r^n ≤ (1 - r)⁻¹ ^ (p + 1)`. -/
lemma rising_binomial_sum_le (p K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * r ^ n ≤ (1 - r)⁻¹ ^ (p + 1) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  induction p with
  | zero =>
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    have hsum : ∑ n ∈ Finset.range K, r ^ n = (1 - r ^ K) / (1 - r) := by
      have h := geom_sum_eq hr1.ne K
      rw [h]
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      have hne' : 1 - r ≠ 0 := h1r.ne'
      field_simp [hne, hne']
      ring
    rw [hsum, div_eq_mul_inv]
    have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
    nlinarith [inv_pos.mpr h1r]
  | succ p ih =>
    have hstep := rising_binomial_sum_step p K r
    have htail : 0 ≤ (Nat.choose (K + p) (p + 1) : ℝ) * r ^ K := by positivity
    have hmul : (1 - r) * ∑ n ∈ Finset.range K, (Nat.choose (n + (p + 1)) (p + 1) : ℝ) * r ^ n ≤
        (1 - r)⁻¹ ^ (p + 1) := by
      linarith [ih]
    have hdiv : ∑ n ∈ Finset.range K, (Nat.choose (n + (p + 1)) (p + 1) : ℝ) * r ^ n ≤
        (1 - r)⁻¹ * (1 - r)⁻¹ ^ (p + 1) := by
      have h := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1r.le)
      rwa [← mul_assoc, inv_mul_cancel₀ h1r.ne', one_mul] at h
    simpa [pow_succ'] using hdiv

/-- Exact limit of rising-factorial binomial geometric prefix sums:
    `∑_{n < K} C(n + p, p) r^n → (1 - r)⁻¹ ^ (p + 1)` as `K → ∞` for `0 ≤ r < 1`. -/
lemma tendsto_rising_binomial_sum (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto
      (fun K : ℕ => ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * r ^ n)
      Filter.atTop (nhds ((1 - r)⁻¹ ^ (p + 1))) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  induction p with
  | zero =>
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    exact (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat
  | succ p ih =>
    have heq : (fun K : ℕ => ∑ n ∈ Finset.range K, (Nat.choose (n + (p + 1)) (p + 1) : ℝ) * r ^ n) =
        fun K : ℕ => (1 - r)⁻¹ *
          ((∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * r ^ n) -
            (Nat.choose (K + p) (p + 1) : ℝ) * r ^ K) := by
      funext K
      have hstep := rising_binomial_sum_step p K r
      rw [← hstep, ← mul_assoc, inv_mul_cancel₀ h1r.ne', one_mul]
    rw [heq]
    have hsub := ih.sub (tendsto_choose_mul_pow_zero p hr0 hr1)
    have hmul := hsub.const_mul (1 - r)⁻¹
    simpa [sub_zero, pow_succ'] using hmul

/-- Elementary algebraic Jensen inequality for OS connected two-point functions:
    `S₂ᶜ(φ, s) * S₂ᶜ(φ, n s) ≤ S₂ᶜ(φ, 0) * S₂ᶜ(φ, (n + 1) s)` for `s ≥ 0`. -/
lemma connectedTwoPoint_algebraic_jensen (Q : QuantumTheory.{0}) (φ : Q.H)
    {s : ℝ} (hs : 0 ≤ s) :
    ∀ n : ℕ,
      connectedTwoPoint Q φ s * connectedTwoPoint Q φ ((n : ℝ) * s) ≤
        connectedTwoPoint Q φ 0 * connectedTwoPoint Q φ (((n + 1 : ℕ) : ℝ) * s) := by
  intro n
  induction n with
  | zero =>
    simp [mul_comm]
  | succ n ih =>
    set c : ℕ → ℝ := fun k => connectedTwoPoint Q φ ((k : ℝ) * s)
    have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun k =>
      connectedTwoPoint_nonneg Q φ (mul_nonneg (Nat.cast_nonneg k) hs)
    have hc_anti : ∀ k : ℕ, c (k + 1) ≤ c k := fun k =>
      connectedTwoPoint_antitone Q φ (mul_nonneg (Nat.cast_nonneg k) hs) (by push_cast; nlinarith)
    have hc_sq : (c (n + 1)) ^ 2 ≤ c n * c (n + 2) := by
      have h := connectedTwoPoint_sq_le Q φ
        (s := (n : ℝ) * s / 2) (t := ((n + 2 : ℕ) : ℝ) * s / 2)
        (by positivity) (by positivity)
      have h1 : (n : ℝ) * s / 2 + ((n + 2 : ℕ) : ℝ) * s / 2 = ((n + 1 : ℕ) : ℝ) * s := by
        push_cast; ring
      have h2 : 2 * ((n : ℝ) * s / 2) = (n : ℝ) * s := by ring
      have h3 : 2 * (((n + 2 : ℕ) : ℝ) * s / 2) = ((n + 2 : ℕ) : ℝ) * s := by ring
      rw [h1, h2, h3] at h
      exact h
    suffices hgoal : c 1 * c (n + 1) ≤ c 0 * c (n + 2) by
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      simpa [c, hcast] using hgoal
    have ih' : c 1 * c n ≤ c 0 * c (n + 1) := by simpa [c] using ih
    rcases eq_or_lt_of_le (hc_nn n) with hcn0 | hcn_pos
    · have hcn1 : c (n + 1) = 0 := le_antisymm (by linarith [hc_anti n]) (hc_nn (n + 1))
      rw [hcn1, mul_zero]
      exact mul_nonneg (hc_nn 0) (hc_nn (n + 2))
    · have h1 : c n * (c 1 * c (n + 1)) ≤ c n * (c 0 * c (n + 2)) := by
        calc c n * (c 1 * c (n + 1))
            = (c 1 * c n) * c (n + 1) := by ring
          _ ≤ (c 0 * c (n + 1)) * c (n + 1) :=
              mul_le_mul_of_nonneg_right ih' (hc_nn (n + 1))
          _ = c 0 * (c (n + 1)) ^ 2 := by ring
          _ ≤ c 0 * (c n * c (n + 2)) :=
              mul_le_mul_of_nonneg_left hc_sq (hc_nn 0)
          _ = c n * (c 0 * c (n + 2)) := by ring
      exact le_of_mul_le_mul_left h1 hcn_pos

/-- Iterated algebraic Jensen lower bound:
    whenever `S₂ᶜ(φ, 0) > 0`, `S₂ᶜ(φ, 0) * (S₂ᶜ(φ, s) / S₂ᶜ(φ, 0)) ^ n ≤ S₂ᶜ(φ, n s)`. -/
lemma connectedTwoPoint_geom_lower (Q : QuantumTheory.{0}) (φ : Q.H)
    {s : ℝ} (hs : 0 ≤ s) (hc0 : 0 < connectedTwoPoint Q φ 0) :
    ∀ n : ℕ,
      connectedTwoPoint Q φ 0 * (connectedTwoPoint Q φ s / connectedTwoPoint Q φ 0) ^ n ≤
        connectedTwoPoint Q φ ((n : ℝ) * s) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hr_nn : 0 ≤ connectedTwoPoint Q φ s / connectedTwoPoint Q φ 0 :=
      div_nonneg (connectedTwoPoint_nonneg Q φ hs) hc0.le
    have hj := connectedTwoPoint_algebraic_jensen Q φ hs n
    calc connectedTwoPoint Q φ 0 * (connectedTwoPoint Q φ s / connectedTwoPoint Q φ 0) ^ (n + 1)
        = (connectedTwoPoint Q φ s / connectedTwoPoint Q φ 0) *
            (connectedTwoPoint Q φ 0 * (connectedTwoPoint Q φ s / connectedTwoPoint Q φ 0) ^ n) := by
          rw [pow_succ]; ring
      _ ≤ (connectedTwoPoint Q φ s / connectedTwoPoint Q φ 0) *
            connectedTwoPoint Q φ ((n : ℝ) * s) :=
          mul_le_mul_of_nonneg_left ih hr_nn
      _ = (connectedTwoPoint Q φ s * connectedTwoPoint Q φ ((n : ℝ) * s)) /
            connectedTwoPoint Q φ 0 := by ring
      _ ≤ (connectedTwoPoint Q φ 0 * connectedTwoPoint Q φ (((n + 1 : ℕ) : ℝ) * s)) /
            connectedTwoPoint Q φ 0 :=
          div_le_div_of_nonneg_right hj hc0.le
      _ = connectedTwoPoint Q φ (((n + 1 : ℕ) : ℝ) * s) := by
          field_simp [hc0.ne']

/-- **Part 1(b)**: Exact sharp uniform `p`-th rising-factorial moment ↔ `HasMassGap`
    for every `Q : QuantumTheory.{0}`, `p : ℕ`, `s > 0`, `M > 1`. -/
theorem hasMassGap_iff_rising_moment (Q : QuantumTheory.{0}) (p : ℕ) {s M : ℝ}
    (hs : 0 < s) (hM : 1 < M) :
    HasMassGap Q (-(1 / s) * Real.log (1 - M ^ (-(1 : ℝ) / ((p : ℝ) + 1)))) ↔
      ∀ (φ : Q.H) (K : ℕ),
        ∑ n ∈ Finset.range K,
          (Nat.choose (n + p) p : ℝ) * connectedTwoPoint Q φ ((n : ℝ) * s) ≤
          M * connectedTwoPoint Q φ 0 := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hM_pos : 0 < M := by linarith
  set u : ℝ := M ^ (-(1 : ℝ) / ((p : ℝ) + 1))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hM_pos _
  have hu_lt1 : u < 1 := by
    have hneg : -(1 : ℝ) / ((p : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hp1_pos
    exact Real.rpow_lt_one_of_one_lt_of_neg hM hneg
  set q : ℝ := 1 - u
  have hq_pos : 0 < q := sub_pos.mpr hu_lt1
  have hq_lt1 : q < 1 := by linarith
  set Δ : ℝ := -(1 / s) * Real.log q
  have hΔ_pos : 0 < Δ := by
    have hlog_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt1
    have hs_inv : 0 < 1 / s := one_div_pos.mpr hs
    nlinarith
  have hexp_q : Real.exp (-Δ * s) = q := by
    have hmul : -Δ * s = Real.log q := by
      dsimp only [Δ]; field_simp [hs.ne']
    rw [hmul, Real.exp_log hq_pos]
  have hu_inv_pow : u⁻¹ ^ (p + 1) = M := by
    have h1 : u ^ (p + 1) = M⁻¹ := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      have hexp : -(1 : ℝ) / ((p : ℝ) + 1) * ((p + 1 : ℕ) : ℝ) = -1 := by
        push_cast; field_simp [hp1_pos.ne']
      rw [hexp, Real.rpow_neg_one]
    rw [inv_pow, h1, inv_inv]
  constructor
  · -- (→): HasMassGap Q Δ → uniform p-th rising-factorial moment bound
    intro hgap φ K
    have hc0_nn : 0 ≤ connectedTwoPoint Q φ 0 := connectedTwoPoint_nonneg Q φ le_rfl
    have hterm : ∀ n : ℕ,
        connectedTwoPoint Q φ ((n : ℝ) * s) ≤ q ^ n * connectedTwoPoint Q φ 0 := by
      intro n
      have hdec := connectedTwoPoint_decay_of_hasMassGap Q hgap φ le_rfl
        (mul_nonneg (Nat.cast_nonneg n) hs.le)
      rw [zero_add] at hdec
      have hexp_eq : Real.exp (-Δ * ((n : ℝ) * s)) = q ^ n := by
        calc Real.exp (-Δ * ((n : ℝ) * s))
            = Real.exp ((n : ℝ) * (-Δ * s)) := by ring_nf
          _ = (Real.exp (-Δ * s)) ^ n := Real.exp_nat_mul (-Δ * s) n
          _ = q ^ n := by rw [hexp_q]
      rwa [hexp_eq] at hdec
    calc ∑ n ∈ Finset.range K,
            (Nat.choose (n + p) p : ℝ) * connectedTwoPoint Q φ ((n : ℝ) * s)
        ≤ ∑ n ∈ Finset.range K,
            (Nat.choose (n + p) p : ℝ) * (q ^ n * connectedTwoPoint Q φ 0) :=
          Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (hterm n) (Nat.cast_nonneg _)
      _ = (∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * q ^ n) *
            connectedTwoPoint Q φ 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ (1 - q)⁻¹ ^ (p + 1) * connectedTwoPoint Q φ 0 :=
          mul_le_mul_of_nonneg_right (rising_binomial_sum_le p K hq_pos.le hq_lt1) hc0_nn
      _ = M * connectedTwoPoint Q φ 0 := by
          have h1q : 1 - q = u := by dsimp only [q]; ring
          rw [h1q, hu_inv_pow]
  · -- (←): Uniform p-th rising-factorial moment bound → HasMassGap Q Δ
    intro hmom
    have hgapAt : GapAt Q Δ (s / 2) := by
      intro ψ hψ
      by_cases hψ0 : ψ = 0
      · subst hψ0; simp
      have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
      have hc0_eq : connectedTwoPoint Q ψ 0 = ‖ψ‖ ^ 2 := by
        rw [connectedTwoPoint_of_orth Q hψ 0, correlator_zero]
      have hc1_eq : connectedTwoPoint Q ψ s = ‖Q.T (s / 2) ψ‖ ^ 2 := by
        rw [connectedTwoPoint_of_orth Q hψ s]
        have hs2 : s = 2 * (s / 2) := by ring
        conv_lhs => rw [hs2]
        exact correlator_two_mul_eq_norm_sq Q ψ (by linarith)
      have hc0_pos : 0 < connectedTwoPoint Q ψ 0 := by
        rw [hc0_eq]; exact sq_pos_of_pos hψ_pos
      set r : ℝ := connectedTwoPoint Q ψ s / connectedTwoPoint Q ψ 0
      have hr0 : 0 ≤ r := div_nonneg (connectedTwoPoint_nonneg Q ψ hs.le) hc0_pos.le
      have hr_le1 : r ≤ 1 :=
        (div_le_one hc0_pos).mpr (connectedTwoPoint_antitone Q ψ le_rfl hs.le)
      have hsum_r : ∀ K : ℕ,
          ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * r ^ n ≤ M := by
        intro K
        have h1 : connectedTwoPoint Q ψ 0 *
            (∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * r ^ n) ≤
            M * connectedTwoPoint Q ψ 0 := by
          calc connectedTwoPoint Q ψ 0 *
                (∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * r ^ n)
              = ∑ n ∈ Finset.range K,
                  (Nat.choose (n + p) p : ℝ) * (connectedTwoPoint Q ψ 0 * r ^ n) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => by ring
            _ ≤ ∑ n ∈ Finset.range K,
                  (Nat.choose (n + p) p : ℝ) * connectedTwoPoint Q ψ ((n : ℝ) * s) :=
                Finset.sum_le_sum fun n _ =>
                  mul_le_mul_of_nonneg_left
                    (connectedTwoPoint_geom_lower Q ψ hs.le hc0_pos n) (Nat.cast_nonneg _)
            _ ≤ M * connectedTwoPoint Q ψ 0 := hmom ψ K
        nlinarith
      have hr_lt1 : r < 1 := by
        by_contra hge
        have hr1 : r = 1 := le_antisymm hr_le1 (not_lt.mp hge)
        set K₀ : ℕ := Nat.floor M + 1
        have hK₀_gt : M < (K₀ : ℝ) := by
          dsimp only [K₀]; push_cast; exact Nat.lt_floor_add_one M
        have hlow : (K₀ : ℝ) ≤ ∑ n ∈ Finset.range K₀, (Nat.choose (n + p) p : ℝ) * r ^ n := by
          rw [hr1]
          calc (K₀ : ℝ) = ∑ _n ∈ Finset.range K₀, (1 : ℝ) := by simp
            _ ≤ ∑ n ∈ Finset.range K₀, (Nat.choose (n + p) p : ℝ) * 1 ^ n := by
                refine Finset.sum_le_sum fun n _ => ?_
                rw [one_pow, mul_one]
                have hpos : 1 ≤ Nat.choose (n + p) p :=
                  Nat.choose_pos (Nat.le_add_left p n)
                exact_mod_cast hpos
        linarith [hsum_r K₀]
      have hlim_le : (1 - r)⁻¹ ^ (p + 1) ≤ M :=
        le_of_tendsto (tendsto_rising_binomial_sum p hr0 hr_lt1)
          (Filter.Eventually.of_forall hsum_r)
      have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
      have hu_le_1r : u ≤ 1 - r := by
        have hpow_le : (1 - r)⁻¹ ^ (p + 1) ≤ u⁻¹ ^ (p + 1) := by rwa [hu_inv_pow]
        have hinv_le : (1 - r)⁻¹ ≤ u⁻¹ := by
          by_contra hgt
          push Not at hgt
          have hlt := pow_lt_pow_left₀ hgt (inv_nonneg.mpr hu_pos.le) (Nat.add_one_ne_zero p)
          linarith
        exact (inv_le_inv₀ h1r_pos hu_pos).mp hinv_le
      have hr_le_q : r ≤ q := by dsimp only [q]; linarith
      have hc1_le : connectedTwoPoint Q ψ s ≤ q * connectedTwoPoint Q ψ 0 :=
        (div_le_iff₀ hc0_pos).mp hr_le_q
      rw [hc1_eq, hc0_eq, ← hexp_q] at hc1_le
      have hexp_sq : Real.exp (-Δ * s) = (Real.exp (-Δ * (s / 2))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp_sq] at hc1_le
      apply le_of_sq_le_sq' (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      rw [mul_pow]
      exact hc1_le
    exact ⟨hΔ_pos, fun t ht => gapAt_all_of_gapAt Q hΔ_pos.le (by positivity) hgapAt ht⟩

/-- **Part 1(a)**: Exact sharp uniform discrete susceptibility ↔ `HasMassGap`
    for every `Q : QuantumTheory.{0}`, `s > 0`, `M > 1` (the `p = 0` specialization). -/
theorem hasMassGap_iff_discrete_susceptibility (Q : QuantumTheory.{0}) {s M : ℝ}
    (hs : 0 < s) (hM : 1 < M) :
    HasMassGap Q ((1 / s) * Real.log (M / (M - 1))) ↔
      ∀ (φ : Q.H) (K : ℕ),
        ∑ n ∈ Finset.range K, connectedTwoPoint Q φ ((n : ℝ) * s) ≤
          M * connectedTwoPoint Q φ 0 := by
  have h := hasMassGap_iff_rising_moment Q 0 hs hM
  have hM_pos : 0 < M := by linarith
  have hM1_pos : 0 < M - 1 := by linarith
  have hlog : -(1 / s) * Real.log (1 - M ^ (-(1 : ℝ) / ((0 : ℕ) + 1 : ℝ))) =
      (1 / s) * Real.log (M / (M - 1)) := by
    have hpow : M ^ (-(1 : ℝ) / ((0 : ℕ) + 1 : ℝ)) = M⁻¹ := by
      have : -(1 : ℝ) / ((0 : ℕ) + 1 : ℝ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
    rw [hpow]
    have hfrac : 1 - M⁻¹ = (M / (M - 1))⁻¹ := by
      field_simp [hM_pos.ne', hM1_pos.ne']
    rw [hfrac, Real.log_inv]
    ring
  rw [hlog] at h
  simpa using h

/-! ## Section 2: Single-Observable Spectral Localization & Geometric Moment Growth -/

/-- **Part 1(c)**: Spectral localization near `λ = 1` from finite rising-factorial moments,
    and exact exponential decay from geometric moment growth. -/
theorem spectral_localization_and_geom_moments (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    let S : ℕ → ℝ := fun n => ∫ lam, lam ^ n ∂ν
    (∀ (p : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * S n) →
      (ν (Set.Icc (1 - ε) 1)).toReal ≤
        ε ^ (p + 1) * (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * S n) ∧
      ν {(1 : ℝ)} = 0) ∧
    (∀ (C R : ℝ), 0 ≤ C → 1 ≤ R →
      (∀ p : ℕ, Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * S n) ∧
        (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * S n) ≤ C * R ^ (p + 1)) →
      ν (Set.Ioc (1 - 1 / R) 1) = 0 ∧ ∀ n : ℕ, S n ≤ (1 - 1 / R) ^ n * S 0) := by
  intro S
  have hae : ∀ᵐ lam ∂ν, lam ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hsupp
  have hint_pow : ∀ n : ℕ, Integrable (fun lam : ℝ => lam ^ n) ν := fun n => by
    refine Integrable.of_bound (continuous_pow n).aestronglyMeasurable 1 (hae.mono fun lam hlam => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hlam.1]
    exact pow_le_one₀ hlam.1 hlam.2
  have hS_nn : ∀ n : ℕ, 0 ≤ S n := fun n =>
    integral_nonneg_of_ae (hae.mono fun lam hlam => pow_nonneg hlam.1 n)
  have hloc : ∀ (p : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      Summable (fun n : ℕ => (Nat.choose (n + p) p : ℝ) * S n) →
      (ν (Set.Icc (1 - ε) 1)).toReal ≤
        ε ^ (p + 1) * (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * S n) := by
    intro p ε hε0 hε1 hsumm
    set Mp : ℝ := ∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * S n
    have hK_bound : ∀ K : ℕ,
        (ν (Set.Icc (1 - ε) 1)).toReal *
          (∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * (1 - ε) ^ n) ≤ Mp := by
      intro K
      set cK : ℝ := ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * (1 - ε) ^ n
      have hpart_le : ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * S n ≤ Mp :=
        hsumm.sum_le_tsum (Finset.range K) (fun n _ => mul_nonneg (Nat.cast_nonneg _) (hS_nn n))
      have hint_sum : Integrable
          (fun lam : ℝ => ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * lam ^ n) ν :=
        integrable_finsetSum (Finset.range K) fun n _ => (hint_pow n).const_mul _
      have hsum_eq : ∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * S n =
          ∫ lam, (∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * lam ^ n) ∂ν := by
        rw [integral_finsetSum (Finset.range K) fun n _ => (hint_pow n).const_mul _]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_const_mul]
      have hind_eq : (ν (Set.Icc (1 - ε) 1)).toReal * cK =
          ∫ lam, (Set.Icc (1 - ε) 1).indicator (fun _ => cK) lam ∂ν := by
        rw [integral_indicator_const cK measurableSet_Icc, smul_eq_mul, Measure.real]
      have hind_int : Integrable ((Set.Icc (1 - ε) 1).indicator (fun _ => cK)) ν :=
        (integrable_const cK).indicator measurableSet_Icc
      have hind_le : ∫ lam, (Set.Icc (1 - ε) 1).indicator (fun _ => cK) lam ∂ν ≤
          ∫ lam, (∑ n ∈ Finset.range K, (Nat.choose (n + p) p : ℝ) * lam ^ n) ∂ν := by
        refine integral_mono_ae hind_int hint_sum (hae.mono fun lam hlam => ?_)
        by_cases hmem : lam ∈ Set.Icc (1 - ε) 1
        · rw [Set.indicator_of_mem hmem]
          refine Finset.sum_le_sum fun n _ => ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) hmem.1 n) (Nat.cast_nonneg _)
        · rw [Set.indicator_of_notMem hmem]
          exact Finset.sum_nonneg fun n _ =>
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlam.1 n)
      linarith
    have hlim := (tendsto_rising_binomial_sum p (r := 1 - ε) (by linarith) (by linarith)).const_mul
      (ν (Set.Icc (1 - ε) 1)).toReal
    have hlim_le : (ν (Set.Icc (1 - ε) 1)).toReal * (1 - (1 - ε))⁻¹ ^ (p + 1) ≤ Mp :=
      le_of_tendsto hlim (Filter.Eventually.of_forall hK_bound)
    have hsimp : (1 - (1 - ε))⁻¹ ^ (p + 1) = (ε ^ (p + 1))⁻¹ := by
      have : 1 - (1 - ε) = ε := by ring
      rw [this, inv_pow]
    rw [hsimp] at hlim_le
    have hεp : 0 < ε ^ (p + 1) := pow_pos hε0 (p + 1)
    have hmul := mul_le_mul_of_nonneg_left hlim_le hεp.le
    have hcancel : ε ^ (p + 1) * ((ν (Set.Icc (1 - ε) 1)).toReal * (ε ^ (p + 1))⁻¹) =
        (ν (Set.Icc (1 - ε) 1)).toReal := by
      field_simp [hεp.ne']
    linarith
  refine ⟨fun p ε hε0 hε1 hsumm => ⟨hloc p ε hε0 hε1 hsumm, ?_⟩, ?_⟩
  · -- `ν {1} = 0` from `ε_k = 1 / (k + 1) → 0`
    set Mp : ℝ := ∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * S n
    have hseq : ∀ k : ℕ,
        (ν {(1 : ℝ)}).toReal ≤ (1 / ((k : ℝ) + 1)) ^ (p + 1) * Mp := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hε0 : 0 < (1 : ℝ) / ((k : ℝ) + 1) := one_div_pos.mpr hk_pos
      have hε1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hk_pos]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsub : ({(1 : ℝ)} : Set ℝ) ⊆ Set.Icc (1 - 1 / ((k : ℝ) + 1)) 1 := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨by linarith, le_rfl⟩
      have hmono : (ν {(1 : ℝ)}).toReal ≤ (ν (Set.Icc (1 - 1 / ((k : ℝ) + 1)) 1)).toReal :=
        ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)
      exact le_trans hmono (hloc p (1 / ((k : ℝ) + 1)) hε0 hε1 hsumm)
    have hlim0 : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ (p + 1) * Mp)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (h1.pow (p + 1)).mul_const Mp
      simpa [zero_pow (Nat.succ_ne_zero p)] using h2
    have hle0 : (ν {(1 : ℝ)}).toReal ≤ 0 :=
      ge_of_tendsto' hlim0 hseq
    have heq0 : (ν {(1 : ℝ)}).toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp heq0 |>.resolve_right (measure_ne_top ν _)
  · -- Geometric moment growth `M_p ≤ C * R ^ (p + 1)`
    intro C R hC hR hgeom
    have hR_pos : 0 < R := by linarith
    have hnull_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / R → ν (Set.Icc (1 - ε) 1) = 0 := by
      intro ε hε0 hεR
      have hε1 : ε ≤ 1 := by
        have h1R : 1 / R ≤ 1 := by rw [div_le_one hR_pos]; exact hR
        linarith
      have hbound : ∀ p : ℕ, (ν (Set.Icc (1 - ε) 1)).toReal ≤ C * (ε * R) ^ (p + 1) := by
        intro p
        rcases hgeom p with ⟨hsumm, hMp⟩
        have h1 := hloc p ε hε0 hε1 hsumm
        calc (ν (Set.Icc (1 - ε) 1)).toReal
            ≤ ε ^ (p + 1) * (∑' n : ℕ, (Nat.choose (n + p) p : ℝ) * S n) := h1
          _ ≤ ε ^ (p + 1) * (C * R ^ (p + 1)) :=
              mul_le_mul_of_nonneg_left hMp (pow_nonneg hε0.le _)
          _ = C * (ε * R) ^ (p + 1) := by rw [mul_pow]; ring
      have hεR_lt1 : ε * R < 1 := (lt_div_iff₀ hR_pos).mp hεR
      have hlim : Filter.Tendsto (fun p : ℕ => C * (ε * R) ^ (p + 1)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun p : ℕ => (ε * R) ^ (p + 1)) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hε0.le hR_pos.le) hεR_lt1).comp
            (Filter.tendsto_add_atTop_nat 1)
        simpa using h1.const_mul C
      have hle0 : (ν (Set.Icc (1 - ε) 1)).toReal ≤ 0 := ge_of_tendsto' hlim hbound
      have heq0 : (ν (Set.Icc (1 - ε) 1)).toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp heq0 |>.resolve_right (measure_ne_top ν _)
    have hIoc_sub : Set.Ioc (1 - 1 / R) 1 ⊆
        ⋃ k : ℕ, Set.Icc (1 - (1 / R - 1 / (R + (k : ℝ) + 1))) 1 := by
      intro x hx
      rw [Set.mem_iUnion]
      have hgap : 0 < x - (1 - 1 / R) := sub_pos.mpr hx.1
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (x - (1 - 1 / R)))
      refine ⟨k, ?_, hx.2⟩
      have hRk_pos : 0 < R + (k : ℝ) + 1 := by positivity
      have hlt : 1 / (R + (k : ℝ) + 1) < x - (1 - 1 / R) := by
        rw [div_lt_iff₀ hRk_pos]
        have h1 : 1 < (k : ℝ) * (x - (1 - 1 / R)) := by
          have := (div_lt_iff₀ hgap).mp hk
          linarith
        nlinarith
      linarith
    have hIoc_null : ν (Set.Ioc (1 - 1 / R) 1) = 0 := by
      refine measure_mono_null hIoc_sub (measure_iUnion_null fun k => ?_)
      have hRk_pos : 0 < R + (k : ℝ) + 1 := by positivity
      have hlt : 1 / (R + (k : ℝ) + 1) < 1 / R :=
        one_div_lt_one_div_of_lt hR_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact hnull_eps (1 / R - 1 / (R + (k : ℝ) + 1)) (sub_pos.mpr hlt)
        (by linarith [one_div_pos.mpr hRk_pos])
    refine ⟨hIoc_null, fun n => ?_⟩
    have hae_le : ∀ᵐ lam ∂ν, lam ∈ Set.Icc (0 : ℝ) (1 - 1 / R) := by
      have hae_not : ∀ᵐ lam ∂ν, lam ∉ Set.Ioc (1 - 1 / R) 1 := by
        rw [ae_iff]
        convert hIoc_null using 2
        ext x; simp
      filter_upwards [hae, hae_not] with lam hlam hnot
      refine ⟨hlam.1, ?_⟩
      by_contra hgt
      push Not at hgt
      exact hnot ⟨hgt, hlam.2⟩
    have hS0 : S 0 = ∫ _lam : ℝ, (1 : ℝ) ∂ν := by simp [S]
    calc S n = ∫ lam, lam ^ n ∂ν := rfl
      _ ≤ ∫ _lam, (1 - 1 / R) ^ n ∂ν :=
          integral_mono_ae (hint_pow n) (integrable_const _)
            (hae_le.mono fun lam hlam => pow_le_pow_left₀ hlam.1 hlam.2 n)
      _ = (1 - 1 / R) ^ n * S 0 := by
          rw [hS0, integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-! ## Section 3: Sharp Non-Uniform Gapless Counterexample on `ℓ²(ℕ)` -/

/-- Harmonic energy spectrum `E 0 = 0`, `E (k + 1) = 1 / (k + 1)` accumulating at `0`. -/
def gaplessEnergy (k : ℕ) : ℝ :=
  if k = 0 then 0 else 1 / (k : ℝ)

lemma gaplessEnergy_bounds (k : ℕ) : 0 ≤ gaplessEnergy k ∧ gaplessEnergy k ≤ 1 := by
  unfold gaplessEnergy
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hk1⟩

/-- Coordinatewise diagonal contraction operator on `ℓ²(ℕ)` for the gapless model. -/
def gaplessDiagLM (t : ℝ) : lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2 where
  toFun x :=
    ⟨fun k => (Real.exp (-gaplessEnergy k * max t 0) : ℂ) * x k, by
      refine Memℓp.mono' (lp.memℓp x) fun k => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-gaplessEnergy k * max t 0) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gaplessEnergy_bounds k).1) (le_max_right t 0))
      exact mul_le_of_le_one_left (norm_nonneg _) he⟩
  map_add' x y := by
    ext k
    change (Real.exp (-gaplessEnergy k * max t 0) : ℂ) * (x k + y k) =
      (Real.exp (-gaplessEnergy k * max t 0) : ℂ) * x k +
        (Real.exp (-gaplessEnergy k * max t 0) : ℂ) * y k
    ring
  map_smul' c x := by
    ext k
    change (Real.exp (-gaplessEnergy k * max t 0) : ℂ) * (c * x k) =
      c * ((Real.exp (-gaplessEnergy k * max t 0) : ℂ) * x k)
    ring

lemma gaplessDiagLM_apply (t : ℝ) (x : lp (fun _ : ℕ => ℂ) 2) (k : ℕ) :
    gaplessDiagLM t x k = (Real.exp (-gaplessEnergy k * max t 0) : ℂ) * x k := rfl

lemma gaplessDiagLM_norm_le (t : ℝ) (x : lp (fun _ : ℕ => ℂ) 2) :
    ‖gaplessDiagLM t x‖ ≤ ‖x‖ := by
  refine lp.norm_mono (by norm_num) fun k => ?_
  rw [gaplessDiagLM_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-gaplessEnergy k * max t 0) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gaplessEnergy_bounds k).1) (le_max_right t 0))
  exact mul_le_of_le_one_left (norm_nonneg _) he

/-- Continuous linear map version of `gaplessDiagLM`. -/
def gaplessDiagCLM (t : ℝ) : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  LinearMap.mkContinuous (gaplessDiagLM t) 1 fun x => by
    simpa using gaplessDiagLM_norm_le t x

lemma gaplessDiagCLM_apply (t : ℝ) (x : lp (fun _ : ℕ => ℂ) 2) (k : ℕ) :
    gaplessDiagCLM t x k = (Real.exp (-gaplessEnergy k * max t 0) : ℂ) * x k := rfl

/-- Explicit strongly continuous gapless `QuantumTheoryV2` on `ℓ²(ℕ)` with spectrum `{0} ∪ {1/k}`. -/
def gaplessL2Model : QuantumTheoryV2 where
  H := lp (fun _ : ℕ => ℂ) 2
  Ω := lp.single 2 0 (1 : ℂ)
  norm_Ω := by
    simp
  T := gaplessDiagCLM
  T_zero := by
    ext x k
    simp [gaplessDiagCLM_apply]
  T_add := by
    intro s t hs ht
    ext x k
    simp only [ContinuousLinearMap.comp_apply, gaplessDiagCLM_apply,
      max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    refine congrArg (· * x k) (congrArg Complex.ofReal (congrArg Real.exp ?_))
    ring
  T_vacuum := by
    intro t ht
    ext k
    simp only [gaplessDiagCLM_apply, max_eq_left ht]
    by_cases hk : k = 0
    · subst hk; simp [gaplessEnergy]
    · simp [lp.single_apply, hk]
  T_selfAdjoint := by
    intro t ht x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; funext k
    simp only [gaplessDiagCLM_apply, RCLike.inner_apply, mul_comm, map_mul,
      Complex.conj_ofReal]
    ring
  T_pos := by
    intro t ht x
    rw [lp.inner_eq_tsum]
    have hre : (∑' k : ℕ, inner ℂ (x k) (gaplessDiagCLM t x k)).re =
        ∑' k : ℕ, (inner ℂ (x k) (gaplessDiagCLM t x k)).re := by
      have hs := lp.summable_inner (𝕜 := ℂ) x (gaplessDiagCLM t x)
      exact Complex.reCLM.map_tsum hs
    rw [hre]
    refine tsum_nonneg fun k => ?_
    simp only [gaplessDiagCLM_apply, RCLike.inner_apply]
    have hsimp : (Real.exp (-gaplessEnergy k * max t 0) : ℂ) * x k * (starRingEnd ℂ) (x k) =
        ((Real.exp (-gaplessEnergy k * max t 0) * ‖x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hsimp, Complex.ofReal_re]
    positivity
  T_contraction := fun {t} _ x => gaplessDiagLM_norm_le t x
  T_stronglyContinuous := by
    intro x
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont : Continuous (fun t : ℝ => (1 - Real.exp (-t)) * ‖x‖) := by fun_prop
    have h0 : Filter.Tendsto (fun t : ℝ => (1 - Real.exp (-t)) * ‖x‖) (nhds 0) (nhds 0) := by
      simpa using hcont.tendsto 0
    rw [Metric.tendsto_nhds_nhds] at h0
    obtain ⟨δ, hδ, hδ_lt⟩ := h0 ε hε
    refine ⟨δ, hδ, fun t ht hdist => ?_⟩
    have ht0 : 0 ≤ t := ht
    have hnorm_sub : ‖gaplessDiagCLM t x - x‖ ≤ (1 - Real.exp (-t)) * ‖x‖ := by
      have hmono : ‖gaplessDiagCLM t x - x‖ ≤ ‖((1 - Real.exp (-t) : ℝ) : ℂ) • x‖ := by
        refine lp.norm_mono (by norm_num) fun k => ?_
        change ‖gaplessDiagCLM t x k - x k‖ ≤ ‖((1 - Real.exp (-t) : ℝ) : ℂ) * x k‖
        rw [gaplessDiagCLM_apply, max_eq_left ht0]
        have hsub : (Real.exp (-gaplessEnergy k * t) : ℂ) * x k - x k =
            -((1 - Real.exp (-gaplessEnergy k * t) : ℝ) : ℂ) * x k := by push_cast; ring
        rw [hsub, neg_mul, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have hEk := gaplessEnergy_bounds k
        have he1 : Real.exp (-gaplessEnergy k * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have he2 : Real.exp (-t) ≤ Real.exp (-gaplessEnergy k * t) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h1 : 0 ≤ 1 - Real.exp (-gaplessEnergy k * t) := by linarith
        have h2 : 1 - Real.exp (-gaplessEnergy k * t) ≤ 1 - Real.exp (-t) := by linarith
        rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      calc ‖gaplessDiagCLM t x - x‖
          ≤ ‖((1 - Real.exp (-t) : ℝ) : ℂ) • x‖ := hmono
        _ = |1 - Real.exp (-t)| * ‖x‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ = (1 - Real.exp (-t)) * ‖x‖ := by
            rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    have hlt := hδ_lt hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (norm_nonneg _))] at hlt
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hnorm_sub hlt
  U_space := fun _ => ContinuousLinearMap.id ℂ _
  U_space_zero := rfl
  U_space_add := fun _ _ => rfl
  U_space_isometry := fun _ _ => rfl
  U_space_vacuum := fun _ => rfl
  U_space_comm_T := fun _ _ _ => rfl

private lemma dense_finSupp_lp2 :
    Dense {φ : lp (fun _ : ℕ => ℂ) 2 | ∃ M : ℕ, ∀ k : ℕ, M ≤ k → φ k = 0} := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hhs : HasSum (fun k : ℕ => ‖x k‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [h2, Real.rpow_two] using lp.hasSum_norm hp2 x
  have htend : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, ‖x k‖ ^ 2)
      Filter.atTop (nhds (‖x‖ ^ 2)) := hhs.tendsto_sum_nat
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend (ε ^ 2) hε2
  specialize hM M le_rfl
  let y : lp (fun _ : ℕ => ℂ) 2 :=
    ⟨fun k => if k < M then x k else 0, by
      refine Memℓp.mono' (lp.memℓp x) fun k => ?_
      split_ifs
      · exact le_rfl
      · simp [norm_nonneg]⟩
  have hyD : y ∈ {φ : lp (fun _ : ℕ => ℂ) 2 | ∃ M : ℕ, ∀ k : ℕ, M ≤ k → φ k = 0} :=
    ⟨M, fun k hk => by simp [y, Nat.not_lt.mpr hk]⟩
  refine ⟨y, ?_, hyD⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hsub_norm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - ∑ k ∈ Finset.range M, ‖x k‖ ^ 2 := by
    have htsum_sub0 : ‖x - y‖ ^ 2 = ∑' k : ℕ, ‖(x - y) k‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hp2 (x - y)
    rw [htsum_sub0, ← hhs.tsum_eq, ← hhs.summable.sum_add_tsum_nat_add M]
    have htsum_sub : ∑' k : ℕ, ‖(x - y) k‖ ^ 2 = ∑' k : ℕ, ‖x (k + M)‖ ^ 2 := by
      have hsub_summ : Summable (fun k : ℕ => ‖(x - y) k‖ ^ 2) := by
        simpa only [h2, Real.rpow_two] using (lp.hasSum_norm hp2 (x - y)).summable
      rw [← hsub_summ.sum_add_tsum_nat_add M]
      have hpref : ∑ k ∈ Finset.range M, ‖(x - y) k‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hlt : k < M := Finset.mem_range.mp hk
          change ‖x k - (if k < M then x k else 0)‖ ^ 2 = 0
          simp [hlt]
      rw [hpref, zero_add]
      congr 1; funext k
      have hge : ¬ (k + M < M) := by omega
      change ‖x (k + M) - (if k + M < M then x (k + M) else 0)‖ ^ 2 = _
      simp [hge]
    rw [htsum_sub]
    ring
  have hsum_le : ∑ k ∈ Finset.range M, ‖x k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using lp.sum_rpow_le_norm_rpow hp2 x (Finset.range M)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsum_le)] at hM
  have hsq_lt : ‖x - y‖ ^ 2 < ε ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/-- **Part 1(d)**: `gaplessL2Model` is non-trivial, has no positive mass gap, and possesses a
    dense subspace on which all polynomial temporal moments converge. -/
theorem gaplessL2Model_counterexample :
    ∃ Q : QuantumTheoryV2,
      NonTrivialTheory Q.toQuantumTheory ∧
      (∀ Δ : ℝ, ¬ HasMassGap Q.toQuantumTheory Δ) ∧
      ∃ D : Set Q.H, Dense D ∧
        ∀ φ ∈ D, ∀ p : ℕ,
          Summable (fun n : ℕ => ((n : ℝ) ^ p) * connectedTwoPoint Q.toQuantumTheory φ (n : ℝ)) := by
  refine ⟨gaplessL2Model, ?_, ?_, ?_⟩
  · -- Non-triviality: `e_1 ⊥ e_0` and `e_1 ≠ 0`
    let e1 : gaplessL2Model.H := lp.single (E := fun _ : ℕ => ℂ) 2 1 (1 : ℂ)
    have hnorm1 : ‖e1‖ = 1 := by
      change ‖lp.single (E := fun _ : ℕ => ℂ) 2 1 (1 : ℂ)‖ = 1
      simp
    refine ⟨e1, ?_, fun h => by rw [h, norm_zero] at hnorm1; exact zero_ne_one hnorm1⟩
    change inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ))
      (lp.single (E := fun _ : ℕ => ℂ) 2 1 (1 : ℂ)) = 0
    rw [lp.inner_single_left]
    simp [lp.single_apply]
  · -- No positive mass gap: test on `e_{k+1}` with `1 / (k + 1) < Δ`
    intro Δ hgap
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / Δ)
    set m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hE_lt : gaplessEnergy m < Δ := by
      have hm0 : m ≠ 0 := Nat.succ_ne_zero k
      simp only [gaplessEnergy, hm0, ↓reduceIte]
      rw [div_lt_iff₀ hm_pos]
      have h1 : 1 / Δ < (m : ℝ) := lt_trans hk (by dsimp only [m]; push_cast; linarith)
      have := (div_lt_iff₀ hgap.1).mp h1
      linarith
    let em : gaplessL2Model.H := lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ)
    have hnorm_em : ‖em‖ = 1 := by
      change ‖lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ)‖ = 1
      simp
    have horth : inner ℂ gaplessL2Model.Ω em = 0 := by
      change inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ))
        (lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ)) = 0
      rw [lp.inner_single_left]
      have hm0 : (0 : ℕ) ≠ m := (Nat.succ_ne_zero k).symm
      simp [lp.single_apply, hm0]
    have hTem : gaplessL2Model.T 1 em = (Real.exp (-gaplessEnergy m) : ℂ) • em := by
      change gaplessDiagCLM 1 (lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ)) =
        (Real.exp (-gaplessEnergy m) : ℂ) • lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ)
      ext j
      simp only [gaplessDiagCLM_apply, max_eq_left zero_le_one, mul_one,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = m
      · subst hj; rfl
      · simp [lp.single_apply, hj]
    have hbound := hgap.2 1 zero_le_one em horth
    rw [hTem, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      hnorm_em, mul_one, mul_one] at hbound
    have hle := Real.exp_le_exp.mp hbound
    linarith
  · -- Dense subspace `D` of finitely supported sequences
    let D : Set gaplessL2Model.H :=
      {φ : lp (fun _ : ℕ => ℂ) 2 | ∃ M : ℕ, ∀ k : ℕ, M ≤ k → φ k = 0}
    refine ⟨D, dense_finSupp_lp2, ?_⟩
    -- All polynomial moments converge on `D`
    intro φ hφ p
    let φ' : lp (fun _ : ℕ => ℂ) 2 := φ
    rcases hφ with ⟨M, hM⟩
    have hconn_eq : ∀ n : ℕ,
        connectedTwoPoint gaplessL2Model.toQuantumTheory φ (n : ℝ) =
          ∑ k ∈ Finset.Ico 1 M, ‖φ' k‖ ^ 2 * Real.exp (-gaplessEnergy k * (n : ℝ)) := by
      intro n
      unfold connectedTwoPoint
      have hinner_T : (inner ℂ φ' (gaplessDiagCLM (n : ℝ) φ')).re =
          ∑ k ∈ Finset.range M, ‖φ' k‖ ^ 2 * Real.exp (-gaplessEnergy k * (n : ℝ)) := by
        rw [lp.inner_eq_tsum]
        have hhs := lp.summable_inner (𝕜 := ℂ) φ' (gaplessDiagCLM (n : ℝ) φ')
        have hre : (∑' k : ℕ, inner ℂ (φ' k) (gaplessDiagCLM (n : ℝ) φ' k)).re =
            ∑' k : ℕ, (inner ℂ (φ' k) (gaplessDiagCLM (n : ℝ) φ' k)).re :=
          Complex.reCLM.map_tsum hhs
        rw [hre]
        have hterm : ∀ k : ℕ, (inner ℂ (φ' k) (gaplessDiagCLM (n : ℝ) φ' k)).re =
            ‖φ' k‖ ^ 2 * Real.exp (-gaplessEnergy k * (n : ℝ)) := by
          intro k
          change ((Real.exp (-gaplessEnergy k * max (n : ℝ) 0) : ℂ) * φ' k *
            (starRingEnd ℂ) (φ' k)).re = _
          rw [max_eq_left (Nat.cast_nonneg n), mul_assoc, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
        simp_rw [hterm]
        rw [tsum_eq_sum (s := Finset.range M)]
        intro k hk
        have hge : M ≤ k := Nat.not_lt.mp (by simpa using hk)
        simp [φ', hM k hge]
      have hvac : ‖inner ℂ gaplessL2Model.Ω φ‖ ^ 2 = ‖φ' 0‖ ^ 2 := by
        change ‖inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ)) φ'‖ ^ 2 = ‖φ' 0‖ ^ 2
        rw [lp.inner_single_left]
        simp
      change (inner ℂ φ' (gaplessDiagCLM (n : ℝ) φ')).re - ‖inner ℂ gaplessL2Model.Ω φ‖ ^ 2 = _
      rw [hinner_T, hvac]
      by_cases hM0 : M = 0
      · subst hM0
        have hφ0 : φ' 0 = 0 := hM 0 le_rfl
        simp [hφ0]
      · have hsplit : Finset.range M = insert 0 (Finset.Ico 1 M) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp [gaplessEnergy]
    have hfun_eq : (fun n : ℕ => ((n : ℝ) ^ p) *
          connectedTwoPoint gaplessL2Model.toQuantumTheory φ (n : ℝ)) =
        fun n : ℕ => ∑ k ∈ Finset.Ico 1 M,
          ‖φ' k‖ ^ 2 * (((n : ℝ) ^ p) * (Real.exp (-gaplessEnergy k)) ^ n) := by
      funext n
      rw [hconn_eq n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Real.exp_nat_mul, mul_comm (n : ℝ) (-gaplessEnergy k)]
      ring
    rw [hfun_eq]
    refine summable_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hEk_pos : 0 < gaplessEnergy k := by
      have hk0 : k ≠ 0 := by omega
      simp only [gaplessEnergy, hk0, ↓reduceIte]
      positivity
    have hr0 : 0 ≤ Real.exp (-gaplessEnergy k) := (Real.exp_pos _).le
    have hr1 : Real.exp (-gaplessEnergy k) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact (summable_pow_mul_geometric hr0 hr1).mul_left (‖φ' k‖ ^ 2)

/-! ## Section 4: Overlapping-Block Dobrushin–Shlosman Constructive Criterion -/

lemma coordOsc_nonneg {E S : Type*} [Fintype E] [DecidableEq E]
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    (j : E) (g : C(E → S, ℝ)) : 0 ≤ coordOsc j g :=
  oscAt_nonneg j (bounded_of_continuous_compact g.continuous)

lemma coordOsc_add_le {E S : Type*} [Fintype E] [DecidableEq E]
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    (j : E) (f g : C(E → S, ℝ)) :
    coordOsc j (f + g) ≤ coordOsc j f + coordOsc j g := by
  refine oscAt_le j fun η u => ?_
  have hf := abs_sub_update_le_oscAt j (bounded_of_continuous_compact f.continuous) η u
  have hg := abs_sub_update_le_oscAt j (bounded_of_continuous_compact g.continuous) η u
  change |(f η + g η) - (f (Function.update η j u) + g (Function.update η j u))| ≤ _
  have hsplit : (f η + g η) - (f (Function.update η j u) + g (Function.update η j u)) =
      (f η - f (Function.update η j u)) + (g η - g (Function.update η j u)) := by ring
  rw [hsplit]
  exact le_trans (abs_add_le _ _) (add_le_add hf hg)

lemma coordOsc_zero {E S : Type*} [Fintype E] [DecidableEq E]
    [TopologicalSpace S] [CompactSpace S] [Nonempty S] (j : E) :
    coordOsc j (0 : C(E → S, ℝ)) = 0 :=
  oscAt_eq_zero_of_indep j (f := fun _ : E → S => (0 : ℝ)) ⟨0, fun _ => by simp⟩ fun _ _ => rfl

lemma coordOsc_sum_le {E S ι : Type*} [Fintype E] [DecidableEq E]
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    (j : E) (s : Finset ι) (f : ι → C(E → S, ℝ)) :
    coordOsc j (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coordOsc j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordOsc_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (coordOsc_add_le j (f a) (∑ i ∈ s, f i)) (add_le_add le_rfl ih)

lemma coordOsc_smul_le {E S : Type*} [Fintype E] [DecidableEq E]
    [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    (j : E) {c : ℝ} (hc : 0 ≤ c) (g : C(E → S, ℝ)) :
    coordOsc j (c • g) ≤ c * coordOsc j g := by
  refine oscAt_le j fun η u => ?_
  change |c * g η - c * g (Function.update η j u)| ≤ c * coordOsc j g
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    (abs_sub_update_le_oscAt j (bounded_of_continuous_compact g.continuous) η u) hc

/-- **Part 2**: Overlapping-Block Dobrushin–Shlosman Constructive Exponential Decay Theorem. -/
theorem overlapping_block_dobrushin_shlosman_decay :
    ∀ (E S : Type) [Fintype E] [DecidableEq E]
      [TopologicalSpace S] [CompactSpace S] [Nonempty S]
      [MeasurableSpace (E → S)] [BorelSpace (E → S)]
      (μ : Measure (E → S)) [IsProbabilityMeasure μ]
      (dist : E → E → ℝ),
      (∀ x y, 0 ≤ dist x y) →
      (∀ x, dist x x = 0) →
      (∀ x y, dist x y = dist y x) →
      (∀ x y z, dist x z ≤ dist x y + dist y z) →
      ∀ (ℱ : Finset (Finset E)), ℱ.Nonempty →
        ∀ (P : Finset E → C(E → S, ℝ) → C(E → S, ℝ))
          (K : Finset E → E → E → ℝ) (Nmin Nmax : ℕ) (R DB α : ℝ),
          1 ≤ Nmin → 0 ≤ R → 0 ≤ DB → 0 ≤ α → α < 1 →
          (∀ l : E, Nmin ≤ (ℱ.filter (fun B => l ∈ B)).card ∧
                    (ℱ.filter (fun B => l ∈ B)).card ≤ Nmax) →
          (∀ B ∈ ℱ, ∀ f g : C(E → S, ℝ),
            (∫ η, P B g η ∂μ = ∫ η, g η ∂μ) ∧
            (∫ η, P B f η * (g η - P B g η) ∂μ = 0) ∧
            (∀ η, |g η - P B g η| ≤ ∑ l ∈ B, coordOsc l g)) →
          (∀ B ∈ ℱ, ∀ l j, 0 ≤ K B l j ∧ (0 < K B l j → dist l j ≤ R)) →
          (∀ B ∈ ℱ, ∀ l ∈ B, ∀ l' ∈ B, dist l l' ≤ DB) →
          (∀ B ∈ ℱ, ∀ g : C(E → S, ℝ), ∀ j : E,
            (j ∈ B → coordOsc j (P B g) = 0) ∧
            (j ∉ B → coordOsc j (P B g) ≤ coordOsc j g + ∑ l ∈ B, K B l j * coordOsc l g)) →
          (∀ l : E,
            (∑ B ∈ ℱ.filter (fun B => l ∈ B), ∑ j : E, K B l j) ≤
              α * ((ℱ.filter (fun B => l ∈ B)).card : ℝ)) →
          ∀ (m : ℝ), 0 < m → α * Real.exp (m * R) < 1 →
            ∀ (F G : C(E → S, ℝ)) (suppF suppG : Finset E) (D : ℝ),
              (∀ l ∉ suppF, coordOsc l F = 0) →
              (∀ l ∉ suppG, coordOsc l G = 0) →
              (∀ l ∈ suppF, ∀ l' ∈ suppG, D ≤ dist l l') →
              |∫ η, F η * G η ∂μ - (∫ η, F η ∂μ) * (∫ η, G η ∂μ)| ≤
                ((Nmax : ℝ) / ((Nmin : ℝ) * (1 - α * Real.exp (m * R)))) *
                  (∑ l : E, coordOsc l F) * (∑ l : E, coordOsc l G) *
                  Real.exp (m * DB) * Real.exp (-m * D) := by
  intro E S _ _ _ _ _ _ _ μ _ dist hdist_nn hdist_self hdist_symm hdist_tri
    ℱ hℱ P K Nmin Nmax R DB α hNmin hR hDB hα_nn _hα_lt
    hdeg hP hK_range hDB_diam hP_osc hα_sum m hm hθ_lt
    F G suppF suppG D hsuppF hsuppG hsep
  set θ : ℝ := α * Real.exp (m * R)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  have hNmin_pos : (0 : ℝ) < (Nmin : ℝ) := by exact_mod_cast (show 0 < Nmin by omega)
  have hℱ_pos : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast hℱ.card_pos
  have hintC : ∀ h : C(E → S, ℝ), Integrable (fun η => h η) μ := fun h =>
    integrable_of_cont h.continuous
  have hRHS_nn : 0 ≤ ((Nmax : ℝ) / ((Nmin : ℝ) * (1 - θ))) *
      (∑ l : E, coordOsc l F) * (∑ l : E, coordOsc l G) *
      Real.exp (m * DB) * Real.exp (-m * D) := by
    have hF_nn : 0 ≤ ∑ l : E, coordOsc l F := Finset.sum_nonneg fun l _ => coordOsc_nonneg l F
    have hG_nn : 0 ≤ ∑ l : E, coordOsc l G := Finset.sum_nonneg fun l _ => coordOsc_nonneg l G
    positivity
  -- Handle degenerate cases: empty `E`, empty `suppF`, or empty `suppG`
  by_cases hE_empty : IsEmpty E
  · have huniq : ∀ η η' : E → S, η = η' := fun η η' => funext fun l => (hE_empty.false l).elim
    obtain ⟨u₀⟩ := ‹Nonempty S›
    let η₀ : E → S := fun _ => u₀
    have hF_c : ∀ η, F η = F η₀ := fun η => congrArg F (huniq η η₀)
    have hG_c : ∀ η, G η = G η₀ := fun η => congrArg G (huniq η η₀)
    simp_rw [hF_c, hG_c]
    simp [integral_const]
  rw [not_isEmpty_iff] at hE_empty
  by_cases hG_ne : suppG.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hG_ne
    have hG_osc0 : ∀ l : E, coordOsc l G = 0 := fun l => hsuppG l (by simp [hG_ne])
    obtain ⟨u₀⟩ := ‹Nonempty S›
    let η₀ : E → S := fun _ => u₀
    have hG_const : ∀ η : E → S, G η = G η₀ := fun η => by
      have hdiff := abs_sub_le_sum_oscAt (bounded_of_continuous_compact G.continuous) η η₀
      have hsum0 : ∑ l : E, oscAt l (fun x => G x) = 0 :=
        Finset.sum_eq_zero fun l _ => hG_osc0 l
      have habs0 : |G η - G η₀| = 0 := le_antisymm (hsum0 ▸ hdiff) (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    simp_rw [hG_const]
    rw [integral_mul_const, integral_const, probReal_univ, one_smul, sub_self, abs_zero]
    exact hRHS_nn
  by_cases hF_ne : suppF.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hF_ne
    have hF_osc0 : ∀ l : E, coordOsc l F = 0 := fun l => hsuppF l (by simp [hF_ne])
    obtain ⟨u₀⟩ := ‹Nonempty S›
    let η₀ : E → S := fun _ => u₀
    have hF_const : ∀ η : E → S, F η = F η₀ := fun η => by
      have hdiff := abs_sub_le_sum_oscAt (bounded_of_continuous_compact F.continuous) η η₀
      have hsum0 : ∑ l : E, oscAt l (fun x => F x) = 0 :=
        Finset.sum_eq_zero fun l _ => hF_osc0 l
      have habs0 : |F η - F η₀| = 0 := le_antisymm (hsum0 ▸ hdiff) (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    simp_rw [hF_const]
    rw [integral_const_mul, integral_const, probReal_univ, one_smul, sub_self, abs_zero]
    exact hRHS_nn
  -- Main case: `E`, `suppF`, `suppG` all nonempty
  -- Define distance to `suppG` and exponential weights `w j = exp (m * distToG j)`
  let distToG : E → ℝ := fun j => (suppG.image (dist j)).min' (hG_ne.image _)
  have hdistToG_le : ∀ j : E, ∀ l' ∈ suppG, distToG j ≤ dist j l' := fun j l' hl' =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hl')
  have hdistToG_mem : ∀ j : E, ∃ l' ∈ suppG, distToG j = dist j l' := fun j => by
    have hm := Finset.min'_mem (suppG.image (dist j)) (hG_ne.image _)
    rcases Finset.mem_image.mp hm with ⟨l', hl', heq⟩
    exact ⟨l', hl', heq.symm⟩
  have hdistToG_nn : ∀ j : E, 0 ≤ distToG j := fun j => by
    obtain ⟨l', _, heq⟩ := hdistToG_mem j
    rw [heq]; exact hdist_nn j l'
  have hdistToG_zero : ∀ j ∈ suppG, distToG j = 0 := fun j hj =>
    le_antisymm (by simpa [hdist_self j] using hdistToG_le j j hj) (hdistToG_nn j)
  have hdistToG_tri : ∀ j l : E, distToG j ≤ dist l j + distToG l := fun j l => by
    obtain ⟨l', hl', heq⟩ := hdistToG_mem l
    calc distToG j ≤ dist j l' := hdistToG_le j l' hl'
      _ ≤ dist j l + dist l l' := hdist_tri j l l'
      _ = dist l j + distToG l := by rw [hdist_symm j l, heq]
  let w : E → ℝ := fun j => Real.exp (m * distToG j)
  have hw_pos : ∀ j : E, 0 < w j := fun j => Real.exp_pos _
  have hw_ge1 : ∀ j : E, 1 ≤ w j := fun j =>
    Real.one_le_exp (mul_nonneg hm.le (hdistToG_nn j))
  have hw_on_G : ∀ j ∈ suppG, w j = 1 := fun j hj => by
    simp [w, hdistToG_zero j hj]
  -- Define block-averaged Glauber operator `Q` and contraction factor `ρ`
  let Q : C(E → S, ℝ) → C(E → S, ℝ) := fun g => ((ℱ.card : ℝ)⁻¹) • ∑ B ∈ ℱ, P B g
  set ρ : ℝ := 1 - (Nmin : ℝ) * (1 - θ) / (ℱ.card : ℝ)
  have hNmin_le_F : (Nmin : ℝ) ≤ (ℱ.card : ℝ) := by
    obtain ⟨l₀⟩ := hE_empty
    have h1 := (hdeg l₀).1
    have h2 : (ℱ.filter (fun B => l₀ ∈ B)).card ≤ ℱ.card := Finset.card_filter_le _ _
    exact_mod_cast le_trans h1 h2
  have hρ_nn : 0 ≤ ρ := by
    have hθ_nn : 0 ≤ θ := mul_nonneg hα_nn (Real.exp_pos _).le
    have hnum : (Nmin : ℝ) * (1 - θ) ≤ (ℱ.card : ℝ) := by nlinarith
    have hdiv : (Nmin : ℝ) * (1 - θ) / (ℱ.card : ℝ) ≤ 1 := (div_le_one hℱ_pos).mpr hnum
    linarith
  have hρ_lt1 : ρ < 1 := by
    have hpos : 0 < (Nmin : ℝ) * (1 - θ) / (ℱ.card : ℝ) :=
      div_pos (mul_pos hNmin_pos h1θ_pos) hℱ_pos
    linarith
  -- Step 1: Weighted `ℓ¹` oscillation contraction for `Q`
  have hQ_contract : ∀ g : C(E → S, ℝ),
      ∑ j : E, w j * coordOsc j (Q g) ≤ ρ * ∑ j : E, w j * coordOsc j g := by
    intro g
    have h1 : ∑ j : E, w j * coordOsc j (Q g) ≤
        (ℱ.card : ℝ)⁻¹ * ∑ B ∈ ℱ, ∑ j : E, w j * coordOsc j (P B g) := by
      calc ∑ j : E, w j * coordOsc j (Q g)
          ≤ ∑ j : E, w j * ((ℱ.card : ℝ)⁻¹ * ∑ B ∈ ℱ, coordOsc j (P B g)) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw_pos j).le
            exact le_trans (coordOsc_smul_le j (inv_nonneg.mpr hℱ_pos.le) _)
              (mul_le_mul_of_nonneg_left (coordOsc_sum_le j ℱ (fun B => P B g))
                (inv_nonneg.mpr hℱ_pos.le))
        _ = (ℱ.card : ℝ)⁻¹ * ∑ j : E, ∑ B ∈ ℱ, w j * coordOsc j (P B g) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => by ring
        _ = (ℱ.card : ℝ)⁻¹ * ∑ B ∈ ℱ, ∑ j : E, w j * coordOsc j (P B g) := by
            rw [Finset.sum_comm]
    -- Per-block bound
    have hblock : ∀ B ∈ ℱ,
        ∑ j : E, w j * coordOsc j (P B g) ≤
          (∑ j : E, w j * coordOsc j g) - (∑ l ∈ B, w l * coordOsc l g) +
            ∑ l ∈ B, (∑ j : E, K B l j) * Real.exp (m * R) * w l * coordOsc l g := by
      intro B hB
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : E => j ∈ B)]
      have h_in : ∑ j ∈ Finset.univ.filter (fun j : E => j ∈ B), w j * coordOsc j (P B g) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [(hP_osc B hB g j).1 (Finset.mem_filter.mp hj).2, mul_zero]
      rw [h_in, zero_add]
      have h_out : ∑ j ∈ Finset.univ.filter (fun j : E => j ∉ B), w j * coordOsc j (P B g) ≤
          (∑ j ∈ Finset.univ.filter (fun j : E => j ∉ B), w j * coordOsc j g) +
          ∑ j ∈ Finset.univ.filter (fun j : E => j ∉ B),
            w j * (∑ l ∈ B, K B l j * coordOsc l g) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        have hnot : j ∉ B := (Finset.mem_filter.mp hj).2
        have hb := (hP_osc B hB g j).2 hnot
        have hm' := mul_le_mul_of_nonneg_left hb (hw_pos j).le
        linarith
      have h_split_g : ∑ j ∈ Finset.univ.filter (fun j : E => j ∉ B), w j * coordOsc j g =
          (∑ j : E, w j * coordOsc j g) - ∑ l ∈ B, w l * coordOsc l g := by
        have htot := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : E => j ∈ B)
          (fun j => w j * coordOsc j g)
        have hfB : Finset.univ.filter (fun j : E => j ∈ B) = B := by ext j; simp
        rw [hfB] at htot
        linarith
      have h_cross : ∑ j ∈ Finset.univ.filter (fun j : E => j ∉ B),
            w j * (∑ l ∈ B, K B l j * coordOsc l g) ≤
          ∑ l ∈ B, (∑ j : E, K B l j) * Real.exp (m * R) * w l * coordOsc l g := by
        calc ∑ j ∈ Finset.univ.filter (fun j : E => j ∉ B),
                w j * (∑ l ∈ B, K B l j * coordOsc l g)
            ≤ ∑ j : E, w j * (∑ l ∈ B, K B l j * coordOsc l g) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
                mul_nonneg (hw_pos j).le (Finset.sum_nonneg fun l _ =>
                  mul_nonneg (hK_range B hB l j).1 (coordOsc_nonneg l g))
          _ = ∑ j : E, ∑ l ∈ B, K B l j * w j * coordOsc l g := by
              refine Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          _ = ∑ l ∈ B, ∑ j : E, K B l j * w j * coordOsc l g := Finset.sum_comm
          _ ≤ ∑ l ∈ B, ∑ j : E, K B l j * (Real.exp (m * R) * w l) * coordOsc l g := by
              refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
              rcases eq_or_lt_of_le (hK_range B hB l j).1 with hK0 | hKpos
              · rw [← hK0]; simp
              · have hdist_le : dist l j ≤ R := (hK_range B hB l j).2 hKpos
                have hw_le : w j ≤ Real.exp (m * R) * w l := by
                  dsimp only [w]
                  rw [← Real.exp_add]
                  exact Real.exp_le_exp.mpr (by nlinarith [hdistToG_tri j l])
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hw_le hKpos.le) (coordOsc_nonneg l g)
          _ = ∑ l ∈ B, (∑ j : E, K B l j) * Real.exp (m * R) * w l * coordOsc l g := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    -- Sum `hblock` over `B ∈ ℱ`
    have hsum_B : ∑ B ∈ ℱ, ∑ j : E, w j * coordOsc j (P B g) ≤
        (ℱ.card : ℝ) * (∑ j : E, w j * coordOsc j g) -
        (Nmin : ℝ) * (1 - θ) * (∑ l : E, w l * coordOsc l g) := by
      have hstep1 : ∑ B ∈ ℱ, ∑ j : E, w j * coordOsc j (P B g) ≤
          (ℱ.card : ℝ) * (∑ j : E, w j * coordOsc j g) -
          (∑ B ∈ ℱ, ∑ l ∈ B, w l * coordOsc l g) +
          ∑ B ∈ ℱ, ∑ l ∈ B, (∑ j : E, K B l j) * Real.exp (m * R) * w l * coordOsc l g := by
        calc ∑ B ∈ ℱ, ∑ j : E, w j * coordOsc j (P B g)
            ≤ ∑ B ∈ ℱ, ((∑ j : E, w j * coordOsc j g) - (∑ l ∈ B, w l * coordOsc l g) +
                ∑ l ∈ B, (∑ j : E, K B l j) * Real.exp (m * R) * w l * coordOsc l g) :=
              Finset.sum_le_sum fun B hB => hblock B hB
          _ = (∑ _B ∈ ℱ, ∑ j : E, w j * coordOsc j g) -
              (∑ B ∈ ℱ, ∑ l ∈ B, w l * coordOsc l g) +
              ∑ B ∈ ℱ, ∑ l ∈ B, (∑ j : E, K B l j) * Real.exp (m * R) * w l * coordOsc l g := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hswap1 : ∑ B ∈ ℱ, ∑ l ∈ B, w l * coordOsc l g =
          ∑ l : E, ((ℱ.filter (fun B => l ∈ B)).card : ℝ) * (w l * coordOsc l g) := by
        have hrew : ∀ B ∈ ℱ, ∑ l ∈ B, w l * coordOsc l g =
            ∑ l : E, if l ∈ B then w l * coordOsc l g else 0 := fun B _ => by
          rw [← Finset.sum_filter]; congr 1; ext l; simp
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hswap2 : ∑ B ∈ ℱ, ∑ l ∈ B, (∑ j : E, K B l j) * Real.exp (m * R) * w l * coordOsc l g =
          ∑ l : E, (∑ B ∈ ℱ.filter (fun B => l ∈ B), ∑ j : E, K B l j) *
            Real.exp (m * R) * w l * coordOsc l g := by
        have hrew : ∀ B ∈ ℱ, ∑ l ∈ B, (∑ j : E, K B l j) * Real.exp (m * R) * w l * coordOsc l g =
            ∑ l : E, if l ∈ B then (∑ j : E, K B l j) * Real.exp (m * R) * w l * coordOsc l g else 0 :=
          fun B _ => by rw [← Finset.sum_filter]; congr 1; ext l; simp
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by
          rw [← Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      have hswap2_le :
          ∑ l : E, (∑ B ∈ ℱ.filter (fun B => l ∈ B), ∑ j : E, K B l j) *
            Real.exp (m * R) * w l * coordOsc l g ≤
          ∑ l : E, θ * ((ℱ.filter (fun B => l ∈ B)).card : ℝ) * (w l * coordOsc l g) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hK_l := hα_sum l
        have hnn : 0 ≤ Real.exp (m * R) * w l * coordOsc l g :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (hw_pos l).le) (coordOsc_nonneg l g)
        have hmul := mul_le_mul_of_nonneg_right hK_l hnn
        calc (∑ B ∈ ℱ.filter (fun B => l ∈ B), ∑ j : E, K B l j) *
                Real.exp (m * R) * w l * coordOsc l g
            = (∑ B ∈ ℱ.filter (fun B => l ∈ B), ∑ j : E, K B l j) *
                (Real.exp (m * R) * w l * coordOsc l g) := by ring
          _ ≤ (α * ((ℱ.filter (fun B => l ∈ B)).card : ℝ)) *
                (Real.exp (m * R) * w l * coordOsc l g) := hmul
          _ = θ * ((ℱ.filter (fun B => l ∈ B)).card : ℝ) * (w l * coordOsc l g) := by
              dsimp only [θ]; ring
      have hdiff_ge :
          (Nmin : ℝ) * (1 - θ) * (∑ l : E, w l * coordOsc l g) ≤
          (∑ l : E, ((ℱ.filter (fun B => l ∈ B)).card : ℝ) * (w l * coordOsc l g)) -
          (∑ l : E, θ * ((ℱ.filter (fun B => l ∈ B)).card : ℝ) * (w l * coordOsc l g)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        have hdeg_l : (Nmin : ℝ) ≤ ((ℱ.filter (fun B => l ∈ B)).card : ℝ) := by
          exact_mod_cast (hdeg l).1
        have hwosc : 0 ≤ w l * coordOsc l g := mul_nonneg (hw_pos l).le (coordOsc_nonneg l g)
        have hrew : ((ℱ.filter (fun B => l ∈ B)).card : ℝ) * (w l * coordOsc l g) -
            θ * ((ℱ.filter (fun B => l ∈ B)).card : ℝ) * (w l * coordOsc l g) =
            ((ℱ.filter (fun B => l ∈ B)).card : ℝ) * (1 - θ) * (w l * coordOsc l g) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdeg_l h1θ_pos.le) hwosc
      linarith
    calc ∑ j : E, w j * coordOsc j (Q g)
        ≤ (ℱ.card : ℝ)⁻¹ * ∑ B ∈ ℱ, ∑ j : E, w j * coordOsc j (P B g) := h1
      _ ≤ (ℱ.card : ℝ)⁻¹ * ((ℱ.card : ℝ) * (∑ j : E, w j * coordOsc j g) -
            (Nmin : ℝ) * (1 - θ) * (∑ l : E, w l * coordOsc l g)) :=
          mul_le_mul_of_nonneg_left hsum_B (inv_nonneg.mpr hℱ_pos.le)
      _ = ρ * ∑ j : E, w j * coordOsc j g := by
          dsimp only [ρ]; field_simp [hℱ_pos.ne']
  -- Step 2: Iterate `Q` `t` times on `G`
  have hG_init : ∑ j : E, w j * coordOsc j G = ∑ j : E, coordOsc j G := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ suppG
    · rw [hw_on_G j hj, one_mul]
    · rw [hsuppG j hj, mul_zero]
  have hQ_iter : ∀ t : ℕ,
      ∑ j : E, w j * coordOsc j (Q^[t] G) ≤ ρ ^ t * ∑ j : E, coordOsc j G := by
    intro t
    induction t with
    | zero => simpa using le_of_eq hG_init
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc ∑ j : E, w j * coordOsc j (Q (Q^[t] G))
          ≤ ρ * ∑ j : E, w j * coordOsc j (Q^[t] G) := hQ_contract (Q^[t] G)
        _ ≤ ρ * (ρ ^ t * ∑ j : E, coordOsc j G) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ * ρ ^ t * ∑ j : E, coordOsc j G := by ring
  -- Step 3: Covariance telescoping step `Cov(F, h) - Cov(F, Q h)`
  let Cov : C(E → S, ℝ) → C(E → S, ℝ) → ℝ :=
    fun f g => ∫ η, f η * g η ∂μ - (∫ η, f η ∂μ) * (∫ η, g η ∂μ)
  have hQ_inv : ∀ h : C(E → S, ℝ), ∫ η, Q h η ∂μ = ∫ η, h η ∂μ := by
    intro h
    have hfun : (fun η => Q h η) = fun η => (ℱ.card : ℝ)⁻¹ * ∑ B ∈ ℱ, P B h η := by
      funext η; simp [Q, ContinuousMap.smul_apply, ContinuousMap.sum_apply]
    rw [hfun, integral_const_mul, integral_finsetSum ℱ (fun B _ => hintC (P B h))]
    have hsum : ∑ B ∈ ℱ, ∫ η, P B h η ∂μ = (ℱ.card : ℝ) * ∫ η, h η ∂μ := by
      calc ∑ B ∈ ℱ, ∫ η, P B h η ∂μ
          = ∑ _B ∈ ℱ, ∫ η, h η ∂μ := Finset.sum_congr rfl fun B hB => (hP B hB h h).1
        _ = (ℱ.card : ℝ) * ∫ η, h η ∂μ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    field_simp [hℱ_pos.ne']
  have hcov_step : ∀ h : C(E → S, ℝ),
      Cov F h - Cov F (Q h) =
        (ℱ.card : ℝ)⁻¹ * ∑ B ∈ ℱ, ∫ η, (F η - P B F η) * (h η - P B h η) ∂μ := by
    intro h
    dsimp only [Cov]
    rw [hQ_inv h]
    have hdiff : (∫ η, F η * h η ∂μ - (∫ η, F η ∂μ) * (∫ η, h η ∂μ)) -
        (∫ η, F η * Q h η ∂μ - (∫ η, F η ∂μ) * (∫ η, h η ∂μ)) =
        ∫ η, F η * (h η - Q h η) ∂μ := by
      have hsub : ∫ η, F η * (h η - Q h η) ∂μ =
          (∫ η, F η * h η ∂μ) - (∫ η, F η * Q h η ∂μ) := by
        have hf : (fun η => F η * (h η - Q h η)) = fun η => F η * h η - F η * Q h η := by
          funext η; ring
        have hi1 : Integrable (fun η => F η * h η) μ := hintC (F * h)
        have hi2 : Integrable (fun η => F η * Q h η) μ := hintC (F * Q h)
        rw [hf, integral_sub hi1 hi2]
      linarith
    rw [hdiff]
    have hpt : (fun η => F η * (h η - Q h η)) =
        fun η => (ℱ.card : ℝ)⁻¹ * ∑ B ∈ ℱ, F η * (h η - P B h η) := by
      funext η
      have hQη : Q h η = (ℱ.card : ℝ)⁻¹ * ∑ B ∈ ℱ, P B h η := by
        simp [Q, ContinuousMap.smul_apply, ContinuousMap.sum_apply]
      rw [hQη]
      have hsum_h : ∑ _B ∈ ℱ, h η = (ℱ.card : ℝ) * h η := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_h]
      field_simp [hℱ_pos.ne']
    have hintB : ∀ B ∈ ℱ, Integrable (fun η => F η * (h η - P B h η)) μ :=
      fun B _ => hintC (F * (h - P B h))
    rw [hpt, integral_const_mul, integral_finsetSum ℱ hintB]
    congr 1
    refine Finset.sum_congr rfl fun B hB => ?_
    have horth := (hP B hB F h).2.1
    have hsplit : (fun η => F η * (h η - P B h η)) =
        fun η => (F η - P B F η) * (h η - P B h η) + P B F η * (h η - P B h η) := by
      funext η; ring
    have ha : Integrable (fun η => (F η - P B F η) * (h η - P B h η)) μ :=
      hintC ((F - P B F) * (h - P B h))
    have hb : Integrable (fun η => P B F η * (h η - P B h η)) μ :=
      hintC (P B F * (h - P B h))
    rw [hsplit, integral_add ha hb, horth, add_zero]
  -- Step 4: Bound one step `|Cov F h - Cov F (Q h)|`
  have hcov_step_bound : ∀ h : C(E → S, ℝ),
      |Cov F h - Cov F (Q h)| ≤
        (ℱ.card : ℝ)⁻¹ * (Nmax : ℝ) * (∑ l : E, coordOsc l F) *
          (∑ l' : E, w l' * coordOsc l' h) * Real.exp (m * DB) * Real.exp (-m * D) := by
    intro h
    rw [hcov_step h, abs_mul, abs_of_pos (inv_pos.mpr hℱ_pos)]
    have hB_bound : ∀ B ∈ ℱ,
        |∫ η, (F η - P B F η) * (h η - P B h η) ∂μ| ≤
          (∑ l : E, coordOsc l F) * Real.exp (m * DB) * Real.exp (-m * D) *
            (∑ l' ∈ B, w l' * coordOsc l' h) := by
      intro B hB
      have hint_abs : Integrable (fun η => |(F η - P B F η) * (h η - P B h η)|) μ :=
        integrable_of_cont ((F - P B F) * (h - P B h)).continuous.abs
      have h1 : |∫ η, (F η - P B F η) * (h η - P B h η) ∂μ| ≤
          (∑ l ∈ B, coordOsc l F) * (∑ l' ∈ B, coordOsc l' h) := by
        calc |∫ η, (F η - P B F η) * (h η - P B h η) ∂μ|
            ≤ ∫ η, |(F η - P B F η) * (h η - P B h η)| ∂μ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun η => (F η - P B F η) * (h η - P B h η))
          _ ≤ ∫ _η, (∑ l ∈ B, coordOsc l F) * (∑ l' ∈ B, coordOsc l' h) ∂μ := by
              refine integral_mono hint_abs (integrable_const _) fun η => ?_
              rw [abs_mul]
              exact mul_le_mul ((hP B hB F F).2.2 η) ((hP B hB h h).2.2 η) (abs_nonneg _)
                (Finset.sum_nonneg fun l _ => coordOsc_nonneg l F)
          _ = (∑ l ∈ B, coordOsc l F) * (∑ l' ∈ B, coordOsc l' h) := by
              rw [integral_const, probReal_univ, one_smul]
      by_cases hinter : ∃ l₀ ∈ B, l₀ ∈ suppF
      · obtain ⟨l₀, hl₀B, hl₀F⟩ := hinter
        have hsumF_le : ∑ l ∈ B, coordOsc l F ≤ ∑ l : E, coordOsc l F :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
            fun l _ _ => coordOsc_nonneg l F
        have hsumh_le : ∑ l' ∈ B, coordOsc l' h ≤
            Real.exp (m * DB) * Real.exp (-m * D) * ∑ l' ∈ B, w l' * coordOsc l' h := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun l' hl'B => ?_
          have hdist_l' : D - DB ≤ distToG l' := by
            obtain ⟨l'', hl''G, heq⟩ := hdistToG_mem l'
            rw [heq]
            have hD := hsep l₀ hl₀F l'' hl''G
            have hdiam := hDB_diam B hB l₀ hl₀B l' hl'B
            have htri := hdist_tri l₀ l' l''
            linarith
          have hexp1 : 1 ≤ Real.exp (m * DB) * Real.exp (-m * D) * w l' := by
            dsimp only [w]
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.one_le_exp (by nlinarith)
          have hosc_nn := coordOsc_nonneg l' h
          nlinarith
        calc |∫ η, (F η - P B F η) * (h η - P B h η) ∂μ|
            ≤ (∑ l ∈ B, coordOsc l F) * (∑ l' ∈ B, coordOsc l' h) := h1
          _ ≤ (∑ l : E, coordOsc l F) *
              (Real.exp (m * DB) * Real.exp (-m * D) * ∑ l' ∈ B, w l' * coordOsc l' h) :=
              mul_le_mul hsumF_le hsumh_le
                (Finset.sum_nonneg fun l' _ => coordOsc_nonneg l' h)
                (Finset.sum_nonneg fun l _ => coordOsc_nonneg l F)
          _ = (∑ l : E, coordOsc l F) * Real.exp (m * DB) * Real.exp (-m * D) *
              (∑ l' ∈ B, w l' * coordOsc l' h) := by ring
      · push Not at hinter
        have hsumF0 : ∑ l ∈ B, coordOsc l F = 0 :=
          Finset.sum_eq_zero fun l hlB => hsuppF l (hinter l hlB)
        rw [hsumF0, zero_mul] at h1
        have hnn : 0 ≤ (∑ l : E, coordOsc l F) * Real.exp (m * DB) * Real.exp (-m * D) *
            (∑ l' ∈ B, w l' * coordOsc l' h) := by
          have h1' : 0 ≤ ∑ l : E, coordOsc l F := Finset.sum_nonneg fun l _ => coordOsc_nonneg l F
          have h2' : 0 ≤ ∑ l' ∈ B, w l' * coordOsc l' h :=
            Finset.sum_nonneg fun l' _ => mul_nonneg (hw_pos l').le (coordOsc_nonneg l' h)
          positivity
        exact le_trans h1 hnn
    have hsum_abs : |∑ B ∈ ℱ, ∫ η, (F η - P B F η) * (h η - P B h η) ∂μ| ≤
        (Nmax : ℝ) * (∑ l : E, coordOsc l F) * (∑ l' : E, w l' * coordOsc l' h) *
          Real.exp (m * DB) * Real.exp (-m * D) := by
      have hswap : ∑ B ∈ ℱ, ∑ l' ∈ B, w l' * coordOsc l' h ≤
          (Nmax : ℝ) * ∑ l' : E, w l' * coordOsc l' h := by
        have hrew : ∀ B ∈ ℱ, ∑ l' ∈ B, w l' * coordOsc l' h =
            ∑ l' : E, if l' ∈ B then w l' * coordOsc l' h else 0 := fun B _ => by
          rw [← Finset.sum_filter]; congr 1; ext l'; simp
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun l' _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hdeg l').2)
          (mul_nonneg (hw_pos l').le (coordOsc_nonneg l' h))
      calc |∑ B ∈ ℱ, ∫ η, (F η - P B F η) * (h η - P B h η) ∂μ|
          ≤ ∑ B ∈ ℱ, |∫ η, (F η - P B F η) * (h η - P B h η) ∂μ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ B ∈ ℱ, (∑ l : E, coordOsc l F) * Real.exp (m * DB) * Real.exp (-m * D) *
              (∑ l' ∈ B, w l' * coordOsc l' h) := Finset.sum_le_sum fun B hB => hB_bound B hB
        _ = (∑ l : E, coordOsc l F) * Real.exp (m * DB) * Real.exp (-m * D) *
              (∑ B ∈ ℱ, ∑ l' ∈ B, w l' * coordOsc l' h) := by rw [← Finset.mul_sum]
        _ ≤ (∑ l : E, coordOsc l F) * Real.exp (m * DB) * Real.exp (-m * D) *
              ((Nmax : ℝ) * ∑ l' : E, w l' * coordOsc l' h) :=
            mul_le_mul_of_nonneg_left hswap
              (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun l _ => coordOsc_nonneg l F)
                (Real.exp_pos _).le) (Real.exp_pos _).le)
        _ = (Nmax : ℝ) * (∑ l : E, coordOsc l F) * (∑ l' : E, w l' * coordOsc l' h) *
              Real.exp (m * DB) * Real.exp (-m * D) := by ring
    calc (ℱ.card : ℝ)⁻¹ * |∑ B ∈ ℱ, ∫ η, (F η - P B F η) * (h η - P B h η) ∂μ|
        ≤ (ℱ.card : ℝ)⁻¹ * ((Nmax : ℝ) * (∑ l : E, coordOsc l F) *
            (∑ l' : E, w l' * coordOsc l' h) * Real.exp (m * DB) * Real.exp (-m * D)) :=
          mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hℱ_pos.le)
      _ = _ := by ring
  -- Step 5: Telescope `T` steps and let `T → ∞`
  have htelesc : ∀ T : ℕ,
      |Cov F G - Cov F (Q^[T] G)| ≤
        ((Nmax : ℝ) / ((Nmin : ℝ) * (1 - θ))) *
          (∑ l : E, coordOsc l F) * (∑ l : E, coordOsc l G) *
          Real.exp (m * DB) * Real.exp (-m * D) := by
    intro T
    have hsum_diff : Cov F G - Cov F (Q^[T] G) =
        ∑ t ∈ Finset.range T, (Cov F (Q^[t] G) - Cov F (Q^[t + 1] G)) := by
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ, ← ih]; ring
    rw [hsum_diff]
    have hgeom_sum : ∑ t ∈ Finset.range T, ρ ^ t ≤
        (ℱ.card : ℝ) / ((Nmin : ℝ) * (1 - θ)) := by
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
      have hsum : ∑ t ∈ Finset.range T, ρ ^ t = (1 - ρ ^ T) / (1 - ρ) := by
        have h := geom_sum_eq hρ_lt1.ne T
        rw [h]
        have hne1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ_lt1.ne
        field_simp [hne1, h1ρ.ne']
        ring
      have hle : (1 - ρ ^ T) / (1 - ρ) ≤ 1 / (1 - ρ) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_nn T]) h1ρ.le
      have h1ρ_eq : 1 / (1 - ρ) = (ℱ.card : ℝ) / ((Nmin : ℝ) * (1 - θ)) := by
        dsimp only [ρ]
        field_simp [hℱ_pos.ne', hNmin_pos.ne', h1θ_pos.ne']
        ring
      linarith
    have hpref_nn : 0 ≤ (ℱ.card : ℝ)⁻¹ * (Nmax : ℝ) * (∑ l : E, coordOsc l F) *
        (∑ l : E, coordOsc l G) * Real.exp (m * DB) * Real.exp (-m * D) := by
      have hF_nn : 0 ≤ ∑ l : E, coordOsc l F := Finset.sum_nonneg fun l _ => coordOsc_nonneg l F
      have hG_nn : 0 ≤ ∑ l : E, coordOsc l G := Finset.sum_nonneg fun l _ => coordOsc_nonneg l G
      positivity
    calc |∑ t ∈ Finset.range T, (Cov F (Q^[t] G) - Cov F (Q^[t + 1] G))|
        ≤ ∑ t ∈ Finset.range T, |Cov F (Q^[t] G) - Cov F (Q^[t + 1] G)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range T,
            ((ℱ.card : ℝ)⁻¹ * (Nmax : ℝ) * (∑ l : E, coordOsc l F) *
              (∑ l : E, coordOsc l G) * Real.exp (m * DB) * Real.exp (-m * D)) * ρ ^ t := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [Function.iterate_succ_apply']
          have hs := hcov_step_bound (Q^[t] G)
          have hi := hQ_iter t
          have hnn1 : 0 ≤ (ℱ.card : ℝ)⁻¹ * (Nmax : ℝ) * (∑ l : E, coordOsc l F) :=
            mul_nonneg (mul_nonneg (inv_nonneg.mpr hℱ_pos.le) (Nat.cast_nonneg Nmax))
              (Finset.sum_nonneg fun l _ => coordOsc_nonneg l F)
          have hnn2 : 0 ≤ Real.exp (m * DB) * Real.exp (-m * D) := by positivity
          calc |Cov F (Q^[t] G) - Cov F (Q (Q^[t] G))|
              ≤ ((ℱ.card : ℝ)⁻¹ * (Nmax : ℝ) * (∑ l : E, coordOsc l F)) *
                  (∑ l' : E, w l' * coordOsc l' (Q^[t] G)) *
                  (Real.exp (m * DB) * Real.exp (-m * D)) := by linarith
            _ ≤ ((ℱ.card : ℝ)⁻¹ * (Nmax : ℝ) * (∑ l : E, coordOsc l F)) *
                  (ρ ^ t * ∑ l : E, coordOsc l G) *
                  (Real.exp (m * DB) * Real.exp (-m * D)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hnn1) hnn2
            _ = _ := by ring
      _ = ((ℱ.card : ℝ)⁻¹ * (Nmax : ℝ) * (∑ l : E, coordOsc l F) *
            (∑ l : E, coordOsc l G) * Real.exp (m * DB) * Real.exp (-m * D)) *
            (∑ t ∈ Finset.range T, ρ ^ t) := by rw [← Finset.mul_sum]
      _ ≤ ((ℱ.card : ℝ)⁻¹ * (Nmax : ℝ) * (∑ l : E, coordOsc l F) *
            (∑ l : E, coordOsc l G) * Real.exp (m * DB) * Real.exp (-m * D)) *
            ((ℱ.card : ℝ) / ((Nmin : ℝ) * (1 - θ))) :=
          mul_le_mul_of_nonneg_left hgeom_sum hpref_nn
      _ = ((Nmax : ℝ) / ((Nmin : ℝ) * (1 - θ))) *
            (∑ l : E, coordOsc l F) * (∑ l : E, coordOsc l G) *
            Real.exp (m * DB) * Real.exp (-m * D) := by
          field_simp [hℱ_pos.ne', hNmin_pos.ne', h1θ_pos.ne']
  -- Step 6: Show `Cov F (Q^[T] G) → 0` as `T → ∞`
  obtain ⟨MF, hMF⟩ := bounded_of_continuous_compact F.continuous
  have hMF_nn : 0 ≤ MF := by
    obtain ⟨u₀⟩ := ‹Nonempty S›
    exact le_trans (abs_nonneg _) (hMF (fun _ => u₀))
  have htail_bound : ∀ T : ℕ,
      |Cov F (Q^[T] G)| ≤ 2 * MF * (∑ l : E, coordOsc l G) * ρ ^ T := by
    intro T
    set gT : C(E → S, ℝ) := Q^[T] G
    have hosc_sum : ∑ j : E, coordOsc j gT ≤ ρ ^ T * ∑ l : E, coordOsc l G := by
      calc ∑ j : E, coordOsc j gT
          ≤ ∑ j : E, w j * coordOsc j gT :=
            Finset.sum_le_sum fun j _ => by
              have := coordOsc_nonneg j gT; nlinarith [hw_ge1 j]
        _ ≤ ρ ^ T * ∑ l : E, coordOsc l G := hQ_iter T
    obtain ⟨u₀⟩ := ‹Nonempty S›
    let η₀ : E → S := fun _ => u₀
    have hdiff_c : ∀ η : E → S, |gT η - gT η₀| ≤ ρ ^ T * ∑ l : E, coordOsc l G := fun η =>
      le_trans (abs_sub_le_sum_oscAt (bounded_of_continuous_compact gT.continuous) η η₀) hosc_sum
    have hcov_shift : Cov F gT =
        ∫ η, F η * (gT η - gT η₀) ∂μ - (∫ η, F η ∂μ) * (∫ η, (gT η - gT η₀) ∂μ) := by
      dsimp only [Cov]
      have h1 : ∫ η, F η * (gT η - gT η₀) ∂μ =
          (∫ η, F η * gT η ∂μ) - (∫ η, F η ∂μ) * gT η₀ := by
        have hf : (fun η => F η * (gT η - gT η₀)) = fun η => F η * gT η - F η * gT η₀ := by
          funext η; ring
        have hi1 : Integrable (fun η => F η * gT η) μ := hintC (F * gT)
        have hi2 : Integrable (fun η => F η * gT η₀) μ := (hintC F).mul_const _
        rw [hf, integral_sub hi1 hi2, integral_mul_const]
      have h2 : ∫ η, (gT η - gT η₀) ∂μ = (∫ η, gT η ∂μ) - gT η₀ := by
        rw [integral_sub (hintC gT) (integrable_const _), integral_const, probReal_univ, one_smul]
      rw [h1, h2]; ring
    rw [hcov_shift]
    have hA : |∫ η, F η * (gT η - gT η₀) ∂μ| ≤ MF * (ρ ^ T * ∑ l : E, coordOsc l G) := by
      calc |∫ η, F η * (gT η - gT η₀) ∂μ|
          ≤ ∫ η, |F η * (gT η - gT η₀)| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun η => F η * (gT η - gT η₀))
        _ ≤ ∫ _η, MF * (ρ ^ T * ∑ l : E, coordOsc l G) ∂μ := by
            refine integral_mono
              (integrable_of_cont (F.continuous.mul (gT.continuous.sub continuous_const)).abs)
              (integrable_const _) fun η => ?_
            rw [abs_mul]
            exact mul_le_mul (hMF η) (hdiff_c η) (abs_nonneg _) hMF_nn
        _ = MF * (ρ ^ T * ∑ l : E, coordOsc l G) := by
            rw [integral_const, probReal_univ, one_smul]
    have hB1 : |∫ η, F η ∂μ| ≤ MF := by
      calc |∫ η, F η ∂μ|
          ≤ ∫ η, |F η| ∂μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun η => F η)
        _ ≤ ∫ _η, MF ∂μ := integral_mono (integrable_of_cont F.continuous.abs) (integrable_const _) hMF
        _ = MF := by rw [integral_const, probReal_univ, one_smul]
    have hB2 : |∫ η, (gT η - gT η₀) ∂μ| ≤ ρ ^ T * ∑ l : E, coordOsc l G := by
      calc |∫ η, (gT η - gT η₀) ∂μ|
          ≤ ∫ η, |gT η - gT η₀| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun η => gT η - gT η₀)
        _ ≤ ∫ _η, (ρ ^ T * ∑ l : E, coordOsc l G) ∂μ :=
            integral_mono (integrable_of_cont (gT.continuous.sub continuous_const).abs)
              (integrable_const _) hdiff_c
        _ = ρ ^ T * ∑ l : E, coordOsc l G := by
            rw [integral_const, probReal_univ, one_smul]
    have hB : |(∫ η, F η ∂μ) * (∫ η, (gT η - gT η₀) ∂μ)| ≤
        MF * (ρ ^ T * ∑ l : E, coordOsc l G) := by
      rw [abs_mul]
      exact mul_le_mul hB1 hB2 (abs_nonneg _) hMF_nn
    calc |∫ η, F η * (gT η - gT η₀) ∂μ - (∫ η, F η ∂μ) * (∫ η, (gT η - gT η₀) ∂μ)|
        ≤ |∫ η, F η * (gT η - gT η₀) ∂μ| + |(∫ η, F η ∂μ) * (∫ η, (gT η - gT η₀) ∂μ)| :=
          abs_sub _ _
      _ ≤ MF * (ρ ^ T * ∑ l : E, coordOsc l G) + MF * (ρ ^ T * ∑ l : E, coordOsc l G) :=
          add_le_add hA hB
      _ = 2 * MF * (∑ l : E, coordOsc l G) * ρ ^ T := by ring
  -- Combine telescoping and tail convergence
  have hT_le : ∀ T : ℕ, |Cov F G| ≤
      ((Nmax : ℝ) / ((Nmin : ℝ) * (1 - θ))) *
        (∑ l : E, coordOsc l F) * (∑ l : E, coordOsc l G) *
        Real.exp (m * DB) * Real.exp (-m * D) +
      2 * MF * (∑ l : E, coordOsc l G) * ρ ^ T := fun T => by
    have htri : |Cov F G| ≤ |Cov F G - Cov F (Q^[T] G)| + |Cov F (Q^[T] G)| := by
      have : Cov F G = (Cov F G - Cov F (Q^[T] G)) + Cov F (Q^[T] G) := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    linarith [htelesc T, htail_bound T]
  have hlim_rhs : Filter.Tendsto
      (fun T : ℕ =>
        ((Nmax : ℝ) / ((Nmin : ℝ) * (1 - θ))) *
          (∑ l : E, coordOsc l F) * (∑ l : E, coordOsc l G) *
          Real.exp (m * DB) * Real.exp (-m * D) +
        2 * MF * (∑ l : E, coordOsc l G) * ρ ^ T)
      Filter.atTop
      (nhds (((Nmax : ℝ) / ((Nmin : ℝ) * (1 - θ))) *
        (∑ l : E, coordOsc l F) * (∑ l : E, coordOsc l G) *
        Real.exp (m * DB) * Real.exp (-m * D))) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).const_mul
      (2 * MF * (∑ l : E, coordOsc l G))
    simpa using tendsto_const_nhds.add h0
  exact ge_of_tendsto' hlim_rhs hT_le

/-! ## Section 5: Haar-`L²` Dobrushin Sharpening for 4D `SU(N)` Lattice Gauge Theory -/

/-- `SU(N)`-valued oriented staple of plaquette `p` relative to link `l`,
    satisfying `Re Tr(U_p) = Re Tr(plaquetteStapleSU V l p * V l)` whenever
    `l ∈ plaquetteBoundaryLinks p`. -/
def plaquetteStapleSU {N : ℕ} (V : GaugeConfig N) (l : Link) (p : Plaquette) : SUN N :=
  if l = ⟨p.site, p.dir1⟩ then
    V ⟨shiftSite p.site p.dir1, p.dir2⟩ *
      (V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ *
      (V ⟨p.site, p.dir2⟩)⁻¹
  else if l = ⟨shiftSite p.site p.dir1, p.dir2⟩ then
    (V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ *
      (V ⟨p.site, p.dir2⟩)⁻¹ *
      V ⟨p.site, p.dir1⟩
  else if l = ⟨shiftSite p.site p.dir2, p.dir1⟩ then
    (V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹ *
      (V ⟨p.site, p.dir1⟩)⁻¹ *
      V ⟨p.site, p.dir2⟩
  else if l = ⟨p.site, p.dir2⟩ then
    V ⟨shiftSite p.site p.dir2, p.dir1⟩ *
      (V ⟨shiftSite p.site p.dir1, p.dir2⟩)⁻¹ *
      (V ⟨p.site, p.dir1⟩)⁻¹
  else
    1

lemma mem_plaquetteBoundaryLinks_iff_touches (p : Plaquette) (l : Link) :
    l ∈ plaquetteBoundaryLinks p ↔ plaquetteTouchesLink p l := by
  unfold plaquetteBoundaryLinks plaquetteTouchesLink
  simp

lemma plaquetteStapleSU_coe_of_mem {N : ℕ} (V : GaugeConfig N) (l : Link) (p : Plaquette)
    (hl : l ∈ plaquetteBoundaryLinks p) :
    (plaquetteStapleSU V l p).1 = plaquetteStaple V l p := by
  rw [mem_plaquetteBoundaryLinks_iff_touches] at hl
  have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct p
  unfold plaquetteStapleSU plaquetteStaple
  rcases hl with h1 | h2 | h3 | h4
  · simp [h1]
  · simp [h2, h12.symm]
  · simp [h3, h13.symm, h23.symm]
  · simp [h4, h14.symm, h24.symm, h34.symm]

lemma re_trace_plaquetteHolonomy_update {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (i : Λ.boxLinks) (u : SUN N) (p : Plaquette)
    (hi : i.1 ∈ plaquetteBoundaryLinks p) :
    (Matrix.trace (plaquetteHolonomy (extendBoxConfig (Function.update U i u)) p).1).re =
      (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re := by
  have hpert : perturbLink U i (u * (U i)⁻¹) = Function.update U i u := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [perturbLink]
    · simp [perturbLink, hk]
  have h1 := re_trace_plaquetteHolonomy_perturbLink_of_touches U i (u * (U i)⁻¹) p
    ((mem_plaquetteBoundaryLinks_iff_touches p i.1).mp hi)
  rw [hpert, mul_assoc, inv_mul_cancel, mul_one, ← plaquetteStapleSU_coe_of_mem _ _ _ hi] at h1
  exact h1

lemma plaquetteStapleSU_congr_other {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) {i j : Λ.boxLinks} (_hne : j ≠ i) (v : SUN N) (p : Plaquette)
    (hj_not : j.1 ∉ plaquetteBoundaryLinks p) :
    plaquetteStapleSU (extendBoxConfig (Function.update U j v)) i.1 p =
      plaquetteStapleSU (extendBoxConfig U) i.1 p := by
  have hag : ∀ l ∈ plaquetteBoundaryLinks p,
      extendBoxConfig (Function.update U j v) l = extendBoxConfig U l := by
    intro l hl
    unfold extendBoxConfig
    by_cases hlb : l ∈ Λ.boxLinks
    · simp only [hlb, ↓reduceDIte]
      have hlj : (⟨l, hlb⟩ : Λ.boxLinks) ≠ j := fun h => hj_not (congrArg Subtype.val h ▸ hl)
      exact Function.update_of_ne hlj v U
    · simp [hlb]
  have h1 : (⟨p.site, p.dir1⟩ : Link) ∈ plaquetteBoundaryLinks p := by
    unfold plaquetteBoundaryLinks; simp
  have h2 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ∈ plaquetteBoundaryLinks p := by
    unfold plaquetteBoundaryLinks; simp
  have h3 : (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ∈ plaquetteBoundaryLinks p := by
    unfold plaquetteBoundaryLinks; simp
  have h4 : (⟨p.site, p.dir2⟩ : Link) ∈ plaquetteBoundaryLinks p := by
    unfold plaquetteBoundaryLinks; simp
  unfold plaquetteStapleSU
  rw [hag _ h1, hag _ h2, hag _ h3, hag _ h4]

lemma integral_complex_re {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f μ) :
    ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re :=
  integral_re hf

lemma integral_complex_star {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℂ) :
    ∫ x, star (f x) ∂μ = star (∫ x, f x ∂μ) := by
  simpa only [Complex.star_def] using integral_conj (f := f) (μ := μ)

/-- Exact Haar integral of `u ↦ (Tr(A * u)).re` vanishes for every matrix `A` (`N ≥ 2`). -/
lemma integral_re_trace_mul_eq_zero {N : ℕ} (hN : 2 ≤ N) (A : Matrix (Fin N) (Fin N) ℂ) :
    ∫ u : SUN N, (Matrix.trace (A * u.1)).re ∂(sunHaarMeasure N) = 0 := by
  have hcont : Continuous (fun u : SUN N => Matrix.trace (A * u.1)) :=
    (continuous_const.mul continuous_subtype_val).matrix_trace
  have hint : Integrable (fun u : SUN N => Matrix.trace (A * u.1)) (sunHaarMeasure N) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_complex_re hint]
  have h0 := integral_trace_mul_left_right_eq_zero hN A 1
  simp only [Matrix.mul_one] at h0
  rw [h0, Complex.zero_re]

/-- Exact Haar `L²` norm identity:
    `∫ u, ‖Tr(A * u)‖² dμ_Haar = (1 / N) * (Tr(A * star A)).re`. -/
lemma integral_norm_sq_trace_mul {N : ℕ} (hN : 2 ≤ N) (A : Matrix (Fin N) (Fin N) ℂ) :
    ∫ u : SUN N, ‖Matrix.trace (A * u.1)‖ ^ 2 ∂(sunHaarMeasure N) =
      (1 / (N : ℝ)) * (Matrix.trace (A * star A)).re := by
  have hpt : ∀ u : SUN N, ‖Matrix.trace (A * u.1)‖ ^ 2 =
      (Matrix.trace (A * u.1) * Matrix.trace ((u⁻¹).1 * star A)).re := by
    intro u
    have hstar : star (Matrix.trace (A * u.1)) = Matrix.trace ((u⁻¹).1 * star A) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, ← inv_val]
    rw [← hstar, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hpt]
  have hcont : Continuous (fun u : SUN N => Matrix.trace (A * u.1) * Matrix.trace ((u⁻¹).1 * star A)) := by
    have h1 : Continuous (fun u : SUN N => Matrix.trace (A * u.1)) :=
      (continuous_const.mul continuous_subtype_val).matrix_trace
    have h2 : Continuous (fun u : SUN N => Matrix.trace ((u⁻¹).1 * star A)) :=
      ((continuous_subtype_val.comp (continuous_inv_sun N)).mul continuous_const).matrix_trace
    exact h1.mul h2
  have hint : Integrable (fun u : SUN N => Matrix.trace (A * u.1) * Matrix.trace ((u⁻¹).1 * star A))
      (sunHaarMeasure N) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_complex_re hint, sun_glue_trace (by omega) A (star A)]
  have hcast : ((1 / (N : ℂ)) * Matrix.trace (A * star A)).re =
      (1 / (N : ℝ)) * (Matrix.trace (A * star A)).re := by
    have h1 : (1 / (N : ℂ)) = (((1 / (N : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.re_ofReal_mul]
  exact hcast

/-- For `N ≥ 3`, the holomorphic second Haar moment `∫ u, (Tr(A * u))² dμ_Haar` vanishes. -/
lemma integral_sq_trace_mul_eq_zero {N : ℕ} (hN : 3 ≤ N) (A : Matrix (Fin N) (Fin N) ℂ) :
    ∫ u : SUN N, (Matrix.trace (A * u.1)) ^ 2 ∂(sunHaarMeasure N) = 0 := by
  have hfun : ∀ u : SUN N, (Matrix.trace (A * u.1)) ^ 2 =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
        (A a b * A c d) * (u.1 b a * u.1 d c) := by
    intro u
    rw [sq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hfun]
  have hint_prod : ∀ b a d c : Fin N,
      Integrable (fun u : SUN N => u.1 b a * u.1 d c) (sunHaarMeasure N) := fun b a d c =>
    ((continuous_entry (N := N) b a).mul (continuous_entry (N := N) d c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint : ∀ a b c d : Fin N,
      Integrable (fun u : SUN N => (A a b * A c d) * (u.1 b a * u.1 d c)) (sunHaarMeasure N) :=
    fun a b c d => (hint_prod b a d c).const_mul _
  rw [integral_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun b _ =>
      integrable_finsetSum Finset.univ fun c _ =>
        integrable_finsetSum Finset.univ fun d _ => hint a b c d]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_finsetSum Finset.univ fun b _ =>
    integrable_finsetSum Finset.univ fun c _ =>
      integrable_finsetSum Finset.univ fun d _ => hint a b c d]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [integral_finsetSum Finset.univ fun c _ =>
    integrable_finsetSum Finset.univ fun d _ => hint a b c d]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [integral_finsetSum Finset.univ fun d _ => hint a b c d]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [integral_const_mul, sun_holo_second_moment_zero N hN b a d c, mul_zero]

/-- Sharp Haar `L²` bound on `u ↦ (Tr((V₁ - V₀) * u)).re` for unitaries `V₀, V₁ ∈ SU(N)`:
    `∫ (Re Tr((V₁ - V₀) u))² ≤ 4` for `N = 2` and `≤ 2` for `N ≥ 3`. -/
lemma integral_sq_re_trace_diff_le {N : ℕ} (hN : 2 ≤ N) (V₀ V₁ : SUN N) :
    ∫ u : SUN N, (Matrix.trace ((V₁.1 - V₀.1) * u.1)).re ^ 2 ∂(sunHaarMeasure N) ≤
      if N = 2 then 4 else 2 := by
  set A : Matrix (Fin N) (Fin N) ℂ := V₁.1 - V₀.1
  have htr_le : (Matrix.trace (A * star A)).re ≤ 4 * (N : ℝ) := by
    have hV1 : V₁.1 * star V₁.1 = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_specialUnitaryGroup_iff).mp V₁.2).1
    have hV0 : V₀.1 * star V₀.1 = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_specialUnitaryGroup_iff).mp V₀.2).1
    have hprod : A * star A =
        (1 : Matrix (Fin N) (Fin N) ℂ) + 1 - (V₁ * V₀⁻¹).1 - star (V₁ * V₀⁻¹).1 := by
      dsimp only [A]
      rw [star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hV1, hV0]
      have h1 : (V₁ * V₀⁻¹).1 = V₁.1 * star V₀.1 := by rw [Submonoid.coe_mul, inv_val]
      have h2 : star (V₁ * V₀⁻¹).1 = V₀.1 * star V₁.1 := by
        rw [h1, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
          ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_star]
      rw [h2, h1]
      abel
    rw [hprod]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
      Complex.sub_re, Complex.add_re, Complex.natCast_re]
    have hstar_tr : (Matrix.trace (star (V₁ * V₀⁻¹).1)).re = (Matrix.trace (V₁ * V₀⁻¹).1).re := by
      rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [hstar_tr]
    have hbd := abs_le.mp (abs_re_trace_le_dim (V₁ * V₀⁻¹))
    linarith
  have hnorm_le4 : ∫ u : SUN N, ‖Matrix.trace (A * u.1)‖ ^ 2 ∂(sunHaarMeasure N) ≤ 4 := by
    rw [integral_norm_sq_trace_mul hN A]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    calc (1 / (N : ℝ)) * (Matrix.trace (A * star A)).re
        ≤ (1 / (N : ℝ)) * (4 * (N : ℝ)) := mul_le_mul_of_nonneg_left htr_le (by positivity)
      _ = 4 := by field_simp [hNpos.ne']
  have hcont_tr : Continuous (fun u : SUN N => Matrix.trace (A * u.1)) :=
    (continuous_const.mul continuous_subtype_val).matrix_trace
  split_ifs with hN2
  · calc ∫ u : SUN N, (Matrix.trace (A * u.1)).re ^ 2 ∂(sunHaarMeasure N)
        ≤ ∫ u : SUN N, ‖Matrix.trace (A * u.1)‖ ^ 2 ∂(sunHaarMeasure N) := by
          refine integral_mono
            (integrable_of_cont ((Complex.continuous_re.comp hcont_tr).pow 2))
            (integrable_of_cont (hcont_tr.norm.pow 2)) fun u => ?_
          have h := Complex.abs_re_le_norm (Matrix.trace (A * u.1))
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
          rwa [sq_abs] at hsq
      _ ≤ 4 := hnorm_le4
  · have hN3 : 3 ≤ N := by omega
    have hident : ∀ u : SUN N,
        (Matrix.trace (A * u.1)).re ^ 2 =
          (1 / 2 : ℝ) * (‖Matrix.trace (A * u.1)‖ ^ 2 + ((Matrix.trace (A * u.1)) ^ 2).re) := by
      intro u
      set z : ℂ := Matrix.trace (A * u.1)
      have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
        rw [sq, Complex.mul_re]; ring
      rw [h1, h2]; ring
    simp_rw [hident]
    have hint_n : Integrable (fun u : SUN N => ‖Matrix.trace (A * u.1)‖ ^ 2) (sunHaarMeasure N) :=
      integrable_of_cont (hcont_tr.norm.pow 2)
    have hint_r : Integrable (fun u : SUN N => ((Matrix.trace (A * u.1)) ^ 2).re) (sunHaarMeasure N) :=
      integrable_of_cont (Complex.continuous_re.comp (hcont_tr.pow 2))
    rw [integral_const_mul, integral_add hint_n hint_r]
    have hsq0 : ∫ u : SUN N, ((Matrix.trace (A * u.1)) ^ 2).re ∂(sunHaarMeasure N) = 0 := by
      have hint_sq : Integrable (fun u : SUN N => (Matrix.trace (A * u.1)) ^ 2) (sunHaarMeasure N) :=
        (hcont_tr.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_complex_re hint_sq, integral_sq_trace_mul_eq_zero hN3 A, Complex.zero_re]
    rw [hsq0, add_zero]
    linarith

/-- Smooth 1D interpolation bound on `SU(N)`:
    given continuous `H₀, H₁, h : SUN N → ℝ` with `∫ H₀ = ∫ H₁ = 0`, `|H₀|, |H₁| ≤ M_H`,
    `∀ u₁ u₂, |h u₁ - h u₂| ≤ osc_h`, and `∫ (H₁ - H₀)² ≤ V`, the normalized tilted
    expectation difference satisfies `|E₁[h] - E₀[h]| ≤ (1 / 2) * osc_h * exp (M_H / 2) * √V`. -/
lemma abs_haar_tilted_diff_le_of_L2 {N : ℕ}
    {H₀ H₁ h : SUN N → ℝ}
    (hH₀_cont : Continuous H₀) (hH₁_cont : Continuous H₁) (hh_cont : Continuous h)
    {M_H osc_h σ : ℝ} (hMH : 0 ≤ M_H) (hosc_nn : 0 ≤ osc_h) (hσ : 0 ≤ σ)
    (hH₀_zero : ∫ u : SUN N, H₀ u ∂(sunHaarMeasure N) = 0)
    (hH₁_zero : ∫ u : SUN N, H₁ u ∂(sunHaarMeasure N) = 0)
    (hH₀_bdd : ∀ u, |H₀ u| ≤ M_H) (hH₁_bdd : ∀ u, |H₁ u| ≤ M_H)
    (hh_osc : ∀ u₁ u₂, |h u₁ - h u₂| ≤ osc_h)
    (hL2 : ∫ u : SUN N, (H₁ u - H₀ u) ^ 2 ∂(sunHaarMeasure N) ≤ σ ^ 2) :
    |(∫ u, Real.exp (H₁ u) ∂(sunHaarMeasure N))⁻¹ *
        (∫ u, Real.exp (H₁ u) * h u ∂(sunHaarMeasure N)) -
     (∫ u, Real.exp (H₀ u) ∂(sunHaarMeasure N))⁻¹ *
        (∫ u, Real.exp (H₀ u) * h u ∂(sunHaarMeasure N))| ≤
      (1 / 2 : ℝ) * osc_h * Real.exp (M_H / 2) * σ := by
  let μ := sunHaarMeasure N
  let ΔH : SUN N → ℝ := fun u => H₁ u - H₀ u
  have hΔH_cont : Continuous ΔH := hH₁_cont.sub hH₀_cont
  let Ht : ℝ → SUN N → ℝ := fun t u => H₀ u + t * ΔH u
  let Num : ℝ → ℝ := fun t => ∫ u, Real.exp (Ht t u) * h u ∂μ
  let Den : ℝ → ℝ := fun t => ∫ u, Real.exp (Ht t u) ∂μ
  let Φ : ℝ → ℝ := fun t => Num t / Den t
  have hDen_pos : ∀ t : ℝ, 0 < Den t := fun t => by
    have hcont : Continuous (fun u : SUN N => Real.exp (Ht t u)) :=
      Real.continuous_exp.comp (hH₀_cont.add (continuous_const.mul hΔH_cont))
    obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have hpos : 0 < Real.exp (Ht t u₀) := Real.exp_pos _
    have hle : ∫ _u, Real.exp (Ht t u₀) ∂μ ≤ Den t :=
      integral_mono (integrable_const _) (integrable_of_cont hcont) fun u => hmin (Set.mem_univ u)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le hpos hle
  -- Bound on `h` and `ΔH` on compact `SUN N`
  obtain ⟨Mh, hMh⟩ := bounded_of_continuous_compact hh_cont
  have hMh_nn : 0 ≤ Mh := le_trans (abs_nonneg _) (hMh 1)
  have hΔH_bdd : ∀ u : SUN N, |ΔH u| ≤ 2 * M_H := fun u => by
    calc |H₁ u - H₀ u| ≤ |H₁ u| + |H₀ u| := abs_sub _ _
      _ ≤ M_H + M_H := add_le_add (hH₁_bdd u) (hH₀_bdd u)
      _ = 2 * M_H := by ring
  -- Differentiate `Num` and `Den` on `[0, 1]`
  have hderiv_Φ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ dΦ : ℝ, HasDerivAt Φ dΦ t ∧ |dΦ| ≤ (1 / 2 : ℝ) * osc_h * Real.exp (M_H / 2) * σ := by
    intro t ht
    have hs : Set.Ioo (-1 : ℝ) 2 ∈ nhds t := Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    -- Derivative of `Den`
    have hD_deriv : HasDerivAt Den (∫ u, Real.exp (Ht t u) * ΔH u ∂μ) t := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun s u => Real.exp (Ht s u))
        (F' := fun s u => Real.exp (Ht s u) * ΔH u)
        (bound := fun _ => Real.exp (5 * M_H) * (2 * M_H))
        hs ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
      · exact Filter.Eventually.of_forall fun s =>
          (Real.continuous_exp.comp (hH₀_cont.add (continuous_const.mul hΔH_cont))).aestronglyMeasurable
      · exact integrable_of_cont (Real.continuous_exp.comp (hH₀_cont.add (continuous_const.mul hΔH_cont)))
      · exact ((Real.continuous_exp.comp (hH₀_cont.add (continuous_const.mul hΔH_cont))).mul
          hΔH_cont).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun u s hs_mem => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hHt_le : Ht s u ≤ 5 * M_H := by
          have hs_abs : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
          have h1 : |H₀ u| ≤ M_H := hH₀_bdd u
          have h2 : |ΔH u| ≤ 2 * M_H := hΔH_bdd u
          have h3 : |s * ΔH u| ≤ 4 * M_H := by
            rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (ΔH u)]
          linarith [le_abs_self (H₀ u), le_abs_self (s * ΔH u)]
        exact mul_le_mul (Real.exp_le_exp.mpr hHt_le) (hΔH_bdd u) (abs_nonneg _) (Real.exp_pos _).le
      · refine Filter.Eventually.of_forall fun u s _ => ?_
        have hlin : HasDerivAt (fun x : ℝ => H₀ u + x * ΔH u) (ΔH u) s := by
          simpa using ((hasDerivAt_id s).mul_const (ΔH u)).const_add (H₀ u)
        simpa [Ht] using hlin.exp
    -- Derivative of `Num`
    have hN_deriv : HasDerivAt Num (∫ u, (Real.exp (Ht t u) * ΔH u) * h u ∂μ) t := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
        (F := fun s u => Real.exp (Ht s u) * h u)
        (F' := fun s u => (Real.exp (Ht s u) * ΔH u) * h u)
        (bound := fun _ => Real.exp (5 * M_H) * (2 * M_H) * Mh)
        hs ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
      · exact Filter.Eventually.of_forall fun s =>
          ((Real.continuous_exp.comp (hH₀_cont.add (continuous_const.mul hΔH_cont))).mul
            hh_cont).aestronglyMeasurable
      · exact integrable_of_cont
          ((Real.continuous_exp.comp (hH₀_cont.add (continuous_const.mul hΔH_cont))).mul hh_cont)
      · exact (((Real.continuous_exp.comp (hH₀_cont.add (continuous_const.mul hΔH_cont))).mul
            hΔH_cont).mul hh_cont).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun u s hs_mem => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hHt_le : Ht s u ≤ 5 * M_H := by
          have hs_abs : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
          have h1 : |H₀ u| ≤ M_H := hH₀_bdd u
          have h2 : |ΔH u| ≤ 2 * M_H := hΔH_bdd u
          have h3 : |s * ΔH u| ≤ 4 * M_H := by
            rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (ΔH u)]
          linarith [le_abs_self (H₀ u), le_abs_self (s * ΔH u)]
        have h12 : Real.exp (Ht s u) * |ΔH u| ≤ Real.exp (5 * M_H) * (2 * M_H) :=
          mul_le_mul (Real.exp_le_exp.mpr hHt_le) (hΔH_bdd u) (abs_nonneg _) (Real.exp_pos _).le
        exact mul_le_mul h12 (hMh u) (abs_nonneg _) (by positivity)
      · refine Filter.Eventually.of_forall fun u s _ => ?_
        have hlin : HasDerivAt (fun x : ℝ => H₀ u + x * ΔH u) (ΔH u) s := by
          simpa using ((hasDerivAt_id s).mul_const (ΔH u)).const_add (H₀ u)
        simpa [Ht] using (hlin.exp).mul_const (h u)
    have hΦ_deriv := hN_deriv.div hD_deriv (hDen_pos t).ne'
    refine ⟨_, hΦ_deriv, ?_⟩
    -- Express the quotient derivative as `Cov_{p_t}(h, ΔH)`
    let pt : SUN N → ℝ := fun u => (Den t)⁻¹ * Real.exp (Ht t u)
    have hHt_cont : Continuous (Ht t) := hH₀_cont.add (continuous_const.mul hΔH_cont)
    have hpt_cont : Continuous pt := continuous_const.mul (Real.continuous_exp.comp hHt_cont)
    have hpt_nn : ∀ u, 0 ≤ pt u := fun u => mul_nonneg (inv_nonneg.mpr (hDen_pos t).le) (Real.exp_pos _).le
    have hpt_int : ∫ u, pt u ∂μ = 1 := by
      simp only [pt, integral_const_mul]
      exact inv_mul_cancel₀ (hDen_pos t).ne'
    -- Jensen bound `Den t ≥ 1` since `∫ Ht t = 0`
    have hHt_zero : ∫ u, Ht t u ∂μ = 0 := by
      have heq : (fun u => Ht t u) = fun u => (1 - t) * H₀ u + t * H₁ u := by
        funext u; dsimp only [Ht, ΔH]; ring
      rw [heq, integral_add ((integrable_of_cont hH₀_cont).const_mul _)
        ((integrable_of_cont hH₁_cont).const_mul _), integral_const_mul, integral_const_mul,
        hH₀_zero, hH₁_zero]
      ring
    have hDen_ge1 : 1 ≤ Den t := by
      calc (1 : ℝ) = ∫ u, (1 + Ht t u) ∂μ := by
            rw [integral_add (integrable_const _) (integrable_of_cont hHt_cont),
              integral_const, probReal_univ, one_smul, hHt_zero, add_zero]
        _ ≤ ∫ u, Real.exp (Ht t u) ∂μ :=
            integral_mono ((integrable_const _).add (integrable_of_cont hHt_cont))
              (integrable_of_cont (Real.continuous_exp.comp hHt_cont))
              fun u => by linarith [Real.add_one_le_exp (Ht t u)]
    -- Density upper bound `pt u ≤ exp M_H` for `t ∈ [0, 1]`
    have hpt_le : ∀ u, pt u ≤ Real.exp M_H := fun u => by
      have hHt_le : Ht t u ≤ M_H := by
        have hconv : Ht t u = (1 - t) * H₀ u + t * H₁ u := by dsimp only [Ht, ΔH]; ring
        rw [hconv]
        have h1 : H₀ u ≤ M_H := le_trans (le_abs_self _) (hH₀_bdd u)
        have h2 : H₁ u ≤ M_H := le_trans (le_abs_self _) (hH₁_bdd u)
        nlinarith [ht.1, ht.2]
      calc pt u = (Den t)⁻¹ * Real.exp (Ht t u) := rfl
        _ ≤ 1 * Real.exp M_H :=
            mul_le_mul (inv_le_one_of_one_le₀ hDen_ge1) (Real.exp_le_exp.mpr hHt_le)
              (Real.exp_pos _).le zero_le_one
        _ = Real.exp M_H := one_mul _
    -- Midpoint shift for Popoviciu variance bound on `h`
    obtain ⟨u_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh_cont.continuousOn
    obtain ⟨u_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh_cont.continuousOn
    set mid : ℝ := (h u_min + h u_max) / 2
    have hmid_le : ∀ u : SUN N, |h u - mid| ≤ osc_h / 2 := fun u => by
      have hlo : h u_min ≤ h u := hmin (Set.mem_univ u)
      have hhi : h u ≤ h u_max := hmax (Set.mem_univ u)
      have hd : h u_max - h u_min ≤ osc_h := by
        have := hh_osc u_max u_min
        rwa [abs_of_nonneg (sub_nonneg.mpr (le_trans hlo hhi))] at this
      dsimp only [mid]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    -- Rewrite quotient derivative as `∫ pt u * ((h u - mid) * ΔH u) - (∫ pt u * (h u - mid)) * (∫ pt u * ΔH u)`
    set μh : ℝ := ∫ u, pt u * (h u - mid) ∂μ
    set μΔ : ℝ := ∫ u, pt u * ΔH u ∂μ
    have hderiv_eq :
        ((∫ u, (Real.exp (Ht t u) * ΔH u) * h u ∂μ) * Den t -
          Num t * (∫ u, Real.exp (Ht t u) * ΔH u ∂μ)) / Den t ^ 2 =
        ∫ u, pt u * ((h u - mid - μh) * (ΔH u - μΔ)) ∂μ := by
      have hInt_pt_h : ∫ u, pt u * h u ∂μ = Num t / Den t := by
        simp only [pt, mul_assoc, integral_const_mul, div_eq_inv_mul]; rfl
      have hInt_pt_Δ : μΔ = (∫ u, Real.exp (Ht t u) * ΔH u ∂μ) / Den t := by
        simp only [μΔ, pt, mul_assoc, integral_const_mul, div_eq_inv_mul]
      have hInt_pt_hΔ : ∫ u, pt u * (h u * ΔH u) ∂μ =
          (∫ u, (Real.exp (Ht t u) * ΔH u) * h u ∂μ) / Den t := by
        have hf : (fun u => pt u * (h u * ΔH u)) =
            fun u => (Den t)⁻¹ * ((Real.exp (Ht t u) * ΔH u) * h u) := by
          funext u; dsimp only [pt]; ring
        rw [hf, integral_const_mul, div_eq_inv_mul]
      have hμh_eq : μh = Num t / Den t - mid := by
        have hf : (fun u => pt u * (h u - mid)) = fun u => pt u * h u - mid * pt u := by
          funext u; ring
        have hi1 : Integrable (fun u => pt u * h u) μ := integrable_of_cont (hpt_cont.mul hh_cont)
        have hi2 : Integrable (fun u => mid * pt u) μ := integrable_of_cont (continuous_const.mul hpt_cont)
        dsimp only [μh]
        rw [hf, integral_sub hi1 hi2, integral_const_mul, hpt_int, hInt_pt_h, mul_one]
      have hexp_int : ∫ u, pt u * ((h u - mid - μh) * (ΔH u - μΔ)) ∂μ =
          (∫ u, pt u * (h u * ΔH u) ∂μ) - (Num t / Den t) * μΔ := by
        have hrew : (fun u => pt u * ((h u - mid - μh) * (ΔH u - μΔ))) =
            fun u => (pt u * (h u * ΔH u) - (mid + μh) * (pt u * ΔH u)) -
              (μΔ * (pt u * h u) - (mid + μh) * μΔ * pt u) := by
          funext u; ring
        have hi1 : Integrable (fun u => pt u * (h u * ΔH u)) μ :=
          integrable_of_cont (hpt_cont.mul (hh_cont.mul hΔH_cont))
        have hi2 : Integrable (fun u => (mid + μh) * (pt u * ΔH u)) μ :=
          integrable_of_cont (continuous_const.mul (hpt_cont.mul hΔH_cont))
        have hi3 : Integrable (fun u => μΔ * (pt u * h u)) μ :=
          integrable_of_cont (continuous_const.mul (hpt_cont.mul hh_cont))
        have hi4 : Integrable (fun u => (mid + μh) * μΔ * pt u) μ :=
          integrable_of_cont (continuous_const.mul hpt_cont)
        have hi12 : Integrable (fun u => pt u * (h u * ΔH u) - (mid + μh) * (pt u * ΔH u)) μ := hi1.sub hi2
        have hi34 : Integrable (fun u => μΔ * (pt u * h u) - (mid + μh) * μΔ * pt u) μ := hi3.sub hi4
        rw [hrew, integral_sub hi12 hi34, integral_sub hi1 hi2, integral_sub hi3 hi4,
          integral_const_mul, integral_const_mul, integral_const_mul,
          hInt_pt_h, hpt_int, mul_one]
        change (∫ u, pt u * (h u * ΔH u) ∂μ) - (mid + μh) * μΔ -
            (μΔ * (Num t / Den t) - (mid + μh) * μΔ) = _
        rw [hμh_eq]; ring
      rw [hexp_int, hInt_pt_hΔ, hInt_pt_Δ]
      field_simp [(hDen_pos t).ne']
    rw [hderiv_eq]
    -- Apply weighted Cauchy–Schwarz
    have hcs := sq_integral_weighted_mul_le (ν := μ) (p := pt)
      (X := fun u => h u - mid - μh) (Y := fun u => ΔH u - μΔ) hpt_nn
      (integrable_of_cont (hpt_cont.mul (((hh_cont.sub continuous_const).sub continuous_const).pow 2)))
      (integrable_of_cont (hpt_cont.mul
        (((hh_cont.sub continuous_const).sub continuous_const).mul (hΔH_cont.sub continuous_const))))
      (integrable_of_cont (hpt_cont.mul ((hΔH_cont.sub continuous_const).pow 2)))
    have hVar_h : ∫ u, pt u * (h u - mid - μh) ^ 2 ∂μ ≤ (osc_h / 2) ^ 2 := by
      have hexp : ∫ u, pt u * (h u - mid - μh) ^ 2 ∂μ =
          (∫ u, pt u * (h u - mid) ^ 2 ∂μ) - μh ^ 2 := by
        have hrew : (fun u => pt u * (h u - mid - μh) ^ 2) =
            fun u => (pt u * (h u - mid) ^ 2 - (2 * μh) * (pt u * (h u - mid))) + μh ^ 2 * pt u := by
          funext u; ring
        have hi1 : Integrable (fun u => pt u * (h u - mid) ^ 2) μ :=
          integrable_of_cont (hpt_cont.mul ((hh_cont.sub continuous_const).pow 2))
        have hi2 : Integrable (fun u => (2 * μh) * (pt u * (h u - mid))) μ :=
          integrable_of_cont (continuous_const.mul (hpt_cont.mul (hh_cont.sub continuous_const)))
        have hi3 : Integrable (fun u => μh ^ 2 * pt u) μ :=
          integrable_of_cont (continuous_const.mul hpt_cont)
        have hi12 : Integrable (fun u => pt u * (h u - mid) ^ 2 - (2 * μh) * (pt u * (h u - mid))) μ := hi1.sub hi2
        rw [hrew, integral_add hi12 hi3, integral_sub hi1 hi2,
          integral_const_mul, integral_const_mul, hpt_int, mul_one]
        change (∫ u, pt u * (h u - mid) ^ 2 ∂μ) - 2 * μh * μh + μh ^ 2 = _
        ring
      have hsq_le : ∫ u, pt u * (h u - mid) ^ 2 ∂μ ≤ (osc_h / 2) ^ 2 := by
        calc ∫ u, pt u * (h u - mid) ^ 2 ∂μ
            ≤ ∫ u, pt u * (osc_h / 2) ^ 2 ∂μ := by
              refine integral_mono
                (integrable_of_cont (hpt_cont.mul ((hh_cont.sub continuous_const).pow 2)))
                (integrable_of_cont (hpt_cont.mul continuous_const)) fun u => ?_
              refine mul_le_mul_of_nonneg_left ?_ (hpt_nn u)
              have := pow_le_pow_left₀ (abs_nonneg _) (hmid_le u) 2
              rwa [sq_abs] at this
          _ = (osc_h / 2) ^ 2 := by rw [integral_mul_const, hpt_int, one_mul]
      linarith [sq_nonneg μh]
    have hVar_Δ : ∫ u, pt u * (ΔH u - μΔ) ^ 2 ∂μ ≤ Real.exp M_H * σ ^ 2 := by
      have hexp : ∫ u, pt u * (ΔH u - μΔ) ^ 2 ∂μ =
          (∫ u, pt u * (ΔH u) ^ 2 ∂μ) - μΔ ^ 2 := by
        have hrew : (fun u => pt u * (ΔH u - μΔ) ^ 2) =
            fun u => (pt u * (ΔH u) ^ 2 - (2 * μΔ) * (pt u * ΔH u)) + μΔ ^ 2 * pt u := by
          funext u; ring
        have hi1 : Integrable (fun u => pt u * (ΔH u) ^ 2) μ :=
          integrable_of_cont (hpt_cont.mul (hΔH_cont.pow 2))
        have hi2 : Integrable (fun u => (2 * μΔ) * (pt u * ΔH u)) μ :=
          integrable_of_cont (continuous_const.mul (hpt_cont.mul hΔH_cont))
        have hi3 : Integrable (fun u => μΔ ^ 2 * pt u) μ :=
          integrable_of_cont (continuous_const.mul hpt_cont)
        have hi12 : Integrable (fun u => pt u * (ΔH u) ^ 2 - (2 * μΔ) * (pt u * ΔH u)) μ := hi1.sub hi2
        rw [hrew, integral_add hi12 hi3, integral_sub hi1 hi2,
          integral_const_mul, integral_const_mul, hpt_int, mul_one]
        change (∫ u, pt u * (ΔH u) ^ 2 ∂μ) - 2 * μΔ * μΔ + μΔ ^ 2 = _
        ring
      have hsq_le : ∫ u, pt u * (ΔH u) ^ 2 ∂μ ≤ Real.exp M_H * σ ^ 2 := by
        calc ∫ u, pt u * (ΔH u) ^ 2 ∂μ
            ≤ ∫ u, Real.exp M_H * (ΔH u) ^ 2 ∂μ :=
              integral_mono (integrable_of_cont (hpt_cont.mul (hΔH_cont.pow 2)))
                (integrable_of_cont (continuous_const.mul (hΔH_cont.pow 2))) fun u =>
                  mul_le_mul_of_nonneg_right (hpt_le u) (sq_nonneg _)
          _ = Real.exp M_H * ∫ u, (ΔH u) ^ 2 ∂μ := integral_const_mul _ _
          _ ≤ Real.exp M_H * σ ^ 2 := mul_le_mul_of_nonneg_left hL2 (Real.exp_pos _).le
      linarith [sq_nonneg μΔ]
    have hsq_bound :
        |∫ u, pt u * ((h u - mid - μh) * (ΔH u - μΔ)) ∂μ| ^ 2 ≤
          ((1 / 2 : ℝ) * osc_h * Real.exp (M_H / 2) * σ) ^ 2 := by
      rw [sq_abs]
      have hprod : (∫ u, pt u * (h u - mid - μh) ^ 2 ∂μ) *
          (∫ u, pt u * (ΔH u - μΔ) ^ 2 ∂μ) ≤
          (osc_h / 2) ^ 2 * (Real.exp M_H * σ ^ 2) :=
        mul_le_mul hVar_h hVar_Δ
          (integral_nonneg fun u => mul_nonneg (hpt_nn u) (sq_nonneg _)) (sq_nonneg _)
      have heq : (osc_h / 2) ^ 2 * (Real.exp M_H * σ ^ 2) =
          ((1 / 2 : ℝ) * osc_h * Real.exp (M_H / 2) * σ) ^ 2 := by
        have hexp_sq : Real.exp (M_H / 2) ^ 2 = Real.exp M_H := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc (osc_h / 2) ^ 2 * (Real.exp M_H * σ ^ 2)
            = (1 / 2 : ℝ) ^ 2 * osc_h ^ 2 * Real.exp (M_H / 2) ^ 2 * σ ^ 2 := by
              rw [hexp_sq]; ring
          _ = _ := by ring
      linarith
    exact le_of_sq_le_sq' (abs_nonneg _) (by positivity) hsq_bound
  -- Apply Mean Value Theorem on `[0, 1]`
  choose dΦ hdΦ_deriv hdΦ_bound using fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => hderiv_Φ t ht
  let dΦ' : ℝ → ℝ := fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then dΦ t ht else 0
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Φ) (f' := dΦ') (s := Set.Icc (0 : ℝ) 1)
    (C := (1 / 2 : ℝ) * osc_h * Real.exp (M_H / 2) * σ)
    (fun t ht => by
      have : dΦ' t = dΦ t ht := by dsimp only [dΦ']; split_ifs; rfl
      rw [this]
      exact (hdΦ_deriv t ht).hasDerivWithinAt)
    (fun t ht => by
      have : dΦ' t = dΦ t ht := by dsimp only [dΦ']; split_ifs; rfl
      rw [this, Real.norm_eq_abs]
      exact hdΦ_bound t ht)
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hΦ1 : Φ 1 = (∫ u, Real.exp (H₁ u) ∂μ)⁻¹ * (∫ u, Real.exp (H₁ u) * h u ∂μ) := by
    simp only [Φ, Num, Den, Ht, ΔH, one_mul, add_sub_cancel, div_eq_inv_mul]
  have hΦ0 : Φ 0 = (∫ u, Real.exp (H₀ u) ∂μ)⁻¹ * (∫ u, Real.exp (H₀ u) * h u ∂μ) := by
    simp only [Φ, Num, Den, Ht, zero_mul, add_zero, div_eq_inv_mul]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one, hΦ1, hΦ0] at hmvt
  exact hmvt

/-- Haar-`L²` sharpened 4D Dobrushin matrix:
    `C_Haar(i, j) = (1 / 2) * c_N * β * exp (3 * β)` if `j ∈ linkNeighbors i`, else `0`. -/
def haarDobrushinMatrix (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (i j : Λ.boxLinks) : ℝ :=
  let cN : ℝ := if N = 2 then 1 else Real.sqrt 2 / (N : ℝ)
  if j.1 ∈ linkNeighbors i.1 then (1 / 2 : ℝ) * cN * β * Real.exp (3 * β) else 0

/-- Sharpened off-diagonal oscillation bound for `singleLinkKernel` using Haar `L²` variance. -/
theorem oscAt_singleLinkKernel_other_haarL2 {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : SymmetricBox) {i j : Λ.boxLinks} (hne : j ≠ i)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f) :
    oscAt j (singleLinkKernel β Λ i f) ≤
      oscAt j f + haarDobrushinMatrix N β Λ i j * oscAt i f := by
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
  -- Split `Π_i f U - Π_i f U'` into `(h₁ - h₂)` term plus Haar-`L²` density-tilting term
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
      have hi1 : Integrable (fun u => w₁ u * h₁ u) (sunHaarMeasure N) :=
        integrable_of_cont (hw₁_cont.mul hh₁_cont)
      have hi2 : Integrable (fun u => w₁ u * h₂ u) (sunHaarMeasure N) :=
        integrable_of_cont (hw₁_cont.mul hh₂_cont)
      rw [hfun, integral_sub hi1 hi2]
    rw [hsub]; ring
  -- Term 1: `≤ oscAt j f`
  have hterm1 :
      |(singleLinkZ β Λ i U)⁻¹ * ∫ u, w₁ u * (h₁ u - h₂ u) ∂(sunHaarMeasure N)| ≤ oscAt j f := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hZ₁_pos)]
    have hcomm_upd : ∀ u : SUN N, Function.update U' i u = Function.update (Function.update U i u) j v :=
      fun u => (Function.update_comm hne.symm u v U).symm
    have hnum : |∫ u, w₁ u * (h₁ u - h₂ u) ∂(sunHaarMeasure N)| ≤
        singleLinkZ β Λ i U * oscAt j f := by
      calc |∫ u, w₁ u * (h₁ u - h₂ u) ∂(sunHaarMeasure N)|
          ≤ ∫ u, |w₁ u * (h₁ u - h₂ u)| ∂(sunHaarMeasure N) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u => w₁ u * (h₁ u - h₂ u))
        _ ≤ ∫ u, w₁ u * oscAt j f ∂(sunHaarMeasure N) := by
            refine integral_mono
              (integrable_of_cont (hw₁_cont.mul (hh₁_cont.sub hh₂_cont)).abs)
              (integrable_of_cont (hw₁_cont.mul continuous_const)) fun u => ?_
            rw [abs_mul, abs_of_pos (singleLinkWeight_pos β Λ i U u)]
            refine mul_le_mul_of_nonneg_left ?_ (singleLinkWeight_pos β Λ i U u).le
            simp only [h₁, h₂, hcomm_upd u]
            exact abs_sub_update_le_oscAt j hf_bdd (Function.update U i u) v
        _ = singleLinkZ β Λ i U * oscAt j f := by rw [integral_mul_const]; rfl
    calc (singleLinkZ β Λ i U)⁻¹ * |∫ u, w₁ u * (h₁ u - h₂ u) ∂(sunHaarMeasure N)|
        ≤ (singleLinkZ β Λ i U)⁻¹ * (singleLinkZ β Λ i U * oscAt j f) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZ₁_pos.le)
      _ = oscAt j f := by field_simp [hZ₁_pos.ne']
  -- Term 2: Haar-`L²` tilted expectation bound
  have hterm2 :
      |(singleLinkZ β Λ i U)⁻¹ * (∫ u, w₁ u * h₂ u ∂(sunHaarMeasure N)) -
       (singleLinkZ β Λ i U')⁻¹ * (∫ u, w₂ u * h₂ u ∂(sunHaarMeasure N))| ≤
        haarDobrushinMatrix N β Λ i j * oscAt i f := by
    unfold haarDobrushinMatrix
    by_cases hnbr : j.1 ∈ linkNeighbors i.1
    · simp only [hnbr, ↓reduceIte]
      set cN : ℝ := if N = 2 then 1 else Real.sqrt 2 / (N : ℝ)
      have hcN_nn : 0 ≤ cN := by
        dsimp only [cN]; split_ifs <;> positivity
      set P_i := Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p)
      have hPi_card : P_i.card ≤ 6 := by
        have hsub : P_i ⊆ touchingPlaquettes Λ i.1 := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpB, hpi⟩
          exact Finset.mem_filter.mpr ⟨hpB, (mem_plaquetteBoundaryLinks_iff_touches p i.1).mp hpi⟩
        exact le_trans (Finset.card_le_card hsub) (card_touchingPlaquettes_le_six Λ i.1)
      let H₀ : SUN N → ℝ := fun u =>
        (β / (N : ℝ)) * ∑ p ∈ P_i, (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re
      let H₁ : SUN N → ℝ := fun u =>
        (β / (N : ℝ)) * ∑ p ∈ P_i, (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U') i.1 p).1 * u.1)).re
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      -- Relate `w₁, w₂` to `exp (-β * |P_i|) * exp (H₀ / H₁)`
      have hw1_eq : ∀ u : SUN N, w₁ u = Real.exp (-β * (P_i.card : ℝ)) * Real.exp (H₀ u) := fun u => by
        dsimp only [w₁, singleLinkWeight, plaqSetWeight, wilsonAction, H₀]
        rw [← Real.exp_add]
        congr 1
        have hsum : ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p =
            (P_i.card : ℝ) - (1 / (N : ℝ)) *
              ∑ p ∈ P_i, (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re := by
          have hrew : ∀ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p =
              1 - (1 / (N : ℝ)) * (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re :=
            fun p hp => by
              unfold wilsonPlaquetteDensity
              rw [re_trace_plaquetteHolonomy_update U i u p (Finset.mem_filter.mp hp).2]
          rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, ← Finset.mul_sum]
        rw [hsum]; ring
      have hw2_eq : ∀ u : SUN N, w₂ u = Real.exp (-β * (P_i.card : ℝ)) * Real.exp (H₁ u) := fun u => by
        dsimp only [w₂, singleLinkWeight, plaqSetWeight, wilsonAction, H₁]
        rw [← Real.exp_add]
        congr 1
        have hsum : ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U' i u)) p =
            (P_i.card : ℝ) - (1 / (N : ℝ)) *
              ∑ p ∈ P_i, (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U') i.1 p).1 * u.1)).re := by
          have hrew : ∀ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U' i u)) p =
              1 - (1 / (N : ℝ)) * (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U') i.1 p).1 * u.1)).re :=
            fun p hp => by
              unfold wilsonPlaquetteDensity
              rw [re_trace_plaquetteHolonomy_update U' i u p (Finset.mem_filter.mp hp).2]
          rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, ← Finset.mul_sum]
        rw [hsum]; ring
      -- Cancel constant factor `exp (-β * |P_i|)`
      have hcancel_ratio :
          (singleLinkZ β Λ i U)⁻¹ * (∫ u, w₁ u * h₂ u ∂(sunHaarMeasure N)) -
          (singleLinkZ β Λ i U')⁻¹ * (∫ u, w₂ u * h₂ u ∂(sunHaarMeasure N)) =
          -((∫ u, Real.exp (H₁ u) ∂(sunHaarMeasure N))⁻¹ *
              (∫ u, Real.exp (H₁ u) * h₂ u ∂(sunHaarMeasure N)) -
            (∫ u, Real.exp (H₀ u) ∂(sunHaarMeasure N))⁻¹ *
              (∫ u, Real.exp (H₀ u) * h₂ u ∂(sunHaarMeasure N))) := by
        set c : ℝ := Real.exp (-β * (P_i.card : ℝ))
        have hc_ne : c ≠ 0 := (Real.exp_pos _).ne'
        have hZ1 : singleLinkZ β Λ i U = c * ∫ u, Real.exp (H₀ u) ∂(sunHaarMeasure N) := by
          change ∫ u, w₁ u ∂(sunHaarMeasure N) = _
          simp_rw [hw1_eq]; exact integral_const_mul c _
        have hZ2 : singleLinkZ β Λ i U' = c * ∫ u, Real.exp (H₁ u) ∂(sunHaarMeasure N) := by
          change ∫ u, w₂ u ∂(sunHaarMeasure N) = _
          simp_rw [hw2_eq]; exact integral_const_mul c _
        have hN1 : ∫ u, w₁ u * h₂ u ∂(sunHaarMeasure N) =
            c * ∫ u, Real.exp (H₀ u) * h₂ u ∂(sunHaarMeasure N) := by
          have : (fun u => w₁ u * h₂ u) = fun u => c * (Real.exp (H₀ u) * h₂ u) := by
            funext u; rw [hw1_eq u]; ring
          rw [this, integral_const_mul]
        have hN2 : ∫ u, w₂ u * h₂ u ∂(sunHaarMeasure N) =
            c * ∫ u, Real.exp (H₁ u) * h₂ u ∂(sunHaarMeasure N) := by
          have : (fun u => w₂ u * h₂ u) = fun u => c * (Real.exp (H₁ u) * h₂ u) := by
            funext u; rw [hw2_eq u]; ring
          rw [this, integral_const_mul]
        rw [hZ1, hZ2, hN1, hN2, mul_inv, mul_inv]
        field_simp [hc_ne]
        ring
      rw [hcancel_ratio, abs_neg]
      -- Check continuity, zero mean, `|H| ≤ 6 β`, and `L²` bound on `H₁ - H₀`
      have hH₀_cont : Continuous H₀ :=
        continuous_const.mul (continuous_finsetSum P_i fun p _ =>
          Complex.continuous_re.comp ((continuous_const.mul continuous_subtype_val).matrix_trace))
      have hH₁_cont : Continuous H₁ :=
        continuous_const.mul (continuous_finsetSum P_i fun p _ =>
          Complex.continuous_re.comp ((continuous_const.mul continuous_subtype_val).matrix_trace))
      have hH₀_zero : ∫ u : SUN N, H₀ u ∂(sunHaarMeasure N) = 0 := by
        dsimp only [H₀]
        have hint_p : ∀ p ∈ P_i, Integrable
            (fun u : SUN N => (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re)
            (sunHaarMeasure N) := fun p _ =>
          integrable_of_cont (Complex.continuous_re.comp ((continuous_const.mul continuous_subtype_val).matrix_trace))
        rw [integral_const_mul, integral_finsetSum P_i hint_p]
        have h0 : ∑ p ∈ P_i, ∫ u : SUN N,
            (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re
            ∂(sunHaarMeasure N) = 0 :=
          Finset.sum_eq_zero fun p _ => integral_re_trace_mul_eq_zero hN _
        rw [h0, mul_zero]
      have hH₁_zero : ∫ u : SUN N, H₁ u ∂(sunHaarMeasure N) = 0 := by
        dsimp only [H₁]
        have hint_p : ∀ p ∈ P_i, Integrable
            (fun u : SUN N => (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U') i.1 p).1 * u.1)).re)
            (sunHaarMeasure N) := fun p _ =>
          integrable_of_cont (Complex.continuous_re.comp ((continuous_const.mul continuous_subtype_val).matrix_trace))
        rw [integral_const_mul, integral_finsetSum P_i hint_p]
        have h0 : ∑ p ∈ P_i, ∫ u : SUN N,
            (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U') i.1 p).1 * u.1)).re
            ∂(sunHaarMeasure N) = 0 :=
          Finset.sum_eq_zero fun p _ => integral_re_trace_mul_eq_zero hN _
        rw [h0, mul_zero]
      have hH_bdd : ∀ V : FiniteBoxConfig N Λ, ∀ u : SUN N,
          |(β / (N : ℝ)) * ∑ p ∈ P_i,
            (Matrix.trace ((plaquetteStapleSU (extendBoxConfig V) i.1 p).1 * u.1)).re| ≤ 6 * β := by
        intro V u
        rw [abs_mul, abs_of_nonneg (div_nonneg hβ hNpos.le)]
        calc (β / (N : ℝ)) * |∑ p ∈ P_i,
                (Matrix.trace ((plaquetteStapleSU (extendBoxConfig V) i.1 p).1 * u.1)).re|
            ≤ (β / (N : ℝ)) * ∑ p ∈ P_i,
                |(Matrix.trace ((plaquetteStapleSU (extendBoxConfig V) i.1 p).1 * u.1)).re| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg hβ hNpos.le)
          _ ≤ (β / (N : ℝ)) * ∑ _p ∈ P_i, (N : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_)
                (div_nonneg hβ hNpos.le)
              exact abs_re_trace_le_dim (plaquetteStapleSU (extendBoxConfig V) i.1 p * u)
          _ = (β / (N : ℝ)) * ((P_i.card : ℝ) * (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (P_i.card : ℝ) * β := by field_simp [hNpos.ne']
          _ ≤ 6 * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hPi_card) hβ
      have hosc_h₂ : ∀ u₁ u₂ : SUN N, |h₂ u₁ - h₂ u₂| ≤ oscAt i f := fun u₁ u₂ => by
        have hupd : Function.update U' i u₂ = Function.update (Function.update U' i u₁) i u₂ := by
          rw [Function.update_idem]
        simp only [h₂, hupd]
        exact abs_sub_update_le_oscAt i hf_bdd (Function.update U' i u₁) u₂
      -- `L²` bound on `H₁ - H₀`: at most one plaquette `p₀ ∈ P_i` contains `j.1`
      have hL2 : ∫ u : SUN N, (H₁ u - H₀ u) ^ 2 ∂(sunHaarMeasure N) ≤ (cN * β) ^ 2 := by
        by_cases hex : ∃ p₀ ∈ P_i, j.1 ∈ plaquetteBoundaryLinks p₀
        · obtain ⟨p₀, hp₀, hj_p₀⟩ := hex
          have hdiff_eq : ∀ u : SUN N, H₁ u - H₀ u =
              (β / (N : ℝ)) * (Matrix.trace
                (((plaquetteStapleSU (extendBoxConfig U') i.1 p₀).1 -
                  (plaquetteStapleSU (extendBoxConfig U) i.1 p₀).1) * u.1)).re := fun u => by
            dsimp only [H₁, H₀]
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1
            have hsingle : ∑ p ∈ P_i,
                ((Matrix.trace ((plaquetteStapleSU (extendBoxConfig U') i.1 p).1 * u.1)).re -
                 (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re) =
                (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U') i.1 p₀).1 * u.1)).re -
                (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p₀).1 * u.1)).re := by
              refine Finset.sum_eq_single p₀ (fun p hp hnep => ?_) (fun h => (h hp₀).elim)
              have hj_not : j.1 ∉ plaquetteBoundaryLinks p := by
                intro hjp
                exact hnep (plaquette_eq_of_two_shared_links p p₀
                  (isOrderedPlaquette_of_mem_boxPlaquettes Λ (Finset.mem_filter.mp hp).1)
                  (isOrderedPlaquette_of_mem_boxPlaquettes Λ (Finset.mem_filter.mp hp₀).1)
                  i.1 j.1 (fun h => hne (Subtype.ext h.symm))
                  (Finset.mem_filter.mp hp).2 hjp
                  (Finset.mem_filter.mp hp₀).2 hj_p₀)
              rw [plaquetteStapleSU_congr_other U hne v p hj_not, sub_self]
            rw [hsingle, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
          simp_rw [hdiff_eq, mul_pow]
          rw [integral_const_mul]
          have hI := integral_sq_re_trace_diff_le hN
            (plaquetteStapleSU (extendBoxConfig U) i.1 p₀)
            (plaquetteStapleSU (extendBoxConfig U') i.1 p₀)
          have hcoef : (β / (N : ℝ)) ^ 2 * (if N = 2 then (4 : ℝ) else 2) = (cN * β) ^ 2 := by
            dsimp only [cN]
            split_ifs with hN2
            · subst hN2; norm_num; ring
            · rw [mul_pow, div_pow (Real.sqrt 2) (N : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
          calc (β / (N : ℝ)) ^ 2 * ∫ u : SUN N,
                (Matrix.trace (((plaquetteStapleSU (extendBoxConfig U') i.1 p₀).1 -
                  (plaquetteStapleSU (extendBoxConfig U) i.1 p₀).1) * u.1)).re ^ 2
                ∂(sunHaarMeasure N)
              ≤ (β / (N : ℝ)) ^ 2 * (if N = 2 then (4 : ℝ) else 2) :=
                mul_le_mul_of_nonneg_left hI (sq_nonneg _)
            _ = (cN * β) ^ 2 := hcoef
            _ = cN ^ 2 * β ^ 2 := mul_pow cN β 2
        · push Not at hex
          have hdiff0 : ∀ u : SUN N, H₁ u - H₀ u = 0 := fun u => by
            dsimp only [H₁, H₀]
            have hsum_eq : ∑ p ∈ P_i, (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U') i.1 p).1 * u.1)).re =
                ∑ p ∈ P_i, (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re :=
              Finset.sum_congr rfl fun p hp => by
                rw [plaquetteStapleSU_congr_other U hne v p (hex p hp)]
            rw [hsum_eq, sub_self]
          simp_rw [hdiff0]
          simp [sq_nonneg]
      have hres := abs_haar_tilted_diff_le_of_L2 hH₀_cont hH₁_cont hh₂_cont
        (M_H := 6 * β) (osc_h := oscAt i f) (σ := cN * β)
        (by linarith) (oscAt_nonneg i hf_bdd) (mul_nonneg hcN_nn hβ)
        hH₀_zero hH₁_zero (hH_bdd U) (hH_bdd U') hosc_h₂ hL2
      have hclean : (1 / 2 : ℝ) * oscAt i f * Real.exp (6 * β / 2) * (cN * β) =
          (1 / 2 : ℝ) * cN * β * Real.exp (3 * β) * oscAt i f := by
        have : 6 * β / 2 = 3 * β := by ring
        rw [this]; ring
      linarith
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

/-- Weighted row-sum bound for `haarDobrushinMatrix` under any 1-Lipschitz `ψ : Link → ℕ`. -/
lemma haarDobrushinMatrix_weighted_sum_le {N : ℕ} {β m' : ℝ} (hβ : 0 ≤ β) (hm' : 0 ≤ m')
    (Λ : SymmetricBox) (ψ : Link → ℕ)
    (hψ_lip : ∀ l l' : Link, l' ∈ linkNeighbors l → ψ l ≤ ψ l' + 1)
    (i : Λ.boxLinks) :
    let cN : ℝ := if N = 2 then 1 else Real.sqrt 2 / (N : ℝ)
    ∑ j : Λ.boxLinks, haarDobrushinMatrix N β Λ i j * Real.exp (-m' * (ψ j.1 : ℝ)) ≤
      (9 * cN * β * Real.exp (3 * β) * Real.exp m') * Real.exp (-m' * (ψ i.1 : ℝ)) := by
  intro cN
  have hcN_nn : 0 ≤ cN := by dsimp only [cN]; split_ifs <;> positivity
  set α_entry : ℝ := (1 / 2 : ℝ) * cN * β * Real.exp (3 * β)
  have hα_nn : 0 ≤ α_entry := by positivity
  set S : Finset Λ.boxLinks := Finset.univ.filter (fun j : Λ.boxLinks => j.1 ∈ linkNeighbors i.1)
  have hsum_eq :
      ∑ j : Λ.boxLinks, haarDobrushinMatrix N β Λ i j * Real.exp (-m' * (ψ j.1 : ℝ)) =
        ∑ j ∈ S, α_entry * Real.exp (-m' * (ψ j.1 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Λ.boxLinks => j.1 ∈ linkNeighbors i.1)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Λ.boxLinks => j.1 ∉ linkNeighbors i.1),
        haarDobrushinMatrix N β Λ i j * Real.exp (-m' * (ψ j.1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot : j.1 ∉ linkNeighbors i.1 := (Finset.mem_filter.mp hj).2
        simp [haarDobrushinMatrix, hnot]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => by
      have hmem : j.1 ∈ linkNeighbors i.1 := (Finset.mem_filter.mp hj).2
      simp [haarDobrushinMatrix, hmem, α_entry, cN]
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
  calc ∑ j ∈ S, α_entry * Real.exp (-m' * (ψ j.1 : ℝ))
      ≤ ∑ _j ∈ S, α_entry * (Real.exp m' * Real.exp (-m' * (ψ i.1 : ℝ))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hnbr : j.1 ∈ linkNeighbors i.1 := (Finset.mem_filter.mp hj).2
        have hlip : (ψ i.1 : ℝ) ≤ (ψ j.1 : ℝ) + 1 := by exact_mod_cast hψ_lip i.1 j.1 hnbr
        have hexp : Real.exp (-m' * (ψ j.1 : ℝ)) ≤ Real.exp m' * Real.exp (-m' * (ψ i.1 : ℝ)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_left hexp hα_nn
    _ = (S.card : ℝ) * (α_entry * (Real.exp m' * Real.exp (-m' * (ψ i.1 : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (18 : ℝ) * (α_entry * (Real.exp m' * Real.exp (-m' * (ψ i.1 : ℝ)))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ = (9 * cN * β * Real.exp (3 * β) * Real.exp m') * Real.exp (-m' * (ψ i.1 : ℝ)) := by
        dsimp only [α_entry]; ring

/-- Complex weighted Cauchy–Schwarz + diameter variance bound:
    for probability density `p ≥ 0` (`∫ p = 1`) and continuous `h, g : Ω → ℂ` with
    `∀ x y, ‖h x - h y‖ ≤ D`, we have
    `‖∫ p * (star h * g) - star (∫ p * h) * (∫ p * g)‖ ^ 2 ≤ (D ^ 2 / 2) * ∫ p * ‖g‖ ^ 2`. -/
lemma norm_sq_complex_weighted_cov_le {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {p : Ω → ℝ} {h g : Ω → ℂ}
    (hp_cont : Continuous p) (hp_nn : ∀ x, 0 ≤ p x) (hp_int : ∫ x, p x ∂ν = 1)
    (hh_cont : Continuous h) (hg_cont : Continuous g)
    {D : ℝ} (_hD_nn : 0 ≤ D) (hh_diam : ∀ x y, ‖h x - h y‖ ≤ D) :
    ‖(∫ x, (p x : ℂ) * (star (h x) * g x) ∂ν) -
      star (∫ x, (p x : ℂ) * h x ∂ν) * (∫ x, (p x : ℂ) * g x ∂ν)‖ ^ 2 ≤
      (D ^ 2 / 2) * ∫ x, p x * ‖g x‖ ^ 2 ∂ν := by
  have hintC : ∀ f : Ω → ℂ, Continuous f → Integrable f ν := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpC_cont : Continuous (fun x => (p x : ℂ)) := Complex.continuous_ofReal.comp hp_cont
  have hpC_int : ∫ x, (p x : ℂ) ∂ν = 1 := by
    rw [integral_complex_ofReal, hp_int]; simp
  set μh : ℂ := ∫ x, (p x : ℂ) * h x ∂ν
  set μg : ℂ := ∫ x, (p x : ℂ) * g x ∂ν
  have hstar_μh : ∫ x, (p x : ℂ) * star (h x) ∂ν = star μh := by
    have hfun : (fun x => (p x : ℂ) * star (h x)) = fun x => star ((p x : ℂ) * h x) := by
      funext x; simp [mul_comm]
    rw [hfun]
    exact integral_complex_star _
  -- Centering identity
  have hcov_center :
      (∫ x, (p x : ℂ) * (star (h x) * g x) ∂ν) - star μh * μg =
        ∫ x, (p x : ℂ) * (star (h x - μh) * (g x - μg)) ∂ν := by
    have hexp : (fun x => (p x : ℂ) * (star (h x - μh) * (g x - μg))) =
        fun x => ((p x : ℂ) * (star (h x) * g x) - ((p x : ℂ) * star (h x)) * μg) -
          (star μh * ((p x : ℂ) * g x) - (star μh * μg) * (p x : ℂ)) := by
      funext x; simp only [star_sub]; ring
    have hi1 : Integrable (fun x => (p x : ℂ) * (star (h x) * g x)) ν :=
      hintC _ (hpC_cont.mul ((continuous_star.comp hh_cont).mul hg_cont))
    have hi2 : Integrable (fun x => ((p x : ℂ) * star (h x)) * μg) ν :=
      hintC _ ((hpC_cont.mul (continuous_star.comp hh_cont)).mul continuous_const)
    have hi3 : Integrable (fun x => star μh * ((p x : ℂ) * g x)) ν :=
      hintC _ (continuous_const.mul (hpC_cont.mul hg_cont))
    have hi4 : Integrable (fun x => (star μh * μg) * (p x : ℂ)) ν :=
      hintC _ (continuous_const.mul hpC_cont)
    have hi12 : Integrable (fun x => (p x : ℂ) * (star (h x) * g x) - ((p x : ℂ) * star (h x)) * μg) ν :=
      hi1.sub hi2
    have hi34 : Integrable (fun x => star μh * ((p x : ℂ) * g x) - (star μh * μg) * (p x : ℂ)) ν :=
      hi3.sub hi4
    rw [hexp, integral_sub hi12 hi34, integral_sub hi1 hi2, integral_sub hi3 hi4,
      integral_mul_const, integral_const_mul, integral_const_mul, hstar_μh, hpC_int]
    change _ = _ - star μh * μg - (star μh * μg - star μh * μg * 1)
    ring
  -- Bound norm by real integral, then real Cauchy–Schwarz
  have hnorm_le :
      ‖(∫ x, (p x : ℂ) * (star (h x) * g x) ∂ν) - star μh * μg‖ ≤
        ∫ x, p x * (‖h x - μh‖ * ‖g x - μg‖) ∂ν := by
    rw [hcov_center]
    calc ‖∫ x, (p x : ℂ) * (star (h x - μh) * (g x - μg)) ∂ν‖
        ≤ ∫ x, ‖(p x : ℂ) * (star (h x - μh) * (g x - μg))‖ ∂ν := norm_integral_le_integral_norm _
      _ = ∫ x, p x * (‖h x - μh‖ * ‖g x - μg‖) ∂ν := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hp_nn x)]
  have hcs := sq_integral_weighted_mul_le (ν := ν) (p := p)
    (X := fun x => ‖h x - μh‖) (Y := fun x => ‖g x - μg‖) hp_nn
    (integrable_of_cont (hp_cont.mul ((hh_cont.sub continuous_const).norm.pow 2)))
    (integrable_of_cont (hp_cont.mul ((hh_cont.sub continuous_const).norm.mul
      (hg_cont.sub continuous_const).norm)))
    (integrable_of_cont (hp_cont.mul ((hg_cont.sub continuous_const).norm.pow 2)))
  -- Helper identity: `∫ p x * ‖f x - c‖² = (∫ p x * ‖f x - μ_f‖²) + ‖μ_f - c‖²`
  have hshift_var : ∀ (f : Ω → ℂ) (hf : Continuous f) (c : ℂ),
      let μf : ℂ := ∫ x, (p x : ℂ) * f x ∂ν
      ∫ x, p x * ‖f x - c‖ ^ 2 ∂ν = (∫ x, p x * ‖f x - μf‖ ^ 2 ∂ν) + ‖μf - c‖ ^ 2 := by
    intro f hf c μf
    have hpt : ∀ x : Ω, p x * ‖f x - c‖ ^ 2 =
        p x * ‖f x - μf‖ ^ 2 + 2 * (p x * (star (f x - μf) * (μf - c)).re) +
          ‖μf - c‖ ^ 2 * p x := by
      intro x
      have hdecomp : f x - c = (f x - μf) + (μf - c) := by ring
      rw [hdecomp]
      have hnorm : ∀ a b : ℂ, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (star a * b).re + ‖b‖ ^ 2 := by
        intro a b
        have h1 : ‖a + b‖ ^ 2 = ((a + b) * star (a + b)).re := by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have h2 : ‖a‖ ^ 2 = (a * star a).re := by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have h3 : ‖b‖ ^ 2 = (b * star b).re := by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hcross : (a * star b).re = (star a * b).re := by
          have : star (star a * b) = a * star b := by simp [mul_comm]
          rw [← this, Complex.star_def, Complex.conj_re]
        rw [h1, h2, h3, star_add]
        simp only [add_mul, mul_add, Complex.add_re]
        have hba : (b * star a).re = (star a * b).re := by rw [mul_comm]
        linarith
      rw [hnorm (f x - μf) (μf - c)]; ring
    simp_rw [hpt]
    have hcross_int : ∫ x, p x * (star (f x - μf) * (μf - c)).re ∂ν = 0 := by
      have hf1 : ∀ x : Ω, p x * (star (f x - μf) * (μf - c)).re =
          ((p x : ℂ) * (star (f x - μf) * (μf - c))).re := fun x => by
        rw [Complex.re_ofReal_mul]
      simp_rw [hf1]
      have hint1 : Integrable (fun x => (p x : ℂ) * (star (f x - μf) * (μf - c))) ν :=
        hintC _ (hpC_cont.mul ((continuous_star.comp (hf.sub continuous_const)).mul continuous_const))
      rw [integral_complex_re hint1]
      have h0 : ∫ x, (p x : ℂ) * (star (f x - μf) * (μf - c)) ∂ν = 0 := by
        have hrew : (fun x => (p x : ℂ) * (star (f x - μf) * (μf - c))) =
            fun x => (star ((p x : ℂ) * f x) - star μf * (p x : ℂ)) * (μf - c) := by
          funext x; simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
        have ha : Integrable (fun x => star ((p x : ℂ) * f x)) ν :=
          hintC _ (continuous_star.comp (hpC_cont.mul hf))
        have hb : Integrable (fun x => star μf * (p x : ℂ)) ν :=
          hintC _ (continuous_const.mul hpC_cont)
        rw [hrew, integral_mul_const, integral_sub ha hb,
          integral_complex_star, integral_const_mul, hpC_int]
        change (star μf - star μf * 1) * (μf - c) = 0
        ring
      rw [h0, Complex.zero_re]
    have hi1 : Integrable (fun x => p x * ‖f x - μf‖ ^ 2) ν :=
      integrable_of_cont (hp_cont.mul ((hf.sub continuous_const).norm.pow 2))
    have hi2 : Integrable (fun x => 2 * (p x * (star (f x - μf) * (μf - c)).re)) ν :=
      integrable_of_cont (continuous_const.mul (hp_cont.mul (Complex.continuous_re.comp
        ((continuous_star.comp (hf.sub continuous_const)).mul continuous_const))))
    have hi3 : Integrable (fun x => ‖μf - c‖ ^ 2 * p x) ν :=
      integrable_of_cont (continuous_const.mul hp_cont)
    have hi12 : Integrable (fun x => p x * ‖f x - μf‖ ^ 2 + 2 * (p x * (star (f x - μf) * (μf - c)).re)) ν :=
      hi1.add hi2
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, hcross_int, integral_const_mul, hp_int]
    ring
  -- Variance of `g`: `∫ p ‖g - μg‖² ≤ ∫ p ‖g‖²`
  have hVar_g : ∫ x, p x * ‖g x - μg‖ ^ 2 ∂ν ≤ ∫ x, p x * ‖g x‖ ^ 2 ∂ν := by
    have h := hshift_var g hg_cont 0
    simp only [sub_zero] at h
    linarith [sq_nonneg ‖μg‖]
  -- Variance of `h`: `2 * ∫ p ‖h - μh‖² ≤ D²`
  have hVar_h : ∫ x, p x * ‖h x - μh‖ ^ 2 ∂ν ≤ D ^ 2 / 2 := by
    set Vh : ℝ := ∫ x, p x * ‖h x - μh‖ ^ 2 ∂ν
    have hfor_y : ∀ y : Ω, Vh + ‖μh - h y‖ ^ 2 ≤ D ^ 2 := fun y => by
      have h1 := hshift_var h hh_cont (h y)
      rw [← h1]
      calc ∫ x, p x * ‖h x - h y‖ ^ 2 ∂ν
          ≤ ∫ x, p x * D ^ 2 ∂ν :=
            integral_mono (integrable_of_cont (hp_cont.mul ((hh_cont.sub continuous_const).norm.pow 2)))
              (integrable_of_cont (hp_cont.mul continuous_const)) fun x =>
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hh_diam x y) 2) (hp_nn x)
        _ = D ^ 2 := by rw [integral_mul_const, hp_int, one_mul]
    have hint_y : ∫ y, p y * (Vh + ‖μh - h y‖ ^ 2) ∂ν ≤ D ^ 2 := by
      calc ∫ y, p y * (Vh + ‖μh - h y‖ ^ 2) ∂ν
          ≤ ∫ y, p y * D ^ 2 ∂ν :=
            integral_mono
              (integrable_of_cont (hp_cont.mul (continuous_const.add ((continuous_const.sub hh_cont).norm.pow 2))))
              (integrable_of_cont (hp_cont.mul continuous_const)) fun y =>
                mul_le_mul_of_nonneg_left (hfor_y y) (hp_nn y)
        _ = D ^ 2 := by rw [integral_mul_const, hp_int, one_mul]
    have h2V : ∫ y, p y * (Vh + ‖μh - h y‖ ^ 2) ∂ν = 2 * Vh := by
      have hrew : (fun y => p y * (Vh + ‖μh - h y‖ ^ 2)) =
          fun y => Vh * p y + p y * ‖h y - μh‖ ^ 2 := by
        funext y; rw [norm_sub_rev]; ring
      have ha : Integrable (fun y => Vh * p y) ν := integrable_of_cont (continuous_const.mul hp_cont)
      have hb : Integrable (fun y => p y * ‖h y - μh‖ ^ 2) ν :=
        integrable_of_cont (hp_cont.mul ((hh_cont.sub continuous_const).norm.pow 2))
      rw [hrew, integral_add ha hb, integral_const_mul, hp_int]
      change Vh * 1 + Vh = 2 * Vh
      ring
    linarith
  have hsq_norm : ‖(∫ x, (p x : ℂ) * (star (h x) * g x) ∂ν) - star μh * μg‖ ^ 2 ≤
      (∫ x, p x * (‖h x - μh‖ * ‖g x - μg‖) ∂ν) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hprod_le : (∫ x, p x * ‖h x - μh‖ ^ 2 ∂ν) * (∫ x, p x * ‖g x - μg‖ ^ 2 ∂ν) ≤
      (D ^ 2 / 2) * ∫ x, p x * ‖g x‖ ^ 2 ∂ν :=
    mul_le_mul hVar_h hVar_g
      (integral_nonneg fun x => mul_nonneg (hp_nn x) (sq_nonneg _)) (by positivity)
  exact le_trans hsq_norm (le_trans hcs hprod_le)

/-- Single-link conditioning bound on the Wilson Gibbs second moment of any interior plaquette:
    `boxWilsonExpectationReal β Λ (fun U => ‖Tr(U_q)‖²) ≤ exp (6 * β)` for `q ∈ Λ.boxPlaquettes`. -/
lemma boxWilsonExpectationReal_norm_sq_plaquette_le {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) {q : Plaquette} (hq : q ∈ Λ.boxPlaquettes) :
    boxWilsonExpectationReal β Λ (fun U : GaugeConfig N => ‖Matrix.trace (plaquetteHolonomy U q).1‖ ^ 2) ≤
      Real.exp (6 * β) := by
  have hl0_mem : (⟨q.site, q.dir1⟩ : Link) ∈ Λ.boxLinks :=
    plaquetteBoundaryLinks_subset_boxLinks Λ hq (by unfold plaquetteBoundaryLinks; simp)
  let i : Λ.boxLinks := ⟨⟨q.site, q.dir1⟩, hl0_mem⟩
  let g : FiniteBoxConfig N Λ → ℝ := fun U => ‖Matrix.trace (plaquetteHolonomy (extendBoxConfig U) q).1‖ ^ 2
  have hg_cont : Continuous g := by
    have htr : Continuous (fun U : FiniteBoxConfig N Λ => Matrix.trace (plaquetteHolonomy (extendBoxConfig U) q).1) :=
      (continuous_subtype_val.comp (continuous_plaquetteHolonomy_box Λ q)).matrix_trace
    exact htr.norm.pow 2
  have hZpos : 0 < boxWilsonPartitionFn (sunHaarMeasure N) β Λ :=
    boxWilsonPartitionFn_pos (by omega) (sunHaarMeasure N) hβ Λ
  -- Pointwise bound: `singleLinkKernel β Λ i g U ≤ exp (6 * β)` for every `U`
  have hkern_le : ∀ U : FiniteBoxConfig N Λ, singleLinkKernel β Λ i g U ≤ Real.exp (6 * β) := by
    intro U
    set P_i := Λ.boxPlaquettes.filter (fun p => i.1 ∈ plaquetteBoundaryLinks p)
    have hPi_card : P_i.card ≤ 6 := by
      have hsub : P_i ⊆ touchingPlaquettes Λ i.1 := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpB, hpi⟩
        exact Finset.mem_filter.mpr ⟨hpB, (mem_plaquetteBoundaryLinks_iff_touches p i.1).mp hpi⟩
      exact le_trans (Finset.card_le_card hsub) (card_touchingPlaquettes_le_six Λ i.1)
    let H : SUN N → ℝ := fun u =>
      (β / (N : ℝ)) * ∑ p ∈ P_i, (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hw_eq : ∀ u : SUN N,
        singleLinkWeight β Λ i U u = Real.exp (-β * (P_i.card : ℝ)) * Real.exp (H u) := fun u => by
      dsimp only [singleLinkWeight, plaqSetWeight, wilsonAction, H]
      rw [← Real.exp_add]
      congr 1
      have hsum : ∑ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p =
          (P_i.card : ℝ) - (1 / (N : ℝ)) *
            ∑ p ∈ P_i, (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re := by
        have hrew : ∀ p ∈ P_i, wilsonPlaquetteDensity (extendBoxConfig (Function.update U i u)) p =
            1 - (1 / (N : ℝ)) * (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re :=
          fun p hp => by
            unfold wilsonPlaquetteDensity
            rw [re_trace_plaquetteHolonomy_update U i u p (Finset.mem_filter.mp hp).2]
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, ← Finset.mul_sum]
      rw [hsum]; ring
    have hH_cont : Continuous H :=
      continuous_const.mul (continuous_finsetSum P_i fun p _ =>
        Complex.continuous_re.comp ((continuous_const.mul continuous_subtype_val).matrix_trace))
    have hH_zero : ∫ u : SUN N, H u ∂(sunHaarMeasure N) = 0 := by
      dsimp only [H]
      have hint_p : ∀ p ∈ P_i, Integrable
          (fun u : SUN N => (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re)
          (sunHaarMeasure N) := fun p _ =>
        integrable_of_cont (Complex.continuous_re.comp ((continuous_const.mul continuous_subtype_val).matrix_trace))
      rw [integral_const_mul, integral_finsetSum P_i hint_p]
      have h0 : ∑ p ∈ P_i, ∫ u : SUN N,
          (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re
          ∂(sunHaarMeasure N) = 0 :=
        Finset.sum_eq_zero fun p _ => integral_re_trace_mul_eq_zero hN _
      rw [h0, mul_zero]
    have hZH_ge1 : 1 ≤ ∫ u : SUN N, Real.exp (H u) ∂(sunHaarMeasure N) := by
      calc (1 : ℝ) = ∫ u, (1 + H u) ∂(sunHaarMeasure N) := by
            rw [integral_add (integrable_const _) (integrable_of_cont hH_cont),
              integral_const, probReal_univ, one_smul, hH_zero, add_zero]
        _ ≤ ∫ u, Real.exp (H u) ∂(sunHaarMeasure N) :=
            integral_mono ((integrable_const _).add (integrable_of_cont hH_cont))
              (integrable_of_cont (Real.continuous_exp.comp hH_cont))
              fun u => by linarith [Real.add_one_le_exp (H u)]
    have hH_le : ∀ u : SUN N, H u ≤ 6 * β := fun u => by
      dsimp only [H]
      calc (β / (N : ℝ)) * ∑ p ∈ P_i, (Matrix.trace ((plaquetteStapleSU (extendBoxConfig U) i.1 p).1 * u.1)).re
          ≤ (β / (N : ℝ)) * ∑ _p ∈ P_i, (N : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (div_nonneg hβ hNpos.le)
            exact le_trans (le_abs_self _) (abs_re_trace_le_dim (plaquetteStapleSU (extendBoxConfig U) i.1 p * u))
        _ = (P_i.card : ℝ) * β := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hNpos.ne']
        _ ≤ 6 * β := mul_le_mul_of_nonneg_right (by exact_mod_cast hPi_card) hβ
    -- Express `g (Function.update U i u)` as `‖Tr(u * V)‖² = ‖Tr(V * u)‖²` with `V ∈ SU(N)`
    let Vq : SUN N :=
      extendBoxConfig U ⟨shiftSite q.site q.dir1, q.dir2⟩ *
        (extendBoxConfig U ⟨shiftSite q.site q.dir2, q.dir1⟩)⁻¹ *
        (extendBoxConfig U ⟨q.site, q.dir2⟩)⁻¹
    have hg_upd : ∀ u : SUN N, g (Function.update U i u) = ‖Matrix.trace (Vq.1 * u.1)‖ ^ 2 := fun u => by
      have ⟨h12, h13, h14, _, _, _⟩ := plaquette_links_distinct q
      have hself : extendBoxConfig (Function.update U i u) ⟨q.site, q.dir1⟩ = u := by
        simp [extendBoxConfig, hl0_mem, i]
      have hne_upd : ∀ l : Link, l ≠ i.1 → extendBoxConfig (Function.update U i u) l = extendBoxConfig U l := by
        intro l hl
        unfold extendBoxConfig
        by_cases hlb : l ∈ Λ.boxLinks
        · simp only [hlb, ↓reduceDIte]
          have hli : (⟨l, hlb⟩ : Λ.boxLinks) ≠ i := fun h => hl (congrArg Subtype.val h)
          exact Function.update_of_ne hli u U
        · simp [hlb]
      have hhol : plaquetteHolonomy (extendBoxConfig (Function.update U i u)) q = u * Vq := by
        unfold plaquetteHolonomy
        rw [hself, hne_upd _ h12.symm, hne_upd _ h13.symm, hne_upd _ h14.symm]
        simp only [Vq, mul_assoc]
      dsimp only [g]
      rw [hhol, Submonoid.coe_mul, Matrix.trace_mul_comm u.1 Vq.1]
    have hint_g_haar : ∫ u : SUN N, g (Function.update U i u) ∂(sunHaarMeasure N) = 1 := by
      simp_rw [hg_upd]
      rw [integral_norm_sq_trace_mul hN Vq.1]
      have hVq : Vq.1 * star Vq.1 = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_specialUnitaryGroup_iff).mp Vq.2).1
      rw [hVq, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
      field_simp [hNpos.ne']
    -- Cancel `exp (-β * |P_i|)` and apply `H u ≤ 6 * β` and `∫ exp H ≥ 1`
    have hkern_eq : singleLinkKernel β Λ i g U =
        (∫ u, Real.exp (H u) ∂(sunHaarMeasure N))⁻¹ *
          (∫ u, Real.exp (H u) * g (Function.update U i u) ∂(sunHaarMeasure N)) := by
      set c : ℝ := Real.exp (-β * (P_i.card : ℝ))
      have hc_ne : c ≠ 0 := (Real.exp_pos _).ne'
      unfold singleLinkKernel singleLinkZ
      have hZ : ∫ u, singleLinkWeight β Λ i U u ∂(sunHaarMeasure N) =
          c * ∫ u, Real.exp (H u) ∂(sunHaarMeasure N) := by
        simp_rw [hw_eq]; exact integral_const_mul c _
      have hN' : ∫ u, singleLinkWeight β Λ i U u * g (Function.update U i u) ∂(sunHaarMeasure N) =
          c * ∫ u, Real.exp (H u) * g (Function.update U i u) ∂(sunHaarMeasure N) := by
        have : (fun u => singleLinkWeight β Λ i U u * g (Function.update U i u)) =
            fun u => c * (Real.exp (H u) * g (Function.update U i u)) := by
          funext u; rw [hw_eq u]; ring
        rw [this, integral_const_mul]
      rw [hZ, hN', mul_inv]
      field_simp [hc_ne]
    rw [hkern_eq]
    have hgu_cont : Continuous (fun u : SUN N => g (Function.update U i u)) :=
      hg_cont.comp ((continuous_update_pair i).comp (continuous_const.prodMk continuous_id))
    have hnum_le : ∫ u, Real.exp (H u) * g (Function.update U i u) ∂(sunHaarMeasure N) ≤
        Real.exp (6 * β) := by
      calc ∫ u, Real.exp (H u) * g (Function.update U i u) ∂(sunHaarMeasure N)
          ≤ ∫ u, Real.exp (6 * β) * g (Function.update U i u) ∂(sunHaarMeasure N) :=
            integral_mono (integrable_of_cont ((Real.continuous_exp.comp hH_cont).mul hgu_cont))
              (integrable_of_cont (continuous_const.mul hgu_cont)) fun u =>
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hH_le u)) (sq_nonneg _)
        _ = Real.exp (6 * β) * ∫ u, g (Function.update U i u) ∂(sunHaarMeasure N) := integral_const_mul _ _
        _ = Real.exp (6 * β) := by rw [hint_g_haar, mul_one]
    have hinv_le1 : (∫ u, Real.exp (H u) ∂(sunHaarMeasure N))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZH_ge1
    have hnum_nn : 0 ≤ ∫ u, Real.exp (H u) * g (Function.update U i u) ∂(sunHaarMeasure N) :=
      integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    calc (∫ u, Real.exp (H u) ∂(sunHaarMeasure N))⁻¹ *
            (∫ u, Real.exp (H u) * g (Function.update U i u) ∂(sunHaarMeasure N))
        ≤ 1 * Real.exp (6 * β) := mul_le_mul hinv_le1 hnum_le hnum_nn zero_le_one
      _ = Real.exp (6 * β) := one_mul _
  -- Use `singleLinkKernel` invariance of `boxWilsonWeight`
  have hinv := integral_plaqSetWeight_mul_singleLinkKernel β Λ Λ.boxPlaquettes i rfl hg_cont
  have hwt_eq : plaqSetWeight (N := N) β Λ Λ.boxPlaquettes = boxWilsonWeight β Λ := rfl
  rw [hwt_eq] at hinv
  unfold boxWilsonExpectationReal
  change (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ *
      ∫ U, boxWilsonWeight β Λ U * g U ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) ≤
    Real.exp (6 * β)
  rw [← hinv]
  have hbound_int :
      ∫ U, boxWilsonWeight β Λ U * singleLinkKernel β Λ i g U
        ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) ≤
      boxWilsonPartitionFn (sunHaarMeasure N) β Λ * Real.exp (6 * β) := by
    calc ∫ U, boxWilsonWeight β Λ U * singleLinkKernel β Λ i g U
            ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N))
        ≤ ∫ U, boxWilsonWeight β Λ U * Real.exp (6 * β)
            ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)) :=
          integral_mono
            (integrable_of_cont ((continuous_boxWilsonWeight Λ β).mul (continuous_singleLinkKernel β Λ i hg_cont)))
            (integrable_of_cont ((continuous_boxWilsonWeight Λ β).mul continuous_const)) fun U =>
              mul_le_mul_of_nonneg_left (hkern_le U) (Real.exp_pos _).le
      _ = boxWilsonPartitionFn (sunHaarMeasure N) β Λ * Real.exp (6 * β) := by
          rw [integral_mul_const]; rfl
  calc (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ *
          ∫ U, boxWilsonWeight β Λ U * singleLinkKernel β Λ i g U
            ∂(Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N))
      ≤ (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ *
          (boxWilsonPartitionFn (sunHaarMeasure N) β Λ * Real.exp (6 * β)) :=
        mul_le_mul_of_nonneg_left hbound_int (inv_nonneg.mpr hZpos.le)
    _ = Real.exp (6 * β) := by field_simp [hZpos.ne']

/-- Numerical prefactor inequality: whenever `N ≥ 2`, `β > 0`, and `9 * cN * β * exp (3 * β) < 1`,
    we have `√2 * exp (3 * β) ≤ N`. -/
lemma sqrt_two_mul_exp_three_beta_le_N {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β)
    (hcond : 9 * (if N = 2 then (1 : ℝ) else Real.sqrt 2 / (N : ℝ)) * β * Real.exp (3 * β) < 1) :
    Real.sqrt 2 * Real.exp (3 * β) ≤ (N : ℝ) := by
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_cases hN2 : N = 2
  · subst hN2
    simp only [↓reduceIte, mul_one] at hcond
    have h1le : 1 ≤ Real.exp (3 * β) := Real.one_le_exp (by linarith)
    have hβ_lt : β < 1 / 9 := by nlinarith
    have hexp_cube : (Real.exp (6 * β)) ^ 3 < 2 ^ 3 := by
      have hpow : (Real.exp (6 * β)) ^ 3 = Real.exp (18 * β) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp2 : Real.exp (18 * β) < Real.exp 2 := Real.exp_lt_exp.mpr (by linarith)
      have h2_sq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      have h2_lt : (Real.exp 1) ^ 2 < 2 ^ 3 := by nlinarith [Real.exp_pos 1]
      rw [hpow]
      linarith
    have hexp6_lt2 : Real.exp (6 * β) < 2 := by
      by_contra hge
      push Not at hge
      have hcube : (2 : ℝ) ^ 3 ≤ (Real.exp (6 * β)) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have hsq : (Real.sqrt 2 * Real.exp (3 * β)) ^ 2 ≤ ((2 : ℕ) : ℝ) ^ 2 := by
      have h1 : (Real.sqrt 2 * Real.exp (3 * β)) ^ 2 = 2 * Real.exp (6 * β) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq, ← Real.exp_add]
        congr 2; ring
      rw [h1]; push_cast; linarith
    exact le_of_sq_le_sq' (by positivity) (by positivity) hsq
  · simp only [hN2, ↓reduceIte] at hcond
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    by_cases hβ_small : β ≤ 1 / 6
    · have hexp6 : Real.exp (6 * β) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have hsq : (Real.sqrt 2 * Real.exp (3 * β)) ^ 2 ≤ (N : ℝ) ^ 2 := by
        have h1 : (Real.sqrt 2 * Real.exp (3 * β)) ^ 2 = 2 * Real.exp (6 * β) := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq, ← Real.exp_add]
          congr 2; ring
        rw [h1]
        nlinarith [Real.exp_pos 1]
      exact le_of_sq_le_sq' (by positivity) (by positivity) hsq
    · push Not at hβ_small
      have h1 : 9 * (Real.sqrt 2 / (N : ℝ)) * (1 / 6) * Real.exp (3 * β) < 1 := by
        have hlt : 9 * (Real.sqrt 2 / (N : ℝ)) * (1 / 6) * Real.exp (3 * β) <
            9 * (Real.sqrt 2 / (N : ℝ)) * β * Real.exp (3 * β) := by
          have hpos : 0 < 9 * (Real.sqrt 2 / (N : ℝ)) * Real.exp (3 * β) := by positivity
          nlinarith
        exact lt_trans hlt hcond
      have hrew : 9 * (Real.sqrt 2 / (N : ℝ)) * (1 / 6) * Real.exp (3 * β) =
          (3 / 2 : ℝ) * (Real.sqrt 2 * Real.exp (3 * β)) / (N : ℝ) := by ring
      rw [hrew, div_lt_one hNpos] at h1
      nlinarith [Real.sqrt_nonneg 2, Real.exp_pos (3 * β)]

/-- Helper: diameter bound on complex conditional expectation of a spatial plaquette `p`
    given links on `τ_n p` using the Haar-`L²` Dobrushin matrix and unit rotation. -/
lemma haarL2_plaquette_condExp_diam {N : ℕ} (hN : 2 ≤ N) {β m' : ℝ}
    (hβ : 0 < β) (hm'_nn : 0 ≤ m') (Λ : SymmetricBox) (p : Plaquette) (n : ℕ)
    (hp1 : p.dir1 ≠ 0) (hp2 : p.dir2 ≠ 0)
    (hθ_lt : 9 * (if N = 2 then (1 : ℝ) else Real.sqrt 2 / (N : ℝ)) * β * Real.exp (3 * β) * Real.exp m' < 1)
    (u₁ u₂ : {l : Λ.boxLinks // l.1 ∈ plaquetteBoundaryLinks (timeShiftPlaquette n p)} → SUN N) :
    let B := plaquetteBoundaryLinks (timeShiftPlaquette n p)
    let fR : FiniteBoxConfig N Λ → ℝ := fun U => (Matrix.trace (plaquetteHolonomy (extendBoxConfig U) p).1).re
    let fI : FiniteBoxConfig N Λ → ℝ := fun U => (Matrix.trace (plaquetteHolonomy (extendBoxConfig U) p).1).im
    ‖((condExp β Λ B u₁ fR : ℂ) + Complex.I * (condExp β Λ B u₁ fI : ℂ)) -
      ((condExp β Λ B u₂ fR : ℂ) + Complex.I * (condExp β Λ B u₂ fI : ℂ))‖ ≤
      8 * (N : ℝ) * Real.exp (-m' * (n : ℝ)) := by
  intro B fR fI
  let A : Finset Link := plaquetteBoundaryLinks p
  let F : GaugeConfig N → ℂ := fun U => Matrix.trace (plaquetteHolonomy U p).1
  have hA_card : A.card = 4 := plaquetteBoundaryLinks_card p
  have hF_norm : ∀ U : GaugeConfig N, ‖F U‖ ≤ (N : ℝ) := fun U => norm_trace_le_dim _
  have hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) :=
    (continuous_subtype_val.comp (continuous_plaquetteHolonomy_box Λ p)).matrix_trace
  have hfR_cont : Continuous fR := Complex.continuous_re.comp hF_cont
  have hfI_cont : Continuous fI := Complex.continuous_im.comp hF_cont
  have hF_loc : ∀ U V : GaugeConfig N, (∀ l ∈ A, U l = V l) → F U = F V := by
    intro U V hag
    dsimp only [F, plaquetteHolonomy]
    have h1 : (⟨p.site, p.dir1⟩ : Link) ∈ A := by unfold A plaquetteBoundaryLinks; simp
    have h2 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ∈ A := by unfold A plaquetteBoundaryLinks; simp
    have h3 : (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ∈ A := by unfold A plaquetteBoundaryLinks; simp
    have h4 : (⟨p.site, p.dir2⟩ : Link) ∈ A := by unfold A plaquetteBoundaryLinks; simp
    rw [hag _ h1, hag _ h2, hag _ h3, hag _ h4]
  have hA_time : ∀ l ∈ A, l.site 0 = p.site 0 := by
    intro l hl
    unfold A plaquetteBoundaryLinks at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [shiftSite, unitStep, hp1.symm, hp2.symm]
  have hB_time : ∀ l ∈ B, l.site 0 = p.site 0 + (n : ℤ) := by
    intro l hl
    unfold B plaquetteBoundaryLinks at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;>
      simp [timeShiftPlaquette, timeShiftSite, shiftSite, unitStep, hp1.symm, hp2.symm]
  set z : ℂ := ((condExp β Λ B u₁ fR : ℂ) + Complex.I * (condExp β Λ B u₁ fI : ℂ)) -
      ((condExp β Λ B u₂ fR : ℂ) + Complex.I * (condExp β Λ B u₂ fI : ℂ))
  by_cases hdiff0 : z = 0
  · rw [hdiff0, norm_zero]; positivity
  set ω : ℂ := star z / (‖z‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr hdiff0), div_self (norm_pos_iff.mpr hdiff0).ne']
  have hnorm_eq_re : ‖z‖ = (ω * z).re := by
    dsimp only [ω]
    rw [div_mul_eq_mul_div, mul_comm (star z) z, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    have hz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hdiff0).ne'
    have hdiv : ((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ) = (‖z‖ : ℂ) := by
      push_cast; field_simp [hz_ne]
    rw [hdiv, Complex.ofReal_re]
  let fω : FiniteBoxConfig N Λ → ℝ := fun U => (ω * F (extendBoxConfig U)).re
  have hfω_cont : Continuous fω := Complex.continuous_re.comp (continuous_const.mul hF_cont)
  have hfω_bdd : ∀ U, |fω U| ≤ (N : ℝ) := fun U => by
    calc |(ω * F (extendBoxConfig U)).re|
        ≤ ‖ω * F (extendBoxConfig U)‖ := Complex.abs_re_le_norm _
      _ = ‖ω‖ * ‖F (extendBoxConfig U)‖ := norm_mul _ _
      _ = ‖F (extendBoxConfig U)‖ := by rw [hω_norm, one_mul]
      _ ≤ (N : ℝ) := hF_norm _
  let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)
  have hcond_ω : ∀ u_B : {l : Λ.boxLinks // l.1 ∈ B} → SUN N,
      (ω * ((condExp β Λ B u_B fR : ℂ) + Complex.I * (condExp β Λ B u_B fI : ℂ))).re =
        condExp β Λ B u_B fω := by
    intro u_B
    have hfω_split : ∀ U, fω U = ω.re * fR U - ω.im * fI U := fun U => by
      simp [fω, fR, fI, F, Complex.mul_re]
    have hre_hC : (ω * ((condExp β Λ B u_B fR : ℂ) + Complex.I * (condExp β Λ B u_B fI : ℂ))).re =
        ω.re * condExp β Λ B u_B fR - ω.im * condExp β Λ B u_B fI := by
      simp [Complex.mul_re]
    rw [hre_hC]
    unfold condExp
    have hrew : (fun u_I => boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fω (eB.symm (u_B, u_I))) =
        fun u_I => ω.re * (boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fR (eB.symm (u_B, u_I))) -
          ω.im * (boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fI (eB.symm (u_B, u_I))) := by
      funext u_I; rw [hfω_split]; ring
    let μI := Measure.pi (fun _ : {l : Λ.boxLinks // l.1 ∉ B} => sunHaarMeasure N)
    have hc1 : Continuous (fun u_I => boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fR (eB.symm (u_B, u_I))) :=
      ((continuous_boxWilsonWeight Λ β).mul hfR_cont).comp
        (continuous_splitPredEquiv_symm.comp (continuous_const.prodMk continuous_id))
    have hc2 : Continuous (fun u_I => boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fI (eB.symm (u_B, u_I))) :=
      ((continuous_boxWilsonWeight Λ β).mul hfI_cont).comp
        (continuous_splitPredEquiv_symm.comp (continuous_const.prodMk continuous_id))
    have hi1 : Integrable (fun u_I => ω.re * (boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fR (eB.symm (u_B, u_I)))) μI :=
      integrable_of_cont (continuous_const.mul hc1)
    have hi2 : Integrable (fun u_I => ω.im * (boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fI (eB.symm (u_B, u_I)))) μI :=
      integrable_of_cont (continuous_const.mul hc2)
    rw [hrew, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
    ring
  have hnorm_le_cond : ‖z‖ ≤ |condExp β Λ B u₁ fω - condExp β Λ B u₂ fω| := by
    rw [hnorm_eq_re]
    have h1 : (ω * z).re =
        (ω * ((condExp β Λ B u₁ fR : ℂ) + Complex.I * (condExp β Λ B u₁ fI : ℂ))).re -
        (ω * ((condExp β Λ B u₂ fR : ℂ) + Complex.I * (condExp β Λ B u₂ fI : ℂ))).re := by
      dsimp only [z]; rw [mul_sub, Complex.sub_re]
    rw [h1, hcond_ω u₁, hcond_ω u₂]
    exact le_abs_self _
  set tB : ℤ := p.site 0 + (n : ℤ)
  let ψ : Link → ℕ := fun l => (tB - l.site 0).toNat
  have hψ_lip : ∀ l l' : Link, l' ∈ linkNeighbors l → ψ l ≤ ψ l' + 1 := by
    intro l l' hnbr
    have hdiff := (linkNeighbors_coord_diff_le_one hnbr 0).1
    rw [abs_le] at hdiff
    dsimp only [ψ]; omega
  let I : Finset Λ.boxLinks := Finset.univ.filter (fun l : Λ.boxLinks => l.1 ∉ B)
  let w : Λ.boxLinks → ℝ := fun l => Real.exp (-m' * (ψ l.1 : ℝ))
  set θ : ℝ := 9 * (if N = 2 then (1 : ℝ) else Real.sqrt 2 / (N : ℝ)) * β * Real.exp (3 * β) * Real.exp m'
  have hcontr := greedy_weighted_oscillation_contraction
    I (singleLinkKernel β Λ) (haarDobrushinMatrix N β Λ) w θ
    (fun j => Real.exp_pos _)
    (fun j hjOut => by
      have hjB : j.1 ∈ B := by
        by_contra hnot
        exact hjOut (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)
      have hψ0 : ψ j.1 = 0 := by
        have ht := hB_time j.1 hjB
        dsimp only [ψ, tB]; omega
      simp [w, hψ0])
    hθ_lt
    (fun i _ => haarDobrushinMatrix_weighted_sum_le hβ.le hm'_nn Λ ψ hψ_lip i)
    (fun i _ g hg => continuous_singleLinkKernel β Λ i hg)
    (fun i _ g hg => oscAt_singleLinkKernel_self β Λ i hg)
    (fun i _ j hne g hg => oscAt_singleLinkKernel_other_haarL2 hN hβ.le Λ hne hg)
    (fun i j => by
      dsimp only [haarDobrushinMatrix]
      split_ifs <;> positivity)
    (condExp β Λ B u₁) (condExp β Λ B u₂)
    (fun i hi g hg => condExp_singleLinkKernel β Λ B u₁ i (Finset.mem_filter.mp hi).2 hg)
    (fun i hi g hg => condExp_singleLinkKernel β Λ B u₂ i (Finset.mem_filter.mp hi).2 hg)
    (fun g hg R hR => abs_condExp_sub_le_osc β Λ B u₁ u₂ hg hR)
    fω hfω_cont
  set SA : Finset Λ.boxLinks := Finset.univ.filter (fun j : Λ.boxLinks => j.1 ∈ A)
  have hsum_restrict : ∑ j : Λ.boxLinks, w j * oscAt j fω = ∑ j ∈ SA, w j * oscAt j fω := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Λ.boxLinks => j.1 ∈ A)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Λ.boxLinks => j.1 ∉ A), w j * oscAt j fω = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hjnot : j.1 ∉ A := (Finset.mem_filter.mp hj).2
        have hosc0 : oscAt j fω = 0 := by
          refine oscAt_eq_zero_of_indep j (bounded_of_continuous_compact hfω_cont) fun U u => ?_
          refine congrArg Complex.re (congrArg (ω * ·) (hF_loc _ _ fun l hlA => ?_))
          unfold extendBoxConfig
          by_cases hl : l ∈ Λ.boxLinks
          · simp only [hl, ↓reduceDIte]
            have hne : (⟨l, hl⟩ : Λ.boxLinks) ≠ j := fun heq => hjnot (congrArg Subtype.val heq ▸ hlA)
            exact Function.update_of_ne hne u U
          · simp [hl]
        rw [hosc0, mul_zero]
    rw [h0, add_zero]
  have hSA_card : SA.card ≤ 4 := by
    have hinj : (SA.image Subtype.val).card = SA.card :=
      Finset.card_image_of_injective SA Subtype.val_injective
    have hsub : SA.image Subtype.val ⊆ A := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    calc SA.card = (SA.image Subtype.val).card := hinj.symm
      _ ≤ A.card := Finset.card_le_card hsub
      _ = 4 := hA_card
  have hsum_le : ∑ j ∈ SA, w j * oscAt j fω ≤ 8 * (N : ℝ) * Real.exp (-m' * (n : ℝ)) := by
    calc ∑ j ∈ SA, w j * oscAt j fω
        ≤ ∑ _j ∈ SA, Real.exp (-m' * (n : ℝ)) * (2 * (N : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjA : j.1 ∈ A := (Finset.mem_filter.mp hj).2
          have hψ_eq : ψ j.1 = n := by
            have ht := hA_time j.1 hjA
            dsimp only [ψ, tB]; omega
          have hw_eq : w j = Real.exp (-m' * (n : ℝ)) := by simp [w, hψ_eq]
          have hosc_le : oscAt j fω ≤ 2 * (N : ℝ) :=
            oscAt_le j fun U u => by
              calc |fω U - fω (Function.update U j u)|
                  ≤ |fω U| + |fω (Function.update U j u)| := abs_sub _ _
                _ ≤ (N : ℝ) + (N : ℝ) := add_le_add (hfω_bdd _) (hfω_bdd _)
                _ = 2 * (N : ℝ) := by ring
          rw [hw_eq]
          exact mul_le_mul_of_nonneg_left hosc_le (Real.exp_pos _).le
      _ = (SA.card : ℝ) * (Real.exp (-m' * (n : ℝ)) * (2 * (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 : ℝ) * (Real.exp (-m' * (n : ℝ)) * (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSA_card) (by positivity)
      _ = 8 * (N : ℝ) * Real.exp (-m' * (n : ℝ)) := by ring
  exact le_trans hnorm_le_cond (le_trans hcontr (hsum_restrict ▸ hsum_le))

/-- **Part 3**: Uniform 4D `SU(N)` plaquette covariance decay under the sharpened Haar-`L²`
    Dobrushin threshold `9 * c_N * β * exp (3 * β) < 1`. -/
theorem dobrushin_haarL2_sharpening :
    ∀ (N : ℕ), 2 ≤ N →
      let cN : ℝ := if N = 2 then 1 else Real.sqrt 2 / (N : ℝ)
      ∀ (β : ℝ), 0 < β → 9 * cN * β * Real.exp (3 * β) < 1 →
        let m : ℝ := Real.log (1 / (9 * cN * β * Real.exp (3 * β)))
        0 < m ∧
        ∀ (Λ : SymmetricBox) (p : Plaquette) (n : ℕ),
          p.dir1 ≠ 0 → p.dir2 ≠ 0 →
          p ∈ Λ.boxPlaquettes → timeShiftPlaquette n p ∈ Λ.boxPlaquettes →
          ‖boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
              (fun U => Matrix.trace (plaquetteHolonomy U p).1)
              (fun U => Matrix.trace (plaquetteHolonomy (timeShiftConfig n U) p).1)‖ ≤
            4 * (N : ℝ) ^ 2 * Real.exp (-m * (n : ℝ)) := by
  intro N hN cN β hβ hcond m
  have hcN_pos : 0 < cN := by
    dsimp only [cN]; split_ifs
    · norm_num
    · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      positivity
  have hα_pos : 0 < 9 * cN * β * Real.exp (3 * β) := by positivity
  have hm_pos : 0 < m := Real.log_pos (by rw [one_lt_div hα_pos]; exact hcond)
  refine ⟨hm_pos, fun Λ p n hp1 hp2 hp_box hpn_box => ?_⟩
  let F : GaugeConfig N → ℂ := fun U => Matrix.trace (plaquetteHolonomy U p).1
  let G : GaugeConfig N → ℂ := fun U => Matrix.trace (plaquetteHolonomy (timeShiftConfig n U) p).1
  have hG_eq : ∀ U : GaugeConfig N, G U = Matrix.trace (plaquetteHolonomy U (timeShiftPlaquette n p)).1 := by
    intro U
    dsimp only [G, plaquetteHolonomy, timeShiftConfig, timeShiftPlaquette]
    have hshift : ∀ (x : Site) (μ : Fin 4),
        timeShiftSite n (shiftSite x μ) = shiftSite (timeShiftSite n x) μ := by
      intro x μ; funext ν
      simp only [timeShiftSite, shiftSite, unitStep]
      (by_cases hν : ν = 0 <;> by_cases hμ : ν = μ <;> by_cases hμ0 : μ = 0 <;>
        simp_all)
      ring
    rw [hshift, hshift]
  have hF_norm : ∀ U : GaugeConfig N, ‖F U‖ ≤ (N : ℝ) := fun U => norm_trace_le_dim _
  have hG_norm : ∀ U : GaugeConfig N, ‖G U‖ ≤ (N : ℝ) := fun U => norm_trace_le_dim _
  have hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) :=
    (continuous_subtype_val.comp (continuous_plaquetteHolonomy_box Λ p)).matrix_trace
  have hG_cont : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)) := by
    have hfun : (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)) =
        fun U => Matrix.trace (plaquetteHolonomy (extendBoxConfig U) (timeShiftPlaquette n p)).1 :=
      funext fun U => hG_eq (extendBoxConfig U)
    rw [hfun]
    exact (continuous_subtype_val.comp (continuous_plaquetteHolonomy_box Λ (timeShiftPlaquette n p))).matrix_trace
  have hZpos : 0 < boxWilsonPartitionFn (sunHaarMeasure N) β Λ :=
    boxWilsonPartitionFn_pos (by omega) (sunHaarMeasure N) hβ.le Λ
  -- Case `n = 0`: direct bound `‖Cov(F, G)‖ ≤ N² ≤ 4 N²`
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    let μΛ := Measure.pi (fun _ : Λ.boxLinks => sunHaarMeasure N)
    let pΛ : FiniteBoxConfig N Λ → ℝ := fun U =>
      (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ * boxWilsonWeight β Λ U
    have hpΛ_cont : Continuous pΛ := continuous_const.mul (continuous_boxWilsonWeight Λ β)
    have hpΛ_nn : ∀ U, 0 ≤ pΛ U := fun U => mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le
    have hpΛ_int : ∫ U, pΛ U ∂μΛ = 1 := by
      simp only [pΛ, integral_const_mul]; exact inv_mul_cancel₀ hZpos.ne'
    have hcov_rew :
        boxWilsonCovariance (sunHaarMeasure N) β Λ F G =
        (∫ U, (pΛ U : ℂ) * (star (F (extendBoxConfig U)) * G (extendBoxConfig U)) ∂μΛ) -
          star (∫ U, (pΛ U : ℂ) * F (extendBoxConfig U) ∂μΛ) *
            (∫ U, (pΛ U : ℂ) * G (extendBoxConfig U) ∂μΛ) := by
      unfold boxWilsonCovariance boxWilsonExpectation
      simp only [pΛ, μΛ, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc, integral_const_mul]
    rw [hcov_rew]
    have hsq := norm_sq_complex_weighted_cov_le hpΛ_cont hpΛ_nn hpΛ_int hF_cont hG_cont
      (D := 2 * (N : ℝ)) (by positivity) (fun U₁ U₂ => by
        calc ‖F (extendBoxConfig U₁) - F (extendBoxConfig U₂)‖
            ≤ ‖F (extendBoxConfig U₁)‖ + ‖F (extendBoxConfig U₂)‖ := norm_sub_le _ _
          _ ≤ (N : ℝ) + (N : ℝ) := add_le_add (hF_norm _) (hF_norm _)
          _ = 2 * (N : ℝ) := by ring)
    have hg_int : ∫ U, pΛ U * ‖G (extendBoxConfig U)‖ ^ 2 ∂μΛ ≤ (N : ℝ) ^ 2 := by
      calc ∫ U, pΛ U * ‖G (extendBoxConfig U)‖ ^ 2 ∂μΛ
          ≤ ∫ U, pΛ U * (N : ℝ) ^ 2 ∂μΛ :=
            integral_mono (integrable_of_cont (hpΛ_cont.mul (hG_cont.norm.pow 2)))
              (integrable_of_cont (hpΛ_cont.mul continuous_const)) fun U =>
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hG_norm _) 2) (hpΛ_nn U)
        _ = (N : ℝ) ^ 2 := by rw [integral_mul_const, hpΛ_int, one_mul]
    have hsq_le : ‖(∫ U, (pΛ U : ℂ) * (star (F (extendBoxConfig U)) * G (extendBoxConfig U)) ∂μΛ) -
        star (∫ U, (pΛ U : ℂ) * F (extendBoxConfig U) ∂μΛ) *
          (∫ U, (pΛ U : ℂ) * G (extendBoxConfig U) ∂μΛ)‖ ^ 2 ≤ (4 * (N : ℝ) ^ 2) ^ 2 := by
      have h1 : ((2 * (N : ℝ)) ^ 2 / 2) * ∫ U, pΛ U * ‖G (extendBoxConfig U)‖ ^ 2 ∂μΛ ≤
          ((2 * (N : ℝ)) ^ 2 / 2) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hg_int (by positivity)
      nlinarith [sq_nonneg (N : ℝ)]
    exact le_of_sq_le_sq' (norm_nonneg _) (by positivity) hsq_le
  -- Case `n ≥ 1`: condition on `B = plaquetteBoundaryLinks (timeShiftPlaquette n p)`
  let B : Finset Link := plaquetteBoundaryLinks (timeShiftPlaquette n p)
  have hG_loc : ∀ U V : GaugeConfig N, (∀ l ∈ B, U l = V l) → G U = G V := by
    intro U V hag
    rw [hG_eq U, hG_eq V]
    dsimp only [plaquetteHolonomy]
    have h1 : (⟨(timeShiftPlaquette n p).site, (timeShiftPlaquette n p).dir1⟩ : Link) ∈ B := by
      unfold B plaquetteBoundaryLinks; simp
    have h2 : (⟨shiftSite (timeShiftPlaquette n p).site (timeShiftPlaquette n p).dir1,
        (timeShiftPlaquette n p).dir2⟩ : Link) ∈ B := by
      unfold B plaquetteBoundaryLinks; simp
    have h3 : (⟨shiftSite (timeShiftPlaquette n p).site (timeShiftPlaquette n p).dir2,
        (timeShiftPlaquette n p).dir1⟩ : Link) ∈ B := by
      unfold B plaquetteBoundaryLinks; simp
    have h4 : (⟨(timeShiftPlaquette n p).site, (timeShiftPlaquette n p).dir2⟩ : Link) ∈ B := by
      unfold B plaquetteBoundaryLinks; simp
    rw [hag _ h1, hag _ h2, hag _ h3, hag _ h4]
  let eB := splitPredEquiv (α := SUN N) (fun l : Λ.boxLinks => l.1 ∈ B)
  let V_B := {l : Λ.boxLinks // l.1 ∈ B}
  let V_I := {l : Λ.boxLinks // l.1 ∉ B}
  let μB := Measure.pi (fun _ : V_B => sunHaarMeasure N)
  let μI := Measure.pi (fun _ : V_I => sunHaarMeasure N)
  have hmpB := measurePreserving_splitPredEquiv_symm (sunHaarMeasure N)
    (fun l : Λ.boxLinks => l.1 ∈ B)
  let fR : FiniteBoxConfig N Λ → ℝ := fun U => (F (extendBoxConfig U)).re
  let fI : FiniteBoxConfig N Λ → ℝ := fun U => (F (extendBoxConfig U)).im
  have hfR_cont : Continuous fR := Complex.continuous_re.comp hF_cont
  have hfI_cont : Continuous fI := Complex.continuous_im.comp hF_cont
  let hC : (V_B → SUN N) → ℂ := fun u_B =>
    (condExp β Λ B u_B fR : ℂ) + Complex.I * (condExp β Λ B u_B fI : ℂ)
  let gB : (V_B → SUN N) → ℂ := fun u_B => G (extendBoxConfig (eB.symm (u_B, fun _ => 1)))
  let pB : (V_B → SUN N) → ℝ := fun u_B =>
    (boxWilsonPartitionFn (sunHaarMeasure N) β Λ)⁻¹ * condZ β Λ B u_B
  have hhC_cont : Continuous hC :=
    (Complex.continuous_ofReal.comp (continuous_condExp β Λ B hfR_cont)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_condExp β Λ B hfI_cont)))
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
    simp only [pB, integral_const_mul, ← hZ_split]
    exact inv_mul_cancel₀ hZpos.ne'
  have hinner_F : ∀ u_B : V_B → SUN N,
      ∫ u_I, (boxWilsonWeight β Λ (eB.symm (u_B, u_I)) : ℂ) * F (extendBoxConfig (eB.symm (u_B, u_I))) ∂μI =
        (condZ β Λ B u_B : ℂ) * hC u_B := by
    intro u_B
    have hsplit_F : ∀ u_I,
        (boxWilsonWeight β Λ (eB.symm (u_B, u_I)) : ℂ) * F (extendBoxConfig (eB.symm (u_B, u_I))) =
          ((boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fR (eB.symm (u_B, u_I)) : ℝ) : ℂ) +
          Complex.I * ((boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fI (eB.symm (u_B, u_I)) : ℝ) : ℂ) := by
      intro u_I
      conv_lhs => rw [← Complex.re_add_im (F (extendBoxConfig (eB.symm (u_B, u_I))))]
      simp only [fR, fI, Complex.ofReal_mul]; ring
    simp_rw [hsplit_F]
    have hc1 : Continuous (fun u_I => boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fR (eB.symm (u_B, u_I))) :=
      ((continuous_boxWilsonWeight Λ β).mul hfR_cont).comp
        (continuous_splitPredEquiv_symm.comp (continuous_const.prodMk continuous_id))
    have hc2 : Continuous (fun u_I => boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fI (eB.symm (u_B, u_I))) :=
      ((continuous_boxWilsonWeight Λ β).mul hfI_cont).comp
        (continuous_splitPredEquiv_symm.comp (continuous_const.prodMk continuous_id))
    have hi1 : Integrable (fun u_I => ((boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fR (eB.symm (u_B, u_I)) : ℝ) : ℂ)) μI :=
      (Complex.continuous_ofReal.comp hc1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun u_I => Complex.I * ((boxWilsonWeight β Λ (eB.symm (u_B, u_I)) * fI (eB.symm (u_B, u_I)) : ℝ) : ℂ)) μI :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hc2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add hi1 hi2, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
    have hZ_ne : condZ β Λ B u_B ≠ 0 := (condZ_pos β Λ B u_B).ne'
    dsimp only [hC, condExp]
    have hZ_neC : (condZ β Λ B u_B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_ne
    push_cast
    field_simp [hZ_neC]
    rfl
  have hEF : boxWilsonExpectation (sunHaarMeasure N) β Λ F = ∫ u_B, (pB u_B : ℂ) * hC u_B ∂μB := by
    unfold boxWilsonExpectation
    have hint_wf : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) =>
          (boxWilsonWeight β Λ (eB.symm z) : ℂ) * F (extendBoxConfig (eB.symm z))) (μB.prod μI) :=
      (((Complex.continuous_ofReal.comp (continuous_boxWilsonWeight Λ β)).mul hF_cont).comp
        continuous_splitPredEquiv_symm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← hmpB.integral_comp' (fun U => (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)),
      integral_prod _ hint_wf, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
    dsimp only
    rw [hinner_F u_B]
    simp only [pB, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
  have hEG : boxWilsonExpectation (sunHaarMeasure N) β Λ G = ∫ u_B, (pB u_B : ℂ) * gB u_B ∂μB := by
    unfold boxWilsonExpectation
    have hint_wg : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) =>
          (boxWilsonWeight β Λ (eB.symm z) : ℂ) * G (extendBoxConfig (eB.symm z))) (μB.prod μI) :=
      (((Complex.continuous_ofReal.comp (continuous_boxWilsonWeight Λ β)).mul hG_cont).comp
        continuous_splitPredEquiv_symm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← hmpB.integral_comp' (fun U => (boxWilsonWeight β Λ U : ℂ) * G (extendBoxConfig U)),
      integral_prod _ hint_wg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
    dsimp only
    simp_rw [hgB_eq u_B]
    rw [integral_mul_const, integral_complex_ofReal]
    simp only [pB, condZ, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
    rfl
  have hEFG : boxWilsonExpectation (sunHaarMeasure N) β Λ (fun U => star (F U) * G U) =
      ∫ u_B, (pB u_B : ℂ) * (star (hC u_B) * gB u_B) ∂μB := by
    unfold boxWilsonExpectation
    have hint_wfg : Integrable
        (fun z : (V_B → SUN N) × (V_I → SUN N) =>
          (boxWilsonWeight β Λ (eB.symm z) : ℂ) *
            (star (F (extendBoxConfig (eB.symm z))) * G (extendBoxConfig (eB.symm z)))) (μB.prod μI) :=
      (((Complex.continuous_ofReal.comp (continuous_boxWilsonWeight Λ β)).mul
        ((continuous_star.comp hF_cont).mul hG_cont)).comp
        continuous_splitPredEquiv_symm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← hmpB.integral_comp' (fun U => (boxWilsonWeight β Λ U : ℂ) * (star (F (extendBoxConfig U)) * G (extendBoxConfig U))),
      integral_prod _ hint_wfg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
    dsimp only
    have hinner :
        (fun u_I => (boxWilsonWeight β Λ (eB.symm (u_B, u_I)) : ℂ) *
          (star (F (extendBoxConfig (eB.symm (u_B, u_I)))) * G (extendBoxConfig (eB.symm (u_B, u_I))))) =
        fun u_I => star ((boxWilsonWeight β Λ (eB.symm (u_B, u_I)) : ℂ) *
          F (extendBoxConfig (eB.symm (u_B, u_I)))) * gB u_B := by
      funext u_I
      rw [hgB_eq u_B u_I, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hinner, integral_mul_const, integral_complex_star, hinner_F u_B, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    simp only [pB, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have hcov_split : boxWilsonCovariance (sunHaarMeasure N) β Λ F G =
      (∫ u_B, (pB u_B : ℂ) * (star (hC u_B) * gB u_B) ∂μB) -
        star (∫ u_B, (pB u_B : ℂ) * hC u_B ∂μB) * (∫ u_B, (pB u_B : ℂ) * gB u_B ∂μB) := by
    unfold boxWilsonCovariance
    rw [hEFG, hEF, hEG]
  have hgB_L2 : ∫ u_B, pB u_B * ‖gB u_B‖ ^ 2 ∂μB ≤ Real.exp (6 * β) := by
    have heq : ∫ u_B, pB u_B * ‖gB u_B‖ ^ 2 ∂μB =
        boxWilsonExpectationReal β Λ (fun U : GaugeConfig N => ‖Matrix.trace (plaquetteHolonomy U (timeShiftPlaquette n p)).1‖ ^ 2) := by
      unfold boxWilsonExpectationReal
      have hint_g2 : Integrable
          (fun z : (V_B → SUN N) × (V_I → SUN N) =>
            boxWilsonWeight β Λ (eB.symm z) *
              ‖Matrix.trace (plaquetteHolonomy (extendBoxConfig (eB.symm z)) (timeShiftPlaquette n p)).1‖ ^ 2)
          (μB.prod μI) :=
        integrable_of_cont (((continuous_boxWilsonWeight Λ β).mul
          ((continuous_subtype_val.comp (continuous_plaquetteHolonomy_box Λ (timeShiftPlaquette n p))).matrix_trace.norm.pow 2)).comp
            continuous_splitPredEquiv_symm)
      rw [← hmpB.integral_comp' (fun U => boxWilsonWeight β Λ U *
          ‖Matrix.trace (plaquetteHolonomy (extendBoxConfig U) (timeShiftPlaquette n p)).1‖ ^ 2),
        integral_prod _ hint_g2, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u_B => ?_)
      dsimp only
      have hrew : ∀ u_I, ‖Matrix.trace (plaquetteHolonomy (extendBoxConfig (eB.symm (u_B, u_I))) (timeShiftPlaquette n p)).1‖ ^ 2 =
          ‖gB u_B‖ ^ 2 := fun u_I => by rw [← hG_eq, hgB_eq u_B u_I]
      simp_rw [hrew]
      rw [integral_mul_const]
      simp only [pB, condZ]; ring
    rw [heq]
    exact boxWilsonExpectationReal_norm_sq_plaquette_le hN hβ.le Λ hpn_box
  refine le_mul_exp_of_forall_lt hm_pos fun m' hm'_nn hm'_lt => ?_
  have hθ_lt : 9 * cN * β * Real.exp (3 * β) * Real.exp m' < 1 := by
    have hexp_lt : Real.exp m' < Real.exp m := Real.exp_lt_exp.mpr hm'_lt
    have hexp_m : Real.exp m = 1 / (9 * cN * β * Real.exp (3 * β)) :=
      Real.exp_log (div_pos zero_lt_one hα_pos)
    rw [hexp_m] at hexp_lt
    calc (9 * cN * β * Real.exp (3 * β)) * Real.exp m'
        < (9 * cN * β * Real.exp (3 * β)) * (1 / (9 * cN * β * Real.exp (3 * β))) :=
          mul_lt_mul_of_pos_left hexp_lt hα_pos
      _ = 1 := by field_simp [hα_pos.ne']
  have hhC_diam : ∀ u₁ u₂ : V_B → SUN N,
      ‖hC u₁ - hC u₂‖ ≤ 8 * (N : ℝ) * Real.exp (-m' * (n : ℝ)) := fun u₁ u₂ =>
    haarL2_plaquette_condExp_diam hN hβ hm'_nn Λ p n hp1 hp2 hθ_lt u₁ u₂
  rw [hcov_split]
  have hcov_sq := norm_sq_complex_weighted_cov_le hpB_cont hpB_nn hpB_int hhC_cont hgB_cont
    (D := 8 * (N : ℝ) * Real.exp (-m' * (n : ℝ))) (by positivity) hhC_diam
  have hpref := sqrt_two_mul_exp_three_beta_le_N hN hβ hcond
  have hfinal_sq :
      ‖(∫ u_B, (pB u_B : ℂ) * (star (hC u_B) * gB u_B) ∂μB) -
        star (∫ u_B, (pB u_B : ℂ) * hC u_B ∂μB) * (∫ u_B, (pB u_B : ℂ) * gB u_B ∂μB)‖ ^ 2 ≤
      (4 * (N : ℝ) ^ 2 * Real.exp (-m' * (n : ℝ))) ^ 2 := by
    have hstep1 : ((8 * (N : ℝ) * Real.exp (-m' * (n : ℝ))) ^ 2 / 2) *
        (∫ u_B, pB u_B * ‖gB u_B‖ ^ 2 ∂μB) ≤
        ((8 * (N : ℝ) * Real.exp (-m' * (n : ℝ))) ^ 2 / 2) * Real.exp (6 * β) :=
      mul_le_mul_of_nonneg_left hgB_L2 (by positivity)
    have hstep2 : ((8 * (N : ℝ) * Real.exp (-m' * (n : ℝ))) ^ 2 / 2) * Real.exp (6 * β) =
        (4 * (N : ℝ) * (Real.sqrt 2 * Real.exp (3 * β)) * Real.exp (-m' * (n : ℝ))) ^ 2 := by
      have hsq2 : (Real.sqrt 2 * Real.exp (3 * β)) ^ 2 = 2 * Real.exp (6 * β) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq, ← Real.exp_add]
        congr 2; ring
      calc ((8 * (N : ℝ) * Real.exp (-m' * (n : ℝ))) ^ 2 / 2) * Real.exp (6 * β)
          = 16 * (N : ℝ) ^ 2 * (2 * Real.exp (6 * β)) * (Real.exp (-m' * (n : ℝ))) ^ 2 := by ring
        _ = 16 * (N : ℝ) ^ 2 * (Real.sqrt 2 * Real.exp (3 * β)) ^ 2 *
              (Real.exp (-m' * (n : ℝ))) ^ 2 := by rw [hsq2]
        _ = _ := by ring
    have hstep3 : 4 * (N : ℝ) * (Real.sqrt 2 * Real.exp (3 * β)) * Real.exp (-m' * (n : ℝ)) ≤
        4 * (N : ℝ) ^ 2 * Real.exp (-m' * (n : ℝ)) := by
      have h1 : 4 * (N : ℝ) * (Real.sqrt 2 * Real.exp (3 * β)) ≤ 4 * (N : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hpref (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-m' * (n : ℝ))).le
      linarith [show 4 * (N : ℝ) * (N : ℝ) * Real.exp (-m' * (n : ℝ)) =
        4 * (N : ℝ) ^ 2 * Real.exp (-m' * (n : ℝ)) by ring]
    have hstep4 := pow_le_pow_left₀ (by positivity) hstep3 2
    linarith
  exact le_of_sq_le_sq' (norm_nonneg _) (by positivity) hfinal_sq

/-! ## Section 6: Final Assembly for Gap `YM-W529` -/

/-- Complete proof of `Stmt_OSSusceptibilityAndBlockDobrushin` (`YM-W529`). -/
theorem os_susceptibility_and_block_dobrushin : Stmt_OSSusceptibilityAndBlockDobrushin :=
  ⟨fun Q _ _ hs hM => hasMassGap_iff_discrete_susceptibility Q hs hM,
   fun Q p _ _ hs hM => hasMassGap_iff_rising_moment Q p hs hM,
   fun ν _ hsupp => spectral_localization_and_geom_moments ν hsupp,
   gaplessL2Model_counterexample,
   overlapping_block_dobrushin_shlosman_decay,
   dobrushin_haarL2_sharpening⟩

end YangMillsMassGap.Research.SusceptibilityDobrushin
