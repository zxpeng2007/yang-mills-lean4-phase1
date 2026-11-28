import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.LatticeSchwingerDyson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Weak-Coupling Balaban Small-Field / Large-Field RG Foundations (`YM-RG01`, `YM-RG02`)

This module opens the weak-coupling renormalization-group track for 4D `SU(N)` Wilson
lattice gauge theory, establishing two foundational analytical estimates:

1. **Exact Temporal (Axial) Gauge Fixing & Small-Field Lie-Algebra Quadratic Coercivity (`YM-RG01`)**:
   - Explicit parallel-transport gauge transformation `axialGaugeTransform U : GaugeTransform N`
     normalized to `1` on the `t = 0` spatial hyperplane (`x 0 = 0`) that fixes every temporal
     link (`l.dir = 0`) on `ℤ⁴` (in particular every temporal link in `Λ.boxLinks`) to `1 ∈ SU(N)`
     while preserving the Wilson action `wilsonAction β Λ.boxPlaquettes`.
   - Exact spectral evaluation of the Frobenius norm squared `frobNormSq X = ∑ k, λ_k²` and the
     Wilson plaquette density `1 - (1/N) Re Tr(exp(X)) = (1/N) ∑ k, (1 - cos λ_k)` for every
     `X ∈ su(N)`, yielding the global upper bound `(1 / (2 N)) * frobNormSq X` and the
     small-field (`frobNormSq X ≤ 1`) lower bound `(1 / (4 N)) * frobNormSq X`.

2. **Balaban Small-Field Partition Lower Bound & Large-Field Peierls Exponential Suppression (`YM-RG02`)**:
   - Strict positivity of the canonical `SU(N)` Haar measure on every small neighborhood
     `smallBall r` (`r > 0`) of the identity `1 ∈ SU(N)`.
   - Small-field Gaussian-neighborhood lower bound on the finite-volume Wilson partition function:
     for any `η > 0`, there exists a `β`-independent geometric constant `v₀ > 0` such that
     `boxWilsonPartitionFn μHaar β Λ ≥ v₀ * exp(-β η |P_Λ|)` for all `β ≥ 0`.
   - Exact large-field exponential suppression of the event
     `largeFieldEvent Λ B ε = { U | ∀ p ∈ B, ε ≤ wilsonPlaquetteDensity (extendBoxConfig U) p }`
     at rate `exp(-β (ε |B| - η |P_Λ|))`, specializing for every nonempty `B ⊆ Λ.boxPlaquettes`
     to `P_{Λ, β}(largeFieldEvent Λ B ε) ≤ C * exp(-β (ε / 2) |B|)` uniformly for all `β ≥ 0`.
-/

noncomputable section

open scoped BigOperators ENNReal
open YangMillsMassGap MeasureTheory Topology Filter

namespace YangMillsMassGap.Research.BalabanSmallField

/-! ## Part 1A: Exact Complete Temporal (Axial) Gauge Fixing on `ℤ⁴` and Any `SymmetricBox` -/

/-- Replace the Euclidean time coordinate (`μ = 0`) of a lattice site `x` with `t : ℤ`,
    leaving all spatial coordinates unchanged. -/
def setTime (x : Site) (t : ℤ) : Site :=
  fun μ => if μ = 0 then t else x μ

lemma setTime_zero_coord (x : Site) (t : ℤ) : setTime x t 0 = t := by
  simp [setTime]

lemma setTime_self (x : Site) : setTime x (x 0) = x := by
  funext μ
  by_cases h : μ = 0
  · subst h; simp [setTime]
  · simp [setTime, h]

lemma setTime_shiftSite_zero (x : Site) (t : ℤ) :
    setTime (shiftSite x 0) t = setTime x t := by
  funext μ
  by_cases h : μ = 0
  · subst h; simp [setTime]
  · simp [setTime, shiftSite, unitStep, h]

lemma shiftSite_zero_coord (x : Site) : shiftSite x 0 0 = x 0 + 1 := by
  simp [shiftSite, unitStep]

/-- Forward temporal parallel transport from `t = 0` to `t = +n`:
    `g(n, x⃗) = U_{(0, x⃗), 0} U_{(1, x⃗), 0} ⋯ U_{(n - 1, x⃗), 0}`. -/
def axialGaugePos {N : ℕ} (U : GaugeConfig N) (x : Site) : ℕ → SUN N
  | 0 => 1
  | n + 1 => axialGaugePos U x n * U ⟨setTime x (n : ℤ), 0⟩

/-- Backward temporal parallel transport from `t = 0` to `t = -n`:
    `g(-n, x⃗) = U_{(-1, x⃗), 0}⁻¹ U_{(-2, x⃗), 0}⁻¹ ⋯ U_{(-n, x⃗), 0}⁻¹`. -/
def axialGaugeNeg {N : ℕ} (U : GaugeConfig N) (x : Site) : ℕ → SUN N
  | 0 => 1
  | n + 1 => axialGaugeNeg U x n * (U ⟨setTime x (-((n + 1 : ℕ) : ℤ)), 0⟩)⁻¹

lemma axialGaugePos_shiftSite_zero {N : ℕ} (U : GaugeConfig N) (x : Site) :
    ∀ n : ℕ, axialGaugePos U (shiftSite x 0) n = axialGaugePos U x n
  | 0 => rfl
  | n + 1 => by
    simp only [axialGaugePos, axialGaugePos_shiftSite_zero U x n, setTime_shiftSite_zero]

lemma axialGaugeNeg_shiftSite_zero {N : ℕ} (U : GaugeConfig N) (x : Site) :
    ∀ n : ℕ, axialGaugeNeg U (shiftSite x 0) n = axialGaugeNeg U x n
  | 0 => rfl
  | n + 1 => by
    simp only [axialGaugeNeg, axialGaugeNeg_shiftSite_zero U x n, setTime_shiftSite_zero]

/-- Explicit complete temporal (axial) gauge transformation `g : Site → SU(N)` constructed
    by recursive parallel transport outward from the `t = 0` spatial hyperplane. -/
def axialGaugeTransform {N : ℕ} (U : GaugeConfig N) : GaugeTransform N :=
  fun x =>
    match x 0 with
    | Int.ofNat n => axialGaugePos U x n
    | Int.negSucc n => axialGaugeNeg U x (n + 1)

/-- Normalization of `axialGaugeTransform` on the `t = 0` spatial hyperplane. -/
theorem axialGaugeTransform_eq_one_of_time_zero {N : ℕ} (U : GaugeConfig N)
    (x : Site) (hx : x 0 = 0) :
    axialGaugeTransform U x = 1 := by
  unfold axialGaugeTransform
  rw [hx]
  rfl

/-- Exact parallel-transport recursion `g(x + e₀) = g(x) U_{x, 0}` at every site `x ∈ ℤ⁴`. -/
theorem axialGaugeTransform_shiftSite_zero {N : ℕ} (U : GaugeConfig N) (x : Site) :
    axialGaugeTransform U (shiftSite x 0) = axialGaugeTransform U x * U ⟨x, 0⟩ := by
  unfold axialGaugeTransform
  have hcoord : shiftSite x 0 0 = x 0 + 1 := shiftSite_zero_coord x
  cases hx : x 0 with
  | ofNat n =>
    have hnext : shiftSite x 0 0 = Int.ofNat (n + 1) := by
      rw [hcoord, hx]; rfl
    rw [hnext]
    simp only [axialGaugePos, axialGaugePos_shiftSite_zero, setTime_shiftSite_zero]
    have hset : setTime x (n : ℤ) = x := by
      have : (n : ℤ) = x 0 := hx.symm
      rw [this, setTime_self]
    rw [hset]
  | negSucc n =>
    cases n with
    | zero =>
      have hnext : shiftSite x 0 0 = Int.ofNat 0 := by
        rw [hcoord, hx]; rfl
      rw [hnext]
      simp only [axialGaugePos, axialGaugeNeg, one_mul]
      have hset : setTime x (-((0 + 1 : ℕ) : ℤ)) = x := by
        have : (-((0 + 1 : ℕ) : ℤ)) = x 0 := by rw [hx]; rfl
        rw [this, setTime_self]
      rw [hset, inv_mul_cancel]
    | succ m =>
      have hnext : shiftSite x 0 0 = Int.negSucc m := by
        rw [hcoord, hx]
        omega
      rw [hnext]
      simp only [axialGaugeNeg, axialGaugeNeg_shiftSite_zero, setTime_shiftSite_zero]
      have hset : setTime x (-((m + 1 + 1 : ℕ) : ℤ)) = x := by
        have : (-((m + 1 + 1 : ℕ) : ℤ)) = x 0 := by rw [hx]; omega
        rw [this, setTime_self]
      rw [hset, mul_assoc, inv_mul_cancel, mul_one]

/-- Complete temporal gauge fixing: every temporal link (`l.dir = 0`) on `ℤ⁴` is set to `1`. -/
theorem gaugeAct_axialGaugeTransform_temporal {N : ℕ} (U : GaugeConfig N)
    (l : Link) (hdir : l.dir = 0) :
    gaugeAct (axialGaugeTransform U) U l = 1 := by
  cases l with
  | mk x μ =>
    simp only at hdir
    subst hdir
    unfold gaugeAct
    simp only
    rw [axialGaugeTransform_shiftSite_zero U x, mul_inv_cancel]

/-- Gauge invariance of `wilsonPlaquetteDensity` under any local gauge transformation. -/
lemma wilsonPlaquetteDensity_gaugeAct {N : ℕ} (g : GaugeTransform N) (U : GaugeConfig N)
    (p : Plaquette) :
    wilsonPlaquetteDensity (gaugeAct g U) p = wilsonPlaquetteDensity U p := by
  have hcomm : shiftSite (shiftSite p.site p.dir1) p.dir2 =
      shiftSite (shiftSite p.site p.dir2) p.dir1 := by
    funext α
    simp [shiftSite, unitStep]
    ring
  have hcov : plaquetteHolonomy (gaugeAct g U) p =
      g p.site * plaquetteHolonomy U p * (g p.site)⁻¹ := by
    simp only [plaquetteHolonomy, gaugeAct, mul_inv_rev, inv_inv, hcomm, mul_assoc]
    simp only [← mul_assoc, inv_mul_cancel, one_mul]
  have htr : Matrix.trace (g p.site * plaquetteHolonomy U p * (g p.site)⁻¹).1 =
      Matrix.trace (plaquetteHolonomy U p).1 := by
    change Matrix.trace ((g p.site).1 * (plaquetteHolonomy U p).1 * (g p.site)⁻¹.1) = _
    rw [Matrix.trace_mul_cycle]
    have h1 : (g p.site)⁻¹.1 * (g p.site).1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel (g p.site))
    rw [h1, Matrix.one_mul]
  unfold wilsonPlaquetteDensity
  rw [hcov, htr]

/-- Gauge invariance of the total Wilson action `wilsonAction` on any finite plaquette set. -/
lemma wilsonAction_gaugeAct {N : ℕ} (β : ℝ) (P : Finset Plaquette)
    (g : GaugeTransform N) (U : GaugeConfig N) :
    wilsonAction β P (gaugeAct g U) = wilsonAction β P U := by
  unfold wilsonAction
  have hsum : (∑ p ∈ P, wilsonPlaquetteDensity (gaugeAct g U) p) =
      ∑ p ∈ P, wilsonPlaquetteDensity U p :=
    Finset.sum_congr rfl fun p _ => wilsonPlaquetteDensity_gaugeAct g U p
  rw [hsum]

/-! ## Part 1B: Exact Small-Field Lie-Algebra Quadratic Coercivity on `SU(N)` -/

/-- Hilbert–Schmidt / Frobenius norm squared `‖X‖_F² = ∑_{i,j} ‖X_{ij}‖²` on `M_N(ℂ)`. -/
def frobNormSq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2

lemma frobNormSq_nonneg {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ frobNormSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exact Hilbert–Schmidt trace identity `frobNormSq A = Re Tr(A A†)`. -/
lemma frobNormSq_eq_re_trace_mul_star {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = (Matrix.trace (A * star A)).re := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum,
    SUNHaar.re_mul_star_eq_norm_sq]

/-- Global elementary trigonometric upper bound `1 - cos θ ≤ (1 / 2) θ²` for all `θ : ℝ`. -/
lemma one_sub_cos_le_half_sq (θ : ℝ) :
    1 - Real.cos θ ≤ (1 / 2 : ℝ) * θ ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h1 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsin 2
    simpa [sq_abs] using h1
  linarith

/-- Small-angle elementary trigonometric lower bound `(1 / 4) θ² ≤ 1 - cos θ` for `|θ| ≤ 1`. -/
lemma quarter_sq_le_one_sub_cos {θ : ℝ} (hθ : |θ| ≤ 1) :
    (1 / 4 : ℝ) * θ ^ 2 ≤ 1 - Real.cos θ := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 / 4 : ℝ) * t ^ 2 ≤ 1 - Real.cos t by
    rcases le_total 0 θ with h0 | h0
    · exact hpos θ h0 (by rwa [abs_of_nonneg h0] at hθ)
    · have h1 := hpos (-θ) (neg_nonneg.mpr h0) (by rwa [abs_of_nonpos h0] at hθ)
      simpa [Real.cos_neg] using h1
  intro t ht0 ht1
  -- Step 1: On `[0, 1]`, `g(u) = sin u - (1/2) u` has derivative `cos u - 1/2 ≥ 0`, hence `g ≥ 0`.
  let g : ℝ → ℝ := fun u => Real.sin u - (1 / 2 : ℝ) * u
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_const.mul continuous_id)).continuousOn
    · exact ((Real.differentiable_sin.sub
        (differentiable_const _ |>.mul differentiable_id)).differentiableOn)
    · intro u hu
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
      have hu0 : 0 ≤ u := hu_mem.1
      have hu1 : u ≤ 1 := hu_mem.2
      have hderiv : HasDerivAt g (Real.cos u - (1 / 2 : ℝ)) u := by
        have h1 := Real.hasDerivAt_sin u
        have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2 : ℝ) u := by
          simpa using (hasDerivAt_id u).const_mul (1 / 2 : ℝ)
        exact h1.sub h2
      rw [hderiv.deriv]
      have hup := one_sub_cos_le_half_sq u
      have husq : u ^ 2 ≤ 1 := by nlinarith
      linarith
  have hg_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u := by
    intro u hu
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono ⟨le_rfl, zero_le_one⟩ hu hu.1
  -- Step 2: On `[0, 1]`, `f(u) = (1 - cos u) - (1/4) u²` has derivative `g(u) ≥ 0`, hence `f ≥ 0`.
  let f : ℝ → ℝ := fun u => (1 - Real.cos u) - (1 / 4 : ℝ) * u ^ 2
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact ((continuous_const.sub Real.continuous_cos).sub
        (continuous_const.mul (continuous_pow 2))).continuousOn
    · exact (((differentiable_const _).sub Real.differentiable_cos).sub
        ((differentiable_const _).mul (differentiable_pow 2))).differentiableOn
    · intro u hu
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
      have hderiv : HasDerivAt f (g u) u := by
        have h1 : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin u) u := by
          have hsub : HasDerivAt (fun x : ℝ => (1 : ℝ) - Real.cos x) (0 - -Real.sin u) u :=
            (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)
          simpa using hsub
        have h2 : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * x ^ 2) ((1 / 2 : ℝ) * u) u := by
          have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
            simpa using hasDerivAt_pow 2 u
          convert hp.const_mul (1 / 4 : ℝ) using 1
          ring
        exact h1.sub h2
      rw [hderiv.deriv]
      exact hg_nonneg u hu_mem
  have hf0 : f 0 = 0 := by simp [f]
  have hft : 0 ≤ f t := by
    rw [← hf0]
    exact hf_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [f] at hft
  linarith

/-- Spectral representation of both `frobNormSq X` and `Re Tr(exp(X))` for every `X ∈ su(N)`:
    there exist real eigenvalues `λ : Fin N → ℝ` (namely those of the Hermitian matrix `i X`)
    such that `frobNormSq X = ∑ k, (λ k)²` and `Re Tr(exp(X)) = ∑ k, cos(λ k)`. -/
theorem spectral_frobNormSq_and_re_trace_expSU {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    ∃ ev : Fin N → ℝ,
      frobNormSq X = ∑ k : Fin N, (ev k) ^ 2 ∧
      (Matrix.trace (LatticeSchwingerDyson.expSU X hX 1).1).re = ∑ k : Fin N, Real.cos (ev k) := by
  set H : Matrix (Fin N) (Fin N) ℂ := Complex.I • X with hHdef
  have hH : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hHdef, Matrix.conjTranspose_smul]
    have hXs : Matrix.conjTranspose X = -X := hX.1
    rw [hXs]
    simp [smul_neg]
  set V := hH.eigenvectorUnitary
  set ev : Fin N → ℝ := hH.eigenvalues
  set lam : Fin N → ℂ := RCLike.ofReal ∘ ev
  have hspec : H = (V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal lam *
      star (V : Matrix (Fin N) (Fin N) ℂ) := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hVu : star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem V.2
  have hVinv : star (V : Matrix (Fin N) (Fin N) ℂ) = (V : Matrix (Fin N) (Fin N) ℂ)⁻¹ :=
    (Matrix.inv_eq_left_inv hVu).symm
  have hVunit : IsUnit (V : Matrix (Fin N) (Fin N) ℂ) := by
    have : IsUnit (V : Matrix (Fin N) (Fin N) ℂ).det := by
      have h := congrArg Matrix.det hVu
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact IsUnit.of_mul_eq_one_right _ h
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  refine ⟨ev, ?_, ?_⟩
  · -- Part 1: `frobNormSq X = ∑ k, (ev k)^2`
    rw [frobNormSq_eq_re_trace_mul_star]
    have hXstar : X * star X = H * H := by
      rw [hX.1, hHdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
      simp
    have hHH : H * H = (V : Matrix (Fin N) (Fin N) ℂ) *
        (Matrix.diagonal lam * Matrix.diagonal lam) * star (V : Matrix (Fin N) (Fin N) ℂ) := by
      calc H * H
          = ((V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal lam *
              star (V : Matrix (Fin N) (Fin N) ℂ)) *
            ((V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal lam *
              star (V : Matrix (Fin N) (Fin N) ℂ)) := by rw [← hspec]
        _ = (V : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal lam *
              (star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)) *
              Matrix.diagonal lam * star (V : Matrix (Fin N) (Fin N) ℂ) := by
                simp only [Matrix.mul_assoc]
        _ = (V : Matrix (Fin N) (Fin N) ℂ) *
              (Matrix.diagonal lam * Matrix.diagonal lam) *
              star (V : Matrix (Fin N) (Fin N) ℂ) := by
                rw [hVu, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
    have htr : Matrix.trace (H * H) = Matrix.trace (Matrix.diagonal lam * Matrix.diagonal lam) := by
      rw [hHH, Matrix.trace_mul_cycle, hVu, Matrix.one_mul]
    rw [hXstar, htr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [lam, sq]
  · -- Part 2: `(Matrix.trace (expSU X hX 1).1).re = ∑ k, Real.cos (ev k)`
    rw [LatticeSchwingerDyson.expSU_val, one_smul]
    have hXeq : X = (V : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal ((-Complex.I) • lam) * (V : Matrix (Fin N) (Fin N) ℂ)⁻¹ := by
      have h1 : X = (-Complex.I) • H := by
        rw [hHdef, smul_smul]
        simp
      rw [h1, hspec, ← hVinv, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hXeq, Matrix.exp_conj _ _ hVunit, Matrix.exp_diagonal]
    have htr : Matrix.trace ((V : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (NormedSpace.exp ((-Complex.I) • lam)) *
        (V : Matrix (Fin N) (Fin N) ℂ)⁻¹) =
        Matrix.trace (Matrix.diagonal (NormedSpace.exp ((-Complex.I) • lam))) := by
      rw [Matrix.trace_mul_cycle, ← hVinv, hVu, Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul, lam,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [Complex.exp_re]
    simp [Real.cos_neg]

/-- Global quadratic upper bound on the `SU(N)` Wilson plaquette density for every `X ∈ su(N)`. -/
theorem wilson_expSU_le_quadratic {N : ℕ} (hN : 2 ≤ N)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (LatticeSchwingerDyson.expSU X hX 1).1).re ≤
      (1 / (2 * (N : ℝ))) * frobNormSq X := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  obtain ⟨ev, hfrob, htr⟩ := spectral_frobNormSq_and_re_trace_expSU X hX
  rw [htr, hfrob]
  have hrew : 1 - ((1 : ℝ) / (N : ℝ)) * ∑ k : Fin N, Real.cos (ev k) =
      ((1 : ℝ) / (N : ℝ)) * ∑ k : Fin N, (1 - Real.cos (ev k)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp [hNne]
  rw [hrew]
  have hsum : ∑ k : Fin N, (1 - Real.cos (ev k)) ≤
      ∑ k : Fin N, (1 / 2 : ℝ) * (ev k) ^ 2 :=
    Finset.sum_le_sum fun k _ => one_sub_cos_le_half_sq (ev k)
  rw [← Finset.mul_sum] at hsum
  calc ((1 : ℝ) / (N : ℝ)) * ∑ k : Fin N, (1 - Real.cos (ev k))
      ≤ ((1 : ℝ) / (N : ℝ)) * ((1 / 2 : ℝ) * ∑ k : Fin N, (ev k) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (2 * (N : ℝ))) * ∑ k : Fin N, (ev k) ^ 2 := by ring

/-- Small-field quadratic coercivity lower bound on the `SU(N)` Wilson plaquette density
    for every `X ∈ su(N)` in the small-field ball `frobNormSq X ≤ 1`. -/
theorem quadratic_le_wilson_expSU {N : ℕ} (hN : 2 ≤ N)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
    (hsmall : frobNormSq X ≤ 1) :
    (1 / (4 * (N : ℝ))) * frobNormSq X ≤
      1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (LatticeSchwingerDyson.expSU X hX 1).1).re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  obtain ⟨ev, hfrob, htr⟩ := spectral_frobNormSq_and_re_trace_expSU X hX
  rw [htr, hfrob]
  have hrew : 1 - ((1 : ℝ) / (N : ℝ)) * ∑ k : Fin N, Real.cos (ev k) =
      ((1 : ℝ) / (N : ℝ)) * ∑ k : Fin N, (1 - Real.cos (ev k)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp [hNne]
  rw [hrew]
  have hsum : ∑ k : Fin N, (1 / 4 : ℝ) * (ev k) ^ 2 ≤
      ∑ k : Fin N, (1 - Real.cos (ev k)) := by
    refine Finset.sum_le_sum fun k _ => quarter_sq_le_one_sub_cos ?_
    have hk_sq : (ev k) ^ 2 ≤ 1 := by
      calc (ev k) ^ 2
          ≤ ∑ j : Fin N, (ev j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (ev j)) (Finset.mem_univ k)
        _ = frobNormSq X := hfrob.symm
        _ ≤ 1 := hsmall
    have habs : |ev k| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hk_sq
    nlinarith [abs_nonneg (ev k)]
  rw [← Finset.mul_sum] at hsum
  calc (1 / (4 * (N : ℝ))) * ∑ k : Fin N, (ev k) ^ 2
      = ((1 : ℝ) / (N : ℝ)) * ((1 / 4 : ℝ) * ∑ k : Fin N, (ev k) ^ 2) := by ring
    _ ≤ ((1 : ℝ) / (N : ℝ)) * ∑ k : Fin N, (1 - Real.cos (ev k)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **Gap YM-RG01 (Exact Temporal Axial Gauge Fixing & Small-Field Lie-Algebra Quadratic
    Coercivity on `SU(N)`)**:
    (A) For every `N`, every `SymmetricBox Λ`, and every `U : GaugeConfig N`, there exists a
    local gauge transformation `g : GaugeTransform N` normalized to `1` on the `t = 0` hyperplane
    that sets all temporal links inside `Λ` to `1` while preserving `wilsonAction β Λ.boxPlaquettes`.
    (B) For every `N ≥ 2` and `X ∈ su(N)`, the Wilson action density `1 - (1/N) Re Tr(exp X)`
    satisfies the exact global upper bound `(1 / (2 N)) ‖X‖_F²` and, in the small-field region
    `‖X‖_F² ≤ 1`, the quadratic coercivity lower bound `(1 / (4 N)) ‖X‖_F²`. -/
def Stmt_AxialGaugeAndSmallFieldCoercivity : Prop :=
  (∀ (N : ℕ) (Λ : SymmetricBox) (U : GaugeConfig N),
    ∃ g : GaugeTransform N,
      (∀ l ∈ Λ.boxLinks, l.dir = 0 → gaugeAct g U l = 1) ∧
      (∀ x : Site, x 0 = 0 → g x = 1) ∧
      (∀ β : ℝ, wilsonAction β Λ.boxPlaquettes (gaugeAct g U) =
        wilsonAction β Λ.boxPlaquettes U)) ∧
  (∀ (N : ℕ), 2 ≤ N →
    ∀ (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X),
      1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (LatticeSchwingerDyson.expSU X hX 1).1).re ≤
        (1 / (2 * (N : ℝ))) * frobNormSq X ∧
      (frobNormSq X ≤ 1 →
        (1 / (4 * (N : ℝ))) * frobNormSq X ≤
          1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (LatticeSchwingerDyson.expSU X hX 1).1).re))

theorem axial_gauge_and_small_field_coercivity : Stmt_AxialGaugeAndSmallFieldCoercivity := by
  refine ⟨?_, ?_⟩
  · intro N Λ U
    refine ⟨axialGaugeTransform U, ?_, ?_, ?_⟩
    · intro l _ hdir
      exact gaugeAct_axialGaugeTransform_temporal U l hdir
    · intro x hx
      exact axialGaugeTransform_eq_one_of_time_zero U x hx
    · intro β
      exact wilsonAction_gaugeAct β Λ.boxPlaquettes (axialGaugeTransform U) U
  · intro N hN X hX
    exact ⟨wilson_expSU_le_quadratic hN X hX, fun hsmall => quadratic_le_wilson_expSU hN X hX hsmall⟩

/-! ## Part 2: Balaban Small-Field Partition Lower Bound & Large-Field Peierls Suppression (`YM-RG02`) -/

/-- The large-field event on `FiniteBoxConfig N Λ` where every plaquette in `B` has Wilson
    plaquette action density at least `ε`. -/
def largeFieldEvent {N : ℕ} (Λ : SymmetricBox) (B : Finset Plaquette) (ε : ℝ) :
    Set (FiniteBoxConfig N Λ) :=
  { U | ∀ p ∈ B, ε ≤ wilsonPlaquetteDensity (extendBoxConfig U) p }

/-- The closed small-field entrywise ball of radius `r` around the identity `1 ∈ SU(N)`. -/
def smallBall {N : ℕ} (r : ℝ) : Set (SUN N) :=
  { U | ∀ i j : Fin N, ‖U.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ r }

/-- The open small-field entrywise ball of radius `r` around the identity `1 ∈ SU(N)`. -/
def openSmallBall {N : ℕ} (r : ℝ) : Set (SUN N) :=
  { U | ∀ i j : Fin N, ‖U.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ < r }

lemma openSmallBall_subset_smallBall {N : ℕ} (r : ℝ) :
    openSmallBall (N := N) r ⊆ smallBall r :=
  fun _ hU i j => le_of_lt (hU i j)

lemma isOpen_openSmallBall {N : ℕ} (r : ℝ) :
    IsOpen (openSmallBall (N := N) r) := by
  have heq : openSmallBall (N := N) r =
      ⋂ i : Fin N, ⋂ j : Fin N,
        { U : SUN N | ‖U.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ < r } := by
    ext U
    simp [openSmallBall]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  have hcont : Continuous (fun U : SUN N =>
      ‖U.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖) := by
    have hentry : Continuous (fun U : SUN N => U.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact (hentry.sub continuous_const).norm
  exact isOpen_lt hcont continuous_const

lemma isClosed_smallBall {N : ℕ} (r : ℝ) :
    IsClosed (smallBall (N := N) r) := by
  have heq : smallBall (N := N) r =
      ⋂ i : Fin N, ⋂ j : Fin N,
        { U : SUN N | ‖U.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ r } := by
    ext U
    simp [smallBall]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have hcont : Continuous (fun U : SUN N =>
      ‖U.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖) := by
    have hentry : Continuous (fun U : SUN N => U.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact (hentry.sub continuous_const).norm
  exact isClosed_le hcont continuous_const

lemma one_mem_openSmallBall {N : ℕ} {r : ℝ} (hr : 0 < r) :
    (1 : SUN N) ∈ openSmallBall r := by
  intro i j
  have h1 : (1 : SUN N).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [h1, sub_self, norm_zero]
  exact hr

/-- **Strict positivity of the Haar measure of small balls around `1 ∈ SU(N)`**. -/
theorem sunHaarMeasure_smallBall_pos (N : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < SUNHaar.sunHaarMeasure N (smallBall r) := by
  have hopen_pos : 0 < SUNHaar.sunHaarMeasure N (openSmallBall r) :=
    (isOpen_openSmallBall r).measure_pos (SUNHaar.sunHaarMeasure N)
      ⟨1, one_mem_openSmallBall hr⟩
  exact lt_of_lt_of_le hopen_pos (measure_mono (openSmallBall_subset_smallBall r))

/-- Nonnegativity of `wilsonPlaquetteDensity` for `N ≥ 1`. -/
lemma wilsonPlaquetteDensity_nonneg {N : ℕ} (hN : 1 ≤ N) (U : GaugeConfig N) (p : Plaquette) :
    0 ≤ wilsonPlaquetteDensity U p := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  unfold wilsonPlaquetteDensity
  have htr : (Matrix.trace (plaquetteHolonomy U p).1).re ≤ (N : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    calc ∑ i : Fin N, ((plaquetteHolonomy U p).1 i i).re
        ≤ ∑ _i : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hnorm := SUNHaar.entry_norm_le_one_of_mem_specialUnitaryGroup
            (plaquetteHolonomy U p).2 i i
          exact le_trans (Complex.re_le_norm _) hnorm
      _ = (N : ℝ) := by simp
  have h1 : (1 : ℝ) / (N : ℝ) * (Matrix.trace (plaquetteHolonomy U p).1).re ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hNpos]
    linarith
  linarith

/-- On the flat gauge configuration `U ≡ 1`, every plaquette has zero Wilson action density. -/
lemma wilsonPlaquetteDensity_one {N : ℕ} (hN : 1 ≤ N) (p : Plaquette) :
    wilsonPlaquetteDensity (fun _ : Link => (1 : SUN N)) p = 0 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hN)
  unfold wilsonPlaquetteDensity plaquetteHolonomy
  have h1 : ((1 : SUN N) * 1 * (1 : SUN N)⁻¹ * (1 : SUN N)⁻¹).1 =
      (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simp
  rw [h1, Matrix.trace_one]
  simp [hNne]

/-- Every neighborhood of `1 : SUN N` contains `smallBall δ` for some `δ > 0`. -/
lemma exists_smallBall_subset_of_mem_nhds {N : ℕ} (hN : 1 ≤ N)
    {t : Set (SUN N)} (ht : t ∈ nhds (1 : SUN N)) :
    ∃ δ : ℝ, 0 < δ ∧ smallBall δ ⊆ t := by
  rw [nhds_induced] at ht
  rcases Filter.mem_comap.mp ht with ⟨V, hV, hVsub⟩
  change V ∈ nhds (fun i j : Fin N => (1 : Matrix (Fin N) (Fin N) ℂ) i j) at hV
  rw [nhds_pi] at hV
  rcases Filter.mem_pi.mp hV with ⟨I, _, s, hs, hsV⟩
  have hr : ∀ i : Fin N, ∃ r : Fin N → ℝ,
      (∀ j, 0 < r j) ∧
      Set.univ.pi (fun j : Fin N => Metric.ball ((1 : Matrix (Fin N) (Fin N) ℂ) i j) (r j)) ⊆ s i := by
    intro i
    have hsi : s i ∈ nhds (fun j : Fin N => (1 : Matrix (Fin N) (Fin N) ℂ) i j) := hs i
    rw [nhds_pi] at hsi
    rcases Filter.mem_pi.mp hsi with ⟨J, _, u, hu, huS⟩
    have hrad : ∀ j : Fin N, ∃ ρ : ℝ, 0 < ρ ∧
        Metric.ball ((1 : Matrix (Fin N) (Fin N) ℂ) i j) ρ ⊆ u j :=
      fun j => Metric.mem_nhds_iff.mp (hu j)
    choose r hr_pos hr_sub using hrad
    refine ⟨r, hr_pos, ?_⟩
    intro v hv
    apply huS
    intro j _
    exact hr_sub j (hv j (Set.mem_univ j))
  choose r hr_pos hr_sub using hr
  have hnonempty : (Finset.univ : Finset (Fin N × Fin N)).Nonempty := by
    have : Nonempty (Fin N) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
    exact Finset.univ_nonempty
  set m : ℝ := Finset.univ.inf' hnonempty (fun p : Fin N × Fin N => r p.1 p.2)
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hr_pos p.1 p.2
  refine ⟨m / 2, half_pos hm_pos, ?_⟩
  intro U hU
  apply hVsub
  apply hsV
  intro i _
  apply hr_sub i
  intro j _
  rw [Metric.mem_ball, dist_eq_norm]
  have hle : m ≤ r i j := Finset.inf'_le (f := fun p : Fin N × Fin N => r p.1 p.2) (Finset.mem_univ (i, j))
  have hUij := hU i j
  linarith

/-- Continuity at the flat connection `U ≡ 1`: for every `η > 0`, there exists `δ > 0` such that
    on the product small-field neighborhood `∏_{l ∈ Λ.boxLinks} smallBall δ`, every plaquette
    in `Λ.boxPlaquettes` has Wilson action density at most `η`. -/
lemma exists_smallBall_wilsonDensity_le {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ U ∈ Set.univ.pi (fun _ : Λ.boxLinks => smallBall (N := N) δ),
        ∀ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p ≤ η := by
  let U₁ : FiniteBoxConfig N Λ := fun _ => 1
  let W : Set (FiniteBoxConfig N Λ) :=
    { U | ∀ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p < η }
  have hW_open : IsOpen W := by
    have heq : W = ⋂ p ∈ Λ.boxPlaquettes,
        { U : FiniteBoxConfig N Λ | wilsonPlaquetteDensity (extendBoxConfig U) p < η } := by
      ext U
      simp [W]
    rw [heq]
    refine (Finset.finite_toSet Λ.boxPlaquettes).isOpen_biInter fun p _ => ?_
    exact isOpen_lt (SUNHaar.continuous_wilsonPlaquetteDensity_finite (Λ := Λ.boxLinks) p)
      continuous_const
  have hU₁_mem : U₁ ∈ W := by
    intro p _
    have hext : extendBoxConfig U₁ = fun _ : Link => (1 : SUN N) := by
      funext l
      unfold extendBoxConfig U₁
      split_ifs <;> rfl
    rw [hext, wilsonPlaquetteDensity_one hN p]
    exact hη
  have hW_nhds : W ∈ nhds U₁ := hW_open.mem_nhds hU₁_mem
  rw [nhds_pi] at hW_nhds
  rcases Filter.mem_pi.mp hW_nhds with ⟨I, _, t, ht, htW⟩
  let tCommon : Set (SUN N) := ⋂ l : Λ.boxLinks, t l
  have htCommon_nhds : tCommon ∈ nhds (1 : SUN N) :=
    Filter.iInter_mem.mpr fun l => ht l
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := exists_smallBall_subset_of_mem_nhds hN htCommon_nhds
  refine ⟨δ, hδ_pos, ?_⟩
  intro U hU p hp
  have hUW : U ∈ W := by
    apply htW
    intro l _
    exact (Set.mem_iInter.mp (hδ_sub (hU l (Set.mem_univ l)))) l
  exact le_of_lt (hUW p hp)

/-- **Balaban Small-Field Lower Bound on `boxWilsonPartitionFn`**:
    For every `N ≥ 2`, `SymmetricBox Λ`, and `η > 0`, there exists a `β`-independent positive
    geometric constant `v₀ > 0` such that for all `β ≥ 0`:
    `v₀ * exp(-β η |P_Λ|) ≤ boxWilsonPartitionFn (sunHaarMeasure N) β Λ`. -/
theorem balaban_smallField_partition_lower_bound {N : ℕ} (hN : 2 ≤ N)
    (Λ : SymmetricBox) {η : ℝ} (hη : 0 < η) :
    ∃ v₀ : ℝ, 0 < v₀ ∧
      ∀ β : ℝ, 0 ≤ β →
        v₀ * Real.exp (-β * η * (Λ.boxPlaquettes.card : ℝ)) ≤
          boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ := by
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := exists_smallBall_wilsonDensity_le (N := N) hN1 Λ hη
  set μ : Measure (FiniteBoxConfig N Λ) := Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
  set S : Set (FiniteBoxConfig N Λ) := Set.univ.pi (fun _ : Λ.boxLinks => smallBall (N := N) δ)
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun _ => (isClosed_smallBall δ).measurableSet
  have hball_pos : 0 < SUNHaar.sunHaarMeasure N (smallBall δ) :=
    sunHaarMeasure_smallBall_pos N hδ_pos
  have hball_ne_top : SUNHaar.sunHaarMeasure N (smallBall δ) ≠ ⊤ :=
    measure_ne_top (SUNHaar.sunHaarMeasure N) (smallBall δ)
  have hS_measure : μ S = ∏ _l : Λ.boxLinks, SUNHaar.sunHaarMeasure N (smallBall δ) := by
    simp [μ, S]
  have hS_pos : 0 < μ S := by
    rw [hS_measure]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => ne_of_gt hball_pos)
  have hS_ne_top : μ S ≠ ⊤ := measure_ne_top μ S
  set v₀ : ℝ := (μ S).toReal
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos (ne_of_gt hS_pos) hS_ne_top
  refine ⟨v₀, hv₀_pos, ?_⟩
  intro β hβ
  have hint : Integrable (boxWilsonWeight (N := N) β Λ) μ :=
    SUNHaar.integrable_wilsonBoltzmann_finite (N := N) (Λ := Λ.boxLinks) β Λ.boxPlaquettes
  have hpt : ∀ U ∈ S,
      Real.exp (-β * η * (Λ.boxPlaquettes.card : ℝ)) ≤ boxWilsonWeight β Λ U := by
    intro U hU
    unfold boxWilsonWeight wilsonAction
    apply Real.exp_le_exp.mpr
    have hsum : ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p ≤
        (Λ.boxPlaquettes.card : ℝ) * η := by
      calc ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p
          ≤ ∑ _p ∈ Λ.boxPlaquettes, η :=
            Finset.sum_le_sum fun p hp => hδ_bound U hU p hp
        _ = (Λ.boxPlaquettes.card : ℝ) * η := by simp [nsmul_eq_mul]
    have hmul : β * ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p ≤
        β * ((Λ.boxPlaquettes.card : ℝ) * η) :=
      mul_le_mul_of_nonneg_left hsum hβ
    linarith
  have hmono : ∫ _U in S, Real.exp (-β * η * (Λ.boxPlaquettes.card : ℝ)) ∂μ ≤
      ∫ U in S, boxWilsonWeight β Λ U ∂μ :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ S)) hint.integrableOn
      hS_meas hpt
  have hconst : ∫ _U in S, Real.exp (-β * η * (Λ.boxPlaquettes.card : ℝ)) ∂μ =
      v₀ * Real.exp (-β * η * (Λ.boxPlaquettes.card : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  have hsub : ∫ U in S, boxWilsonWeight β Λ U ∂μ ≤
      ∫ U, boxWilsonWeight β Λ U ∂μ :=
    setIntegral_le_integral hint (ae_of_all _ fun U => le_of_lt (Real.exp_pos _))
  unfold boxWilsonPartitionFn
  linarith

/-- The large-field event `largeFieldEvent Λ B ε` is closed in `FiniteBoxConfig N Λ`. -/
lemma isClosed_largeFieldEvent {N : ℕ} (Λ : SymmetricBox) (B : Finset Plaquette) (ε : ℝ) :
    IsClosed (largeFieldEvent (N := N) Λ B ε) := by
  have heq : largeFieldEvent (N := N) Λ B ε =
      ⋂ p ∈ B, { U : FiniteBoxConfig N Λ | ε ≤ wilsonPlaquetteDensity (extendBoxConfig U) p } := by
    ext U
    simp [largeFieldEvent]
  rw [heq]
  refine isClosed_biInter fun p _ => ?_
  exact isClosed_le continuous_const
    (SUNHaar.continuous_wilsonPlaquetteDensity_finite (Λ := Λ.boxLinks) p)

/-- Pointwise Boltzmann weight suppression on `largeFieldEvent Λ B ε`. -/
lemma boxWilsonWeight_le_on_largeFieldEvent {N : ℕ} (hN : 1 ≤ N)
    (Λ : SymmetricBox) {B : Finset Plaquette} (hB : B ⊆ Λ.boxPlaquettes)
    (ε : ℝ) {β : ℝ} (hβ : 0 ≤ β) {U : FiniteBoxConfig N Λ}
    (hU : U ∈ largeFieldEvent Λ B ε) :
    boxWilsonWeight β Λ U ≤ Real.exp (-β * ε * (B.card : ℝ)) := by
  unfold boxWilsonWeight wilsonAction
  apply Real.exp_le_exp.mpr
  have hsum : (B.card : ℝ) * ε ≤
      ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p := by
    calc (B.card : ℝ) * ε
        = ∑ _p ∈ B, ε := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ B, wilsonPlaquetteDensity (extendBoxConfig U) p :=
          Finset.sum_le_sum fun p hp => hU p hp
      _ ≤ ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p :=
          Finset.sum_le_sum_of_subset_of_nonneg hB fun p _ _ =>
            wilsonPlaquetteDensity_nonneg hN _ p
  have hmul : β * ((B.card : ℝ) * ε) ≤
      β * ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p :=
    mul_le_mul_of_nonneg_left hsum hβ
  linarith

/-- Upper bound on the unnormalized large-field Boltzmann integral. -/
lemma integral_largeFieldEvent_le {N : ℕ} (hN : 1 ≤ N)
    (Λ : SymmetricBox) {B : Finset Plaquette} (hB : B ⊆ Λ.boxPlaquettes)
    (ε : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ U in largeFieldEvent (N := N) Λ B ε, boxWilsonWeight β Λ U
        ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) ≤
      Real.exp (-β * ε * (B.card : ℝ)) := by
  set μ : Measure (FiniteBoxConfig N Λ) := Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
  set E : Set (FiniteBoxConfig N Λ) := largeFieldEvent (N := N) Λ B ε
  have hE_meas : MeasurableSet E := (isClosed_largeFieldEvent Λ B ε).measurableSet
  have hint : Integrable (boxWilsonWeight (N := N) β Λ) μ :=
    SUNHaar.integrable_wilsonBoltzmann_finite (N := N) (Λ := Λ.boxLinks) β Λ.boxPlaquettes
  have hmono : ∫ U in E, boxWilsonWeight β Λ U ∂μ ≤
      ∫ _U in E, Real.exp (-β * ε * (B.card : ℝ)) ∂μ :=
    setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top μ E))
      hE_meas (fun U hU => boxWilsonWeight_le_on_largeFieldEvent hN Λ hB ε hβ hU)
  have hconst : ∫ _U in E, Real.exp (-β * ε * (B.card : ℝ)) ∂μ =
      (μ E).toReal * Real.exp (-β * ε * (B.card : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  have hprob : (μ E).toReal ≤ 1 := by
    have hle : μ E ≤ 1 := by
      calc μ E ≤ μ Set.univ := measure_mono (Set.subset_univ E)
        _ = 1 := measure_univ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hexp_pos : 0 ≤ Real.exp (-β * ε * (B.card : ℝ)) := le_of_lt (Real.exp_pos _)
  calc ∫ U in E, boxWilsonWeight β Λ U ∂μ
      ≤ (μ E).toReal * Real.exp (-β * ε * (B.card : ℝ)) := by linarith
    _ ≤ 1 * Real.exp (-β * ε * (B.card : ℝ)) := mul_le_mul_of_nonneg_right hprob hexp_pos
    _ = Real.exp (-β * ε * (B.card : ℝ)) := one_mul _

/-- **Gap YM-RG02 (Balaban Small-Field Lower Bound & Large-Field Peierls Exponential Suppression)**:
    1. Every small ball `smallBall r` (`r > 0`) around `1 ∈ SU(N)` has strictly positive Haar measure.
    2. For every `N ≥ 2`, `SymmetricBox Λ`, and `η > 0`, there exists a `β`-independent positive
       constant `v₀ > 0` such that:
       (a) `v₀ * exp(-β η |P_Λ|) ≤ boxWilsonPartitionFn (sunHaarMeasure N) β Λ` for all `β ≥ 0`;
       (b) For every `B ⊆ Λ.boxPlaquettes`, `ε > η`, and `β ≥ 0`, the finite-box Wilson Gibbs
           probability of `largeFieldEvent Λ B ε` is bounded by
           `v₀⁻¹ * exp(-β (ε |B| - η |P_Λ|))`.
    3. For every `N ≥ 2`, `SymmetricBox Λ`, and `ε > 0`, there exists a `β`-independent constant
       `C > 0` such that for every nonempty `B ⊆ Λ.boxPlaquettes` and every `β ≥ 0`, the
       large-field probability decays exponentially in `β` at rate `≥ (ε / 2) |B|`:
       `P_{Λ, β}(largeFieldEvent Λ B ε) ≤ C * exp(-β (ε / 2) |B|)`. -/
def Stmt_LargeFieldPeierlsSuppression : Prop :=
  (∀ (N : ℕ) (r : ℝ), 0 < r →
    0 < SUNHaar.sunHaarMeasure N (smallBall r)) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (η : ℝ), 0 < η →
    ∃ v₀ : ℝ, 0 < v₀ ∧
      (∀ (β : ℝ), 0 ≤ β →
        v₀ * Real.exp (-β * η * (Λ.boxPlaquettes.card : ℝ)) ≤
          boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ) ∧
      (∀ (B : Finset Plaquette), B ⊆ Λ.boxPlaquettes →
        ∀ (ε : ℝ), η < ε → ∀ (β : ℝ), 0 ≤ β →
          (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
            (∫ U in largeFieldEvent (N := N) Λ B ε, boxWilsonWeight β Λ U
              ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) ≤
            v₀⁻¹ * Real.exp (-β * (ε * (B.card : ℝ) - η * (Λ.boxPlaquettes.card : ℝ))))) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : Finset Plaquette), B ⊆ Λ.boxPlaquettes → B.Nonempty →
        ∀ (β : ℝ), 0 ≤ β →
          (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
            (∫ U in largeFieldEvent (N := N) Λ B ε, boxWilsonWeight β Λ U
              ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) ≤
            C * Real.exp (-β * (ε / 2) * (B.card : ℝ)))

theorem large_field_peierls_suppression : Stmt_LargeFieldPeierlsSuppression := by
  have hpart2 :
      ∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (η : ℝ), 0 < η →
        ∃ v₀ : ℝ, 0 < v₀ ∧
          (∀ (β : ℝ), 0 ≤ β →
            v₀ * Real.exp (-β * η * (Λ.boxPlaquettes.card : ℝ)) ≤
              boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ) ∧
          (∀ (B : Finset Plaquette), B ⊆ Λ.boxPlaquettes →
            ∀ (ε : ℝ), η < ε → ∀ (β : ℝ), 0 ≤ β →
              (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
                (∫ U in largeFieldEvent (N := N) Λ B ε, boxWilsonWeight β Λ U
                  ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) ≤
                v₀⁻¹ * Real.exp (-β * (ε * (B.card : ℝ) - η * (Λ.boxPlaquettes.card : ℝ)))) := by
    intro N hN Λ η hη
    have hN1 : 1 ≤ N := le_trans (by norm_num) hN
    obtain ⟨v₀, hv₀_pos, hZ_low⟩ := balaban_smallField_partition_lower_bound hN Λ hη
    refine ⟨v₀, hv₀_pos, hZ_low, ?_⟩
    intro B hB ε _ β hβ
    set Z := boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ
    set I := ∫ U in largeFieldEvent (N := N) Λ B ε, boxWilsonWeight β Λ U
      ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
    have hlow := hZ_low β hβ
    have hlow_pos : 0 < v₀ * Real.exp (-β * η * (Λ.boxPlaquettes.card : ℝ)) :=
      mul_pos hv₀_pos (Real.exp_pos _)
    have hZinv : Z⁻¹ ≤ (v₀ * Real.exp (-β * η * (Λ.boxPlaquettes.card : ℝ)))⁻¹ :=
      inv_anti₀ hlow_pos hlow
    have hI_nonneg : 0 ≤ I :=
      setIntegral_nonneg (isClosed_largeFieldEvent Λ B ε).measurableSet
        fun U _ => le_of_lt (Real.exp_pos _)
    have hI_le : I ≤ Real.exp (-β * ε * (B.card : ℝ)) :=
      integral_largeFieldEvent_le hN1 Λ hB ε hβ
    have hZinv_nonneg : 0 ≤ Z⁻¹ := inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le hlow_pos hlow))
    calc Z⁻¹ * I
        ≤ (v₀ * Real.exp (-β * η * (Λ.boxPlaquettes.card : ℝ)))⁻¹ *
            Real.exp (-β * ε * (B.card : ℝ)) :=
          mul_le_mul hZinv hI_le hI_nonneg (inv_nonneg.mpr (le_of_lt hlow_pos))
      _ = v₀⁻¹ * (Real.exp (β * η * (Λ.boxPlaquettes.card : ℝ)) *
            Real.exp (-β * ε * (B.card : ℝ))) := by
          rw [mul_inv, ← Real.exp_neg]
          have hneg : -(-β * η * (Λ.boxPlaquettes.card : ℝ)) =
              β * η * (Λ.boxPlaquettes.card : ℝ) := by ring
          rw [hneg, mul_assoc]
      _ = v₀⁻¹ * Real.exp (-β * (ε * (B.card : ℝ) - η * (Λ.boxPlaquettes.card : ℝ))) := by
          rw [← Real.exp_add]
          congr 2
          ring
  refine ⟨fun N _ hr => sunHaarMeasure_smallBall_pos N hr, hpart2, ?_⟩
  intro N hN Λ ε hε
  set m : ℕ := max 1 Λ.boxPlaquettes.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 Λ.boxPlaquettes.card)
  set η : ℝ := ε / (2 * (m : ℝ))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hη_lt : η < ε := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left 1 Λ.boxPlaquettes.card
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith
  obtain ⟨v₀, hv₀_pos, _, hpeierls⟩ := hpart2 N hN Λ η hη_pos
  refine ⟨v₀⁻¹, inv_pos.mpr hv₀_pos, ?_⟩
  intro B hB hBne β hβ
  have h1 := hpeierls B hB ε hη_lt β hβ
  have hBcard_ge1 : 1 ≤ B.card := Finset.Nonempty.card_pos hBne
  have hPcard_ge1 : 1 ≤ Λ.boxPlaquettes.card := le_trans hBcard_ge1 (Finset.card_le_card hB)
  have hm_eq : (m : ℝ) = (Λ.boxPlaquettes.card : ℝ) := by
    exact_mod_cast max_eq_right hPcard_ge1
  have hηP : η * (Λ.boxPlaquettes.card : ℝ) = ε / 2 := by
    have hPne : (Λ.boxPlaquettes.card : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hPcard_ge1)
    dsimp only [η]
    rw [hm_eq]
    field_simp [hPne]
  have hBreal : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hBcard_ge1
  have hexp_le : -β * (ε * (B.card : ℝ) - η * (Λ.boxPlaquettes.card : ℝ)) ≤
      -β * (ε / 2) * (B.card : ℝ) := by
    rw [hηP]
    have hdiff : (ε / 2) * (B.card : ℝ) ≤ ε * (B.card : ℝ) - ε / 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiff hβ
    linarith
  calc (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        (∫ U in largeFieldEvent (N := N) Λ B ε, boxWilsonWeight β Λ U
          ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))
      ≤ v₀⁻¹ * Real.exp (-β * (ε * (B.card : ℝ) - η * (Λ.boxPlaquettes.card : ℝ))) := h1
    _ ≤ v₀⁻¹ * Real.exp (-β * (ε / 2) * (B.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (inv_nonneg.mpr (le_of_lt hv₀_pos))

end YangMillsMassGap.Research.BalabanSmallField
