import YangMillsMassGap.Defs
import YangMillsMassGap.Research.MultiSlabTransfer
import YangMillsMassGap.Research.OSTransferMatrix
import YangMillsMassGap.Research.TransferSpectralGap
import YangMillsMassGap.Research.DobrushinUniqueness
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Volume-Uniform Strong-Coupling Spectral Gap of `MultiSlabTransfer.transferOp` (`YM-W535`)

This module proves `Stmt_UniformStrongCouplingTransferSpectralGap`, establishing an exact
spatial-volume-independent (`Ls`-uniform) strong-coupling spectral gap for the symmetric
lattice Wilson transfer operator `MultiSlabTransfer.transferOp N β Ls` across the entire
4D Dobrushin strong-coupling regime `0 < β`, `18 * Real.tanh β < 1` (`N ≥ 2`), with exact
lattice mass gap

  `m := Real.log (1 / (18 * Real.tanh β)) > 0`

completely independent of the spatial box size `Ls ≥ 1`:

1. **Finite-volume Perron–Frobenius ground state & strict finite-volume gap (`YM-W501`)**:
   For fixed `Ls ≥ 1`, `TransferSpectralGap.finite_volume_all_coupling_spectral_gap` provides
   the strictly positive continuous 3D-gauge-invariant ground state `(φ₀, lam₀)` (`0 < lam₀ ≤ 1`)
   and strict finite-volume contraction factor `τ = Real.tanh (β * |sliceLinks Ls|) < 1` on `φ₀⊥`.
2. **Exact `Lt → ∞` strip limit of 4D `boxWilsonCovariance`**:
   For any continuous 3D-gauge-invariant real observable `g : C(SliceConfig N Ls, ℝ)` orthogonal
   to `φ₀`, the ratio `F := g / φ₀` is continuous, bounded, and 3D-gauge-invariant since `φ₀ > 0`.
   Using `MultiSlabTransfer.boxWilson_timeShift_twoPoint_eq_transferOp` and the exponential
   `L²` decay of `(lam₀ ^ j)⁻¹ * T^[j] bdyWeight → c_w * φ₀` (`τ < 1`), the 4D finite-box
   covariance `boxWilsonCovariance` on `⟨Ls, k + n + 1⟩` converges as `k → ∞` to
   `(lam₀ ^ n)⁻¹ * ∫ A, (g A : ℂ) * ((T^[n] g) A) ∂μ`.
3. **Uniform exponential moment decay from 4D Dobrushin uniqueness (`YM-W507`)**:
   `DobrushinUniqueness.dobrushin_exponential_clustering_4D` bounds the finite-box covariance
   uniformly in `k` by `C(g, Ls) * Real.exp (-m * n)`. Passing `k → ∞` gives
   `‖(lam₀ ^ n)⁻¹ * ⟨g, T^[n] g⟩‖ ≤ C(g, Ls) * Real.exp (-m * n)` for every `n : ℕ`.
4. **Prefactor elimination via `OSTransferMatrix.norm_le_of_bounded_moments`**:
   Applying `OSTransferMatrix.norm_le_of_bounded_moments` to the rescaled symmetric operator
   `S := (lam₀ * Real.exp (-m))⁻¹ • T` on `L²(SliceConfig N Ls, μ)` completely eliminates the
   `Ls`-dependent prefactor `C(g, Ls)`, yielding exact
   `∫ A, ‖T f A‖ ^ 2 ∂μ ≤ (lam₀ * Real.exp (-m)) ^ 2 * ∫ A, ‖f A‖ ^ 2 ∂μ`
   for every continuous 3D-gauge-invariant `f : C(SliceConfig N Ls, ℂ)` orthogonal to `φ₀`
   (splitting real and imaginary parts), uniformly over all `Ls ≥ 1` and `N ≥ 2`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory Topology Filter

namespace YangMillsMassGap.Research.StrongCouplingTransferGap

/-! ## 1. Linearity, Real/Imaginary Splitting, and `L²` Contraction of `transferOp` -/

lemma transferOp_add (N : ℕ) (β : ℝ) (Ls : ℕ)
    {u v : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hu : Continuous u) (hv : Continuous v)
    (A : MultiSlabTransfer.SliceConfig N Ls) :
    MultiSlabTransfer.transferOp N β Ls (fun B => u B + v B) A =
      MultiSlabTransfer.transferOp N β Ls u A + MultiSlabTransfer.transferOp N β Ls v A := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  have hK := Complex.continuous_ofReal.comp
    (MultiSlabTransfer.continuous_wilsonTransferKernel_right N β Ls A)
  unfold MultiSlabTransfer.transferOp
  have hpt : (fun B => (MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * (u B + v B)) =
      fun B => (MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * u B +
        (MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * v B := by
    funext B; ring
  rw [hpt]
  exact integral_add
    (MultiSlabTransfer.integrable_continuous_compact μ (hK.mul hu))
    (MultiSlabTransfer.integrable_continuous_compact μ (hK.mul hv))

lemma transferOp_const_mul (N : ℕ) (β : ℝ) (Ls : ℕ) (c : ℂ)
    (u : MultiSlabTransfer.SliceConfig N Ls → ℂ) (A : MultiSlabTransfer.SliceConfig N Ls) :
    MultiSlabTransfer.transferOp N β Ls (fun B => c * u B) A =
      c * MultiSlabTransfer.transferOp N β Ls u A := by
  unfold MultiSlabTransfer.transferOp
  have hpt : (fun B => (MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * (c * u B)) =
      fun B => c * ((MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * u B) := by
    funext B; ring
  rw [hpt, integral_const_mul]

lemma transferOp_iterate_add (N : ℕ) (β : ℝ) (Ls : ℕ) (n : ℕ)
    {u v : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hu : Continuous u) (hv : Continuous v) :
    ∀ A : MultiSlabTransfer.SliceConfig N Ls,
      (MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => u B + v B) A =
        (MultiSlabTransfer.transferOp N β Ls)^[n] u A +
        (MultiSlabTransfer.transferOp N β Ls)^[n] v A := by
  induction n with
  | zero =>
    intro A; rfl
  | succ n ih =>
    intro A
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => u B + v B) =
        fun B => (MultiSlabTransfer.transferOp N β Ls)^[n] u B +
          (MultiSlabTransfer.transferOp N β Ls)^[n] v B := funext ih
    rw [hfun]
    exact transferOp_add N β Ls
      (MultiSlabTransfer.continuous_transferOp_iterate N β Ls n hu)
      (MultiSlabTransfer.continuous_transferOp_iterate N β Ls n hv) A

lemma transferOp_iterate_const_mul (N : ℕ) (β : ℝ) (Ls : ℕ) (n : ℕ) (c : ℂ)
    (u : MultiSlabTransfer.SliceConfig N Ls → ℂ) :
    ∀ A : MultiSlabTransfer.SliceConfig N Ls,
      (MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => c * u B) A =
        c * (MultiSlabTransfer.transferOp N β Ls)^[n] u A := by
  induction n with
  | zero =>
    intro A; rfl
  | succ n ih =>
    intro A
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => c * u B) =
        fun B => c * (MultiSlabTransfer.transferOp N β Ls)^[n] u B := funext ih
    rw [hfun]
    exact transferOp_const_mul N β Ls c _ A

lemma transferOp_iterate_eigenfunction (N : ℕ) (β : ℝ) (Ls : ℕ)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ : ℝ}
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ)) :
    ∀ (n : ℕ) (A : MultiSlabTransfer.SliceConfig N Ls),
      (MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (φ₀ B : ℂ)) A =
        ((lam₀ ^ n : ℝ) : ℂ) * (φ₀ A : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro A; simp
  | succ n ih =>
    intro A
    rw [Function.iterate_succ_apply']
    have hfun : (MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (φ₀ B : ℂ)) =
        fun B => ((lam₀ ^ n : ℝ) : ℂ) * (φ₀ B : ℂ) := funext ih
    rw [hfun, transferOp_const_mul, congrFun hφ₀_eig A]
    push_cast
    rw [pow_succ']
    ring

lemma complex_norm_sq_eq_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  have h1 : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : (star z * z).re = z.re ^ 2 + z.im ^ 2 := by
    simp [sq]
  linarith

lemma transferOp_split_re_im (N : ℕ) (β : ℝ) (Ls : ℕ)
    {f : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hf : Continuous f)
    (A : MultiSlabTransfer.SliceConfig N Ls) :
    MultiSlabTransfer.transferOp N β Ls f A =
      (TransferSpectralGap.transferOpReal N β Ls (fun B => (f B).re) A : ℂ) +
      Complex.I * (TransferSpectralGap.transferOpReal N β Ls (fun B => (f B).im) A : ℂ) := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  have hK := MultiSlabTransfer.continuous_wilsonTransferKernel_right N β Ls A
  unfold MultiSlabTransfer.transferOp TransferSpectralGap.transferOpReal
  have hpt : (fun B => (MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * f B) =
      fun B => ((MultiSlabTransfer.wilsonTransferKernel N β Ls A B * (f B).re : ℝ) : ℂ) +
        Complex.I * ((MultiSlabTransfer.wilsonTransferKernel N β Ls A B * (f B).im : ℝ) : ℂ) := by
    funext B
    apply Complex.ext <;> simp
  have hi1 : Integrable
      (fun B => ((MultiSlabTransfer.wilsonTransferKernel N β Ls A B * (f B).re : ℝ) : ℂ)) μ :=
    MultiSlabTransfer.integrable_continuous_compact μ
      (Complex.continuous_ofReal.comp (hK.mul (Complex.continuous_re.comp hf)))
  have hi2 : Integrable
      (fun B => Complex.I *
        ((MultiSlabTransfer.wilsonTransferKernel N β Ls A B * (f B).im : ℝ) : ℂ)) μ :=
    MultiSlabTransfer.integrable_continuous_compact μ
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (hK.mul (Complex.continuous_im.comp hf))))
  have hr1 : ∫ B, ((MultiSlabTransfer.wilsonTransferKernel N β Ls A B * (f B).re : ℝ) : ℂ) ∂μ =
      ((∫ B, MultiSlabTransfer.wilsonTransferKernel N β Ls A B * (f B).re ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  have hr2 : ∫ B, ((MultiSlabTransfer.wilsonTransferKernel N β Ls A B * (f B).im : ℝ) : ℂ) ∂μ =
      ((∫ B, MultiSlabTransfer.wilsonTransferKernel N β Ls A B * (f B).im ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  change ∫ B, (MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * f B ∂μ = _
  rw [hpt, integral_add hi1 hi2, integral_const_mul, hr1, hr2]

lemma norm_sq_transferOp_split (N : ℕ) (β : ℝ) (Ls : ℕ)
    {f : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hf : Continuous f)
    (A : MultiSlabTransfer.SliceConfig N Ls) :
    ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 =
      ‖MultiSlabTransfer.transferOp N β Ls (fun B => ((f B).re : ℂ)) A‖ ^ 2 +
      ‖MultiSlabTransfer.transferOp N β Ls (fun B => ((f B).im : ℂ)) A‖ ^ 2 := by
  rw [transferOp_split_re_im N β Ls hf A,
    TransferSpectralGap.transferOp_ofReal_eq, TransferSpectralGap.transferOp_ofReal_eq,
    complex_norm_sq_eq_re_sq_add_im_sq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, one_mul, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `L²` Cauchy–Schwarz bound for complex continuous functions on `SliceConfig N Ls`. -/
lemma norm_integral_mul_le_l2 (N : ℕ) (Ls : ℕ)
    {p q : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hp : Continuous p) (hq : Continuous q) :
    ‖∫ A : MultiSlabTransfer.SliceConfig N Ls, p A * q A
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)‖ ≤
      Real.sqrt (∫ A, ‖p A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)) *
      Real.sqrt (∫ A, ‖q A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)) := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  have h1 : ‖∫ A, p A * q A ∂μ‖ ≤ ∫ A, ‖p A‖ * ‖q A‖ ∂μ := by
    calc ‖∫ A, p A * q A ∂μ‖
        ≤ ∫ A, ‖p A * q A‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ A, ‖p A‖ * ‖q A‖ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
          exact norm_mul (p A) (q A)
  have hcs := MultiSlabTransfer.sq_integral_mul_le_of_continuous μ hp.norm hq.norm
  have h2 : ∫ A, ‖p A‖ * ‖q A‖ ∂μ ≤
      Real.sqrt ((∫ A, ‖p A‖ ^ 2 ∂μ) * (∫ A, ‖q A‖ ^ 2 ∂μ)) :=
    Real.le_sqrt_of_sq_le hcs
  have h3 : Real.sqrt ((∫ A, ‖p A‖ ^ 2 ∂μ) * (∫ A, ‖q A‖ ^ 2 ∂μ)) =
      Real.sqrt (∫ A, ‖p A‖ ^ 2 ∂μ) * Real.sqrt (∫ A, ‖q A‖ ^ 2 ∂μ) :=
    Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _) _
  exact h1.trans (h2.trans h3.le)

/-- `L²` contraction `‖T v‖₂ ≤ ‖v‖₂` for `0 < K ≤ 1` on a probability measure space. -/
lemma transferOp_l2_contraction {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ)
    {v : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hv : Continuous v) :
    ∫ A, ‖MultiSlabTransfer.transferOp N β Ls v A‖ ^ 2
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
      ∫ A, ‖v A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  have hpt : ∀ A : MultiSlabTransfer.SliceConfig N Ls,
      ‖MultiSlabTransfer.transferOp N β Ls v A‖ ^ 2 ≤ ∫ B, ‖v B‖ ^ 2 ∂μ := by
    intro A
    have hnorm : ‖MultiSlabTransfer.transferOp N β Ls v A‖ ≤ ∫ B, (1 : ℝ) * ‖v B‖ ∂μ := by
      unfold MultiSlabTransfer.transferOp
      calc ‖∫ B, (MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * v B ∂μ‖
          ≤ ∫ B, ‖(MultiSlabTransfer.wilsonTransferKernel N β Ls A B : ℂ) * v B‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ B, (1 : ℝ) * ‖v B‖ ∂μ := by
            refine integral_mono
              (MultiSlabTransfer.integrable_continuous_compact μ
                (((Complex.continuous_ofReal.comp
                  (MultiSlabTransfer.continuous_wilsonTransferKernel_right N β Ls A)).mul hv).norm))
              (MultiSlabTransfer.integrable_continuous_compact μ (continuous_const.mul hv.norm))
              fun B => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (MultiSlabTransfer.wilsonTransferKernel_pos N β Ls A B)]
            exact mul_le_mul_of_nonneg_right
              (MultiSlabTransfer.wilsonTransferKernel_le_one hN hβ Ls A B) (norm_nonneg _)
    have hsq : ‖MultiSlabTransfer.transferOp N β Ls v A‖ ^ 2 ≤ (∫ B, (1 : ℝ) * ‖v B‖ ∂μ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := MultiSlabTransfer.sq_integral_mul_le_of_continuous μ
      (u := fun _ => (1 : ℝ)) continuous_const hv.norm
    have h1 : ∫ _B : MultiSlabTransfer.SliceConfig N Ls, (1 : ℝ) ^ 2 ∂μ = 1 := by
      dsimp only [μ]
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      norm_num
    rw [h1, one_mul] at hcs
    exact hsq.trans hcs
  have hmon : ∫ A, ‖MultiSlabTransfer.transferOp N β Ls v A‖ ^ 2 ∂μ ≤
      ∫ _A, (∫ B, ‖v B‖ ^ 2 ∂μ) ∂μ :=
    integral_mono
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((MultiSlabTransfer.continuous_transferOp N β Ls hv).norm.pow 2))
      (integrable_const _) hpt
  have hconst : ∫ _A : MultiSlabTransfer.SliceConfig N Ls, (∫ B, ‖v B‖ ^ 2 ∂μ) ∂μ =
      ∫ B, ‖v B‖ ^ 2 ∂μ := by
    dsimp only [μ]
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  linarith

lemma transferOp_iterate_l2_contraction {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ)
    (n : ℕ) {v : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hv : Continuous v) :
    ∫ A, ‖(MultiSlabTransfer.transferOp N β Ls)^[n] v A‖ ^ 2
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
      ∫ A, ‖v A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (transferOp_l2_contraction hN hβ Ls
      (MultiSlabTransfer.continuous_transferOp_iterate N β Ls n hv)).trans ih

/-! ## 2. Exponential `L²` Convergence of Normalized Boundary Powers -/

lemma transferOp_preserves_orth (N : ℕ) (β : ℝ) (Ls : ℕ)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ : ℝ}
    (hφ₀_cont : Continuous φ₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    {u : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hu : Continuous u)
    (horth : ∫ A, (φ₀ A : ℂ) * u A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∫ A, (φ₀ A : ℂ) * MultiSlabTransfer.transferOp N β Ls u A
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0 := by
  rw [MultiSlabTransfer.integral_mul_transferOp N β Ls
    (u := fun A => (φ₀ A : ℂ)) (v := u) (Complex.continuous_ofReal.comp hφ₀_cont) hu,
    hφ₀_eig]
  have hpt : (fun B => ((lam₀ : ℂ) * (φ₀ B : ℂ)) * u B) =
      fun B => (lam₀ : ℂ) * ((φ₀ B : ℂ) * u B) := by funext B; ring
  rw [hpt, integral_const_mul, horth, mul_zero]

lemma transferOp_iterate_preserves_orth (N : ℕ) (β : ℝ) (Ls : ℕ)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ : ℝ}
    (hφ₀_cont : Continuous φ₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    {u : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hu : Continuous u)
    (horth : ∫ A, (φ₀ A : ℂ) * u A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∀ j : ℕ, ∫ A, (φ₀ A : ℂ) * ((MultiSlabTransfer.transferOp N β Ls)^[j] u A)
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0 := by
  intro j
  induction j with
  | zero => exact horth
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact transferOp_preserves_orth N β Ls hφ₀_cont hφ₀_eig
      (MultiSlabTransfer.continuous_transferOp_iterate N β Ls j hu) ih

lemma transferOp_iterate_l2_decay_orth (N : ℕ) (β : ℝ) (Ls : ℕ)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ τ : ℝ}
    (hφ₀_cont : Continuous φ₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hgap : ∀ g : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∫ A, (φ₀ A : ℂ) * g A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls g A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * τ) ^ 2 * ∫ A, ‖g A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
    {u : MultiSlabTransfer.SliceConfig N Ls → ℂ} (hu : Continuous u)
    (horth : ∫ A, (φ₀ A : ℂ) * u A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∀ j : ℕ,
      ∫ A, ‖(MultiSlabTransfer.transferOp N β Ls)^[j] u A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        ((lam₀ * τ) ^ j) ^ 2 * ∫ A, ‖u A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hstep := hgap ⟨(MultiSlabTransfer.transferOp N β Ls)^[j] u,
      MultiSlabTransfer.continuous_transferOp_iterate N β Ls j hu⟩
      (transferOp_iterate_preserves_orth N β Ls hφ₀_cont hφ₀_eig hu horth j)
    calc ∫ A, ‖MultiSlabTransfer.transferOp N β Ls
            ((MultiSlabTransfer.transferOp N β Ls)^[j] u) A‖ ^ 2
            ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)
        ≤ (lam₀ * τ) ^ 2 * ∫ A, ‖(MultiSlabTransfer.transferOp N β Ls)^[j] u A‖ ^ 2
            ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := hstep
      _ ≤ (lam₀ * τ) ^ 2 * (((lam₀ * τ) ^ j) ^ 2 *
            ∫ A, ‖u A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((lam₀ * τ) ^ (j + 1)) ^ 2 *
            ∫ A, ‖u A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
          rw [pow_succ']; ring

/-- Overlap `c_w = ∫ φ₀(A) * w_bdy(A) dμ` between the ground state and the free-BC boundary state. -/
def bdyCoeff {N : ℕ} (β : ℝ) (Ls : ℕ) (φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ) : ℝ :=
  ∫ A : MultiSlabTransfer.SliceConfig N Ls,
    φ₀ A * Real.exp (-(1 / 2 : ℝ) * MultiSlabTransfer.sliceSpatialAction β Ls A)
    ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)

lemma bdyCoeff_pos {N : ℕ} (β : ℝ) (Ls : ℕ)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ}
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A) :
    0 < bdyCoeff β Ls φ₀ := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let X := MultiSlabTransfer.SliceConfig N Ls
  let h : X → ℝ := fun A =>
    φ₀ A * Real.exp (-(1 / 2 : ℝ) * MultiSlabTransfer.sliceSpatialAction β Ls A)
  have hh_cont : Continuous h :=
    hφ₀_cont.mul (Real.continuous_exp.comp
      (continuous_const.mul (MultiSlabTransfer.continuous_sliceSpatialAction N β Ls)))
  have hne : (Set.univ : Set X).Nonempty := ⟨fun _ => 1, Set.mem_univ _⟩
  obtain ⟨A₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hh_cont.continuousOn
  have hpos₀ : 0 < h A₀ := mul_pos (hφ₀_pos A₀) (Real.exp_pos _)
  have hmon : ∫ _A : X, h A₀ ∂μ ≤ ∫ A : X, h A ∂μ :=
    integral_mono (integrable_const _) (MultiSlabTransfer.integrable_continuous_compact μ hh_cont)
      (fun A => hmin (Set.mem_univ A))
  have hconst : ∫ _A : X, h A₀ ∂μ = h A₀ := by
    dsimp only [μ]
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  unfold bdyCoeff
  linarith

lemma bdyWeight_sub_orth {N : ℕ} (β : ℝ) (Ls : ℕ)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ}
    (hφ₀_cont : Continuous φ₀)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1) :
    ∫ A : MultiSlabTransfer.SliceConfig N Ls,
      (φ₀ A : ℂ) * (MultiSlabTransfer.bdyWeight N β Ls A - (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ A : ℂ))
      ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0 := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  have hpt : (fun A => (φ₀ A : ℂ) *
      (MultiSlabTransfer.bdyWeight N β Ls A - (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ A : ℂ))) =
      fun A => ((φ₀ A * Real.exp (-(1 / 2 : ℝ) * MultiSlabTransfer.sliceSpatialAction β Ls A) : ℝ) : ℂ) -
        (bdyCoeff β Ls φ₀ : ℂ) * (((φ₀ A) ^ 2 : ℝ) : ℂ) := by
    funext A
    unfold MultiSlabTransfer.bdyWeight
    push_cast
    ring
  have hi1 : Integrable (fun A =>
      ((φ₀ A * Real.exp (-(1 / 2 : ℝ) * MultiSlabTransfer.sliceSpatialAction β Ls A) : ℝ) : ℂ)) μ :=
    MultiSlabTransfer.integrable_continuous_compact μ
      (Complex.continuous_ofReal.comp
        (hφ₀_cont.mul (Real.continuous_exp.comp
          (continuous_const.mul (MultiSlabTransfer.continuous_sliceSpatialAction N β Ls)))))
  have hi2 : Integrable (fun A => (bdyCoeff β Ls φ₀ : ℂ) * (((φ₀ A) ^ 2 : ℝ) : ℂ)) μ :=
    MultiSlabTransfer.integrable_continuous_compact μ
      (continuous_const.mul (Complex.continuous_ofReal.comp (hφ₀_cont.pow 2)))
  have hr1 : ∫ A, ((φ₀ A * Real.exp (-(1 / 2 : ℝ) *
      MultiSlabTransfer.sliceSpatialAction β Ls A) : ℝ) : ℂ) ∂μ = (bdyCoeff β Ls φ₀ : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  have hr2 : ∫ A, (((φ₀ A) ^ 2 : ℝ) : ℂ) ∂μ = ((∫ A, (φ₀ A) ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  change ∫ A, (φ₀ A : ℂ) *
      (MultiSlabTransfer.bdyWeight N β Ls A - (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ A : ℂ)) ∂μ = 0
  rw [hpt, integral_sub hi1 hi2, integral_const_mul, hr1, hr2, hφ₀_norm]
  simp

/-- Normalized orthogonal remainder `r_j = (lam₀^j)⁻¹ * T^[j] (w_bdy - c_w * φ₀)`. -/
def bdyRem (N : ℕ) (β : ℝ) (Ls : ℕ)
    (φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ) (lam₀ : ℝ) (j : ℕ)
    (A : MultiSlabTransfer.SliceConfig N Ls) : ℂ :=
  ((lam₀ ^ j : ℝ)⁻¹ : ℂ) *
    ((MultiSlabTransfer.transferOp N β Ls)^[j]
      (fun B => MultiSlabTransfer.bdyWeight N β Ls B - (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ B : ℂ)) A)

lemma continuous_bdyRem (N : ℕ) (β : ℝ) (Ls : ℕ)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} (hφ₀_cont : Continuous φ₀)
    (lam₀ : ℝ) (j : ℕ) :
    Continuous (bdyRem N β Ls φ₀ lam₀ j) :=
  continuous_const.mul
    (MultiSlabTransfer.continuous_transferOp_iterate N β Ls j
      ((MultiSlabTransfer.continuous_bdyWeight N β Ls).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp hφ₀_cont))))

lemma bdy_iterate_decomp (N : ℕ) (β : ℝ) (Ls : ℕ)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ : ℝ}
    (hφ₀_cont : Continuous φ₀) (hlam₀_pos : 0 < lam₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (j : ℕ) (A : MultiSlabTransfer.SliceConfig N Ls) :
    ((lam₀ ^ j : ℝ)⁻¹ : ℂ) *
        ((MultiSlabTransfer.transferOp N β Ls)^[j] (MultiSlabTransfer.bdyWeight N β Ls) A) =
      (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ A : ℂ) + bdyRem N β Ls φ₀ lam₀ j A := by
  have hw_split : MultiSlabTransfer.bdyWeight N β Ls =
      fun B => (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ B : ℂ) +
        (MultiSlabTransfer.bdyWeight N β Ls B - (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ B : ℂ)) := by
    funext B; ring
  have h1 : (MultiSlabTransfer.transferOp N β Ls)^[j] (MultiSlabTransfer.bdyWeight N β Ls) A =
      (bdyCoeff β Ls φ₀ : ℂ) * ((lam₀ ^ j : ℝ) : ℂ) * (φ₀ A : ℂ) +
      (MultiSlabTransfer.transferOp N β Ls)^[j]
        (fun B => MultiSlabTransfer.bdyWeight N β Ls B - (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ B : ℂ)) A := by
    conv_lhs => rw [hw_split]
    rw [transferOp_iterate_add N β Ls j
      (u := fun B => (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ B : ℂ))
      (v := fun B => MultiSlabTransfer.bdyWeight N β Ls B - (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ B : ℂ))
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ₀_cont))
      ((MultiSlabTransfer.continuous_bdyWeight N β Ls).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp hφ₀_cont))) A,
      transferOp_iterate_const_mul N β Ls j (bdyCoeff β Ls φ₀ : ℂ) (fun B => (φ₀ B : ℂ)) A,
      transferOp_iterate_eigenfunction N β Ls hφ₀_eig j A]
    ring
  rw [h1]
  unfold bdyRem
  have hne : ((lam₀ ^ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hlam₀_pos j).ne'
  rw [mul_add]
  congr 1
  have hinv : ((lam₀ ^ j : ℝ)⁻¹ : ℂ) * ((lam₀ ^ j : ℝ) : ℂ) = 1 := inv_mul_cancel₀ hne
  calc ((lam₀ ^ j : ℝ)⁻¹ : ℂ) * ((bdyCoeff β Ls φ₀ : ℂ) * ((lam₀ ^ j : ℝ) : ℂ) * (φ₀ A : ℂ))
      = (bdyCoeff β Ls φ₀ : ℂ) * (((lam₀ ^ j : ℝ)⁻¹ : ℂ) * ((lam₀ ^ j : ℝ) : ℂ)) * (φ₀ A : ℂ) := by
          ring
    _ = (bdyCoeff β Ls φ₀ : ℂ) * 1 * (φ₀ A : ℂ) := by rw [hinv]
    _ = (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ A : ℂ) := by ring

lemma bdyRem_l2_bound (N : ℕ) (β : ℝ) (Ls : ℕ)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ τ : ℝ}
    (hφ₀_cont : Continuous φ₀)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hgap : ∀ g : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∫ A, (φ₀ A : ℂ) * g A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls g A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * τ) ^ 2 * ∫ A, ‖g A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
    (j : ℕ) :
    ∫ A, ‖bdyRem N β Ls φ₀ lam₀ j A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
      (τ ^ j) ^ 2 *
        ∫ A, ‖MultiSlabTransfer.bdyWeight N β Ls A - (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ A : ℂ)‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let w_perp : MultiSlabTransfer.SliceConfig N Ls → ℂ :=
    fun B => MultiSlabTransfer.bdyWeight N β Ls B - (bdyCoeff β Ls φ₀ : ℂ) * (φ₀ B : ℂ)
  have hw_cont : Continuous w_perp :=
    (MultiSlabTransfer.continuous_bdyWeight N β Ls).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ₀_cont))
  have horth : ∫ A, (φ₀ A : ℂ) * w_perp A ∂μ = 0 := bdyWeight_sub_orth β Ls hφ₀_cont hφ₀_norm
  have hdec := transferOp_iterate_l2_decay_orth N β Ls hφ₀_cont hφ₀_eig hgap hw_cont horth j
  have hrew : ∫ A, ‖bdyRem N β Ls φ₀ lam₀ j A‖ ^ 2 ∂μ =
      ((lam₀ ^ j)⁻¹) ^ 2 * ∫ A, ‖(MultiSlabTransfer.transferOp N β Ls)^[j] w_perp A‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    dsimp only [bdyRem, w_perp]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos hlam₀_pos j)]
    ring
  rw [hrew]
  calc ((lam₀ ^ j)⁻¹) ^ 2 * ∫ A, ‖(MultiSlabTransfer.transferOp N β Ls)^[j] w_perp A‖ ^ 2 ∂μ
      ≤ ((lam₀ ^ j)⁻¹) ^ 2 * (((lam₀ * τ) ^ j) ^ 2 * ∫ A, ‖w_perp A‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hdec (sq_nonneg _)
    _ = (τ ^ j) ^ 2 * ∫ A, ‖w_perp A‖ ^ 2 ∂μ := by
        have h1 : ((lam₀ ^ j)⁻¹) ^ 2 * (lam₀ ^ j) ^ 2 = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (pow_pos hlam₀_pos j).ne', one_pow]
        rw [mul_pow, mul_pow]
        calc ((lam₀ ^ j)⁻¹) ^ 2 * ((lam₀ ^ j) ^ 2 * (τ ^ j) ^ 2 * ∫ A, ‖w_perp A‖ ^ 2 ∂μ)
            = (((lam₀ ^ j)⁻¹) ^ 2 * (lam₀ ^ j) ^ 2) * ((τ ^ j) ^ 2 * ∫ A, ‖w_perp A‖ ^ 2 ∂μ) := by
                ring
          _ = 1 * ((τ ^ j) ^ 2 * ∫ A, ‖w_perp A‖ ^ 2 ∂μ) := by rw [h1]
          _ = (τ ^ j) ^ 2 * ∫ A, ‖w_perp A‖ ^ 2 ∂μ := one_mul _

/-! ## 3. Unified `Lt → ∞` Limit Theorem for Multi-Slab Transfer Integrals -/

/-- Unified strip-limit theorem for rescaled multi-slab transfer integrals:
    as both boundary distances `k₁ k, k₂ k → ∞`, the free-BC boundary weights project
    onto the Perron–Frobenius ground state `c_w * φ₀`. -/
theorem tendsto_rescaled_twoPoint_integral {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ τ : ℝ}
    (hφ₀_cont : Continuous φ₀)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀) (hτ_nn : 0 ≤ τ) (hτ_lt : τ < 1)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hgap : ∀ g : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∫ A, (φ₀ A : ℂ) * g A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls g A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * τ) ^ 2 * ∫ A, ‖g A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
    (n : ℕ) (k₁ k₂ : ℕ → ℕ)
    (hk₁ : Filter.Tendsto k₁ Filter.atTop Filter.atTop)
    (hk₂ : Filter.Tendsto k₂ Filter.atTop Filter.atTop)
    (F₁ F₂ : MultiSlabTransfer.SliceConfig N Ls → ℂ)
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) :
    Filter.Tendsto
      (fun k : ℕ =>
        ((lam₀ ^ (k₁ k + n + k₂ k) : ℝ)⁻¹ : ℂ) *
          ∫ A, (((MultiSlabTransfer.transferOp N β Ls)^[k₁ k] (MultiSlabTransfer.bdyWeight N β Ls)) A) *
            F₁ A *
            (((MultiSlabTransfer.transferOp N β Ls)^[n]
              (fun B => F₂ B * (((MultiSlabTransfer.transferOp N β Ls)^[k₂ k]
                (MultiSlabTransfer.bdyWeight N β Ls)) B))) A)
            ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
      Filter.atTop
      (nhds ((((bdyCoeff β Ls φ₀) ^ 2 : ℝ) : ℂ) * ((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
        ∫ A, ((φ₀ A : ℂ) * F₁ A) *
          (((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => F₂ B * (φ₀ B : ℂ))) A)
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))) := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let T := MultiSlabTransfer.transferOp N β Ls
  let w := MultiSlabTransfer.bdyWeight N β Ls
  let cw := bdyCoeff β Ls φ₀
  let X := MultiSlabTransfer.SliceConfig N Ls
  let a₀ : X → ℂ := fun A => ((cw : ℂ) * (φ₀ A : ℂ)) * F₁ A
  let b₀ : X → ℂ := fun B => F₂ B * ((cw : ℂ) * (φ₀ B : ℂ))
  have ha₀_cont : Continuous a₀ :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hφ₀_cont)).mul hF₁
  have hb₀_cont : Continuous b₀ :=
    hF₂.mul (continuous_const.mul (Complex.continuous_ofReal.comp hφ₀_cont))
  let e₁ : ℕ → X → ℂ := fun k A => bdyRem N β Ls φ₀ lam₀ (k₁ k) A * F₁ A
  let e₂ : ℕ → X → ℂ := fun k B => F₂ B * bdyRem N β Ls φ₀ lam₀ (k₂ k) B
  have he₁_cont : ∀ k, Continuous (e₁ k) := fun k =>
    (continuous_bdyRem N β Ls hφ₀_cont lam₀ (k₁ k)).mul hF₁
  have he₂_cont : ∀ k, Continuous (e₂ k) := fun k =>
    hF₂.mul (continuous_bdyRem N β Ls hφ₀_cont lam₀ (k₂ k))
  -- Identify the main limit term
  have hmain : ((lam₀ ^ n : ℝ)⁻¹ : ℂ) * ∫ A, a₀ A * (T^[n] b₀ A) ∂μ =
      ((cw ^ 2 : ℝ) : ℂ) * ((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
        ∫ A, ((φ₀ A : ℂ) * F₁ A) * (T^[n] (fun B => F₂ B * (φ₀ B : ℂ)) A) ∂μ := by
    have hb₀_eq : b₀ = fun B => (cw : ℂ) * (F₂ B * (φ₀ B : ℂ)) := by
      funext B; simp only [b₀]; ring
    have hpt : (fun A => a₀ A * (T^[n] b₀ A)) =
        fun A => ((cw ^ 2 : ℝ) : ℂ) *
          (((φ₀ A : ℂ) * F₁ A) * (T^[n] (fun B => F₂ B * (φ₀ B : ℂ)) A)) := by
      funext A
      rw [hb₀_eq, transferOp_iterate_const_mul N β Ls n (cw : ℂ) (fun B => F₂ B * (φ₀ B : ℂ)) A]
      simp only [a₀]
      push_cast
      ring
    rw [hpt, integral_const_mul]
    ring
  -- Rewrite the `k`-th term using `bdy_iterate_decomp`
  have hrew : ∀ k : ℕ,
      ((lam₀ ^ (k₁ k + n + k₂ k) : ℝ)⁻¹ : ℂ) *
        ∫ A, ((T^[k₁ k] w) A) * F₁ A * ((T^[n] (fun B => F₂ B * ((T^[k₂ k] w) B))) A) ∂μ =
      ((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
        ∫ A, (a₀ A + e₁ k A) * ((T^[n] (fun B => b₀ B + e₂ k B)) A) ∂μ := by
    intro k
    have hpow : ((lam₀ ^ (k₁ k + n + k₂ k) : ℝ)⁻¹ : ℂ) =
        ((lam₀ ^ n : ℝ)⁻¹ : ℂ) * (((lam₀ ^ (k₁ k) : ℝ)⁻¹ : ℂ) * ((lam₀ ^ (k₂ k) : ℝ)⁻¹ : ℂ)) := by
      rw [pow_add, pow_add]
      push_cast
      rw [mul_inv, mul_inv]
      ring
    rw [hpow, mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    dsimp only
    have hinner : ((lam₀ ^ (k₂ k) : ℝ)⁻¹ : ℂ) *
        ((T^[n] (fun B => F₂ B * ((T^[k₂ k] w) B))) A) =
        (T^[n] (fun B => b₀ B + e₂ k B)) A := by
      rw [← transferOp_iterate_const_mul N β Ls n ((lam₀ ^ (k₂ k) : ℝ)⁻¹ : ℂ)
        (fun B => F₂ B * ((T^[k₂ k] w) B)) A]
      dsimp only [T]
      refine congrFun (congrArg ((MultiSlabTransfer.transferOp N β Ls)^[n]) (funext fun B => ?_)) A
      have hd2 := bdy_iterate_decomp N β Ls hφ₀_cont hlam₀_pos hφ₀_eig (k₂ k) B
      calc ((lam₀ ^ (k₂ k) : ℝ)⁻¹ : ℂ) * (F₂ B * ((T^[k₂ k] w) B))
          = F₂ B * (((lam₀ ^ (k₂ k) : ℝ)⁻¹ : ℂ) * ((T^[k₂ k] w) B)) := by ring
        _ = F₂ B * ((cw : ℂ) * (φ₀ B : ℂ) + bdyRem N β Ls φ₀ lam₀ (k₂ k) B) := by rw [hd2]
        _ = b₀ B + e₂ k B := by simp only [b₀, e₂]; ring
    have hd1 := bdy_iterate_decomp N β Ls hφ₀_cont hlam₀_pos hφ₀_eig (k₁ k) A
    calc ((lam₀ ^ (k₁ k) : ℝ)⁻¹ : ℂ) * ((lam₀ ^ (k₂ k) : ℝ)⁻¹ : ℂ) *
          (((T^[k₁ k] w) A) * F₁ A * ((T^[n] (fun B => F₂ B * ((T^[k₂ k] w) B))) A))
        = ((((lam₀ ^ (k₁ k) : ℝ)⁻¹ : ℂ) * ((T^[k₁ k] w) A)) * F₁ A) *
            (((lam₀ ^ (k₂ k) : ℝ)⁻¹ : ℂ) * ((T^[n] (fun B => F₂ B * ((T^[k₂ k] w) B))) A)) := by
            ring
      _ = (a₀ A + e₁ k A) * ((T^[n] (fun B => b₀ B + e₂ k B)) A) := by
            rw [hd1, hinner]
            simp only [a₀, e₁]
            ring
  dsimp only [T, w, μ] at hrew
  dsimp only [cw, T, μ] at hmain
  simp_rw [hrew]
  rw [← hmain]
  refine Filter.Tendsto.const_mul ((lam₀ ^ n : ℝ)⁻¹ : ℂ) ?_
  rw [← tendsto_sub_nhds_zero_iff]
  -- Sup bounds on `F₁` and `F₂` from compactness of `X`
  have hne : (Set.univ : Set X).Nonempty := ⟨fun _ => 1, Set.mem_univ _⟩
  obtain ⟨A₁, _, hM₁⟩ := isCompact_univ.exists_isMaxOn hne hF₁.norm.continuousOn
  obtain ⟨A₂, _, hM₂⟩ := isCompact_univ.exists_isMaxOn hne hF₂.norm.continuousOn
  set M₁ : ℝ := ‖F₁ A₁‖
  set M₂ : ℝ := ‖F₂ A₂‖
  have hM₁_nn : 0 ≤ M₁ := norm_nonneg _
  have hM₂_nn : 0 ≤ M₂ := norm_nonneg _
  set Mw : ℝ := ∫ A, ‖w A - (cw : ℂ) * (φ₀ A : ℂ)‖ ^ 2 ∂μ
  have hMw_nn : 0 ≤ Mw := integral_nonneg fun _ => sq_nonneg _
  set Ba : ℝ := Real.sqrt (∫ A, ‖a₀ A‖ ^ 2 ∂μ)
  set Bb : ℝ := Real.sqrt (∫ A, ‖b₀ A‖ ^ 2 ∂μ)
  -- `L²` norm bounds for `e₁ k` and `e₂ k`
  have he₁_l2 : ∀ k : ℕ,
      Real.sqrt (∫ A, ‖e₁ k A‖ ^ 2 ∂μ) ≤ M₁ * Real.sqrt Mw * τ ^ (k₁ k) := by
    intro k
    have h1 : ∫ A, ‖e₁ k A‖ ^ 2 ∂μ ≤ M₁ ^ 2 * ∫ A, ‖bdyRem N β Ls φ₀ lam₀ (k₁ k) A‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono
        (MultiSlabTransfer.integrable_continuous_compact μ ((he₁_cont k).norm.pow 2))
        ((MultiSlabTransfer.integrable_continuous_compact μ
          ((continuous_bdyRem N β Ls hφ₀_cont lam₀ (k₁ k)).norm.pow 2)).const_mul _)
        fun A => ?_
      dsimp only [e₁]
      rw [norm_mul, mul_pow]
      have hF₁A : ‖F₁ A‖ ^ 2 ≤ M₁ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hM₁ (Set.mem_univ A)) 2
      have hmul := mul_le_mul_of_nonneg_left hF₁A (sq_nonneg ‖bdyRem N β Ls φ₀ lam₀ (k₁ k) A‖)
      linarith
    have h2 := bdyRem_l2_bound N β Ls hφ₀_cont hφ₀_norm hlam₀_pos hφ₀_eig hgap (k₁ k)
    have h3 : ∫ A, ‖e₁ k A‖ ^ 2 ∂μ ≤ (M₁ * Real.sqrt Mw * τ ^ (k₁ k)) ^ 2 := by
      calc ∫ A, ‖e₁ k A‖ ^ 2 ∂μ
          ≤ M₁ ^ 2 * ((τ ^ (k₁ k)) ^ 2 * Mw) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg M₁))
        _ = (M₁ * Real.sqrt Mw * τ ^ (k₁ k)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hMw_nn]; ring
    exact (Real.sqrt_le_sqrt h3).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg hM₁_nn (Real.sqrt_nonneg _)) (pow_nonneg hτ_nn _)))
  have he₂_l2 : ∀ k : ℕ,
      Real.sqrt (∫ A, ‖e₂ k A‖ ^ 2 ∂μ) ≤ M₂ * Real.sqrt Mw * τ ^ (k₂ k) := by
    intro k
    have h1 : ∫ A, ‖e₂ k A‖ ^ 2 ∂μ ≤ M₂ ^ 2 * ∫ A, ‖bdyRem N β Ls φ₀ lam₀ (k₂ k) A‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono
        (MultiSlabTransfer.integrable_continuous_compact μ ((he₂_cont k).norm.pow 2))
        ((MultiSlabTransfer.integrable_continuous_compact μ
          ((continuous_bdyRem N β Ls hφ₀_cont lam₀ (k₂ k)).norm.pow 2)).const_mul _)
        fun A => ?_
      dsimp only [e₂]
      rw [norm_mul, mul_pow]
      have hF₂A : ‖F₂ A‖ ^ 2 ≤ M₂ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hM₂ (Set.mem_univ A)) 2
      exact mul_le_mul_of_nonneg_right hF₂A (sq_nonneg _)
    have h2 := bdyRem_l2_bound N β Ls hφ₀_cont hφ₀_norm hlam₀_pos hφ₀_eig hgap (k₂ k)
    have h3 : ∫ A, ‖e₂ k A‖ ^ 2 ∂μ ≤ (M₂ * Real.sqrt Mw * τ ^ (k₂ k)) ^ 2 := by
      calc ∫ A, ‖e₂ k A‖ ^ 2 ∂μ
          ≤ M₂ ^ 2 * ((τ ^ (k₂ k)) ^ 2 * Mw) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg M₂))
        _ = (M₂ * Real.sqrt Mw * τ ^ (k₂ k)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hMw_nn]; ring
    exact (Real.sqrt_le_sqrt h3).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg hM₂_nn (Real.sqrt_nonneg _)) (pow_nonneg hτ_nn _)))
  -- Bound the norm of the difference by a decaying upper bound
  let bound : ℕ → ℝ := fun k =>
    (M₁ * Real.sqrt Mw * Bb) * τ ^ (k₁ k) +
    (Ba * (M₂ * Real.sqrt Mw)) * τ ^ (k₂ k) +
    ((M₁ * Real.sqrt Mw) * (M₂ * Real.sqrt Mw)) * (τ ^ (k₁ k) * τ ^ (k₂ k))
  have hnorm_le : ∀ k : ℕ,
      ‖(∫ A, (a₀ A + e₁ k A) * ((T^[n] (fun B => b₀ B + e₂ k B)) A) ∂μ) -
        (∫ A, a₀ A * (T^[n] b₀ A) ∂μ)‖ ≤ bound k := by
    intro k
    have hTb₀_cont := MultiSlabTransfer.continuous_transferOp_iterate N β Ls n hb₀_cont
    have hTe₂_cont := MultiSlabTransfer.continuous_transferOp_iterate N β Ls n (he₂_cont k)
    have hTadd : ∀ A, (T^[n] (fun B => b₀ B + e₂ k B)) A = T^[n] b₀ A + T^[n] (e₂ k) A :=
      transferOp_iterate_add N β Ls n hb₀_cont (he₂_cont k)
    have hdiff_eq :
        (∫ A, (a₀ A + e₁ k A) * ((T^[n] (fun B => b₀ B + e₂ k B)) A) ∂μ) -
          (∫ A, a₀ A * (T^[n] b₀ A) ∂μ) =
        (∫ A, e₁ k A * (T^[n] b₀ A) ∂μ) +
        (∫ A, a₀ A * (T^[n] (e₂ k) A) ∂μ) +
        (∫ A, e₁ k A * (T^[n] (e₂ k) A) ∂μ) := by
      have hi_all : Integrable (fun A => (a₀ A + e₁ k A) * ((T^[n] (fun B => b₀ B + e₂ k B)) A)) μ :=
        MultiSlabTransfer.integrable_continuous_compact μ
          ((ha₀_cont.add (he₁_cont k)).mul
            (MultiSlabTransfer.continuous_transferOp_iterate N β Ls n (hb₀_cont.add (he₂_cont k))))
      have hi0 : Integrable (fun A => a₀ A * (T^[n] b₀ A)) μ :=
        MultiSlabTransfer.integrable_continuous_compact μ (ha₀_cont.mul hTb₀_cont)
      have hi1 : Integrable (fun A => e₁ k A * (T^[n] b₀ A)) μ :=
        MultiSlabTransfer.integrable_continuous_compact μ ((he₁_cont k).mul hTb₀_cont)
      have hi2 : Integrable (fun A => a₀ A * (T^[n] (e₂ k) A)) μ :=
        MultiSlabTransfer.integrable_continuous_compact μ (ha₀_cont.mul hTe₂_cont)
      have hi3 : Integrable (fun A => e₁ k A * (T^[n] (e₂ k) A)) μ :=
        MultiSlabTransfer.integrable_continuous_compact μ ((he₁_cont k).mul hTe₂_cont)
      rw [← integral_sub hi_all hi0]
      have hpt : (fun A => (a₀ A + e₁ k A) * ((T^[n] (fun B => b₀ B + e₂ k B)) A) -
            a₀ A * (T^[n] b₀ A)) =
          fun A => (e₁ k A * (T^[n] b₀ A) + a₀ A * (T^[n] (e₂ k) A)) +
            e₁ k A * (T^[n] (e₂ k) A) := by
        funext A
        rw [hTadd A]
        ring
      have hi12 : Integrable (fun A => e₁ k A * (T^[n] b₀ A) + a₀ A * (T^[n] (e₂ k) A)) μ :=
        hi1.add hi2
      rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2]
    rw [hdiff_eq]
    have hTb₀_l2 : Real.sqrt (∫ A, ‖T^[n] b₀ A‖ ^ 2 ∂μ) ≤ Bb :=
      Real.sqrt_le_sqrt (transferOp_iterate_l2_contraction hN hβ Ls n hb₀_cont)
    have hTe₂_l2 : Real.sqrt (∫ A, ‖T^[n] (e₂ k) A‖ ^ 2 ∂μ) ≤ M₂ * Real.sqrt Mw * τ ^ (k₂ k) :=
      (Real.sqrt_le_sqrt (transferOp_iterate_l2_contraction hN hβ Ls n (he₂_cont k))).trans (he₂_l2 k)
    have hB1 : ‖∫ A, e₁ k A * (T^[n] b₀ A) ∂μ‖ ≤ (M₁ * Real.sqrt Mw * Bb) * τ ^ (k₁ k) := by
      calc ‖∫ A, e₁ k A * (T^[n] b₀ A) ∂μ‖
          ≤ Real.sqrt (∫ A, ‖e₁ k A‖ ^ 2 ∂μ) * Real.sqrt (∫ A, ‖T^[n] b₀ A‖ ^ 2 ∂μ) :=
            norm_integral_mul_le_l2 N Ls (he₁_cont k) hTb₀_cont
        _ ≤ (M₁ * Real.sqrt Mw * τ ^ (k₁ k)) * Bb :=
            mul_le_mul (he₁_l2 k) hTb₀_l2 (Real.sqrt_nonneg _)
              (mul_nonneg (mul_nonneg hM₁_nn (Real.sqrt_nonneg _)) (pow_nonneg hτ_nn _))
        _ = (M₁ * Real.sqrt Mw * Bb) * τ ^ (k₁ k) := by ring
    have hB2 : ‖∫ A, a₀ A * (T^[n] (e₂ k) A) ∂μ‖ ≤ (Ba * (M₂ * Real.sqrt Mw)) * τ ^ (k₂ k) := by
      calc ‖∫ A, a₀ A * (T^[n] (e₂ k) A) ∂μ‖
          ≤ Ba * Real.sqrt (∫ A, ‖T^[n] (e₂ k) A‖ ^ 2 ∂μ) :=
            norm_integral_mul_le_l2 N Ls ha₀_cont hTe₂_cont
        _ ≤ Ba * (M₂ * Real.sqrt Mw * τ ^ (k₂ k)) :=
            mul_le_mul_of_nonneg_left hTe₂_l2 (Real.sqrt_nonneg _)
        _ = (Ba * (M₂ * Real.sqrt Mw)) * τ ^ (k₂ k) := by ring
    have hB3 : ‖∫ A, e₁ k A * (T^[n] (e₂ k) A) ∂μ‖ ≤
        ((M₁ * Real.sqrt Mw) * (M₂ * Real.sqrt Mw)) * (τ ^ (k₁ k) * τ ^ (k₂ k)) := by
      calc ‖∫ A, e₁ k A * (T^[n] (e₂ k) A) ∂μ‖
          ≤ Real.sqrt (∫ A, ‖e₁ k A‖ ^ 2 ∂μ) * Real.sqrt (∫ A, ‖T^[n] (e₂ k) A‖ ^ 2 ∂μ) :=
            norm_integral_mul_le_l2 N Ls (he₁_cont k) hTe₂_cont
        _ ≤ (M₁ * Real.sqrt Mw * τ ^ (k₁ k)) * (M₂ * Real.sqrt Mw * τ ^ (k₂ k)) :=
            mul_le_mul (he₁_l2 k) hTe₂_l2 (Real.sqrt_nonneg _)
              (mul_nonneg (mul_nonneg hM₁_nn (Real.sqrt_nonneg _)) (pow_nonneg hτ_nn _))
        _ = ((M₁ * Real.sqrt Mw) * (M₂ * Real.sqrt Mw)) * (τ ^ (k₁ k) * τ ^ (k₂ k)) := by ring
    have htri : ‖(∫ A, e₁ k A * (T^[n] b₀ A) ∂μ) + (∫ A, a₀ A * (T^[n] (e₂ k) A) ∂μ) +
        (∫ A, e₁ k A * (T^[n] (e₂ k) A) ∂μ)‖ ≤
        ‖∫ A, e₁ k A * (T^[n] b₀ A) ∂μ‖ + ‖∫ A, a₀ A * (T^[n] (e₂ k) A) ∂μ‖ +
        ‖∫ A, e₁ k A * (T^[n] (e₂ k) A) ∂μ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    dsimp only [bound]
    linarith
  have hpow0 : Filter.Tendsto (fun j : ℕ => τ ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hτ_nn hτ_lt
  have hbound0 : Filter.Tendsto bound Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun k => τ ^ (k₁ k)) Filter.atTop (nhds 0) := hpow0.comp hk₁
    have ht2 : Filter.Tendsto (fun k => τ ^ (k₂ k)) Filter.atTop (nhds 0) := hpow0.comp hk₂
    have h1 := ht1.const_mul (M₁ * Real.sqrt Mw * Bb)
    have h2 := ht2.const_mul (Ba * (M₂ * Real.sqrt Mw))
    have h3 := (ht1.mul ht2).const_mul ((M₁ * Real.sqrt Mw) * (M₂ * Real.sqrt Mw))
    simpa [bound] using (h1.add h2).add h3
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) hnorm_le hbound0)

/-! ## 4. Exact `Lt → ∞` Limit of `boxWilsonCovariance` for 3D-Gauge-Invariant Slice Observables -/

theorem tendsto_boxWilsonCovariance_slice {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {Ls : ℕ} (hLs : 1 ≤ Ls)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ τ : ℝ}
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀) (hτ_nn : 0 ≤ τ) (hτ_lt : τ < 1)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hφ₀_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A)
    (hgap : ∀ g : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∫ A, (φ₀ A : ℂ) * g A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls g A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * τ) ^ 2 * ∫ A, ‖g A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
    (g : C(MultiSlabTransfer.SliceConfig N Ls, ℝ))
    (hg_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      g (MultiSlabTransfer.sliceGaugeAct h A) = g A)
    (hg_orth : ∫ A, (φ₀ A : ℂ) * (g A : ℂ) ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0)
    (n : ℕ) :
    let F : MultiSlabTransfer.SliceConfig N Ls → ℝ := fun A => g A / φ₀ A
    let F₀ : GaugeConfig N → ℝ := fun U => F (MultiSlabTransfer.extractSlice (Ls := Ls) 0 U)
    let Fₙ : GaugeConfig N → ℝ :=
      fun U => F (MultiSlabTransfer.extractSlice (Ls := Ls) 0 (timeShiftConfig n U))
    Filter.Tendsto
      (fun k : ℕ =>
        boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β ⟨Ls, k + n + 1, hLs, by omega⟩
          (fun U => (F₀ U : ℂ)) (fun U => (Fₙ U : ℂ)))
      Filter.atTop
      (nhds (((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
        ∫ A, (g A : ℂ) * ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A)
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))) := by
  intro F F₀ Fₙ
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let T := MultiSlabTransfer.transferOp N β Ls
  let w := MultiSlabTransfer.bdyWeight N β Ls
  let cw := bdyCoeff β Ls φ₀
  let Fc : MultiSlabTransfer.SliceConfig N Ls → ℂ := fun A => (F A : ℂ)
  have hF_cont : Continuous F := g.continuous.div hφ₀_cont fun A => (hφ₀_pos A).ne'
  have hFc_cont : Continuous Fc := Complex.continuous_ofReal.comp hF_cont
  have hFc_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      Fc (MultiSlabTransfer.sliceGaugeAct h A) = Fc A := by
    intro h A
    dsimp only [Fc, F]
    rw [hg_gauge h A, hφ₀_gauge h A]
  have hφF : ∀ A, (φ₀ A : ℂ) * Fc A = (g A : ℂ) := by
    intro A
    dsimp only [Fc, F]
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (hφ₀_pos A).ne']
  have hFφ : ∀ A, Fc A * (φ₀ A : ℂ) = (g A : ℂ) := by
    intro A; rw [mul_comm, hφF A]
  let Λ : ℕ → SymmetricBox := fun k => ⟨Ls, k + n + 1, hLs, by omega⟩
  let α : ℕ → ℂ := fun k => ((lam₀ ^ (2 * (k + n + 1)) : ℝ)⁻¹ : ℂ)
  have hα_ne : ∀ k, α k ≠ 0 := fun k =>
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hlam₀_pos _).ne')
  -- 1. Rescaled partition function tends to `cw² ≠ 0`
  have hZ_lim : Filter.Tendsto
      (fun k => α k * (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β (Λ k) : ℂ))
      Filter.atTop (nhds ((cw ^ 2 : ℝ) : ℂ)) := by
    have ht := tendsto_rescaled_twoPoint_integral hN hβ Ls hφ₀_cont hφ₀_norm hlam₀_pos
      hτ_nn hτ_lt hφ₀_eig hgap 0 (fun k => k + n + 1) (fun k => k + n + 1)
      (Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ k + n + 1 by omega) tendsto_id)
      (Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ k + n + 1 by omega) tendsto_id)
      (fun _ => 1) (fun _ => 1) continuous_const continuous_const
    have hlim_eq : ((cw ^ 2 : ℝ) : ℂ) * ((lam₀ ^ 0 : ℝ)⁻¹ : ℂ) *
        ∫ A, ((φ₀ A : ℂ) * 1) * (T^[0] (fun B => 1 * (φ₀ B : ℂ)) A) ∂μ = ((cw ^ 2 : ℝ) : ℂ) := by
      have hpt : (fun A => ((φ₀ A : ℂ) * 1) * (T^[0] (fun B => 1 * (φ₀ B : ℂ)) A)) =
          fun A => (((φ₀ A) ^ 2 : ℝ) : ℂ) := by
        funext A; simp [sq]
      have hofR : ∫ A, (((φ₀ A) ^ 2 : ℝ) : ℂ) ∂μ = ((∫ A, (φ₀ A) ^ 2 ∂μ : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ)
      rw [hpt, hofR, hφ₀_norm]
      simp
    dsimp only [cw, T, μ] at hlim_eq
    rw [hlim_eq] at ht
    refine ht.congr fun k => ?_
    have h2p := (MultiSlabTransfer.boxWilson_timeShift_twoPoint_eq_transferOp N β (Λ k) 0 0
      (by dsimp [Λ]; omega) (by dsimp [Λ]; omega)
      (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) continuous_const continuous_const
      (fun _ _ => rfl) (fun _ _ => rfl)).2
    have hZcast : (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β (Λ k) : ℂ) =
        ∫ U : FiniteBoxConfig N (Λ k), (boxWilsonWeight β (Λ k) U : ℂ) * ((1 : ℂ) * 1)
          ∂(Measure.pi fun _ : (Λ k).boxLinks => SUNHaar.sunHaarMeasure N) := by
      unfold boxWilsonPartitionFn
      simp only [mul_one]
      exact (integral_ofReal (𝕜 := ℂ)).symm
    have hk1 : (0 + ((Λ k).Lt : ℤ)).toNat = k + n + 1 := by dsimp [Λ]; omega
    have hk2 : (((Λ k).Lt : ℤ) - 0 - (0 : ℕ)).toNat = k + n + 1 := by dsimp [Λ]; omega
    have hexp : (k + n + 1) + 0 + (k + n + 1) = 2 * (k + n + 1) := by omega
    rw [hZcast, h2p]
    dsimp only [α]
    rw [hk1, hk2, hexp]
  -- 2. Rescaled two-point numerator tends to `cw² * (lam₀ ^ n)⁻¹ * ⟨g, T^[n] g⟩`
  have hN2_lim : Filter.Tendsto
      (fun k => α k *
        ∫ U : FiniteBoxConfig N (Λ k),
          (boxWilsonWeight β (Λ k) U : ℂ) *
            (star (F₀ (extendBoxConfig U) : ℂ) * (Fₙ (extendBoxConfig U) : ℂ))
          ∂(Measure.pi fun _ : (Λ k).boxLinks => SUNHaar.sunHaarMeasure N))
      Filter.atTop
      (nhds (((cw ^ 2 : ℝ) : ℂ) * ((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
        ∫ A, (g A : ℂ) * (T^[n] (fun B => (g B : ℂ)) A) ∂μ)) := by
    have ht := tendsto_rescaled_twoPoint_integral hN hβ Ls hφ₀_cont hφ₀_norm hlam₀_pos
      hτ_nn hτ_lt hφ₀_eig hgap n (fun k => k + n + 1) (fun k => k + 1)
      (Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ k + n + 1 by omega) tendsto_id)
      (Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ k + 1 by omega) tendsto_id)
      Fc Fc hFc_cont hFc_cont
    have hfun1 : (fun B => Fc B * (φ₀ B : ℂ)) = fun B => (g B : ℂ) := funext hFφ
    have hfun2 : (fun A => ((φ₀ A : ℂ) * Fc A) * (T^[n] (fun B => Fc B * (φ₀ B : ℂ)) A)) =
        fun A => (g A : ℂ) * (T^[n] (fun B => (g B : ℂ)) A) := by
      funext A; rw [hφF A, hfun1]
    dsimp only [T] at hfun2
    rw [hfun2] at ht
    refine ht.congr fun k => ?_
    have h2p := (MultiSlabTransfer.boxWilson_timeShift_twoPoint_eq_transferOp N β (Λ k) 0 n
      (by dsimp [Λ]; omega) (by dsimp [Λ]; omega)
      Fc Fc hFc_cont hFc_cont hFc_gauge hFc_gauge).2
    have hstar : (fun U : FiniteBoxConfig N (Λ k) =>
        (boxWilsonWeight β (Λ k) U : ℂ) *
          (star (F₀ (extendBoxConfig U) : ℂ) * (Fₙ (extendBoxConfig U) : ℂ))) =
        fun U : FiniteBoxConfig N (Λ k) =>
          (boxWilsonWeight β (Λ k) U : ℂ) *
            (Fc (MultiSlabTransfer.extractSlice 0 (extendBoxConfig U)) *
             Fc (MultiSlabTransfer.extractSlice 0 (timeShiftConfig n (extendBoxConfig U)))) := by
      funext U
      simp only [F₀, Fₙ, Fc, Complex.star_def, Complex.conj_ofReal]
    have hk1 : (0 + ((Λ k).Lt : ℤ)).toNat = k + n + 1 := by dsimp [Λ]; omega
    have hk2 : (((Λ k).Lt : ℤ) - 0 - (n : ℤ)).toNat = k + 1 := by dsimp [Λ]; omega
    have hexp : (k + n + 1) + n + (k + 1) = 2 * (k + n + 1) := by omega
    rw [hstar, h2p]
    dsimp only [α]
    rw [hk1, hk2, hexp]
  -- 3. Rescaled one-point numerator at slice `0` tends to `0`
  have hN1a_lim : Filter.Tendsto
      (fun k => α k *
        ∫ U : FiniteBoxConfig N (Λ k),
          (boxWilsonWeight β (Λ k) U : ℂ) * (F₀ (extendBoxConfig U) : ℂ)
          ∂(Measure.pi fun _ : (Λ k).boxLinks => SUNHaar.sunHaarMeasure N))
      Filter.atTop (nhds 0) := by
    have ht := tendsto_rescaled_twoPoint_integral hN hβ Ls hφ₀_cont hφ₀_norm hlam₀_pos
      hτ_nn hτ_lt hφ₀_eig hgap 0 (fun k => k + n + 1) (fun k => k + n + 1)
      (Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ k + n + 1 by omega) tendsto_id)
      (Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ k + n + 1 by omega) tendsto_id)
      Fc (fun _ => 1) hFc_cont continuous_const
    have hzero : ((cw ^ 2 : ℝ) : ℂ) * ((lam₀ ^ 0 : ℝ)⁻¹ : ℂ) *
        ∫ A, ((φ₀ A : ℂ) * Fc A) * (T^[0] (fun B => 1 * (φ₀ B : ℂ)) A) ∂μ = 0 := by
      have hpt : (fun A => ((φ₀ A : ℂ) * Fc A) * (T^[0] (fun B => 1 * (φ₀ B : ℂ)) A)) =
          fun A => (φ₀ A : ℂ) * (g A : ℂ) := by
        funext A
        simp only [Function.iterate_zero_apply, one_mul, hφF A]
        ring
      rw [hpt, hg_orth, mul_zero]
    dsimp only [cw, T, μ] at hzero
    rw [hzero] at ht
    refine ht.congr fun k => ?_
    have h2p := (MultiSlabTransfer.boxWilson_timeShift_twoPoint_eq_transferOp N β (Λ k) 0 0
      (by dsimp [Λ]; omega) (by dsimp [Λ]; omega)
      Fc (fun _ => 1) hFc_cont continuous_const hFc_gauge (fun _ _ => rfl)).2
    have hmul1 : (fun U : FiniteBoxConfig N (Λ k) =>
        (boxWilsonWeight β (Λ k) U : ℂ) * (F₀ (extendBoxConfig U) : ℂ)) =
        fun U : FiniteBoxConfig N (Λ k) =>
          (boxWilsonWeight β (Λ k) U : ℂ) *
            (Fc (MultiSlabTransfer.extractSlice 0 (extendBoxConfig U)) * (1 : ℂ)) := by
      funext U; simp only [F₀, Fc, mul_one]
    have hk1 : (0 + ((Λ k).Lt : ℤ)).toNat = k + n + 1 := by dsimp [Λ]; omega
    have hk2 : (((Λ k).Lt : ℤ) - 0 - (0 : ℕ)).toNat = k + n + 1 := by dsimp [Λ]; omega
    have hexp : (k + n + 1) + 0 + (k + n + 1) = 2 * (k + n + 1) := by omega
    rw [hmul1, h2p]
    dsimp only [α]
    rw [hk1, hk2, hexp]
  -- 4. Rescaled one-point numerator at slice `n` tends to `0`
  have hN1b_lim : Filter.Tendsto
      (fun k => α k *
        ∫ U : FiniteBoxConfig N (Λ k),
          (boxWilsonWeight β (Λ k) U : ℂ) * (Fₙ (extendBoxConfig U) : ℂ)
          ∂(Measure.pi fun _ : (Λ k).boxLinks => SUNHaar.sunHaarMeasure N))
      Filter.atTop (nhds 0) := by
    have ht := tendsto_rescaled_twoPoint_integral hN hβ Ls hφ₀_cont hφ₀_norm hlam₀_pos
      hτ_nn hτ_lt hφ₀_eig hgap 0 (fun k => k + 2 * n + 1) (fun k => k + 1)
      (Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ k + 2 * n + 1 by omega) tendsto_id)
      (Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ k + 1 by omega) tendsto_id)
      Fc (fun _ => 1) hFc_cont continuous_const
    have hzero : ((cw ^ 2 : ℝ) : ℂ) * ((lam₀ ^ 0 : ℝ)⁻¹ : ℂ) *
        ∫ A, ((φ₀ A : ℂ) * Fc A) * (T^[0] (fun B => 1 * (φ₀ B : ℂ)) A) ∂μ = 0 := by
      have hpt : (fun A => ((φ₀ A : ℂ) * Fc A) * (T^[0] (fun B => 1 * (φ₀ B : ℂ)) A)) =
          fun A => (φ₀ A : ℂ) * (g A : ℂ) := by
        funext A
        simp only [Function.iterate_zero_apply, one_mul, hφF A]
        ring
      rw [hpt, hg_orth, mul_zero]
    dsimp only [cw, T, μ] at hzero
    rw [hzero] at ht
    refine ht.congr fun k => ?_
    have h2p := (MultiSlabTransfer.boxWilson_timeShift_twoPoint_eq_transferOp N β (Λ k) (n : ℤ) 0
      (by dsimp [Λ]; omega) (by dsimp [Λ]; omega)
      Fc (fun _ => 1) hFc_cont continuous_const hFc_gauge (fun _ _ => rfl)).2
    have hmul1 : (fun U : FiniteBoxConfig N (Λ k) =>
        (boxWilsonWeight β (Λ k) U : ℂ) * (Fₙ (extendBoxConfig U) : ℂ)) =
        fun U : FiniteBoxConfig N (Λ k) =>
          (boxWilsonWeight β (Λ k) U : ℂ) *
            (Fc (MultiSlabTransfer.extractSlice (n : ℤ) (extendBoxConfig U)) * (1 : ℂ)) := by
      funext U
      simp only [Fₙ, Fc, mul_one, MultiSlabTransfer.extractSlice_timeShiftConfig, zero_add]
    have hk1 : ((n : ℤ) + ((Λ k).Lt : ℤ)).toNat = k + 2 * n + 1 := by dsimp [Λ]; omega
    have hk2 : (((Λ k).Lt : ℤ) - (n : ℤ) - (0 : ℕ)).toNat = k + 1 := by dsimp [Λ]; omega
    have hexp : (k + 2 * n + 1) + 0 + (k + 1) = 2 * (k + n + 1) := by omega
    rw [hmul1, h2p]
    dsimp only [α]
    rw [hk1, hk2, hexp]
  -- Combine via ratio invariance `(α * Z)⁻¹ * (α * N) = Z⁻¹ * N`
  have hcw2_ne : ((cw ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (bdyCoeff_pos β Ls hφ₀_cont hφ₀_pos)).ne'
  have hZ_inv := hZ_lim.inv₀ hcw2_ne
  have hratio : ∀ (k : ℕ) (H : GaugeConfig N → ℂ),
      boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (Λ k) H =
        (α k * (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β (Λ k) : ℂ))⁻¹ *
          (α k * ∫ U : FiniteBoxConfig N (Λ k),
            (boxWilsonWeight β (Λ k) U : ℂ) * H (extendBoxConfig U)
            ∂(Measure.pi fun _ : (Λ k).boxLinks => SUNHaar.sunHaarMeasure N)) := by
    intro k H
    unfold boxWilsonExpectation
    rw [mul_inv]
    calc (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β (Λ k) : ℂ)⁻¹ *
          ∫ U : FiniteBoxConfig N (Λ k),
            (boxWilsonWeight β (Λ k) U : ℂ) * H (extendBoxConfig U)
            ∂(Measure.pi fun _ : (Λ k).boxLinks => SUNHaar.sunHaarMeasure N)
        = (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β (Λ k) : ℂ)⁻¹ *
            ((α k)⁻¹ * α k) *
            ∫ U : FiniteBoxConfig N (Λ k),
              (boxWilsonWeight β (Λ k) U : ℂ) * H (extendBoxConfig U)
              ∂(Measure.pi fun _ : (Λ k).boxLinks => SUNHaar.sunHaarMeasure N) := by
            rw [inv_mul_cancel₀ (hα_ne k), mul_one]
      _ = ((α k)⁻¹ * (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β (Λ k) : ℂ)⁻¹) *
            (α k * ∫ U : FiniteBoxConfig N (Λ k),
              (boxWilsonWeight β (Λ k) U : ℂ) * H (extendBoxConfig U)
              ∂(Measure.pi fun _ : (Λ k).boxLinks => SUNHaar.sunHaarMeasure N)) := by ring
  have hE2 : Filter.Tendsto
      (fun k => boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (Λ k)
        (fun U => star (F₀ U : ℂ) * (Fₙ U : ℂ)))
      Filter.atTop
      (nhds (((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
        ∫ A, (g A : ℂ) * (T^[n] (fun B => (g B : ℂ)) A) ∂μ)) := by
    have hprod := hZ_inv.mul hN2_lim
    have hsimp : ((cw ^ 2 : ℝ) : ℂ)⁻¹ *
        (((cw ^ 2 : ℝ) : ℂ) * ((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
          ∫ A, (g A : ℂ) * (T^[n] (fun B => (g B : ℂ)) A) ∂μ) =
        ((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
          ∫ A, (g A : ℂ) * (T^[n] (fun B => (g B : ℂ)) A) ∂μ := by
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcw2_ne, one_mul]
    rw [hsimp] at hprod
    exact hprod.congr fun k => (hratio k _).symm
  have hE1a : Filter.Tendsto
      (fun k => boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (Λ k) (fun U => (F₀ U : ℂ)))
      Filter.atTop (nhds 0) := by
    have hprod := hZ_inv.mul hN1a_lim
    rw [mul_zero] at hprod
    exact hprod.congr fun k => (hratio k _).symm
  have hE1b : Filter.Tendsto
      (fun k => boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (Λ k) (fun U => (Fₙ U : ℂ)))
      Filter.atTop (nhds 0) := by
    have hprod := hZ_inv.mul hN1b_lim
    rw [mul_zero] at hprod
    exact hprod.congr fun k => (hratio k _).symm
  have hE1_prod : Filter.Tendsto
      (fun k =>
        star (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (Λ k) (fun U => (F₀ U : ℂ))) *
          boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (Λ k) (fun U => (Fₙ U : ℂ)))
      Filter.atTop (nhds 0) := by
    have hst : Filter.Tendsto
        (fun k => star (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β (Λ k)
          (fun U => (F₀ U : ℂ))))
        Filter.atTop (nhds (star (0 : ℂ))) :=
      continuous_star.continuousAt.tendsto.comp hE1a
    simpa using hst.mul hE1b
  have hcov := hE2.sub hE1_prod
  simpa [boxWilsonCovariance, Λ] using hcov

/-! ## 5. Uniform-in-`Ls` Moment Bound & Strong-Coupling Spectral Gap via `norm_le_of_bounded_moments` -/

/-- Exact `Ls`-uniform exponential moment decay for real continuous 3D-gauge-invariant `g ⊥ φ₀`. -/
theorem transferOp_uniform_moment_bound_real {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    {Ls : ℕ} (hLs : 1 ≤ Ls)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ τ : ℝ}
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀) (hτ_nn : 0 ≤ τ) (hτ_lt : τ < 1)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hφ₀_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A)
    (hgap : ∀ g : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∫ A, (φ₀ A : ℂ) * g A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls g A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * τ) ^ 2 * ∫ A, ‖g A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
    (g : C(MultiSlabTransfer.SliceConfig N Ls, ℝ))
    (hg_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      g (MultiSlabTransfer.sliceGaugeAct h A) = g A)
    (hg_orth : ∫ A, (φ₀ A : ℂ) * (g A : ℂ) ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
          ∫ A, (g A : ℂ) * ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A)
            ∂(MultiSlabTransfer.sliceHaarMeasure N Ls)‖ ≤
        C * Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) := by
  let X := MultiSlabTransfer.SliceConfig N Ls
  let F : X → ℝ := fun A => g A / φ₀ A
  have hF_cont : Continuous F := g.continuous.div hφ₀_cont fun A => (hφ₀_pos A).ne'
  have hne : (Set.univ : Set X).Nonempty := ⟨fun _ => 1, Set.mem_univ _⟩
  obtain ⟨A_max, _, hM⟩ := isCompact_univ.exists_isMaxOn hne hF_cont.abs.continuousOn
  set M_F : ℝ := |F A_max|
  have hMF_nn : 0 ≤ M_F := abs_nonneg _
  have hF_bdd : ∀ A : X, |F A| ≤ M_F := fun A => hM (Set.mem_univ A)
  let A_sup : Finset Link := (MultiSlabTransfer.sliceLinks Ls).image (MultiSlabTransfer.embedLink 0)
  refine ⟨(A_sup.card : ℝ) * M_F * M_F, fun n => ?_⟩
  let F₀ : GaugeConfig N → ℝ := fun U => F (MultiSlabTransfer.extractSlice (Ls := Ls) 0 U)
  let Fₙ : GaugeConfig N → ℝ :=
    fun U => F (MultiSlabTransfer.extractSlice (Ls := Ls) 0 (timeShiftConfig n U))
  let B_sup : Finset Link :=
    (MultiSlabTransfer.sliceLinks Ls).image (MultiSlabTransfer.embedLink (n : ℤ))
  have hF₀_loc : ∀ U V, (∀ l ∈ A_sup, U l = V l) → F₀ U = F₀ V := by
    intro U V hUV
    dsimp only [F₀]
    congr 1
    funext sl
    exact hUV _ (Finset.mem_image_of_mem _ sl.2)
  have hFₙ_loc : ∀ U V, (∀ l ∈ B_sup, U l = V l) → Fₙ U = Fₙ V := by
    intro U V hUV
    dsimp only [Fₙ]
    rw [MultiSlabTransfer.extractSlice_timeShiftConfig,
      MultiSlabTransfer.extractSlice_timeShiftConfig, zero_add]
    congr 1
    funext sl
    exact hUV _ (Finset.mem_image_of_mem _ sl.2)
  have hsep : ∀ l₁ ∈ A_sup, ∀ l₂ ∈ B_sup, (n : ℤ) ≤ l₂.site 0 - l₁.site 0 := by
    intro l₁ hl₁ l₂ hl₂
    rcases Finset.mem_image.mp hl₁ with ⟨sl₁, _, rfl⟩
    rcases Finset.mem_image.mp hl₂ with ⟨sl₂, _, rfl⟩
    simp only [MultiSlabTransfer.embedLink, MultiSlabTransfer.embedSite_zero]
    omega
  have hbound : ∀ k : ℕ,
      ‖boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β ⟨Ls, k + n + 1, hLs, by omega⟩
          (fun U => (F₀ U : ℂ)) (fun U => (Fₙ U : ℂ))‖ ≤
        (A_sup.card : ℝ) * M_F * M_F *
          Real.exp (-Real.log (1 / (18 * Real.tanh β)) * (n : ℝ)) := by
    intro k
    let Λk : SymmetricBox := ⟨Ls, k + n + 1, hLs, by omega⟩
    have hF₀_cont : Continuous (fun U : FiniteBoxConfig N Λk => F₀ (extendBoxConfig U)) :=
      hF_cont.comp (continuous_pi fun sl => LatticeOSTransfer.continuous_extendBoxConfig_apply _)
    have hFₙ_cont : Continuous (fun U : FiniteBoxConfig N Λk => Fₙ (extendBoxConfig U)) := by
      have heq : (fun U : FiniteBoxConfig N Λk => Fₙ (extendBoxConfig U)) =
          fun U => F (MultiSlabTransfer.extractSlice (Ls := Ls) (n : ℤ) (extendBoxConfig U)) := by
        funext U
        simp only [Fₙ, MultiSlabTransfer.extractSlice_timeShiftConfig, zero_add]
      rw [heq]
      exact hF_cont.comp
        (continuous_pi fun sl => LatticeOSTransfer.continuous_extendBoxConfig_apply _)
    exact DobrushinUniqueness.dobrushin_exponential_clustering_4D hN hβ hβ_dob Λk
      A_sup B_sup F₀ Fₙ n hF₀_loc hFₙ_loc hF₀_cont hFₙ_cont hsep M_F M_F hMF_nn hMF_nn
      (fun U => hF_bdd _) (fun U => hF_bdd _)
  have hlim := (tendsto_boxWilsonCovariance_slice (by omega) hβ.le hLs
    hφ₀_cont hφ₀_pos hφ₀_norm hlam₀_pos hτ_nn hτ_lt hφ₀_eig hφ₀_gauge hgap g hg_gauge hg_orth n).norm
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hbound)

/-- Exact `Ls`-uniform strong-coupling spectral gap for real 3D-gauge-invariant `g ⊥ φ₀`. -/
theorem transferOp_uniform_spectral_gap_real {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    {Ls : ℕ} (hLs : 1 ≤ Ls)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ τ : ℝ}
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀) (hτ_nn : 0 ≤ τ) (hτ_lt : τ < 1)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hφ₀_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A)
    (hgap : ∀ g : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∫ A, (φ₀ A : ℂ) * g A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls g A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * τ) ^ 2 * ∫ A, ‖g A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
    (g : C(MultiSlabTransfer.SliceConfig N Ls, ℝ))
    (hg_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      g (MultiSlabTransfer.sliceGaugeAct h A) = g A)
    (hg_orth : ∫ A, (φ₀ A : ℂ) * (g A : ℂ) ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
      (lam₀ * Real.exp (-Real.log (1 / (18 * Real.tanh β)))) ^ 2 *
        ∫ A, ‖(g A : ℂ)‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  let X := MultiSlabTransfer.SliceConfig N Ls
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let w1 : X → ℝ := fun _ => 1
  let m : ℝ := Real.log (1 / (18 * Real.tanh β))
  let γ : ℝ := lam₀ * Real.exp (-m)
  have hγ_pos : 0 < γ := mul_pos hlam₀_pos (Real.exp_pos _)
  -- Standard `L²(μ)` inner product on `WeightedCont X (fun _ => 1)`
  let core := TransferSpectralGap.weightedInnerCore (X := X) (w := w1) μ
    continuous_const (fun _ => zero_lt_one)
  let : NormedAddCommGroup (TransferSpectralGap.WeightedCont X w1) :=
    InnerProductSpace.Core.toNormedAddCommGroup (cd := core)
  let : InnerProductSpace ℂ (TransferSpectralGap.WeightedCont X w1) :=
    InnerProductSpace.ofCore core.toCore
  have hinner_eq : ∀ u v : TransferSpectralGap.WeightedCont X w1,
      inner ℂ u v = ∫ A, star (u.toContinuousMap A) * v.toContinuousMap A * (1 : ℂ) ∂μ :=
    fun _ _ => rfl
  have hnorm_sq : ∀ u : TransferSpectralGap.WeightedCont X w1,
      ‖u‖ ^ 2 = ∫ A, ‖u.toContinuousMap A‖ ^ 2 ∂μ := by
    intro u
    have h1 : (inner ℂ u u).re = ‖u‖ ^ 2 := by
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) u)
    rw [← h1, hinner_eq u u]
    have hpt : (fun A => star (u.toContinuousMap A) * u.toContinuousMap A * (1 : ℂ)) =
        fun A => ((‖u.toContinuousMap A‖ ^ 2 : ℝ) : ℂ) := by
      funext A
      rw [mul_one, Complex.star_def, Complex.conj_mul']
      simp
    have hofR : ∫ A, ((‖u.toContinuousMap A‖ ^ 2 : ℝ) : ℂ) ∂μ =
        ((∫ A, ‖u.toContinuousMap A‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
    rw [hpt, hofR, Complex.ofReal_re]
  -- Rescaled symmetric operator `S = γ⁻¹ • T`
  let S : TransferSpectralGap.WeightedCont X w1 →ₗ[ℂ] TransferSpectralGap.WeightedCont X w1 :=
    { toFun := fun u =>
        ⟨⟨fun A => ((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls u.toContinuousMap A,
          continuous_const.mul
            (MultiSlabTransfer.continuous_transferOp N β Ls u.toContinuousMap.continuous)⟩⟩
      map_add' := fun u v => by
        apply TransferSpectralGap.WeightedCont.ext; ext A
        change ((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls
            (fun B => u.toContinuousMap B + v.toContinuousMap B) A =
          ((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls u.toContinuousMap A +
          ((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls v.toContinuousMap A
        rw [transferOp_add N β Ls u.toContinuousMap.continuous v.toContinuousMap.continuous A]
        ring
      map_smul' := fun c u => by
        apply TransferSpectralGap.WeightedCont.ext; ext A
        change ((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls
            (fun B => c * u.toContinuousMap B) A =
          c * (((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls u.toContinuousMap A)
        rw [transferOp_const_mul]
        ring }
  have hS_symm : ∀ u v : TransferSpectralGap.WeightedCont X w1,
      inner ℂ u (S v) = inner ℂ (S u) v := by
    intro u v
    rw [hinner_eq, hinner_eq]
    have hL : ∫ A, star (u.toContinuousMap A) * (S v).toContinuousMap A * (1 : ℂ) ∂μ =
        ((γ⁻¹ : ℝ) : ℂ) *
          ∫ A, star (u.toContinuousMap A) *
            MultiSlabTransfer.transferOp N β Ls v.toContinuousMap A ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
      change star (u.toContinuousMap A) *
          (((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls v.toContinuousMap A) * 1 = _
      ring
    have hR : ∫ A, star ((S u).toContinuousMap A) * v.toContinuousMap A * (1 : ℂ) ∂μ =
        ((γ⁻¹ : ℝ) : ℂ) *
          ∫ A, star (MultiSlabTransfer.transferOp N β Ls u.toContinuousMap A) *
            v.toContinuousMap A ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
      change star (((γ⁻¹ : ℝ) : ℂ) * MultiSlabTransfer.transferOp N β Ls u.toContinuousMap A) *
          v.toContinuousMap A * 1 = _
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hL, hR, MultiSlabTransfer.transferOp_selfAdjoint N β Ls u.toContinuousMap v.toContinuousMap]
  let v₀ : TransferSpectralGap.WeightedCont X w1 :=
    ⟨⟨fun A => (g A : ℂ), Complex.continuous_ofReal.comp g.continuous⟩⟩
  have hSpow : ∀ (n : ℕ) (A : X),
      ((S ^ n) v₀).toContinuousMap A =
        (((γ⁻¹) ^ n : ℝ) : ℂ) *
          ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A) := by
    intro n
    induction n with
    | zero =>
      intro A; simp [v₀]
    | succ n ih =>
      intro A
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply']
      change ((γ⁻¹ : ℝ) : ℂ) *
          MultiSlabTransfer.transferOp N β Ls ((S ^ n) v₀).toContinuousMap A = _
      have hfun : (⇑((S ^ n) v₀).toContinuousMap) =
          fun B => (((γ⁻¹) ^ n : ℝ) : ℂ) *
            ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun C => (g C : ℂ)) B) := funext ih
      rw [hfun, transferOp_const_mul]
      push_cast
      rw [pow_succ']
      ring
  -- Uniform moment bound on `S^n v₀` from Dobrushin clustering + `Lt → ∞`
  obtain ⟨C, hC⟩ := transferOp_uniform_moment_bound_real hN hβ hβ_dob hLs
    hφ₀_cont hφ₀_pos hφ₀_norm hlam₀_pos hτ_nn hτ_lt hφ₀_eig hφ₀_gauge hgap g hg_gauge hg_orth
  have hmoments : ∃ C : ℝ, ∀ n : ℕ, ‖inner ℂ v₀ ((S ^ n) v₀)‖ ≤ C := by
    refine ⟨C, fun n => ?_⟩
    rw [hinner_eq]
    have hrew : ∫ A, star (v₀.toContinuousMap A) * ((S ^ n) v₀).toContinuousMap A * (1 : ℂ) ∂μ =
        (((Real.exp (-m)) ^ n : ℝ)⁻¹ : ℂ) *
          (((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
            ∫ A, (g A : ℂ) *
              ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A) ∂μ) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
      dsimp only
      rw [hSpow n A]
      change star (g A : ℂ) *
          ((((γ⁻¹) ^ n : ℝ) : ℂ) *
            ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A)) * 1 = _
      rw [Complex.star_def, Complex.conj_ofReal]
      have hγpow : (γ⁻¹) ^ n = ((Real.exp (-m)) ^ n)⁻¹ * (lam₀ ^ n)⁻¹ := by
        dsimp only [γ]
        rw [mul_inv, mul_pow, inv_pow, inv_pow]
        ring
      rw [hγpow]
      push_cast
      ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos (Real.exp_pos _) n)]
    have hexp_eq : Real.exp (-m * (n : ℝ)) = (Real.exp (-m)) ^ n := by
      rw [mul_comm, Real.exp_nat_mul]
    have hCn := hC n
    dsimp only [m] at hexp_eq ⊢
    rw [hexp_eq] at hCn
    calc ((Real.exp (-m)) ^ n)⁻¹ *
          ‖((lam₀ ^ n : ℝ)⁻¹ : ℂ) *
            ∫ A, (g A : ℂ) *
              ((MultiSlabTransfer.transferOp N β Ls)^[n] (fun B => (g B : ℂ)) A) ∂μ‖
        ≤ ((Real.exp (-m)) ^ n)⁻¹ * (C * (Real.exp (-m)) ^ n) :=
          mul_le_mul_of_nonneg_left hCn (inv_nonneg.mpr (pow_nonneg (Real.exp_pos _).le n))
      _ = C := by
          field_simp [(pow_pos (Real.exp_pos (-m)) n).ne']
  -- Apply `OSTransferMatrix.norm_le_of_bounded_moments` to kill `C` completely
  have hcontr : ‖S v₀‖ ≤ ‖v₀‖ :=
    OSTransferMatrix.norm_le_of_bounded_moments S hS_symm v₀ hmoments
  have hsq : ‖S v₀‖ ^ 2 ≤ ‖v₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcontr 2
  rw [hnorm_sq (S v₀), hnorm_sq v₀] at hsq
  change ∫ A, ‖(S v₀).toContinuousMap A‖ ^ 2 ∂μ ≤ ∫ A, ‖(g A : ℂ)‖ ^ 2 ∂μ at hsq
  have hSv₀_eq : ∫ A, ‖(S v₀).toContinuousMap A‖ ^ 2 ∂μ =
      (γ⁻¹) ^ 2 * ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    change ‖((γ⁻¹ : ℝ) : ℂ) *
        MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ_pos)]
    ring
  rw [hSv₀_eq] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)
  have hcancel : γ ^ 2 * ((γ⁻¹) ^ 2 *
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ) =
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ := by
    have h1 : γ ^ 2 * (γ⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hγ_pos.ne', one_pow]
    calc γ ^ 2 * ((γ⁻¹) ^ 2 *
          ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ)
        = (γ ^ 2 * (γ⁻¹) ^ 2) *
            ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ := by ring
      _ = 1 * ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ := by
            rw [h1]
      _ = ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ := one_mul _
  change ∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (g B : ℂ)) A‖ ^ 2 ∂μ ≤
    γ ^ 2 * ∫ A, ‖(g A : ℂ)‖ ^ 2 ∂μ
  linarith

/-- Exact `Ls`-uniform strong-coupling spectral gap for complex continuous 3D-gauge-invariant
    observables `f : C(SliceConfig N Ls, ℂ)` orthogonal to `φ₀`. -/
theorem transferOp_uniform_spectral_gap_complex {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 < β) (hβ_dob : 18 * Real.tanh β < 1)
    {Ls : ℕ} (hLs : 1 ≤ Ls)
    {φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ τ : ℝ}
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A)
    (hφ₀_norm : ∫ A, (φ₀ A) ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 1)
    (hlam₀_pos : 0 < lam₀) (hτ_nn : 0 ≤ τ) (hτ_lt : τ < 1)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hφ₀_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      φ₀ (MultiSlabTransfer.sliceGaugeAct h A) = φ₀ A)
    (hgap : ∀ g : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∫ A, (φ₀ A : ℂ) * g A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls g A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * τ) ^ 2 * ∫ A, ‖g A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls))
    (f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ))
    (hf_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      f (MultiSlabTransfer.sliceGaugeAct h A) = f A)
    (hf_orth : ∫ A, (φ₀ A : ℂ) * f A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) :
    ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2
        ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
      (lam₀ * Real.exp (-Real.log (1 / (18 * Real.tanh β)))) ^ 2 *
        ∫ A, ‖f A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let f_re : C(MultiSlabTransfer.SliceConfig N Ls, ℝ) :=
    ⟨fun A => (f A).re, Complex.continuous_re.comp f.continuous⟩
  let f_im : C(MultiSlabTransfer.SliceConfig N Ls, ℝ) :=
    ⟨fun A => (f A).im, Complex.continuous_im.comp f.continuous⟩
  have hre_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      f_re (MultiSlabTransfer.sliceGaugeAct h A) = f_re A := fun h A => by
    dsimp only [f_re, ContinuousMap.coe_mk]; rw [hf_gauge h A]
  have him_gauge : ∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
      f_im (MultiSlabTransfer.sliceGaugeAct h A) = f_im A := fun h A => by
    dsimp only [f_im, ContinuousMap.coe_mk]; rw [hf_gauge h A]
  -- Split orthogonality into real and imaginary parts
  have horth_split :
      ((∫ A, φ₀ A * f_re A ∂μ : ℝ) : ℂ) + Complex.I * ((∫ A, φ₀ A * f_im A ∂μ : ℝ) : ℂ) = 0 := by
    have hpt : (fun A => (φ₀ A : ℂ) * f A) =
        fun A => ((φ₀ A * f_re A : ℝ) : ℂ) + Complex.I * ((φ₀ A * f_im A : ℝ) : ℂ) := by
      funext A
      apply Complex.ext <;> simp [f_re, f_im]
    have hi1 : Integrable (fun A => ((φ₀ A * f_re A : ℝ) : ℂ)) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        (Complex.continuous_ofReal.comp (hφ₀_cont.mul f_re.continuous))
    have hi2 : Integrable (fun A => Complex.I * ((φ₀ A * f_im A : ℝ) : ℂ)) μ :=
      MultiSlabTransfer.integrable_continuous_compact μ
        (continuous_const.mul (Complex.continuous_ofReal.comp (hφ₀_cont.mul f_im.continuous)))
    have hr1 : ∫ A, ((φ₀ A * f_re A : ℝ) : ℂ) ∂μ = ((∫ A, φ₀ A * f_re A ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    have hr2 : ∫ A, ((φ₀ A * f_im A : ℝ) : ℂ) ∂μ = ((∫ A, φ₀ A * f_im A ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hpt, integral_add hi1 hi2, integral_const_mul, hr1, hr2] at hf_orth
    exact hf_orth
  have hre_orth : ∫ A, (φ₀ A : ℂ) * (f_re A : ℂ) ∂μ = 0 := by
    have h0 : ∫ A, φ₀ A * f_re A ∂μ = 0 := by
      have := congrArg Complex.re horth_split
      simpa using this
    have hpt : (fun A => (φ₀ A : ℂ) * (f_re A : ℂ)) = fun A => ((φ₀ A * f_re A : ℝ) : ℂ) := by
      funext A; push_cast; rfl
    have hofR : ∫ A, ((φ₀ A * f_re A : ℝ) : ℂ) ∂μ = ((∫ A, φ₀ A * f_re A ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hpt, hofR, h0, Complex.ofReal_zero]
  have him_orth : ∫ A, (φ₀ A : ℂ) * (f_im A : ℂ) ∂μ = 0 := by
    have h0 : ∫ A, φ₀ A * f_im A ∂μ = 0 := by
      have := congrArg Complex.im horth_split
      simpa using this
    have hpt : (fun A => (φ₀ A : ℂ) * (f_im A : ℂ)) = fun A => ((φ₀ A * f_im A : ℝ) : ℂ) := by
      funext A; push_cast; rfl
    have hofR : ∫ A, ((φ₀ A * f_im A : ℝ) : ℂ) ∂μ = ((∫ A, φ₀ A * f_im A ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hpt, hofR, h0, Complex.ofReal_zero]
  have hbre := transferOp_uniform_spectral_gap_real hN hβ hβ_dob hLs
    hφ₀_cont hφ₀_pos hφ₀_norm hlam₀_pos hτ_nn hτ_lt hφ₀_eig hφ₀_gauge hgap f_re hre_gauge hre_orth
  have hbim := transferOp_uniform_spectral_gap_real hN hβ hβ_dob hLs
    hφ₀_cont hφ₀_pos hφ₀_norm hlam₀_pos hτ_nn hτ_lt hφ₀_eig hφ₀_gauge hgap f_im him_gauge him_orth
  have hLHS : ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ =
      (∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (f_re B : ℂ)) A‖ ^ 2 ∂μ) +
      (∫ A, ‖MultiSlabTransfer.transferOp N β Ls (fun B => (f_im B : ℂ)) A‖ ^ 2 ∂μ) := by
    have hpt : (fun A => ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2) =
        fun A => ‖MultiSlabTransfer.transferOp N β Ls (fun B => (f_re B : ℂ)) A‖ ^ 2 +
          ‖MultiSlabTransfer.transferOp N β Ls (fun B => (f_im B : ℂ)) A‖ ^ 2 := by
      funext A
      exact norm_sq_transferOp_split N β Ls f.continuous A
    rw [hpt]
    exact integral_add
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((MultiSlabTransfer.continuous_transferOp N β Ls
          (Complex.continuous_ofReal.comp f_re.continuous)).norm.pow 2))
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((MultiSlabTransfer.continuous_transferOp N β Ls
          (Complex.continuous_ofReal.comp f_im.continuous)).norm.pow 2))
  have hRHS : ∫ A, ‖f A‖ ^ 2 ∂μ =
      (∫ A, ‖(f_re A : ℂ)‖ ^ 2 ∂μ) + (∫ A, ‖(f_im A : ℂ)‖ ^ 2 ∂μ) := by
    have hpt : (fun A => ‖f A‖ ^ 2) = fun A => ‖(f_re A : ℂ)‖ ^ 2 + ‖(f_im A : ℂ)‖ ^ 2 := by
      funext A
      rw [complex_norm_sq_eq_re_sq_add_im_sq]
      simp [f_re, f_im]
    rw [hpt]
    exact integral_add
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((Complex.continuous_ofReal.comp f_re.continuous).norm.pow 2))
      (MultiSlabTransfer.integrable_continuous_compact μ
        ((Complex.continuous_ofReal.comp f_im.continuous).norm.pow 2))
  change ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ ≤ _
  rw [hLHS, hRHS]
  linarith

/-- Any two continuous strictly positive real eigenpairs of `MultiSlabTransfer.transferOp`
    share the exact same eigenvalue and proportional eigenfunctions. -/
lemma positive_eigenpair_unique (N : ℕ) (β : ℝ) (Ls : ℕ)
    {φ₀ φ₁ : MultiSlabTransfer.SliceConfig N Ls → ℝ} {lam₀ lam₁ : ℝ}
    (hφ₀_cont : Continuous φ₀) (hφ₀_pos : ∀ A, 0 < φ₀ A) (hlam₀_pos : 0 < lam₀)
    (hφ₀_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
      fun A => (lam₀ : ℂ) * (φ₀ A : ℂ))
    (hφ₁_cont : Continuous φ₁) (hφ₁_pos : ∀ A, 0 < φ₁ A)
    (hφ₁_eig : MultiSlabTransfer.transferOp N β Ls (fun B => (φ₁ B : ℂ)) =
      fun A => (lam₁ : ℂ) * (φ₁ A : ℂ)) :
    lam₁ = lam₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ A, φ₁ A = c * φ₀ A := by
  let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
  let X := MultiSlabTransfer.SliceConfig N Ls
  have hsym := MultiSlabTransfer.integral_mul_transferOp N β Ls
    (u := fun A => (φ₀ A : ℂ)) (v := fun A => (φ₁ A : ℂ))
    (Complex.continuous_ofReal.comp hφ₀_cont) (Complex.continuous_ofReal.comp hφ₁_cont)
  rw [hφ₀_eig, hφ₁_eig] at hsym
  have hL : ∫ A, (φ₀ A : ℂ) * ((lam₁ : ℂ) * (φ₁ A : ℂ)) ∂μ =
      (lam₁ : ℂ) * ((∫ A, φ₀ A * φ₁ A ∂μ : ℝ) : ℂ) := by
    have hpt : (fun A => (φ₀ A : ℂ) * ((lam₁ : ℂ) * (φ₁ A : ℂ))) =
        fun A => (lam₁ : ℂ) * ((φ₀ A * φ₁ A : ℝ) : ℂ) := by funext A; push_cast; ring
    have hofR : ∫ A, ((φ₀ A * φ₁ A : ℝ) : ℂ) ∂μ = ((∫ A, φ₀ A * φ₁ A ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hpt, integral_const_mul, hofR]
  have hR : ∫ B, ((lam₀ : ℂ) * (φ₀ B : ℂ)) * (φ₁ B : ℂ) ∂μ =
      (lam₀ : ℂ) * ((∫ B, φ₀ B * φ₁ B ∂μ : ℝ) : ℂ) := by
    have hpt : (fun B => ((lam₀ : ℂ) * (φ₀ B : ℂ)) * (φ₁ B : ℂ)) =
        fun B => (lam₀ : ℂ) * ((φ₀ B * φ₁ B : ℝ) : ℂ) := by funext B; push_cast; ring
    have hofR : ∫ B, ((φ₀ B * φ₁ B : ℝ) : ℂ) ∂μ = ((∫ B, φ₀ B * φ₁ B ∂μ : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hpt, integral_const_mul, hofR]
  rw [hL, hR] at hsym
  have hre : lam₁ * (∫ A, φ₀ A * φ₁ A ∂μ) = lam₀ * (∫ A, φ₀ A * φ₁ A ∂μ) := by
    have := congrArg Complex.re hsym
    simpa using this
  have hint_pos : 0 < ∫ A, φ₀ A * φ₁ A ∂μ := by
    have hne : (Set.univ : Set X).Nonempty := ⟨fun _ => 1, Set.mem_univ _⟩
    obtain ⟨A₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne (hφ₀_cont.mul hφ₁_cont).continuousOn
    have hpos₀ : 0 < φ₀ A₀ * φ₁ A₀ := mul_pos (hφ₀_pos A₀) (hφ₁_pos A₀)
    have hmon : ∫ _A : X, φ₀ A₀ * φ₁ A₀ ∂μ ≤ ∫ A : X, φ₀ A * φ₁ A ∂μ :=
      integral_mono (integrable_const _)
        (MultiSlabTransfer.integrable_continuous_compact μ (hφ₀_cont.mul hφ₁_cont))
        (fun A => hmin (Set.mem_univ A))
    have hconst : ∫ _A : X, φ₀ A₀ * φ₁ A₀ ∂μ = φ₀ A₀ * φ₁ A₀ := by
      dsimp only [μ]
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    linarith
  have hlam : lam₁ = lam₀ := mul_right_cancel₀ hint_pos.ne' hre
  rw [hlam] at hφ₁_eig
  obtain ⟨c, hc⟩ := MultiSlabTransfer.transferOp_ground_state_unique_real N β Ls φ₀ lam₀
    hφ₀_cont hφ₀_pos hlam₀_pos hφ₀_eig φ₁ hφ₁_cont hφ₁_eig
  have hc_pos : 0 < c := by
    have h0 := hc (fun _ => 1)
    have h1 := hφ₁_pos (fun _ => 1)
    have h2 := hφ₀_pos (fun _ => 1)
    nlinarith
  exact ⟨hlam, c, hc_pos, hc⟩

/-! ## 6. Canonical Statement (`YM-W535`) & Master Proof -/

/-- **Gap `YM-W535` (`Stmt_UniformStrongCouplingTransferSpectralGap`)**:
    For every `N ≥ 2` and every `0 < β` in the 4D Dobrushin strong-coupling regime
    `18 * Real.tanh β < 1`, letting `m := Real.log (1 / (18 * Real.tanh β))`:
    1. `0 < m` (completely independent of spatial box size `Ls`), and
    2. For every spatial box size `Ls ≥ 1`:
       - There exists a continuous, strictly positive, unit-`L²`, 3D-gauge-invariant
         Perron–Frobenius ground state `(φ₀, lam₀)` (`0 < lam₀ ≤ 1`) of
         `MultiSlabTransfer.transferOp N β Ls` obeying the exact `Ls`-uniform strong-coupling
         spectral gap on all continuous 3D-gauge-invariant observables `f ⊥ φ₀`:
         `∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ ≤
            (lam₀ * Real.exp (-m)) ^ 2 * ∫ A, ‖f A‖ ^ 2 ∂μ`; and
       - The exact same `Ls`-uniform strong-coupling spectral gap holds for every continuous
         strictly positive eigenpair `(φ₀, lam₀)` (`0 < lam₀`) of `MultiSlabTransfer.transferOp N β Ls`. -/
def Stmt_UniformStrongCouplingTransferSpectralGap : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
    ∀ (β : ℝ), 0 < β → 18 * Real.tanh β < 1 →
      let m : ℝ := Real.log (1 / (18 * Real.tanh β))
      0 < m ∧
      ∀ (Ls : ℕ), 1 ≤ Ls →
        let μ := MultiSlabTransfer.sliceHaarMeasure N Ls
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
            (∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
              f (MultiSlabTransfer.sliceGaugeAct h A) = f A) →
            (∫ A, (φ₀ A : ℂ) * f A ∂μ = 0) →
            ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ ≤
              (lam₀ * Real.exp (-m)) ^ 2 * ∫ A, ‖f A‖ ^ 2 ∂μ)) ∧
        (∀ (φ₀ : MultiSlabTransfer.SliceConfig N Ls → ℝ) (lam₀ : ℝ),
          Continuous φ₀ → (∀ A, 0 < φ₀ A) → 0 < lam₀ →
          MultiSlabTransfer.transferOp N β Ls (fun B => (φ₀ B : ℂ)) =
            (fun A => (lam₀ : ℂ) * (φ₀ A : ℂ)) →
          ∀ f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
            (∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
              f (MultiSlabTransfer.sliceGaugeAct h A) = f A) →
            (∫ A, (φ₀ A : ℂ) * f A ∂μ = 0) →
            ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2 ∂μ ≤
              (lam₀ * Real.exp (-m)) ^ 2 * ∫ A, ‖f A‖ ^ 2 ∂μ)

/-- Master proof of **Gap `YM-W535`**. -/
theorem uniform_strong_coupling_transfer_spectral_gap :
    Stmt_UniformStrongCouplingTransferSpectralGap := by
  intro N hN β hβ hβ_dob
  have htanh_pos : 0 < Real.tanh β := DobrushinUniqueness.tanh_pos_of_pos hβ
  have h18t_pos : 0 < 18 * Real.tanh β := by linarith
  have hm_pos : 0 < Real.log (1 / (18 * Real.tanh β)) :=
    Real.log_pos (by rw [one_lt_div h18t_pos]; exact hβ_dob)
  refine ⟨hm_pos, fun Ls hLs => ?_⟩
  obtain ⟨⟨hτ_nn, hτ_lt⟩, _, φ₀, lam₀, hφ₀_cont, hφ₀_pos, hφ₀_norm, hlam₀_pos, hlam₀_le,
    hφ₀_eig, hφ₀_gauge, hgap_fv⟩ :=
    TransferSpectralGap.finite_volume_all_coupling_spectral_gap N hN β hβ.le Ls hLs
  have hmain : ∀ f : C(MultiSlabTransfer.SliceConfig N Ls, ℂ),
      (∀ (h : (Fin 3 → ℤ) → SUN N) (A : MultiSlabTransfer.SliceConfig N Ls),
        f (MultiSlabTransfer.sliceGaugeAct h A) = f A) →
      (∫ A, (φ₀ A : ℂ) * f A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0) →
      ∫ A, ‖MultiSlabTransfer.transferOp N β Ls f A‖ ^ 2
          ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) ≤
        (lam₀ * Real.exp (-Real.log (1 / (18 * Real.tanh β)))) ^ 2 *
          ∫ A, ‖f A‖ ^ 2 ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) :=
    fun f hf_gauge hf_orth =>
      transferOp_uniform_spectral_gap_complex hN hβ hβ_dob hLs
        hφ₀_cont hφ₀_pos hφ₀_norm hlam₀_pos hτ_nn hτ_lt hφ₀_eig hφ₀_gauge hgap_fv
        f hf_gauge hf_orth
  refine ⟨⟨φ₀, lam₀, hφ₀_cont, hφ₀_pos, hφ₀_norm, hlam₀_pos, hlam₀_le, hφ₀_eig, hφ₀_gauge,
    hmain⟩, ?_⟩
  intro φ₁ lam₁ hφ₁_cont hφ₁_pos _hlam₁_pos hφ₁_eig f hf_gauge hf_orth₁
  obtain ⟨hlam_eq, c, hc_pos, hφ_eq⟩ :=
    positive_eigenpair_unique N β Ls hφ₀_cont hφ₀_pos hlam₀_pos hφ₀_eig
      hφ₁_cont hφ₁_pos hφ₁_eig
  have hf_orth₀ : ∫ A, (φ₀ A : ℂ) * f A ∂(MultiSlabTransfer.sliceHaarMeasure N Ls) = 0 := by
    have hpt : (fun A => (φ₁ A : ℂ) * f A) = fun A => (c : ℂ) * ((φ₀ A : ℂ) * f A) := by
      funext A; rw [hφ_eq A]; push_cast; ring
    rw [hpt, integral_const_mul] at hf_orth₁
    rcases mul_eq_zero.mp hf_orth₁ with hc0 | h0
    · exact absurd hc0 (Complex.ofReal_ne_zero.mpr hc_pos.ne')
    · exact h0
  rw [hlam_eq]
  exact hmain f hf_gauge hf_orth₀

end YangMillsMassGap.Research.StrongCouplingTransferGap
