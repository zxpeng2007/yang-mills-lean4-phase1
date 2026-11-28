import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.SUNHaarPoincareTensor
import YangMillsMassGap.Research.ZegarlinskiDobrushinLSI
import YangMillsMassGap.Research.GeodesicWilsonComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Unconditional Sharp Single-Link `SU(N)` Haar Log-Sobolev Inequality (`YM-W809`)

This module proves the sharp dimensional Logarithmic Sobolev Inequality on the compact
simple Lie group `SU(N)` for ALL `N ≥ 2` with constant

  `λ_Lich(N) = N (N² - 1) / (4 (N² - 2))`

(matching the exact sharp value `3 / 4` on `SU(2)`) completely unconditionally — with zero
PDE regularity hypotheses, zero `IsWilsonHeatFlow` assumptions, and zero manifold charts.

## Proof Architecture (5 Stages)
1. **1D Calculus Minimum & Second-Derivative Tests**: elementary boundary first-derivative
   and interior second-derivative criteria on `ℝ`.
2. **Exact Finite-Dimensional Spectral Heat Flow on `PolyL2 N k`**: diagonalizing the
   symmetric negative Casimir Laplacian `PolyL2.negLapOp N k` yields an explicit finite-sum
   ambient smooth flow `polyHeatFlowAmb N k p t` solving `∂_t h = L h` and `∂_t (D_a h) = D_a (L h)`
   identically. A 1D Parabolic Minimum Principle on compact `[0, T] × SU(N)` yields uniform
   positivity `h_p(t, U) ≥ min h_p(0) > 0`, and spectral projection onto the zero eigenspace
   yields uniform convergence to the Haar mean and `sunEntropy N (h_p t) → 0`.
3. **Algebraic Dimensional Bakry–Émery Fisher-Dissipation Identity (`α = 3 / (2 (d + 2))`)**:
   applying Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) to the shifted Hessian
   `Hess_{ab} g + α (D_a g)(D_b g)` with `d = N² - 1` and `α = 3 / (2 (d + 2))` cancels the
   cross term `∫ h (L g) Γ(g)` identically and yields the sharp dimensional dissipation bound
   `∫ h Γ₂(log h) ≥ λ_Lich(N) ∫ h Γ(log h)`. Integrating along `polyHeatFlow` for `p² + ε²`
   and letting `ε → 0⁺` gives the sharp LSI on every `PolyDegLe N k`.
4. **`C¹`-Controlled Polynomial Approximate Identity `ψ_m`**: right convolution with
   `Φ_m(W) = ((3 N + Re Tr W) / (4 N))^m` produces exact degree-`≤ m` polynomials `p_m` that
   commute with every left-invariant Gell-Mann derivation `D_a`, never increase the Haar
   Dirichlet energy (`∫ Γ(f_m) ≤ ∫ Γ(f)` by Cauchy–Schwarz + Fubini + right-invariance),
   and converge uniformly to `f`, extending the sharp LSI to ALL `IsSUNC1 N f`.
5. **Unconditional 4D Finite-Box Corollaries**: invoking `ZegarlinskiDobrushinLSI` gives
   zero-loss product Haar LSI on every `SymmetricBox`, plus unconditional Holley–Stroock
   4D Wilson LSI, Poincaré spectral gap, and Herbst MGF/Chernoff concentration for all `β ≥ 0`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Topology Filter YangMillsMassGap

namespace YangMillsMassGap.Research.SUNSharpUnconditionalLSI

open ChatterjeeRecursion BakryEmerySUN SUNHaarPoincareTensor ZegarlinskiDobrushinLSI

/-- Sharp dimensional Lichnerowicz / Bakry–Émery LSI constant on `SU(N)`:
    `λ_Lich(N) = N (N² - 1) / (4 (N² - 2))`. -/
def sharpSUNLSIConst (N : ℕ) : ℝ :=
  (N : ℝ) * ((N : ℝ) ^ 2 - 1) / (4 * ((N : ℝ) ^ 2 - 2))

lemma sharpSUNLSIConst_two : sharpSUNLSIConst 2 = 3 / 4 := by
  unfold sharpSUNLSIConst
  norm_num

lemma sharpSUNLSIConst_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sharpSUNLSIConst N := by
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have h2 : (0 : ℝ) < (N : ℝ) ^ 2 - 2 := by nlinarith
  unfold sharpSUNLSIConst
  exact div_pos (mul_pos (by linarith) h1) (by linarith)

/-! ## Stage 1: 1D Calculus Minimum & Second-Derivative Tests -/

/-- If `φ` attains a minimum on `[0, T]` at `t₀ ∈ (0, T]` and has derivative `d` at `t₀`,
    then `d ≤ 0`. -/
lemma deriv_nonpos_of_isMinOn_Icc_right {φ : ℝ → ℝ} {t₀ T d : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ T)
    (hmin : IsMinOn φ (Set.Icc 0 T) t₀) (hd : HasDerivAt φ d t₀) :
    d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope d hpos
  set s : ℝ := max (t₀ / 2) (t₀ - δ / 2)
  have hs_pos : 0 < s := lt_of_lt_of_le (half_pos ht₀_pos) (le_max_left _ _)
  have hs_lt : s < t₀ := max_lt (by linarith) (by linarith)
  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs_pos.le, le_trans hs_lt.le ht₀_le⟩
  have hs_ne : s ≠ t₀ := ne_of_lt hs_lt
  have hs_dist : dist s t₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    have hge : t₀ - δ / 2 ≤ s := le_max_right _ _
    linarith
  have hclose := hball hs_ne hs_dist
  rw [Real.dist_eq] at hclose
  have hslope_pos : 0 < slope φ t₀ s := by
    linarith [(abs_lt.mp hclose).1]
  have hslope_nonpos : slope φ t₀ s ≤ 0 := by
    rw [slope_def_field]
    have hnum : 0 ≤ φ s - φ t₀ := sub_nonneg.mpr (hmin hs_mem)
    have hden : s - t₀ < 0 := sub_neg.mpr hs_lt
    exact div_nonpos_of_nonneg_of_nonpos hnum hden.le
  linarith

/-- If `φ : ℝ → ℝ` has a global minimum at `0`, is differentiable everywhere with derivative `φ'`,
    and `φ'` has derivative `d₂` at `0`, then `0 ≤ d₂`. -/
lemma second_deriv_nonneg_of_isMin {φ φ' : ℝ → ℝ} {d₂ : ℝ}
    (hφ : ∀ s : ℝ, HasDerivAt φ (φ' s) s) (hφ' : HasDerivAt φ' d₂ 0)
    (hmin : ∀ s : ℝ, φ 0 ≤ φ s) :
    0 ≤ d₂ := by
  have hlocal : IsLocalMin φ 0 := Filter.Eventually.of_forall hmin
  have hφ'0 : φ' 0 = 0 := hlocal.hasDerivAt_eq_zero (hφ 0)
  by_contra hneg
  push Not at hneg
  have hslope := hasDerivAt_iff_tendsto_slope.mp hφ'
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (-d₂) (neg_pos.mpr hneg)
  have hneg_on : ∀ s : ℝ, 0 < s → s < δ → φ' s < 0 := by
    intro s hs_pos hs_lt
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs_dist : dist s 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hs_pos] using hs_lt
    have hclose := hball hs_ne hs_dist
    rw [Real.dist_eq] at hclose
    have hsl_neg : slope φ' 0 s < 0 := by
      linarith [(abs_lt.mp hclose).2]
    rw [slope_def_field, hφ'0, sub_zero, sub_zero] at hsl_neg
    have hmul := mul_neg_of_neg_of_pos hsl_neg hs_pos
    rwa [div_mul_cancel₀ _ hs_pos.ne'] at hmul
  have hhalf_pos : 0 < δ / 2 := half_pos hδ_pos
  have hcont : ContinuousOn φ (Set.Icc 0 (δ / 2)) :=
    (continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt).continuousOn
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hhalf_pos hcont
    (fun x _ => hφ x)
  have hc_neg : φ' c < 0 := hneg_on c hc_mem.1 (by linarith [hc_mem.2])
  have hslope_nn : 0 ≤ (φ (δ / 2) - φ 0) / (δ / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr (hmin (δ / 2))) (by linarith)
  linarith

/-- Finite sums of real-valued functions tending to `0` tend to `0`. -/
lemma tendsto_finset_sum_zero {ι α : Type*} [DecidableEq ι] {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds 0) := by
  induction s using Finset.induction_on with
  | empty =>
      simp [tendsto_const_nhds]
  | @insert a t ha ih =>
      have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hfun]
      have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simpa using h1.add h2

/-! ## Stage 2: Exact Finite-Dimensional Spectral Heat Flow on `PolyL2 N k` -/

/-- Dimension of the finite-dimensional Haar `L²` polynomial space `PolyL2 N k`. -/
abbrev polyL2Dim (N k : ℕ) : ℕ := Module.finrank ℝ (PolyL2 N k)

/-- Orthonormal eigenbasis of the symmetric negative Casimir Laplacian `PolyL2.negLapOp N k`. -/
def polyL2Eigenbasis (N k : ℕ) : OrthonormalBasis (Fin (polyL2Dim N k)) ℝ (PolyL2 N k) :=
  (PolyL2.negLapOp_isSymmetric N k).eigenvectorBasis rfl

/-- Corresponding real eigenvalues of `PolyL2.negLapOp N k`. -/
def polyL2Eigenval (N k : ℕ) : Fin (polyL2Dim N k) → ℝ :=
  (PolyL2.negLapOp_isSymmetric N k).eigenvalues rfl

lemma polyL2Eigenbasis_apply (N k : ℕ) (i : Fin (polyL2Dim N k)) :
    PolyL2.negLapOp N k (polyL2Eigenbasis N k i) =
      polyL2Eigenval N k i • polyL2Eigenbasis N k i :=
  (PolyL2.negLapOp_isSymmetric N k).apply_eigenvectorBasis rfl i

/-- Evaluation of `x : PolyL2 N k` at a fixed group element `U : SUN N` as an `ℝ`-linear map. -/
def polyL2EvalAt (N k : ℕ) (U : SUN N) : PolyL2 N k →ₗ[ℝ] ℝ where
  toFun x := x.toSub.1 U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma polyL2EvalAt_apply {N k : ℕ} (U : SUN N) (x : PolyL2 N k) :
    polyL2EvalAt N k U x = x.toSub.1 U := rfl

/-- Explicit finite-dimensional spectral heat flow on the ambient matrix space `M_N(ℂ)`
    for any degree-`≤ k` polynomial `p : PolyDegLe N k`. -/
def polyHeatFlowAmb (N k : ℕ) (p : PolyDegLe N k) (t : ℝ) (M : Fin N → Fin N → ℂ) : ℝ :=
  ∑ i : Fin (polyL2Dim N k),
    Real.exp (-(polyL2Eigenval N k i) * t) *
      ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
      evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)) M

/-- Restriction of the exact spectral heat flow to `SUN N`. -/
def polyHeatFlow (N k : ℕ) (p : PolyDegLe N k) (t : ℝ) (U : SUN N) : ℝ :=
  polyHeatFlowAmb N k p t U.1

lemma contDiff_polyHeatFlowAmb (N k : ℕ) (p : PolyDegLe N k) (t : ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (polyHeatFlowAmb N k p t) := by
  unfold polyHeatFlowAmb
  refine ContDiff.sum fun i _ => ?_
  exact contDiff_const.mul (contDiff_evalPoly r _)

lemma continuous_polyHeatFlow_prod (N k : ℕ) (p : PolyDegLe N k) :
    Continuous (fun q : ℝ × SUN N => polyHeatFlow N k p q.1 q.2) := by
  unfold polyHeatFlow polyHeatFlowAmb
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous (fun q : ℝ × SUN N =>
      Real.exp (-(polyL2Eigenval N k i) * q.1) *
        ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_const
  have h2 : Continuous (fun q : ℝ × SUN N =>
      evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)) q.2.1) :=
    (continuous_comp_sun (contDiff_evalPoly 0 _).continuous).comp continuous_snd
  exact h1.mul h2

/-- Initial condition: `polyHeatFlow N k p 0 U = evalPoly p U.1`. -/
lemma polyHeatFlow_zero (N k : ℕ) (p : PolyDegLe N k) (U : SUN N) :
    polyHeatFlow N k p 0 U = evalPoly p U.1 := by
  let b := polyL2Eigenbasis N k
  unfold polyHeatFlow polyHeatFlowAmb
  have hsum :
      ∑ i : Fin (polyL2Dim N k),
        Real.exp (-(polyL2Eigenval N k i) * 0) *
          (b.repr (PolyL2.ofPoly p) i) * evalPoly (PolyL2.rep (b i)) U.1 =
      polyL2EvalAt N k U (∑ i : Fin (polyL2Dim N k), inner ℝ (b i) (PolyL2.ofPoly p) • b i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, polyL2EvalAt_apply, PolyL2.rep_spec (b i) U,
      OrthonormalBasis.repr_apply_apply]
    simp
  change ∑ i : Fin (polyL2Dim N k),
      Real.exp (-(polyL2Eigenval N k i) * 0) *
        (b.repr (PolyL2.ofPoly p) i) * evalPoly (PolyL2.rep (b i)) U.1 = _
  rw [hsum, b.sum_repr' (PolyL2.ofPoly p), polyL2EvalAt_apply, PolyL2.ofPoly_val]

/-- Every eigenfunction `evalPoly (PolyL2.rep (b i))` satisfies
    `L (b_i) = -μ_i b_i` pointwise on `SU(N)`. -/
lemma laplacianSUN_eigenvector (N k : ℕ) (i : Fin (polyL2Dim N k)) (U : SUN N) :
    laplacianSUN N (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) U =
      -(polyL2Eigenval N k i) * evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)) U.1 := by
  have heig := polyL2Eigenbasis_apply N k i
  have hval := PolyL2.negLapOp_apply_val (polyL2Eigenbasis N k i)
    (PolyL2.rep (polyL2Eigenbasis N k i)) (PolyL2.rep_spec (polyL2Eigenbasis N k i)) U
  rw [heig, PolyL2.smul_val, PolyL2.rep_spec (polyL2Eigenbasis N k i) U] at hval
  linarith

/-- Spatial derivatives of eigenfunctions satisfy `D_a (L b_i) = -μ_i D_a b_i` on `SU(N)`. -/
lemma leftDerivSUN_laplacian_eigenvector (N k : ℕ) (a : GellMannIndex N)
    (i : Fin (polyL2Dim N k)) (U : SUN N) :
    leftDerivSUN N a (laplacianAmbient N (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)))) U.1 =
      -(polyL2Eigenval N k i) *
        leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) U.1 := by
  let pi := PolyL2.rep (polyL2Eigenbasis N k i)
  have hF : ContDiff ℝ 1 (laplacianAmbient N (evalPoly pi)) :=
    contDiff_laplacianAmbient (contDiff_evalPoly 3 pi) (by norm_num)
  have hG : ContDiff ℝ 1 (fun M => -(polyL2Eigenval N k i) * evalPoly pi M) :=
    contDiff_const.mul (contDiff_evalPoly 1 pi)
  have heq : ∀ V : SUN N, laplacianAmbient N (evalPoly pi) V.1 =
      -(polyL2Eigenval N k i) * evalPoly pi V.1 :=
    fun V => laplacianSUN_eigenvector N k i V
  have hD := leftDerivMat_eq_of_eq_on_SUN (gellMann N a) (gellMann_isInsuN N a) hF hG heq U
  change leftDerivMat (gellMann N a) (laplacianAmbient N (evalPoly pi)) U.1 = _
  rw [hD, leftDerivMat_const_mul (gellMann N a) (-(polyL2Eigenval N k i)) (contDiff_evalPoly 1 pi) U.1]
  rfl

/-- Exact spatial derivative expansion of `polyHeatFlowAmb`. -/
lemma leftDerivSUN_polyHeatFlowAmb (N k : ℕ) (p : PolyDegLe N k) (a : GellMannIndex N)
    (t : ℝ) (M : Fin N → Fin N → ℂ) :
    leftDerivSUN N a (polyHeatFlowAmb N k p t) M =
      ∑ i : Fin (polyL2Dim N k),
        Real.exp (-(polyL2Eigenval N k i) * t) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) M := by
  change leftDerivMat (gellMann N a)
    (fun W => ∑ i : Fin (polyL2Dim N k),
      Real.exp (-(polyL2Eigenval N k i) * t) *
        ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
        evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)) W) M = _
  rw [leftDerivMat_sum Finset.univ (gellMann N a)
    (fun i W => Real.exp (-(polyL2Eigenval N k i) * t) *
      ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
      evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)) W)
    (fun i _ => contDiff_const.mul (contDiff_evalPoly 1 _)) M]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact leftDerivMat_const_mul (gellMann N a) _ (contDiff_evalPoly 1 _) M

/-- Exact Casimir Laplacian expansion of `polyHeatFlowAmb`. -/
lemma laplacianAmbient_polyHeatFlowAmb (N k : ℕ) (p : PolyDegLe N k)
    (t : ℝ) (M : Fin N → Fin N → ℂ) :
    laplacianAmbient N (polyHeatFlowAmb N k p t) M =
      ∑ i : Fin (polyL2Dim N k),
        Real.exp (-(polyL2Eigenval N k i) * t) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          laplacianAmbient N (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) M := by
  unfold laplacianAmbient
  have hstep : ∀ a : GellMannIndex N,
      leftDerivSUN N a (leftDerivSUN N a (polyHeatFlowAmb N k p t)) M =
        ∑ i : Fin (polyL2Dim N k),
          Real.exp (-(polyL2Eigenval N k i) * t) *
            ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
            leftDerivSUN N a (leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)))) M := by
    intro a
    have hfun : leftDerivSUN N a (polyHeatFlowAmb N k p t) =
        fun W => ∑ i : Fin (polyL2Dim N k),
          Real.exp (-(polyL2Eigenval N k i) * t) *
            ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
            leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) W :=
      funext fun W => leftDerivSUN_polyHeatFlowAmb N k p a t W
    rw [hfun]
    change leftDerivMat (gellMann N a)
      (fun W => ∑ i : Fin (polyL2Dim N k),
        Real.exp (-(polyL2Eigenval N k i) * t) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) W) M = _
    rw [leftDerivMat_sum Finset.univ (gellMann N a)
      (fun i W => Real.exp (-(polyL2Eigenval N k i) * t) *
        ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
        leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) W)
      (fun i _ => contDiff_const.mul (contDiff_leftDerivSUN a (contDiff_evalPoly 2 _) (by norm_num))) M]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact leftDerivMat_const_mul (gellMann N a) _
      (contDiff_leftDerivSUN a (contDiff_evalPoly 2 _) (by norm_num)) M
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]

/-- Exact finite-dimensional heat equation: `∂_t (polyHeatFlow p t U) = L (polyHeatFlowAmb p t) U`. -/
lemma hasDerivAt_polyHeatFlow (N k : ℕ) (p : PolyDegLe N k) (t : ℝ) (U : SUN N) :
    HasDerivAt (fun s : ℝ => polyHeatFlow N k p s U)
      (laplacianSUN N (polyHeatFlowAmb N k p t) U) t := by
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ i : Fin (polyL2Dim N k),
        Real.exp (-(polyL2Eigenval N k i) * s) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)) U.1)
      (∑ i : Fin (polyL2Dim N k),
        (Real.exp (-(polyL2Eigenval N k i) * t) * (-(polyL2Eigenval N k i))) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)) U.1) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => -(polyL2Eigenval N k i) * s) (-(polyL2Eigenval N k i)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(polyL2Eigenval N k i))
    exact ((h1.exp).mul_const ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i)).mul_const
      (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)) U.1)
  have hder_eq :
      ∑ i : Fin (polyL2Dim N k),
        (Real.exp (-(polyL2Eigenval N k i) * t) * (-(polyL2Eigenval N k i))) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)) U.1 =
      laplacianSUN N (polyHeatFlowAmb N k p t) U := by
    unfold laplacianSUN
    rw [laplacianAmbient_polyHeatFlowAmb N k p t U.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = Real.exp (-(polyL2Eigenval N k i) * t) *
      ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
      laplacianSUN N (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) U
    rw [laplacianSUN_eigenvector N k i U]
    ring
  rw [← hder_eq]
  exact hsum

/-- Exact time derivative of the spatial gradient:
    `∂_t (D_a (H_p t) U) = D_a (L (H_p t)) U`. -/
lemma hasDerivAt_leftDerivSUN_polyHeatFlow (N k : ℕ) (p : PolyDegLe N k)
    (a : GellMannIndex N) (t : ℝ) (U : SUN N) :
    HasDerivAt (fun s : ℝ => leftDerivSUN N a (polyHeatFlowAmb N k p s) U.1)
      (leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p t)) U.1) t := by
  have hfun : (fun s : ℝ => leftDerivSUN N a (polyHeatFlowAmb N k p s) U.1) =
      fun s : ℝ => ∑ i : Fin (polyL2Dim N k),
        Real.exp (-(polyL2Eigenval N k i) * s) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) U.1 :=
    funext fun s => leftDerivSUN_polyHeatFlowAmb N k p a s U.1
  rw [hfun]
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ i : Fin (polyL2Dim N k),
        Real.exp (-(polyL2Eigenval N k i) * s) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) U.1)
      (∑ i : Fin (polyL2Dim N k),
        (Real.exp (-(polyL2Eigenval N k i) * t) * (-(polyL2Eigenval N k i))) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) U.1) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => -(polyL2Eigenval N k i) * s) (-(polyL2Eigenval N k i)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(polyL2Eigenval N k i))
    exact ((h1.exp).mul_const ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i)).mul_const
      (leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) U.1)
  have hder_eq :
      ∑ i : Fin (polyL2Dim N k),
        (Real.exp (-(polyL2Eigenval N k i) * t) * (-(polyL2Eigenval N k i))) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) U.1 =
      leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p t)) U.1 := by
    have hlap_fn : laplacianAmbient N (polyHeatFlowAmb N k p t) =
        fun W => ∑ i : Fin (polyL2Dim N k),
          Real.exp (-(polyL2Eigenval N k i) * t) *
            ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
            laplacianAmbient N (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) W :=
      funext fun W => laplacianAmbient_polyHeatFlowAmb N k p t W
    rw [hlap_fn]
    change _ = leftDerivMat (gellMann N a)
      (fun W => ∑ i : Fin (polyL2Dim N k),
        Real.exp (-(polyL2Eigenval N k i) * t) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          laplacianAmbient N (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) W) U.1
    rw [leftDerivMat_sum Finset.univ (gellMann N a)
      (fun i W => Real.exp (-(polyL2Eigenval N k i) * t) *
        ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
        laplacianAmbient N (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) W)
      (fun i _ => contDiff_const.mul (contDiff_laplacianAmbient (contDiff_evalPoly 3 _) (by norm_num))) U.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [leftDerivMat_const_mul (gellMann N a) _
      (contDiff_laplacianAmbient (contDiff_evalPoly 3 _) (by norm_num)) U.1]
    change (Real.exp (-(polyL2Eigenval N k i) * t) * (-(polyL2Eigenval N k i))) *
        ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
        leftDerivSUN N a (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i))) U.1 =
      Real.exp (-(polyL2Eigenval N k i) * t) *
        ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
        leftDerivSUN N a (laplacianAmbient N (evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)))) U.1
    rw [leftDerivSUN_laplacian_eigenvector N k a i U]
    ring
  rw [← hder_eq]
  exact hsum

/-- **Parabolic Minimum Principle for `polyHeatFlow`** (zero PDEs; pure 1D calculus):
    if `m ≤ evalPoly p U.1` for all `U ∈ SU(N)`, then `m ≤ polyHeatFlow N k p t U`
    for all `t ≥ 0` and `U ∈ SU(N)`. -/
theorem polyHeatFlow_ge_min (N k : ℕ) (p : PolyDegLe N k) {m : ℝ}
    (hm : ∀ U : SUN N, m ≤ evalPoly p U.1) {t : ℝ} (ht : 0 ≤ t) (U : SUN N) :
    m ≤ polyHeatFlow N k p t U := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [polyHeatFlow_zero]
    exact hm U
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε : ℝ := δ / t
  have hε_pos : 0 < ε := div_pos hδ ht_pos
  let w : ℝ × SUN N → ℝ := fun q => polyHeatFlow N k p q.1 q.2 + ε * q.1
  have hw_cont : Continuous w :=
    (continuous_polyHeatFlow_prod N k p).add (continuous_const.mul continuous_fst)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set (SUN N))) :=
    isCompact_Icc.prod isCompact_univ
  have hne : (Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set (SUN N))).Nonempty :=
    ⟨(0, 1), ⟨le_rfl, ht⟩, Set.mem_univ _⟩
  obtain ⟨⟨t₀, U₀⟩, ⟨ht₀_mem, _⟩, hmin⟩ := hcomp.exists_isMinOn hne hw_cont.continuousOn
  have ht₀_zero : t₀ = 0 := by
    by_contra ht₀_ne
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm ht₀_ne)
    have htime_min : IsMinOn (fun s : ℝ => w (s, U₀)) (Set.Icc 0 t) t₀ := fun s hs =>
      hmin ⟨hs, Set.mem_univ U₀⟩
    have htime_deriv : HasDerivAt (fun s : ℝ => w (s, U₀))
        (laplacianSUN N (polyHeatFlowAmb N k p t₀) U₀ + ε) t₀ := by
      have h1 := hasDerivAt_polyHeatFlow N k p t₀ U₀
      have h2 : HasDerivAt (fun s : ℝ => ε * s) ε t₀ := by
        simpa using (hasDerivAt_id t₀).const_mul ε
      exact h1.add h2
    have hlap_le : laplacianSUN N (polyHeatFlowAmb N k p t₀) U₀ + ε ≤ 0 :=
      deriv_nonpos_of_isMinOn_Icc_right ht₀_pos ht₀_mem.2 htime_min htime_deriv
    have hlap_nonneg : 0 ≤ laplacianSUN N (polyHeatFlowAmb N k p t₀) U₀ := by
      unfold laplacianSUN laplacianAmbient
      refine Finset.sum_nonneg fun a _ => ?_
      let H := polyHeatFlowAmb N k p t₀
      have hH2 : ContDiff ℝ 2 H := contDiff_polyHeatFlowAmb N k p t₀ 2
      have hDa1 : ContDiff ℝ 1 (leftDerivSUN N a H) :=
        contDiff_leftDerivSUN a hH2 (by norm_num)
      let φ : ℝ → ℝ := fun s =>
        H (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U₀).1
      let φ' : ℝ → ℝ := fun s =>
        leftDerivSUN N a H
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U₀).1
      have h0_eq : LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U₀ = U₀ := by
        ext i j
        change (NormedSpace.exp ((0 : ℝ) • gellMann N a) * U₀.1) i j = U₀.1 i j
        simp [NormedSpace.exp_zero]
      have hφ_d : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s =>
        hasDerivAt_comp_expSU_real (gellMann N a) (gellMann_isInsuN N a) (hH2.of_le (by norm_num)) U₀ s
      have hφ'_d : HasDerivAt φ' (leftDerivSUN N a (leftDerivSUN N a H) U₀.1) 0 := by
        have h := hasDerivAt_comp_expSU_real (gellMann N a) (gellMann_isInsuN N a) hDa1 U₀ 0
        rw [h0_eq] at h
        exact h
      have hφ_min : ∀ s : ℝ, φ 0 ≤ φ s := by
        intro s
        have hle : w (t₀, U₀) ≤ w (t₀,
            LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U₀) :=
          hmin ⟨ht₀_mem, Set.mem_univ _⟩
        change H U₀.1 + ε * t₀ ≤ φ s + ε * t₀ at hle
        have hφ0 : φ 0 = H U₀.1 := by dsimp only [φ]; rw [h0_eq]
        linarith
      exact second_deriv_nonneg_of_isMin hφ_d hφ'_d hφ_min
    linarith
  have hle_t : w (t₀, U₀) ≤ w (t, U) := hmin ⟨⟨ht, le_rfl⟩, Set.mem_univ U⟩
  rw [ht₀_zero] at hle_t
  dsimp only [w] at hle_t
  rw [polyHeatFlow_zero, mul_zero, add_zero] at hle_t
  have hεt : ε * t = δ := div_mul_cancel₀ δ ht_pos.ne'
  rw [hεt] at hle_t
  exact le_trans (hm U₀) hle_t

/-- Every strictly positive polynomial stays uniformly bounded below by a positive constant
    along `polyHeatFlow` for all `t ≥ 0`. -/
lemma polyHeatFlow_exists_pos_lower_bound (N k : ℕ) (p : PolyDegLe N k)
    (hp_pos : ∀ U : SUN N, 0 < evalPoly p U.1) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ t : ℝ, 0 ≤ t → ∀ U : SUN N, m₀ ≤ polyHeatFlow N k p t U := by
  have hcont : Continuous (fun U : SUN N => evalPoly p U.1) :=
    continuous_comp_sun (contDiff_evalPoly 0 p).continuous
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
    ⟨(1 : SUN N), Set.mem_univ _⟩ hcont.continuousOn
  refine ⟨evalPoly p U₀.1, hp_pos U₀, fun t ht U => ?_⟩
  exact polyHeatFlow_ge_min N k p (fun V => hmin (Set.mem_univ V)) ht U

/-- Spectral dichotomy for eigenmodes of `PolyL2.negLapOp N k`:
    every eigenmode has either `μ i = 0` (and is a scalar multiple of `oneVec`)
    or `0 < μ i` (and is orthogonal to `oneVec`). -/
lemma polyL2_eigenmode_dichotomy {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (i : Fin (polyL2Dim N k)) :
    (polyL2Eigenval N k i = 0 ∧
      polyL2Eigenbasis N k i =
        ((polyL2Eigenbasis N k).repr (PolyL2.oneVec N k) i) • PolyL2.oneVec N k) ∨
    (0 < polyL2Eigenval N k i ∧ inner ℝ (polyL2Eigenbasis N k i) (PolyL2.oneVec N k) = 0) := by
  let b := polyL2Eigenbasis N k
  let pi := PolyL2.rep (b i)
  have hrep : ∀ U : SUN N, (b i).toSub.1 U = evalPoly pi U.1 := PolyL2.rep_spec (b i)
  have heig : PolyL2.negLapOp N k (b i) = polyL2Eigenval N k i • b i :=
    polyL2Eigenbasis_apply N k i
  have hnorm_bi : ‖b i‖ = 1 := b.orthonormal.1 i
  have hgam_eq : ∫ U : SUN N, gammaSUN N (evalPoly pi) U ∂(SUNHaar.sunHaarMeasure N) =
      polyL2Eigenval N k i := by
    have h := PolyL2.inner_negLapOp (b i) (b i) pi pi hrep hrep
    rw [heig, inner_smul_left, real_inner_self_eq_norm_sq, hnorm_bi] at h
    simpa [gammaSUN] using h.symm
  have hμ_nonneg : 0 ≤ polyL2Eigenval N k i := by
    rw [← hgam_eq]
    refine integral_nonneg fun U => ?_
    unfold gammaSUN gammaAmbient
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
  by_cases hμ0 : polyL2Eigenval N k i = 0
  · left
    have hgam_int0 : ∫ U : SUN N, gammaSUN N (evalPoly pi) U ∂(SUNHaar.sunHaarMeasure N) = 0 := by
      rw [hgam_eq, hμ0]
    have hgam_cont : Continuous (gammaSUN N (evalPoly pi)) :=
      continuous_comp_sun (contDiff_gammaAmbient (contDiff_evalPoly 1 pi)
        (contDiff_evalPoly 1 pi) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    have hgam_nn : 0 ≤ gammaSUN N (evalPoly pi) := fun U =>
      Finset.sum_nonneg fun a _ => mul_self_nonneg _
    have hgam_pt : ∀ U : SUN N, gammaSUN N (evalPoly pi) U = 0 := by
      intro U
      by_contra hne
      have hpos := MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hgam_cont
        (integrable_of_continuous_sun hgam_cont) hgam_nn hne
      exact hpos.ne' hgam_int0
    set c : ℝ := evalPoly pi ((1 : SUN N).1 : Fin N → Fin N → ℂ)
    have hbi_eq : b i = c • PolyL2.oneVec N k := by
      ext U
      rw [hrep U, PolyL2.smul_val, PolyL2.oneVec_apply, mul_one]
      exact eq_const_of_gammaSUN_eq_zero (by omega) (contDiff_evalPoly 1 pi) hgam_pt U
    have hrepr_eq : b.repr (PolyL2.oneVec N k) i = c := by
      rw [OrthonormalBasis.repr_apply_apply, hbi_eq, inner_smul_left]
      have hone_norm : inner ℝ (PolyL2.oneVec N k) (PolyL2.oneVec N k) = 1 := by
        rw [PolyL2.inner_eq]
        simp [PolyL2.oneVec_apply, integral_const]
      rw [hone_norm, mul_one, starRingEnd_apply, star_trivial]
    exact ⟨hμ0, by change b i = b.repr (PolyL2.oneVec N k) i • PolyL2.oneVec N k; rw [hrepr_eq]; exact hbi_eq⟩
  · right
    have hμ_pos : 0 < polyL2Eigenval N k i := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ0)
    have horth : inner ℝ (b i) (PolyL2.oneVec N k) = 0 := by
      have h1 : polyL2Eigenval N k i * inner ℝ (b i) (PolyL2.oneVec N k) = 0 := by
        calc polyL2Eigenval N k i * inner ℝ (b i) (PolyL2.oneVec N k)
            = inner ℝ (polyL2Eigenval N k i • b i) (PolyL2.oneVec N k) := by
                rw [inner_smul_left]; simp
          _ = inner ℝ (PolyL2.negLapOp N k (b i)) (PolyL2.oneVec N k) := by rw [heig]
          _ = inner ℝ (b i) (PolyL2.negLapOp N k (PolyL2.oneVec N k)) :=
                PolyL2.negLapOp_isSymmetric N k _ _
          _ = inner ℝ (b i) 0 := by rw [PolyL2.negLapOp_oneVec]
          _ = 0 := inner_zero_right _
      exact (mul_eq_zero.mp h1).resolve_left hμ_pos.ne'
    exact ⟨hμ_pos, horth⟩

/-- Exact spectral decomposition around the Haar mean:
    `polyHeatFlow N k p t U` equals the constant Haar mean plus exponentially decaying modes. -/
lemma polyHeatFlow_sub_mean_eq {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (p : PolyDegLe N k)
    (t : ℝ) (U : SUN N) :
    polyHeatFlow N k p t U -
        (∫ V : SUN N, evalPoly p V.1 ∂(SUNHaar.sunHaarMeasure N)) =
      ∑ i ∈ (Finset.univ : Finset (Fin (polyL2Dim N k))).filter (fun i => polyL2Eigenval N k i ≠ 0),
        Real.exp (-(polyL2Eigenval N k i) * t) *
          ((polyL2Eigenbasis N k).repr (PolyL2.ofPoly p) i) *
          evalPoly (PolyL2.rep (polyL2Eigenbasis N k i)) U.1 := by
  let b := polyL2Eigenbasis N k
  set m_p : ℝ := ∫ V : SUN N, evalPoly p V.1 ∂(SUNHaar.sunHaarMeasure N)
  have hinner_one : inner ℝ (PolyL2.oneVec N k) (PolyL2.ofPoly p) = m_p := by
    rw [PolyL2.inner_eq]
    simp only [PolyL2.oneVec_apply, one_mul, PolyL2.ofPoly_val, m_p]
  have hzero_sum :
      ∑ i ∈ (Finset.univ : Finset (Fin (polyL2Dim N k))).filter (fun i => polyL2Eigenval N k i = 0),
        Real.exp (-(polyL2Eigenval N k i) * t) *
          (b.repr (PolyL2.ofPoly p) i) * evalPoly (PolyL2.rep (b i)) U.1 =
      m_p := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (polyL2Dim N k))).filter
          (fun i => polyL2Eigenval N k i = 0),
        Real.exp (-(polyL2Eigenval N k i) * t) *
          (b.repr (PolyL2.ofPoly p) i) * evalPoly (PolyL2.rep (b i)) U.1 =
          (b.repr (PolyL2.oneVec N k) i) ^ 2 * m_p := by
      intro i hi
      have hμ0 : polyL2Eigenval N k i = 0 := (Finset.mem_filter.mp hi).2
      have hdic := polyL2_eigenmode_dichotomy hN k i
      have hbi : b i = (b.repr (PolyL2.oneVec N k) i) • PolyL2.oneVec N k := by
        rcases hdic with ⟨_, h⟩ | ⟨hpos, _⟩
        · exact h
        · linarith
      have hval : evalPoly (PolyL2.rep (b i)) U.1 = b.repr (PolyL2.oneVec N k) i := by
        rw [← PolyL2.rep_spec (b i) U, hbi, PolyL2.smul_val, PolyL2.oneVec_apply, mul_one]
      have hrepr : b.repr (PolyL2.ofPoly p) i = b.repr (PolyL2.oneVec N k) i * m_p := by
        rw [OrthonormalBasis.repr_apply_apply, hbi, inner_smul_left, hinner_one]
        simp
      rw [hμ0, neg_zero, zero_mul, Real.exp_zero, one_mul, hval, hrepr]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hfull : ∑ i ∈ (Finset.univ : Finset (Fin (polyL2Dim N k))).filter
            (fun i => polyL2Eigenval N k i = 0),
          (b.repr (PolyL2.oneVec N k) i) ^ 2 =
        ∑ i : Fin (polyL2Dim N k), (b.repr (PolyL2.oneVec N k) i) ^ 2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hne : polyL2Eigenval N k i ≠ 0 :=
        fun h0 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
      rcases polyL2_eigenmode_dichotomy hN k i with ⟨h0, _⟩ | ⟨_, horth⟩
      · exact absurd h0 hne
      · rw [OrthonormalBasis.repr_apply_apply, horth, zero_pow two_ne_zero]
    have hparseval : ∑ i : Fin (polyL2Dim N k), (b.repr (PolyL2.oneVec N k) i) ^ 2 = 1 := by
      have h := b.repr.norm_map (PolyL2.oneVec N k)
      have hsq : ‖PolyL2.oneVec N k‖ ^ 2 =
          ∑ i : Fin (polyL2Dim N k), (b.repr (PolyL2.oneVec N k) i) ^ 2 := by
        rw [← h, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [← hsq, PolyL2.norm_sq_eq]
      simp [PolyL2.oneVec_apply, integral_const]
    rw [hfull, hparseval, one_mul]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (polyL2Dim N k)))
    (fun i => polyL2Eigenval N k i = 0)
    (fun i => Real.exp (-(polyL2Eigenval N k i) * t) * (b.repr (PolyL2.ofPoly p) i) *
      evalPoly (PolyL2.rep (b i)) U.1)).symm
  change (∑ i : Fin (polyL2Dim N k),
      Real.exp (-(polyL2Eigenval N k i) * t) * (b.repr (PolyL2.ofPoly p) i) *
        evalPoly (PolyL2.rep (b i)) U.1) - m_p = _
  rw [hsplit, hzero_sum]
  ring

/-- Conservation of Haar mass along `polyHeatFlow`:
    `∫ polyHeatFlow N k p t U dU = ∫ evalPoly p V dV` for all `t : ℝ`. -/
lemma integral_polyHeatFlow {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (p : PolyDegLe N k) (t : ℝ) :
    ∫ U : SUN N, polyHeatFlow N k p t U ∂(SUNHaar.sunHaarMeasure N) =
      ∫ V : SUN N, evalPoly p V.1 ∂(SUNHaar.sunHaarMeasure N) := by
  let b := polyL2Eigenbasis N k
  set m_p : ℝ := ∫ V : SUN N, evalPoly p V.1 ∂(SUNHaar.sunHaarMeasure N)
  set Spos := (Finset.univ : Finset (Fin (polyL2Dim N k))).filter
    (fun i => polyL2Eigenval N k i ≠ 0)
  have hpt : (fun U : SUN N => polyHeatFlow N k p t U) =
      fun U => m_p + ∑ i ∈ Spos,
        Real.exp (-(polyL2Eigenval N k i) * t) * (b.repr (PolyL2.ofPoly p) i) *
          evalPoly (PolyL2.rep (b i)) U.1 := by
    funext U
    have h := polyHeatFlow_sub_mean_eq hN k p t U
    linarith
  have hint_i : ∀ i : Fin (polyL2Dim N k),
      Integrable (fun U : SUN N =>
        Real.exp (-(polyL2Eigenval N k i) * t) * (b.repr (PolyL2.ofPoly p) i) *
          evalPoly (PolyL2.rep (b i)) U.1) (SUNHaar.sunHaarMeasure N) := fun i =>
    integrable_of_continuous_sun
      (continuous_const.mul (continuous_comp_sun (contDiff_evalPoly 0 _).continuous))
  have hint_sum : Integrable (fun U : SUN N =>
      ∑ i ∈ Spos,
        Real.exp (-(polyL2Eigenval N k i) * t) * (b.repr (PolyL2.ofPoly p) i) *
          evalPoly (PolyL2.rep (b i)) U.1) (SUNHaar.sunHaarMeasure N) :=
    integrable_finsetSum Spos fun i _ => hint_i i
  rw [hpt, integral_add (integrable_const m_p) hint_sum, integral_const, probReal_univ, one_smul,
    integral_finsetSum Spos fun i _ => hint_i i]
  have hzero : ∑ i ∈ Spos,
      ∫ U : SUN N,
        Real.exp (-(polyL2Eigenval N k i) * t) * (b.repr (PolyL2.ofPoly p) i) *
          evalPoly (PolyL2.rep (b i)) U.1 ∂(SUNHaar.sunHaarMeasure N) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [integral_const_mul]
    have hne : polyL2Eigenval N k i ≠ 0 := (Finset.mem_filter.mp hi).2
    have horth : inner ℝ (b i) (PolyL2.oneVec N k) = 0 := by
      rcases polyL2_eigenmode_dichotomy hN k i with ⟨h0, _⟩ | ⟨_, ho⟩
      · exact absurd h0 hne
      · exact ho
    have hint0 : ∫ U : SUN N, evalPoly (PolyL2.rep (b i)) U.1 ∂(SUNHaar.sunHaarMeasure N) = 0 := by
      have h1 : inner ℝ (b i) (PolyL2.oneVec N k) =
          ∫ U : SUN N, evalPoly (PolyL2.rep (b i)) U.1 ∂(SUNHaar.sunHaarMeasure N) := by
        rw [PolyL2.inner_eq]
        refine integral_congr_ae (Eventually.of_forall fun U => ?_)
        have h1 := PolyL2.rep_spec (b i) U
        have h2 := PolyL2.oneVec_apply (N := N) (k := k) U
        change (b i).toSub.1 U * (PolyL2.oneVec N k).toSub.1 U = evalPoly (PolyL2.rep (b i)) U.1
        rw [h2, mul_one]
        exact h1
      linarith
    rw [hint0, mul_zero]
  rw [hzero, add_zero]

/-- Uniform ergodicity of `polyHeatFlow`: `sunEntropy N (polyHeatFlow N k p t) → 0` as `t → ∞`. -/
lemma sunEntropy_polyHeatFlow_tendsto_zero {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (p : PolyDegLe N k) :
    Filter.Tendsto (fun t : ℝ => sunEntropy N (polyHeatFlow N k p t))
      Filter.atTop (nhds 0) := by
  let b := polyL2Eigenbasis N k
  set m_p : ℝ := ∫ V : SUN N, evalPoly p V.1 ∂(SUNHaar.sunHaarMeasure N)
  set Spos := (Finset.univ : Finset (Fin (polyL2Dim N k))).filter
    (fun i => polyL2Eigenval N k i ≠ 0)
  have hbound_i : ∀ i : Fin (polyL2Dim N k), ∃ M : ℝ, 0 ≤ M ∧
      ∀ U : SUN N, |evalPoly (PolyL2.rep (b i)) U.1| ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_comp_sun (contDiff_evalPoly 0 (PolyL2.rep (b i))).continuous).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun U => ?_⟩
    have h1 : |evalPoly (PolyL2.rep (b i)) U.1| ≤ M := by
      simpa [Real.norm_eq_abs] using hM U (Set.mem_univ U)
    exact h1.trans (le_max_left _ _)
  choose M hM_nn hM_le using hbound_i
  let err : ℝ → ℝ := fun t =>
    ∑ i ∈ Spos, Real.exp (-(polyL2Eigenval N k i) * t) * (|b.repr (PolyL2.ofPoly p) i| * M i)
  have herr_tendsto : Filter.Tendsto err Filter.atTop (nhds 0) := by
    refine tendsto_finset_sum_zero Spos _ fun i hi => ?_
    have hne : polyL2Eigenval N k i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hμ_pos : 0 < polyL2Eigenval N k i := by
      rcases polyL2_eigenmode_dichotomy hN k i with ⟨h0, _⟩ | ⟨hp, _⟩
      · exact absurd h0 hne
      · exact hp
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-(polyL2Eigenval N k i) * t))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ_pos))
    simpa using hexp.mul_const (|b.repr (PolyL2.ofPoly p) i| * M i)
  have hunif : ∀ (t : ℝ) (U : SUN N), |polyHeatFlow N k p t U - m_p| ≤ err t := by
    intro t U
    rw [polyHeatFlow_sub_mean_eq hN k p t U]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hM_le i U) (abs_nonneg _)) (Real.exp_pos _).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_mul_log.continuousAt (x := m_p)) (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp herr_tendsto (δ / 2) (half_pos hδ_pos)
  refine ⟨T, fun t ht => ?_⟩
  have herr_lt : err t < δ / 2 := by
    have h := hT t ht
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hpt_le : ∀ U : SUN N,
      |polyHeatFlow N k p t U * Real.log (polyHeatFlow N k p t U) - m_p * Real.log m_p| ≤ ε / 2 := by
    intro U
    have hd : dist (polyHeatFlow N k p t U) m_p < δ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hunif t U) (by linarith)
    have hlt : |polyHeatFlow N k p t U * Real.log (polyHeatFlow N k p t U) - m_p * Real.log m_p| <
        ε / 2 := by
      simpa [Real.dist_eq] using hδ_cont hd
    exact hlt.le
  have hent_eq : sunEntropy N (polyHeatFlow N k p t) =
      ∫ U : SUN N,
        (polyHeatFlow N k p t U * Real.log (polyHeatFlow N k p t U) - m_p * Real.log m_p)
        ∂(SUNHaar.sunHaarMeasure N) := by
    unfold sunEntropy
    rw [integral_polyHeatFlow hN k p t]
    have hcont_t : Continuous (fun U : SUN N =>
        polyHeatFlow N k p t U * Real.log (polyHeatFlow N k p t U)) :=
      Real.continuous_mul_log.comp
        (continuous_comp_sun (contDiff_polyHeatFlowAmb N k p t 0).continuous)
    rw [integral_sub (integrable_of_continuous_sun hcont_t) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq, sub_zero, hent_eq]
  have habs_int :
      |∫ U : SUN N,
          (polyHeatFlow N k p t U * Real.log (polyHeatFlow N k p t U) - m_p * Real.log m_p)
          ∂(SUNHaar.sunHaarMeasure N)| ≤ ε / 2 := by
    calc |∫ U : SUN N,
            (polyHeatFlow N k p t U * Real.log (polyHeatFlow N k p t U) - m_p * Real.log m_p)
            ∂(SUNHaar.sunHaarMeasure N)|
        ≤ ∫ U : SUN N,
            |polyHeatFlow N k p t U * Real.log (polyHeatFlow N k p t U) - m_p * Real.log m_p|
            ∂(SUNHaar.sunHaarMeasure N) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _U : SUN N, (ε / 2) ∂(SUNHaar.sunHaarMeasure N) := by
          have hcont_t : Continuous (fun U : SUN N =>
              |polyHeatFlow N k p t U * Real.log (polyHeatFlow N k p t U) - m_p * Real.log m_p|) :=
            ((Real.continuous_mul_log.comp
              (continuous_comp_sun (contDiff_polyHeatFlowAmb N k p t 0).continuous)).sub
              continuous_const).abs
          exact integral_mono (integrable_of_continuous_sun hcont_t) (integrable_const _) hpt_le
      _ = ε / 2 := by simp [integral_const]
  linarith

/-! ## Stage 3: Algebraic Dimensional Bakry–Émery Fisher Dissipation & Sharp Polynomial LSI -/

/-- Single-link ambient chain rule for `exp ∘ G` under `leftDerivMat`. -/
lemma leftDerivMat_exp {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    {G : (Fin N → Fin N → ℂ) → ℝ} (hG : ContDiff ℝ 1 G) (M : Fin N → Fin N → ℂ) :
    leftDerivMat X (fun W => Real.exp (G W)) M =
      Real.exp (G M) * leftDerivMat X G M := by
  unfold leftDerivMat
  have hd : HasFDerivAt (fun W => Real.exp (G W)) (Real.exp (G M) • fderiv ℝ G M) M :=
    (Real.hasDerivAt_exp (G M)).comp_hasFDerivAt M (hG.differentiable one_ne_zero M).hasFDerivAt
  rw [hd.fderiv]
  rfl

/-- Single-link ambient second-order chain rule for `exp ∘ G` under `D_a²`. -/
lemma leftDerivSUN_exp_twice {N : ℕ} (a : GellMannIndex N)
    {G : (Fin N → Fin N → ℂ) → ℝ} (hG : ContDiff ℝ 2 G) (M : Fin N → Fin N → ℂ) :
    leftDerivSUN N a (leftDerivSUN N a (fun W => Real.exp (G W))) M =
      Real.exp (G M) *
        (leftDerivSUN N a (leftDerivSUN N a G) M + (leftDerivSUN N a G M) ^ 2) := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hexp1 : ContDiff ℝ 1 (fun W => Real.exp (G W)) := Real.contDiff_exp.comp hG1
  have hDG1 : ContDiff ℝ 1 (leftDerivSUN N a G) := contDiff_leftDerivSUN a hG (by norm_num)
  have hfirst : leftDerivSUN N a (fun W => Real.exp (G W)) =
      fun W => Real.exp (G W) * leftDerivSUN N a G W :=
    funext fun W => leftDerivMat_exp (gellMann N a) hG1 W
  rw [hfirst]
  change leftDerivMat (gellMann N a) (fun W => Real.exp (G W) * leftDerivSUN N a G W) M = _
  rw [leftDerivMat_mul (gellMann N a) hexp1 hDG1 M, leftDerivMat_exp (gellMann N a) hG1 M]
  change Real.exp (G M) * leftDerivSUN N a G M * leftDerivSUN N a G M +
    Real.exp (G M) * leftDerivSUN N a (leftDerivSUN N a G) M = _
  ring

/-- Single-link ambient Laplacian of `exp ∘ G`: `L(exp G) = exp G * (L G + Γ(G))`. -/
lemma laplacianAmbient_exp {N : ℕ} {G : (Fin N → Fin N → ℂ) → ℝ} (hG : ContDiff ℝ 2 G)
    (M : Fin N → Fin N → ℂ) :
    laplacianAmbient N (fun W => Real.exp (G W)) M =
      Real.exp (G M) * (laplacianAmbient N G M + gammaAmbient N G G M) := by
  unfold laplacianAmbient gammaAmbient
  simp_rw [leftDerivSUN_exp_twice _ hG M, ← Finset.mul_sum, Finset.sum_add_distrib, sq]

/-- Haar integration by parts for the Casimir Laplacian:
    `∫ (L F₁) F₂ = - ∫ Γ(F₁, F₂)`. -/
lemma integral_laplacianAmbient_mul {N : ℕ} {F₁ F₂ : (Fin N → Fin N → ℂ) → ℝ}
    (hF₁ : ContDiff ℝ 2 F₁) (hF₂ : ContDiff ℝ 1 F₂) :
    ∫ U : SUN N, laplacianAmbient N F₁ U.1 * F₂ U.1 ∂(SUNHaar.sunHaarMeasure N) =
      -∫ U : SUN N, gammaAmbient N F₁ F₂ U.1 ∂(SUNHaar.sunHaarMeasure N) := by
  have hpt : (fun U : SUN N => laplacianAmbient N F₁ U.1 * F₂ U.1) =
      fun U => ∑ a : GellMannIndex N,
        leftDerivSUN N a (leftDerivSUN N a F₁) U.1 * F₂ U.1 := by
    funext U; unfold laplacianAmbient; rw [Finset.sum_mul]
  rw [hpt]
  have hint₁ : ∀ a : GellMannIndex N,
      Integrable (fun U : SUN N => leftDerivSUN N a (leftDerivSUN N a F₁) U.1 * F₂ U.1)
        (SUNHaar.sunHaarMeasure N) := fun a =>
    integrable_of_continuous_sun
      ((continuous_comp_sun (contDiff_leftDerivSUN a (contDiff_leftDerivSUN a hF₁ (by norm_num))
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).mul
        (continuous_comp_sun hF₂.continuous))
  rw [integral_finsetSum _ fun a _ => hint₁ a]
  have hflip : ∀ a : GellMannIndex N,
      ∫ U : SUN N, leftDerivSUN N a (leftDerivSUN N a F₁) U.1 * F₂ U.1 ∂(SUNHaar.sunHaarMeasure N) =
        -∫ U : SUN N, leftDerivSUN N a F₁ U.1 * leftDerivSUN N a F₂ U.1 ∂(SUNHaar.sunHaarMeasure N) :=
    fun a => integral_leftDerivSUN_mul a (contDiff_leftDerivSUN a hF₁ (by norm_num)) hF₂
  simp_rw [hflip, Finset.sum_neg_distrib]
  congr 1
  have hint₂ : ∀ a : GellMannIndex N,
      Integrable (fun U : SUN N => leftDerivSUN N a F₁ U.1 * leftDerivSUN N a F₂ U.1)
        (SUNHaar.sunHaarMeasure N) := fun a =>
    integrable_of_continuous_sun
      ((continuous_comp_sun (contDiff_leftDerivSUN a (hF₁.of_le (by norm_num))
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).mul
        (continuous_comp_sun (contDiff_leftDerivSUN a hF₂
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous))
  rw [← integral_finsetSum _ fun a _ => hint₂ a]
  rfl

/-- Symmetry of the Casimir Laplacian in `L²(sunHaarMeasure N)`:
    `∫ F₁ (L F₂) = ∫ (L F₁) F₂`. -/
lemma integral_mul_laplacianAmbient {N : ℕ} {F₁ F₂ : (Fin N → Fin N → ℂ) → ℝ}
    (hF₁ : ContDiff ℝ 2 F₁) (hF₂ : ContDiff ℝ 2 F₂) :
    ∫ U : SUN N, F₁ U.1 * laplacianAmbient N F₂ U.1 ∂(SUNHaar.sunHaarMeasure N) =
      ∫ U : SUN N, laplacianAmbient N F₁ U.1 * F₂ U.1 ∂(SUNHaar.sunHaarMeasure N) := by
  have hcomm : (fun U : SUN N => F₁ U.1 * laplacianAmbient N F₂ U.1) =
      fun U => laplacianAmbient N F₂ U.1 * F₁ U.1 := funext fun U => mul_comm _ _
  rw [hcomm, integral_laplacianAmbient_mul hF₂ (hF₁.of_le (by norm_num)),
    integral_laplacianAmbient_mul hF₁ (hF₂.of_le (by norm_num))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  unfold gammaAmbient
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

set_option maxHeartbeats 600000 in
/-- Pointwise shifted-Hessian Cauchy–Schwarz identity for any `α : ℝ` and `C²` function `G`:
    `(1 / (N² - 1)) * (L G + α Γ(G))² ≤ ‖Hess G‖_F² + α Γ(G, Γ(G)) + α² Γ(G)²`. -/
lemma shifted_hessian_cs_bound {N : ℕ} (hN : 2 ≤ N)
    {G : (Fin N → Fin N → ℂ) → ℝ} (hG : ContDiff ℝ 2 G) (α : ℝ) (U : SUN N) :
    ((1 : ℝ) / ((N : ℝ) ^ 2 - 1)) * (laplacianSUN N G U + α * gammaSUN N G U) ^ 2 ≤
      hessFrobSqSUN N G U +
        α * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1 +
        α ^ 2 * (gammaSUN N G U) ^ 2 := by
  let Um : Fin N → Fin N → ℂ := U.1
  let M : GellMannIndex N → GellMannIndex N → ℝ := fun a b =>
    hessEntryAmbient N G a b Um + α * (leftDerivSUN N a G Um * leftDerivSUN N b G Um)
  have hdiag : ∀ a : GellMannIndex N,
      M a a = leftDerivSUN N a (leftDerivSUN N a G) Um + α * (leftDerivSUN N a G Um) ^ 2 := by
    intro a
    simp only [M, hessEntryAmbient]
    ring
  have htrace : ∑ a : GellMannIndex N, M a a = laplacianSUN N G U + α * gammaSUN N G U := by
    simp_rw [hdiag, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold laplacianSUN laplacianAmbient gammaSUN gammaAmbient
    congr 2
    exact Finset.sum_congr rfl fun a _ => sq _
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (GellMannIndex N)))
    (f := fun a => M a a)
  have hcard_nat : (Finset.univ : Finset (GellMannIndex N)).card = N ^ 2 - 1 := by
    rw [Finset.card_univ, card_gellMannIndex]
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hcard : ((Finset.univ : Finset (GellMannIndex N)).card : ℝ) = (N : ℝ) ^ 2 - 1 := by
    rw [hcard_nat, Nat.cast_sub hN2]
    norm_cast
  have hpos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hdiag_le : ∑ a : GellMannIndex N, (M a a) ^ 2 ≤
      ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, (M a b) ^ 2 :=
    Finset.sum_le_sum fun a _ =>
      Finset.single_le_sum (fun b _ => sq_nonneg (M a b)) (Finset.mem_univ a)
  have hcs_div : ((1 : ℝ) / ((N : ℝ) ^ 2 - 1)) * (laplacianSUN N G U + α * gammaSUN N G U) ^ 2 ≤
      ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, (M a b) ^ 2 := by
    rw [hcard, htrace] at hcs
    have hle := hcs.trans (mul_le_mul_of_nonneg_left hdiag_le hpos.le)
    have hdiv : (laplacianSUN N G U + α * gammaSUN N G U) ^ 2 / ((N : ℝ) ^ 2 - 1) ≤
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, (M a b) ^ 2 :=
      (div_le_iff₀ hpos).mpr (by linarith [hle])
    rw [one_div_mul_eq_div]
    exact hdiv
  have hexp : ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, (M a b) ^ 2 =
      hessFrobSqSUN N G U +
        α * gammaAmbient N G (fun W => gammaAmbient N G G W) Um +
        α ^ 2 * (gammaSUN N G U) ^ 2 := by
    have hpt : ∀ a b : GellMannIndex N,
        (M a b) ^ 2 =
          (hessEntryAmbient N G a b Um) ^ 2 +
            2 * α * (hessEntryAmbient N G a b Um *
              (leftDerivSUN N a G Um * leftDerivSUN N b G Um)) +
            α ^ 2 * ((leftDerivSUN N a G Um) ^ 2 * (leftDerivSUN N b G Um) ^ 2) := by
      intro a b
      dsimp only [M]
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hterm3 :
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          α ^ 2 * ((leftDerivSUN N a G Um) ^ 2 * (leftDerivSUN N b G Um) ^ 2) =
        α ^ 2 * (gammaSUN N G U) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      unfold gammaSUN gammaAmbient
      have hsq : ∑ b : GellMannIndex N, (leftDerivSUN N b G Um) ^ 2 =
          ∑ b : GellMannIndex N, leftDerivSUN N b G Um * leftDerivSUN N b G Um :=
        Finset.sum_congr rfl fun b _ => sq _
      rw [hsq]
      ring
    have hterm2 :
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          2 * α * (hessEntryAmbient N G a b Um *
            (leftDerivSUN N a G Um * leftDerivSUN N b G Um)) =
        α * gammaAmbient N G (fun W => gammaAmbient N G G W) Um := by
      have hsplit : ∀ a b : GellMannIndex N,
          2 * α * (hessEntryAmbient N G a b Um *
            (leftDerivSUN N a G Um * leftDerivSUN N b G Um)) =
          α * (leftDerivSUN N a (leftDerivSUN N b G) Um *
              (leftDerivSUN N a G Um * leftDerivSUN N b G Um)) +
          α * (leftDerivSUN N b (leftDerivSUN N a G) Um *
              (leftDerivSUN N a G Um * leftDerivSUN N b G Um)) := by
        intro a b; unfold hessEntryAmbient; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsym :
          ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
            α * (leftDerivSUN N b (leftDerivSUN N a G) Um *
              (leftDerivSUN N a G Um * leftDerivSUN N b G Um)) =
          ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
            α * (leftDerivSUN N a (leftDerivSUN N b G) Um *
              (leftDerivSUN N a G Um * leftDerivSUN N b G Um)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hsym]
      have hDgam : ∀ a : GellMannIndex N,
          leftDerivSUN N a (fun W => gammaAmbient N G G W) Um =
            ∑ b : GellMannIndex N,
              2 * leftDerivSUN N b G Um * leftDerivSUN N a (leftDerivSUN N b G) Um := by
        intro a
        have hgsq : (fun W => gammaAmbient N G G W) =
            fun W => ∑ b : GellMannIndex N, (leftDerivSUN N b G W) ^ 2 := by
          funext W; unfold gammaAmbient
          exact Finset.sum_congr rfl fun b _ => (sq _).symm
        rw [hgsq]
        change leftDerivMat (gellMann N a) (fun W => ∑ b : GellMannIndex N, (leftDerivSUN N b G W) ^ 2) Um = _
        rw [leftDerivMat_sum Finset.univ (gellMann N a)
          (fun b W => (leftDerivSUN N b G W) ^ 2)
          (fun b _ => (contDiff_leftDerivSUN b hG (by norm_num)).pow 2) Um]
        refine Finset.sum_congr rfl fun b _ =>
          leftDerivMat_sq (gellMann N a) (contDiff_leftDerivSUN b hG (by norm_num)) Um
      have hrhs_exp : α * gammaAmbient N G (fun W => gammaAmbient N G G W) Um =
          ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
            2 * α * (leftDerivSUN N a (leftDerivSUN N b G) Um *
              (leftDerivSUN N a G Um * leftDerivSUN N b G Um)) := by
        change α * ∑ a : GellMannIndex N,
            leftDerivSUN N a G Um * leftDerivSUN N a (fun W => gammaAmbient N G G W) Um = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hDgam a, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hrhs_exp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hterm2, hterm3]
    unfold hessFrobSqSUN hessFrobSqAmbient
    rfl
  rwa [hexp] at hcs_div

/-- **Sharp Dimensional Bakry–Émery Fisher-Dissipation Inequality on `SU(N)`** (`N ≥ 2`):
    for every globally strictly positive `C³` ambient function `H : M_N(ℂ) → ℝ` with `G = log ∘ H`,
    `∫ H Γ₂(G) dμ_Haar ≥ λ_Lich(N) * ∫ H Γ(G) dμ_Haar`. -/
theorem integral_h_gamma2_log_ge_sharp {N : ℕ} (hN : 2 ≤ N)
    {H : (Fin N → Fin N → ℂ) → ℝ} (hH3 : ContDiff ℝ 3 H) (hHpos : ∀ M, 0 < H M) :
    sharpSUNLSIConst N *
        ∫ U : SUN N, H U.1 * gammaSUN N (fun M => Real.log (H M)) U ∂(SUNHaar.sunHaarMeasure N) ≤
      ∫ U : SUN N, H U.1 * gamma2SUN N (fun M => Real.log (H M)) U ∂(SUNHaar.sunHaarMeasure N) := by
  let μ := SUNHaar.sunHaarMeasure N
  let G : (Fin N → Fin N → ℂ) → ℝ := fun M => Real.log (H M)
  have hG3 : ContDiff ℝ 3 G := hH3.log fun M => (hHpos M).ne'
  have hG2 : ContDiff ℝ 2 G := hG3.of_le (by norm_num)
  have hG1 : ContDiff ℝ 1 G := hG3.of_le (by norm_num)
  have hH_eq_exp : H = fun M => Real.exp (G M) := funext fun M => (Real.exp_log (hHpos M)).symm
  have hGam2 : ContDiff ℝ 2 (fun W => gammaAmbient N G G W) :=
    contDiff_gammaAmbient hG3 hG3 (by norm_num)
  have hLap1 : ContDiff ℝ 1 (laplacianAmbient N G) :=
    contDiff_laplacianAmbient hG3 (by norm_num)
  have hLH_eq : ∀ M, laplacianAmbient N H M =
      H M * (laplacianAmbient N G M + gammaAmbient N G G M) := by
    intro M
    conv_lhs => rw [hH_eq_exp]
    rw [laplacianAmbient_exp hG2 M]
    dsimp only [G]
    rw [Real.exp_log (hHpos M)]
  have hGamHF : ∀ {F : (Fin N → Fin N → ℂ) → ℝ} (M : Fin N → Fin N → ℂ),
      gammaAmbient N H F M = H M * gammaAmbient N G F M := by
    intro F M
    unfold gammaAmbient
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hDH : leftDerivSUN N a H M = H M * leftDerivSUN N a G M := by
      conv_lhs => rw [hH_eq_exp]
      change leftDerivMat (gellMann N a) (fun W => Real.exp (G W)) M = _
      rw [leftDerivMat_exp (gellMann N a) hG1 M]
      dsimp only [G]
      rw [Real.exp_log (hHpos M)]
      rfl
    rw [hDH]
    ring
  set I := ∫ U : SUN N, H U.1 * gammaSUN N G U ∂μ
  set J := ∫ U : SUN N, H U.1 * gamma2SUN N G U ∂μ
  set A := ∫ U : SUN N, H U.1 * (laplacianSUN N G U) ^ 2 ∂μ
  set B := ∫ U : SUN N, H U.1 * (laplacianSUN N G U * gammaSUN N G U) ∂μ
  set C := ∫ U : SUN N, H U.1 * (gammaSUN N G U) ^ 2 ∂μ
  have hH_c : Continuous (fun U : SUN N => H U.1) := continuous_comp_sun hH3.continuous
  have hLG_c : Continuous (laplacianSUN N G) := continuous_comp_sun hLap1.continuous
  have hGam_c : Continuous (gammaSUN N G) := continuous_comp_sun hGam2.continuous
  have hA_int : Integrable (fun U : SUN N => H U.1 * (laplacianSUN N G U) ^ 2) μ :=
    integrable_of_continuous_sun (hH_c.mul (hLG_c.pow 2))
  have hB_int : Integrable (fun U : SUN N => H U.1 * (laplacianSUN N G U * gammaSUN N G U)) μ :=
    integrable_of_continuous_sun (hH_c.mul (hLG_c.mul hGam_c))
  have hC_int : Integrable (fun U : SUN N => H U.1 * (gammaSUN N G U) ^ 2) μ :=
    integrable_of_continuous_sun (hH_c.mul (hGam_c.pow 2))
  have hI_int : Integrable (fun U : SUN N => H U.1 * gammaSUN N G U) μ :=
    integrable_of_continuous_sun (hH_c.mul hGam_c)
  have hLGam_c : Continuous (fun U : SUN N => laplacianAmbient N (fun W => gammaAmbient N G G W) U.1) :=
    continuous_comp_sun (contDiff_laplacianAmbient hGam2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
  have hGamGLG_c : Continuous (fun U : SUN N => gammaAmbient N G (laplacianAmbient N G) U.1) :=
    continuous_comp_sun (contDiff_gammaAmbient hG1 hLap1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hGamGGam_c : Continuous (fun U : SUN N => gammaAmbient N G (fun W => gammaAmbient N G G W) U.1) :=
    continuous_comp_sun (contDiff_gammaAmbient hG1 (hGam2.of_le (by norm_num))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hJ_int : Integrable (fun U : SUN N => H U.1 * gamma2SUN N G U) μ :=
    integrable_of_continuous_sun (hH_c.mul ((continuous_const.mul hLGam_c).sub hGamGLG_c))
  have hHLGam_int : Integrable (fun U : SUN N =>
      H U.1 * laplacianAmbient N (fun W => gammaAmbient N G G W) U.1) μ :=
    integrable_of_continuous_sun (hH_c.mul hLGam_c)
  have hHGamGLG_int : Integrable (fun U : SUN N =>
      H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1) μ :=
    integrable_of_continuous_sun (hH_c.mul hGamGLG_c)
  have hHGamGGam_int : Integrable (fun U : SUN N =>
      H U.1 * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1) μ :=
    integrable_of_continuous_sun (hH_c.mul hGamGGam_c)
  -- IBP Identity 1: `∫ H * L(Γ(G)) = B + C`.
  have hIBP_LGam : ∫ U : SUN N, H U.1 * laplacianAmbient N (fun W => gammaAmbient N G G W) U.1 ∂μ =
      B + C := by
    rw [integral_mul_laplacianAmbient (hH3.of_le (by norm_num)) hGam2]
    have hpt : (fun U : SUN N => laplacianAmbient N H U.1 * gammaAmbient N G G U.1) =
        fun U => H U.1 * (laplacianSUN N G U * gammaSUN N G U) + H U.1 * (gammaSUN N G U) ^ 2 := by
      funext U; rw [hLH_eq U.1]; unfold laplacianSUN gammaSUN; ring
    rw [hpt, integral_add hB_int hC_int]
  -- IBP Identity 2: `∫ H * Γ(G, Γ(G)) = -B - C`.
  have hIBP_GamGGam : ∫ U : SUN N, H U.1 * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1 ∂μ =
      -B - C := by
    have hpt1 : (fun U : SUN N => H U.1 * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1) =
        fun U => gammaAmbient N H (fun W => gammaAmbient N G G W) U.1 :=
      funext fun U => (hGamHF U.1).symm
    rw [hpt1]
    have h1 := integral_laplacianAmbient_mul (hH3.of_le (by norm_num)) (hGam2.of_le (by norm_num))
    have h2 : ∫ U : SUN N, laplacianAmbient N H U.1 * gammaAmbient N G G U.1 ∂μ = B + C := by
      rw [← integral_mul_laplacianAmbient (hH3.of_le (by norm_num)) hGam2]
      exact hIBP_LGam
    linarith
  -- IBP Identity 3: `∫ H * Γ(G, L G) = -A - B`.
  have hIBP_GamGLG : ∫ U : SUN N, H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1 ∂μ =
      -A - B := by
    have hpt1 : (fun U : SUN N => H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1) =
        fun U => gammaAmbient N H (laplacianAmbient N G) U.1 :=
      funext fun U => (hGamHF U.1).symm
    rw [hpt1]
    have h1 := integral_laplacianAmbient_mul (hH3.of_le (by norm_num)) hLap1
    have h2 : ∫ U : SUN N, laplacianAmbient N H U.1 * laplacianAmbient N G U.1 ∂μ = A + B := by
      have hpt : (fun U : SUN N => laplacianAmbient N H U.1 * laplacianAmbient N G U.1) =
          fun U => H U.1 * (laplacianSUN N G U) ^ 2 + H U.1 * (laplacianSUN N G U * gammaSUN N G U) := by
        funext U; rw [hLH_eq U.1]; unfold laplacianSUN gammaSUN; ring
      rw [hpt, integral_add hA_int hB_int]
    linarith
  -- Combined IBP expansion: `J = A + (3/2) B + (1/2) C`.
  have hJ_eq : J = A + (3 / 2 : ℝ) * B + (1 / 2 : ℝ) * C := by
    have hpt : (fun U : SUN N => H U.1 * gamma2SUN N G U) =
        fun U => (1 / 2 : ℝ) * (H U.1 * laplacianAmbient N (fun W => gammaAmbient N G G W) U.1) -
          H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1 := by
      funext U; unfold gamma2SUN gamma2Ambient; ring
    have hhalf_int : Integrable (fun U : SUN N =>
        (1 / 2 : ℝ) * (H U.1 * laplacianAmbient N (fun W => gammaAmbient N G G W) U.1)) μ :=
      hHLGam_int.const_mul (1 / 2)
    change ∫ U, H U.1 * gamma2SUN N G U ∂μ = _
    rw [hpt, integral_sub hhalf_int hHGamGLG_int, integral_const_mul, hIBP_LGam, hIBP_GamGLG]
    ring
  -- Choose the exact cross-term eliminating shift `α = 3 / (2 (d + 2))` with `d = N² - 1`.
  set d : ℝ := (N : ℝ) ^ 2 - 1
  set ρ : ℝ := (N : ℝ) / 4
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd_ge : (3 : ℝ) ≤ d := by dsimp only [d]; nlinarith
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hd2_pos : 0 < d + 2 := by linarith
  set α : ℝ := 3 / (2 * (d + 2))
  have hpt_ineq : ∀ U : SUN N,
      (1 / d) * (H U.1 * (laplacianSUN N G U) ^ 2 +
          (2 * α) * (H U.1 * (laplacianSUN N G U * gammaSUN N G U)) +
          α ^ 2 * (H U.1 * (gammaSUN N G U) ^ 2)) ≤
        H U.1 * gamma2SUN N G U - ρ * (H U.1 * gammaSUN N G U) +
          α * (H U.1 * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1) +
          α ^ 2 * (H U.1 * (gammaSUN N G U) ^ 2) := by
    intro U
    have hcs := shifted_hessian_cs_bound hN hG2 α U
    have hboch := (gamma2SUN_bochner_and_cd hN hG3 U).1
    have hcomb : (1 / d) * (laplacianSUN N G U + α * gammaSUN N G U) ^ 2 ≤
        gamma2SUN N G U - ρ * gammaSUN N G U +
          α * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1 +
          α ^ 2 * (gammaSUN N G U) ^ 2 := by
      dsimp only [d, ρ]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (hHpos U.1).le
    have hlhs_eq : (1 / d) * (H U.1 * (laplacianSUN N G U) ^ 2 +
          (2 * α) * (H U.1 * (laplacianSUN N G U * gammaSUN N G U)) +
          α ^ 2 * (H U.1 * (gammaSUN N G U) ^ 2)) =
        H U.1 * ((1 / d) * (laplacianSUN N G U + α * gammaSUN N G U) ^ 2) := by ring
    have hrhs_eq : H U.1 * gamma2SUN N G U - ρ * (H U.1 * gammaSUN N G U) +
          α * (H U.1 * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1) +
          α ^ 2 * (H U.1 * (gammaSUN N G U) ^ 2) =
        H U.1 * (gamma2SUN N G U - ρ * gammaSUN N G U +
          α * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1 +
          α ^ 2 * (gammaSUN N G U) ^ 2) := by ring
    rw [hlhs_eq, hrhs_eq]
    exact hmul
  have hint_2aB : Integrable (fun U : SUN N =>
      (2 * α) * (H U.1 * (laplacianSUN N G U * gammaSUN N G U))) μ :=
    hB_int.const_mul (2 * α)
  have hint_a2C : Integrable (fun U : SUN N => α ^ 2 * (H U.1 * (gammaSUN N G U) ^ 2)) μ :=
    hC_int.const_mul (α ^ 2)
  have hint_AB : Integrable (fun U : SUN N =>
      H U.1 * (laplacianSUN N G U) ^ 2 +
        (2 * α) * (H U.1 * (laplacianSUN N G U * gammaSUN N G U))) μ :=
    hA_int.add hint_2aB
  have hint_ABC : Integrable (fun U : SUN N =>
      (H U.1 * (laplacianSUN N G U) ^ 2 +
        (2 * α) * (H U.1 * (laplacianSUN N G U * gammaSUN N G U))) +
        α ^ 2 * (H U.1 * (gammaSUN N G U) ^ 2)) μ :=
    hint_AB.add hint_a2C
  have hint_lhs : Integrable (fun U : SUN N =>
      (1 / d) * (H U.1 * (laplacianSUN N G U) ^ 2 +
        (2 * α) * (H U.1 * (laplacianSUN N G U * gammaSUN N G U)) +
        α ^ 2 * (H U.1 * (gammaSUN N G U) ^ 2))) μ :=
    hint_ABC.const_mul (1 / d)
  have hint_rI : Integrable (fun U : SUN N => ρ * (H U.1 * gammaSUN N G U)) μ :=
    hI_int.const_mul ρ
  have hint_JrI : Integrable (fun U : SUN N =>
      H U.1 * gamma2SUN N G U - ρ * (H U.1 * gammaSUN N G U)) μ :=
    hJ_int.sub hint_rI
  have hint_aG : Integrable (fun U : SUN N =>
      α * (H U.1 * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1)) μ :=
    hHGamGGam_int.const_mul α
  have hint_JrIaG : Integrable (fun U : SUN N =>
      (H U.1 * gamma2SUN N G U - ρ * (H U.1 * gammaSUN N G U)) +
        α * (H U.1 * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1)) μ :=
    hint_JrI.add hint_aG
  have hint_rhs : Integrable (fun U : SUN N =>
      H U.1 * gamma2SUN N G U - ρ * (H U.1 * gammaSUN N G U) +
        α * (H U.1 * gammaAmbient N G (fun W => gammaAmbient N G G W) U.1) +
        α ^ 2 * (H U.1 * (gammaSUN N G U) ^ 2)) μ :=
    hint_JrIaG.add hint_a2C
  have hmono := integral_mono hint_lhs hint_rhs hpt_ineq
  rw [integral_const_mul, integral_add hint_AB hint_a2C, integral_add hA_int hint_2aB,
    integral_const_mul, integral_const_mul,
    integral_add hint_JrIaG hint_a2C, integral_add hint_JrI hint_aG,
    integral_sub hJ_int hint_rI, integral_const_mul, integral_const_mul, integral_const_mul,
    hIBP_GamGGam] at hmono
  have hC_nn : 0 ≤ C := integral_nonneg fun U => mul_nonneg (hHpos U.1).le (sq_nonneg _)
  have hcoeff_B : (2 * α - 3 / 2) / d + α = 0 := by
    dsimp only [α]
    field_simp [hd_pos.ne', hd2_pos.ne']
    ring
  have hcoeff_C : (α ^ 2 - 1 / 2) / d + α - α ^ 2 =
      ((4 * d - 1) * (d - 1)) / (4 * d * (d + 2) ^ 2) := by
    dsimp only [α]
    field_simp [hd_pos.ne', hd2_pos.ne']
    ring
  have hcoeff_C_nn : 0 ≤ (α ^ 2 - 1 / 2) / d + α - α ^ 2 := by
    rw [hcoeff_C]
    have h4d : 0 < 4 * d - 1 := by linarith
    positivity
  have hstep : ρ * I ≤ ((d - 1) / d) * J := by
    change (1 / d) * (A + (2 * α) * B + α ^ 2 * C) ≤ J - ρ * I + α * (-B - C) + α ^ 2 * C at hmono
    have hA_sub : A = J - (3 / 2 : ℝ) * B - (1 / 2 : ℝ) * C := by linarith [hJ_eq]
    rw [hA_sub] at hmono
    have hrearr :
        ((d - 1) / d) * J - ρ * I -
          (((2 * α - 3 / 2) / d + α) * B + ((α ^ 2 - 1 / 2) / d + α - α ^ 2) * C) =
        (J - ρ * I + α * (-B - C) + α ^ 2 * C) -
          (1 / d) * (J - 3 / 2 * B - 1 / 2 * C + 2 * α * B + α ^ 2 * C) := by
      field_simp [hd_pos.ne']
      ring
    have hge0 : 0 ≤ ((d - 1) / d) * J - ρ * I -
        (((2 * α - 3 / 2) / d + α) * B + ((α ^ 2 - 1 / 2) / d + α - α ^ 2) * C) := by
      linarith
    rw [hcoeff_B, zero_mul, zero_add] at hge0
    have hCterm : 0 ≤ ((α ^ 2 - 1 / 2) / d + α - α ^ 2) * C :=
      mul_nonneg hcoeff_C_nn hC_nn
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (div_pos hd_pos hd1_pos).le
  have hlhs : (d / (d - 1)) * (ρ * I) = sharpSUNLSIConst N * I := by
    have hd_sub : d - 1 = (N : ℝ) ^ 2 - 2 := by dsimp only [d]; ring
    rw [hd_sub]
    dsimp only [sharpSUNLSIConst, d, ρ]
    have hN2 : (N : ℝ) ^ 2 - 2 ≠ 0 := by nlinarith
    field_simp [hN2]
  have hrhs : (d / (d - 1)) * (((d - 1) / d) * J) = J := by
    field_simp [hd_pos.ne', hd1_pos.ne']
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Static single-link Fisher-information dissipation identity for globally strictly positive
    `C³` ambient `H : M_N(ℂ) → ℝ`:
    `∫ (-(L H) * Γ(H) / H² + 2 Γ(H, L H) / H) = -2 ∫ H * Γ₂(log H)`. -/
lemma sun_fisher_dissipation_identity {N : ℕ}
    {H : (Fin N → Fin N → ℂ) → ℝ} (hH3 : ContDiff ℝ 3 H) (hHpos : ∀ M, 0 < H M) :
    ∫ U : SUN N,
        (-(laplacianSUN N H U) * (gammaSUN N H U / (H U.1) ^ 2) +
          2 * (gammaAmbient N H (laplacianAmbient N H) U.1 / H U.1)) ∂(SUNHaar.sunHaarMeasure N) =
      -2 * ∫ U : SUN N, H U.1 * gamma2SUN N (fun M => Real.log (H M)) U ∂(SUNHaar.sunHaarMeasure N) := by
  let μ := SUNHaar.sunHaarMeasure N
  let G : (Fin N → Fin N → ℂ) → ℝ := fun M => Real.log (H M)
  have hG3 : ContDiff ℝ 3 G := hH3.log fun M => (hHpos M).ne'
  have hG2 : ContDiff ℝ 2 G := hG3.of_le (by norm_num)
  have hG1 : ContDiff ℝ 1 G := hG3.of_le (by norm_num)
  have hH_eq_exp : H = fun M => Real.exp (G M) := funext fun M => (Real.exp_log (hHpos M)).symm
  have hGam2 : ContDiff ℝ 2 (fun W => gammaAmbient N G G W) :=
    contDiff_gammaAmbient hG3 hG3 (by norm_num)
  have hLap1 : ContDiff ℝ 1 (laplacianAmbient N G) :=
    contDiff_laplacianAmbient hG3 (by norm_num)
  have hDH : ∀ (a : GellMannIndex N) (M : Fin N → Fin N → ℂ),
      leftDerivSUN N a H M = H M * leftDerivSUN N a G M := by
    intro a M
    conv_lhs => rw [hH_eq_exp]
    change leftDerivMat (gellMann N a) (fun W => Real.exp (G W)) M = _
    rw [leftDerivMat_exp (gellMann N a) hG1 M]
    dsimp only [G]
    rw [Real.exp_log (hHpos M)]
    rfl
  have hLH_fn : laplacianAmbient N H =
      fun M => H M * (laplacianAmbient N G M + gammaAmbient N G G M) := by
    funext M
    conv_lhs => rw [hH_eq_exp]
    rw [laplacianAmbient_exp hG2 M]
    dsimp only [G]
    rw [Real.exp_log (hHpos M)]
  have hpt_integrand : ∀ U : SUN N,
      -(laplacianSUN N H U) * (gammaSUN N H U / (H U.1) ^ 2) +
          2 * (gammaAmbient N H (laplacianAmbient N H) U.1 / H U.1) =
        laplacianSUN N H U * gammaSUN N G U +
          2 * (H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1) +
          2 * gammaAmbient N H (fun W => gammaAmbient N G G W) U.1 := by
    intro U
    have hHne : H U.1 ≠ 0 := (hHpos U.1).ne'
    have hgamH : gammaSUN N H U = (H U.1) ^ 2 * gammaSUN N G U := by
      unfold gammaSUN gammaAmbient
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hDH a U.1]; ring
    have hDLH : ∀ a : GellMannIndex N,
        leftDerivSUN N a (laplacianAmbient N H) U.1 =
          leftDerivSUN N a H U.1 * (laplacianAmbient N G U.1 + gammaAmbient N G G U.1) +
            H U.1 * (leftDerivSUN N a (laplacianAmbient N G) U.1 +
              leftDerivSUN N a (fun W => gammaAmbient N G G W) U.1) := by
      intro a
      rw [hLH_fn]
      change leftDerivMat (gellMann N a)
        (fun M => H M * (laplacianAmbient N G M + gammaAmbient N G G M)) U.1 = _
      rw [leftDerivMat_mul (gellMann N a) (hH3.of_le (by norm_num))
        (hLap1.add (hGam2.of_le (by norm_num))) U.1,
        leftDerivMat_add (gellMann N a) hLap1 (hGam2.of_le (by norm_num)) U.1]
      rfl
    have hgam_HLH : gammaAmbient N H (laplacianAmbient N H) U.1 =
        H U.1 * (laplacianSUN N H U * gammaSUN N G U +
          H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1 +
          gammaAmbient N H (fun W => gammaAmbient N G G W) U.1) := by
      have hLHU : laplacianSUN N H U =
          H U.1 * (laplacianAmbient N G U.1 + gammaAmbient N G G U.1) := by
        unfold laplacianSUN; rw [hLH_fn]
      unfold gammaAmbient
      have hterm : ∀ a : GellMannIndex N,
          leftDerivSUN N a H U.1 * leftDerivSUN N a (laplacianAmbient N H) U.1 =
            H U.1 * (laplacianSUN N H U * (leftDerivSUN N a G U.1 * leftDerivSUN N a G U.1) +
              H U.1 * (leftDerivSUN N a G U.1 * leftDerivSUN N a (laplacianAmbient N G) U.1) +
              leftDerivSUN N a H U.1 * leftDerivSUN N a (fun W => gammaAmbient N G G W) U.1) := by
        intro a
        rw [hDLH a, hLHU, hDH a U.1]
        ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [hgamH, hgam_HLH]
    field_simp [hHne]
    ring
  simp_rw [hpt_integrand]
  have hH_c : Continuous (fun U : SUN N => H U.1) := continuous_comp_sun hH3.continuous
  have hLH_c : Continuous (laplacianSUN N H) :=
    continuous_comp_sun (contDiff_laplacianAmbient hH3 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 3)).continuous
  have hGamG_c : Continuous (gammaSUN N G) := continuous_comp_sun hGam2.continuous
  have hGamGLG_c : Continuous (fun U : SUN N => gammaAmbient N G (laplacianAmbient N G) U.1) :=
    continuous_comp_sun (contDiff_gammaAmbient hG1 hLap1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hGamHGam_c : Continuous (fun U : SUN N => gammaAmbient N H (fun W => gammaAmbient N G G W) U.1) :=
    continuous_comp_sun (contDiff_gammaAmbient (hH3.of_le (by norm_num)) (hGam2.of_le (by norm_num))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hLGamG_c : Continuous (fun U : SUN N => laplacianAmbient N (fun W => gammaAmbient N G G W) U.1) :=
    continuous_comp_sun (contDiff_laplacianAmbient hGam2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
  have hint1 : Integrable (fun U : SUN N => laplacianSUN N H U * gammaSUN N G U) μ :=
    integrable_of_continuous_sun (hLH_c.mul hGamG_c)
  have hint2 : Integrable (fun U : SUN N => 2 * (H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1)) μ :=
    (integrable_of_continuous_sun (hH_c.mul hGamGLG_c)).const_mul 2
  have hint12 : Integrable (fun U : SUN N =>
      laplacianSUN N H U * gammaSUN N G U +
        2 * (H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1)) μ :=
    hint1.add hint2
  have hint3 : Integrable (fun U : SUN N => 2 * gammaAmbient N H (fun W => gammaAmbient N G G W) U.1) μ :=
    (integrable_of_continuous_sun hGamHGam_c).const_mul 2
  change ∫ U, ((laplacianSUN N H U * gammaSUN N G U +
      2 * (H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1)) +
      2 * gammaAmbient N H (fun W => gammaAmbient N G G W) U.1) ∂μ = _
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul]
  have hIBP1 : ∫ U : SUN N, laplacianSUN N H U * gammaSUN N G U ∂μ =
      -∫ U : SUN N, gammaAmbient N H (fun W => gammaAmbient N G G W) U.1 ∂μ :=
    integral_laplacianAmbient_mul (hH3.of_le (by norm_num)) (hGam2.of_le (by norm_num))
  have hIBP2 : ∫ U : SUN N, gammaAmbient N H (fun W => gammaAmbient N G G W) U.1 ∂μ =
      -∫ U : SUN N, H U.1 * laplacianAmbient N (fun W => gammaAmbient N G G W) U.1 ∂μ := by
    rw [integral_mul_laplacianAmbient (hH3.of_le (by norm_num)) hGam2,
      integral_laplacianAmbient_mul (hH3.of_le (by norm_num)) (hGam2.of_le (by norm_num)), neg_neg]
  have hgam2_split : ∫ U : SUN N, H U.1 * gamma2SUN N G U ∂μ =
      (1 / 2 : ℝ) * (∫ U : SUN N, H U.1 * laplacianAmbient N (fun W => gammaAmbient N G G W) U.1 ∂μ) -
        ∫ U : SUN N, H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1 ∂μ := by
    have hpt : (fun U : SUN N => H U.1 * gamma2SUN N G U) =
        fun U => (1 / 2 : ℝ) * (H U.1 * laplacianAmbient N (fun W => gammaAmbient N G G W) U.1) -
          H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1 := by
      funext U; unfold gamma2SUN gamma2Ambient; ring
    have hhalf_int : Integrable (fun U : SUN N =>
        (1 / 2 : ℝ) * (H U.1 * laplacianAmbient N (fun W => gammaAmbient N G G W) U.1)) μ :=
      (integrable_of_continuous_sun (hH_c.mul hLGamG_c)).const_mul (1 / 2)
    have hglg_int : Integrable (fun U : SUN N =>
        H U.1 * gammaAmbient N G (laplacianAmbient N G) U.1) μ :=
      integrable_of_continuous_sun (hH_c.mul hGamGLG_c)
    rw [hpt, integral_sub hhalf_int hglg_int, integral_const_mul]
  change _ = -2 * ∫ U, H U.1 * gamma2SUN N G U ∂μ
  rw [hIBP1, hIBP2, hgam2_split]
  ring

/-- Joint continuity on `ℝ × SUN N` of `D_a H_p`, `L H_p`, `D_a (L H_p)`, and `Γ(H_p)`. -/
lemma continuous_polyHeatFlow_derivs (N k : ℕ) (p : PolyDegLe N k) :
    (∀ a : GellMannIndex N,
      Continuous (fun q : ℝ × SUN N => leftDerivSUN N a (polyHeatFlowAmb N k p q.1) q.2.1)) ∧
    Continuous (fun q : ℝ × SUN N => laplacianSUN N (polyHeatFlowAmb N k p q.1) q.2) ∧
    (∀ a : GellMannIndex N,
      Continuous (fun q : ℝ × SUN N =>
        leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p q.1)) q.2.1)) ∧
    Continuous (fun q : ℝ × SUN N => gammaSUN N (polyHeatFlowAmb N k p q.1) q.2) := by
  let b := polyL2Eigenbasis N k
  have hDh : ∀ a : GellMannIndex N,
      Continuous (fun q : ℝ × SUN N => leftDerivSUN N a (polyHeatFlowAmb N k p q.1) q.2.1) := by
    intro a
    have hfun : (fun q : ℝ × SUN N => leftDerivSUN N a (polyHeatFlowAmb N k p q.1) q.2.1) =
        fun q => ∑ i : Fin (polyL2Dim N k),
          Real.exp (-(polyL2Eigenval N k i) * q.1) * (b.repr (PolyL2.ofPoly p) i) *
            leftDerivSUN N a (evalPoly (PolyL2.rep (b i))) q.2.1 :=
      funext fun q => leftDerivSUN_polyHeatFlowAmb N k p a q.1 q.2.1
    rw [hfun]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_const).mul
      ((continuous_comp_sun (contDiff_leftDerivSUN a (contDiff_evalPoly 1 _)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).comp continuous_snd)
  have hLh : Continuous (fun q : ℝ × SUN N => laplacianSUN N (polyHeatFlowAmb N k p q.1) q.2) := by
    have hfun : (fun q : ℝ × SUN N => laplacianSUN N (polyHeatFlowAmb N k p q.1) q.2) =
        fun q => ∑ i : Fin (polyL2Dim N k),
          Real.exp (-(polyL2Eigenval N k i) * q.1) * (b.repr (PolyL2.ofPoly p) i) *
            laplacianAmbient N (evalPoly (PolyL2.rep (b i))) q.2.1 :=
      funext fun q => laplacianAmbient_polyHeatFlowAmb N k p q.1 q.2.1
    rw [hfun]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_const).mul
      ((continuous_comp_sun (contDiff_laplacianAmbient (contDiff_evalPoly 2 _)
        (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous).comp continuous_snd)
  have hDLh : ∀ a : GellMannIndex N,
      Continuous (fun q : ℝ × SUN N =>
        leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p q.1)) q.2.1) := by
    intro a
    have hfun : (fun q : ℝ × SUN N =>
          leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p q.1)) q.2.1) =
        fun q => ∑ i : Fin (polyL2Dim N k),
          Real.exp (-(polyL2Eigenval N k i) * q.1) * (b.repr (PolyL2.ofPoly p) i) *
            (-(polyL2Eigenval N k i) * leftDerivSUN N a (evalPoly (PolyL2.rep (b i))) q.2.1) := by
      funext q
      have hlap_fn : laplacianAmbient N (polyHeatFlowAmb N k p q.1) =
          fun W => ∑ i : Fin (polyL2Dim N k),
            Real.exp (-(polyL2Eigenval N k i) * q.1) * (b.repr (PolyL2.ofPoly p) i) *
              laplacianAmbient N (evalPoly (PolyL2.rep (b i))) W :=
        funext fun W => laplacianAmbient_polyHeatFlowAmb N k p q.1 W
      rw [hlap_fn]
      change leftDerivMat (gellMann N a)
        (fun W => ∑ i : Fin (polyL2Dim N k),
          Real.exp (-(polyL2Eigenval N k i) * q.1) * (b.repr (PolyL2.ofPoly p) i) *
            laplacianAmbient N (evalPoly (PolyL2.rep (b i))) W) q.2.1 = _
      rw [leftDerivMat_sum Finset.univ (gellMann N a)
        (fun i W => Real.exp (-(polyL2Eigenval N k i) * q.1) * (b.repr (PolyL2.ofPoly p) i) *
          laplacianAmbient N (evalPoly (PolyL2.rep (b i))) W)
        (fun i _ => contDiff_const.mul (contDiff_laplacianAmbient (contDiff_evalPoly 3 _) (by norm_num))) q.2.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [leftDerivMat_const_mul (gellMann N a) _
        (contDiff_laplacianAmbient (contDiff_evalPoly 3 _) (by norm_num)) q.2.1]
      change Real.exp (-(polyL2Eigenval N k i) * q.1) * (b.repr (PolyL2.ofPoly p) i) *
          leftDerivSUN N a (laplacianAmbient N (evalPoly (PolyL2.rep (b i)))) q.2.1 = _
      rw [leftDerivSUN_laplacian_eigenvector N k a i q.2]
    rw [hfun]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_const).mul
      (continuous_const.mul ((continuous_comp_sun (contDiff_leftDerivSUN a (contDiff_evalPoly 1 _)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).comp continuous_snd))
  have hgam : Continuous (fun q : ℝ × SUN N => gammaSUN N (polyHeatFlowAmb N k p q.1) q.2) := by
    unfold gammaSUN gammaAmbient
    exact continuous_finsetSum _ fun a _ => (hDh a).mul (hDh a)
  exact ⟨hDh, hLh, hDLh, hgam⟩

/-- Smooth globally strictly positive clamped ambient representative for `polyHeatFlowAmb p t`. -/
lemma polyHeatFlow_clamp_props (N k : ℕ) (p : PolyDegLe N k) {m₀ t : ℝ}
    (hm₀_pos : 0 < m₀) (hm₀_le : ∀ U : SUN N, m₀ ≤ polyHeatFlow N k p t U) :
    let Ht : (Fin N → Fin N → ℂ) → ℝ := fun M => smoothPositiveClamp m₀ (polyHeatFlowAmb N k p t M)
    ContDiff ℝ 3 Ht ∧ (∀ M, 0 < Ht M) ∧
      (∀ U : SUN N, Ht U.1 = polyHeatFlow N k p t U) ∧
      (∀ (a : GellMannIndex N) (U : SUN N),
        leftDerivSUN N a Ht U.1 = leftDerivSUN N a (polyHeatFlowAmb N k p t) U.1) ∧
      (∀ U : SUN N, laplacianSUN N Ht U = laplacianSUN N (polyHeatFlowAmb N k p t) U) ∧
      (∀ (a : GellMannIndex N) (U : SUN N),
        leftDerivSUN N a (laplacianAmbient N Ht) U.1 =
          leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p t)) U.1) := by
  let Ht : (Fin N → Fin N → ℂ) → ℝ := fun M => smoothPositiveClamp m₀ (polyHeatFlowAmb N k p t M)
  have hHt3 : ContDiff ℝ 3 Ht :=
    (contDiff_smoothPositiveClamp m₀ 3).comp (contDiff_polyHeatFlowAmb N k p t 3)
  have hHt_pos : ∀ M, 0 < Ht M := fun M => smoothPositiveClamp_pos hm₀_pos _
  have hHt_eq : ∀ U : SUN N, Ht U.1 = polyHeatFlow N k p t U := fun U =>
    smoothPositiveClamp_eq_self hm₀_pos (hm₀_le U)
  have hDHt : ∀ (a : GellMannIndex N) (U : SUN N),
      leftDerivSUN N a Ht U.1 = leftDerivSUN N a (polyHeatFlowAmb N k p t) U.1 :=
    fun a U => leftDerivMat_eq_of_eq_on_SUN (gellMann N a) (gellMann_isInsuN N a)
      (hHt3.of_le (by norm_num)) (contDiff_polyHeatFlowAmb N k p t 1) hHt_eq U
  have hLHt : ∀ U : SUN N, laplacianSUN N Ht U = laplacianSUN N (polyHeatFlowAmb N k p t) U :=
    fun U => laplacianSUN_eq_of_eq_on_SUN (hHt3.of_le (by norm_num))
      (contDiff_polyHeatFlowAmb N k p t 2) hHt_eq U
  have hDLHt : ∀ (a : GellMannIndex N) (U : SUN N),
      leftDerivSUN N a (laplacianAmbient N Ht) U.1 =
        leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p t)) U.1 :=
    fun a U => leftDerivMat_eq_of_eq_on_SUN (gellMann N a) (gellMann_isInsuN N a)
      (contDiff_laplacianAmbient hHt3 (by norm_num))
      (contDiff_laplacianAmbient (contDiff_polyHeatFlowAmb N k p t 3) (by norm_num))
      hLHt U
  exact ⟨hHt3, hHt_pos, hHt_eq, hDHt, hLHt, hDLHt⟩

/-- De Bruijn entropy dissipation along `polyHeatFlow`: `E'(t) = -I(t)` for every `t > 0`. -/
lemma hasDerivAt_sunEntropy_polyHeatFlow {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (p : PolyDegLe N k)
    {m₀ : ℝ} (hm₀_pos : 0 < m₀)
    (hm₀_le : ∀ t : ℝ, 0 ≤ t → ∀ U : SUN N, m₀ ≤ polyHeatFlow N k p t U)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => sunEntropy N (polyHeatFlow N k p s))
      (-(∫ U : SUN N, gammaSUN N (polyHeatFlowAmb N k p t) U / polyHeatFlow N k p t U
        ∂(SUNHaar.sunHaarMeasure N))) t := by
  let μ := SUNHaar.sunHaarMeasure N
  have hpos_t : ∀ s : ℝ, 0 ≤ s → ∀ U : SUN N, 0 < polyHeatFlow N k p s U :=
    fun s hs U => lt_of_lt_of_le hm₀_pos (hm₀_le s hs U)
  have hcont_h := continuous_polyHeatFlow_prod N k p
  have hcont_Lh := (continuous_polyHeatFlow_derivs N k p).2.1
  set m_p : ℝ := ∫ V : SUN N, evalPoly p V.1 ∂μ
  set δ : ℝ := t / 2
  have hδ : 0 < δ := half_pos ht
  have hball_sub : Metric.ball t δ ⊆ Set.Icc (t / 2) (3 * t / 2) := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    dsimp only [δ] at hs
    constructor <;> linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
  have hcomp : IsCompact (Set.Icc (t / 2) (3 * t / 2) ×ˢ (Set.univ : Set (SUN N))) :=
    isCompact_Icc.prod isCompact_univ
  let dE : ℝ → SUN N → ℝ := fun s U =>
    laplacianSUN N (polyHeatFlowAmb N k p s) U * (Real.log (polyHeatFlow N k p s U) + 1)
  have hdE_cont : ContinuousOn (fun q : ℝ × SUN N => dE q.1 q.2)
      (Set.Icc (t / 2) (3 * t / 2) ×ˢ Set.univ) :=
    hcont_Lh.continuousOn.mul
      ((hcont_h.continuousOn.log fun q hq => (hpos_t q.1 (by linarith [hq.1.1, ht]) q.2).ne').add
        continuousOn_const)
  obtain ⟨M_E, hM_E⟩ := hcomp.exists_bound_of_continuousOn hdE_cont
  have hcont_s : ∀ s : ℝ, Continuous (fun U : SUN N => polyHeatFlow N k p s U) := fun s =>
    continuous_comp_sun (contDiff_polyHeatFlowAmb N k p s 0).continuous
  have hcont_slice : ∀ s : ℝ, 0 ≤ s → Continuous (fun U : SUN N =>
      polyHeatFlow N k p s U * Real.log (polyHeatFlow N k p s U)) := fun s hs =>
    (hcont_s s).mul ((hcont_s s).log fun U => (hpos_t s hs U).ne')
  have hcont_Lt : Continuous (fun U : SUN N => laplacianSUN N (polyHeatFlowAmb N k p t) U) :=
    continuous_comp_sun (contDiff_laplacianAmbient (contDiff_polyHeatFlowAmb N k p t 2)
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
  have hdE_t_cont : Continuous (fun U : SUN N => dE t U) :=
    hcont_Lt.mul (((hcont_s t).log fun U => (hpos_t t ht.le U).ne').add continuous_const)
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s U => polyHeatFlow N k p s U * Real.log (polyHeatFlow N k p s U))
    (F' := dE)
    (x₀ := t) (bound := fun _ => M_E) (s := Metric.ball t δ) (Metric.ball_mem_nhds t hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs =>
      (hcont_slice s (by linarith [(hball_sub hs).1])).aestronglyMeasurable)
    (integrable_of_continuous_sun (hcont_slice t ht.le))
    hdE_t_cont.aestronglyMeasurable
    (ae_of_all _ fun U s hs => hM_E (s, U) ⟨hball_sub hs, Set.mem_univ U⟩)
    (integrable_const M_E)
    (ae_of_all _ fun U s hs => by
      have hs_pos : 0 < s := by linarith [(hball_sub hs).1]
      have hpos_sU : 0 < polyHeatFlow N k p s U := hpos_t s hs_pos.le U
      have hd_h := hasDerivAt_polyHeatFlow N k p s U
      have hd_mul := hd_h.fun_mul (hd_h.log hpos_sU.ne')
      have hsimp : laplacianSUN N (polyHeatFlowAmb N k p s) U * Real.log (polyHeatFlow N k p s U) +
          polyHeatFlow N k p s U * (laplacianSUN N (polyHeatFlowAmb N k p s) U / polyHeatFlow N k p s U) =
          dE s U := by
        dsimp only [dE]
        field_simp [hpos_sU.ne']
      rwa [hsimp] at hd_mul)
  have hE_eq_fn : (fun s : ℝ => sunEntropy N (polyHeatFlow N k p s)) = fun s =>
      (∫ U : SUN N, polyHeatFlow N k p s U * Real.log (polyHeatFlow N k p s U) ∂μ) -
        m_p * Real.log m_p := funext fun s => by
    unfold sunEntropy; rw [integral_polyHeatFlow hN k p s]
  have hE_d0 : HasDerivAt (fun s : ℝ => sunEntropy N (polyHeatFlow N k p s))
      (∫ U : SUN N, dE t U ∂μ) t := by
    rw [hE_eq_fn]
    simpa using hkey.2.sub_const (m_p * Real.log m_p)
  obtain ⟨hHt3, hHt_pos, hHt_eq, hDHt, hLHt, _⟩ :=
    polyHeatFlow_clamp_props N k p hm₀_pos (hm₀_le t ht.le)
  let Ht : (Fin N → Fin N → ℂ) → ℝ := fun M => smoothPositiveClamp m₀ (polyHeatFlowAmb N k p t M)
  let Gt : (Fin N → Fin N → ℂ) → ℝ := fun M => Real.log (Ht M)
  have hGt1 : ContDiff ℝ 1 Gt := (hHt3.of_le (by norm_num)).log fun M => (hHt_pos M).ne'
  have hInt_dE : ∫ U : SUN N, dE t U ∂μ =
      -(∫ U : SUN N, gammaSUN N (polyHeatFlowAmb N k p t) U / polyHeatFlow N k p t U ∂μ) := by
    have hpt : (fun U : SUN N => dE t U) =
        fun U => laplacianAmbient N Ht U.1 * Gt U.1 + laplacianAmbient N Ht U.1 := by
      funext U
      dsimp only [dE, Gt]
      have hHt_eqU : Ht U.1 = polyHeatFlow N k p t U := hHt_eq U
      have hLHtU : laplacianSUN N Ht U = laplacianSUN N (polyHeatFlowAmb N k p t) U := hLHt U
      change laplacianSUN N (polyHeatFlowAmb N k p t) U * (Real.log (polyHeatFlow N k p t U) + 1) =
        laplacianSUN N Ht U * Real.log (Ht U.1) + laplacianSUN N Ht U
      rw [hLHtU, hHt_eqU]
      ring
    have hint_a : Integrable (fun U : SUN N => laplacianAmbient N Ht U.1 * Gt U.1) μ :=
      integrable_of_continuous_sun
        ((continuous_comp_sun (contDiff_laplacianAmbient hHt3
          (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 3)).continuous).mul
          (continuous_comp_sun hGt1.continuous))
    have hint_b : Integrable (fun U : SUN N => laplacianAmbient N Ht U.1) μ :=
      integrable_of_continuous_sun
        (continuous_comp_sun (contDiff_laplacianAmbient hHt3
          (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 3)).continuous)
    rw [hpt, integral_add hint_a hint_b, integral_laplacianAmbient_eq_zero (hHt3.of_le (by norm_num)),
      add_zero, integral_laplacianAmbient_mul (hHt3.of_le (by norm_num)) hGt1]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    have hH_exp : Ht = fun M => Real.exp (Gt M) := funext fun M => (Real.exp_log (hHt_pos M)).symm
    have hD_rel : ∀ a : GellMannIndex N,
        leftDerivSUN N a Ht U.1 = Ht U.1 * leftDerivSUN N a Gt U.1 := by
      intro a
      conv_lhs => rw [hH_exp]
      change leftDerivMat (gellMann N a) (fun W => Real.exp (Gt W)) U.1 = _
      rw [leftDerivMat_exp (gellMann N a) hGt1 U.1]
      dsimp only [Gt]
      rw [Real.exp_log (hHt_pos U.1)]
      rfl
    change gammaAmbient N Ht Gt U.1 =
      gammaSUN N (polyHeatFlowAmb N k p t) U / polyHeatFlow N k p t U
    unfold gammaSUN gammaAmbient
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hHt_eqU : Ht U.1 = polyHeatFlow N k p t U := hHt_eq U
    have hDHtU : leftDerivSUN N a Ht U.1 = leftDerivSUN N a (polyHeatFlowAmb N k p t) U.1 := hDHt a U
    rw [← hHt_eqU, ← hDHtU, hD_rel a]
    have hne : Ht U.1 ≠ 0 := (hHt_pos U.1).ne'
    field_simp [hne]
  rwa [hInt_dE] at hE_d0

/-- Sharp dimensional Fisher-information dissipation along `polyHeatFlow`:
    `I'(t) ≤ -2 λ_Lich(N) I(t)` for every `t > 0`. -/
lemma hasDerivAt_sunFisher_polyHeatFlow {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (p : PolyDegLe N k)
    {m₀ : ℝ} (hm₀_pos : 0 < m₀)
    (hm₀_le : ∀ t : ℝ, 0 ≤ t → ∀ U : SUN N, m₀ ≤ polyHeatFlow N k p t U)
    {t : ℝ} (ht : 0 < t) :
    let I : ℝ → ℝ := fun s =>
      ∫ U : SUN N, gammaSUN N (polyHeatFlowAmb N k p s) U / polyHeatFlow N k p s U
        ∂(SUNHaar.sunHaarMeasure N)
    ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * sharpSUNLSIConst N * I t := by
  let μ := SUNHaar.sunHaarMeasure N
  have hpos_t : ∀ s : ℝ, 0 ≤ s → ∀ U : SUN N, 0 < polyHeatFlow N k p s U :=
    fun s hs U => lt_of_lt_of_le hm₀_pos (hm₀_le s hs U)
  have hcont_h := continuous_polyHeatFlow_prod N k p
  obtain ⟨hcont_Dh, hcont_Lh, hcont_DLh, hcont_gam⟩ := continuous_polyHeatFlow_derivs N k p
  set δ : ℝ := t / 2
  have hδ : 0 < δ := half_pos ht
  have hball_sub : Metric.ball t δ ⊆ Set.Icc (t / 2) (3 * t / 2) := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    dsimp only [δ] at hs
    constructor <;> linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
  have hcomp : IsCompact (Set.Icc (t / 2) (3 * t / 2) ×ˢ (Set.univ : Set (SUN N))) :=
    isCompact_Icc.prod isCompact_univ
  let dI : ℝ → SUN N → ℝ := fun s U =>
    -(laplacianSUN N (polyHeatFlowAmb N k p s) U) *
        (gammaSUN N (polyHeatFlowAmb N k p s) U / (polyHeatFlow N k p s U) ^ 2) +
      2 * (gammaAmbient N (polyHeatFlowAmb N k p s)
        (laplacianAmbient N (polyHeatFlowAmb N k p s)) U.1 / polyHeatFlow N k p s U)
  have hcont_gamHLH : Continuous (fun q : ℝ × SUN N =>
      gammaAmbient N (polyHeatFlowAmb N k p q.1)
        (laplacianAmbient N (polyHeatFlowAmb N k p q.1)) q.2.1) := by
    unfold gammaAmbient
    exact continuous_finsetSum _ fun a _ => (hcont_Dh a).mul (hcont_DLh a)
  have hdI_cont : ContinuousOn (fun q : ℝ × SUN N => dI q.1 q.2)
      (Set.Icc (t / 2) (3 * t / 2) ×ˢ Set.univ) :=
    (hcont_Lh.continuousOn.neg.mul
      (hcont_gam.continuousOn.div (hcont_h.continuousOn.pow 2)
        fun q hq => pow_ne_zero 2 (hpos_t q.1 (by linarith [hq.1.1, ht]) q.2).ne')).add
      (continuousOn_const.mul
        (hcont_gamHLH.continuousOn.div hcont_h.continuousOn
          fun q hq => (hpos_t q.1 (by linarith [hq.1.1, ht]) q.2).ne'))
  obtain ⟨M_I, hM_I⟩ := hcomp.exists_bound_of_continuousOn hdI_cont
  have hcont_h_s : ∀ s : ℝ, Continuous (fun U : SUN N => polyHeatFlow N k p s U) := fun s =>
    continuous_comp_sun (contDiff_polyHeatFlowAmb N k p s 0).continuous
  have hcont_Dh_s : ∀ (s : ℝ) (a : GellMannIndex N),
      Continuous (fun U : SUN N => leftDerivSUN N a (polyHeatFlowAmb N k p s) U.1) := fun s a =>
    continuous_comp_sun (contDiff_leftDerivSUN a (contDiff_polyHeatFlowAmb N k p s 1)
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hcont_gam_s : ∀ s : ℝ, Continuous (fun U : SUN N =>
      gammaSUN N (polyHeatFlowAmb N k p s) U) := fun s => by
    unfold gammaSUN gammaAmbient
    exact continuous_finsetSum _ fun a _ => (hcont_Dh_s s a).mul (hcont_Dh_s s a)
  have hslice_cont : ∀ s : ℝ, 0 ≤ s → Continuous (fun U : SUN N =>
      gammaSUN N (polyHeatFlowAmb N k p s) U / polyHeatFlow N k p s U) := fun s hs =>
    (hcont_gam_s s).div (hcont_h_s s) (fun U => (hpos_t s hs U).ne')
  have hcont_Lh_t : Continuous (fun U : SUN N => laplacianSUN N (polyHeatFlowAmb N k p t) U) :=
    continuous_comp_sun (contDiff_laplacianAmbient (contDiff_polyHeatFlowAmb N k p t 2)
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
  have hcont_DLh_t : ∀ a : GellMannIndex N, Continuous (fun U : SUN N =>
      leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p t)) U.1) := fun a =>
    continuous_comp_sun (contDiff_leftDerivSUN a
      (contDiff_laplacianAmbient (contDiff_polyHeatFlowAmb N k p t 3)
        (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hcont_gamHLH_t : Continuous (fun U : SUN N =>
      gammaAmbient N (polyHeatFlowAmb N k p t)
        (laplacianAmbient N (polyHeatFlowAmb N k p t)) U.1) := by
    unfold gammaAmbient
    exact continuous_finsetSum _ fun a _ => (hcont_Dh_s t a).mul (hcont_DLh_t a)
  have hdI_t_cont : Continuous (fun U : SUN N => dI t U) :=
    (hcont_Lh_t.neg.mul
      ((hcont_gam_s t).div ((hcont_h_s t).pow 2)
        fun U => pow_ne_zero 2 (hpos_t t ht.le U).ne')).add
      (continuous_const.mul
        (hcont_gamHLH_t.div (hcont_h_s t) fun U => (hpos_t t ht.le U).ne'))
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s U => gammaSUN N (polyHeatFlowAmb N k p s) U / polyHeatFlow N k p s U)
    (F' := dI)
    (x₀ := t) (bound := fun _ => M_I) (s := Metric.ball t δ) (Metric.ball_mem_nhds t hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs =>
      (hslice_cont s (by linarith [(hball_sub hs).1])).aestronglyMeasurable)
    (integrable_of_continuous_sun (hslice_cont t ht.le))
    hdI_t_cont.aestronglyMeasurable
    (ae_of_all _ fun U s hs => hM_I (s, U) ⟨hball_sub hs, Set.mem_univ U⟩)
    (integrable_const M_I)
    (ae_of_all _ fun U s hs => by
      have hs0 : 0 ≤ s := by linarith [(hball_sub hs).1]
      have hpos_sU : 0 < polyHeatFlow N k p s U := hpos_t s hs0 U
      have hd_h := hasDerivAt_polyHeatFlow N k p s U
      have hd_gam : HasDerivAt (fun r => gammaSUN N (polyHeatFlowAmb N k p r) U)
          (2 * gammaAmbient N (polyHeatFlowAmb N k p s)
            (laplacianAmbient N (polyHeatFlowAmb N k p s)) U.1) s := by
        unfold gammaSUN gammaAmbient
        have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (GellMannIndex N))) fun a _ =>
          (hasDerivAt_leftDerivSUN_polyHeatFlow N k p a s U).fun_mul
            (hasDerivAt_leftDerivSUN_polyHeatFlow N k p a s U)
        have heq :
            (∑ a : GellMannIndex N,
              (leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p s)) U.1 *
                  leftDerivSUN N a (polyHeatFlowAmb N k p s) U.1 +
                leftDerivSUN N a (polyHeatFlowAmb N k p s) U.1 *
                  leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p s)) U.1)) =
            2 * ∑ a : GellMannIndex N,
              leftDerivSUN N a (polyHeatFlowAmb N k p s) U.1 *
                leftDerivSUN N a (laplacianAmbient N (polyHeatFlowAmb N k p s)) U.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rwa [heq] at hsum
      have hd_div := hd_gam.div hd_h hpos_sU.ne'
      have hrew :
          ((2 * gammaAmbient N (polyHeatFlowAmb N k p s)
              (laplacianAmbient N (polyHeatFlowAmb N k p s)) U.1) * polyHeatFlow N k p s U -
            gammaSUN N (polyHeatFlowAmb N k p s) U *
              laplacianSUN N (polyHeatFlowAmb N k p s) U) / (polyHeatFlow N k p s U) ^ 2 =
          dI s U := by
        dsimp only [dI]
        field_simp [hpos_sU.ne']
        ring
      rwa [hrew] at hd_div)
  refine ⟨∫ U : SUN N, dI t U ∂μ, hkey.2, ?_⟩
  obtain ⟨hHt3, hHt_pos, hHt_eq, hDHt, hLHt, hDLHt⟩ :=
    polyHeatFlow_clamp_props N k p hm₀_pos (hm₀_le t ht.le)
  let Ht : (Fin N → Fin N → ℂ) → ℝ := fun M => smoothPositiveClamp m₀ (polyHeatFlowAmb N k p t M)
  let Gt : (Fin N → Fin N → ℂ) → ℝ := fun M => Real.log (Ht M)
  have hdI_eq : ∫ U : SUN N, dI t U ∂μ =
      -2 * ∫ U : SUN N, Ht U.1 * gamma2SUN N Gt U ∂μ := by
    rw [← sun_fisher_dissipation_identity hHt3 hHt_pos]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [dI]
    have hHt_val : smoothPositiveClamp m₀ (polyHeatFlowAmb N k p t U.1) = polyHeatFlow N k p t U :=
      hHt_eq U
    have hgam_eq : gammaSUN N (fun M => smoothPositiveClamp m₀ (polyHeatFlowAmb N k p t M)) U =
        gammaSUN N (polyHeatFlowAmb N k p t) U := by
      unfold gammaSUN gammaAmbient
      exact Finset.sum_congr rfl fun a _ => by rw [hDHt a U]
    have hgamL_eq :
        gammaAmbient N (fun M => smoothPositiveClamp m₀ (polyHeatFlowAmb N k p t M))
          (laplacianAmbient N (fun M => smoothPositiveClamp m₀ (polyHeatFlowAmb N k p t M))) U.1 =
        gammaAmbient N (polyHeatFlowAmb N k p t) (laplacianAmbient N (polyHeatFlowAmb N k p t)) U.1 := by
      unfold gammaAmbient
      exact Finset.sum_congr rfl fun a _ => by rw [hDHt a U, hDLHt a U]
    rw [hHt_val, hLHt U, hgam_eq, hgamL_eq]
  have hI_eq : ∫ U : SUN N, Ht U.1 * gammaSUN N Gt U ∂μ =
      ∫ U : SUN N, gammaSUN N (polyHeatFlowAmb N k p t) U / polyHeatFlow N k p t U ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    have hGt1 : ContDiff ℝ 1 Gt := (hHt3.of_le (by norm_num)).log fun M => (hHt_pos M).ne'
    have hH_exp : Ht = fun M => Real.exp (Gt M) := funext fun M => (Real.exp_log (hHt_pos M)).symm
    have hD_rel : ∀ a : GellMannIndex N,
        leftDerivSUN N a Ht U.1 = Ht U.1 * leftDerivSUN N a Gt U.1 := by
      intro a
      conv_lhs => rw [hH_exp]
      change leftDerivMat (gellMann N a) (fun W => Real.exp (Gt W)) U.1 = _
      rw [leftDerivMat_exp (gellMann N a) hGt1 U.1]
      dsimp only [Gt]
      rw [Real.exp_log (hHt_pos U.1)]
      rfl
    unfold gammaSUN gammaAmbient
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hHt_eqU : Ht U.1 = polyHeatFlow N k p t U := hHt_eq U
    have hDHtU : leftDerivSUN N a Ht U.1 = leftDerivSUN N a (polyHeatFlowAmb N k p t) U.1 := hDHt a U
    rw [← hHt_eqU, ← hDHtU, hD_rel a]
    have hne : Ht U.1 ≠ 0 := (hHt_pos U.1).ne'
    field_simp [hne]
  rw [hdI_eq]
  have hsharp := integral_h_gamma2_log_ge_sharp hN hHt3 hHt_pos
  rw [hI_eq] at hsharp
  linarith

/-- **Sharp `SU(N)` Haar Log-Sobolev Inequality for strictly positive polynomials `p : PolyDegLe N k`**
    obtained unconditionally by integrating along the exact finite-dimensional spectral heat flow
    `polyHeatFlow N k p`. -/
theorem sunHaar_lsi_pos_poly {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (p : PolyDegLe N k)
    (hp_pos : ∀ U : SUN N, 0 < evalPoly p U.1) :
    sunEntropy N (fun U : SUN N => evalPoly p U.1) ≤
      (1 / (2 * sharpSUNLSIConst N)) *
        ∫ U : SUN N, gammaSUN N (evalPoly p) U / evalPoly p U.1 ∂(SUNHaar.sunHaarMeasure N) := by
  let μ := SUNHaar.sunHaarMeasure N
  set κ : ℝ := sharpSUNLSIConst N
  have hκ_pos : 0 < κ := sharpSUNLSIConst_pos hN
  obtain ⟨m₀, hm₀_pos, hm₀_le⟩ := polyHeatFlow_exists_pos_lower_bound N k p hp_pos
  have hpos_t : ∀ t : ℝ, 0 ≤ t → ∀ U : SUN N, 0 < polyHeatFlow N k p t U :=
    fun t ht U => lt_of_lt_of_le hm₀_pos (hm₀_le t ht U)
  set m_p : ℝ := ∫ V : SUN N, evalPoly p V.1 ∂μ
  let E : ℝ → ℝ := fun t => sunEntropy N (polyHeatFlow N k p t)
  let I : ℝ → ℝ := fun t =>
    ∫ U : SUN N, gammaSUN N (polyHeatFlowAmb N k p t) U / polyHeatFlow N k p t U ∂μ
  have hcont_h := continuous_polyHeatFlow_prod N k p
  have hcont_gam := (continuous_polyHeatFlow_derivs N k p).2.2.2
  have hE_cont : ContinuousOn E (Set.Ici (0 : ℝ)) := by
    intro t ht
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (t + 1) ×ˢ (Set.univ : Set (SUN N))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (Real.continuous_mul_log.comp hcont_h).continuousOn
    have h1 : ContinuousOn (fun s : ℝ =>
        ∫ U : SUN N, polyHeatFlow N k p s U * Real.log (polyHeatFlow N k p s U) ∂μ)
        (Set.Icc 0 (t + 1)) := by
      refine continuousOn_of_dominated (bound := fun _ => M)
        (fun s _ => (Real.continuous_mul_log.comp
          (hcont_h.comp (show Continuous (fun U : SUN N => (s, U)) from
            continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (fun s hs => ae_of_all _ fun U => hM (s, U) ⟨hs, Set.mem_univ U⟩)
        (integrable_const M)
        (ae_of_all _ fun U =>
          (Real.continuous_mul_log.comp
            (hcont_h.comp (show Continuous (fun s : ℝ => (s, U)) from
              continuous_id.prodMk continuous_const))).continuousOn)
    have hE_eq : E = fun s =>
        (∫ U : SUN N, polyHeatFlow N k p s U * Real.log (polyHeatFlow N k p s U) ∂μ) -
          m_p * Real.log m_p := funext fun s => by
      unfold E sunEntropy; rw [integral_polyHeatFlow hN k p s]
    have hE_Icc : ContinuousOn E (Set.Icc 0 (t + 1)) := by
      rw [hE_eq]; exact h1.sub continuousOn_const
    have hmem : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici (0 : ℝ)] t := by
      have hlt : Set.Iio (t + 1) ∈ 𝓝 t := Iio_mem_nhds (by linarith)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) hlt) ?_
      intro s ⟨hs1, hs2⟩; exact ⟨hs1, hs2.le⟩
    exact (hE_Icc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have hI_cont : ContinuousOn I (Set.Ici (0 : ℝ)) := by
    intro t ht
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (t + 1) ×ˢ (Set.univ : Set (SUN N))) :=
      isCompact_Icc.prod isCompact_univ
    have hdiv_cont : ContinuousOn
        (fun q : ℝ × SUN N => gammaSUN N (polyHeatFlowAmb N k p q.1) q.2 / polyHeatFlow N k p q.1 q.2)
        (Set.Icc 0 (t + 1) ×ˢ Set.univ) :=
      hcont_gam.continuousOn.div hcont_h.continuousOn fun q hq => (hpos_t q.1 hq.1.1 q.2).ne'
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hdiv_cont
    have hI_Icc : ContinuousOn I (Set.Icc 0 (t + 1)) := by
      refine continuousOn_of_dominated (bound := fun _ => M)
        (fun s hs =>
          ((hcont_gam.comp (show Continuous (fun U : SUN N => (s, U)) from
              continuous_const.prodMk continuous_id)).div
            (hcont_h.comp (show Continuous (fun U : SUN N => (s, U)) from
              continuous_const.prodMk continuous_id))
            (fun U => (hpos_t s hs.1 U).ne')).aestronglyMeasurable)
        (fun s hs => ae_of_all _ fun U => hM (s, U) ⟨hs, Set.mem_univ U⟩)
        (integrable_const M)
        (ae_of_all _ fun U =>
          (hcont_gam.comp (show Continuous (fun s : ℝ => (s, U)) from
              continuous_id.prodMk continuous_const)).continuousOn.div
            (hcont_h.comp (show Continuous (fun s : ℝ => (s, U)) from
              continuous_id.prodMk continuous_const)).continuousOn
            (fun s hs => (hpos_t s hs.1 U).ne'))
    have hmem : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici (0 : ℝ)] t := by
      have hlt : Set.Iio (t + 1) ∈ 𝓝 t := Iio_mem_nhds (by linarith)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) hlt) ?_
      intro s ⟨hs1, hs2⟩; exact ⟨hs1, hs2.le⟩
    exact (hI_Icc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem
  -- Grönwall + FTC on `[ε, T]` for `0 < ε ≤ T`, then `T → ∞`, then `ε → 0⁺`.
  have hbound_eps : ∀ ε : ℝ, 0 < ε → E ε ≤ I ε / (2 * κ) := by
    intro ε hε
    let Φ : ℝ → ℝ := fun t => Real.exp (2 * κ * t) * I t
    have hΦ_anti : AntitoneOn Φ (Set.Ici ε) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici ε)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hI_cont.mono fun t ht => le_trans hε.le ht))
        (fun t ht => by
          have ht_pos : 0 < t := lt_of_lt_of_le hε (interior_subset ht)
          obtain ⟨I', hId, _⟩ := hasDerivAt_sunFisher_polyHeatFlow hN k p hm₀_pos hm₀_le ht_pos
          have he : HasDerivAt (fun s => Real.exp (2 * κ * s)) (Real.exp (2 * κ * t) * (2 * κ)) t := by
            simpa using ((hasDerivAt_id' t).const_mul (2 * κ)).exp
          exact (he.fun_mul hId).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht_pos : 0 < t := lt_of_lt_of_le hε (interior_subset ht)
          obtain ⟨I', hId, hIle⟩ := hasDerivAt_sunFisher_polyHeatFlow hN k p hm₀_pos hm₀_le ht_pos
          have he : HasDerivAt (fun s => Real.exp (2 * κ * s)) (Real.exp (2 * κ * t) * (2 * κ)) t := by
            simpa using ((hasDerivAt_id' t).const_mul (2 * κ)).exp
          dsimp only [Φ]
          rw [(he.fun_mul hId).deriv]
          have hfac : Real.exp (2 * κ * t) * (2 * κ) * I t + Real.exp (2 * κ * t) * I' =
              Real.exp (2 * κ * t) * (2 * κ * I t + I') := by ring
          rw [hfac]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
    have hgron : ∀ t ≥ ε, I t ≤ I ε * Real.exp (-2 * κ * (t - ε)) := by
      intro t ht
      have hle := hΦ_anti (Set.mem_Ici.mpr le_rfl) ht ht
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * κ * t)).le
      have hlhs : Real.exp (-2 * κ * t) * Φ t = I t := by
        dsimp only [Φ]; rw [← mul_assoc, ← Real.exp_add]; simp
      have hrhs : Real.exp (-2 * κ * t) * Φ ε = I ε * Real.exp (-2 * κ * (t - ε)) := by
        dsimp only [Φ]
        have he : Real.exp (-2 * κ * t) * Real.exp (2 * κ * ε) = Real.exp (-2 * κ * (t - ε)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-2 * κ * t) * (Real.exp (2 * κ * ε) * I ε)
            = I ε * (Real.exp (-2 * κ * t) * Real.exp (2 * κ * ε)) := by ring
          _ = I ε * Real.exp (-2 * κ * (t - ε)) := by rw [he]
      rw [hlhs, hrhs] at hmul
      exact hmul
    have hT_bound : ∀ T ≥ ε, E ε - I ε / (2 * κ) ≤ E T := by
      intro T hT
      have hI_ivl : IntervalIntegrable (fun t => -I t) volume ε T :=
        (hI_cont.neg.mono (by
          rw [Set.uIcc_of_le hT]; intro t ht; exact le_trans hε.le ht.1)).intervalIntegrable
      have hftc : ∫ t in ε..T, -I t = E T - E ε := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) hI_ivl
        rw [Set.uIcc_of_le hT] at hx
        exact hasDerivAt_sunEntropy_polyHeatFlow hN k p hm₀_pos hm₀_le (lt_of_lt_of_le hε hx.1)
      have hsub_eq : E ε - E T = ∫ t in ε..T, I t := by
        rw [intervalIntegral.integral_neg] at hftc
        linarith
      have hI_ivl' : IntervalIntegrable I volume ε T :=
        (hI_cont.mono (by rw [Set.uIcc_of_le hT]; intro t ht; exact le_trans hε.le ht.1)).intervalIntegrable
      have hexp_ivl : IntervalIntegrable (fun t => I ε * Real.exp (-2 * κ * (t - ε))) volume ε T :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable ε T
      have hmono := intervalIntegral.integral_mono_on hT hI_ivl' hexp_ivl (fun t ht => hgron t ht.1)
      have hcalc : ∫ t in ε..T, I ε * Real.exp (-2 * κ * (t - ε)) =
          I ε * ((1 - Real.exp (-2 * κ * (T - ε))) / (2 * κ)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hderiv : ∀ x ∈ Set.uIcc ε T,
            HasDerivAt (fun t => -Real.exp (-2 * κ * (t - ε)) / (2 * κ))
              (Real.exp (-2 * κ * (x - ε))) x := by
          intro x _
          have h1 : HasDerivAt (fun t => -2 * κ * (t - ε)) (-2 * κ) x := by
            simpa using ((hasDerivAt_id x).sub_const ε).const_mul (-2 * κ)
          have h2 := (h1.exp.neg).div_const (2 * κ)
          have hne : 2 * κ ≠ 0 := by positivity
          convert h2 using 1
          field_simp [hne]
        have hivl : IntervalIntegrable (fun t => Real.exp (-2 * κ * (t - ε))) volume ε T :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable ε T
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hivl]
        simp only [sub_self, mul_zero, Real.exp_zero]
        ring
      have hIeps_nn : 0 ≤ I ε := integral_nonneg fun U =>
        div_nonneg (Finset.sum_nonneg fun a _ => mul_self_nonneg _) (hpos_t ε hε.le U).le
      have hfrac_le : (1 - Real.exp (-2 * κ * (T - ε))) / (2 * κ) ≤ 1 / (2 * κ) :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * κ * (T - ε))]) (by positivity)
      have hle : E ε - E T ≤ I ε / (2 * κ) := by
        rw [hsub_eq]
        calc ∫ t in ε..T, I t
            ≤ ∫ t in ε..T, I ε * Real.exp (-2 * κ * (t - ε)) := hmono
          _ = I ε * ((1 - Real.exp (-2 * κ * (T - ε))) / (2 * κ)) := hcalc
          _ ≤ I ε * (1 / (2 * κ)) := mul_le_mul_of_nonneg_left hfrac_le hIeps_nn
          _ = I ε / (2 * κ) := by ring
      linarith
    have hlim := ge_of_tendsto (sunEntropy_polyHeatFlow_tendsto_zero hN k p)
      (Filter.eventually_atTop.mpr ⟨ε, hT_bound⟩)
    linarith
  have hE0_le : E 0 ≤ I 0 / (2 * κ) := by
    have hEv : Filter.Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 (E 0)) :=
      (hE_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hIv : Filter.Tendsto (fun t => I t / (2 * κ)) (𝓝[>] (0 : ℝ)) (𝓝 (I 0 / (2 * κ))) :=
      ((hI_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).div_const (2 * κ)
    exact le_of_tendsto_of_tendsto hEv hIv
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => hbound_eps ε hε)
  have hE0_eq : E 0 = sunEntropy N (fun U : SUN N => evalPoly p U.1) := by
    unfold E
    congr 1
    funext U
    exact polyHeatFlow_zero N k p U
  have hI0_eq : I 0 = ∫ U : SUN N, gammaSUN N (evalPoly p) U / evalPoly p U.1 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    have hgam : gammaSUN N (polyHeatFlowAmb N k p 0) U = gammaSUN N (evalPoly p) U := by
      unfold gammaSUN gammaAmbient
      refine Finset.sum_congr rfl fun a _ => ?_
      have hD := leftDerivMat_eq_of_eq_on_SUN (gellMann N a) (gellMann_isInsuN N a)
        (contDiff_polyHeatFlowAmb N k p 0 1) (contDiff_evalPoly 1 p) (polyHeatFlow_zero N k p) U
      exact congrArg (fun x => x * x) hD
    exact congrArg₂ (· / ·) hgam (polyHeatFlow_zero N k p U)
  rw [hE0_eq, hI0_eq, div_eq_inv_mul, ← one_div] at hE0_le
  exact hE0_le

/-- Continuity of single-link relative entropy under `g² + ε²` regularization as `ε → 0⁺`. -/
lemma sunEntropy_tendsto_add_sq {N : ℕ} {g : SUN N → ℝ} (hg : Continuous g) :
    Filter.Tendsto
      (fun ε : ℝ => sunEntropy N (fun U => (g U) ^ 2 + ε ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (sunEntropy N (fun U => (g U) ^ 2))) := by
  let μ := SUNHaar.sunHaarMeasure N
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (SUN N))) :=
    isCompact_Icc.prod isCompact_univ
  have hcont_f : Continuous (fun q : ℝ × SUN N => (g q.2) ^ 2 + q.1 ^ 2) :=
    ((hg.comp continuous_snd).pow 2).add (continuous_fst.pow 2)
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn
    (Real.continuous_mul_log.comp hcont_f).continuousOn
  obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn hcont_f.continuousOn
  have h1 : ContinuousOn
      (fun ε : ℝ => ∫ U : SUN N, ((g U) ^ 2 + ε ^ 2) * Real.log ((g U) ^ 2 + ε ^ 2) ∂μ)
      (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_of_dominated (bound := fun _ => M1)
      (fun ε _ => (Real.continuous_mul_log.comp ((hg.pow 2).add continuous_const)).aestronglyMeasurable)
      (fun ε hε => ae_of_all _ fun U => hM1 (ε, U) ⟨hε, Set.mem_univ U⟩)
      (integrable_const M1)
      (ae_of_all _ fun U =>
        (Real.continuous_mul_log.comp (continuous_const.add (continuous_id.pow 2))).continuousOn)
  have h2 : ContinuousOn
      (fun ε : ℝ => ∫ U : SUN N, ((g U) ^ 2 + ε ^ 2) ∂μ) (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_of_dominated (bound := fun _ => M2)
      (fun ε _ => ((hg.pow 2).add continuous_const).aestronglyMeasurable)
      (fun ε hε => ae_of_all _ fun U => hM2 (ε, U) ⟨hε, Set.mem_univ U⟩)
      (integrable_const M2)
      (ae_of_all _ fun U => (continuous_const.add (continuous_id.pow 2)).continuousOn)
  have hEnt_cont : ContinuousOn
      (fun ε : ℝ => sunEntropy N (fun U => (g U) ^ 2 + ε ^ 2)) (Set.Icc (0 : ℝ) 1) :=
    h1.sub (Real.continuous_mul_log.comp_continuousOn h2)
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds zero_lt_one
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) hmem) ?_
    intro ε ⟨hε1, hε2⟩
    exact ⟨hε1.le, hε2.le⟩
  have ht := (hEnt_cont 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hnhds
  change Filter.Tendsto (fun ε : ℝ => sunEntropy N (fun U => (g U) ^ 2 + ε ^ 2))
    (𝓝[>] (0 : ℝ)) (𝓝 (sunEntropy N (fun U => (g U) ^ 2 + (0 : ℝ) ^ 2))) at ht
  simpa only [zero_pow two_ne_zero, add_zero] using ht

/-- **Sharp `SU(N)` Haar Log-Sobolev Inequality on ALL degree-`≤ k` polynomials `PolyDegLe N k`**
    (covering possibly vanishing polynomials via `p² + ε²` regularization). -/
theorem sunHaar_lsi_poly {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (p : PolyDegLe N k) :
    sunEntropy N (fun U : SUN N => (evalPoly p U.1) ^ 2) ≤
      (2 / sharpSUNLSIConst N) *
        ∫ U : SUN N, gammaSUN N (evalPoly p) U ∂(SUNHaar.sunHaarMeasure N) := by
  let μ := SUNHaar.sunHaarMeasure N
  set κ : ℝ := sharpSUNLSIConst N
  have hκ_pos : 0 < κ := sharpSUNLSIConst_pos hN
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      sunEntropy N (fun U : SUN N => (evalPoly p U.1) ^ 2 + ε ^ 2) ≤
        (2 / κ) * ∫ U : SUN N, gammaSUN N (evalPoly p) U ∂μ := by
    intro ε hε
    have hp_deg : p.1.totalDegree ≤ k :=
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.2
    have hq_deg : (p.1 * p.1 + MvPolynomial.C (ε ^ 2)).totalDegree ≤ 2 * k := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    let q : PolyDegLe N (2 * k) :=
      ⟨p.1 * p.1 + MvPolynomial.C (ε ^ 2),
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hq_deg⟩
    have hq_ev : ∀ M : Fin N → Fin N → ℂ, evalPoly q M = (evalPoly p M) ^ 2 + ε ^ 2 := by
      intro M
      simp only [q, evalPoly, evalMvPoly, map_add, map_mul, MvPolynomial.eval_C, sq]
    have hq_pos : ∀ U : SUN N, 0 < evalPoly q U.1 := fun U => by
      rw [hq_ev U.1]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
    have hlsi := sunHaar_lsi_pos_poly hN (2 * k) q hq_pos
    have hq_ent : (fun U : SUN N => evalPoly q U.1) =
        fun U => (evalPoly p U.1) ^ 2 + ε ^ 2 := funext fun U => hq_ev U.1
    rw [hq_ent] at hlsi
    have hDq : ∀ (a : GellMannIndex N) (M : Fin N → Fin N → ℂ),
        leftDerivSUN N a (evalPoly q) M = 2 * evalPoly p M * leftDerivSUN N a (evalPoly p) M := by
      intro a M
      have hfn : evalPoly q = fun W => (evalPoly p W) ^ 2 + ε ^ 2 := funext hq_ev
      rw [hfn]
      change leftDerivMat (gellMann N a) (fun W => (evalPoly p W) ^ 2 + ε ^ 2) M = _
      rw [leftDerivMat_add (gellMann N a) ((contDiff_evalPoly 1 p).pow 2) contDiff_const M,
        leftDerivMat_sq (gellMann N a) (contDiff_evalPoly 1 p) M]
      have h0 : leftDerivMat (gellMann N a) (fun _ : Fin N → Fin N → ℂ => ε ^ 2) M = 0 := by
        unfold leftDerivMat; rw [fderiv_const_apply]; rfl
      rw [h0, add_zero]
      rfl
    have hgam_le : ∀ U : SUN N,
        gammaSUN N (evalPoly q) U / evalPoly q U.1 ≤ 4 * gammaSUN N (evalPoly p) U := by
      intro U
      have hgam_eq : gammaSUN N (evalPoly q) U =
          4 * (evalPoly p U.1) ^ 2 * gammaSUN N (evalPoly p) U := by
        unfold gammaSUN gammaAmbient
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hDq a U.1]; ring
      rw [hgam_eq, hq_ev U.1]
      have hden_pos : 0 < (evalPoly p U.1) ^ 2 + ε ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
      have hfrac : (evalPoly p U.1) ^ 2 / ((evalPoly p U.1) ^ 2 + ε ^ 2) ≤ 1 :=
        (div_le_one hden_pos).mpr (by linarith [sq_pos_of_pos hε])
      have hgnn : 0 ≤ gammaSUN N (evalPoly p) U :=
        Finset.sum_nonneg fun a _ => mul_self_nonneg _
      calc 4 * (evalPoly p U.1) ^ 2 * gammaSUN N (evalPoly p) U / ((evalPoly p U.1) ^ 2 + ε ^ 2)
          = 4 * ((evalPoly p U.1) ^ 2 / ((evalPoly p U.1) ^ 2 + ε ^ 2)) *
              gammaSUN N (evalPoly p) U := by ring
        _ ≤ 4 * 1 * gammaSUN N (evalPoly p) U :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by norm_num)) hgnn
        _ = 4 * gammaSUN N (evalPoly p) U := by ring
    have hint_q : Integrable (fun U : SUN N => gammaSUN N (evalPoly q) U / evalPoly q U.1) μ :=
      integrable_of_continuous_sun
        ((continuous_comp_sun (contDiff_gammaAmbient (contDiff_evalPoly 1 q)
          (contDiff_evalPoly 1 q) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).div
          (continuous_comp_sun (contDiff_evalPoly 0 q).continuous) fun U => (hq_pos U).ne')
    have hint_p : Integrable (fun U : SUN N => gammaSUN N (evalPoly p) U) μ :=
      integrable_of_continuous_sun
        (continuous_comp_sun (contDiff_gammaAmbient (contDiff_evalPoly 1 p)
          (contDiff_evalPoly 1 p) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous)
    have hint_mono :
        ∫ U : SUN N, gammaSUN N (evalPoly q) U / evalPoly q U.1 ∂μ ≤
          4 * ∫ U : SUN N, gammaSUN N (evalPoly p) U ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hint_q (hint_p.const_mul 4) hgam_le
    calc sunEntropy N (fun U => (evalPoly p U.1) ^ 2 + ε ^ 2)
        ≤ (1 / (2 * κ)) * ∫ U : SUN N, gammaSUN N (evalPoly q) U / evalPoly q U.1 ∂μ := hlsi
      _ ≤ (1 / (2 * κ)) * (4 * ∫ U : SUN N, gammaSUN N (evalPoly p) U ∂μ) :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = (2 / κ) * ∫ U : SUN N, gammaSUN N (evalPoly p) U ∂μ := by
          field_simp [hκ_pos.ne']; ring
  exact le_of_tendsto
    (sunEntropy_tendsto_add_sq (continuous_comp_sun (contDiff_evalPoly 0 p).continuous))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => hε_bound ε hε)

/-! ## Stage 4: `C¹`-Controlled Polynomial Approximate Identity `ψ_m` on `SU(N)` -/

/-- Unnormalized polynomial approximate-identity kernel on `SU(N)`:
    `Φ_m(W) = ((3 N + Re Tr W) / (4 N))^m = (1 - ‖W - I‖_F² / (8 N))^m`. -/
def approxIdRaw (N m : ℕ) (W : SUN N) : ℝ :=
  ((3 * (N : ℝ) + (Matrix.trace W.1).re) / (4 * (N : ℝ))) ^ m

/-- Normalization constant `Z_m = ∫ Φ_m dμ_Haar > 0`. -/
def approxIdNorm (N m : ℕ) : ℝ :=
  ∫ W : SUN N, approxIdRaw N m W ∂(SUNHaar.sunHaarMeasure N)

/-- Normalized polynomial approximate identity `ψ_m(W) = Z_m⁻¹ Φ_m(W)`. -/
def approxIdKernel (N m : ℕ) (W : SUN N) : ℝ :=
  (approxIdNorm N m)⁻¹ * approxIdRaw N m W

/-- Right-convolution mollification `f_m(U) = ∫ ψ_m(W) f(U W⁻¹) dμ_Haar(W)`. -/
def mollifySUN (N m : ℕ) (f : SUN N → ℝ) (U : SUN N) : ℝ :=
  ∫ W : SUN N, approxIdKernel N m W * f (U * W⁻¹) ∂(SUNHaar.sunHaarMeasure N)

lemma continuous_re_trace_sun (N : ℕ) :
    Continuous (fun W : SUN N => (Matrix.trace W.1).re) := by
  have htr : (fun W : SUN N => (Matrix.trace W.1).re) =
      fun W => ∑ i : Fin N, (W.1 i i).re := by
    funext W; simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [htr]
  refine continuous_finsetSum _ fun i _ => ?_
  exact Complex.continuous_re.comp
    ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val))

lemma continuous_approxIdRaw (N m : ℕ) : Continuous (approxIdRaw N m) := by
  unfold approxIdRaw
  exact (((continuous_const.add (continuous_re_trace_sun N)).div_const _)).pow m

lemma continuous_approxIdKernel (N m : ℕ) : Continuous (approxIdKernel N m) :=
  continuous_const.mul (continuous_approxIdRaw N m)

lemma abs_re_trace_le_dim {N : ℕ} (W : SUN N) :
    |(Matrix.trace W.1).re| ≤ (N : ℝ) := by
  have htr : (Matrix.trace W.1).re = ∑ i : Fin N, (W.1 i i).re := by
    simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [htr]
  calc |∑ i : Fin N, (W.1 i i).re|
      ≤ ∑ i : Fin N, |(W.1 i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (Complex.abs_re_le_norm (W.1 i i)).trans
          (SUNHaar.entry_norm_le_one_of_mem_specialUnitaryGroup W.2 i i)
    _ = (N : ℝ) := by simp

lemma approxIdRaw_eq_frob {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (W : SUN N) :
    approxIdRaw N m W = (1 - BalabanSmallField.frobNormSq (W.1 - 1) / (8 * (N : ℝ))) ^ m := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold approxIdRaw
  rw [GeodesicWilsonComparison.frobNormSq_sub_one_eq W]
  congr 1
  field_simp [hNne]
  ring

lemma approxIdRaw_bounds {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (W : SUN N) :
    ((1 / 2 : ℝ) ^ m) ≤ approxIdRaw N m W ∧ approxIdRaw N m W ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have habs := abs_re_trace_le_dim W
  have hlo : (1 / 2 : ℝ) ≤ (3 * (N : ℝ) + (Matrix.trace W.1).re) / (4 * (N : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(abs_le.mp habs).1]
  have hhi : (3 * (N : ℝ) + (Matrix.trace W.1).re) / (4 * (N : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(abs_le.mp habs).2]
  unfold approxIdRaw
  refine ⟨pow_le_pow_left₀ (by norm_num) hlo m, ?_⟩
  exact (pow_le_pow_left₀ (by linarith) hhi m).trans (by simp)

lemma approxIdNorm_pos {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : 0 < approxIdNorm N m := by
  have hle := integral_mono (integrable_const ((1 / 2 : ℝ) ^ m))
    (integrable_of_continuous_sun (continuous_approxIdRaw N m))
    (fun W => (approxIdRaw_bounds hN m W).1)
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (by positivity) hle

lemma approxIdKernel_nonneg {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (W : SUN N) :
    0 ≤ approxIdKernel N m W :=
  mul_nonneg (inv_nonneg.mpr (approxIdNorm_pos hN m).le)
    (le_trans (by positivity) (approxIdRaw_bounds hN m W).1)

lemma integral_approxIdKernel {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ∫ W : SUN N, approxIdKernel N m W ∂(SUNHaar.sunHaarMeasure N) = 1 := by
  unfold approxIdKernel
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (approxIdNorm_pos hN m).ne'

lemma approxIdKernel_inv (N m : ℕ) (W : SUN N) :
    approxIdKernel N m W⁻¹ = approxIdKernel N m W := by
  unfold approxIdKernel approxIdRaw
  have htr : (Matrix.trace (W⁻¹).1).re = (Matrix.trace W.1).re := by
    have hval : (W⁻¹).1 = star W.1 := rfl
    rw [hval, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def,
      Complex.conj_re]
  rw [htr]

/-- Alternate convolution form `f_m(U) = ∫ ψ_m(V⁻¹ U) f(V) dV` via Haar bi-invariance and
    inversion invariance. -/
lemma mollifySUN_eq_left_form (N m : ℕ) (f : SUN N → ℝ) (U : SUN N) :
    mollifySUN N m f U =
      ∫ V : SUN N, approxIdKernel N m (V⁻¹ * U) * f V ∂(SUNHaar.sunHaarMeasure N) := by
  unfold mollifySUN
  have h1 : (∫ W : SUN N, approxIdKernel N m W * f (U * W⁻¹) ∂(SUNHaar.sunHaarMeasure N)) =
      ∫ W : SUN N, approxIdKernel N m W⁻¹ * f (U * W) ∂(SUNHaar.sunHaarMeasure N) := by
    have hinv := MeasureTheory.integral_inv_eq_self
      (fun W : SUN N => approxIdKernel N m W * f (U * W⁻¹)) (SUNHaar.sunHaarMeasure N)
    simpa only [inv_inv] using hinv.symm
  rw [h1]
  have h2 : (fun W : SUN N => approxIdKernel N m W⁻¹ * f (U * W)) =
      fun W => approxIdKernel N m W * f (U * W) :=
    funext fun W => by rw [approxIdKernel_inv]
  rw [h2]
  have h3 := MeasureTheory.integral_mul_left_eq_self
    (fun W : SUN N => approxIdKernel N m W * f (U * W)) U⁻¹
    (μ := SUNHaar.sunHaarMeasure N)
  rw [← h3]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only
  have hcancel : U * (U⁻¹ * V) = V := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hinv_eq : approxIdKernel N m (U⁻¹ * V) = approxIdKernel N m (V⁻¹ * U) := by
    rw [← approxIdKernel_inv N m (U⁻¹ * V), mul_inv_rev, inv_inv]
  rw [hcancel, hinv_eq]

/-- Uniform convergence of `mollifySUN N m f` to `f` for every continuous `f : SUN N → ℝ`. -/
lemma mollifySUN_uniform_tendsto {N : ℕ} (hN : 2 ≤ N) {f : SUN N → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ U : SUN N, |mollifySUN N m f U - f U| < ε := by
  let μ := SUNHaar.sunHaarMeasure N
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_le : ∀ U : SUN N, |f U| ≤ B := fun U => by
    have h1 : |f U| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ U (Set.mem_univ U)
    exact h1.trans (le_max_left _ _)
  have hfrob_cont : Continuous (fun W : SUN N => BalabanSmallField.frobNormSq (W.1 - 1)) := by
    have hfun : (fun W : SUN N => BalabanSmallField.frobNormSq (W.1 - 1)) =
        fun W => 2 * ((N : ℝ) - (Matrix.trace W.1).re) :=
      funext fun W => GeodesicWilsonComparison.frobNormSq_sub_one_eq W
    rw [hfun]
    exact continuous_const.mul (continuous_const.sub (continuous_re_trace_sun N))
  have hexists_r₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (W U : SUN N), BalabanSmallField.frobNormSq (W.1 - 1) < r₀ →
        |f (U * W⁻¹) - f U| ≤ ε / 2 := by
    let K : Set (SUN N × SUN N) := {q | ε / 2 ≤ |f (q.1 * q.2⁻¹) - f q.1|}
    have hK_closed : IsClosed K :=
      isClosed_le continuous_const
        (((hf.comp (continuous_fst.mul (continuous_snd.inv))).sub (hf.comp continuous_fst)).abs)
    have hK_comp : IsCompact K := hK_closed.isCompact
    by_cases hKne : K.Nonempty
    · obtain ⟨⟨U₀, W₀⟩, hUW_mem, hUW_min⟩ := hK_comp.exists_isMinOn hKne
        (hfrob_cont.comp continuous_snd).continuousOn
      have hr_pos : 0 < BalabanSmallField.frobNormSq (W₀.1 - 1) := by
        have hnn := BalabanSmallField.frobNormSq_nonneg (W₀.1 - 1)
        by_contra hle
        push Not at hle
        have hzero : BalabanSmallField.frobNormSq (W₀.1 - 1) = 0 := le_antisymm hle hnn
        have hW₀_eq : W₀ = 1 := by
          apply Subtype.ext
          ext i j
          have hsum0 : ∑ a : Fin N, ∑ b : Fin N, ‖(W₀.1 - 1) a b‖ ^ 2 = 0 := hzero
          have hi0 : ∑ b : Fin N, ‖(W₀.1 - 1) i b‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
              Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
          have hij0 : ‖(W₀.1 - 1) i j‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi0 j (Finset.mem_univ j)
          have hsub0 : W₀.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j = 0 :=
            norm_eq_zero.mp (sq_eq_zero_iff.mp hij0)
          exact sub_eq_zero.mp hsub0
        have hcontra : ε / 2 ≤ |f (U₀ * W₀⁻¹) - f U₀| := hUW_mem
        rw [hW₀_eq, inv_one, mul_one, sub_self, abs_zero] at hcontra
        linarith
      refine ⟨min (BalabanSmallField.frobNormSq (W₀.1 - 1)) 1, lt_min hr_pos one_pos,
        min_le_right _ _, fun W U hW => ?_⟩
      by_contra hgt
      push Not at hgt
      have hmem : (U, W) ∈ K := hgt.le
      have hle := hUW_min hmem
      change BalabanSmallField.frobNormSq (W₀.1 - 1) ≤ BalabanSmallField.frobNormSq (W.1 - 1) at hle
      have hlt : BalabanSmallField.frobNormSq (W.1 - 1) <
          BalabanSmallField.frobNormSq (W₀.1 - 1) :=
        lt_of_lt_of_le hW (min_le_left _ _)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      refine ⟨1, one_pos, le_rfl, fun W U _ => ?_⟩
      by_contra hgt
      push Not at hgt
      have hmem : (U, W) ∈ K := hgt.le
      rw [hKne] at hmem
      exact hmem
  obtain ⟨r₀, hr₀_pos, hr₀_le, hr₀_close⟩ := hexists_r₀
  let S_in : Set (SUN N) := {W | BalabanSmallField.frobNormSq (W.1 - 1) < r₀ / 2}
  have hSin_open : IsOpen S_in := isOpen_lt hfrob_cont continuous_const
  have h1_mem : (1 : SUN N) ∈ S_in := by
    change BalabanSmallField.frobNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - 1) < r₀ / 2
    rw [sub_self]
    unfold BalabanSmallField.frobNormSq
    simp [half_pos hr₀_pos]
  have hSin_pos : 0 < μ S_in := hSin_open.measure_pos μ ⟨1, h1_mem⟩
  set c : ℝ := μ.real S_in
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact ENNReal.toReal_pos hSin_pos.ne' (measure_ne_top μ S_in)
  have h16_pos : 0 < 1 - r₀ / (16 * (N : ℝ)) := by
    have h1 : r₀ / (16 * (N : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hN1_r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      nlinarith
    linarith
  have h8_pos : 0 < 1 - r₀ / (8 * (N : ℝ)) := by
    have h1 : r₀ / (8 * (N : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hN1_r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      nlinarith
    linarith
  have hZm_ge : ∀ m : ℕ, c * (1 - r₀ / (16 * (N : ℝ))) ^ m ≤ approxIdNorm N m := by
    intro m
    have hint_raw : Integrable (approxIdRaw N m) μ :=
      integrable_of_continuous_sun (continuous_approxIdRaw N m)
    have hset_le : ∫ W in S_in, approxIdRaw N m W ∂μ ≤ approxIdNorm N m :=
      setIntegral_le_integral hint_raw (ae_of_all _ fun W =>
        le_trans (by positivity) (approxIdRaw_bounds hN1 m W).1)
    have hconst_le : ∫ _W in S_in, (1 - r₀ / (16 * (N : ℝ))) ^ m ∂μ ≤
        ∫ W in S_in, approxIdRaw N m W ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ S_in))
        hint_raw.integrableOn hSin_open.measurableSet fun W hW => ?_
      rw [approxIdRaw_eq_frob hN1 m W]
      refine pow_le_pow_left₀ h16_pos.le ?_ m
      have hW_lt : BalabanSmallField.frobNormSq (W.1 - 1) < r₀ / 2 := hW
      have hdiv : BalabanSmallField.frobNormSq (W.1 - 1) / (8 * (N : ℝ)) ≤
          r₀ / (16 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    rw [setIntegral_const, smul_eq_mul] at hconst_le
    exact hconst_le.trans hset_le
  set q : ℝ := (1 - r₀ / (8 * (N : ℝ))) / (1 - r₀ / (16 * (N : ℝ)))
  have hq_nn : 0 ≤ q := div_nonneg h8_pos.le h16_pos.le
  have hq_lt1 : q < 1 := by
    rw [div_lt_one h16_pos]
    have : r₀ / (16 * (N : ℝ)) < r₀ / (8 * (N : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hpsi_tail : ∀ (m : ℕ) (W : SUN N), r₀ ≤ BalabanSmallField.frobNormSq (W.1 - 1) →
      approxIdKernel N m W ≤ c⁻¹ * q ^ m := by
    intro m W hW
    unfold approxIdKernel
    have hnum : approxIdRaw N m W ≤ (1 - r₀ / (8 * (N : ℝ))) ^ m := by
      rw [approxIdRaw_eq_frob hN1 m W]
      have hbase_nn : 0 ≤ 1 - BalabanSmallField.frobNormSq (W.1 - 1) / (8 * (N : ℝ)) := by
        have h1 := (approxIdRaw_bounds hN1 1 W).1
        rw [approxIdRaw_eq_frob hN1 1 W, pow_one] at h1
        linarith
      refine pow_le_pow_left₀ hbase_nn ?_ m
      have hdiv : r₀ / (8 * (N : ℝ)) ≤ BalabanSmallField.frobNormSq (W.1 - 1) / (8 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hW (by positivity)
      linarith
    have hinv_le : (approxIdNorm N m)⁻¹ ≤ (c * (1 - r₀ / (16 * (N : ℝ))) ^ m)⁻¹ :=
      inv_anti₀ (mul_pos hc_pos (pow_pos h16_pos m)) (hZm_ge m)
    calc (approxIdNorm N m)⁻¹ * approxIdRaw N m W
        ≤ (c * (1 - r₀ / (16 * (N : ℝ))) ^ m)⁻¹ * (1 - r₀ / (8 * (N : ℝ))) ^ m :=
          mul_le_mul hinv_le hnum (le_trans (by positivity) (approxIdRaw_bounds hN1 m W).1)
            (inv_nonneg.mpr (mul_pos hc_pos (pow_pos h16_pos m)).le)
      _ = c⁻¹ * q ^ m := by
          dsimp only [q]
          rw [div_pow, mul_inv, mul_comm c⁻¹]
          ring
  have hpow_tendsto : Filter.Tendsto (fun m : ℕ => (2 * B * c⁻¹) * q ^ m) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).const_mul (2 * B * c⁻¹)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpow_tendsto (ε / 2) (half_pos hε)
  refine ⟨M, fun m hm U => ?_⟩
  have hq_small : (2 * B * c⁻¹) * q ^ m < ε / 2 := by
    have h := hM m hm
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hsub_eq : mollifySUN N m f U - f U =
      ∫ W : SUN N, approxIdKernel N m W * (f (U * W⁻¹) - f U) ∂μ := by
    unfold mollifySUN
    have hconst_eq : f U = ∫ W : SUN N, approxIdKernel N m W * f U ∂μ := by
      rw [integral_mul_const, integral_approxIdKernel hN1 m, one_mul]
    have hint1 : Integrable (fun W : SUN N => approxIdKernel N m W * f (U * W⁻¹)) μ :=
      integrable_of_continuous_sun
        ((continuous_approxIdKernel N m).mul (hf.comp (continuous_const.mul continuous_inv)))
    have hint2 : Integrable (fun W : SUN N => approxIdKernel N m W * f U) μ :=
      integrable_of_continuous_sun ((continuous_approxIdKernel N m).mul continuous_const)
    conv_lhs => rw [hconst_eq]
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun W => by ring)
  have hpt_bd : ∀ W : SUN N,
      |approxIdKernel N m W * (f (U * W⁻¹) - f U)| ≤
        approxIdKernel N m W * (ε / 2) + (2 * B * c⁻¹) * q ^ m := by
    intro W
    rw [abs_mul, abs_of_nonneg (approxIdKernel_nonneg hN1 m W)]
    by_cases hW : BalabanSmallField.frobNormSq (W.1 - 1) < r₀
    · have h1 := mul_le_mul_of_nonneg_left (hr₀_close W U hW) (approxIdKernel_nonneg hN1 m W)
      have h2 : 0 ≤ (2 * B * c⁻¹) * q ^ m := by positivity
      linarith
    · push Not at hW
      have hdiff : |f (U * W⁻¹) - f U| ≤ 2 * B := by
        calc |f (U * W⁻¹) - f U|
            ≤ |f (U * W⁻¹)| + |f U| := abs_sub _ _
          _ ≤ B + B := add_le_add (hf_le _) (hf_le _)
          _ = 2 * B := by ring
      have h1 : approxIdKernel N m W * |f (U * W⁻¹) - f U| ≤ (2 * B * c⁻¹) * q ^ m := by
        calc approxIdKernel N m W * |f (U * W⁻¹) - f U|
            ≤ (c⁻¹ * q ^ m) * (2 * B) :=
              mul_le_mul (hpsi_tail m W hW) hdiff (abs_nonneg _) (by positivity)
          _ = (2 * B * c⁻¹) * q ^ m := by ring
      have h2 : 0 ≤ approxIdKernel N m W * (ε / 2) :=
        mul_nonneg (approxIdKernel_nonneg hN1 m W) (half_pos hε).le
      linarith
  rw [hsub_eq]
  have hint_abs : Integrable (fun W : SUN N => |approxIdKernel N m W * (f (U * W⁻¹) - f U)|) μ :=
    integrable_of_continuous_sun
      (((continuous_approxIdKernel N m).mul
        ((hf.comp (continuous_const.mul continuous_inv)).sub continuous_const)).abs)
  have hint_term1 : Integrable (fun W : SUN N => approxIdKernel N m W * (ε / 2)) μ :=
    (integrable_of_continuous_sun (continuous_approxIdKernel N m)).mul_const (ε / 2)
  have hint_rhs : Integrable (fun W : SUN N =>
      approxIdKernel N m W * (ε / 2) + (2 * B * c⁻¹) * q ^ m) μ :=
    hint_term1.add (integrable_const _)
  have hle_int : |∫ W : SUN N, approxIdKernel N m W * (f (U * W⁻¹) - f U) ∂μ| ≤
      ε / 2 + (2 * B * c⁻¹) * q ^ m := by
    calc |∫ W : SUN N, approxIdKernel N m W * (f (U * W⁻¹) - f U) ∂μ|
        ≤ ∫ W : SUN N, |approxIdKernel N m W * (f (U * W⁻¹) - f U)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ W : SUN N, (approxIdKernel N m W * (ε / 2) + (2 * B * c⁻¹) * q ^ m) ∂μ :=
          integral_mono hint_abs hint_rhs hpt_bd
      _ = (∫ W : SUN N, approxIdKernel N m W * (ε / 2) ∂μ) + (2 * B * c⁻¹) * q ^ m := by
          rw [integral_add hint_term1 (integrable_const _), integral_const, probReal_univ, one_smul]
      _ = ε / 2 + (2 * B * c⁻¹) * q ^ m := by
          rw [integral_mul_const, integral_approxIdKernel hN1 m, one_mul]
  linarith

/-- Explicit degree-`≤ 1` multivariate polynomial representing `(3 N + Re Tr(V⁻¹ M)) / (4 N)`
    as a polynomial in the real matrix coordinates `MatCoord N` of `M`. -/
def traceKernelPoly (N : ℕ) (V : SUN N) : MvPolynomial (MatCoord N) ℝ :=
  MvPolynomial.C ((3 : ℝ) / 4) +
  MvPolynomial.C (1 / (4 * (N : ℝ))) *
    ∑ i : Fin N, ∑ j : Fin N,
      (MvPolynomial.C (V.1 j i).re * MvPolynomial.X (j, i, false) +
       MvPolynomial.C (V.1 j i).im * MvPolynomial.X (j, i, true))

lemma totalDegree_traceKernelPoly_le_one (N : ℕ) (V : SUN N) :
    (traceKernelPoly N V).totalDegree ≤ 1 := by
  unfold traceKernelPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]; omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])

lemma evalMvPoly_traceKernelPoly {N : ℕ} (hN : 1 ≤ N) (V U : SUN N) :
    evalMvPoly (traceKernelPoly N V) U.1 =
      (3 * (N : ℝ) + (Matrix.trace (V⁻¹ * U).1).re) / (4 * (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have htr : (Matrix.trace (V⁻¹ * U).1).re =
      ∑ i : Fin N, ∑ j : Fin N, ((V.1 j i).re * (U.1 j i).re + (V.1 j i).im * (U.1 j i).im) := by
    have hval : (V⁻¹ * U).1 = star V.1 * U.1 := rfl
    rw [hval]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold traceKernelPoly evalMvPoly
  simp only [map_add, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, matCoordVal]
  rw [htr]
  field_simp [hNne]

/-- Explicit finite set of multi-indices of total degree `≤ m` on `MatCoord N`. -/
def expFinset (N m : ℕ) : Finset (MatCoord N →₀ ℕ) :=
  ((Fintype.piFinset fun _ : MatCoord N => Finset.range (m + 1)).image
    Finsupp.equivFunOnFinite.symm).filter fun d => d.sum (fun _ e => e) ≤ m

lemma support_subset_expFinset {N m : ℕ} {P : MvPolynomial (MatCoord N) ℝ}
    (hP : P.totalDegree ≤ m) :
    P.support ⊆ expFinset N m := by
  intro d hd
  have hd_sum : d.sum (fun _ e => e) ≤ m :=
    (Finset.le_sup (f := fun s : MatCoord N →₀ ℕ => s.sum fun _ e => e) hd).trans hP
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun v => d v, ?_, ?_⟩, hd_sum⟩
  · rw [Fintype.mem_piFinset]
    intro v
    rw [Finset.mem_range]
    have hv_le : d v ≤ d.sum (fun _ e => e) := by
      by_cases hv : v ∈ d.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
      · have h0 : d v = 0 := Finsupp.notMem_support_iff.mp hv
        rw [h0]; exact Nat.zero_le _
    omega
  · ext v; simp

lemma continuous_coeff_traceKernelPoly_pow (N m : ℕ) (d : MatCoord N →₀ ℕ) :
    Continuous (fun V : SUN N => ((traceKernelPoly N V) ^ m).coeff d) := by
  have hbase : ∀ (e : MatCoord N →₀ ℕ), Continuous (fun V : SUN N => (traceKernelPoly N V).coeff e) := by
    intro e
    let lc : MvPolynomial (MatCoord N) ℝ →ₗ[ℝ] ℝ := MvPolynomial.lcoeff ℝ e
    have hlc : ∀ P : MvPolynomial (MatCoord N) ℝ, P.coeff e = lc P := fun _ => rfl
    have hfun : (fun V : SUN N => (traceKernelPoly N V).coeff e) =
        fun V => (MvPolynomial.C ((3 : ℝ) / 4) : MvPolynomial (MatCoord N) ℝ).coeff e +
          (1 / (4 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
            ((V.1 j i).re * (MvPolynomial.X (j, i, false) : MvPolynomial (MatCoord N) ℝ).coeff e +
             (V.1 j i).im * (MvPolynomial.X (j, i, true) : MvPolynomial (MatCoord N) ℝ).coeff e) := by
      funext V
      unfold traceKernelPoly
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]
      congr 2
      change lc (∑ i : Fin N, ∑ j : Fin N,
        (MvPolynomial.C (V.1 j i).re * MvPolynomial.X (j, i, false) +
         MvPolynomial.C (V.1 j i).im * MvPolynomial.X (j, i, true))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (MvPolynomial.C (V.1 j i).re * MvPolynomial.X (j, i, false) +
              MvPolynomial.C (V.1 j i).im * MvPolynomial.X (j, i, true)).coeff e = _
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    rw [hfun]
    refine continuous_const.add (continuous_const.mul ?_)
    refine continuous_finsetSum (Finset.univ : Finset (Fin N)) fun i _ => ?_
    refine continuous_finsetSum (Finset.univ : Finset (Fin N)) fun j _ => ?_
    have hre : Continuous (fun V : SUN N => (V.1 j i).re) :=
      Complex.continuous_re.comp
        ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))
    have him : Continuous (fun V : SUN N => (V.1 j i).im) :=
      Complex.continuous_im.comp
        ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))
    exact (hre.mul continuous_const).add (him.mul continuous_const)
  induction m generalizing d with
  | zero =>
      simp only [pow_zero]
      exact continuous_const
  | succ m ih =>
      simp_rw [pow_succ, MvPolynomial.coeff_mul]
      exact continuous_finsetSum _ fun x _ => (ih x.1).mul (hbase x.2)

/-- **Exact polynomial membership of `mollifySUN N m f`**:
    for any continuous `f : SUN N → ℝ`, `mollifySUN N m f` agrees on `SUN N` with an
    explicit degree-`≤ m` matrix polynomial `p_m : PolyDegLe N m`. -/
lemma exists_poly_eq_mollifySUN {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    {f : SUN N → ℝ} (hf : Continuous f) :
    ∃ p : PolyDegLe N m, ∀ U : SUN N, mollifySUN N m f U = evalPoly p U.1 := by
  let μ := SUNHaar.sunHaarMeasure N
  let coeffFn : (MatCoord N →₀ ℕ) → SUN N → ℝ := fun d V =>
    ((approxIdNorm N m)⁻¹ * f V) * ((traceKernelPoly N V) ^ m).coeff d
  have hcoeff_cont : ∀ d : MatCoord N →₀ ℕ, Continuous (coeffFn d) := fun d =>
    (continuous_const.mul hf).mul (continuous_coeff_traceKernelPoly_pow N m d)
  let P : MvPolynomial (MatCoord N) ℝ :=
    ∑ d ∈ expFinset N m, MvPolynomial.monomial d (∫ V : SUN N, coeffFn d V ∂μ)
  have hP_deg : P.totalDegree ≤ m := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (MvPolynomial.totalDegree_monomial_le d _).trans (Finset.mem_filter.mp hd).2
  refine ⟨⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hP_deg⟩, fun U => ?_⟩
  rw [mollifySUN_eq_left_form N m f U]
  change (∫ V : SUN N, approxIdKernel N m (V⁻¹ * U) * f V ∂μ) = evalMvPoly P U.1
  have hP_ev : evalMvPoly P U.1 =
      ∑ d ∈ expFinset N m,
        ∫ V : SUN N, coeffFn d V * (d.prod fun v e => matCoordVal U.1 v ^ e) ∂μ := by
    unfold evalMvPoly P
    simp only [map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact (integral_mul_const _ _).symm
  have hint_d : ∀ d ∈ expFinset N m,
      Integrable (fun V : SUN N => coeffFn d V * (d.prod fun v e => matCoordVal U.1 v ^ e)) μ :=
    fun d _ => integrable_of_continuous_sun ((hcoeff_cont d).mul continuous_const)
  rw [hP_ev, ← integral_finsetSum (expFinset N m) hint_d]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  have hdegV : ((traceKernelPoly N V) ^ m).totalDegree ≤ m :=
    (MvPolynomial.totalDegree_pow _ _).trans
      (by simpa [mul_one] using Nat.mul_le_mul_left m (totalDegree_traceKernelPoly_le_one N V))
  have has_sum : (traceKernelPoly N V) ^ m =
      ∑ d ∈ expFinset N m, MvPolynomial.monomial d (((traceKernelPoly N V) ^ m).coeff d) := by
    conv_lhs => rw [((traceKernelPoly N V) ^ m).as_sum]
    refine Finset.sum_subset (support_subset_expFinset hdegV) fun d _ hd => ?_
    rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
  have hevV : evalMvPoly ((traceKernelPoly N V) ^ m) U.1 = approxIdRaw N m (V⁻¹ * U) := by
    unfold evalMvPoly approxIdRaw
    rw [map_pow]
    change (evalMvPoly (traceKernelPoly N V) U.1) ^ m = _
    rw [evalMvPoly_traceKernelPoly hN V U]
  have hrhs_eq :
      ∑ d ∈ expFinset N m, coeffFn d V * (d.prod fun v e => matCoordVal U.1 v ^ e) =
        ((approxIdNorm N m)⁻¹ * f V) * evalMvPoly ((traceKernelPoly N V) ^ m) U.1 := by
    conv_rhs => rw [has_sum]
    unfold evalMvPoly
    simp only [map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [coeffFn]; ring
  exact (by
    calc approxIdKernel N m (V⁻¹ * U) * f V
        = ((approxIdNorm N m)⁻¹ * f V) * approxIdRaw N m (V⁻¹ * U) := by
            unfold approxIdKernel; ring
      _ = ((approxIdNorm N m)⁻¹ * f V) * evalMvPoly ((traceKernelPoly N V) ^ m) U.1 := by
            rw [hevV]
      _ = ∑ d ∈ expFinset N m, coeffFn d V * (d.prod fun v e => matCoordVal U.1 v ^ e) :=
            hrhs_eq.symm)

/-- `IsSUNC1` implies differentiability at EVERY `s : ℝ` along `r ↦ exp(r T_a) * U`. -/
lemma hasDerivAt_sun_at_any_time {N : ℕ} {f : SUN N → ℝ} (hf : IsSUNC1 N f)
    (a : GellMannIndex N) (U : SUN N) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ => f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) r * U))
      (sunDeriv N a f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U)) s := by
  let V : SUN N := LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) s * U
  have hd0 := (hf.2 a).2 V
  have hsub : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
  have hcomp := HasDerivAt.comp s (by simpa [sub_self] using hd0) hsub
  rw [mul_one] at hcomp
  have hfun : (fun r : ℝ => f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) (r - s) * V)) =
      fun r : ℝ => f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) r * U) := by
    funext r
    congr 1
    dsimp only [V]
    rw [← mul_assoc, ← expSU_add, sub_add_cancel]
  change HasDerivAt
    (fun r : ℝ => f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) (r - s) * V))
    (sunDeriv N a f V) s at hcomp
  rwa [hfun] at hcomp

/-- Commutation of right-convolution mollification with left-invariant Gell-Mann derivations:
    `D_a (mollifySUN N m f) U = ∫ ψ_m(W) (D_a f)(U W⁻¹) dW`. -/
lemma sunDeriv_mollifySUN {N : ℕ} (m : ℕ) {f : SUN N → ℝ} (hf : IsSUNC1 N f)
    (a : GellMannIndex N) (U : SUN N) :
    sunDeriv N a (mollifySUN N m f) U =
      ∫ W : SUN N, approxIdKernel N m W * sunDeriv N a f (U * W⁻¹)
        ∂(SUNHaar.sunHaarMeasure N) := by
  let μ := SUNHaar.sunHaarMeasure N
  have hpath_cont : Continuous (fun q : ℝ × SUN N =>
      LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) q.1 * (U * q.2⁻¹)) :=
    ((LatticeSchwingerDyson.continuous_expSU (gellMann N a) (gellMann_isInsuN N a)).comp
      continuous_fst).mul (continuous_const.mul continuous_snd.inv)
  have hd_cont : Continuous (fun q : ℝ × SUN N =>
      approxIdKernel N m q.2 *
        sunDeriv N a f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) q.1 *
          (U * q.2⁻¹))) :=
    ((continuous_approxIdKernel N m).comp continuous_snd).mul ((hf.2 a).1.comp hpath_cont)
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (SUN N))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨Md, hMd⟩ := hcomp.exists_bound_of_continuousOn hd_cont.continuousOn
  have hslice_f : ∀ t : ℝ, Continuous (fun W : SUN N =>
      approxIdKernel N m W *
        f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * (U * W⁻¹))) :=
    fun t => (continuous_approxIdKernel N m).mul
      (hf.1.comp (continuous_const.mul (continuous_const.mul continuous_inv)))
  have hslice_d0 : Continuous (fun W : SUN N =>
      approxIdKernel N m W *
        sunDeriv N a f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 *
          (U * W⁻¹))) :=
    (continuous_approxIdKernel N m).mul
      ((hf.2 a).1.comp (continuous_const.mul (continuous_const.mul continuous_inv)))
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t W => approxIdKernel N m W *
      f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * (U * W⁻¹)))
    (F' := fun t W => approxIdKernel N m W *
      sunDeriv N a f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * (U * W⁻¹)))
    (x₀ := 0) (bound := fun _ => Md) (s := Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => (hslice_f t).aestronglyMeasurable)
    (integrable_of_continuous_sun (hslice_f 0))
    hslice_d0.aestronglyMeasurable
    (ae_of_all _ fun W s hs => by
      have hs_mem : s ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        exact ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
      exact hMd (s, W) ⟨hs_mem, Set.mem_univ W⟩)
    (integrable_const Md)
    (ae_of_all _ fun W s _ => (hasDerivAt_sun_at_any_time hf a (U * W⁻¹) s).const_mul _)
  have h0_eq : ∀ W : SUN N,
      LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * (U * W⁻¹) = U * W⁻¹ := by
    intro W
    have h1 : LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 = 1 := by
      apply Subtype.ext
      change NormedSpace.exp ((0 : ℝ) • gellMann N a) = 1
      simp [NormedSpace.exp_zero]
    rw [h1, one_mul]
  have hfun_eq : (fun t : ℝ => mollifySUN N m f
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U)) =
      fun t => ∫ W : SUN N, approxIdKernel N m W *
        f (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * (U * W⁻¹)) ∂μ := by
    funext t
    unfold mollifySUN
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    exact congrArg (fun X => approxIdKernel N m W * f X) (mul_assoc _ _ _)
  have hd_moll : HasDerivAt
      (fun t : ℝ => mollifySUN N m f
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U))
      (∫ W : SUN N, approxIdKernel N m W * sunDeriv N a f (U * W⁻¹) ∂μ) 0 := by
    rw [hfun_eq]
    simpa only [h0_eq] using hkey.2
  exact hd_moll.deriv

/-- Weighted probability Cauchy–Schwarz on `SU(N)`:
    for continuous `w ≥ 0` with `∫ w = 1`, `(∫ w g)² ≤ ∫ w g²`. -/
lemma sq_integral_mul_le_integral_mul_sq {N : ℕ} {w g : SUN N → ℝ}
    (hw : Continuous w) (hg : Continuous g) (hw_nn : ∀ W, 0 ≤ w W)
    (hw_one : ∫ W : SUN N, w W ∂(SUNHaar.sunHaarMeasure N) = 1) :
    (∫ W : SUN N, w W * g W ∂(SUNHaar.sunHaarMeasure N)) ^ 2 ≤
      ∫ W : SUN N, w W * (g W) ^ 2 ∂(SUNHaar.sunHaarMeasure N) := by
  let μ := SUNHaar.sunHaarMeasure N
  set c : ℝ := ∫ W : SUN N, w W * g W ∂μ
  have hnn : 0 ≤ ∫ W : SUN N, w W * (g W - c) ^ 2 ∂μ :=
    integral_nonneg fun W => mul_nonneg (hw_nn W) (sq_nonneg _)
  have hexp : (fun W : SUN N => w W * (g W - c) ^ 2) =
      fun W => (w W * (g W) ^ 2 - (2 * c) * (w W * g W)) + c ^ 2 * w W := by
    funext W; ring
  have hint1 : Integrable (fun W : SUN N => w W * (g W) ^ 2) μ :=
    integrable_of_continuous_sun (hw.mul (hg.pow 2))
  have hint2 : Integrable (fun W : SUN N => (2 * c) * (w W * g W)) μ :=
    (integrable_of_continuous_sun (hw.mul hg)).const_mul (2 * c)
  have hint12 : Integrable (fun W : SUN N => w W * (g W) ^ 2 - (2 * c) * (w W * g W)) μ :=
    hint1.sub hint2
  have hint3 : Integrable (fun W : SUN N => c ^ 2 * w W) μ :=
    (integrable_of_continuous_sun hw).const_mul (c ^ 2)
  rw [hexp, integral_add hint12 hint3, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul, hw_one] at hnn
  linarith

/-- **Dirichlet energy contraction under right-convolution mollification**:
    `∫ Γ_{SU(N)}(f_m) dμ_Haar ≤ ∫ Γ_{SU(N)}(f) dμ_Haar` for every `m` and `IsSUNC1 N f`. -/
lemma integral_sunGamma_mollifySUN_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    {f : SUN N → ℝ} (hf : IsSUNC1 N f) :
    ∫ U : SUN N, sunGammaIntrinsic N (mollifySUN N m f) U ∂(SUNHaar.sunHaarMeasure N) ≤
      ∫ U : SUN N, sunGammaIntrinsic N f U ∂(SUNHaar.sunHaarMeasure N) := by
  let μ := SUNHaar.sunHaarMeasure N
  have hpt : ∀ U : SUN N,
      sunGammaIntrinsic N (mollifySUN N m f) U ≤
        ∫ W : SUN N, approxIdKernel N m W * sunGammaIntrinsic N f (U * W⁻¹) ∂μ := by
    intro U
    unfold sunGammaIntrinsic
    have hle_a : ∀ a : GellMannIndex N,
        (sunDeriv N a (mollifySUN N m f) U) ^ 2 ≤
          ∫ W : SUN N, approxIdKernel N m W * (sunDeriv N a f (U * W⁻¹)) ^ 2 ∂μ := by
      intro a
      rw [sunDeriv_mollifySUN m hf a U]
      exact sq_integral_mul_le_integral_mul_sq (continuous_approxIdKernel N m)
        ((hf.2 a).1.comp (continuous_const.mul continuous_inv))
        (approxIdKernel_nonneg hN m) (integral_approxIdKernel hN m)
    calc ∑ a : GellMannIndex N, (sunDeriv N a (mollifySUN N m f) U) ^ 2
        ≤ ∑ a : GellMannIndex N,
            ∫ W : SUN N, approxIdKernel N m W * (sunDeriv N a f (U * W⁻¹)) ^ 2 ∂μ :=
          Finset.sum_le_sum fun a _ => hle_a a
      _ = ∫ W : SUN N,
            (∑ a : GellMannIndex N, approxIdKernel N m W * (sunDeriv N a f (U * W⁻¹)) ^ 2) ∂μ := by
          symm
          exact integral_finsetSum _ fun a _ =>
            integrable_of_continuous_sun
              ((continuous_approxIdKernel N m).mul
                (((hf.2 a).1.comp (continuous_const.mul continuous_inv)).pow 2))
      _ = ∫ W : SUN N, approxIdKernel N m W *
            (∑ a : GellMannIndex N, (sunDeriv N a f (U * W⁻¹)) ^ 2) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun W => (Finset.mul_sum _ _ _).symm)
  have hgam_f_cont : Continuous (sunGammaIntrinsic N f) :=
    continuous_finsetSum _ fun a _ => (hf.2 a).1.pow 2
  have hprod_cont : Continuous (fun q : SUN N × SUN N =>
      approxIdKernel N m q.2 * sunGammaIntrinsic N f (q.1 * q.2⁻¹)) :=
    ((continuous_approxIdKernel N m).comp continuous_snd).mul
      (hgam_f_cont.comp (continuous_fst.mul continuous_snd.inv))
  have hprod_int : Integrable (fun q : SUN N × SUN N =>
      approxIdKernel N m q.2 * sunGammaIntrinsic N f (q.1 * q.2⁻¹)) (μ.prod μ) :=
    hprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgam_fm_cont : Continuous (sunGammaIntrinsic N (mollifySUN N m f)) := by
    obtain ⟨pm, hpm⟩ := exists_poly_eq_mollifySUN hN m hf.1
    have hfun : sunGammaIntrinsic N (mollifySUN N m f) = gammaSUN N (evalPoly pm) := by
      funext U
      unfold sunGammaIntrinsic gammaSUN gammaAmbient
      refine Finset.sum_congr rfl fun a _ => ?_
      have hd : HasDerivAt
          (fun t : ℝ => mollifySUN N m f
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U))
          (leftDerivSUN N a (evalPoly pm) U.1) 0 := by
        have h1 := hasDerivAt_comp_expSU_real (gellMann N a) (gellMann_isInsuN N a)
          (contDiff_evalPoly 1 pm) U 0
        have h0 : LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U = U := by
          apply Subtype.ext
          change NormedSpace.exp ((0 : ℝ) • gellMann N a) * U.1 = U.1
          simp [NormedSpace.exp_zero]
        rw [h0] at h1
        have hfn : (fun t : ℝ => mollifySUN N m f
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U)) =
            fun t => evalPoly pm
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U).1 :=
          funext fun t => hpm _
        rw [hfn]
        exact h1
      have hdeq : sunDeriv N a (mollifySUN N m f) U = leftDerivSUN N a (evalPoly pm) U.1 := hd.deriv
      rw [hdeq, sq]
    rw [hfun]
    exact continuous_comp_sun (contDiff_gammaAmbient (contDiff_evalPoly 1 pm)
      (contDiff_evalPoly 1 pm) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  calc ∫ U : SUN N, sunGammaIntrinsic N (mollifySUN N m f) U ∂μ
      ≤ ∫ U : SUN N, (∫ W : SUN N, approxIdKernel N m W * sunGammaIntrinsic N f (U * W⁻¹) ∂μ) ∂μ :=
        integral_mono (integrable_of_continuous_sun hgam_fm_cont)
          hprod_int.integral_prod_left hpt
    _ = ∫ W : SUN N, (∫ U : SUN N, approxIdKernel N m W * sunGammaIntrinsic N f (U * W⁻¹) ∂μ) ∂μ :=
        MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ W : SUN N, approxIdKernel N m W * (∫ U : SUN N, sunGammaIntrinsic N f (U * W⁻¹) ∂μ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun W => integral_const_mul _ _)
    _ = ∫ W : SUN N, approxIdKernel N m W * (∫ U : SUN N, sunGammaIntrinsic N f U ∂μ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun W => ?_)
        exact congrArg (approxIdKernel N m W * ·)
          (MeasureTheory.integral_mul_right_eq_self (sunGammaIntrinsic N f) W⁻¹)
    _ = ∫ U : SUN N, sunGammaIntrinsic N f U ∂μ := by
        rw [integral_mul_const, integral_approxIdKernel hN m, one_mul]

/-- Convergence of relative entropy under uniform approximation `f_m → f`:
    `sunEntropy N (f_m²) → sunEntropy N (f²)` as `m → ∞`. -/
lemma sunEntropy_mollifySUN_tendsto {N : ℕ} (hN : 2 ≤ N) {f : SUN N → ℝ} (hf : Continuous f) :
    Filter.Tendsto
      (fun m : ℕ => sunEntropy N (fun U => (mollifySUN N m f U) ^ 2))
      Filter.atTop
      (nhds (sunEntropy N (fun U => (f U) ^ 2))) := by
  let μ := SUNHaar.sunHaarMeasure N
  have hN1 : 1 ≤ N := by omega
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  set B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_le : ∀ U : SUN N, |f U| ≤ B := fun U => by
    have h1 : |f U| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ U (Set.mem_univ U)
    exact h1.trans (le_max_left _ _)
  have hfm_le : ∀ (m : ℕ) (U : SUN N), |mollifySUN N m f U| ≤ B := by
    intro m U
    unfold mollifySUN
    calc |∫ W : SUN N, approxIdKernel N m W * f (U * W⁻¹) ∂μ|
        ≤ ∫ W : SUN N, |approxIdKernel N m W * f (U * W⁻¹)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ W : SUN N, approxIdKernel N m W * B ∂μ := by
          refine integral_mono
            (integrable_of_continuous_sun
              (((continuous_approxIdKernel N m).mul (hf.comp (continuous_const.mul continuous_inv))).abs))
            ((integrable_of_continuous_sun (continuous_approxIdKernel N m)).mul_const B) fun W => ?_
          rw [abs_mul, abs_of_nonneg (approxIdKernel_nonneg hN1 m W)]
          exact mul_le_mul_of_nonneg_left (hf_le _) (approxIdKernel_nonneg hN1 m W)
      _ = B := by rw [integral_mul_const, integral_approxIdKernel hN1 m, one_mul]
  have hfm_cont : ∀ m : ℕ, Continuous (mollifySUN N m f) := fun m => by
    obtain ⟨pm, hpm⟩ := exists_poly_eq_mollifySUN hN1 m hf
    have hfn : mollifySUN N m f = fun U => evalPoly pm U.1 := funext hpm
    rw [hfn]
    exact continuous_comp_sun (contDiff_evalPoly 0 pm).continuous
  have hsq_tendsto : Filter.Tendsto
      (fun m : ℕ => ∫ U : SUN N, (mollifySUN N m f U) ^ 2 ∂μ)
      Filter.atTop (nhds (∫ U : SUN N, (f U) ^ 2 ∂μ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := mollifySUN_uniform_tendsto hN hf (ε := ε / (4 * B)) (by positivity)
    refine ⟨M, fun m hm => ?_⟩
    have hint_fm2 : Integrable (fun U : SUN N => (mollifySUN N m f U) ^ 2) μ :=
      integrable_of_continuous_sun ((hfm_cont m).pow 2)
    have hint_f2 : Integrable (fun U : SUN N => (f U) ^ 2) μ :=
      integrable_of_continuous_sun (hf.pow 2)
    rw [Real.dist_eq, ← integral_sub hint_fm2 hint_f2]
    have hpt : ∀ U : SUN N, |(mollifySUN N m f U) ^ 2 - (f U) ^ 2| ≤ ε / 2 := by
      intro U
      have hfac : (mollifySUN N m f U) ^ 2 - (f U) ^ 2 =
          (mollifySUN N m f U + f U) * (mollifySUN N m f U - f U) := by ring
      rw [hfac, abs_mul]
      have hadd : |mollifySUN N m f U + f U| ≤ 2 * B := by
        calc |mollifySUN N m f U + f U|
            ≤ |mollifySUN N m f U| + |f U| := abs_add_le _ _
          _ ≤ B + B := add_le_add (hfm_le m U) (hf_le U)
          _ = 2 * B := by ring
      have hsub := (hM m hm U).le
      calc |mollifySUN N m f U + f U| * |mollifySUN N m f U - f U|
          ≤ (2 * B) * (ε / (4 * B)) :=
            mul_le_mul hadd hsub (abs_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [hB_pos.ne']; ring
    have hle : |∫ U : SUN N, ((mollifySUN N m f U) ^ 2 - (f U) ^ 2) ∂μ| ≤ ε / 2 := by
      calc |∫ U : SUN N, ((mollifySUN N m f U) ^ 2 - (f U) ^ 2) ∂μ|
          ≤ ∫ U : SUN N, |(mollifySUN N m f U) ^ 2 - (f U) ^ 2| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _U : SUN N, (ε / 2) ∂μ :=
            integral_mono (integrable_of_continuous_sun (((hfm_cont m).pow 2).sub (hf.pow 2)).abs)
              (integrable_const _) hpt
        _ = ε / 2 := by simp [integral_const]
    linarith
  have hlog_tendsto : Filter.Tendsto
      (fun m : ℕ => ∫ U : SUN N, (mollifySUN N m f U) ^ 2 * Real.log ((mollifySUN N m f U) ^ 2) ∂μ)
      Filter.atTop (nhds (∫ U : SUN N, (f U) ^ 2 * Real.log ((f U) ^ 2) ∂μ)) := by
    have huc : UniformContinuousOn (fun x : ℝ => x * Real.log x) (Set.Icc 0 (B ^ 2)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_mul_log.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := mollifySUN_uniform_tendsto hN hf (ε := δ / (2 * B)) (by positivity)
    refine ⟨M, fun m hm => ?_⟩
    have hint_fm : Integrable (fun U : SUN N =>
        (mollifySUN N m f U) ^ 2 * Real.log ((mollifySUN N m f U) ^ 2)) μ :=
      integrable_of_continuous_sun (Real.continuous_mul_log.comp ((hfm_cont m).pow 2))
    have hint_f : Integrable (fun U : SUN N => (f U) ^ 2 * Real.log ((f U) ^ 2)) μ :=
      integrable_of_continuous_sun (Real.continuous_mul_log.comp (hf.pow 2))
    rw [Real.dist_eq, ← integral_sub hint_fm hint_f]
    have hpt : ∀ U : SUN N,
        |(mollifySUN N m f U) ^ 2 * Real.log ((mollifySUN N m f U) ^ 2) -
          (f U) ^ 2 * Real.log ((f U) ^ 2)| ≤ ε / 2 := by
      intro U
      have h1_mem : (mollifySUN N m f U) ^ 2 ∈ Set.Icc 0 (B ^ 2) := by
        refine ⟨sq_nonneg _, ?_⟩
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfm_le m U) 2
      have h2_mem : (f U) ^ 2 ∈ Set.Icc 0 (B ^ 2) := by
        refine ⟨sq_nonneg _, ?_⟩
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_le U) 2
      have hdist : dist ((mollifySUN N m f U) ^ 2) ((f U) ^ 2) < δ := by
        rw [Real.dist_eq]
        have hfac : (mollifySUN N m f U) ^ 2 - (f U) ^ 2 =
            (mollifySUN N m f U + f U) * (mollifySUN N m f U - f U) := by ring
        rw [hfac, abs_mul]
        have hadd : |mollifySUN N m f U + f U| ≤ 2 * B := by
          calc |mollifySUN N m f U + f U|
              ≤ |mollifySUN N m f U| + |f U| := abs_add_le _ _
            _ ≤ B + B := add_le_add (hfm_le m U) (hf_le U)
            _ = 2 * B := by ring
        have hsub := hM m hm U
        calc |mollifySUN N m f U + f U| * |mollifySUN N m f U - f U|
            ≤ (2 * B) * |mollifySUN N m f U - f U| :=
              mul_le_mul_of_nonneg_right hadd (abs_nonneg _)
          _ < (2 * B) * (δ / (2 * B)) :=
              mul_lt_mul_of_pos_left hsub (by positivity)
          _ = δ := mul_div_cancel₀ δ (by positivity)
      have hlt : |(mollifySUN N m f U) ^ 2 * Real.log ((mollifySUN N m f U) ^ 2) -
          (f U) ^ 2 * Real.log ((f U) ^ 2)| < ε / 2 := by
        simpa [Real.dist_eq] using hδ _ h1_mem _ h2_mem hdist
      exact hlt.le
    have hle :
        |∫ U : SUN N, ((mollifySUN N m f U) ^ 2 * Real.log ((mollifySUN N m f U) ^ 2) -
          (f U) ^ 2 * Real.log ((f U) ^ 2)) ∂μ| ≤ ε / 2 := by
      calc |∫ U : SUN N, ((mollifySUN N m f U) ^ 2 * Real.log ((mollifySUN N m f U) ^ 2) -
              (f U) ^ 2 * Real.log ((f U) ^ 2)) ∂μ|
          ≤ ∫ U : SUN N, |(mollifySUN N m f U) ^ 2 * Real.log ((mollifySUN N m f U) ^ 2) -
              (f U) ^ 2 * Real.log ((f U) ^ 2)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _U : SUN N, (ε / 2) ∂μ :=
            integral_mono
              (integrable_of_continuous_sun
                (((Real.continuous_mul_log.comp ((hfm_cont m).pow 2)).sub
                  (Real.continuous_mul_log.comp (hf.pow 2))).abs))
              (integrable_const _) hpt
        _ = ε / 2 := by simp [integral_const]
    linarith
  exact hlog_tendsto.sub (Real.continuous_mul_log.continuousAt.tendsto.comp hsq_tendsto)

/-- **CROWN JEWEL THEOREM: Unconditional Sharp Single-Link `SU(N)` Haar Log-Sobolev Inequality**
    for ALL `N ≥ 2` and ALL `IsSUNC1 N f` observables, with sharp dimensional constant
    `λ_Lich(N) = N (N² - 1) / (4 (N² - 2))` (`3 / 4` for `SU(2)`) and ZERO PDE hypotheses. -/
theorem sun_sharp_single_link_haar_lsi {N : ℕ} (hN : 2 ≤ N) :
    SatisfiesSingleLinkLSI N (sharpSUNLSIConst N) := by
  intro f hf
  have hN1 : 1 ≤ N := by omega
  have hκ_pos : 0 < sharpSUNLSIConst N := sharpSUNLSIConst_pos hN
  have hm_bound : ∀ m : ℕ,
      sunEntropy N (fun U => (mollifySUN N m f U) ^ 2) ≤
        (2 / sharpSUNLSIConst N) *
          ∫ U : SUN N, sunGammaIntrinsic N f U ∂(SUNHaar.sunHaarMeasure N) := by
    intro m
    obtain ⟨pm, hpm⟩ := exists_poly_eq_mollifySUN hN1 m hf.1
    have hpoly := sunHaar_lsi_poly hN m pm
    have hent_eq : (fun U : SUN N => (mollifySUN N m f U) ^ 2) =
        fun U => (evalPoly pm U.1) ^ 2 := funext fun U => by rw [hpm U]
    have hgam_eq : ∀ U : SUN N, gammaSUN N (evalPoly pm) U =
        sunGammaIntrinsic N (mollifySUN N m f) U := by
      intro U
      unfold gammaSUN gammaAmbient sunGammaIntrinsic
      refine Finset.sum_congr rfl fun a _ => ?_
      have hd : HasDerivAt
          (fun t : ℝ => mollifySUN N m f
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U))
          (leftDerivSUN N a (evalPoly pm) U.1) 0 := by
        have h1 := hasDerivAt_comp_expSU_real (gellMann N a) (gellMann_isInsuN N a)
          (contDiff_evalPoly 1 pm) U 0
        have h0 : LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U = U := by
          apply Subtype.ext
          change NormedSpace.exp ((0 : ℝ) • gellMann N a) * U.1 = U.1
          simp [NormedSpace.exp_zero]
        rw [h0] at h1
        have hfn : (fun t : ℝ => mollifySUN N m f
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U)) =
            fun t => evalPoly pm
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U).1 :=
          funext fun t => hpm _
        rw [hfn]
        exact h1
      have hdeq : sunDeriv N a (mollifySUN N m f) U = leftDerivSUN N a (evalPoly pm) U.1 := hd.deriv
      rw [hdeq, sq]
    rw [hent_eq]
    calc sunEntropy N (fun U => (evalPoly pm U.1) ^ 2)
        ≤ (2 / sharpSUNLSIConst N) *
            ∫ U : SUN N, gammaSUN N (evalPoly pm) U ∂(SUNHaar.sunHaarMeasure N) := hpoly
      _ = (2 / sharpSUNLSIConst N) *
            ∫ U : SUN N, sunGammaIntrinsic N (mollifySUN N m f) U ∂(SUNHaar.sunHaarMeasure N) := by
          congr 1
          exact integral_congr_ae (Eventually.of_forall hgam_eq)
      _ ≤ (2 / sharpSUNLSIConst N) *
            ∫ U : SUN N, sunGammaIntrinsic N f U ∂(SUNHaar.sunHaarMeasure N) :=
          mul_le_mul_of_nonneg_left (integral_sunGamma_mollifySUN_le hN1 m hf) (by positivity)
  exact le_of_tendsto (sunEntropy_mollifySUN_tendsto hN hf.1) (Eventually.of_forall hm_bound)

/-! ## Stage 5: Canonical Gap Statement (`YM-W809`) & Unconditional Box Corollaries -/

/-- **Gap YM-W809 (`Stmt_SUNSharpSingleLinkHaarLSI`)**:
    1. Exact `SU(2)` match `sharpSUNLSIConst 2 = 3 / 4`;
    2. **Unconditional Sharp Single-Link `SU(N)` Haar LSI** for ALL `N ≥ 2` and ALL `IsSUNC1`
       observables with Lichnerowicz constant `sharpSUNLSIConst N = N (N² - 1) / (4 (N² - 2))`
       (discharging `M38 CRIT-2` Pillar 2 with zero PDE hypotheses);
    3. **Unconditional Zero-Loss Product Haar LSI** on every 4D `SymmetricBox`;
    4. **Unconditional Finite-Box Holley–Stroock 4D Wilson LSI, Poincaré Spectral Gap, and
       Herbst MGF / Two-Sided Chernoff Sub-Gaussian Concentration** for ALL `β ≥ 0` and ALL
       `IsBoxC1` observables. -/
def Stmt_SUNSharpSingleLinkHaarLSI : Prop :=
  sharpSUNLSIConst 2 = 3 / 4 ∧
  ∀ (N : ℕ), 2 ≤ N →
    SatisfiesSingleLinkLSI N (sharpSUNLSIConst N) ∧
    (∀ (Λ : SymmetricBox),
      SatisfiesBoxLSI N Λ (boxHaarMeasure N Λ) (sharpSUNLSIConst N)) ∧
    (∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β →
      let ρ_HS : ℝ := sharpSUNLSIConst N * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ))
      SatisfiesBoxLSI N Λ (boxWilsonMeasure N β Λ) ρ_HS ∧
      (∀ (F : FiniteBoxConfig N Λ → ℝ), IsBoxC1 N Λ F →
        boxWilsonVar N β Λ F ≤
          ρ_HS⁻¹ * ∫ U, boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ)) ∧
      (∀ (L : ℝ), 0 < L → ∀ (F : FiniteBoxConfig N Λ → ℝ), IsBoxC1 N Λ F →
        (∀ U, boxGamma N Λ F U ≤ L ^ 2) →
        (∀ lam : ℝ,
          ∫ U, Real.exp (lam * (F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)))
            ∂(boxWilsonMeasure N β Λ) ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ_HS))) ∧
        (∀ r : ℝ, 0 ≤ r →
          (boxWilsonMeasure N β Λ).real
            {U : FiniteBoxConfig N Λ | r ≤ |F U - ∫ V, F V ∂(boxWilsonMeasure N β Λ)|} ≤
            2 * Real.exp (-(ρ_HS * r ^ 2) / (2 * L ^ 2)))))

theorem sun_sharp_single_link_haar_lsi_full : Stmt_SUNSharpSingleLinkHaarLSI := by
  refine ⟨sharpSUNLSIConst_two, fun N hN => ?_⟩
  have h1 : SatisfiesSingleLinkLSI N (sharpSUNLSIConst N) := sun_sharp_single_link_haar_lsi hN
  have hκ_pos : 0 < sharpSUNLSIConst N := sharpSUNLSIConst_pos hN
  refine ⟨h1, fun Λ => boxHaar_lsi_tensorize Λ hκ_pos h1, fun Λ β hβ => ?_⟩
  have hHaar := boxHaar_lsi_tensorize Λ hκ_pos h1
  have hWilson := wilson_holley_stroock_boxLSI (by omega) Λ hβ hκ_pos hHaar
  have hρHS_pos : 0 < sharpSUNLSIConst N * Real.exp (-2 * β * (Λ.boxPlaquettes.card : ℝ)) :=
    mul_pos hκ_pos (Real.exp_pos _)
  refine ⟨hWilson,
    fun F hF => poincare_of_satisfiesBoxLSI (boxWilsonMeasure N β Λ) hρHS_pos hWilson hF,
    fun L hL F hF hLip =>
      wilson_holley_stroock_herbst_concentration (by omega) Λ hβ hκ_pos hL h1 hF hLip⟩

end YangMillsMassGap.Research.SUNSharpUnconditionalLSI
