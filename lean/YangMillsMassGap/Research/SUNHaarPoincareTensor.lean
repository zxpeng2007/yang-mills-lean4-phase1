import YangMillsMassGap.Defs
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.CharacterExpansion
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# `SU(N)` Haar Poincaré Inequality, Product Tensorization & Herbst Sub-Gaussian Concentration (`YM-W517`)

This module establishes the spectral-gap, product-tensorization, and concentration machinery
for 4D `SU(N)` Wilson lattice gauge theory (`N ≥ 2`), building directly on the exact Killing form
and Bochner–Bakry–Émery Lichnerowicz inequality proved in `BakryEmerySUN`:

1. **Surjectivity of `exp : su(N) → SU(N)` & zero-gradient rigidity**:
   Every unitary isometry on `ℂ^N` admits an orthonormal eigenbasis (by Schur induction using
   algebraic closure of `ℂ`), so every `U ∈ SU(N)` lies in the image `NormedSpace.exp '' su(N)`.
   Consequently, any `C¹` ambient observable with vanishing `Γ(F, F)` on `SU(N)` is constant
   on `SU(N)`.
2. **Exact `SU(N)` Haar Poincaré inequality on degree-`≤ k` matrix polynomials `PolyDegLe N k`**:
   The finite-dimensional real space `PolyDegLe N k` of polynomials of total degree `≤ k` in
   `Re(U_{ij}), Im(U_{ij})` is closed under the left-invariant Gell-Mann derivations `D_a` and
   Casimir Laplacian `L = ∑_a D_a²`. Diagonalizing `-L` on the `L²(sunHaarMeasure N)` image of
   `PolyDegLe N k` via `LinearMap.IsSymmetric.eigenvectorBasis`, ruling out non-constant zero modes
   by surjectivity of `exp : su(N) → SU(N)`, and applying `BakryEmerySUN.lichnerowicz_ineq` yields
   the exact Lichnerowicz Poincaré inequality with constant
   `λ_Lich(N) = N(N² - 1) / (4(N² - 2))` (sharp `3/4 = C_F(2)` for `SU(2)`), together with the
   exact Casimir eigenfunction `laplacianSUN (Re U_{00}) = -C_F(N) Re U_{00}`.
3. **Zero-loss Efron–Stein product tensorization to `FiniteBoxConfig N Λ`**:
   By induction on `Fintype.card ι` via `CharacterExpansion.splitCoordEquiv`, Fubini,
   law of total variance, and polynomial marginalization + Jensen, the Poincaré inequality
   tensorizes with zero loss in the constant to `FiniteBoxConfig N Λ` with the product Haar
   measure `Measure.pi (fun _ => sunHaarMeasure N)`.
4. **Entropy variational formula, Holley–Stroock perturbation & Herbst concentration**:
   Proves the variational representation of relative entropy, the Holley–Stroock bounded-perturbation
   bound, and Herbst's differential-inequality derivation of sub-Gaussian concentration
   `∫ exp(λ (F - E F)) dμ ≤ exp(λ² L² / (2 ρ))` from `SatisfiesBoxLSI N Λ μ ρ`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Topology Filter YangMillsMassGap

namespace YangMillsMassGap.Research.SUNHaarPoincareTensor

open ChatterjeeRecursion BakryEmerySUN

/-! ## 1. Unitary Diagonalization, Surjectivity of `exp : su(N) → SU(N)`, and Zero-Gradient Rigidity -/

/-- Every linear isometry on a finite-dimensional complex inner product space admits an
    orthonormal eigenbasis. -/
lemma isometry_exists_orthonormalBasis_eigenvectors :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] (_hn : Module.finrank ℂ E = n)
      (T : E →ₗ[ℂ] E) (_hT : ∀ x y : E, inner ℂ (T x) (T y) = inner ℂ x y),
      ∃ (b : OrthonormalBasis (Fin n) ℂ E) (d : Fin n → ℂ),
        ∀ i : Fin n, T (b i) = d i • b i
  | 0, E, _, _, _, hn, _, _ => by
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn
      have hbasis : Module.Basis (Fin 0) ℂ E :=
        Module.Basis.mk
          (v := Fin.elim0)
          (linearIndependent_empty_type)
          (by
            intro x _
            have hx : x = 0 := Subsingleton.elim x 0
            rw [hx]
            exact Submodule.zero_mem _)
      have horth : Orthonormal ℂ hbasis := by
        refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      exact ⟨hbasis.toOrthonormalBasis horth, Fin.elim0, fun i => Fin.elim0 i⟩
  | n + 1, E, _, _, _, hn, T, hT => by
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hn]; omega)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
      have hTv : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
      have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let u : E := (((‖v‖ : ℝ)⁻¹ : ℝ) : ℂ) • v
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_norm_pos)]
        exact inv_mul_cancel₀ hv_norm_pos.ne'
      have hu_ne : u ≠ 0 := by
        intro h
        rw [h, norm_zero] at hu_norm
        norm_num at hu_norm
      have hTu : T u = μ • u := by
        dsimp only [u]
        rw [map_smul, hTv, smul_comm]
      have hT_norm : ∀ x : E, ‖T x‖ = ‖x‖ := by
        intro x
        have h1 : RCLike.re (inner ℂ (T x) (T x)) = RCLike.re (inner ℂ x x) :=
          congrArg RCLike.re (hT x x)
        rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h1
        nlinarith [norm_nonneg (T x), norm_nonneg x]
      have hμ_norm : ‖μ‖ = 1 := by
        have h := hT_norm u
        rw [hTu, norm_smul, hu_norm, mul_one] at h
        exact h
      have hμ_ne : μ ≠ 0 := by
        intro h
        rw [h, norm_zero] at hμ_norm
        norm_num at hμ_norm
      let W : Submodule ℂ E := (Submodule.span ℂ ({u} : Set E))ᗮ
      have hW_inv : ∀ w ∈ W, T w ∈ W := by
        intro w hw
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
        have h1 : inner ℂ (T u) (T w) = 0 := by rw [hT u w, hw]
        rw [hTu, inner_smul_left] at h1
        have hconj_ne : starRingEnd ℂ μ ≠ 0 := (map_ne_zero _).mpr hμ_ne
        exact (mul_eq_zero.mp h1).resolve_left hconj_ne
      have hW_finrank : Module.finrank ℂ W = n := by
        dsimp only [W]
        have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({u} : Set E))
        have hspan : Module.finrank ℂ (Submodule.span ℂ ({u} : Set E)) = 1 :=
          finrank_span_singleton hu_ne
        omega
      let TW : W →ₗ[ℂ] W := T.restrict hW_inv
      have hTW : ∀ x y : W, inner ℂ (TW x) (TW y) = inner ℂ x y := fun x y => hT x.1 y.1
      obtain ⟨b', d', hb'⟩ :=
        isometry_exists_orthonormalBasis_eigenvectors n hW_finrank TW hTW
      let vvec : Fin (n + 1) → E := Fin.cases u (fun j => (b' j : E))
      let dvec : Fin (n + 1) → ℂ := Fin.cases μ d'
      have hv_orth : Orthonormal ℂ vvec := by
        refine ⟨?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa [vvec] using hu_norm
          · intro j
            change ‖((b' j : W) : E)‖ = 1
            exact b'.orthonormal.1 j
        · intro i k
          refine Fin.cases ?_ ?_ i
          · refine Fin.cases ?_ ?_ k
            · intro h; exact absurd rfl h
            · intro j _
              have hmem : (b' j : E) ∈ W := (b' j).2
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
              simpa [vvec] using hmem
          · intro j
            refine Fin.cases ?_ ?_ k
            · intro _
              have hmem : (b' j : E) ∈ W := (b' j).2
              rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
              simpa [vvec] using hmem
            · intro l hik
              have hjl : j ≠ l := fun h => hik (congrArg Fin.succ h)
              simpa [vvec] using b'.orthonormal.2 hjl
      have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℂ E := by
        rw [Fintype.card_fin, hn]
      let b0 := basisOfOrthonormalOfCardEqFinrank hv_orth hcard
      let b : OrthonormalBasis (Fin (n + 1)) ℂ E :=
        b0.toOrthonormalBasis (by
          simpa [b0, coe_basisOfOrthonormalOfCardEqFinrank] using hv_orth)
      refine ⟨b, dvec, fun i => ?_⟩
      have hb_eq : ∀ m, b m = vvec m := by
        intro m
        dsimp only [b]
        rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
      rw [hb_eq i]
      refine Fin.cases ?_ ?_ i
      · simpa [vvec, dvec] using hTu
      · intro j
        have hsub := congrArg Subtype.val (hb' j)
        simpa [vvec, dvec, TW] using hsub

/-- **Surjectivity of the matrix exponential `exp : su(N) → SU(N)`** for every `N ≥ 1`. -/
theorem exists_isInsuN_exp_eq {N : ℕ} (hN : 1 ≤ N) (U : SUN N) :
    ∃ X : Matrix (Fin N) (Fin N) ℂ, LoopEquations.IsInsuN X ∧ NormedSpace.exp X = U.1 := by
  let T : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
    { toFun := fun x => WithLp.toLp 2 (Matrix.mulVec U.1 (WithLp.ofLp x))
      map_add' := fun x y => by
        ext i
        change (Matrix.mulVec U.1 (WithLp.ofLp (x + y))) i =
          (Matrix.mulVec U.1 (WithLp.ofLp x)) i + (Matrix.mulVec U.1 (WithLp.ofLp y)) i
        simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        change (Matrix.mulVec U.1 (WithLp.ofLp (c • x))) i =
          c * (Matrix.mulVec U.1 (WithLp.ofLp x)) i
        simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hU_unit : star U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have hT_iso : ∀ x y : EuclideanSpace ℂ (Fin N), inner ℂ (T x) (T y) = inner ℂ x y := by
    intro x y
    change ∑ i : Fin N,
        (∑ k : Fin N, U.1 i k * y k) * (starRingEnd ℂ) (∑ j : Fin N, U.1 i j * x j) =
      ∑ k : Fin N, y k * (starRingEnd ℂ) (x k)
    calc ∑ i : Fin N, (∑ k : Fin N, U.1 i k * y k) * (starRingEnd ℂ) (∑ j : Fin N, U.1 i j * x j)
        = ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N,
            (U.1 i k * star (U.1 i j)) * (y k * star (x j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [map_mul, RCLike.star_def]
            ring
      _ = ∑ k : Fin N, ∑ j : Fin N,
            (∑ i : Fin N, star (U.1 i j) * U.1 i k) * (y k * star (x j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k : Fin N, ∑ j : Fin N,
            ((1 : Matrix (Fin N) (Fin N) ℂ) j k) * (y k * star (x j)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            have hent := congrFun (congrFun hU_unit j) k
            simp only [Matrix.mul_apply, Matrix.star_apply] at hent
            rw [hent]
      _ = ∑ k : Fin N, y k * star (x k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Matrix.one_apply]
      _ = ∑ k : Fin N, y k * (starRingEnd ℂ) (x k) := rfl
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := by
    rw [finrank_euclideanSpace_fin]
  obtain ⟨b, d, hb⟩ := isometry_exists_orthonormalBasis_eigenvectors N hfin T hT_iso
  let V : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => b j i
  have hV_star_mul : star V * V = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.star_apply, V, Matrix.of_apply, Matrix.one_apply]
    have horth := orthonormal_iff_ite.mp b.orthonormal j k
    change ∑ x : Fin N, b k x * star (b j x) = if j = k then 1 else 0 at horth
    calc ∑ x : Fin N, star (b j x) * b k x
        = ∑ x : Fin N, b k x * star (b j x) :=
            Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = if j = k then 1 else 0 := horth
  have hV_det_unit : IsUnit V.det := by
    have h := congrArg Matrix.det hV_star_mul
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact IsUnit.of_mul_eq_one_right _ h
  have hV_inv : star V = V⁻¹ := (Matrix.inv_eq_left_inv hV_star_mul).symm
  have hV_mul_star : V * star V = 1 := by
    rw [hV_inv]
    exact Matrix.mul_nonsing_inv V hV_det_unit
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det _).mpr hV_det_unit
  have hUV : U.1 * V = V * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, V, Matrix.of_apply]
    have hbi := congrFun (congrArg WithLp.ofLp (hb j)) i
    change ∑ k : Fin N, U.1 i k * (b j) k = d j * (b j) i at hbi
    rw [hbi, mul_comm]
  have hU_diag : U.1 = V * Matrix.diagonal d * star V := by
    rw [← hUV, Matrix.mul_assoc, hV_mul_star, Matrix.mul_one]
  have hd_norm : ∀ j : Fin N, ‖d j‖ = 1 := by
    intro j
    have h1 : RCLike.re (inner ℂ (T (b j)) (T (b j))) = RCLike.re (inner ℂ (b j) (b j)) :=
      congrArg RCLike.re (hT_iso (b j) (b j))
    rw [hb j, inner_self_eq_norm_sq, inner_self_eq_norm_sq, norm_smul, b.orthonormal.1 j,
      mul_one] at h1
    nlinarith [norm_nonneg (d j)]
  have hd_exp : ∀ j : Fin N, Complex.exp ((Complex.arg (d j) : ℂ) * Complex.I) = d j := by
    intro j
    have h := Complex.norm_mul_exp_arg_mul_I (d j)
    rw [hd_norm j, Complex.ofReal_one, one_mul] at h
    exact h
  have hd_prod : ∏ j : Fin N, d j = 1 := by
    have hdet : U.1.det = 1 := ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).2
    rw [hU_diag, hV_inv, Matrix.det_conj hV_unit, Matrix.det_diagonal] at hdet
    exact hdet
  have hexp_sum : Complex.exp ((∑ j : Fin N, (Complex.arg (d j) : ℂ)) * Complex.I) = 1 := by
    rw [Finset.sum_mul, Complex.exp_sum]
    calc ∏ j : Fin N, Complex.exp ((Complex.arg (d j) : ℂ) * Complex.I)
        = ∏ j : Fin N, d j := Finset.prod_congr rfl fun j _ => hd_exp j
      _ = 1 := hd_prod
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_sum
  have hsum_arg : ∑ j : Fin N, Complex.arg (d j) = (m : ℝ) * (2 * Real.pi) := by
    have hcancel : ∑ j : Fin N, (Complex.arg (d j) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ)) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc (∑ j : Fin N, (Complex.arg (d j) : ℂ)) * Complex.I
          = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
        _ = ((m : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by ring
    have hre := congrArg Complex.re hcancel
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    have hrhs : ((m : ℂ) * (2 * (Real.pi : ℂ))).re = (m : ℝ) * (2 * Real.pi) := by
      have hcast : (m : ℂ) * (2 * (Real.pi : ℂ)) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [hrhs] at hre
    exact hre
  let j₀ : Fin N := ⟨0, by omega⟩
  let θ : Fin N → ℝ := fun j =>
    if j = j₀ then Complex.arg (d j) - (m : ℝ) * (2 * Real.pi) else Complex.arg (d j)
  have hθ_sum : ∑ j : Fin N, θ j = 0 := by
    have hsplit : ∑ j : Fin N, θ j =
        (∑ j : Fin N, Complex.arg (d j)) - (m : ℝ) * (2 * Real.pi) := by
      have hsub : ∀ j : Fin N,
          θ j = Complex.arg (d j) - if j = j₀ then (m : ℝ) * (2 * Real.pi) else 0 := by
        intro j
        by_cases hj : j = j₀ <;> simp [θ, hj]
      simp_rw [hsub, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit, hsum_arg, sub_self]
  have hθ_exp : ∀ j : Fin N, Complex.exp ((θ j : ℂ) * Complex.I) = d j := by
    intro j
    by_cases hj : j = j₀
    · simp only [θ, hj, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_ofNat, sub_mul, Complex.exp_sub]
      have hper : Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I) = 1 := by
        rw [mul_assoc]
        exact Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩
      rw [hper, div_one, ← hj, hd_exp j]
    · simp only [θ, hj, ↓reduceIte]
      exact hd_exp j
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j => (θ j : ℂ) * Complex.I)
  let X : Matrix (Fin N) (Fin N) ℂ := V * D * star V
  refine ⟨X, ⟨?_, ?_⟩, ?_⟩
  · have hD_star : star D = -D := by
      ext i j
      simp only [Matrix.star_apply, Matrix.neg_apply, D, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp [RCLike.star_def]
      · simp [hij, Ne.symm hij]
    simp only [X, star_mul, star_star, hD_star, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · simp only [X]
    rw [Matrix.trace_mul_comm (V * D) (star V), ← Matrix.mul_assoc, hV_star_mul, Matrix.one_mul,
      Matrix.trace_diagonal, ← Finset.sum_mul, ← Complex.ofReal_sum, hθ_sum, Complex.ofReal_zero,
      zero_mul]
  · simp only [X]
    rw [hV_inv, Matrix.exp_conj V D hV_unit, Matrix.exp_diagonal]
    have hdiag : Matrix.diagonal (NormedSpace.exp (fun j => (θ j : ℂ) * Complex.I)) =
        Matrix.diagonal d := by
      congr 1
      funext j
      simp only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
      exact hθ_exp j
    rw [hdiag, ← hV_inv, ← hU_diag]

/-- Matrix exponential `exp(t X)` commutes with `X`. -/
lemma exp_smul_mul_comm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    NormedSpace.exp (t • X) * X = X * NormedSpace.exp (t • X) := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  have hcomm : Commute (t • X) X := (Commute.refl X).smul_left t
  exact hcomm.exp_left

/-- Real-valued chain rule along left-translation one-parameter subgroups `s ↦ exp(s X) U`. -/
theorem hasDerivAt_comp_expSU_real {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : LoopEquations.IsInsuN X) {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 1 F)
    (U : SUN N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (LatticeSchwingerDyson.expSU X hX s * U).1)
      (leftDerivMat X F (LatticeSchwingerDyson.expSU X hX t * U).1) t := by
  have hd := LatticeSchwingerDyson.hasDerivAt_expMat_mul X U.1 t
  have hFd : HasFDerivAt F (fderiv ℝ F (LatticeSchwingerDyson.expSU X hX t * U).1)
      (LatticeSchwingerDyson.expSU X hX t * U).1 :=
    (hF.differentiable one_ne_zero _).hasFDerivAt
  have hcomp := hFd.comp_hasDerivAt t hd
  have hcomm : (NormedSpace.exp (t • X) * X * U.1 : Matrix (Fin N) (Fin N) ℂ) =
      leftMulCLM X (LatticeSchwingerDyson.expSU X hX t * U).1 := by
    rw [leftMulCLM_eq_matrix_mul]
    change NormedSpace.exp (t • X) * X * U.1 = X * (NormedSpace.exp (t • X) * U.1)
    rw [exp_smul_mul_comm, Matrix.mul_assoc]
  unfold leftDerivMat
  rw [← hcomm]
  exact hcomp

/-- If two `C¹` ambient functions agree pointwise on `SU(N)`, their left-invariant derivatives
    along any `X ∈ su(N)` agree pointwise on `SU(N)`. -/
lemma leftDerivMat_eq_of_eq_on_SUN {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : LoopEquations.IsInsuN X) {F G : (Fin N → Fin N → ℂ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (heq : ∀ U : SUN N, F U.1 = G U.1) (U : SUN N) :
    leftDerivMat X F U.1 = leftDerivMat X G U.1 := by
  have hdF := hasDerivAt_comp_expSU_real X hX hF U 0
  have hdG := hasDerivAt_comp_expSU_real X hX hG U 0
  have hfun : (fun s : ℝ => F (LatticeSchwingerDyson.expSU X hX s * U).1) =
      fun s : ℝ => G (LatticeSchwingerDyson.expSU X hX s * U).1 :=
    funext fun s => heq _
  rw [hfun] at hdF
  have h0 : LatticeSchwingerDyson.expSU X hX 0 * U = U := by
    ext i j
    change (NormedSpace.exp ((0 : ℝ) • X) * U.1) i j = U.1 i j
    simp [NormedSpace.exp_zero]
  rw [h0] at hdF hdG
  exact hdF.unique hdG

/-- If two `C²` ambient functions agree pointwise on `SU(N)`, their Casimir Laplacians agree
    pointwise on `SU(N)`. -/
lemma laplacianSUN_eq_of_eq_on_SUN {N : ℕ} {F G : (Fin N → Fin N → ℂ) → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (heq : ∀ U : SUN N, F U.1 = G U.1) (U : SUN N) :
    laplacianSUN N F U = laplacianSUN N G U := by
  unfold laplacianSUN laplacianAmbient
  refine Finset.sum_congr rfl fun a _ => ?_
  have hDaF : ContDiff ℝ 1 (leftDerivSUN N a F) := contDiff_leftDerivSUN a hF (by norm_num)
  have hDaG : ContDiff ℝ 1 (leftDerivSUN N a G) := contDiff_leftDerivSUN a hG (by norm_num)
  have heq_a : ∀ V : SUN N, leftDerivSUN N a F V.1 = leftDerivSUN N a G V.1 := fun V =>
    leftDerivMat_eq_of_eq_on_SUN (gellMann N a) (gellMann_isInsuN N a)
      (hF.of_le (by norm_num)) (hG.of_le (by norm_num)) heq V
  exact leftDerivMat_eq_of_eq_on_SUN (gellMann N a) (gellMann_isInsuN N a) hDaF hDaG heq_a U

/-- Expanding any `X ∈ su(N)` in the Gell-Mann basis with explicitly real coordinates. -/
lemma gellMann_complete_real {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    X = ∑ a : GellMannIndex N, (-2 * (Matrix.trace (gellMann N a * X)).re) • gellMann N a := by
  have hcomp := gellMann_complete X hX
  conv_lhs => rw [hcomp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_smul_eq_ofReal_smul]
  congr 1
  have hre := trace_mul_eq_re_of_isInsuN (gellMann_isInsuN N a) hX
  rw [Complex.ofReal_mul, hre]
  norm_num

/-- **Zero-gradient rigidity on `SU(N)`**: if `F ∈ C¹` satisfies `Γ(F, F)(U) = 0` for all
    `U ∈ SU(N)` (`N ≥ 1`), then `F` is constant on `SU(N)`. -/
theorem eq_const_of_gammaSUN_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {F : (Fin N → Fin N → ℂ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hgam : ∀ U : SUN N, gammaSUN N F U = 0) (U : SUN N) :
    F U.1 = F (1 : SUN N).1 := by
  have hDa_zero : ∀ (a : GellMannIndex N) (V : SUN N), leftDerivSUN N a F V.1 = 0 := by
    intro a V
    have hsum : ∑ b : GellMannIndex N, (leftDerivSUN N b F V.1) ^ 2 = 0 := by
      have h := hgam V
      unfold gammaSUN gammaAmbient at h
      simpa only [sq] using h
    have hsq : (leftDerivSUN N a F V.1) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hsum a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp hsq
  have hDX_zero : ∀ (X : Matrix (Fin N) (Fin N) ℂ), LoopEquations.IsInsuN X →
      ∀ V : SUN N, leftDerivMat X F V.1 = 0 := by
    intro X hX V
    let Vm : Fin N → Fin N → ℂ := V.1
    change fderiv ℝ F Vm (leftMulCLM X Vm) = 0
    rw [gellMann_complete_real hX, leftMulCLM_sum_apply, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [leftMulCLM_smul_apply, map_smul, smul_eq_mul]
    have ha : fderiv ℝ F Vm (leftMulCLM (gellMann N a) Vm) = 0 := hDa_zero a V
    rw [ha, mul_zero]
  obtain ⟨X, hX, hExp⟩ := exists_isInsuN_exp_eq hN U
  let g : ℝ → ℝ := fun s => F (LatticeSchwingerDyson.expSU X hX s * 1).1
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hd := hasDerivAt_comp_expSU_real X hX hF (1 : SUN N) s
    rw [hDX_zero X hX _] at hd
    exact hd
  have hg_const : g 1 = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) 1 0
  have hg1 : g 1 = F U.1 := by
    change F ((NormedSpace.exp ((1 : ℝ) • X) * (1 : Matrix (Fin N) (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ)) = F U.1
    rw [one_smul, Matrix.mul_one, hExp]
  have hg0 : g 0 = F (1 : SUN N).1 := by
    change F ((NormedSpace.exp ((0 : ℝ) • X) * (1 : Matrix (Fin N) (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ)) = F (1 : SUN N).1
    rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
    rfl
  rw [← hg1, ← hg0]
  exact hg_const

/-! ## 2. Exact Fundamental Casimir Eigenfunction `L(Re U_{00}) = -C_F(N) Re U_{00}` -/

/-- Every continuous `ℝ`-linear functional on `M_N(ℂ)` is an exact eigenfunction of the
    `SU(N)` Casimir Laplacian with eigenvalue `-C_F(N) = -(N² - 1) / (2N)`. -/
theorem laplacianAmbient_clm {N : ℕ} (hN : 1 ≤ N)
    (φ : (Fin N → Fin N → ℂ) →L[ℝ] ℝ) (V : Fin N → Fin N → ℂ) :
    laplacianAmbient N φ V = -(LoopEquations.quadraticCasimir N) * φ V := by
  have h1 : ∀ X : Matrix (Fin N) (Fin N) ℂ,
      leftDerivMat X φ = (φ.comp (leftMulCLM X) : (Fin N → Fin N → ℂ) → ℝ) := by
    intro X
    funext W
    unfold leftDerivMat
    rw [φ.fderiv]
    rfl
  have h2 : ∀ a : GellMannIndex N,
      leftDerivSUN N a (leftDerivSUN N a φ) V =
        φ (leftMulCLM (gellMann N a * gellMann N a) V) := by
    intro a
    unfold leftDerivSUN
    rw [h1 (gellMann N a)]
    unfold leftDerivMat
    rw [(φ.comp (leftMulCLM (gellMann N a))).fderiv, ContinuousLinearMap.comp_apply,
      leftMulCLM_comp_apply]
  unfold laplacianAmbient
  simp_rw [h2]
  rw [← map_sum, ← leftMulCLM_sum_apply, gellMann_casimir hN]
  have hsmul : leftMulCLM (-((LoopEquations.quadraticCasimir N : ℝ) : ℂ) •
      (1 : Matrix (Fin N) (Fin N) ℂ)) V =
      (-(LoopEquations.quadraticCasimir N)) • V := by
    funext i j
    simp only [leftMulCLM_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Pi.smul_apply, Complex.real_smul, Complex.ofReal_neg, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsmul, map_smul, smul_eq_mul]

/-- The real part of matrix entry `(i, j)` as a continuous `ℝ`-linear functional. -/
def matEntryReCLM (N : ℕ) (i j : Fin N) : (Fin N → Fin N → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (M i j).re
      map_add' := fun M M' => by simp
      map_smul' := fun c M => by simp [Complex.real_smul] }

/-- The imaginary part of matrix entry `(i, j)` as a continuous `ℝ`-linear functional. -/
def matEntryImCLM (N : ℕ) (i j : Fin N) : (Fin N → Fin N → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (M i j).im
      map_add' := fun M M' => by simp
      map_smul' := fun c M => by simp [Complex.real_smul] }

@[simp] lemma matEntryReCLM_apply (N : ℕ) (i j : Fin N) (M : Fin N → Fin N → ℂ) :
    matEntryReCLM N i j M = (M i j).re := rfl

@[simp] lemma matEntryImCLM_apply (N : ℕ) (i j : Fin N) (M : Fin N → Fin N → ℂ) :
    matEntryImCLM N i j M = (M i j).im := rfl

/-- Exact Casimir eigenvalue on the matrix coordinate `Re(U_{ij})`:
    `L (Re U_{ij}) = -C_F(N) Re U_{ij}`. -/
theorem laplacianSUN_re_entry {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (U : SUN N) :
    laplacianSUN N (fun M => (M i j).re) U =
      -(LoopEquations.quadraticCasimir N) * (U.1 i j).re :=
  laplacianAmbient_clm hN (matEntryReCLM N i j) U.1

/-! ## 3. Degree-`≤ k` Matrix Polynomials `PolyDegLe N k` & Exact `SU(N)` Haar Poincaré Inequality -/

/-- Index type for the `2N²` real coordinates `Re(M_{ij}), Im(M_{ij})` of `M ∈ M_N(ℂ)`. -/
abbrev MatCoord (N : ℕ) := Fin N × Fin N × Bool

/-- Evaluation of real coordinate `v = (i, j, b)` on `M : Fin N → Fin N → ℂ`. -/
def matCoordVal {N : ℕ} (M : Fin N → Fin N → ℂ) : MatCoord N → ℝ
  | (i, j, false) => (M i j).re
  | (i, j, true) => (M i j).im

/-- Continuous `ℝ`-linear coordinate projection on `M_N(ℂ)`. -/
def matCoordCLM (N : ℕ) : MatCoord N → ((Fin N → Fin N → ℂ) →L[ℝ] ℝ)
  | (i, j, false) => matEntryReCLM N i j
  | (i, j, true) => matEntryImCLM N i j

@[simp] lemma matCoordCLM_apply {N : ℕ} (v : MatCoord N) (M : Fin N → Fin N → ℂ) :
    matCoordCLM N v M = matCoordVal M v := by
  rcases v with ⟨i, j, b⟩
  cases b <;> rfl

/-- Finite-dimensional real vector space of polynomials of total degree `≤ k` in the
    `2N²` real matrix coordinates `Re(M_{ij}), Im(M_{ij})`. -/
abbrev PolyDegLe (N k : ℕ) := MvPolynomial.restrictTotalDegree (MatCoord N) ℝ k

/-- Ambient evaluation of an `MvPolynomial (MatCoord N) ℝ` on `M_N(ℂ)`. -/
def evalMvPoly {N : ℕ} (p : MvPolynomial (MatCoord N) ℝ) (M : Fin N → Fin N → ℂ) : ℝ :=
  MvPolynomial.eval (matCoordVal M) p

/-- Ambient evaluation of a degree-`≤ k` matrix polynomial `f : PolyDegLe N k`. -/
def evalPoly {N k : ℕ} (f : PolyDegLe N k) : (Fin N → Fin N → ℂ) → ℝ :=
  evalMvPoly f.1

lemma contDiff_evalMvPoly {N : ℕ} (n : WithTop ℕ∞) (p : MvPolynomial (MatCoord N) ℝ) :
    ContDiff ℝ n (evalMvPoly p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h : evalMvPoly (MvPolynomial.C a : MvPolynomial (MatCoord N) ℝ) = fun _ => a := by
        funext M; simp [evalMvPoly]
      rw [h]
      exact contDiff_const
  | add p q hp hq =>
      have h : evalMvPoly (p + q) = fun M => evalMvPoly p M + evalMvPoly q M := by
        funext M; simp [evalMvPoly]
      rw [h]
      exact hp.add hq
  | mul_X p v hp =>
      have h : evalMvPoly (p * MvPolynomial.X v) =
          fun M => evalMvPoly p M * matCoordCLM N v M := by
        funext M; simp [evalMvPoly]
      rw [h]
      exact hp.mul (matCoordCLM N v).contDiff

lemma contDiff_evalPoly {N k : ℕ} (n : WithTop ℕ∞) (f : PolyDegLe N k) :
    ContDiff ℝ n (evalPoly f) :=
  contDiff_evalMvPoly n f.1

/-- Formal linear polynomial representing `D_a (coord v)(M) = coord v (T_a * M)`. -/
def polyDerivCoeff (N : ℕ) (a : GellMannIndex N) :
    MatCoord N → MvPolynomial (MatCoord N) ℝ
  | (i, j, false) =>
      ∑ m : Fin N,
        (MvPolynomial.C (gellMann N a i m).re * MvPolynomial.X (m, j, false) -
         MvPolynomial.C (gellMann N a i m).im * MvPolynomial.X (m, j, true))
  | (i, j, true) =>
      ∑ m : Fin N,
        (MvPolynomial.C (gellMann N a i m).re * MvPolynomial.X (m, j, true) +
         MvPolynomial.C (gellMann N a i m).im * MvPolynomial.X (m, j, false))

lemma totalDegree_polyDerivCoeff_le_one (N : ℕ) (a : GellMannIndex N) (v : MatCoord N) :
    (polyDerivCoeff N a v).totalDegree ≤ 1 := by
  rcases v with ⟨i, j, b⟩
  cases b with
  | false =>
      unfold polyDerivCoeff
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
  | true =>
      unfold polyDerivCoeff
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])

lemma evalMvPoly_polyDerivCoeff (N : ℕ) (a : GellMannIndex N) (v : MatCoord N)
    (M : Fin N → Fin N → ℂ) :
    evalMvPoly (polyDerivCoeff N a v) M =
      leftDerivSUN N a (evalMvPoly (MvPolynomial.X v)) M := by
  have hX : evalMvPoly (MvPolynomial.X v) = (matCoordCLM N v : (Fin N → Fin N → ℂ) → ℝ) := by
    funext W; simp [evalMvPoly]
  rw [hX]
  unfold leftDerivSUN leftDerivMat
  rw [(matCoordCLM N v).fderiv, matCoordCLM_apply]
  rcases v with ⟨i, j, b⟩
  cases b with
  | false =>
      simp only [evalMvPoly, polyDerivCoeff, map_sum, map_sub, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, matCoordVal, leftMulCLM_apply,
        Complex.re_sum, Complex.mul_re]
  | true =>
      simp only [evalMvPoly, polyDerivCoeff, map_sum, map_add, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, matCoordVal, leftMulCLM_apply,
        Complex.im_sum, Complex.mul_im]

/-- Formal algebraic Gell-Mann derivation `D_a` on `MvPolynomial (MatCoord N) ℝ`. -/
def polyLeftDeriv (N : ℕ) (a : GellMannIndex N) (p : MvPolynomial (MatCoord N) ℝ) :
    MvPolynomial (MatCoord N) ℝ :=
  ∑ v : MatCoord N, MvPolynomial.pderiv v p * polyDerivCoeff N a v

/-- Formal algebraic Casimir Laplacian `L = ∑_a D_a²` on `MvPolynomial (MatCoord N) ℝ`. -/
def polyLaplacian (N : ℕ) (p : MvPolynomial (MatCoord N) ℝ) :
    MvPolynomial (MatCoord N) ℝ :=
  ∑ a : GellMannIndex N, polyLeftDeriv N a (polyLeftDeriv N a p)

/-- Multiplying a coordinate derivative `pderiv v p` by a polynomial of degree `≤ 1`
    never increases total degree. -/
lemma totalDegree_pderiv_mul_le {σ : Type*} [DecidableEq σ] (v : σ)
    (p q : MvPolynomial σ ℝ) (hq : q.totalDegree ≤ 1) :
    (MvPolynomial.pderiv v p * q).totalDegree ≤ p.totalDegree := by
  by_cases hp0 : p.totalDegree = 0
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0]
    simp
  · have hpd : (MvPolynomial.pderiv v p).totalDegree ≤ p.totalDegree - 1 := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have hcoeff : (MvPolynomial.pderiv v p).coeff m ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_pderiv] at hcoeff
      have hmem : m + Finsupp.single v 1 ∈ p.support := by
        rw [MvPolynomial.mem_support_iff]
        intro hc
        rw [hc, zero_mul] at hcoeff
        exact hcoeff rfl
      have hle : (m + Finsupp.single v 1).sum (fun _ e => e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hmem
      have hadd : (m + Finsupp.single v 1).sum (fun _ e => e) =
          m.sum (fun _ e => e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      omega
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

lemma totalDegree_polyLeftDeriv_le (N : ℕ) (a : GellMannIndex N)
    (p : MvPolynomial (MatCoord N) ℝ) :
    (polyLeftDeriv N a p).totalDegree ≤ p.totalDegree := by
  unfold polyLeftDeriv
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ => ?_)
  exact totalDegree_pderiv_mul_le v p _ (totalDegree_polyDerivCoeff_le_one N a v)

lemma totalDegree_polyLaplacian_le (N : ℕ) (p : MvPolynomial (MatCoord N) ℝ) :
    (polyLaplacian N p).totalDegree ≤ p.totalDegree := by
  unfold polyLaplacian
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
  exact (totalDegree_polyLeftDeriv_le N a _).trans (totalDegree_polyLeftDeriv_le N a p)

lemma evalMvPoly_polyLeftDeriv (N : ℕ) (a : GellMannIndex N)
    (p : MvPolynomial (MatCoord N) ℝ) (M : Fin N → Fin N → ℂ) :
    evalMvPoly (polyLeftDeriv N a p) M = leftDerivSUN N a (evalMvPoly p) M := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      have hlhs : polyLeftDeriv N a (MvPolynomial.C c) = 0 := by
        unfold polyLeftDeriv
        simp
      have hC : evalMvPoly (MvPolynomial.C c : MvPolynomial (MatCoord N) ℝ) = fun _ => c := by
        funext W; simp [evalMvPoly]
      rw [hlhs, hC]
      simp [evalMvPoly, leftDerivSUN, leftDerivMat]
  | add p q hp hq =>
      have hadd_poly : polyLeftDeriv N a (p + q) =
          polyLeftDeriv N a p + polyLeftDeriv N a q := by
        unfold polyLeftDeriv
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      have hadd_ev : evalMvPoly (p + q) = fun W => evalMvPoly p W + evalMvPoly q W := by
        funext W; simp [evalMvPoly]
      rw [hadd_poly, hadd_ev]
      have hev_add : evalMvPoly (polyLeftDeriv N a p + polyLeftDeriv N a q) M =
          evalMvPoly (polyLeftDeriv N a p) M + evalMvPoly (polyLeftDeriv N a q) M := by
        simp [evalMvPoly]
      rw [hev_add, hp, hq]
      unfold leftDerivSUN
      exact (leftDerivMat_add (gellMann N a) (contDiff_evalMvPoly 1 p)
        (contDiff_evalMvPoly 1 q) M).symm
  | mul_X p v hp =>
      have hmul_poly : polyLeftDeriv N a (p * MvPolynomial.X v) =
          polyLeftDeriv N a p * MvPolynomial.X v + p * polyDerivCoeff N a v := by
        unfold polyLeftDeriv
        simp_rw [MvPolynomial.pderiv_mul, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => by ring
        · simp_rw [MvPolynomial.pderiv_X, Pi.single_apply]
          calc ∑ w : MatCoord N, (p * (if v = w then (1 : MvPolynomial (MatCoord N) ℝ) else 0)) *
                  polyDerivCoeff N a w
              = ∑ w : MatCoord N, if w = v then p * polyDerivCoeff N a w else 0 := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  by_cases hw : w = v
                  · subst hw; simp
                  · simp [hw, Ne.symm hw]
            _ = p * polyDerivCoeff N a v := by simp
      have hmul_ev : evalMvPoly (p * MvPolynomial.X v) =
          fun W => evalMvPoly p W * evalMvPoly (MvPolynomial.X v) W := by
        funext W; simp [evalMvPoly]
      rw [hmul_poly, hmul_ev]
      have hev_add : evalMvPoly (polyLeftDeriv N a p * MvPolynomial.X v + p * polyDerivCoeff N a v) M =
          evalMvPoly (polyLeftDeriv N a p) M * evalMvPoly (MvPolynomial.X v) M +
            evalMvPoly p M * evalMvPoly (polyDerivCoeff N a v) M := by
        simp [evalMvPoly]
      rw [hev_add, hp, evalMvPoly_polyDerivCoeff]
      unfold leftDerivSUN
      exact (leftDerivMat_mul (gellMann N a) (contDiff_evalMvPoly 1 p)
        (contDiff_evalMvPoly 1 (MvPolynomial.X v)) M).symm

lemma evalMvPoly_polyLaplacian (N : ℕ) (p : MvPolynomial (MatCoord N) ℝ)
    (M : Fin N → Fin N → ℂ) :
    evalMvPoly (polyLaplacian N p) M = laplacianAmbient N (evalMvPoly p) M := by
  unfold polyLaplacian laplacianAmbient
  have hev : evalMvPoly (∑ a : GellMannIndex N, polyLeftDeriv N a (polyLeftDeriv N a p)) M =
      ∑ a : GellMannIndex N, evalMvPoly (polyLeftDeriv N a (polyLeftDeriv N a p)) M := by
    simp [evalMvPoly]
  rw [hev]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [evalMvPoly_polyLeftDeriv]
  have hfun : evalMvPoly (polyLeftDeriv N a p) = leftDerivSUN N a (evalMvPoly p) :=
    funext fun W => evalMvPoly_polyLeftDeriv N a p W
  rw [hfun]

/-- Single-link `SU(N)` Haar variance of an ambient observable `F`. -/
def sunHaarVar (N : ℕ) (F : (Fin N → Fin N → ℂ) → ℝ) : ℝ :=
  ∫ U : SUN N, (F U.1 - ∫ V : SUN N, F V.1 ∂(SUNHaar.sunHaarMeasure N)) ^ 2
    ∂(SUNHaar.sunHaarMeasure N)

/-- Evaluation of degree-`≤ k` polynomials as functions on `SU(N)`. -/
def evalPolySUNLin (N k : ℕ) : PolyDegLe N k →ₗ[ℝ] (SUN N → ℝ) where
  toFun f U := evalPoly f U.1
  map_add' f g := by funext U; simp [evalPoly, evalMvPoly]
  map_smul' c f := by funext U; simp [evalPoly, evalMvPoly, smul_eq_mul]

/-- The finite-dimensional subspace of `SUN N → ℝ` spanned by degree-`≤ k` matrix polynomials. -/
abbrev PolyFunSpace (N k : ℕ) : Submodule ℝ (SUN N → ℝ) :=
  LinearMap.range (evalPolySUNLin N k)

/-- Dedicated wrapper carrying the Haar `L²` inner-product geometry on `PolyFunSpace N k`
    without any topology conflict from the pointwise product topology on `SUN N → ℝ`. -/
structure PolyL2 (N k : ℕ) where
  toSub : PolyFunSpace N k

namespace PolyL2

@[ext] lemma ext {N k : ℕ} {x y : PolyL2 N k} (h : ∀ U : SUN N, x.toSub.1 U = y.toSub.1 U) :
    x = y := by
  cases x; cases y
  congr 1
  apply Subtype.ext
  funext U
  exact h U

instance instZero (N k : ℕ) : Zero (PolyL2 N k) := ⟨⟨0⟩⟩
instance instAdd (N k : ℕ) : Add (PolyL2 N k) := ⟨fun x y => ⟨x.toSub + y.toSub⟩⟩
instance instNeg (N k : ℕ) : Neg (PolyL2 N k) := ⟨fun x => ⟨-x.toSub⟩⟩
instance instSub (N k : ℕ) : Sub (PolyL2 N k) := ⟨fun x y => ⟨x.toSub - y.toSub⟩⟩

instance instAddCommGroup (N k : ℕ) : AddCommGroup (PolyL2 N k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by cases x; cases y; cases z; exact congrArg PolyL2.mk (add_assoc _ _ _)
  zero_add x := by cases x; exact congrArg PolyL2.mk (zero_add _)
  add_zero x := by cases x; exact congrArg PolyL2.mk (add_zero _)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg x y := by cases x; cases y; exact congrArg PolyL2.mk (sub_eq_add_neg _ _)
  neg_add_cancel x := by cases x; exact congrArg PolyL2.mk (neg_add_cancel _)
  add_comm x y := by cases x; cases y; exact congrArg PolyL2.mk (add_comm _ _)

instance instModule (N k : ℕ) : Module ℝ (PolyL2 N k) where
  smul c x := ⟨c • x.toSub⟩
  one_smul x := by cases x; exact congrArg PolyL2.mk (one_smul ℝ _)
  mul_smul c d x := by cases x; exact congrArg PolyL2.mk (mul_smul c d _)
  smul_zero c := congrArg PolyL2.mk (smul_zero c)
  smul_add c x y := by cases x; cases y; exact congrArg PolyL2.mk (smul_add c _ _)
  add_smul c d x := by cases x; exact congrArg PolyL2.mk (add_smul c d _)
  zero_smul x := by cases x; exact congrArg PolyL2.mk (zero_smul ℝ _)

@[simp] lemma zero_val {N k : ℕ} (U : SUN N) : (0 : PolyL2 N k).toSub.1 U = 0 := rfl
@[simp] lemma add_val {N k : ℕ} (x y : PolyL2 N k) (U : SUN N) :
    (x + y).toSub.1 U = x.toSub.1 U + y.toSub.1 U := rfl
@[simp] lemma sub_val {N k : ℕ} (x y : PolyL2 N k) (U : SUN N) :
    (x - y).toSub.1 U = x.toSub.1 U - y.toSub.1 U := rfl
@[simp] lemma smul_val {N k : ℕ} (c : ℝ) (x : PolyL2 N k) (U : SUN N) :
    (c • x).toSub.1 U = c * x.toSub.1 U := rfl

/-- Linear equivalence identifying `PolyL2 N k` with `PolyFunSpace N k`. -/
def toSubEquiv (N k : ℕ) : PolyL2 N k ≃ₗ[ℝ] PolyFunSpace N k where
  toFun := PolyL2.toSub
  invFun := PolyL2.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional (N k : ℕ) : Module.Finite ℝ (PolyL2 N k) :=
  haveI : Module.Finite ℝ (PolyFunSpace N k) := LinearMap.finiteDimensional_range _
  Module.Finite.equiv (toSubEquiv N k).symm

/-- Every element of `PolyL2 N k` is represented by some polynomial `f : PolyDegLe N k`. -/
lemma exists_rep {N k : ℕ} (x : PolyL2 N k) :
    ∃ f : PolyDegLe N k, ∀ U : SUN N, x.toSub.1 U = evalPoly f U.1 := by
  obtain ⟨f, hf⟩ := x.toSub.2
  exact ⟨f, fun U => (congrFun hf U).symm⟩

/-- Choose a canonical polynomial representative for `x : PolyL2 N k`. -/
def rep {N k : ℕ} (x : PolyL2 N k) : PolyDegLe N k :=
  (exists_rep x).choose

lemma rep_spec {N k : ℕ} (x : PolyL2 N k) (U : SUN N) :
    x.toSub.1 U = evalPoly (rep x) U.1 :=
  (exists_rep x).choose_spec U

lemma continuous_val {N k : ℕ} (x : PolyL2 N k) : Continuous x.toSub.1 := by
  have heq : x.toSub.1 = fun U : SUN N => evalPoly (rep x) U.1 := funext (rep_spec x)
  rw [heq]
  exact continuous_comp_sun (contDiff_evalPoly 0 (rep x)).continuous

/-- `InnerProductSpace.Core` given by the normalized Haar `L²` inner product on `SU(N)`. -/
@[instance_reducible]
def innerCore (N k : ℕ) : InnerProductSpace.Core ℝ (PolyL2 N k) where
  inner x y := ∫ U : SUN N, x.toSub.1 U * y.toSub.1 U ∂(SUNHaar.sunHaarMeasure N)
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    refine integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]
    exact integral_nonneg fun U => mul_self_nonneg _
  add_left x y z := by
    have h1 : Integrable (fun U : SUN N => x.toSub.1 U * z.toSub.1 U) (SUNHaar.sunHaarMeasure N) :=
      integrable_of_continuous_sun ((continuous_val x).mul (continuous_val z))
    have h2 : Integrable (fun U : SUN N => y.toSub.1 U * z.toSub.1 U) (SUNHaar.sunHaarMeasure N) :=
      integrable_of_continuous_sun ((continuous_val y).mul (continuous_val z))
    have hpt : (fun U : SUN N => (x + y).toSub.1 U * z.toSub.1 U) =
        fun U => x.toSub.1 U * z.toSub.1 U + y.toSub.1 U * z.toSub.1 U := by
      funext U; simp only [add_val]; ring
    rw [hpt, integral_add h1 h2]
  smul_left x y r := by
    simp only [starRingEnd_apply, star_trivial]
    have hpt : (fun U : SUN N => (r • x).toSub.1 U * y.toSub.1 U) =
        fun U => r * (x.toSub.1 U * y.toSub.1 U) := by
      funext U; simp only [smul_val]; ring
    rw [hpt, integral_const_mul]
  definite x hx := by
    ext U
    rw [zero_val]
    by_contra hne
    have hcont : Continuous (fun V : SUN N => x.toSub.1 V * x.toSub.1 V) :=
      (continuous_val x).mul (continuous_val x)
    have hint : Integrable (fun V : SUN N => x.toSub.1 V * x.toSub.1 V) (SUNHaar.sunHaarMeasure N) :=
      integrable_of_continuous_sun hcont
    have hpos : 0 < ∫ V : SUN N, x.toSub.1 V * x.toSub.1 V ∂(SUNHaar.sunHaarMeasure N) :=
      MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hcont hint
        (fun V => mul_self_nonneg _) (mul_self_ne_zero.mpr hne)
    exact hpos.ne' hx

instance instNormedAddCommGroup (N k : ℕ) : NormedAddCommGroup (PolyL2 N k) :=
  (innerCore N k).toNormedAddCommGroup

instance instInnerProductSpace (N k : ℕ) : InnerProductSpace ℝ (PolyL2 N k) :=
  InnerProductSpace.ofCore (innerCore N k).toCore

lemma inner_eq {N k : ℕ} (x y : PolyL2 N k) :
    inner ℝ x y = ∫ U : SUN N, x.toSub.1 U * y.toSub.1 U ∂(SUNHaar.sunHaarMeasure N) := rfl

lemma norm_sq_eq {N k : ℕ} (x : PolyL2 N k) :
    ‖x‖ ^ 2 = ∫ U : SUN N, (x.toSub.1 U) ^ 2 ∂(SUNHaar.sunHaarMeasure N) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  refine integral_congr_ae (Eventually.of_forall fun U => (sq _).symm)

/-- Embed a degree-`≤ k` polynomial into `PolyL2 N k`. -/
def ofPoly {N k : ℕ} (f : PolyDegLe N k) : PolyL2 N k :=
  ⟨⟨evalPolySUNLin N k f, ⟨f, rfl⟩⟩⟩

@[simp] lemma ofPoly_val {N k : ℕ} (f : PolyDegLe N k) (U : SUN N) :
    (ofPoly f).toSub.1 U = evalPoly f U.1 := rfl

/-- Constant function `1` in `PolyL2 N k`. -/
def oneVec (N k : ℕ) : PolyL2 N k :=
  ofPoly ⟨MvPolynomial.C 1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le k)⟩

@[simp] lemma oneVec_apply (N k : ℕ) (U : SUN N) : (oneVec N k).toSub.1 U = 1 := by
  simp [oneVec, ofPoly, evalPolySUNLin, evalPoly, evalMvPoly]

/-- Negative Casimir Laplacian `-L` acting as a linear endomorphism on `PolyL2 N k`. -/
def negLapOp (N k : ℕ) : PolyL2 N k →ₗ[ℝ] PolyL2 N k where
  toFun x :=
    let p := -polyLaplacian N (rep x).1
    have hp : p ∈ PolyDegLe N k := by
      rw [MvPolynomial.mem_restrictTotalDegree]
      have h0 : (rep x).1.totalDegree ≤ k :=
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (rep x).2
      change (-polyLaplacian N (rep x).1).totalDegree ≤ k
      rw [MvPolynomial.totalDegree_neg]
      exact (totalDegree_polyLaplacian_le N _).trans h0
    ofPoly ⟨p, hp⟩
  map_add' x y := by
    ext U
    let Um : Fin N → Fin N → ℂ := U.1
    have hxy : ∀ V : SUN N, evalPoly (rep (x + y)) V.1 =
        evalPoly (rep x + rep y) V.1 := fun V => by
      rw [← rep_spec (x + y) V, add_val, rep_spec x V, rep_spec y V]
      simp [evalPoly, evalMvPoly]
    have hlap := laplacianSUN_eq_of_eq_on_SUN (contDiff_evalPoly 2 (rep (x + y)))
      (contDiff_evalPoly 2 (rep x + rep y)) hxy U
    have hpoly_add : polyLaplacian N (rep x + rep y).1 =
        polyLaplacian N (rep x).1 + polyLaplacian N (rep y).1 := by
      have hD : ∀ a p q, polyLeftDeriv N a (p + q) =
          polyLeftDeriv N a p + polyLeftDeriv N a q := fun a p q => by
        unfold polyLeftDeriv; simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      unfold polyLaplacian
      change ∑ a, polyLeftDeriv N a (polyLeftDeriv N a ((rep x).1 + (rep y).1)) = _
      simp_rw [hD, Finset.sum_add_distrib]
    have hlin : laplacianSUN N (evalPoly (rep x + rep y)) U =
        laplacianSUN N (evalPoly (rep x)) U + laplacianSUN N (evalPoly (rep y)) U := by
      change laplacianAmbient N (evalMvPoly (rep x + rep y).1) Um =
        laplacianAmbient N (evalMvPoly (rep x).1) Um + laplacianAmbient N (evalMvPoly (rep y).1) Um
      rw [← evalMvPoly_polyLaplacian, ← evalMvPoly_polyLaplacian, ← evalMvPoly_polyLaplacian,
        hpoly_add]
      simp [evalMvPoly]
    change evalMvPoly (-polyLaplacian N (rep (x + y)).1) Um =
      evalMvPoly (-polyLaplacian N (rep x).1) Um + evalMvPoly (-polyLaplacian N (rep y).1) Um
    have hneg : ∀ p : MvPolynomial (MatCoord N) ℝ, evalMvPoly (-p) Um = -evalMvPoly p Um :=
      fun p => by simp [evalMvPoly]
    rw [hneg, hneg, hneg, evalMvPoly_polyLaplacian, evalMvPoly_polyLaplacian,
      evalMvPoly_polyLaplacian]
    change -(laplacianSUN N (evalPoly (rep (x + y))) U) =
      -(laplacianSUN N (evalPoly (rep x)) U) + -(laplacianSUN N (evalPoly (rep y)) U)
    rw [hlap, hlin]
    ring
  map_smul' c x := by
    ext U
    let Um : Fin N → Fin N → ℂ := U.1
    have hcx : ∀ V : SUN N, evalPoly (rep (c • x)) V.1 = evalPoly (c • rep x) V.1 := fun V => by
      rw [← rep_spec (c • x) V, smul_val, rep_spec x V]
      simp [evalPoly, evalMvPoly, Algebra.smul_def]
    have hlap := laplacianSUN_eq_of_eq_on_SUN (contDiff_evalPoly 2 (rep (c • x)))
      (contDiff_evalPoly 2 (c • rep x)) hcx U
    have hsmul_poly : polyLaplacian N (c • rep x).1 = c • polyLaplacian N (rep x).1 := by
      have hD : ∀ a (p : MvPolynomial (MatCoord N) ℝ),
          polyLeftDeriv N a (c • p) = c • polyLeftDeriv N a p := fun a p => by
        unfold polyLeftDeriv
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ => by
          rw [(MvPolynomial.pderiv v).map_smul c p, smul_mul_assoc]
      unfold polyLaplacian
      change ∑ a, polyLeftDeriv N a (polyLeftDeriv N a (c • (rep x).1)) = _
      simp_rw [hD, ← Finset.smul_sum]
    have hlin : laplacianSUN N (evalPoly (c • rep x)) U =
        c * laplacianSUN N (evalPoly (rep x)) U := by
      change laplacianAmbient N (evalMvPoly (c • rep x).1) Um =
        c * laplacianAmbient N (evalMvPoly (rep x).1) Um
      rw [← evalMvPoly_polyLaplacian, ← evalMvPoly_polyLaplacian, hsmul_poly]
      simp [evalMvPoly, Algebra.smul_def]
    change evalMvPoly (-polyLaplacian N (rep (c • x)).1) Um =
      c * evalMvPoly (-polyLaplacian N (rep x).1) Um
    have hneg : ∀ p : MvPolynomial (MatCoord N) ℝ, evalMvPoly (-p) Um = -evalMvPoly p Um :=
      fun p => by simp [evalMvPoly]
    rw [hneg, hneg, evalMvPoly_polyLaplacian, evalMvPoly_polyLaplacian]
    change -(laplacianSUN N (evalPoly (rep (c • x))) U) =
      c * -(laplacianSUN N (evalPoly (rep x)) U)
    rw [hlap, hlin]
    ring

lemma negLapOp_apply_val {N k : ℕ} (x : PolyL2 N k) (f : PolyDegLe N k)
    (hf : ∀ U : SUN N, x.toSub.1 U = evalPoly f U.1) (U : SUN N) :
    (negLapOp N k x).toSub.1 U = -laplacianSUN N (evalPoly f) U := by
  let Um : Fin N → Fin N → ℂ := U.1
  have heq : ∀ V : SUN N, evalPoly (rep x) V.1 = evalPoly f V.1 := fun V => by
    rw [← rep_spec x V, hf V]
  have hlap := laplacianSUN_eq_of_eq_on_SUN (contDiff_evalPoly 2 (rep x))
    (contDiff_evalPoly 2 f) heq U
  change evalMvPoly (-polyLaplacian N (rep x).1) Um = _
  have hneg : evalMvPoly (-polyLaplacian N (rep x).1) Um =
      -evalMvPoly (polyLaplacian N (rep x).1) Um := by simp [evalMvPoly]
  rw [hneg, evalMvPoly_polyLaplacian]
  exact congrArg Neg.neg hlap

/-- Integration by parts: `⟪-L x, y⟫ = ∫ Γ(x, y) dμ_Haar`. -/
lemma inner_negLapOp {N k : ℕ} (x y : PolyL2 N k) (f g : PolyDegLe N k)
    (hf : ∀ U : SUN N, x.toSub.1 U = evalPoly f U.1)
    (hg : ∀ U : SUN N, y.toSub.1 U = evalPoly g U.1) :
    inner ℝ (negLapOp N k x) y =
      ∫ U : SUN N, gammaAmbient N (evalPoly f) (evalPoly g) U.1
        ∂(SUNHaar.sunHaarMeasure N) := by
  rw [inner_eq]
  have hpt : (fun U : SUN N => (negLapOp N k x).toSub.1 U * y.toSub.1 U) =
      fun U => -(∑ a : GellMannIndex N,
        leftDerivSUN N a (leftDerivSUN N a (evalPoly f)) U.1 * evalPoly g U.1) := by
    funext U
    rw [negLapOp_apply_val x f hf U, hg U]
    unfold laplacianSUN laplacianAmbient
    rw [neg_mul, Finset.sum_mul]
  rw [hpt, integral_neg]
  have hf2 : ContDiff ℝ 2 (evalPoly f) := contDiff_evalPoly 2 f
  have hg1 : ContDiff ℝ 1 (evalPoly g) := contDiff_evalPoly 1 g
  have hint_a : ∀ a : GellMannIndex N,
      Integrable (fun U : SUN N =>
        leftDerivSUN N a (leftDerivSUN N a (evalPoly f)) U.1 * evalPoly g U.1)
        (SUNHaar.sunHaarMeasure N) := fun a =>
    integrable_of_continuous_sun
      ((continuous_comp_sun (contDiff_leftDerivSUN a (contDiff_leftDerivSUN a hf2 (by norm_num))
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).mul
        (continuous_comp_sun hg1.continuous))
  rw [integral_finsetSum _ fun a _ => hint_a a]
  have hflip : ∀ a : GellMannIndex N,
      ∫ U : SUN N, leftDerivSUN N a (leftDerivSUN N a (evalPoly f)) U.1 * evalPoly g U.1
        ∂(SUNHaar.sunHaarMeasure N) =
      -∫ U : SUN N, leftDerivSUN N a (evalPoly f) U.1 * leftDerivSUN N a (evalPoly g) U.1
        ∂(SUNHaar.sunHaarMeasure N) := fun a =>
    integral_leftDerivSUN_mul a (contDiff_leftDerivSUN a hf2 (by norm_num)) hg1
  simp_rw [hflip, Finset.sum_neg_distrib, neg_neg]
  have hint_b : ∀ a : GellMannIndex N,
      Integrable (fun U : SUN N =>
        leftDerivSUN N a (evalPoly f) U.1 * leftDerivSUN N a (evalPoly g) U.1)
        (SUNHaar.sunHaarMeasure N) := fun a =>
    integrable_of_continuous_sun
      ((continuous_comp_sun (contDiff_leftDerivSUN a (hf2.of_le (by norm_num))
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).mul
        (continuous_comp_sun (contDiff_leftDerivSUN a hg1
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous))
  rw [← integral_finsetSum _ fun a _ => hint_b a]
  rfl

lemma negLapOp_isSymmetric (N k : ℕ) : (negLapOp N k).IsSymmetric := by
  intro x y
  rw [inner_negLapOp x y (rep x) (rep y) (rep_spec x) (rep_spec y),
    real_inner_comm,
    inner_negLapOp y x (rep y) (rep x) (rep_spec y) (rep_spec x)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  unfold gammaAmbient
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma negLapOp_oneVec (N k : ℕ) : negLapOp N k (oneVec N k) = 0 := by
  ext U
  let oneP : PolyDegLe N k :=
    ⟨MvPolynomial.C 1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by
      rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le k)⟩
  rw [negLapOp_apply_val (oneVec N k) oneP (fun _ => rfl) U, zero_val]
  have hev : evalPoly oneP = fun _ => (1 : ℝ) := by
    funext M; simp [oneP, evalPoly, evalMvPoly]
  rw [hev]
  change -(∑ a : GellMannIndex N,
      leftDerivSUN N a (leftDerivSUN N a (fun _ => (1 : ℝ))) U.1) = 0
  have h0 : ∀ a : GellMannIndex N,
      leftDerivSUN N a (fun _ => (1 : ℝ)) = fun _ => 0 := fun a => by
    funext W; simp [leftDerivSUN, leftDerivMat]
  simp_rw [h0]
  have h00 : ∀ a : GellMannIndex N,
      leftDerivSUN N a (fun _ => (0 : ℝ)) U.1 = 0 := fun a => by
    let Um : Fin N → Fin N → ℂ := U.1
    change (fderiv ℝ (fun _ : Fin N → Fin N → ℂ => (0 : ℝ)) Um) (leftMulCLM (gellMann N a) Um) = 0
    rw [fderiv_const_apply]
    rfl
  simp [h00]

end PolyL2

/-- **Exact `SU(N)` Haar Poincaré Inequality on `PolyDegLe N k`** (`N ≥ 2`):
    `Var_{SU(N)}(f) ≤ (4(N² - 2) / (N(N² - 1))) ∫ Γ(f, f) dμ_Haar`.
    For `SU(2)`, `λ_Lich(2) = 3/4 = C_F(2)` is exact and sharp. -/
theorem sunHaar_poincare_poly {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (f : PolyDegLe N k) :
    sunHaarVar N (evalPoly f) ≤
      (4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))) *
        ∫ U : SUN N, gammaSUN N (evalPoly f) U ∂(SUNHaar.sunHaarMeasure N) := by
  let hsymm := PolyL2.negLapOp_isSymmetric N k
  set n := Module.finrank ℝ (PolyL2 N k)
  let b := hsymm.eigenvectorBasis (rfl : Module.finrank ℝ (PolyL2 N k) = n)
  let μ := hsymm.eigenvalues (rfl : Module.finrank ℝ (PolyL2 N k) = n)
  set lamLich : ℝ := (N : ℝ) * ((N : ℝ) ^ 2 - 1) / (4 * ((N : ℝ) ^ 2 - 2))
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlamLich_pos : 0 < lamLich := by
    have h1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
    have h2 : (0 : ℝ) < (N : ℝ) ^ 2 - 2 := by nlinarith
    exact div_pos (mul_pos (by linarith) h1) (by linarith)
  -- Spectral gap for every eigenvalue `μ i`: either `b i` is constant (`μ i = 0`)
  -- or `lamLich ≤ μ i` (from `BakryEmerySUN.lichnerowicz_ineq`).
  have hspec : ∀ i : Fin n,
      (∃ c : ℝ, b i = c • PolyL2.oneVec N k) ∨ lamLich ≤ μ i := by
    intro i
    let pi := PolyL2.rep (b i)
    have hrep : ∀ U : SUN N, (b i).toSub.1 U = evalPoly pi U.1 := PolyL2.rep_spec (b i)
    have heig : PolyL2.negLapOp N k (b i) = μ i • b i := hsymm.apply_eigenvectorBasis rfl i
    have hnorm_bi : ‖b i‖ = 1 := b.orthonormal.1 i
    have hgam_eq : ∫ U : SUN N, gammaSUN N (evalPoly pi) U ∂(SUNHaar.sunHaarMeasure N) = μ i := by
      have h := PolyL2.inner_negLapOp (b i) (b i) pi pi hrep hrep
      rw [heig, inner_smul_left, real_inner_self_eq_norm_sq, hnorm_bi] at h
      simpa [gammaSUN] using h.symm
    have hμ_nonneg : 0 ≤ μ i := by
      rw [← hgam_eq]
      refine integral_nonneg fun U => ?_
      unfold gammaSUN gammaAmbient
      exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
    by_cases hμ0 : μ i = 0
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
      refine ⟨evalPoly pi ((1 : SUN N).1 : Fin N → Fin N → ℂ), ?_⟩
      ext U
      rw [hrep U, PolyL2.smul_val, PolyL2.oneVec_apply, mul_one]
      exact eq_const_of_gammaSUN_eq_zero (by omega) (contDiff_evalPoly 1 pi) hgam_pt U
    · right
      have hμ_pos : 0 < μ i := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ0)
      have hlich := lichnerowicz_ineq hN (contDiff_evalPoly 3 pi)
      have hlap_sq : ∫ U : SUN N, (laplacianSUN N (evalPoly pi) U) ^ 2
          ∂(SUNHaar.sunHaarMeasure N) = (μ i) ^ 2 := by
        have hpt : ∀ U : SUN N, (laplacianSUN N (evalPoly pi) U) ^ 2 =
            ((PolyL2.negLapOp N k (b i)).toSub.1 U) ^ 2 := fun U => by
          rw [PolyL2.negLapOp_apply_val (b i) pi hrep U, neg_sq]
        simp_rw [hpt, ← PolyL2.norm_sq_eq, heig, norm_smul, Real.norm_eq_abs,
          abs_of_pos hμ_pos, hnorm_bi, mul_one]
      rw [hgam_eq, hlap_sq] at hlich
      nlinarith
  -- Center `f` by subtracting its Haar mean.
  set m : ℝ := ∫ V : SUN N, evalPoly f V.1 ∂(SUNHaar.sunHaarMeasure N)
  let x : PolyL2 N k := PolyL2.ofPoly f
  let g : PolyL2 N k := x - m • PolyL2.oneVec N k
  have hg_orth_one : inner ℝ (PolyL2.oneVec N k) g = 0 := by
    rw [inner_sub_right, inner_smul_right, PolyL2.inner_eq, PolyL2.inner_eq]
    simp only [PolyL2.oneVec_apply, one_mul, mul_one, integral_const, probReal_univ, smul_eq_mul]
    have hx_int : ∫ U : SUN N, x.toSub.1 U ∂(SUNHaar.sunHaarMeasure N) = m := rfl
    rw [hx_int]
    ring
  have hg_norm_sq : ‖g‖ ^ 2 = sunHaarVar N (evalPoly f) := by
    rw [PolyL2.norm_sq_eq]
    unfold sunHaarVar
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [g, x, PolyL2.sub_val, PolyL2.smul_val, PolyL2.ofPoly_val, PolyL2.oneVec_apply,
      mul_one]
    rfl
  have hnegLap_g : PolyL2.negLapOp N k g = PolyL2.negLapOp N k x := by
    simp [g, map_sub, map_smul, PolyL2.negLapOp_oneVec]
  have hdirichlet_g : inner ℝ (PolyL2.negLapOp N k g) g =
      ∫ U : SUN N, gammaSUN N (evalPoly f) U ∂(SUNHaar.sunHaarMeasure N) := by
    rw [hnegLap_g, inner_sub_right, inner_smul_right]
    have horth : inner ℝ (PolyL2.negLapOp N k x) (PolyL2.oneVec N k) = 0 := by
      rw [hsymm x (PolyL2.oneVec N k), PolyL2.negLapOp_oneVec, inner_zero_right]
    rw [horth, mul_zero, sub_zero]
    exact PolyL2.inner_negLapOp x x f f (fun _ => rfl) (fun _ => rfl)
  -- Parseval expansion of `‖g‖²` and `⟪-L g, g⟫` in the eigenvector basis `b`.
  have hg_parseval : ‖g‖ ^ 2 = ∑ i : Fin n, (b.repr g i) ^ 2 := by
    have h := b.repr.norm_map g
    rw [← h, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hdir_parseval : inner ℝ (PolyL2.negLapOp N k g) g =
      ∑ i : Fin n, μ i * (b.repr g i) ^ 2 := by
    have h := b.repr.inner_map_map (PolyL2.negLapOp N k g) g
    rw [← h, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiag : b.repr (PolyL2.negLapOp N k g) i = μ i * b.repr g i :=
      hsymm.eigenvectorBasis_apply_self_apply rfl g i
    simp only [RCLike.inner_apply, conj_trivial]
    change (b.repr g i) * (b.repr (PolyL2.negLapOp N k g) i) = μ i * (b.repr g i) ^ 2
    rw [hdiag]
    ring
  have hpoinc_mul : lamLich * sunHaarVar N (evalPoly f) ≤
      ∫ U : SUN N, gammaSUN N (evalPoly f) U ∂(SUNHaar.sunHaarMeasure N) := by
    rw [← hg_norm_sq, ← hdirichlet_g, hg_parseval, hdir_parseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases hspec i with ⟨c, hbi⟩ | hle
    · have hcoeff0 : b.repr g i = 0 := by
        rw [OrthonormalBasis.repr_apply_apply, hbi, inner_smul_left, hg_orth_one, mul_zero]
      rw [hcoeff0]
      simp
    · exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hinv_pos : 0 < 4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1)) := by
    have h1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
    have h2 : (0 : ℝ) < (N : ℝ) ^ 2 - 2 := by nlinarith
    exact div_pos (by linarith) (mul_pos (by linarith) h1)
  have hmul := mul_le_mul_of_nonneg_left hpoinc_mul hinv_pos.le
  have hcancel : (4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))) * lamLich = 1 := by
    have h1 : (N : ℝ) ≠ 0 := by linarith
    have h2 : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have h3 : (N : ℝ) ^ 2 - 2 ≠ 0 := by nlinarith
    dsimp only [lamLich]
    field_simp
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

/-! ## 4. Finite-Product Efron–Stein Tensorization to `FiniteBoxConfig N Λ` -/

/-- Degree-`≤ k` real matrix polynomials on a finite product `ι → SUN N`. -/
abbrev ProdPolyDegLe (N : ℕ) (ι : Type*) (k : ℕ) :=
  MvPolynomial.restrictTotalDegree (ι × MatCoord N) ℝ k

/-- Degree-`≤ k` real matrix polynomials on `FiniteBoxConfig N Λ`. -/
abbrev BoxPolyDegLe (N : ℕ) (Λ : SymmetricBox) (k : ℕ) :=
  ProdPolyDegLe N Λ.boxLinks k

/-- Evaluation of `P : MvPolynomial (ι × MatCoord N) ℝ` on `U : ι → SUN N`. -/
def evalProdMvPoly {N : ℕ} {ι : Type*} (P : MvPolynomial (ι × MatCoord N) ℝ)
    (U : ι → SUN N) : ℝ :=
  MvPolynomial.eval (fun p : ι × MatCoord N => matCoordVal (U p.1).1 p.2) P

/-- Evaluation of `F : BoxPolyDegLe N Λ k` on `FiniteBoxConfig N Λ`. -/
def evalBoxPoly {N : ℕ} {Λ : SymmetricBox} {k : ℕ} (F : BoxPolyDegLe N Λ k)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  evalProdMvPoly F.1 U

/-- Intrinsic left-invariant directional derivative along link `i` and Gell-Mann generator `a`
    on a product space `ι → SUN N`. -/
def prodDeriv {N : ℕ} {ι : Type*} [DecidableEq ι] (i : ι) (a : GellMannIndex N)
    (F : (ι → SUN N) → ℝ) (U : ι → SUN N) : ℝ :=
  deriv (fun t : ℝ => F (Function.update U i
    (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U i))) 0

/-- Product carré du champ `Γ(F, F)(U) = ∑_{i ∈ ι} ∑_a (D_{i,a} F(U))²`. -/
def prodGamma {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → SUN N) → ℝ) (U : ι → SUN N) : ℝ :=
  ∑ i : ι, ∑ a : GellMannIndex N, (prodDeriv i a F U) ^ 2

/-- Intrinsic left-invariant link derivative on `FiniteBoxConfig N Λ`. -/
def boxDeriv (N : ℕ) (Λ : SymmetricBox) (l : Λ.boxLinks) (a : GellMannIndex N)
    (F : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  prodDeriv l a F U

/-- Box carré du champ `Γ_Λ(F, F)(U) = ∑_{l ∈ E_Λ} ∑_a (D_{l,a} F(U))²` on `FiniteBoxConfig N Λ`. -/
def boxGamma (N : ℕ) (Λ : SymmetricBox) (F : FiniteBoxConfig N Λ → ℝ)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  prodGamma F U

/-- Variance of `F : (ι → SUN N) → ℝ` with respect to product Haar measure on `ι → SUN N`. -/
def prodHaarVar (N : ℕ) {ι : Type*} [Fintype ι] (F : (ι → SUN N) → ℝ) : ℝ :=
  let μ := Measure.pi (fun _ : ι => SUNHaar.sunHaarMeasure N)
  ∫ U : ι → SUN N, (F U - ∫ V : ι → SUN N, F V ∂μ) ^ 2 ∂μ

/-- Variance of `F : FiniteBoxConfig N Λ → ℝ` with respect to product Haar measure on `Λ`. -/
def boxHaarVar (N : ℕ) (Λ : SymmetricBox) (F : FiniteBoxConfig N Λ → ℝ) : ℝ :=
  prodHaarVar N F

lemma continuous_evalProdMvPoly {N : ℕ} {ι : Type*} (P : MvPolynomial (ι × MatCoord N) ℝ) :
    Continuous (evalProdMvPoly P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have h : evalProdMvPoly (MvPolynomial.C c : MvPolynomial (ι × MatCoord N) ℝ) = fun _ => c := by
        funext U; simp [evalProdMvPoly]
      rw [h]
      exact continuous_const
  | add P Q hP hQ =>
      have h : evalProdMvPoly (P + Q) = fun U => evalProdMvPoly P U + evalProdMvPoly Q U := by
        funext U; simp [evalProdMvPoly]
      rw [h]
      exact hP.add hQ
  | mul_X P p hP =>
      have h : evalProdMvPoly (P * MvPolynomial.X p) =
          fun U => evalProdMvPoly P U * matCoordCLM N p.2 (U p.1).1 := by
        funext U
        let M : Fin N → Fin N → ℂ := (U p.1).1
        simp only [evalProdMvPoly, map_mul, MvPolynomial.eval_X]
        change _ * matCoordVal M p.2 = _ * matCoordCLM N p.2 M
        rw [matCoordCLM_apply]
      rw [h]
      exact hP.mul ((continuous_comp_sun (matCoordCLM N p.2).continuous).comp (continuous_apply p.1))

/-- Every continuous real function on a finite product `ι → SUN N` is integrable against any
    finite Borel measure (in particular product Haar measure). -/
lemma integrable_of_continuous_prod {N : ℕ} {ι : Type*} [Fintype ι]
    {μ : Measure (ι → SUN N)} [IsFiniteMeasure μ]
    {f : (ι → SUN N) → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Variance identity `∫ (f - E f)² = ∫ f² - (E f)²` on any probability space. -/
lemma variance_eq_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ = (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
  set m := ∫ y, f y ∂μ
  have hexp : (fun x => (f x - m) ^ 2) = fun x => ((f x) ^ 2 - (2 * m) * f x) + m ^ 2 := by
    funext x; ring
  have hsub_int : Integrable (fun x => (f x) ^ 2 - (2 * m) * f x) μ :=
    hf2.sub (hf.const_mul (2 * m))
  rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Jensen's inequality `(∫ f dμ)² ≤ ∫ f² dμ` on any probability space, derived directly
    from non-negativity of variance. -/
lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  have hvar : 0 ≤ ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [variance_eq_sub_sq hf hf2] at hvar
  linarith

/-- Fixing all coordinates except `a₀ : ι` turns `P : MvPolynomial (ι × MatCoord N) ℝ` into
    a single-link polynomial in `MvPolynomial (MatCoord N) ℝ` of degree `≤ P.totalDegree`. -/
def slicePoly {N : ℕ} {ι : Type*} [DecidableEq ι] (a₀ : ι)
    (rest : { i : ι // i ≠ a₀ } → SUN N) :
    MvPolynomial (ι × MatCoord N) ℝ →ₐ[ℝ] MvPolynomial (MatCoord N) ℝ :=
  MvPolynomial.aeval fun p : ι × MatCoord N =>
    if h : p.1 = a₀ then MvPolynomial.X p.2
    else MvPolynomial.C (matCoordVal (rest ⟨p.1, h⟩).1 p.2)

lemma totalDegree_slicePoly_le {N : ℕ} {ι : Type*} [DecidableEq ι] (a₀ : ι)
    (rest : { i : ι // i ≠ a₀ } → SUN N) (P : MvPolynomial (ι × MatCoord N) ℝ) :
    (slicePoly a₀ rest P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : slicePoly a₀ rest (MvPolynomial.C (P.coeff m)) = MvPolynomial.C (P.coeff m) := by
    simp [slicePoly]
  rw [hC]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (slicePoly a₀ rest (m.prod fun p e => MvPolynomial.X p ^ e)).totalDegree ≤
      m.sum (fun _ e => e) := by
    rw [Finsupp.prod, map_prod]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    rw [Finsupp.sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [map_pow]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hdeg1 : (slicePoly a₀ rest (MvPolynomial.X p)).totalDegree ≤ 1 := by
      simp only [slicePoly, MvPolynomial.aeval_X]
      split_ifs
      · exact le_of_eq (MvPolynomial.totalDegree_X _)
      · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
    calc m p * (slicePoly a₀ rest (MvPolynomial.X p)).totalDegree
        ≤ m p * 1 := Nat.mul_le_mul_left _ hdeg1
      _ = m p := mul_one _
  exact hprod.trans (Finset.le_sup (f := fun s : (ι × MatCoord N) →₀ ℕ => s.sum fun _ e => e) hm)

lemma evalMvPoly_slicePoly {N : ℕ} {ι : Type*} [DecidableEq ι] (a₀ : ι)
    (rest : { i : ι // i ≠ a₀ } → SUN N) (P : MvPolynomial (ι × MatCoord N) ℝ) (u : SUN N) :
    evalMvPoly (slicePoly a₀ rest P) u.1 =
      evalProdMvPoly P ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalMvPoly, evalProdMvPoly]
  | add P Q hP hQ =>
      simp only [map_add, evalMvPoly, evalProdMvPoly] at hP hQ ⊢
      rw [hP, hQ]
  | mul_X P p hP =>
      simp only [map_mul, evalMvPoly, evalProdMvPoly] at hP ⊢
      rw [hP]
      congr 1
      simp only [slicePoly, MvPolynomial.aeval_X, MvPolynomial.eval_X,
        CharacterExpansion.splitCoordEquiv, MeasurableEquiv.symm_mk,
        MeasurableEquiv.coe_mk]
      by_cases hp : p.1 = a₀
      · simp [hp]
      · simp [hp]

lemma prodDeriv_evalProdMvPoly_at_split {N : ℕ} {ι : Type*} [DecidableEq ι] (a₀ : ι)
    (a : GellMannIndex N) (P : MvPolynomial (ι × MatCoord N) ℝ)
    (rest : { i : ι // i ≠ a₀ } → SUN N) (u : SUN N) :
    prodDeriv a₀ a (evalProdMvPoly P)
      ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest)) =
      leftDerivSUN N a (evalMvPoly (slicePoly a₀ rest P)) u.1 := by
  unfold prodDeriv
  have hfun : (fun t : ℝ => evalProdMvPoly P
      (Function.update ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest)) a₀
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t *
          (CharacterExpansion.splitCoordEquiv a₀).symm (u, rest) a₀))) =
      fun t : ℝ => evalMvPoly (slicePoly a₀ rest P)
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * u).1 := by
    funext t
    rw [evalMvPoly_slicePoly]
    congr 1
    funext i
    by_cases hi : i = a₀
    · subst hi
      simp [CharacterExpansion.splitCoordEquiv]
    · simp [hi, CharacterExpansion.splitCoordEquiv]
  rw [hfun]
  have hd := hasDerivAt_comp_expSU_real (gellMann N a) (gellMann_isInsuN N a)
    (contDiff_evalMvPoly 1 (slicePoly a₀ rest P)) u 0
  have h0 : LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * u = u := by
    ext i j
    change (NormedSpace.exp ((0 : ℝ) • gellMann N a) * u.1) i j = u.1 i j
    simp [NormedSpace.exp_zero]
  rw [h0] at hd
  exact hd.deriv

/-- Extract the exponent multi-index on coordinate `a₀ : ι` from a product monomial `m`. -/
def extractCoordExp {N : ℕ} {ι : Type*} (a₀ : ι) (m : (ι × MatCoord N) →₀ ℕ) :
    MatCoord N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => m (a₀, v)

/-- Restrict a product monomial `m` to the remaining coordinates `{ i : ι // i ≠ a₀ }`. -/
def restrictCoordExp {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a₀ : ι)
    (m : (ι × MatCoord N) →₀ ℕ) : ({ i : ι // i ≠ a₀ } × MatCoord N) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => m (p.1.1, p.2)

lemma sum_restrictCoordExp_le {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a₀ : ι)
    (m : (ι × MatCoord N) →₀ ℕ) :
    (restrictCoordExp a₀ m).sum (fun _ e => e) ≤ m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  let emb : ({ i : ι // i ≠ a₀ } × MatCoord N) ↪ (ι × MatCoord N) :=
    ⟨fun p => (p.1.1, p.2), fun p q h => by
      cases p; cases q
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2⟩
  calc ∑ p : { i : ι // i ≠ a₀ } × MatCoord N, restrictCoordExp a₀ m p
      = ∑ p : { i : ι // i ≠ a₀ } × MatCoord N, m (emb p) := rfl
    _ = ∑ q ∈ Finset.univ.map emb, m q := (Finset.sum_map _ emb m).symm
    _ ≤ ∑ q : ι × MatCoord N, m q :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Factoring a product monomial evaluated at `e.symm (u, rest)` into its `a₀`-factor and
    its remaining-coordinates factor. -/
lemma evalProdMvPoly_monomial_split {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a₀ : ι)
    (m : (ι × MatCoord N) →₀ ℕ) (c : ℝ) (u : SUN N) (rest : { i : ι // i ≠ a₀ } → SUN N) :
    evalProdMvPoly (MvPolynomial.monomial m c)
        ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest)) =
      c * evalMvPoly (MvPolynomial.monomial (extractCoordExp a₀ m) 1) u.1 *
        evalProdMvPoly (MvPolynomial.monomial (restrictCoordExp a₀ m) 1) rest := by
  simp only [evalProdMvPoly, evalMvPoly, MvPolynomial.eval_monomial, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [mul_assoc]
  congr 1
  have hlhs :
      ∏ p : ι × MatCoord N,
          matCoordVal (((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest) p.1).1) p.2 ^ m p =
      (∏ v : MatCoord N, matCoordVal u.1 v ^ extractCoordExp a₀ m v) *
      (∏ i : { i : ι // i ≠ a₀ }, ∏ v : MatCoord N,
          matCoordVal (rest i).1 v ^ restrictCoordExp a₀ m (i, v)) := by
    rw [Fintype.prod_prod_type]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : ι => ∏ v : MatCoord N,
        matCoordVal (((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest) i).1) v ^ m (i, v))
      (Finset.mem_univ a₀)]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      simp [extractCoordExp, CharacterExpansion.splitCoordEquiv]
    · rw [Finset.prod_subtype (Finset.univ.erase a₀) (p := fun i => i ≠ a₀) (fun i => by simp)]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => ?_
      simp [restrictCoordExp, CharacterExpansion.splitCoordEquiv, i.2]
  rw [hlhs]
  congr 1
  exact (Fintype.prod_prod_type fun p : { i : ι // i ≠ a₀ } × MatCoord N =>
    matCoordVal (rest p.1).1 p.2 ^ restrictCoordExp a₀ m p).symm

/-- Marginal polynomial obtained by integrating coordinate `a₀` out of `P` against Haar measure. -/
def marginalPoly {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a₀ : ι)
    (P : MvPolynomial (ι × MatCoord N) ℝ) :
    MvPolynomial ({ i : ι // i ≠ a₀ } × MatCoord N) ℝ :=
  ∑ m ∈ P.support,
    MvPolynomial.monomial (restrictCoordExp a₀ m)
      (P.coeff m *
        ∫ u : SUN N, evalMvPoly (MvPolynomial.monomial (extractCoordExp a₀ m) 1) u.1
          ∂(SUNHaar.sunHaarMeasure N))

lemma totalDegree_marginalPoly_le {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a₀ : ι)
    (P : MvPolynomial (ι × MatCoord N) ℝ) :
    (marginalPoly a₀ P).totalDegree ≤ P.totalDegree := by
  unfold marginalPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans
    ((sum_restrictCoordExp_le a₀ m).trans
      (Finset.le_sup (f := fun s : (ι × MatCoord N) →₀ ℕ => s.sum fun _ e => e) hm))

lemma evalProdMvPoly_marginalPoly {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a₀ : ι)
    (P : MvPolynomial (ι × MatCoord N) ℝ) (rest : { i : ι // i ≠ a₀ } → SUN N) :
    evalProdMvPoly (marginalPoly a₀ P) rest =
      ∫ u : SUN N,
        evalProdMvPoly P ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest))
        ∂(SUNHaar.sunHaarMeasure N) := by
  have hPsum : ∀ u : SUN N,
      evalProdMvPoly P ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest)) =
        ∑ m ∈ P.support,
          (P.coeff m *
            evalProdMvPoly (MvPolynomial.monomial (restrictCoordExp a₀ m) 1) rest) *
          evalMvPoly (MvPolynomial.monomial (extractCoordExp a₀ m) 1) u.1 := by
    intro u
    have hev_sum : evalProdMvPoly P ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest)) =
        ∑ m ∈ P.support, evalProdMvPoly (MvPolynomial.monomial m (P.coeff m))
          ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest)) := by
      unfold evalProdMvPoly
      conv_lhs => rw [MvPolynomial.as_sum P]
      exact map_sum _ _ _
    rw [hev_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [evalProdMvPoly_monomial_split]
    ring
  simp_rw [hPsum]
  have hint : ∀ m ∈ P.support,
      Integrable (fun u : SUN N =>
        (P.coeff m *
          evalProdMvPoly (MvPolynomial.monomial (restrictCoordExp a₀ m) 1) rest) *
        evalMvPoly (MvPolynomial.monomial (extractCoordExp a₀ m) 1) u.1)
        (SUNHaar.sunHaarMeasure N) := fun m _ =>
    integrable_of_continuous_sun
      (continuous_const.mul (continuous_comp_sun (contDiff_evalMvPoly 0 _).continuous))
  rw [integral_finsetSum P.support hint]
  unfold marginalPoly
  have hlhs : evalProdMvPoly (∑ m ∈ P.support,
        MvPolynomial.monomial (restrictCoordExp a₀ m)
          (P.coeff m *
            ∫ u : SUN N, evalMvPoly (MvPolynomial.monomial (extractCoordExp a₀ m) 1) u.1
              ∂(SUNHaar.sunHaarMeasure N))) rest =
      ∑ m ∈ P.support,
        (P.coeff m *
          ∫ u : SUN N, evalMvPoly (MvPolynomial.monomial (extractCoordExp a₀ m) 1) u.1
            ∂(SUNHaar.sunHaarMeasure N)) *
        evalProdMvPoly (MvPolynomial.monomial (restrictCoordExp a₀ m) 1) rest := by
    simp only [evalProdMvPoly, map_sum, MvPolynomial.eval_monomial, one_mul]
  rw [hlhs]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul]
  ring

/-- Differentiability of a product polynomial along any single-link curve `t ↦ exp(t T_a) * U i`. -/
lemma hasDerivAt_evalProdMvPoly_update {N : ℕ} {ι : Type*} [DecidableEq ι]
    (i : ι) (a : GellMannIndex N) (P : MvPolynomial (ι × MatCoord N) ℝ) (U : ι → SUN N) :
    HasDerivAt (fun t : ℝ => evalProdMvPoly P (Function.update U i
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U i)))
      (prodDeriv i a (evalProdMvPoly P) U) 0 := by
  let rest : { j : ι // j ≠ i } → SUN N := fun j => U j.1
  have hfun : (fun t : ℝ => evalProdMvPoly P (Function.update U i
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U i))) =
      fun t : ℝ => evalMvPoly (slicePoly i rest P)
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U i).1 := by
    funext t
    rw [evalMvPoly_slicePoly]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp [CharacterExpansion.splitCoordEquiv]
    · simp [hj, rest, CharacterExpansion.splitCoordEquiv]
  have hd := hasDerivAt_comp_expSU_real (gellMann N a) (gellMann_isInsuN N a)
    (contDiff_evalMvPoly 1 (slicePoly i rest P)) (U i) 0
  have hd' : HasDerivAt (fun t : ℝ => evalProdMvPoly P (Function.update U i
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U i)))
      (leftDerivMat (gellMann N a) (evalMvPoly (slicePoly i rest P))
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U i).1) 0 := by
    rw [hfun]; exact hd
  unfold prodDeriv
  rw [hd'.deriv]
  exact hd'

/-- Continuity of `prodDeriv i a (evalProdMvPoly P)` on `ι → SUN N`. -/
lemma continuous_prodDeriv_evalProdMvPoly {N : ℕ} {ι : Type*} [DecidableEq ι]
    (i : ι) (a : GellMannIndex N) (P : MvPolynomial (ι × MatCoord N) ℝ) :
    Continuous (prodDeriv i a (evalProdMvPoly P)) := by
  let D_P : MvPolynomial (ι × MatCoord N) ℝ :=
    ∑ v : MatCoord N,
      MvPolynomial.pderiv (i, v) P *
        MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a v)
  have heq : prodDeriv i a (evalProdMvPoly P) = evalProdMvPoly D_P := by
    funext U
    let rest : { j : ι // j ≠ i } → SUN N := fun j => U j.1
    have hU : U = (CharacterExpansion.splitCoordEquiv i).symm (U i, rest) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [CharacterExpansion.splitCoordEquiv]
      · simp [hj, rest, CharacterExpansion.splitCoordEquiv]
    have hslice_D : slicePoly i rest D_P = polyLeftDeriv N a (slicePoly i rest P) := by
      induction P using MvPolynomial.induction_on with
      | C c =>
          simp [D_P, polyLeftDeriv]
      | add Q R hQ hR =>
          simp only [D_P, polyLeftDeriv, map_add, add_mul, Finset.sum_add_distrib] at hQ hR ⊢
          rw [hQ, hR]
      | mul_X Q p hQ =>
          have h1 : ∑ v : MatCoord N,
              MvPolynomial.pderiv (i, v) (Q * MvPolynomial.X p) *
                MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a v) =
              (∑ v : MatCoord N, MvPolynomial.pderiv (i, v) Q *
                MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a v)) *
                MvPolynomial.X p +
              (if p.1 = i then Q * MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a p.2)
               else 0) := by
            simp_rw [MvPolynomial.pderiv_mul, add_mul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => by ring
            · simp_rw [MvPolynomial.pderiv_X, Pi.single_apply]
              by_cases hp : p.1 = i
              · simp only [hp, ↓reduceIte]
                calc ∑ v : MatCoord N,
                      (Q * (if p = (i, v) then (1 : MvPolynomial (ι × MatCoord N) ℝ) else 0)) *
                        MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a v)
                    = ∑ v : MatCoord N,
                        if v = p.2 then Q * MvPolynomial.rename (fun w => (i, w))
                          (polyDerivCoeff N a v) else 0 := by
                        refine Finset.sum_congr rfl fun v _ => ?_
                        have hiff : p = (i, v) ↔ v = p.2 := by
                          rcases p with ⟨j, w⟩
                          simp only [Prod.mk.injEq] at hp ⊢
                          subst hp; simp [eq_comm]
                        by_cases hv : v = p.2
                        · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv, mul_one]
                        · rw [ite_eq_right (mt hiff.mp hv), ite_eq_right hv, mul_zero, zero_mul]
                  _ = Q * MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a p.2) := by
                        simp
              · simp only [hp, ↓reduceIte]
                refine Finset.sum_eq_zero fun v _ => ?_
                have hne : p ≠ (i, v) := fun h => hp (congrArg Prod.fst h)
                simp [hne]
          have hren : ∀ r : MvPolynomial (MatCoord N) ℝ,
              slicePoly i rest (MvPolynomial.rename (fun w => (i, w)) r) = r := by
            intro r
            induction r using MvPolynomial.induction_on with
            | C c => simp
            | add r1 r2 h1 h2 => simp [h1, h2]
            | mul_X r1 w h1 =>
                rw [map_mul, map_mul, h1]
                simp [slicePoly]
          dsimp only [D_P]
          rw [h1, map_add, map_mul, hQ]
          rw [map_mul]
          by_cases hp : p.1 = i
          · simp only [hp, ↓reduceIte, map_mul, hren]
            have hXp : slicePoly i rest (MvPolynomial.X p) = MvPolynomial.X p.2 := by
              simp [slicePoly, hp]
            rw [hXp]
            unfold polyLeftDeriv
            simp_rw [MvPolynomial.pderiv_mul, add_mul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
            · simp_rw [MvPolynomial.pderiv_X, Pi.single_apply]
              calc slicePoly i rest Q * polyDerivCoeff N a p.2
                  = ∑ v : MatCoord N,
                      if v = p.2 then slicePoly i rest Q * polyDerivCoeff N a v else 0 := by simp
                _ = ∑ v : MatCoord N,
                      (slicePoly i rest Q *
                        (if p.2 = v then (1 : MvPolynomial (MatCoord N) ℝ) else 0)) *
                        polyDerivCoeff N a v := by
                      refine Finset.sum_congr rfl fun v _ => ?_
                      by_cases hv : v = p.2
                      · subst hv; simp
                      · simp [hv, Ne.symm hv]
          · simp only [hp, ↓reduceIte, map_zero, add_zero]
            have hXp : slicePoly i rest (MvPolynomial.X p) =
                MvPolynomial.C (matCoordVal (rest ⟨p.1, hp⟩).1 p.2) := by
              simp [slicePoly, hp]
            rw [hXp]
            unfold polyLeftDeriv
            simp_rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => by ring
    let Um : Fin N → Fin N → ℂ := (U i).1
    calc prodDeriv i a (evalProdMvPoly P) U
        = prodDeriv i a (evalProdMvPoly P) ((CharacterExpansion.splitCoordEquiv i).symm (U i, rest)) := by
            rw [← hU]
      _ = leftDerivSUN N a (evalMvPoly (slicePoly i rest P)) Um :=
            prodDeriv_evalProdMvPoly_at_split i a P rest (U i)
      _ = evalMvPoly (polyLeftDeriv N a (slicePoly i rest P)) Um :=
            (evalMvPoly_polyLeftDeriv N a (slicePoly i rest P) Um).symm
      _ = evalMvPoly (slicePoly i rest D_P) Um := by rw [hslice_D]
      _ = evalProdMvPoly D_P ((CharacterExpansion.splitCoordEquiv i).symm (U i, rest)) :=
            evalMvPoly_slicePoly i rest D_P (U i)
      _ = evalProdMvPoly D_P U := by rw [← hU]
  rw [heq]
  exact continuous_evalProdMvPoly D_P

/-- Differentiating `marginalPoly a₀ P` along a remaining link `j ≠ a₀` commutes with
    Haar integration over `a₀`. -/
lemma prodDeriv_marginalPoly {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (a₀ : ι)
    (j : { i : ι // i ≠ a₀ }) (a : GellMannIndex N) (P : MvPolynomial (ι × MatCoord N) ℝ)
    (rest : { i : ι // i ≠ a₀ } → SUN N) :
    prodDeriv j a (evalProdMvPoly (marginalPoly a₀ P)) rest =
      ∫ u : SUN N,
        prodDeriv j.1 a (evalProdMvPoly P)
          ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest))
        ∂(SUNHaar.sunHaarMeasure N) := by
  let g_m : ((ι × MatCoord N) →₀ ℕ) → SUN N → ℝ :=
    fun m u => evalMvPoly (MvPolynomial.monomial (extractCoordExp a₀ m) 1) u.1
  let f_m : ((ι × MatCoord N) →₀ ℕ) → ℝ → ℝ :=
    fun m t => evalProdMvPoly (MvPolynomial.monomial (restrictCoordExp a₀ m) 1)
      (Function.update rest j
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j))
  let df_m : ((ι × MatCoord N) →₀ ℕ) → ℝ :=
    fun m => prodDeriv j a (evalProdMvPoly (MvPolynomial.monomial (restrictCoordExp a₀ m) 1)) rest
  have hfm_deriv : ∀ m, HasDerivAt (f_m m) (df_m m) 0 := fun m =>
    hasDerivAt_evalProdMvPoly_update j a (MvPolynomial.monomial (restrictCoordExp a₀ m) 1) rest
  have hderiv_P : ∀ u : SUN N,
      prodDeriv j.1 a (evalProdMvPoly P)
        ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest)) =
      ∑ m ∈ P.support, P.coeff m * g_m m u * df_m m := by
    intro u
    have hfun : (fun t : ℝ => evalProdMvPoly P
        (Function.update ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest)) j.1
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t *
            (CharacterExpansion.splitCoordEquiv a₀).symm (u, rest) j.1))) =
        fun t : ℝ => ∑ m ∈ P.support, P.coeff m * g_m m u * f_m m t := by
      funext t
      have hupd : Function.update ((CharacterExpansion.splitCoordEquiv a₀).symm (u, rest)) j.1
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t *
              (CharacterExpansion.splitCoordEquiv a₀).symm (u, rest) j.1) =
          (CharacterExpansion.splitCoordEquiv a₀).symm
            (u, Function.update rest j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j)) := by
        funext i
        by_cases hi : i = a₀
        · rw [hi]
          have hne : a₀ ≠ j.1 := j.2.symm
          simp [hne, CharacterExpansion.splitCoordEquiv]
        · by_cases hij : i = j.1
          · rw [hij]
            have hjne : j.1 ≠ a₀ := j.2
            have hsub : (⟨j.1, hjne⟩ : { i : ι // i ≠ a₀ }) = j := Subtype.ext rfl
            simp [hjne, hsub, CharacterExpansion.splitCoordEquiv]
          · have hsub : (⟨i, hi⟩ : { i : ι // i ≠ a₀ }) ≠ j := fun h => hij (congrArg Subtype.val h)
            simp [hi, hij, hsub, CharacterExpansion.splitCoordEquiv]
      rw [hupd]
      have hev_sum : evalProdMvPoly P
          ((CharacterExpansion.splitCoordEquiv a₀).symm
            (u, Function.update rest j
              (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j))) =
          ∑ m ∈ P.support, evalProdMvPoly (MvPolynomial.monomial m (P.coeff m))
            ((CharacterExpansion.splitCoordEquiv a₀).symm
              (u, Function.update rest j
                (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j))) := by
        unfold evalProdMvPoly
        conv_lhs => rw [MvPolynomial.as_sum P]
        exact map_sum _ _ _
      rw [hev_sum]
      refine Finset.sum_congr rfl fun m _ => evalProdMvPoly_monomial_split a₀ m _ u _
    have hd : HasDerivAt (fun t : ℝ => ∑ m ∈ P.support, P.coeff m * g_m m u * f_m m t)
        (∑ m ∈ P.support, P.coeff m * g_m m u * df_m m) 0 :=
      HasDerivAt.fun_sum fun m _ => (hfm_deriv m).const_mul (P.coeff m * g_m m u)
    unfold prodDeriv
    rw [hfun, hd.deriv]
  have hderiv_marg :
      prodDeriv j a (evalProdMvPoly (marginalPoly a₀ P)) rest =
      ∑ m ∈ P.support, P.coeff m *
        (∫ u : SUN N, g_m m u ∂(SUNHaar.sunHaarMeasure N)) * df_m m := by
    have hfun : (fun t : ℝ => evalProdMvPoly (marginalPoly a₀ P)
        (Function.update rest j
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * rest j))) =
        fun t : ℝ => ∑ m ∈ P.support,
          (P.coeff m * ∫ u : SUN N, g_m m u ∂(SUNHaar.sunHaarMeasure N)) * f_m m t := by
      funext t
      unfold marginalPoly
      simp only [evalProdMvPoly, map_sum, MvPolynomial.eval_monomial, one_mul, f_m, g_m]
    have hd : HasDerivAt (fun t : ℝ => ∑ m ∈ P.support,
          (P.coeff m * ∫ u : SUN N, g_m m u ∂(SUNHaar.sunHaarMeasure N)) * f_m m t)
        (∑ m ∈ P.support,
          (P.coeff m * ∫ u : SUN N, g_m m u ∂(SUNHaar.sunHaarMeasure N)) * df_m m) 0 :=
      HasDerivAt.fun_sum fun m _ => (hfm_deriv m).const_mul _
    unfold prodDeriv
    rw [hfun, hd.deriv]
  rw [hderiv_marg]
  simp_rw [hderiv_P]
  have hint : ∀ m ∈ P.support,
      Integrable (fun u : SUN N => P.coeff m * g_m m u * df_m m)
        (SUNHaar.sunHaarMeasure N) := fun m _ =>
    integrable_of_continuous_sun
      ((continuous_const.mul (continuous_comp_sun (contDiff_evalMvPoly 0 _).continuous)).mul
        continuous_const)
  rw [integral_finsetSum P.support hint]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hre : (fun u : SUN N => P.coeff m * g_m m u * df_m m) =
      fun u => (P.coeff m * df_m m) * g_m m u := by funext u; ring
  rw [hre, integral_const_mul]
  ring

/-- **Zero-loss Efron–Stein Product Tensorization of the `SU(N)` Haar Poincaré Inequality**:
    for every finite index type `ι` and every degree-`≤ k` polynomial `P` on `ι → SU(N)` (`N ≥ 2`),
    `Var(P) ≤ λ_Lich(N)⁻¹ ∫ Γ_ι(P, P) dμ_Haar^{|ι|}` with zero loss in the constant. -/
theorem prodHaar_poincare_poly {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (_hn : Fintype.card ι = n)
      (P : ProdPolyDegLe N ι k),
      prodHaarVar N (evalProdMvPoly P.1) ≤
        (4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))) *
          ∫ U : ι → SUN N, prodGamma (evalProdMvPoly P.1) U
            ∂(Measure.pi (fun _ : ι => SUNHaar.sunHaarMeasure N))
  | 0, ι, _, _, hn, P => by
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
      have : Subsingleton (ι → SUN N) := inferInstance
      let μ := Measure.pi (fun _ : ι => SUNHaar.sunHaarMeasure N)
      have hconst : ∀ U : ι → SUN N, evalProdMvPoly P.1 U = evalProdMvPoly P.1 (fun i => isEmptyElim i) :=
        fun U => congrArg (evalProdMvPoly P.1) (Subsingleton.elim _ _)
      have hvar0 : prodHaarVar N (evalProdMvPoly P.1) = 0 := by
        unfold prodHaarVar
        have hm : ∫ V : ι → SUN N, evalProdMvPoly P.1 V ∂μ =
            evalProdMvPoly P.1 (fun i => isEmptyElim i) := by
          simp_rw [hconst]
          simp [integral_const]
        change ∫ U : ι → SUN N, (evalProdMvPoly P.1 U - ∫ V : ι → SUN N, evalProdMvPoly P.1 V ∂μ) ^ 2 ∂μ = 0
        rw [hm]
        simp [hconst]
      have hgam0 : ∫ U : ι → SUN N, prodGamma (evalProdMvPoly P.1) U ∂μ = 0 := by
        have h : ∀ U, prodGamma (evalProdMvPoly P.1) U = 0 := fun U => by
          unfold prodGamma; simp
        simp_rw [h, integral_zero]
      rw [hvar0, hgam0, mul_zero]
  | n + 1, ι, _, _, hn, P => by
      have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨a₀⟩ := hne
      let ι' := { i : ι // i ≠ a₀ }
      have hcard' : Fintype.card ι' = n := by
        change Fintype.card { i : ι // ¬ i = a₀ } = n
        have h := Fintype.card_subtype_compl (fun i : ι => i = a₀)
        simp only [Fintype.card_unique] at h
        rw [hn] at h
        omega
      let μ1 := SUNHaar.sunHaarMeasure N
      let μ' := Measure.pi (fun _ : ι' => μ1)
      let μ := Measure.pi (fun _ : ι => μ1)
      let e := CharacterExpansion.splitCoordEquiv (α := SUN N) a₀
      have hmp := CharacterExpansion.measurePreserving_splitCoordEquiv_symm μ1 a₀
      set C : ℝ := 4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))
      have hC_pos : 0 < C := by
        have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
        have h1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
        have h2 : (0 : ℝ) < (N : ℝ) ^ 2 - 2 := by nlinarith
        exact div_pos (by linarith) (mul_pos (by linarith) h1)
      let F : (ι → SUN N) → ℝ := evalProdMvPoly P.1
      have hF_cont : Continuous F := continuous_evalProdMvPoly P.1
      have he_symm_cont : Continuous e.symm := by
        refine continuous_pi fun i => ?_
        change Continuous (fun p : SUN N × (ι' → SUN N) => if hi : i = a₀ then p.1 else p.2 ⟨i, hi⟩)
        by_cases hi : i = a₀
        · simp only [hi, ↓reduceDIte]; exact continuous_fst
        · simp only [hi, ↓reduceDIte]; exact (continuous_apply (⟨i, hi⟩ : ι')).comp continuous_snd
      have hF_prod_cont : Continuous (fun p : SUN N × (ι' → SUN N) => F (e.symm p)) :=
        hF_cont.comp he_symm_cont
      -- Marginal polynomial `Q` on `ι'` of total degree `≤ k`.
      let Q_poly : MvPolynomial (ι' × MatCoord N) ℝ := marginalPoly a₀ P.1
      have hQ_mem : Q_poly ∈ ProdPolyDegLe N ι' k := by
        rw [MvPolynomial.mem_restrictTotalDegree]
        exact (totalDegree_marginalPoly_le a₀ P.1).trans
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp P.2)
      let Q : ProdPolyDegLe N ι' k := ⟨Q_poly, hQ_mem⟩
      let G : (ι' → SUN N) → ℝ := evalProdMvPoly Q.1
      have hG_eq : ∀ rest : ι' → SUN N, G rest = ∫ u : SUN N, F (e.symm (u, rest)) ∂μ1 :=
        fun rest => evalProdMvPoly_marginalPoly a₀ P.1 rest
      have hG_cont : Continuous G := continuous_evalProdMvPoly Q.1
      -- Law of Total Variance: `Var_μ(F) = ∫_rest Var_{μ1}(F(·, rest)) + Var_{μ'}(G)`.
      have hF_int : Integrable F μ := integrable_of_continuous_prod hF_cont
      have hF2_int : Integrable (fun U => (F U) ^ 2) μ :=
        integrable_of_continuous_prod (hF_cont.pow 2)
      have hG_int : Integrable G μ' := integrable_of_continuous_prod hG_cont
      have hG2_int : Integrable (fun rest => (G rest) ^ 2) μ' :=
        integrable_of_continuous_prod (hG_cont.pow 2)
      have hFp_int : Integrable (fun p : SUN N × (ι' → SUN N) => F (e.symm p)) (μ1.prod μ') :=
        hF_prod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hFp2_int : Integrable (fun p : SUN N × (ι' → SUN N) => (F (e.symm p)) ^ 2) (μ1.prod μ') :=
        (hF_prod_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmean_eq : ∫ U : ι → SUN N, F U ∂μ = ∫ rest : ι' → SUN N, G rest ∂μ' := by
        rw [← hmp.integral_comp' F, MeasureTheory.integral_prod_symm _ hFp_int]
        exact integral_congr_ae (Eventually.of_forall fun rest => (hG_eq rest).symm)
      have hsq_eq : ∫ U : ι → SUN N, (F U) ^ 2 ∂μ =
          ∫ rest : ι' → SUN N, (∫ u : SUN N, (F (e.symm (u, rest))) ^ 2 ∂μ1) ∂μ' := by
        rw [← hmp.integral_comp' (fun U => (F U) ^ 2), MeasureTheory.integral_prod_symm _ hFp2_int]
      have hslice_var_eq : ∀ rest : ι' → SUN N,
          sunHaarVar N (evalMvPoly (slicePoly a₀ rest P.1)) =
            (∫ u : SUN N, (F (e.symm (u, rest))) ^ 2 ∂μ1) - (G rest) ^ 2 := by
        intro rest
        unfold sunHaarVar
        have hev : ∀ u : SUN N, evalMvPoly (slicePoly a₀ rest P.1) u.1 = F (e.symm (u, rest)) :=
          fun u => evalMvPoly_slicePoly a₀ rest P.1 u
        simp_rw [hev]
        have hfc : Continuous (fun u : SUN N => F (e.symm (u, rest))) :=
          hF_prod_cont.comp (continuous_id.prodMk continuous_const)
        rw [variance_eq_sub_sq (integrable_of_continuous_sun hfc)
          (integrable_of_continuous_sun (hfc.pow 2)), ← hG_eq rest]
      have hslice_int2 : Integrable (fun rest : ι' → SUN N =>
          ∫ u : SUN N, (F (e.symm (u, rest))) ^ 2 ∂μ1) μ' :=
        hFp2_int.integral_prod_right
      have htotal_var : prodHaarVar N F =
          (∫ rest : ι' → SUN N, sunHaarVar N (evalMvPoly (slicePoly a₀ rest P.1)) ∂μ') +
          prodHaarVar N G := by
        unfold prodHaarVar
        rw [variance_eq_sub_sq hF_int hF2_int, variance_eq_sub_sq hG_int hG2_int]
        simp_rw [hslice_var_eq]
        rw [integral_sub hslice_int2 hG2_int, ← hsq_eq, ← hmean_eq]
        ring
      -- Term 1: Single-link Poincaré on coordinate `a₀`.
      have hterm1_pt : ∀ rest : ι' → SUN N,
          sunHaarVar N (evalMvPoly (slicePoly a₀ rest P.1)) ≤
            C * ∫ u : SUN N,
              (∑ a : GellMannIndex N, (prodDeriv a₀ a F (e.symm (u, rest))) ^ 2) ∂μ1 := by
        intro rest
        have hmem : slicePoly a₀ rest P.1 ∈ PolyDegLe N k := by
          rw [MvPolynomial.mem_restrictTotalDegree]
          exact (totalDegree_slicePoly_le a₀ rest P.1).trans
            ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp P.2)
        have hpoinc := sunHaar_poincare_poly hN k ⟨slicePoly a₀ rest P.1, hmem⟩
        refine hpoinc.trans_eq ?_
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        unfold gammaSUN gammaAmbient
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [prodDeriv_evalProdMvPoly_at_split a₀ a P.1 rest u, sq]
        rfl
      have hDa0_cont : Continuous (fun p : SUN N × (ι' → SUN N) =>
          ∑ a : GellMannIndex N, (prodDeriv a₀ a F (e.symm p)) ^ 2) :=
        continuous_finsetSum _ fun a _ =>
          ((continuous_prodDeriv_evalProdMvPoly a₀ a P.1).comp he_symm_cont).pow 2
      have hDa0_int : Integrable (fun p : SUN N × (ι' → SUN N) =>
          ∑ a : GellMannIndex N, (prodDeriv a₀ a F (e.symm p)) ^ 2) (μ1.prod μ') :=
        hDa0_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hterm1 : ∫ rest : ι' → SUN N, sunHaarVar N (evalMvPoly (slicePoly a₀ rest P.1)) ∂μ' ≤
          C * ∫ U : ι → SUN N, (∑ a : GellMannIndex N, (prodDeriv a₀ a F U) ^ 2) ∂μ := by
        have hvar_int : Integrable (fun rest : ι' → SUN N =>
            sunHaarVar N (evalMvPoly (slicePoly a₀ rest P.1))) μ' := by
          simp_rw [hslice_var_eq]
          exact hslice_int2.sub hG2_int
        have hrhs_int : Integrable (fun rest : ι' → SUN N =>
            C * ∫ u : SUN N,
              (∑ a : GellMannIndex N, (prodDeriv a₀ a F (e.symm (u, rest))) ^ 2) ∂μ1) μ' :=
          hDa0_int.integral_prod_right.const_mul C
        calc ∫ rest : ι' → SUN N, sunHaarVar N (evalMvPoly (slicePoly a₀ rest P.1)) ∂μ'
            ≤ ∫ rest : ι' → SUN N,
                C * ∫ u : SUN N,
                  (∑ a : GellMannIndex N, (prodDeriv a₀ a F (e.symm (u, rest))) ^ 2) ∂μ1 ∂μ' :=
              integral_mono hvar_int hrhs_int hterm1_pt
          _ = C * ∫ rest : ι' → SUN N, ∫ u : SUN N,
                (∑ a : GellMannIndex N, (prodDeriv a₀ a F (e.symm (u, rest))) ^ 2) ∂μ1 ∂μ' :=
              integral_const_mul _ _
          _ = C * ∫ p : SUN N × (ι' → SUN N),
                (∑ a : GellMannIndex N, (prodDeriv a₀ a F (e.symm p)) ^ 2) ∂(μ1.prod μ') := by
              rw [MeasureTheory.integral_prod_symm _ hDa0_int]
          _ = C * ∫ U : ι → SUN N, (∑ a : GellMannIndex N, (prodDeriv a₀ a F U) ^ 2) ∂μ := by
              rw [hmp.integral_comp' (fun U => ∑ a : GellMannIndex N, (prodDeriv a₀ a F U) ^ 2)]
      -- Term 2: Induction hypothesis on `ι'` + Jensen `(D_{j,a} G)² ≤ ∫ (D_{j,a} F)²`.
      have hIH := prodHaar_poincare_poly hN k n hcard' Q
      have hterm2_pt : ∀ rest : ι' → SUN N,
          prodGamma G rest ≤
            ∫ u : SUN N,
              (∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F (e.symm (u, rest))) ^ 2) ∂μ1 := by
        intro rest
        have hja_cont : ∀ (j : ι') (a : GellMannIndex N),
            Continuous (fun u : SUN N => prodDeriv j.1 a F (e.symm (u, rest))) := fun j a =>
          (continuous_prodDeriv_evalProdMvPoly j.1 a P.1).comp
            (he_symm_cont.comp (continuous_id.prodMk continuous_const))
        have hja_int2 : ∀ (j : ι') (a : GellMannIndex N),
            Integrable (fun u : SUN N => (prodDeriv j.1 a F (e.symm (u, rest))) ^ 2) μ1 :=
          fun j a => integrable_of_continuous_sun ((hja_cont j a).pow 2)
        have hsum_int : ∀ j : ι',
            Integrable (fun u : SUN N =>
              ∑ a : GellMannIndex N, (prodDeriv j.1 a F (e.symm (u, rest))) ^ 2) μ1 := fun j =>
          integrable_finsetSum _ fun a _ => hja_int2 j a
        rw [integral_finsetSum _ fun j _ => hsum_int j]
        unfold prodGamma
        refine Finset.sum_le_sum fun j _ => ?_
        rw [integral_finsetSum _ fun a _ => hja_int2 j a]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [prodDeriv_marginalPoly a₀ j a P.1 rest]
        exact sq_integral_le_integral_sq
          (integrable_of_continuous_sun (hja_cont j a)) (hja_int2 j a)
      have hDrest_cont : Continuous (fun p : SUN N × (ι' → SUN N) =>
          ∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F (e.symm p)) ^ 2) :=
        continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
          ((continuous_prodDeriv_evalProdMvPoly j.1 a P.1).comp he_symm_cont).pow 2
      have hDrest_int : Integrable (fun p : SUN N × (ι' → SUN N) =>
          ∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F (e.symm p)) ^ 2) (μ1.prod μ') :=
        hDrest_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hGgam_cont : Continuous (prodGamma G) :=
        continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
          (continuous_prodDeriv_evalProdMvPoly j a Q.1).pow 2
      have hterm2 : prodHaarVar N G ≤
          C * ∫ U : ι → SUN N,
            (∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F U) ^ 2) ∂μ := by
        refine hIH.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        calc ∫ rest : ι' → SUN N, prodGamma G rest ∂μ'
            ≤ ∫ rest : ι' → SUN N, ∫ u : SUN N,
                (∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F (e.symm (u, rest))) ^ 2)
                ∂μ1 ∂μ' :=
              integral_mono (integrable_of_continuous_prod hGgam_cont)
                hDrest_int.integral_prod_right hterm2_pt
          _ = ∫ p : SUN N × (ι' → SUN N),
                (∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F (e.symm p)) ^ 2)
                ∂(μ1.prod μ') :=
              (MeasureTheory.integral_prod_symm _ hDrest_int).symm
          _ = ∫ U : ι → SUN N,
                (∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F U) ^ 2) ∂μ :=
              hmp.integral_comp'
                (fun U => ∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F U) ^ 2)
      -- Recombine `a₀` and `ι'` into `prodGamma F`.
      have hsplit_gam : ∀ U : ι → SUN N,
          prodGamma F U =
            (∑ a : GellMannIndex N, (prodDeriv a₀ a F U) ^ 2) +
            (∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F U) ^ 2) := by
        intro U
        unfold prodGamma
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
        congr 1
        rw [Finset.sum_subtype (Finset.univ.erase a₀) (p := fun i => i ≠ a₀) (fun i => by simp)]
      have h1_int : Integrable (fun U : ι → SUN N =>
          ∑ a : GellMannIndex N, (prodDeriv a₀ a F U) ^ 2) μ :=
        integrable_of_continuous_prod
          (continuous_finsetSum _ fun a _ => (continuous_prodDeriv_evalProdMvPoly a₀ a P.1).pow 2)
      have h2_int : Integrable (fun U : ι → SUN N =>
          ∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F U) ^ 2) μ :=
        integrable_of_continuous_prod
          (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
            (continuous_prodDeriv_evalProdMvPoly j.1 a P.1).pow 2)
      have hgam_add : ∫ U : ι → SUN N, prodGamma F U ∂μ =
          (∫ U : ι → SUN N, (∑ a : GellMannIndex N, (prodDeriv a₀ a F U) ^ 2) ∂μ) +
          (∫ U : ι → SUN N, (∑ j : ι', ∑ a : GellMannIndex N, (prodDeriv j.1 a F U) ^ 2) ∂μ) := by
        simp_rw [hsplit_gam]
        exact integral_add h1_int h2_int
      rw [htotal_var, hgam_add, mul_add]
      exact add_le_add hterm1 hterm2

/-- **Zero-loss Product Tensorization on `FiniteBoxConfig N Λ`**:
    for all `N ≥ 2`, every `Λ : SymmetricBox`, and every degree-`≤ k` box polynomial `F`,
    `boxHaarVar N Λ (evalBoxPoly F) ≤ λ_Lich(N)⁻¹ ∫ boxGamma N Λ (evalBoxPoly F) dμ_Haar`. -/
theorem boxHaar_poincare_poly {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (k : ℕ)
    (F : BoxPolyDegLe N Λ k) :
    boxHaarVar N Λ (evalBoxPoly F) ≤
      (4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))) *
        ∫ U : FiniteBoxConfig N Λ,
          boxGamma N Λ (evalBoxPoly F) U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
  prodHaar_poincare_poly hN k (Fintype.card Λ.boxLinks) rfl F

/-! ## 5. Entropy Variational Principle, Holley–Stroock Perturbation, and Herbst Concentration -/

/-- Intrinsic `C¹` regularity along every link and Gell-Mann generator on `FiniteBoxConfig N Λ`. -/
def IsBoxC1 (N : ℕ) (Λ : SymmetricBox) (F : FiniteBoxConfig N Λ → ℝ) : Prop :=
  Continuous F ∧
  ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
    Continuous (boxDeriv N Λ l a F) ∧
    ∀ (U : FiniteBoxConfig N Λ),
      HasDerivAt (fun t : ℝ => F (Function.update U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U l)))
        (boxDeriv N Λ l a F U) 0

/-- Relative entropy functional `Ent_μ(h) = ∫ h log h dμ - (∫ h dμ) log(∫ h dμ)`. -/
def boxEntropy (N : ℕ) (Λ : SymmetricBox) (μ : Measure (FiniteBoxConfig N Λ))
    (h : FiniteBoxConfig N Λ → ℝ) : ℝ :=
  (∫ U, h U * Real.log (h U) ∂μ) - (∫ U, h U ∂μ) * Real.log (∫ U, h U ∂μ)

/-- Logarithmic Sobolev inequality with constant `ρ > 0` on `(FiniteBoxConfig N Λ, μ)`:
    `Ent_μ(g²) ≤ (2 / ρ) ∫ |∇ g|² dμ` for every `IsBoxC1` observable `g`. -/
def SatisfiesBoxLSI (N : ℕ) (Λ : SymmetricBox) (μ : Measure (FiniteBoxConfig N Λ))
    (ρ : ℝ) : Prop :=
  ∀ (g : FiniteBoxConfig N Λ → ℝ), IsBoxC1 N Λ g →
    boxEntropy N Λ μ (fun U => (g U) ^ 2) ≤ (2 / ρ) * ∫ U, boxGamma N Λ g U ∂μ

/-- Elementary scalar convexity inequality `a log(a / c) - a + c ≥ 0` for `a > 0, c > 0`. -/
lemma mul_log_div_sub_add_nonneg {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 ≤ a * Real.log (a / c) - a + c := by
  have hlog : Real.log (c / a) ≤ c / a - 1 := Real.log_le_sub_one_of_pos (div_pos hc ha)
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  have hdiv : a * (c / a - 1) = c - a := by field_simp
  have hneg : Real.log (c / a) = -Real.log (a / c) := by
    rw [← Real.log_inv, inv_div]
  rw [hneg, hdiv] at hmul
  linarith

/-- **Variational characterization of entropy**: for any strictly positive continuous `h`
    and any `c > 0`, `Ent_μ(h) ≤ ∫ (h log(h/c) - h + c) dμ`, with exact equality at `c = ∫ h dμ`. -/
theorem boxEntropy_le_variational {N : ℕ} {Λ : SymmetricBox}
    (μ : Measure (FiniteBoxConfig N Λ)) [IsProbabilityMeasure μ]
    {h : FiniteBoxConfig N Λ → ℝ} (hh_cont : Continuous h) (hh_pos : ∀ U, 0 < h U)
    {c : ℝ} (hc : 0 < c) :
    boxEntropy N Λ μ h ≤ ∫ U, (h U * Real.log (h U / c) - h U + c) ∂μ := by
  have hh_int : Integrable h μ := integrable_of_continuous_prod hh_cont
  have hlog_cont : Continuous (fun U => Real.log (h U)) :=
    Continuous.log hh_cont fun U => (hh_pos U).ne'
  have hhlog_int : Integrable (fun U => h U * Real.log (h U)) μ :=
    integrable_of_continuous_prod (hh_cont.mul hlog_cont)
  have hA_pos : 0 < ∫ U, h U ∂μ := by
    obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
      ⟨fun _ => 1, Set.mem_univ _⟩ hh_cont.continuousOn
    have hle : ∫ _U : FiniteBoxConfig N Λ, h U₀ ∂μ ≤ ∫ U, h U ∂μ :=
      integral_mono (integrable_const _) hh_int fun U => hmin (Set.mem_univ U)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hh_pos U₀) hle
  have hpt : (fun U => h U * Real.log (h U / c) - h U + c) =
      fun U => (h U * Real.log (h U) - (Real.log c + 1) * h U) + c := by
    funext U
    rw [Real.log_div (hh_pos U).ne' hc.ne']
    ring
  have hsub_int : Integrable (fun U => h U * Real.log (h U) - (Real.log c + 1) * h U) μ :=
    hhlog_int.sub (hh_int.const_mul (Real.log c + 1))
  rw [hpt, integral_add hsub_int (integrable_const c),
    integral_sub hhlog_int (hh_int.const_mul (Real.log c + 1)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  unfold boxEntropy
  have hineq := mul_log_div_sub_add_nonneg hA_pos hc
  rw [Real.log_div hA_pos.ne' hc.ne'] at hineq
  linarith

/-- Exact attainment of the variational infimum at `c = ∫ h dμ`. -/
theorem boxEntropy_eq_variational_at_mean {N : ℕ} {Λ : SymmetricBox}
    (μ : Measure (FiniteBoxConfig N Λ)) [IsProbabilityMeasure μ]
    {h : FiniteBoxConfig N Λ → ℝ} (hh_cont : Continuous h) (hh_pos : ∀ U, 0 < h U) :
    boxEntropy N Λ μ h =
      ∫ U, (h U * Real.log (h U / ∫ V, h V ∂μ) - h U + ∫ V, h V ∂μ) ∂μ := by
  set A := ∫ V, h V ∂μ
  have hh_int : Integrable h μ := integrable_of_continuous_prod hh_cont
  have hlog_cont : Continuous (fun U => Real.log (h U)) :=
    Continuous.log hh_cont fun U => (hh_pos U).ne'
  have hhlog_int : Integrable (fun U => h U * Real.log (h U)) μ :=
    integrable_of_continuous_prod (hh_cont.mul hlog_cont)
  have hA_pos : 0 < A := by
    obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
      ⟨fun _ => 1, Set.mem_univ _⟩ hh_cont.continuousOn
    have hle : ∫ _U : FiniteBoxConfig N Λ, h U₀ ∂μ ≤ A :=
      integral_mono (integrable_const _) hh_int fun U => hmin (Set.mem_univ U)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hh_pos U₀) hle
  have hpt : (fun U => h U * Real.log (h U / A) - h U + A) =
      fun U => (h U * Real.log (h U) - (Real.log A + 1) * h U) + A := by
    funext U
    rw [Real.log_div (hh_pos U).ne' hA_pos.ne']
    ring
  have hsub_int : Integrable (fun U => h U * Real.log (h U) - (Real.log A + 1) * h U) μ :=
    hhlog_int.sub (hh_int.const_mul (Real.log A + 1))
  rw [hpt, integral_add hsub_int (integrable_const A),
    integral_sub hhlog_int (hh_int.const_mul (Real.log A + 1)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  unfold boxEntropy
  ring

/-- **Holley–Stroock bounded-perturbation entropy comparison**: if `dν = w dμ` with
    `w ≤ K` pointwise, then `Ent_ν(h) ≤ K * Ent_μ(h)` for every strictly positive
    continuous `h`. -/
theorem holley_stroock_entropy_le {N : ℕ} {Λ : SymmetricBox}
    (μ ν : Measure (FiniteBoxConfig N Λ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w : FiniteBoxConfig N Λ → ℝ) (hw_cont : Continuous w)
    {K : ℝ} (hw_le : ∀ U, w U ≤ K)
    (hν_eq : ∀ f : FiniteBoxConfig N Λ → ℝ, Continuous f → ∫ U, f U ∂ν = ∫ U, w U * f U ∂μ)
    {h : FiniteBoxConfig N Λ → ℝ} (hh_cont : Continuous h) (hh_pos : ∀ U, 0 < h U) :
    boxEntropy N Λ ν h ≤ K * boxEntropy N Λ μ h := by
  set c := ∫ V, h V ∂μ
  have hh_int : Integrable h μ := integrable_of_continuous_prod hh_cont
  have hc_pos : 0 < c := by
    obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
      ⟨fun _ => 1, Set.mem_univ _⟩ hh_cont.continuousOn
    have hle : ∫ _U : FiniteBoxConfig N Λ, h U₀ ∂μ ≤ c :=
      integral_mono (integrable_const _) hh_int fun U => hmin (Set.mem_univ U)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (hh_pos U₀) hle
  let φ : FiniteBoxConfig N Λ → ℝ := fun U => h U * Real.log (h U / c) - h U + c
  have hφ_cont : Continuous φ :=
    ((hh_cont.mul ((hh_cont.div_const c).log fun U => (div_pos (hh_pos U) hc_pos).ne')).sub
      hh_cont).add continuous_const
  have hφ_nn : ∀ U, 0 ≤ φ U := fun U => mul_log_div_sub_add_nonneg (hh_pos U) hc_pos
  calc boxEntropy N Λ ν h
      ≤ ∫ U, φ U ∂ν := boxEntropy_le_variational ν hh_cont hh_pos hc_pos
    _ = ∫ U, w U * φ U ∂μ := hν_eq φ hφ_cont
    _ ≤ ∫ U, K * φ U ∂μ :=
        integral_mono (integrable_of_continuous_prod (hw_cont.mul hφ_cont))
          (integrable_of_continuous_prod (continuous_const.mul hφ_cont))
          fun U => mul_le_mul_of_nonneg_right (hw_le U) (hφ_nn U)
    _ = K * ∫ U, φ U ∂μ := integral_const_mul _ _
    _ = K * boxEntropy N Λ μ h := by rw [boxEntropy_eq_variational_at_mean μ hh_cont hh_pos]

/-- Chain rule for `IsBoxC1`: composing with a `C¹` scalar map `φ : ℝ → ℝ` preserves `IsBoxC1`
    and scales `boxGamma` by `(deriv φ (F U))²`. -/
lemma isBoxC1_comp_contDiff {N : ℕ} {Λ : SymmetricBox} {F : FiniteBoxConfig N Λ → ℝ}
    (hF : IsBoxC1 N Λ F) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IsBoxC1 N Λ (fun U => φ (F U)) ∧
    (∀ l a U, boxDeriv N Λ l a (fun V => φ (F V)) U = deriv φ (F U) * boxDeriv N Λ l a F U) ∧
    (∀ U, boxGamma N Λ (fun V => φ (F V)) U = (deriv φ (F U)) ^ 2 * boxGamma N Λ F U) := by
  have hchain : ∀ l a U,
      HasDerivAt (fun t : ℝ => φ (F (Function.update U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * U l))))
        (deriv φ (F U) * boxDeriv N Λ l a F U) 0 := by
    intro l a U
    have h0 : Function.update U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U l) = U := by
      funext l'
      by_cases hl : l' = l
      · subst hl
        simp only [Function.update_self]
        ext i j
        change (NormedSpace.exp ((0 : ℝ) • gellMann N a) * (U l').1) i j = (U l').1 i j
        simp [NormedSpace.exp_zero]
      · simp [hl]
    have hφd : HasDerivAt φ (deriv φ (F U)) (F U) :=
      (hφ.differentiable one_ne_zero (F U)).hasDerivAt
    have hφd' : HasDerivAt φ (deriv φ (F U))
        (F (Function.update U l
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0 * U l))) := by
      rw [h0]
      exact hφd
    have hFd := (hF.2 l a).2 U
    exact HasDerivAt.comp (0 : ℝ) hφd' hFd
  have hderiv_eq : ∀ l a U,
      boxDeriv N Λ l a (fun V => φ (F V)) U = deriv φ (F U) * boxDeriv N Λ l a F U :=
    fun l a U => (hchain l a U).deriv
  have hC1 : IsBoxC1 N Λ (fun U => φ (F U)) := by
    refine ⟨hφ.continuous.comp hF.1, fun l a => ⟨?_, fun U => ?_⟩⟩
    · have heq : boxDeriv N Λ l a (fun V => φ (F V)) =
          fun U => deriv φ (F U) * boxDeriv N Λ l a F U := funext (hderiv_eq l a)
      rw [heq]
      exact ((hφ.continuous_deriv le_rfl).comp hF.1).mul (hF.2 l a).1
    · rw [hderiv_eq l a U]
      exact hchain l a U
  refine ⟨hC1, hderiv_eq, fun U => ?_⟩
  unfold boxGamma prodGamma
  simp_rw [show ∀ l a, prodDeriv l a (fun V => φ (F V)) U =
      deriv φ (F U) * prodDeriv l a F U from fun l a => hderiv_eq l a U]
  simp_rw [mul_pow, ← Finset.mul_sum]

/-- **Herbst's sub-Gaussian concentration inequality** for positive `lam > 0`. -/
lemma herbst_subgaussian_pos {N : ℕ} {Λ : SymmetricBox}
    (μ : Measure (FiniteBoxConfig N Λ)) [IsProbabilityMeasure μ]
    {ρ L : ℝ} (hρ : 0 < ρ) (hLSI : SatisfiesBoxLSI N Λ μ ρ)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : IsBoxC1 N Λ F)
    (hLip : ∀ U, boxGamma N Λ F U ≤ L ^ 2) {lam : ℝ} (hlam : 0 < lam) :
    ∫ U, Real.exp (lam * (F U - ∫ V, F V ∂μ)) ∂μ ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ)) := by
  set m : ℝ := ∫ V, F V ∂μ
  let F₀ : FiniteBoxConfig N Λ → ℝ := fun U => F U - m
  have hsub_cd : ContDiff ℝ 1 (fun x : ℝ => x - m) := contDiff_id.sub contDiff_const
  have hF₀_C1 : IsBoxC1 N Λ F₀ := (isBoxC1_comp_contDiff hF hsub_cd).1
  have hF₀_gam : ∀ U, boxGamma N Λ F₀ U ≤ L ^ 2 := by
    intro U
    have hcomp := isBoxC1_comp_contDiff hF hsub_cd
    have hder : deriv (fun x : ℝ => x - m) (F U) = 1 := by
      have := (hasDerivAt_id (F U)).sub_const m
      exact this.deriv
    have heq := hcomp.2.2 U
    rw [hder, one_pow, one_mul] at heq
    rw [heq]
    exact hLip U
  have hF₀_mean : ∫ U, F₀ U ∂μ = 0 := by
    have hF_int : Integrable F μ := integrable_of_continuous_prod hF.1
    change ∫ U, (F U - m) ∂μ = 0
    rw [integral_sub hF_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  -- Compactness gives a global uniform bound `|F₀ U| ≤ M`.
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF₀_C1.1.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM (fun _ => 1) (Set.mem_univ _))
  have hF₀_abs : ∀ U, |F₀ U| ≤ M := fun U => by
    simpa [Real.norm_eq_abs] using hM U (Set.mem_univ U)
  let Z : ℝ → ℝ := fun t => ∫ U, Real.exp (t * F₀ U) ∂μ
  let Z' : ℝ → ℝ := fun t => ∫ U, F₀ U * Real.exp (t * F₀ U) ∂μ
  have hZ_pos : ∀ t : ℝ, 0 < Z t := by
    intro t
    have hlo : ∀ U, Real.exp (-(|t| * M)) ≤ Real.exp (t * F₀ U) := by
      intro U
      refine Real.exp_le_exp.mpr ?_
      have h1 : -(t * F₀ U) ≤ |t * F₀ U| := neg_le_abs _
      rw [abs_mul] at h1
      have h2 : |t| * |F₀ U| ≤ |t| * M := mul_le_mul_of_nonneg_left (hF₀_abs U) (abs_nonneg t)
      linarith
    have hcont : Continuous (fun U => Real.exp (t * F₀ U)) :=
      Real.continuous_exp.comp (continuous_const.mul hF₀_C1.1)
    have hle : ∫ _U : FiniteBoxConfig N Λ, Real.exp (-(|t| * M)) ∂μ ≤ Z t :=
      integral_mono (integrable_const _) (integrable_of_continuous_prod hcont) hlo
    rw [integral_const, probReal_univ, one_smul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hZ_zero : Z 0 = 1 := by
    simp [Z]
  have hZ'_zero : Z' 0 = 0 := by
    simpa [Z'] using hF₀_mean
  have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (Z' t) t := by
    intro t
    let B : ℝ := M * Real.exp ((|t| + 1) * M)
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun s U => Real.exp (s * F₀ U))
      (F' := fun s U => F₀ U * Real.exp (s * F₀ U))
      (x₀ := t) (bound := fun _ => B) (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s =>
        (Real.continuous_exp.comp (continuous_const.mul hF₀_C1.1)).aestronglyMeasurable)
      (integrable_of_continuous_prod (Real.continuous_exp.comp (continuous_const.mul hF₀_C1.1)))
      ((hF₀_C1.1.mul (Real.continuous_exp.comp (continuous_const.mul hF₀_C1.1))).aestronglyMeasurable)
      (ae_of_all _ fun U s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hs_le : |s| ≤ |t| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          linarith [abs_sub_abs_le_abs_sub s t]
        have hexp : Real.exp (s * F₀ U) ≤ Real.exp ((|t| + 1) * M) := by
          refine Real.exp_le_exp.mpr ?_
          calc s * F₀ U ≤ |s * F₀ U| := le_abs_self _
            _ = |s| * |F₀ U| := abs_mul _ _
            _ ≤ (|t| + 1) * M := mul_le_mul hs_le (hF₀_abs U) (abs_nonneg _) (by positivity)
        exact mul_le_mul (hF₀_abs U) hexp (Real.exp_pos _).le hM_nn)
      (integrable_const B)
      (ae_of_all _ fun U s _ => by
        have h1 : HasDerivAt (fun r : ℝ => r * F₀ U) (F₀ U) s := by
          simpa using (hasDerivAt_id s).mul_const (F₀ U)
        have h2 : HasDerivAt (fun r : ℝ => Real.exp (r * F₀ U)) (Real.exp (s * F₀ U) * F₀ U) s :=
          h1.exp
        simpa [mul_comm] using h2)
    exact key.2
  -- Key LSI differential inequality: `t Z'(t) - Z(t) log Z(t) ≤ (t² L² / (2 ρ)) Z(t)`.
  have hLSI_ineq : ∀ t : ℝ,
      t * Z' t - Z t * Real.log (Z t) ≤ (t ^ 2 * L ^ 2 / (2 * ρ)) * Z t := by
    intro t
    let φ : ℝ → ℝ := fun x => Real.exp ((t / 2) * x)
    have hφ : ContDiff ℝ 1 φ := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hcomp := isBoxC1_comp_contDiff hF₀_C1 hφ
    let g : FiniteBoxConfig N Λ → ℝ := fun U => φ (F₀ U)
    have hlsi := hLSI g hcomp.1
    have hgsq : ∀ U, (g U) ^ 2 = Real.exp (t * F₀ U) := fun U => by
      simp only [g, φ, sq, ← Real.exp_add]
      congr 1; ring
    have hent : boxEntropy N Λ μ (fun U => (g U) ^ 2) = t * Z' t - Z t * Real.log (Z t) := by
      unfold boxEntropy
      simp_rw [hgsq, Real.log_exp]
      congr 1
      have hre : (fun U => Real.exp (t * F₀ U) * (t * F₀ U)) =
          fun U => t * (F₀ U * Real.exp (t * F₀ U)) := by funext U; ring
      rw [hre, integral_const_mul]
    have hφ_deriv : ∀ x : ℝ, deriv φ x = (t / 2) * φ x := fun x => by
      have hd : HasDerivAt φ ((t / 2) * φ x) x := by
        have h1 : HasDerivAt (fun r : ℝ => (t / 2) * r) (t / 2) x := by
          simpa using (hasDerivAt_id x).const_mul (t / 2)
        have h2 : HasDerivAt φ (Real.exp ((t / 2) * x) * (t / 2)) x := h1.exp
        simpa [φ, mul_comm] using h2
      exact hd.deriv
    have hgam_le : ∀ U, boxGamma N Λ g U ≤ (t ^ 2 * L ^ 2 / 4) * Real.exp (t * F₀ U) := by
      intro U
      rw [hcomp.2.2 U, hφ_deriv (F₀ U)]
      have hsq : ((t / 2) * φ (F₀ U)) ^ 2 = (t ^ 2 / 4) * Real.exp (t * F₀ U) := by
        have h := hgsq U
        dsimp only [g] at h
        calc ((t / 2) * φ (F₀ U)) ^ 2 = (t ^ 2 / 4) * (φ (F₀ U)) ^ 2 := by ring
          _ = (t ^ 2 / 4) * Real.exp (t * F₀ U) := by rw [h]
      rw [hsq]
      have hnn : 0 ≤ (t ^ 2 / 4) * Real.exp (t * F₀ U) := by positivity
      calc (t ^ 2 / 4) * Real.exp (t * F₀ U) * boxGamma N Λ F₀ U
          ≤ (t ^ 2 / 4) * Real.exp (t * F₀ U) * L ^ 2 :=
            mul_le_mul_of_nonneg_left (hF₀_gam U) hnn
        _ = (t ^ 2 * L ^ 2 / 4) * Real.exp (t * F₀ U) := by ring
    have hgam_cont : Continuous (boxGamma N Λ g) :=
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
        (hcomp.1.2 l a).1.pow 2
    have hgam_int : Integrable (boxGamma N Λ g) μ := integrable_of_continuous_prod hgam_cont
    have hrhs_cont : Continuous (fun U => (t ^ 2 * L ^ 2 / 4) * Real.exp (t * F₀ U)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hF₀_C1.1))
    have hrhs_int : Integrable (fun U => (t ^ 2 * L ^ 2 / 4) * Real.exp (t * F₀ U)) μ :=
      integrable_of_continuous_prod hrhs_cont
    have hint_le : ∫ U, boxGamma N Λ g U ∂μ ≤ (t ^ 2 * L ^ 2 / 4) * Z t := by
      calc ∫ U, boxGamma N Λ g U ∂μ
          ≤ ∫ U, (t ^ 2 * L ^ 2 / 4) * Real.exp (t * F₀ U) ∂μ :=
            integral_mono hgam_int hrhs_int hgam_le
        _ = (t ^ 2 * L ^ 2 / 4) * Z t := integral_const_mul _ _
    rw [hent] at hlsi
    calc t * Z' t - Z t * Real.log (Z t)
        ≤ (2 / ρ) * ∫ U, boxGamma N Λ g U ∂μ := hlsi
      _ ≤ (2 / ρ) * ((t ^ 2 * L ^ 2 / 4) * Z t) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (t ^ 2 * L ^ 2 / (2 * ρ)) * Z t := by field_simp; ring
  -- Define `ψ(t) = (log Z(t)) / t - (L² / (2 ρ)) * t` on `[0, lam]` with `ψ(0) = 0`.
  let H : ℝ → ℝ := fun t => if t = 0 then 0 else Real.log (Z t) / t
  let ψ : ℝ → ℝ := fun t => H t - (L ^ 2 / (2 * ρ)) * t
  have hlogZ_deriv0 : HasDerivAt (fun t => Real.log (Z t)) 0 0 := by
    have h := (hZ_deriv 0).log (hZ_pos 0).ne'
    simpa [hZ'_zero, hZ_zero] using h
  have hH_cont0 : ContinuousAt H 0 := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hlogZ_deriv0
    have hslope' : Tendsto (fun t : ℝ => Real.log (Z t) / t) (𝓝[≠] 0) (𝓝 0) := by
      refine hslope.congr fun t => ?_
      simp [hZ_zero, Real.log_one, div_eq_inv_mul]
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope' ε hε
    refine ⟨δ, hδ, fun t ht => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0; simpa [H] using hε
    · simpa [H, ht0] using hball ht0 ht
  have hH_deriv_pos : ∀ t : ℝ, 0 < t →
      HasDerivAt H ((t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2) t := by
    intro t ht
    have hlog_d : HasDerivAt (fun s => Real.log (Z s)) (Z' t / Z t) t :=
      (hZ_deriv t).log (hZ_pos t).ne'
    have hdiv_d : HasDerivAt (fun s => Real.log (Z s) / s)
        (((Z' t / Z t) * t - Real.log (Z t) * 1) / t ^ 2) t :=
      hlog_d.div (hasDerivAt_id t) ht.ne'
    have hdiv_d' : HasDerivAt (fun s => Real.log (Z s) / s)
        ((t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2) t := by
      convert hdiv_d using 1; ring
    have hev : H =ᶠ[𝓝 t] fun s => Real.log (Z s) / s :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) => ite_eq_right hs.ne'
    exact hdiv_d'.congr_of_eventuallyEq hev
  have hψ_contOn : ContinuousOn ψ (Set.Icc 0 lam) := by
    intro t ht
    have hHt : ContinuousAt H t := by
      by_cases ht0 : t = 0
      · subst ht0; exact hH_cont0
      · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        exact (hH_deriv_pos t hpos).continuousAt
    exact (hHt.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hψ_deriv : ∀ t ∈ interior (Set.Icc 0 lam),
      HasDerivWithinAt ψ
        ((t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2 - L ^ 2 / (2 * ρ))
        (interior (Set.Icc 0 lam)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hd1 := hH_deriv_pos t ht.1
    have hd2 : HasDerivAt (fun s => (L ^ 2 / (2 * ρ)) * s) (L ^ 2 / (2 * ρ)) t := by
      simpa using (hasDerivAt_id t).const_mul (L ^ 2 / (2 * ρ))
    exact (hd1.sub hd2).hasDerivWithinAt
  have hψ_nonpos : ∀ t ∈ interior (Set.Icc 0 lam),
      (t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2 - L ^ 2 / (2 * ρ) ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := ht.1
    have hZt_pos : 0 < Z t := hZ_pos t
    have hineq := hLSI_ineq t
    have hden_pos : 0 < t ^ 2 * Z t := mul_pos (sq_pos_of_pos ht_pos) hZt_pos
    have hdiv := (div_le_iff₀ hden_pos).mpr (by
      calc t * Z' t - Z t * Real.log (Z t)
          ≤ (t ^ 2 * L ^ 2 / (2 * ρ)) * Z t := hineq
        _ = (L ^ 2 / (2 * ρ)) * (t ^ 2 * Z t) := by ring)
    have hrew : (t * (Z' t / Z t) - Real.log (Z t)) / t ^ 2 =
        (t * Z' t - Z t * Real.log (Z t)) / (t ^ 2 * Z t) := by
      have hZne : Z t ≠ 0 := hZt_pos.ne'
      have htne : t ≠ 0 := ht_pos.ne'
      field_simp
    rw [hrew]
    linarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 lam)
    hψ_contOn hψ_deriv hψ_nonpos
  have hle0 : ψ lam ≤ ψ 0 :=
    hanti ⟨le_rfl, hlam.le⟩ ⟨hlam.le, le_rfl⟩ hlam.le
  have hψ0 : ψ 0 = 0 := by simp [ψ, H]
  have hψlam : ψ lam = Real.log (Z lam) / lam - (L ^ 2 / (2 * ρ)) * lam := by
    simp [ψ, H, hlam.ne']
  rw [hψ0, hψlam] at hle0
  have hlog_le : Real.log (Z lam) ≤ lam ^ 2 * L ^ 2 / (2 * ρ) := by
    have h1 : Real.log (Z lam) / lam ≤ (L ^ 2 / (2 * ρ)) * lam := by linarith
    have h2 := (div_le_iff₀ hlam).mp h1
    linarith [show (L ^ 2 / (2 * ρ)) * lam * lam = lam ^ 2 * L ^ 2 / (2 * ρ) by ring]
  calc Z lam = Real.exp (Real.log (Z lam)) := (Real.exp_log (hZ_pos lam)).symm
    _ ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ)) := Real.exp_le_exp.mpr hlog_le

/-- **Herbst's sub-Gaussian concentration inequality** for all `lam : ℝ`. -/
theorem herbst_subgaussian {N : ℕ} {Λ : SymmetricBox}
    (μ : Measure (FiniteBoxConfig N Λ)) [IsProbabilityMeasure μ]
    {ρ L : ℝ} (hρ : 0 < ρ) (_hL : 0 ≤ L) (hLSI : SatisfiesBoxLSI N Λ μ ρ)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : IsBoxC1 N Λ F)
    (hLip : ∀ U, boxGamma N Λ F U ≤ L ^ 2) (lam : ℝ) :
    ∫ U, Real.exp (lam * (F U - ∫ V, F V ∂μ)) ∂μ ≤ Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ)) := by
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · -- Apply the positive case to `-F` and `-lam > 0`.
    have hneg_comp := isBoxC1_comp_contDiff hF contDiff_neg
    have hneg_Lip : ∀ U, boxGamma N Λ (fun V => -F V) U ≤ L ^ 2 := by
      intro U
      have hder : deriv (fun x : ℝ => -x) (F U) = -1 := by simp
      rw [hneg_comp.2.2 U, hder]
      simp [hLip U]
    have h := herbst_subgaussian_pos μ hρ hLSI hneg_comp.1 hneg_Lip (neg_pos.mpr hneg)
    have hmean_neg : ∫ V, -F V ∂μ = -∫ V, F V ∂μ := integral_neg F
    have hfun : (fun U => Real.exp (lam * (F U - ∫ V, F V ∂μ))) =
        fun U => Real.exp ((-lam) * (-F U - ∫ V, -F V ∂μ)) := by
      funext U
      rw [hmean_neg]
      congr 1; ring
    rw [hfun]
    simpa [neg_sq] using h
  · simp [integral_const]
  · exact herbst_subgaussian_pos μ hρ hLSI hF hLip hpos

/-! ## 6. Canonical Gap Statement and Proof (`YM-W517`) -/

/-- **Gap YM-W517**:
    1. Exact `SU(N)` Haar Poincaré inequality on degree-`≤ k` matrix polynomials `PolyDegLe N k`
       with Lichnerowicz constant `λ_Lich(N) = N(N² - 1) / (4(N² - 2))` (sharp `3/4 = C_F(2)` for
       `SU(2)`), together with the exact fundamental Casimir eigenfunction
       `laplacianSUN (Re U_{00}) = -C_F(N) Re U_{00}`.
    2. Zero-loss Efron–Stein product tensorization of the Haar Poincaré inequality to
       `FiniteBoxConfig N Λ` under `Measure.pi (fun _ => sunHaarMeasure N)`.
    3. Herbst's sub-Gaussian concentration inequality
       `∫ exp(λ (F - E F)) dμ ≤ exp(λ² L² / (2 ρ))` from `SatisfiesBoxLSI N Λ μ ρ`. -/
def Stmt_SUNHaarPoincareAndTensorization : Prop :=
  (∀ (N : ℕ) (hN : 2 ≤ N),
    (∀ (k : ℕ) (f : PolyDegLe N k),
      sunHaarVar N (evalPoly f) ≤
        (4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))) *
          ∫ U : SUN N, gammaSUN N (evalPoly f) U ∂(SUNHaar.sunHaarMeasure N)) ∧
    (∀ U : SUN N,
      laplacianSUN N (fun M => (M ⟨0, by omega⟩ ⟨0, by omega⟩).re) U =
        -(LoopEquations.quadraticCasimir N) * (U.1 ⟨0, by omega⟩ ⟨0, by omega⟩).re)) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (k : ℕ) (F : BoxPolyDegLe N Λ k),
    boxHaarVar N Λ (evalBoxPoly F) ≤
      (4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))) *
        ∫ U : FiniteBoxConfig N Λ,
          boxGamma N Λ (evalBoxPoly F) U
          ∂(MeasureTheory.Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) ∧
  (∀ (N : ℕ) (Λ : SymmetricBox) (μ : MeasureTheory.Measure (FiniteBoxConfig N Λ))
      [MeasureTheory.IsProbabilityMeasure μ] (ρ L : ℝ),
      0 < ρ → 0 ≤ L → SatisfiesBoxLSI N Λ μ ρ →
      ∀ (F : FiniteBoxConfig N Λ → ℝ), IsBoxC1 N Λ F →
        (∀ U, boxGamma N Λ F U ≤ L ^ 2) →
        ∀ lam : ℝ,
          ∫ U, Real.exp (lam * (F U - ∫ V, F V ∂μ)) ∂μ ≤
            Real.exp (lam ^ 2 * L ^ 2 / (2 * ρ)))

theorem sun_haar_poincare_and_tensorization : Stmt_SUNHaarPoincareAndTensorization :=
  ⟨fun N hN =>
      ⟨fun k f => sunHaar_poincare_poly hN k f,
       fun U => laplacianSUN_re_entry (by omega) ⟨0, by omega⟩ ⟨0, by omega⟩ U⟩,
    fun N hN Λ k F => boxHaar_poincare_poly hN Λ k F,
    fun _N _Λ μ _ ρ L hρ hL hLSI F hF hLip lam =>
      herbst_subgaussian μ hρ hL hLSI hF hLip lam⟩

end YangMillsMassGap.Research.SUNHaarPoincareTensor
