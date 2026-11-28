import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.LatticeSchwingerDyson
import YangMillsMassGap.Research.MultiLinkLoopEq
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.WilsonHessianBakryEmery
import YangMillsMassGap.Research.SUNHaarPoincareTensor
import YangMillsMassGap.Research.HelfferSjostrandDecay
import YangMillsMassGap.Research.ZegarlinskiDobrushinLSI
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Unconditional 4D Helffer–Sjöstrand Decay, Polynomial Core Density & Piecewise BBD LSI (`YM-W806`)

Completely discharges the `C³` Poisson regularity hypothesis (`hPoisson`) of `YM-W601`
(`HelfferSjostrandDecay`) and the `CRIT-2` Pillar 1 Poincaré regularity hypothesis of `YM-W630`
(`ZegarlinskiDobrushinLSI`), and fixes the `Continuous α_dot` vs piecewise-constant two-regime BBD
interface mismatch, with zero elliptic/parabolic PDE assumptions:

1. **Ambient & Intrinsic Multi-Link Polynomial Calculus + Intrinsic Gibbs IBP**:
   Formal multi-link left-invariant derivation `prodPolyLeftDeriv` and Casimir Laplacian
   `prodPolyLaplacian` preserve total degree `≤ d` and agree identically with `boxLeftDerivAmb` /
   `boxLaplacianAmb`; explicit polynomial representations `wilsonActionPoly` and
   `wilsonSchrodingerPotPoly` match `wilsonActionBox` and the ground-state potential
   `V_W = (1/4) Γ(S_W) - (1/2) Δ S_W`; single-link Gibbs integration by parts lifts to all
   intrinsic `SUNHaarPoincareTensor.IsBoxC1` observables.
2. **Exact Finite-Dimensional Inversion of `λ I - Δ` on `BoxPolyHaarL2 N Λ d`**:
   Uses `LinearMap.injective_iff_surjective` on the finite-dimensional Haar `L²` space of degree-`≤ d`
   polynomial functions (definite via `Measure.pi.isOpenPosMeasure`), yielding exact polynomial
   solutions to `(λ I - Δ) q = g` with `‖q‖_{μ₀} ≤ λ⁻¹ ‖g‖_{μ₀}`.
3. **Schrödinger–Neumann Polynomial Core Density of `Range(-L_{Λ,β}|_𝒫)` for ALL `β ≥ 0`**:
   Ground-state conjugation `-L_{Λ,β}(e^{S_W/2} w) = e^{S_W/2}(-Δ w + V_W w)`, finite telescoping
   Neumann series at `λ₀ = M_V + 1`, Stone–Weierstrass uniform polynomial approximation, `C²` Taylor
   approximation of `e^{S_W/2}` via `Complex.exp_bound'`, and approximate Neumann shift `λ₀ → 0`
   via `ZegarlinskiDobrushinLSI.wilson_poincare_holley_stroock_poly` prove that
   `Range((-L_{Λ,β})|_𝒫)` is `L²(μ_{Λ,β})`-dense in `{f ∈ C(M_Λ) : E_{Λ,β}[f] = 0}` for all `β ≥ 0`.
   An immediate corollary is the **unconditional volume-uniform 4D Wilson Poincaré spectral gap**
   on `0 ≤ β < N² / 48` for all intrinsic `SUNHaarPoincareTensor.IsBoxC1` observables.
4. **Exact Non-Abelian Weighted Weitzenböck Identity & 1-Form Witten–Galerkin**:
   Proves the exact link-weighted Weitzenböck identity on 1-forms over `SU(N)^{|E_Λ|}` using the
   exact Killing form `BakryEmerySUN.killingForm_gellMann`, establishes weighted coercivity of the
   unprojected Hodge–Witten form `𝒬₀(W_α ψ, ψ) ≥ κ_α ‖e^{α x₀} ψ‖²` via
   `HelfferSjostrandDecay.abs_weighted_wilsonHessian_le`, solves the finite-dimensional 1-form
   Galerkin equation on `BoxOneFormPolyL2 N Λ β d₀` at a single degree `d₀`, and eliminates the
   residual by `ε`-approximation to obtain **unconditional volume-uniform weighted Helffer–Sjöstrand
   exponential covariance decay** and **unconditional OS two-point exponential decay**
   (`Defs.wilsonOSConnectedTwoPoint`) for all intrinsic `SUNHaarPoincareTensor.IsBoxC1` observables.
5. **Piecewise-Continuous BBD Multiscale Polchinski LSI & Concrete Plaquette Witness**:
   Generalizes BBD Grönwall and Polchinski LSI to finite breakpoint sets `S : Finset ℝ`, plugs
   `twoRegimeCurvature T κ_UV κ_IR` directly into the main theorem to recover the closed-form
   two-regime bound end-to-end, and certifies non-vacuity via an explicit spatial plaquette witness.
-/

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology YangMillsMassGap

namespace YangMillsMassGap.Research.UnconditionalHelfferSjostrand4D

open ChatterjeeRecursion BakryEmerySUN MultiLinkLoopEq WilsonHessianBakryEmery
open SUNHaarPoincareTensor HelfferSjostrandDecay ZegarlinskiDobrushinLSI

/-! ## 1. Ambient Polynomial Calculus, Wilson Potential Polynomial & Intrinsic Gibbs IBP -/

/-- Ambient evaluation of `P : MvPolynomial (ι × MatCoord N) ℝ` on `BoxMatSpace ι N`. -/
def evalProdMvPolyAmb {N : ℕ} {ι : Type*} (P : MvPolynomial (ι × MatCoord N) ℝ)
    (V : BoxMatSpace ι N) : ℝ :=
  MvPolynomial.eval (fun p : ι × MatCoord N => matCoordVal (V p.1) p.2) P

@[simp] lemma evalProdMvPolyAmb_boxMatrixVal {N : ℕ} {Λ : SymmetricBox}
    (P : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) (U : FiniteBoxConfig N Λ) :
    evalProdMvPolyAmb P (boxMatrixVal U) = evalProdMvPoly P U := rfl

lemma evalProdMvPolyAmb_C {N : ℕ} {ι : Type*} (c : ℝ) (V : BoxMatSpace ι N) :
    evalProdMvPolyAmb (MvPolynomial.C c : MvPolynomial (ι × MatCoord N) ℝ) V = c := by
  simp [evalProdMvPolyAmb]

lemma evalProdMvPolyAmb_add {N : ℕ} {ι : Type*} (P Q : MvPolynomial (ι × MatCoord N) ℝ)
    (V : BoxMatSpace ι N) :
    evalProdMvPolyAmb (P + Q) V = evalProdMvPolyAmb P V + evalProdMvPolyAmb Q V := by
  simp [evalProdMvPolyAmb]

lemma evalProdMvPolyAmb_sub {N : ℕ} {ι : Type*} (P Q : MvPolynomial (ι × MatCoord N) ℝ)
    (V : BoxMatSpace ι N) :
    evalProdMvPolyAmb (P - Q) V = evalProdMvPolyAmb P V - evalProdMvPolyAmb Q V := by
  simp [evalProdMvPolyAmb]

lemma evalProdMvPolyAmb_neg {N : ℕ} {ι : Type*} (P : MvPolynomial (ι × MatCoord N) ℝ)
    (V : BoxMatSpace ι N) :
    evalProdMvPolyAmb (-P) V = -evalProdMvPolyAmb P V := by
  simp [evalProdMvPolyAmb]

lemma evalProdMvPolyAmb_mul {N : ℕ} {ι : Type*} (P Q : MvPolynomial (ι × MatCoord N) ℝ)
    (V : BoxMatSpace ι N) :
    evalProdMvPolyAmb (P * Q) V = evalProdMvPolyAmb P V * evalProdMvPolyAmb Q V := by
  simp [evalProdMvPolyAmb]

lemma evalProdMvPolyAmb_smul {N : ℕ} {ι : Type*} (c : ℝ) (P : MvPolynomial (ι × MatCoord N) ℝ)
    (V : BoxMatSpace ι N) :
    evalProdMvPolyAmb (c • P) V = c * evalProdMvPolyAmb P V := by
  simp [evalProdMvPolyAmb, smul_eq_mul]

lemma evalProdMvPolyAmb_sum {N : ℕ} {ι κ : Type*} (s : Finset κ)
    (P : κ → MvPolynomial (ι × MatCoord N) ℝ) (V : BoxMatSpace ι N) :
    evalProdMvPolyAmb (∑ k ∈ s, P k) V = ∑ k ∈ s, evalProdMvPolyAmb (P k) V := by
  simp [evalProdMvPolyAmb]

lemma evalProdMvPolyAmb_rename {N : ℕ} {ι : Type*} (i : ι)
    (q : MvPolynomial (MatCoord N) ℝ) (V : BoxMatSpace ι N) :
    evalProdMvPolyAmb (MvPolynomial.rename (fun w => (i, w)) q) V = evalMvPoly q (V i) := by
  unfold evalProdMvPolyAmb evalMvPoly
  rw [MvPolynomial.eval_rename]
  rfl

/-- Every multi-link matrix polynomial defines a `C^n` ambient function on `BoxMatSpace ι N`. -/
lemma contDiff_evalProdMvPolyAmb {N : ℕ} {ι : Type*} [Fintype ι] (n : WithTop ℕ∞)
    (P : MvPolynomial (ι × MatCoord N) ℝ) :
    ContDiff ℝ n (evalProdMvPolyAmb P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have h : evalProdMvPolyAmb (MvPolynomial.C c : MvPolynomial (ι × MatCoord N) ℝ) = fun _ => c :=
        funext fun V => evalProdMvPolyAmb_C c V
      rw [h]
      exact contDiff_const
  | add P Q hP hQ =>
      have h : evalProdMvPolyAmb (P + Q) = fun V => evalProdMvPolyAmb P V + evalProdMvPolyAmb Q V :=
        funext fun V => evalProdMvPolyAmb_add P Q V
      rw [h]
      exact hP.add hQ
  | mul_X P p hP =>
      have h : evalProdMvPolyAmb (P * MvPolynomial.X p) =
          fun V => evalProdMvPolyAmb P V * matCoordCLM N p.2 (V p.1) := by
        funext V
        simp only [evalProdMvPolyAmb, map_mul, MvPolynomial.eval_X, matCoordCLM_apply]
      rw [h]
      exact hP.mul ((matCoordCLM N p.2).contDiff.comp (contDiff_apply ℝ _ p.1))

lemma isBoxC3_evalProdMvPoly {N : ℕ} {Λ : SymmetricBox}
    (P : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) :
    IsBoxC3 N Λ (evalProdMvPoly P) :=
  ⟨evalProdMvPolyAmb P, contDiff_evalProdMvPolyAmb 3 P, fun _ => rfl⟩

lemma isBoxC1_evalProdMvPoly {N : ℕ} {Λ : SymmetricBox}
    (P : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) :
    SUNHaarPoincareTensor.IsBoxC1 N Λ (evalProdMvPoly P) :=
  isBoxC1_of_amb (contDiff_evalProdMvPolyAmb 1 P) (fun _ => rfl)

/-- Formal algebraic Gell-Mann derivation `D_{i, a}` on multi-link polynomials. -/
def prodPolyLeftDeriv {N : ℕ} {ι : Type*} [DecidableEq ι]
    (i : ι) (a : GellMannIndex N) (P : MvPolynomial (ι × MatCoord N) ℝ) :
    MvPolynomial (ι × MatCoord N) ℝ :=
  ∑ v : MatCoord N,
    MvPolynomial.pderiv (i, v) P *
      MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a v)

/-- Formal algebraic multi-link Casimir Laplacian `Δ = ∑_{i, a} D_{i, a}²` on polynomials. -/
def prodPolyLaplacian {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (ι × MatCoord N) ℝ) :
    MvPolynomial (ι × MatCoord N) ℝ :=
  ∑ i : ι, ∑ a : GellMannIndex N, prodPolyLeftDeriv i a (prodPolyLeftDeriv i a P)

lemma totalDegree_prodPolyLeftDeriv_le {N : ℕ} {ι : Type*} [DecidableEq ι]
    (i : ι) (a : GellMannIndex N) (P : MvPolynomial (ι × MatCoord N) ℝ) :
    (prodPolyLeftDeriv i a P).totalDegree ≤ P.totalDegree := by
  unfold prodPolyLeftDeriv
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ => ?_)
  have hdeg1 : (MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a v)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_polyDerivCoeff_le_one N a v)
  exact totalDegree_pderiv_mul_le (i, v) P _ hdeg1

lemma totalDegree_prodPolyLaplacian_le {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (ι × MatCoord N) ℝ) :
    (prodPolyLaplacian P).totalDegree ≤ P.totalDegree := by
  unfold prodPolyLaplacian
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
  exact (totalDegree_prodPolyLeftDeriv_le i a _).trans (totalDegree_prodPolyLeftDeriv_le i a P)

lemma boxLeftDerivAmb_evalProdMvPolyAmb_X {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : GellMannIndex N) (p : ι × MatCoord N) (V : BoxMatSpace ι N) :
    boxLeftDerivAmb i a (evalProdMvPolyAmb (MvPolynomial.X p)) V =
      if p.1 = i then evalProdMvPolyAmb (MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a p.2)) V
      else 0 := by
  let L : BoxMatSpace ι N →L[ℝ] ℝ :=
    (matCoordCLM N p.2).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Fin N → Fin N → ℂ) p.1)
  have hX : evalProdMvPolyAmb (MvPolynomial.X p) = (L : BoxMatSpace ι N → ℝ) := by
    funext W
    simp [evalProdMvPolyAmb, L]
  rw [hX]
  unfold boxLeftDerivAmb boxLeftDerivMatAmb
  rw [L.fderiv]
  change matCoordCLM N p.2 (singleLinkLeftMulCLM i (gellMann N a) V p.1) = _
  rw [singleLinkLeftMulCLM_apply]
  by_cases hp : p.1 = i
  · simp only [hp, ↓reduceIte]
    rw [evalProdMvPolyAmb_rename, evalMvPoly_polyDerivCoeff]
    unfold leftDerivSUN leftDerivMat
    have hX1 : evalMvPoly (MvPolynomial.X p.2) = (matCoordCLM N p.2 : (Fin N → Fin N → ℂ) → ℝ) := by
      funext M; simp [evalMvPoly]
    rw [hX1, (matCoordCLM N p.2).fderiv]
  · simp only [hp, ↓reduceIte, map_zero]

/-- Exact ambient agreement between `prodPolyLeftDeriv` and `boxLeftDerivAmb`. -/
lemma evalProdMvPolyAmb_prodPolyLeftDeriv {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (a : GellMannIndex N) (P : MvPolynomial (ι × MatCoord N) ℝ) (V : BoxMatSpace ι N) :
    evalProdMvPolyAmb (prodPolyLeftDeriv i a P) V =
      boxLeftDerivAmb i a (evalProdMvPolyAmb P) V := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have h0 : prodPolyLeftDeriv i a (MvPolynomial.C c) = 0 := by
        unfold prodPolyLeftDeriv; simp
      have hC : evalProdMvPolyAmb (MvPolynomial.C c : MvPolynomial (ι × MatCoord N) ℝ) = fun _ => c :=
        funext fun W => evalProdMvPolyAmb_C c W
      rw [h0, hC]
      simp [evalProdMvPolyAmb, boxLeftDerivAmb, boxLeftDerivMatAmb]
  | add P Q hP hQ =>
      have hadd_poly : prodPolyLeftDeriv i a (P + Q) =
          prodPolyLeftDeriv i a P + prodPolyLeftDeriv i a Q := by
        unfold prodPolyLeftDeriv
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      have hadd_ev : evalProdMvPolyAmb (P + Q) = fun W => evalProdMvPolyAmb P W + evalProdMvPolyAmb Q W :=
        funext fun W => evalProdMvPolyAmb_add P Q W
      rw [hadd_poly, evalProdMvPolyAmb_add, hP, hQ, hadd_ev]
      exact (boxLeftDerivMatAmb_add i (gellMann N a) (contDiff_evalProdMvPolyAmb 1 P)
        (contDiff_evalProdMvPolyAmb 1 Q) V).symm
  | mul_X P p hP =>
      have hmul_poly : prodPolyLeftDeriv i a (P * MvPolynomial.X p) =
          prodPolyLeftDeriv i a P * MvPolynomial.X p +
            if p.1 = i then P * MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a p.2) else 0 := by
        unfold prodPolyLeftDeriv
        simp_rw [MvPolynomial.pderiv_mul, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
        · simp_rw [MvPolynomial.pderiv_X, Pi.single_apply]
          by_cases hp : p.1 = i
          · simp only [hp, ↓reduceIte]
            calc ∑ v : MatCoord N,
                  (P * (if p = (i, v) then (1 : MvPolynomial (ι × MatCoord N) ℝ) else 0)) *
                    MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a v)
                = ∑ v : MatCoord N,
                    if v = p.2 then P * MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a v)
                    else 0 := by
                  refine Finset.sum_congr rfl fun v _ => ?_
                  have hiff : p = (i, v) ↔ v = p.2 := by
                    rcases p with ⟨j, w⟩
                    simp only [Prod.mk.injEq] at hp ⊢
                    subst hp; simp [eq_comm]
                  by_cases hv : v = p.2
                  · rw [if_pos (hiff.mpr hv), if_pos hv, mul_one]
                  · rw [if_neg (mt hiff.mp hv), if_neg hv, mul_zero, zero_mul]
              _ = P * MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a p.2) := by simp
          · simp only [hp, ↓reduceIte]
            refine Finset.sum_eq_zero fun v _ => ?_
            have hne : p ≠ (i, v) := fun h => hp (congrArg Prod.fst h)
            simp [hne]
      have hmul_ev : evalProdMvPolyAmb (P * MvPolynomial.X p) =
          fun W => evalProdMvPolyAmb P W * evalProdMvPolyAmb (MvPolynomial.X p) W :=
        funext fun W => evalProdMvPolyAmb_mul P (MvPolynomial.X p) W
      rw [hmul_poly, evalProdMvPolyAmb_add, evalProdMvPolyAmb_mul, hP, hmul_ev]
      change boxLeftDerivAmb i a (evalProdMvPolyAmb P) V * evalProdMvPolyAmb (MvPolynomial.X p) V +
          evalProdMvPolyAmb (if p.1 = i then P * MvPolynomial.rename (fun w => (i, w)) (polyDerivCoeff N a p.2) else 0) V =
        boxLeftDerivMatAmb i (gellMann N a)
          (fun W => evalProdMvPolyAmb P W * evalProdMvPolyAmb (MvPolynomial.X p) W) V
      rw [boxLeftDerivMatAmb_mul i (gellMann N a)
        (contDiff_evalProdMvPolyAmb 1 P) (contDiff_evalProdMvPolyAmb 1 (MvPolynomial.X p)) V]
      change _ + _ = boxLeftDerivAmb i a (evalProdMvPolyAmb P) V * evalProdMvPolyAmb (MvPolynomial.X p) V +
        evalProdMvPolyAmb P V * boxLeftDerivAmb i a (evalProdMvPolyAmb (MvPolynomial.X p)) V
      rw [boxLeftDerivAmb_evalProdMvPolyAmb_X i a p V]
      by_cases hp : p.1 = i
      · simp [hp, evalProdMvPolyAmb_mul]
      · simp [hp, evalProdMvPolyAmb]

lemma evalProdMvPolyAmb_prodPolyLaplacian {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (ι × MatCoord N) ℝ) (V : BoxMatSpace ι N) :
    evalProdMvPolyAmb (prodPolyLaplacian P) V = boxLaplacianAmb (evalProdMvPolyAmb P) V := by
  unfold prodPolyLaplacian boxLaplacianAmb boxSingleLinkLapAmb
  rw [evalProdMvPolyAmb_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalProdMvPolyAmb_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [evalProdMvPolyAmb_prodPolyLeftDeriv]
  have hfun : evalProdMvPolyAmb (prodPolyLeftDeriv i a P) =
      boxLeftDerivAmb i a (evalProdMvPolyAmb P) :=
    funext fun W => evalProdMvPolyAmb_prodPolyLeftDeriv i a P W
  rw [hfun]

lemma boxDeriv_evalProdMvPoly {N : ℕ} {Λ : SymmetricBox}
    (l : Λ.boxLinks) (a : GellMannIndex N) (P : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ)
    (U : FiniteBoxConfig N Λ) :
    WilsonHessianBakryEmery.boxDeriv Λ l a (evalProdMvPoly P) U =
      evalProdMvPoly (prodPolyLeftDeriv l a P) U := by
  exact (boxDeriv_eq_amb (F := evalProdMvPoly P) l a (contDiff_evalProdMvPolyAmb 1 P) (fun _ => rfl) U).trans
    (evalProdMvPolyAmb_prodPolyLeftDeriv l a P (boxMatrixVal U)).symm

lemma boxLaplacian_evalProdMvPoly {N : ℕ} {Λ : SymmetricBox}
    (P : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) (U : FiniteBoxConfig N Λ) :
    boxLaplacian N Λ (evalProdMvPoly P) U = evalProdMvPoly (prodPolyLaplacian P) U := by
  exact (boxLaplacian_eq_amb (F := evalProdMvPoly P) (contDiff_evalProdMvPolyAmb 2 P) (fun _ => rfl) U).trans
    (evalProdMvPolyAmb_prodPolyLaplacian P (boxMatrixVal U)).symm

/-! ### Explicit Polynomial Representation of the 4D Wilson Action & Schrödinger Potential -/

/-- Complex matrix with real/imaginary entries in a commutative ring `R`. -/
abbrev MatPolyPair (R : Type*) (N : ℕ) := (Fin N → Fin N → R) × (Fin N → Fin N → R)

/-- Matrix product of two `MatPolyPair` objects. -/
def matPolyMul {R : Type*} [CommRing R] {N : ℕ}
    (A B : MatPolyPair R N) : MatPolyPair R N :=
  (fun i j => ∑ k : Fin N, (A.1 i k * B.1 k j - A.2 i k * B.2 k j),
   fun i j => ∑ k : Fin N, (A.1 i k * B.2 k j + A.2 i k * B.1 k j))

/-- Conjugate transpose of a `MatPolyPair` object. -/
def matPolyStar {R : Type*} [CommRing R] {N : ℕ}
    (A : MatPolyPair R N) : MatPolyPair R N :=
  (fun i j => A.1 j i, fun i j => -A.2 j i)

/-- Coordinate polynomial matrix for link `l : Link` on `SymmetricBox Λ`. -/
def extendBoxMatPoly (N : ℕ) (Λ : SymmetricBox) (l : Link) :
    MatPolyPair (MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) N :=
  if hl : l ∈ Λ.boxLinks then
    (fun i j => MvPolynomial.X (⟨l, hl⟩, (i, j, false)),
     fun i j => MvPolynomial.X (⟨l, hl⟩, (i, j, true)))
  else
    (fun i j => if i = j then 1 else 0, fun _ _ => 0)

lemma eval_matPolyMul {N : ℕ} {ι : Type*}
    (A B : MatPolyPair (MvPolynomial (ι × MatCoord N) ℝ) N)
    (MA MB : Fin N → Fin N → ℂ) (V : BoxMatSpace ι N)
    (hA : ∀ i j, evalProdMvPolyAmb (A.1 i j) V = (MA i j).re ∧ evalProdMvPolyAmb (A.2 i j) V = (MA i j).im)
    (hB : ∀ i j, evalProdMvPolyAmb (B.1 i j) V = (MB i j).re ∧ evalProdMvPolyAmb (B.2 i j) V = (MB i j).im) :
    ∀ i j,
      evalProdMvPolyAmb ((matPolyMul A B).1 i j) V = (matMulAmb MA MB i j).re ∧
      evalProdMvPolyAmb ((matPolyMul A B).2 i j) V = (matMulAmb MA MB i j).im := by
  intro i j
  constructor
  · simp only [matPolyMul, matMulAmb, evalProdMvPolyAmb_sum, evalProdMvPolyAmb_sub,
      evalProdMvPolyAmb_mul, Complex.re_sum, Complex.mul_re]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hA i k).1, (hA i k).2, (hB k j).1, (hB k j).2]
  · simp only [matPolyMul, matMulAmb, evalProdMvPolyAmb_sum, evalProdMvPolyAmb_add,
      evalProdMvPolyAmb_mul, Complex.im_sum, Complex.mul_im]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hA i k).1, (hA i k).2, (hB k j).1, (hB k j).2]

lemma eval_matPolyStar {N : ℕ} {ι : Type*}
    (A : MatPolyPair (MvPolynomial (ι × MatCoord N) ℝ) N)
    (MA : Fin N → Fin N → ℂ) (V : BoxMatSpace ι N)
    (hA : ∀ i j, evalProdMvPolyAmb (A.1 i j) V = (MA i j).re ∧ evalProdMvPolyAmb (A.2 i j) V = (MA i j).im) :
    ∀ i j,
      evalProdMvPolyAmb ((matPolyStar A).1 i j) V = (matStarAmb MA i j).re ∧
      evalProdMvPolyAmb ((matPolyStar A).2 i j) V = (matStarAmb MA i j).im := by
  intro i j
  constructor
  · simp only [matPolyStar, matStarAmb, Complex.star_def, Complex.conj_re]
    exact (hA j i).1
  · simp only [matPolyStar, matStarAmb, evalProdMvPolyAmb_neg, Complex.star_def, Complex.conj_im]
    rw [(hA j i).2]

lemma eval_extendBoxMatPoly {N : ℕ} (Λ : SymmetricBox) (l : Link) (V : BoxMatSpace Λ.boxLinks N) :
    ∀ i j,
      evalProdMvPolyAmb ((extendBoxMatPoly N Λ l).1 i j) V = (extendBoxMat V l i j).re ∧
      evalProdMvPolyAmb ((extendBoxMatPoly N Λ l).2 i j) V = (extendBoxMat V l i j).im := by
  intro i j
  unfold extendBoxMatPoly extendBoxMat
  by_cases hl : l ∈ Λ.boxLinks
  · simp only [hl, ↓reduceDIte, evalProdMvPolyAmb, MvPolynomial.eval_X, matCoordVal, and_self]
  · simp only [hl, ↓reduceDIte]
    constructor
    · by_cases hij : i = j
      · subst hij; simp [evalProdMvPolyAmb]
      · simp [hij, evalProdMvPolyAmb]
    · by_cases hij : i = j
      · subst hij; simp [evalProdMvPolyAmb]
      · simp [hij, evalProdMvPolyAmb]

/-- Explicit multi-link polynomial representing the 4D Wilson action `wilsonActionAmb β Λ`. -/
def wilsonActionPoly (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    MvPolynomial (Λ.boxLinks × MatCoord N) ℝ :=
  MvPolynomial.C β * ∑ p ∈ Λ.boxPlaquettes,
    (1 - MvPolynomial.C ((1 : ℝ) / (N : ℝ)) *
      ∑ i : Fin N,
        (matPolyMul
          (matPolyMul
            (matPolyMul (extendBoxMatPoly N Λ ⟨p.site, p.dir1⟩)
              (extendBoxMatPoly N Λ ⟨shiftSite p.site p.dir1, p.dir2⟩))
            (matPolyStar (extendBoxMatPoly N Λ ⟨shiftSite p.site p.dir2, p.dir1⟩)))
          (matPolyStar (extendBoxMatPoly N Λ ⟨p.site, p.dir2⟩))).1 i i)

lemma evalProdMvPolyAmb_wilsonActionPoly (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (V : BoxMatSpace Λ.boxLinks N) :
    evalProdMvPolyAmb (wilsonActionPoly N β Λ) V = wilsonActionAmb β Λ V := by
  unfold wilsonActionPoly wilsonActionAmb
  rw [evalProdMvPolyAmb_mul, evalProdMvPolyAmb_C, evalProdMvPolyAmb_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [evalProdMvPolyAmb_sub, show evalProdMvPolyAmb (1 : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) V = 1 by
    simp [evalProdMvPolyAmb], evalProdMvPolyAmb_mul, evalProdMvPolyAmb_C, evalProdMvPolyAmb_sum,
    Complex.re_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := eval_extendBoxMatPoly (N := N) Λ ⟨p.site, p.dir1⟩ V
  have h2 := eval_extendBoxMatPoly (N := N) Λ ⟨shiftSite p.site p.dir1, p.dir2⟩ V
  have h3 := eval_matPolyStar _ _ V (eval_extendBoxMatPoly (N := N) Λ ⟨shiftSite p.site p.dir2, p.dir1⟩ V)
  have h4 := eval_matPolyStar _ _ V (eval_extendBoxMatPoly (N := N) Λ ⟨p.site, p.dir2⟩ V)
  exact (eval_matPolyMul _ _ _ _ V
    (eval_matPolyMul _ _ _ _ V (eval_matPolyMul _ _ _ _ V h1 h2) h3) h4 i i).1

lemma evalProdMvPoly_wilsonActionPoly (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) :
    evalProdMvPoly (wilsonActionPoly N β Λ) U = wilsonActionBox β Λ U := by
  rw [← evalProdMvPolyAmb_boxMatrixVal, evalProdMvPolyAmb_wilsonActionPoly,
    wilsonActionAmb_boxMatrixVal]
  rfl

/-- Explicit polynomial representing the ground-state Schrödinger potential
    `V_W = (1/4) Γ(S_W, S_W) - (1/2) Δ S_W`. -/
def wilsonSchrodingerPotPoly (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    MvPolynomial (Λ.boxLinks × MatCoord N) ℝ :=
  let S := wilsonActionPoly N β Λ
  MvPolynomial.C (1 / 4 : ℝ) *
    (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, (prodPolyLeftDeriv l a S) ^ 2) -
  MvPolynomial.C (1 / 2 : ℝ) * prodPolyLaplacian S

lemma evalProdMvPolyAmb_wilsonSchrodingerPotPoly (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (V : BoxMatSpace Λ.boxLinks N) :
    evalProdMvPolyAmb (wilsonSchrodingerPotPoly N β Λ) V =
      (1 / 4 : ℝ) * boxGammaAmb (wilsonActionAmb β Λ) V -
      (1 / 2 : ℝ) * boxLaplacianAmb (wilsonActionAmb β Λ) V := by
  have hSeq : evalProdMvPolyAmb (wilsonActionPoly N β Λ) = wilsonActionAmb β Λ :=
    funext fun W => evalProdMvPolyAmb_wilsonActionPoly N β Λ W
  unfold wilsonSchrodingerPotPoly
  rw [evalProdMvPolyAmb_sub, evalProdMvPolyAmb_mul, evalProdMvPolyAmb_C,
    evalProdMvPolyAmb_mul, evalProdMvPolyAmb_C, evalProdMvPolyAmb_prodPolyLaplacian, hSeq,
    evalProdMvPolyAmb_sum]
  congr 2
  unfold boxGammaAmb boxGammaBilinAmb
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [evalProdMvPolyAmb_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sq, evalProdMvPolyAmb_mul, evalProdMvPolyAmb_prodPolyLeftDeriv, hSeq]

/-! ### Intrinsic Gibbs Integration by Parts for `SUNHaarPoincareTensor.IsBoxC1` -/

/-- Intrinsic single-link Gibbs integration by parts requiring only `SUNHaarPoincareTensor.IsBoxC1`. -/
theorem integral_boxWilsonWeight_mul_boxDeriv_mul_intrinsic {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (l : Λ.boxLinks) (a : GellMannIndex N)
    {G H : FiniteBoxConfig N Λ → ℝ}
    (hG : SUNHaarPoincareTensor.IsBoxC1 N Λ G) (hH : SUNHaarPoincareTensor.IsBoxC1 N Λ H) :
    ∫ U : FiniteBoxConfig N Λ,
      boxWilsonWeight β Λ U * (WilsonHessianBakryEmery.boxDeriv Λ l a G U * H U)
      ∂(boxHaarMeasure N Λ) =
    -∫ U : FiniteBoxConfig N Λ,
      boxWilsonWeight β Λ U *
        (G U * (WilsonHessianBakryEmery.boxDeriv Λ l a H U -
          WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U * H U))
      ∂(boxHaarMeasure N Λ) := by
  have hS1 : ContDiff ℝ 1 (wilsonActionAmb (N := N) β Λ) := contDiff_wilsonActionAmb β Λ 1
  have hSext : ∀ U : FiniteBoxConfig N Λ,
      wilsonActionBox β Λ U = wilsonActionAmb β Λ (boxMatrixVal U) := fun U =>
    (wilsonActionAmb_boxMatrixVal β Λ U).symm
  let Φ : FiniteBoxConfig N Λ → ℂ := fun U =>
    ((boxWilsonWeight β Λ U * (G U * H U) : ℝ) : ℂ)
  let DΦ_real : FiniteBoxConfig N Λ → ℝ := fun U =>
    boxWilsonWeight β Λ U * (WilsonHessianBakryEmery.boxDeriv Λ l a G U * H U) +
    boxWilsonWeight β Λ U *
      (G U * (WilsonHessianBakryEmery.boxDeriv Λ l a H U -
        WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U * H U))
  let DΦ : FiniteBoxConfig N Λ → ℂ := fun U => (DΦ_real U : ℂ)
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) := continuous_boxWilsonWeight β Λ
  have hG_cont : Continuous G := hG.1
  have hH_cont : Continuous H := hH.1
  have hDG_cont : Continuous (WilsonHessianBakryEmery.boxDeriv Λ l a G) := (hG.2 l a).1
  have hDH_cont : Continuous (WilsonHessianBakryEmery.boxDeriv Λ l a H) := (hH.2 l a).1
  have hDS_cont : Continuous (WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ)) :=
    continuous_of_amb (contDiff_boxLeftDerivAmb l a hS1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxDeriv_eq_amb l a hS1 hSext U)
  have hΦ_cont : Continuous Φ :=
    Complex.continuous_ofReal.comp (hw_cont.mul (hG_cont.mul hH_cont))
  have hDΦ_real_cont : Continuous DΦ_real :=
    (hw_cont.mul (hDG_cont.mul hH_cont)).add
      (hw_cont.mul (hG_cont.mul (hDH_cont.sub (hDS_cont.mul hH_cont))))
  have hDΦ_cont : Continuous DΦ := Complex.continuous_ofReal.comp hDΦ_real_cont
  have hzero : ∫ U : FiniteBoxConfig N Λ, DΦ U ∂(boxHaarMeasure N Λ) = 0 := by
    refine box_haar_integration_by_parts l (gellMann N a) (gellMann_isInsuN N a) Φ DΦ
      hΦ_cont hDΦ_cont fun U => ?_
    have hdG : HasDerivAt
        (fun t : ℝ => G (perturbLink U l
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (WilsonHessianBakryEmery.boxDeriv Λ l a G U) 0 := (hG.2 l a).2 U
    have hdH : HasDerivAt
        (fun t : ℝ => H (perturbLink U l
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (WilsonHessianBakryEmery.boxDeriv Λ l a H U) 0 := (hH.2 l a).2 U
    have hdS : HasDerivAt
        (fun t : ℝ => wilsonActionBox β Λ (perturbLink U l
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U) 0 := by
      rw [boxDeriv_eq_amb l a hS1 hSext U]
      exact hasDerivAt_perturbLink_of_amb l a hS1 hSext U
    have hdW : HasDerivAt
        (fun t : ℝ => boxWilsonWeight β Λ (perturbLink U l
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (-(WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U) * boxWilsonWeight β Λ U) 0 := by
      have h := hdS.fun_neg.exp
      have hval : Real.exp (-wilsonActionBox β Λ
          (perturbLink U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0))) *
          -(WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U) =
          -(WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U) * boxWilsonWeight β Λ U := by
        simp only [MultiLinkLoopEq.expSU_zero, perturbLink_one, boxWilsonWeight, wilsonActionBox]
        ring
      rw [hval] at h
      exact h
    have hdR := hdW.fun_mul (hdG.fun_mul hdH)
    have hRval :
        -(WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U) * boxWilsonWeight β Λ U *
          (G (perturbLink U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
           H (perturbLink U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0))) +
        boxWilsonWeight β Λ (perturbLink U l
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
          (WilsonHessianBakryEmery.boxDeriv Λ l a G U *
             H (perturbLink U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) +
           G (perturbLink U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
             WilsonHessianBakryEmery.boxDeriv Λ l a H U) = DΦ_real U := by
      simp only [MultiLinkLoopEq.expSU_zero, perturbLink_one, DΦ_real]
      ring
    rw [hRval] at hdR
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hdR
  have hint_DΦ : Integrable DΦ (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_of_continuous_finiteLinks (E := Λ.boxLinks) hDΦ_cont
  have hre : ∫ U : FiniteBoxConfig N Λ, DΦ_real U ∂(boxHaarMeasure N Λ) = 0 := by
    have h := integral_re hint_DΦ
    change ∫ U : FiniteBoxConfig N Λ, DΦ_real U ∂(boxHaarMeasure N Λ) =
      (∫ U : FiniteBoxConfig N Λ, DΦ U ∂(boxHaarMeasure N Λ)).re at h
    rw [h, hzero, Complex.zero_re]
  have hint1 : Integrable (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U * (WilsonHessianBakryEmery.boxDeriv Λ l a G U * H U))
      (boxHaarMeasure N Λ) :=
    integrable_of_continuous_prod (hw_cont.mul (hDG_cont.mul hH_cont))
  have hint2 : Integrable (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U *
        (G U * (WilsonHessianBakryEmery.boxDeriv Λ l a H U -
          WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U * H U)))
      (boxHaarMeasure N Λ) :=
    integrable_of_continuous_prod (hw_cont.mul (hG_cont.mul (hDH_cont.sub (hDS_cont.mul hH_cont))))
  change ∫ U : FiniteBoxConfig N Λ,
    (boxWilsonWeight β Λ U * (WilsonHessianBakryEmery.boxDeriv Λ l a G U * H U) +
     boxWilsonWeight β Λ U *
       (G U * (WilsonHessianBakryEmery.boxDeriv Λ l a H U -
         WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U * H U)))
    ∂(boxHaarMeasure N Λ) = 0 at hre
  rw [integral_add hint1 hint2] at hre
  linarith

/-- Normalized Gibbs IBP under `boxWilsonMeasure N β Λ` for intrinsic `IsBoxC1` observables. -/
theorem integral_boxWilsonMeasure_boxDeriv_mul {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (l : Λ.boxLinks) (a : GellMannIndex N)
    {G H : FiniteBoxConfig N Λ → ℝ}
    (hG : SUNHaarPoincareTensor.IsBoxC1 N Λ G) (hH : SUNHaarPoincareTensor.IsBoxC1 N Λ H) :
    ∫ U : FiniteBoxConfig N Λ,
      WilsonHessianBakryEmery.boxDeriv Λ l a G U * H U ∂(boxWilsonMeasure N β Λ) =
    ∫ U : FiniteBoxConfig N Λ,
      G U * (-WilsonHessianBakryEmery.boxDeriv Λ l a H U +
        WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U * H U)
      ∂(boxWilsonMeasure N β Λ) := by
  rw [integral_boxWilsonMeasure_eq, integral_boxWilsonMeasure_eq]
  have hibp := integral_boxWilsonWeight_mul_boxDeriv_mul_intrinsic β Λ l a hG hH
  have hneg :
      (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          (G U * (-WilsonHessianBakryEmery.boxDeriv Λ l a H U +
            WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U * H U))) =
      fun U => -(boxWilsonWeight β Λ U *
        (G U * (WilsonHessianBakryEmery.boxDeriv Λ l a H U -
          WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U * H U))) := by
    funext U; ring
  rw [hneg, integral_neg, hibp]

/-- Intrinsic Gibbs IBP for `boxGammaBilin` pairing an intrinsic `IsBoxC1` observable `G` with an
    ambient `C²` observable `H` (in particular any polynomial). -/
theorem integral_boxWilsonMeasure_boxGammaBilin_intrinsic {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {G H : FiniteBoxConfig N Λ → ℝ}
    (hG : SUNHaarPoincareTensor.IsBoxC1 N Λ G) (hH : HelfferSjostrandDecay.IsBoxC2 N Λ H) :
    ∫ U : FiniteBoxConfig N Λ, boxGammaBilin N Λ G H U ∂(boxWilsonMeasure N β Λ) =
    ∫ U : FiniteBoxConfig N Λ, G U * (-wilsonLangevinOp β Λ H U) ∂(boxWilsonMeasure N β Λ) := by
  rcases hH with ⟨H_amb, hH2, hExtH⟩
  have hH1 : ContDiff ℝ 1 H_amb := hH2.of_le (by norm_num)
  have hS1 : ContDiff ℝ 1 (wilsonActionAmb (N := N) β Λ) := contDiff_wilsonActionAmb β Λ 1
  have hSext : ∀ U : FiniteBoxConfig N Λ, wilsonActionBox β Λ U = wilsonActionAmb β Λ (boxMatrixVal U) :=
    fun U => (wilsonActionAmb_boxMatrixVal β Λ U).symm
  have hDHa_c1 : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
      SUNHaarPoincareTensor.IsBoxC1 N Λ (WilsonHessianBakryEmery.boxDeriv Λ l a H) := fun l a =>
    isBoxC1_of_amb (contDiff_boxLeftDerivAmb l a hH2 (by norm_num))
      (fun U => boxDeriv_eq_amb l a hH1 hExtH U)
  have hDS_cont : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
      Continuous (WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ)) := fun l a =>
    continuous_of_amb (contDiff_boxLeftDerivAmb l a hS1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxDeriv_eq_amb l a hS1 hSext U)
  have hlhs_int : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
      Integrable (fun U => WilsonHessianBakryEmery.boxDeriv Λ l a G U *
        WilsonHessianBakryEmery.boxDeriv Λ l a H U) (boxWilsonMeasure N β Λ) := fun l a =>
    integrable_of_continuous_prod ((hG.2 l a).1.mul (hDHa_c1 l a).1)
  have hrhs_int : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
      Integrable (fun U => G U *
        (-WilsonHessianBakryEmery.boxDeriv Λ l a (WilsonHessianBakryEmery.boxDeriv Λ l a H) U +
          WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U *
            WilsonHessianBakryEmery.boxDeriv Λ l a H U)) (boxWilsonMeasure N β Λ) := fun l a =>
    integrable_of_continuous_prod
      (hG.1.mul (((hDHa_c1 l a).2 l a).1.neg.add ((hDS_cont l a).mul (hDHa_c1 l a).1)))
  have hpt_rhs : (fun U => G U * (-wilsonLangevinOp β Λ H U)) =
      fun U => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        G U * (-WilsonHessianBakryEmery.boxDeriv Λ l a (WilsonHessianBakryEmery.boxDeriv Λ l a H) U +
          WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U *
            WilsonHessianBakryEmery.boxDeriv Λ l a H U) := by
    funext U
    unfold wilsonLangevinOp boxLaplacian boxGammaBilin
    rw [neg_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  unfold boxGammaBilin
  rw [hpt_rhs,
    integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hlhs_int l a,
    integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hrhs_int l a]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun a _ => hlhs_int l a,
    integral_finsetSum _ fun a _ => hrhs_int l a]
  exact Finset.sum_congr rfl fun a _ =>
    integral_boxWilsonMeasure_boxDeriv_mul β Λ l a hG (hDHa_c1 l a)

lemma integral_boxWilsonMeasure_wilsonLangevinOp_eq_zero {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {H : FiniteBoxConfig N Λ → ℝ} (hH : HelfferSjostrandDecay.IsBoxC2 N Λ H) :
    ∫ U : FiniteBoxConfig N Λ, wilsonLangevinOp β Λ H U ∂(boxWilsonMeasure N β Λ) = 0 := by
  have h1 : SUNHaarPoincareTensor.IsBoxC1 N Λ (fun _ => (1 : ℝ)) :=
    isBoxC1_of_amb contDiff_const (fun _ => rfl)
  have hibp := integral_boxWilsonMeasure_boxGammaBilin_intrinsic β Λ h1 hH
  have hzero : ∀ U, boxGammaBilin N Λ (fun _ => (1 : ℝ)) H U = 0 := fun U => by
    unfold boxGammaBilin
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun a _ => ?_
    have hd0 : WilsonHessianBakryEmery.boxDeriv Λ l a (fun _ => (1 : ℝ)) U = 0 := by
      unfold WilsonHessianBakryEmery.boxDeriv; simp
    rw [hd0, zero_mul]
  simp_rw [hzero, integral_zero, one_mul] at hibp
  rw [integral_neg] at hibp
  linarith

/-! ## 2. Exact Finite-Dimensional Inversion of `λ I - Δ` on `BoxPolyHaarL2 N Λ d` -/

/-- Evaluation of degree-`≤ d` box polynomials as real functions on `FiniteBoxConfig N Λ`. -/
def evalBoxPolyLin (N : ℕ) (Λ : SymmetricBox) (d : ℕ) :
    BoxPolyDegLe N Λ d →ₗ[ℝ] (FiniteBoxConfig N Λ → ℝ) where
  toFun F U := evalBoxPoly F U
  map_add' F G := by funext U; simp [evalBoxPoly, evalProdMvPoly]
  map_smul' c F := by funext U; simp [evalBoxPoly, evalProdMvPoly, smul_eq_mul]

/-- The finite-dimensional subspace of `FiniteBoxConfig N Λ → ℝ` spanned by degree-`≤ d`
    matrix polynomials. -/
def BoxPolyFunSpace (N : ℕ) (Λ : SymmetricBox) (d : ℕ) :
    Submodule ℝ (FiniteBoxConfig N Λ → ℝ) :=
  LinearMap.range (evalBoxPolyLin N Λ d)

set_option maxHeartbeats 1200000 in
/-- Dedicated wrapper carrying the unweighted product Haar `L²` inner product on
    `BoxPolyFunSpace N Λ d`. -/
structure BoxPolyHaarL2 (N : ℕ) (Λ : SymmetricBox) (d : ℕ) where
  toSub : ↥(BoxPolyFunSpace N Λ d)

namespace BoxPolyHaarL2

@[ext] lemma ext {N : ℕ} {Λ : SymmetricBox} {d : ℕ} {x y : BoxPolyHaarL2 N Λ d}
    (h : ∀ U : FiniteBoxConfig N Λ, x.toSub.1 U = y.toSub.1 U) : x = y := by
  cases x; cases y
  congr 1; apply Subtype.ext; funext U; exact h U

instance instZero (N : ℕ) (Λ : SymmetricBox) (d : ℕ) : Zero (BoxPolyHaarL2 N Λ d) := ⟨⟨0⟩⟩
instance instAdd (N : ℕ) (Λ : SymmetricBox) (d : ℕ) : Add (BoxPolyHaarL2 N Λ d) :=
  ⟨fun x y => ⟨x.toSub + y.toSub⟩⟩
instance instNeg (N : ℕ) (Λ : SymmetricBox) (d : ℕ) : Neg (BoxPolyHaarL2 N Λ d) :=
  ⟨fun x => ⟨-x.toSub⟩⟩
instance instSub (N : ℕ) (Λ : SymmetricBox) (d : ℕ) : Sub (BoxPolyHaarL2 N Λ d) :=
  ⟨fun x y => ⟨x.toSub - y.toSub⟩⟩

instance instAddCommGroup (N : ℕ) (Λ : SymmetricBox) (d : ℕ) :
    AddCommGroup (BoxPolyHaarL2 N Λ d) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by cases x; cases y; cases z; exact congrArg BoxPolyHaarL2.mk (add_assoc _ _ _)
  zero_add x := by cases x; exact congrArg BoxPolyHaarL2.mk (zero_add _)
  add_zero x := by cases x; exact congrArg BoxPolyHaarL2.mk (add_zero _)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg x y := by cases x; cases y; exact congrArg BoxPolyHaarL2.mk (sub_eq_add_neg _ _)
  neg_add_cancel x := by cases x; exact congrArg BoxPolyHaarL2.mk (neg_add_cancel _)
  add_comm x y := by cases x; cases y; exact congrArg BoxPolyHaarL2.mk (add_comm _ _)

instance instModule (N : ℕ) (Λ : SymmetricBox) (d : ℕ) : Module ℝ (BoxPolyHaarL2 N Λ d) where
  smul c x := ⟨c • x.toSub⟩
  one_smul x := by cases x; exact congrArg BoxPolyHaarL2.mk (one_smul ℝ _)
  mul_smul c e x := by cases x; exact congrArg BoxPolyHaarL2.mk (mul_smul c e _)
  smul_zero c := congrArg BoxPolyHaarL2.mk (smul_zero c)
  smul_add c x y := by cases x; cases y; exact congrArg BoxPolyHaarL2.mk (smul_add c _ _)
  add_smul c e x := by cases x; exact congrArg BoxPolyHaarL2.mk (add_smul c e _)
  zero_smul x := by cases x; exact congrArg BoxPolyHaarL2.mk (zero_smul ℝ _)

@[simp] lemma zero_val {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (U : FiniteBoxConfig N Λ) :
    (0 : BoxPolyHaarL2 N Λ d).toSub.1 U = 0 := rfl
@[simp] lemma add_val {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (x y : BoxPolyHaarL2 N Λ d)
    (U : FiniteBoxConfig N Λ) : (x + y).toSub.1 U = x.toSub.1 U + y.toSub.1 U := rfl
@[simp] lemma sub_val {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (x y : BoxPolyHaarL2 N Λ d)
    (U : FiniteBoxConfig N Λ) : (x - y).toSub.1 U = x.toSub.1 U - y.toSub.1 U := rfl
@[simp] lemma smul_val {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (c : ℝ) (x : BoxPolyHaarL2 N Λ d)
    (U : FiniteBoxConfig N Λ) : (c • x).toSub.1 U = c * x.toSub.1 U := rfl

def toSubEquiv (N : ℕ) (Λ : SymmetricBox) (d : ℕ) :
    BoxPolyHaarL2 N Λ d ≃ₗ[ℝ] ↥(BoxPolyFunSpace N Λ d) where
  toFun := BoxPolyHaarL2.toSub
  invFun := BoxPolyHaarL2.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional (N : ℕ) (Λ : SymmetricBox) (d : ℕ) :
    Module.Finite ℝ (BoxPolyHaarL2 N Λ d) :=
  haveI : Module.Finite ℝ (BoxPolyFunSpace N Λ d) :=
    LinearMap.finiteDimensional_range (evalBoxPolyLin N Λ d)
  Module.Finite.equiv (toSubEquiv N Λ d).symm

lemma exists_rep {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (x : BoxPolyHaarL2 N Λ d) :
    ∃ P : BoxPolyDegLe N Λ d, ∀ U : FiniteBoxConfig N Λ, x.toSub.1 U = evalBoxPoly P U := by
  obtain ⟨P, hP⟩ := x.toSub.2
  exact ⟨P, fun U => (congrFun hP U).symm⟩

def rep {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (x : BoxPolyHaarL2 N Λ d) : BoxPolyDegLe N Λ d :=
  (exists_rep x).choose

lemma rep_spec {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (x : BoxPolyHaarL2 N Λ d)
    (U : FiniteBoxConfig N Λ) :
    x.toSub.1 U = evalBoxPoly (rep x) U :=
  (exists_rep x).choose_spec U

lemma continuous_val {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (x : BoxPolyHaarL2 N Λ d) :
    Continuous x.toSub.1 := by
  have heq : x.toSub.1 = evalBoxPoly (rep x) := funext (rep_spec x)
  rw [heq]
  exact continuous_evalProdMvPoly (rep x).1

lemma isBoxC2_val {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (x : BoxPolyHaarL2 N Λ d) :
    HelfferSjostrandDecay.IsBoxC2 N Λ x.toSub.1 :=
  ⟨evalProdMvPolyAmb (rep x).1, contDiff_evalProdMvPolyAmb 2 (rep x).1, rep_spec x⟩

lemma isBoxC1_val {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (x : BoxPolyHaarL2 N Λ d) :
    SUNHaarPoincareTensor.IsBoxC1 N Λ x.toSub.1 :=
  isBoxC1_of_amb (contDiff_evalProdMvPolyAmb 1 (rep x).1) (rep_spec x)

instance instIsOpenPosMeasure_boxHaarMeasure (N : ℕ) (Λ : SymmetricBox) :
    Measure.IsOpenPosMeasure (boxHaarMeasure N Λ) := by
  unfold boxHaarMeasure
  infer_instance

@[instance_reducible]
def innerCore (N : ℕ) (Λ : SymmetricBox) (d : ℕ) :
    InnerProductSpace.Core ℝ (BoxPolyHaarL2 N Λ d) where
  inner x y := ∫ U : FiniteBoxConfig N Λ, x.toSub.1 U * y.toSub.1 U ∂(boxHaarMeasure N Λ)
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    exact integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]
    exact integral_nonneg fun U => mul_self_nonneg _
  add_left x y z := by
    have h1 := integrable_of_continuous_prod (μ := boxHaarMeasure N Λ)
      ((continuous_val x).mul (continuous_val z))
    have h2 := integrable_of_continuous_prod (μ := boxHaarMeasure N Λ)
      ((continuous_val y).mul (continuous_val z))
    have hpt : (fun U => (x + y).toSub.1 U * z.toSub.1 U) =
        fun U => x.toSub.1 U * z.toSub.1 U + y.toSub.1 U * z.toSub.1 U := by
      funext U; simp only [add_val]; ring
    rw [hpt]
    exact integral_add h1 h2
  smul_left x y r := by
    simp only [starRingEnd_apply, star_trivial]
    have hpt : (fun U => (r • x).toSub.1 U * y.toSub.1 U) =
        fun U => r * (x.toSub.1 U * y.toSub.1 U) := by
      funext U; simp only [smul_val]; ring
    rw [hpt, integral_const_mul]
  definite x hx := by
    ext U
    rw [zero_val]
    by_contra hne
    have hcont : Continuous (fun V : FiniteBoxConfig N Λ => x.toSub.1 V * x.toSub.1 V) :=
      (continuous_val x).mul (continuous_val x)
    have hint := integrable_of_continuous_prod (μ := boxHaarMeasure N Λ) hcont
    have hpos : 0 < ∫ V : FiniteBoxConfig N Λ, x.toSub.1 V * x.toSub.1 V ∂(boxHaarMeasure N Λ) :=
      MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hcont hint
        (fun V => mul_self_nonneg _) (mul_self_ne_zero.mpr hne)
    exact hpos.ne' hx

instance instNormedAddCommGroup (N : ℕ) (Λ : SymmetricBox) (d : ℕ) :
    NormedAddCommGroup (BoxPolyHaarL2 N Λ d) :=
  (innerCore N Λ d).toNormedAddCommGroup

instance instInnerProductSpace (N : ℕ) (Λ : SymmetricBox) (d : ℕ) :
    InnerProductSpace ℝ (BoxPolyHaarL2 N Λ d) :=
  InnerProductSpace.ofCore (innerCore N Λ d).toCore

lemma inner_eq {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (x y : BoxPolyHaarL2 N Λ d) :
    inner ℝ x y = ∫ U : FiniteBoxConfig N Λ, x.toSub.1 U * y.toSub.1 U ∂(boxHaarMeasure N Λ) := rfl

lemma norm_sq_eq {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (x : BoxPolyHaarL2 N Λ d) :
    ‖x‖ ^ 2 = ∫ U : FiniteBoxConfig N Λ, (x.toSub.1 U) ^ 2 ∂(boxHaarMeasure N Λ) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  exact integral_congr_ae (Eventually.of_forall fun U => (sq _).symm)

def ofPoly {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (P : BoxPolyDegLe N Λ d) : BoxPolyHaarL2 N Λ d :=
  ⟨⟨evalBoxPolyLin N Λ d P, ⟨P, rfl⟩⟩⟩

/-- Shifted Casimir operator `x ↦ λ x - Δ x` acting on `BoxPolyHaarL2 N Λ d`. -/
def shiftedLapOp (N : ℕ) (Λ : SymmetricBox) (d : ℕ) (lam : ℝ) :
    BoxPolyHaarL2 N Λ d →ₗ[ℝ] BoxPolyHaarL2 N Λ d where
  toFun x :=
    let P := rep x
    let Q : BoxPolyDegLe N Λ d :=
      ⟨lam • P.1 - prodPolyLaplacian P.1, by
        rw [MvPolynomial.mem_restrictTotalDegree]
        have hP : P.1.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp P.2
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_smul_le lam P.1).trans hP
        · exact (totalDegree_prodPolyLaplacian_le P.1).trans hP⟩
    ⟨⟨fun U => lam * x.toSub.1 U - boxLaplacian N Λ x.toSub.1 U, ⟨Q, by
      funext U
      have hfun : x.toSub.1 = evalProdMvPoly P.1 := funext (rep_spec x)
      rw [hfun, boxLaplacian_evalProdMvPoly]
      simp [evalBoxPolyLin, evalBoxPoly, Q, evalProdMvPoly, smul_eq_mul]⟩⟩⟩
  map_add' x y := by
    ext U
    change lam * (x + y).toSub.1 U - boxLaplacian N Λ (x + y).toSub.1 U =
      (lam * x.toSub.1 U - boxLaplacian N Λ x.toSub.1 U) +
        (lam * y.toSub.1 U - boxLaplacian N Λ y.toSub.1 U)
    have hx : x.toSub.1 = evalProdMvPoly (rep x).1 := funext (rep_spec x)
    have hy : y.toSub.1 = evalProdMvPoly (rep y).1 := funext (rep_spec y)
    have hxy : (x + y).toSub.1 = evalProdMvPoly ((rep x).1 + (rep y).1) := by
      funext V; simp [add_val, hx, hy, evalProdMvPoly]
    have hlap : boxLaplacian N Λ (x + y).toSub.1 U =
        boxLaplacian N Λ x.toSub.1 U + boxLaplacian N Λ y.toSub.1 U := by
      rw [hxy, hx, hy, boxLaplacian_evalProdMvPoly, boxLaplacian_evalProdMvPoly,
        boxLaplacian_evalProdMvPoly]
      unfold prodPolyLaplacian
      have hderiv_add : ∀ (l : Λ.boxLinks) (a : GellMannIndex N) (A B : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ),
          prodPolyLeftDeriv l a (A + B) = prodPolyLeftDeriv l a A + prodPolyLeftDeriv l a B := by
        intro l a A B; unfold prodPolyLeftDeriv; simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      simp_rw [hderiv_add, Finset.sum_add_distrib, evalProdMvPoly, map_add]
    rw [add_val, hlap]; ring
  map_smul' c x := by
    ext U
    change lam * (c • x).toSub.1 U - boxLaplacian N Λ (c • x).toSub.1 U =
      c * (lam * x.toSub.1 U - boxLaplacian N Λ x.toSub.1 U)
    have hx : x.toSub.1 = evalProdMvPoly (rep x).1 := funext (rep_spec x)
    have hcx : (c • x).toSub.1 = evalProdMvPoly (c • (rep x).1) := by
      funext V; simp [smul_val, hx, evalProdMvPoly, smul_eq_mul]
    have hlap : boxLaplacian N Λ (c • x).toSub.1 U = c * boxLaplacian N Λ x.toSub.1 U := by
      rw [hcx, hx, boxLaplacian_evalProdMvPoly, boxLaplacian_evalProdMvPoly]
      have hderiv_smul : ∀ (l : Λ.boxLinks) (a : GellMannIndex N) (A : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ),
          prodPolyLeftDeriv l a (c • A) = c • prodPolyLeftDeriv l a A := by
        intro l a A
        unfold prodPolyLeftDeriv
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [MvPolynomial.smul_eq_C_mul, Derivation.leibniz, MvPolynomial.pderiv_C,
          smul_zero, add_zero, smul_eq_mul, ← MvPolynomial.smul_eq_C_mul, smul_mul_assoc]
      have hlap_smul : prodPolyLaplacian (c • (rep x).1) = c • prodPolyLaplacian (rep x).1 := by
        unfold prodPolyLaplacian
        rw [Finset.smul_sum]
        simp_rw [Finset.smul_sum, hderiv_smul]
      rw [hlap_smul]
      simp [evalProdMvPoly]
    rw [smul_val, hlap]; ring

/-- At `β = 0`, `boxWilsonMeasure N 0 Λ = boxHaarMeasure N Λ` and `wilsonLangevinOp 0 Λ = boxLaplacian`. -/
lemma boxWilsonMeasure_zero_eq_boxHaarMeasure (N : ℕ) (Λ : SymmetricBox) :
    boxWilsonMeasure N 0 Λ = boxHaarMeasure N Λ := by
  have hw0 : ∀ U : FiniteBoxConfig N Λ, boxWilsonWeight (N := N) 0 Λ U = 1 := fun U => by
    simp [boxWilsonWeight, wilsonAction]
  have hZ0 : boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) 0 Λ = 1 := by
    unfold boxWilsonPartitionFn
    simp_rw [hw0]
    simp [Measure.real]
  have hd0 : ∀ U : FiniteBoxConfig N Λ, boxWilsonDensity N 0 Λ U = 1 := fun U => by
    simp [boxWilsonDensity, hw0, hZ0]
  unfold boxWilsonMeasure
  simp_rw [hd0, ENNReal.ofReal_one]
  exact withDensity_one

lemma wilsonLangevinOp_zero_eq_boxLaplacian {N : ℕ} (Λ : SymmetricBox)
    (F : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) :
    wilsonLangevinOp 0 Λ F U = boxLaplacian N Λ F U := by
  unfold wilsonLangevinOp boxGammaBilin
  have hS0 : wilsonActionBox (N := N) 0 Λ = fun _ => 0 := by
    funext V; simp [wilsonActionBox, wilsonAction]
  have hsum0 : ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
      WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox 0 Λ) U *
        WilsonHessianBakryEmery.boxDeriv Λ l a F U = 0 := by
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun a _ => ?_
    rw [hS0]
    have hd0 : WilsonHessianBakryEmery.boxDeriv Λ l a (fun _ => (0 : ℝ)) U = 0 := by
      unfold WilsonHessianBakryEmery.boxDeriv; simp
    rw [hd0, zero_mul]
  rw [hsum0, sub_zero]

lemma inner_shiftedLapOp_self {N : ℕ} {Λ : SymmetricBox} {d : ℕ} (lam : ℝ)
    (x : BoxPolyHaarL2 N Λ d) :
    inner ℝ (shiftedLapOp N Λ d lam x) x =
      lam * ‖x‖ ^ 2 + ∫ U : FiniteBoxConfig N Λ, WilsonHessianBakryEmery.boxGamma N Λ x.toSub.1 U ∂(boxHaarMeasure N Λ) := by
  have hibp := integral_boxWilsonMeasure_boxGammaBilin_intrinsic (β := 0) Λ (isBoxC1_val x) (isBoxC2_val x)
  rw [boxWilsonMeasure_zero_eq_boxHaarMeasure] at hibp
  simp_rw [wilsonLangevinOp_zero_eq_boxLaplacian] at hibp
  rw [inner_eq, norm_sq_eq]
  change ∫ U, (lam * x.toSub.1 U - boxLaplacian N Λ x.toSub.1 U) * x.toSub.1 U ∂(boxHaarMeasure N Λ) = _
  have hsplit : (fun U => (lam * x.toSub.1 U - boxLaplacian N Λ x.toSub.1 U) * x.toSub.1 U) =
      fun U => lam * (x.toSub.1 U) ^ 2 + x.toSub.1 U * (-boxLaplacian N Λ x.toSub.1 U) := by
    funext U; ring
  have h1 : Integrable (fun U => lam * (x.toSub.1 U) ^ 2) (boxHaarMeasure N Λ) :=
    integrable_of_continuous_prod (continuous_const.mul ((continuous_val x).pow 2))
  have hlap_cont : Continuous (boxLaplacian N Λ x.toSub.1) := by
    have hx : x.toSub.1 = evalProdMvPoly (rep x).1 := funext (rep_spec x)
    rw [hx]
    have heq : boxLaplacian N Λ (evalProdMvPoly (rep x).1) =
        evalProdMvPoly (prodPolyLaplacian (rep x).1) := funext (boxLaplacian_evalProdMvPoly (rep x).1)
    rw [heq]
    exact continuous_evalProdMvPoly _
  have h2 : Integrable (fun U => x.toSub.1 U * (-boxLaplacian N Λ x.toSub.1 U)) (boxHaarMeasure N Λ) :=
    integrable_of_continuous_prod ((continuous_val x).mul hlap_cont.neg)
  rw [hsplit, integral_add h1 h2, integral_const_mul, ← hibp]
  rfl

lemma shiftedLapOp_bijective {N : ℕ} {Λ : SymmetricBox} {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Function.Bijective (shiftedLapOp N Λ d lam) := by
  have hinj : Function.Injective (shiftedLapOp N Λ d lam) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hinner := inner_shiftedLapOp_self lam x
    rw [hx, inner_zero_left] at hinner
    have hgam_nn : 0 ≤ ∫ U, WilsonHessianBakryEmery.boxGamma N Λ x.toSub.1 U ∂(boxHaarMeasure N Λ) :=
      integral_nonneg fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hnorm0 : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end BoxPolyHaarL2

/-- **Exact Polynomial Inversion of `λ I - Δ`**:
    for any `λ > 0` and any polynomial `g`, there exists a polynomial `q` of degree `≤ g.totalDegree`
    solving `λ q - Δ q = g` everywhere on `FiniteBoxConfig N Λ` with
    `‖q‖_{L²(μ₀)} ≤ λ⁻¹ ‖g‖_{L²(μ₀)}`. -/
theorem exists_poly_shifted_laplacian_inv {N : ℕ} (Λ : SymmetricBox) {lam : ℝ} (hlam : 0 < lam)
    (g : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) :
    ∃ q : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ,
      q.totalDegree ≤ g.totalDegree ∧
      (∀ U : FiniteBoxConfig N Λ,
        lam * evalProdMvPoly q U - boxLaplacian N Λ (evalProdMvPoly q) U = evalProdMvPoly g U) ∧
      ∫ U : FiniteBoxConfig N Λ, (evalProdMvPoly q U) ^ 2 ∂(boxHaarMeasure N Λ) ≤
        lam⁻¹ ^ 2 * ∫ U : FiniteBoxConfig N Λ, (evalProdMvPoly g U) ^ 2 ∂(boxHaarMeasure N Λ) := by
  let d := g.totalDegree
  let g_sub : BoxPolyDegLe N Λ d := ⟨g, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  let y : BoxPolyHaarL2 N Λ d := BoxPolyHaarL2.ofPoly g_sub
  obtain ⟨x, hx⟩ := (BoxPolyHaarL2.shiftedLapOp_bijective (N := N) (Λ := Λ) (d := d) hlam).2 y
  let q := (BoxPolyHaarL2.rep x).1
  have hq_deg : q.totalDegree ≤ d := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (BoxPolyHaarL2.rep x).2
  have hx_eq : ∀ U, x.toSub.1 U = evalProdMvPoly q U := BoxPolyHaarL2.rep_spec x
  have hpt : ∀ U, lam * evalProdMvPoly q U - boxLaplacian N Λ (evalProdMvPoly q) U = evalProdMvPoly g U := by
    intro U
    have hfun : x.toSub.1 = evalProdMvPoly q := funext hx_eq
    have hval := congrArg (fun z : BoxPolyHaarL2 N Λ d => z.toSub.1 U) hx
    change lam * x.toSub.1 U - boxLaplacian N Λ x.toSub.1 U = evalProdMvPoly g U at hval
    rwa [hfun] at hval
  have hnorm_le : ‖x‖ ≤ lam⁻¹ * ‖y‖ := by
    have hinner := BoxPolyHaarL2.inner_shiftedLapOp_self lam x
    have hgam_nn : 0 ≤ ∫ U, WilsonHessianBakryEmery.boxGamma N Λ x.toSub.1 U ∂(boxHaarMeasure N Λ) :=
      integral_nonneg fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hcs : inner ℝ y x ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
    rw [hx] at hinner
    have hlam_sq : lam * ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by linarith
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0]; positivity
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hle : lam * ‖x‖ ≤ ‖y‖ := by nlinarith
      rw [← mul_le_mul_iff_right₀ hlam]
      calc lam * ‖x‖ ≤ ‖y‖ := hle
        _ = lam * (lam⁻¹ * ‖y‖) := by field_simp [hlam.ne']
  have hsq : ‖x‖ ^ 2 ≤ lam⁻¹ ^ 2 * ‖y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg x) hnorm_le 2
    simpa [mul_pow] using h1
  rw [BoxPolyHaarL2.norm_sq_eq, BoxPolyHaarL2.norm_sq_eq] at hsq
  have hxq : (fun U => (x.toSub.1 U) ^ 2) = fun U => (evalProdMvPoly q U) ^ 2 := by
    funext U; rw [hx_eq]
  rw [hxq] at hsq
  exact ⟨q, hq_deg, hpt, hsq⟩

/-! ## 3. Ground-State Conjugation, Taylor `exp`, Stone–Weierstrass & Polynomial Core Density -/

/-- Unified ambient second-order product/chain formula for `Φ(V) = φ(S(V)/2) * w(V)`:
    yields both Schrödinger ground-state conjugation (`φ = φ' = φ'' = exp`) and `C²` Taylor
    remainder bounds (`φ = expRem (K+2)`). -/
lemma langevinAmb_comp_half_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ1 : ∀ x, HasDerivAt φ (φ' x) x) (hφ2 : ∀ x, HasDerivAt φ' (φ'' x) x)
    {S w : BoxMatSpace ι N → ℝ} (hS : ContDiff ℝ 2 S) (hw : ContDiff ℝ 2 w)
    (V : BoxMatSpace ι N) :
    langevinAmb S (fun W => φ (S W / 2) * w W) V =
      φ (S V / 2) * langevinAmb S w V +
      φ' (S V / 2) * (boxGammaBilinAmb S w V +
        (1 / 2 : ℝ) * boxLaplacianAmb S V * w V - (1 / 2 : ℝ) * boxGammaAmb S V * w V) +
      (1 / 4 : ℝ) * φ'' (S V / 2) * boxGammaAmb S V * w V := by
  have hS1 : ContDiff ℝ 1 S := hS.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hhalfS : ContDiff ℝ 2 (fun W => S W / 2) := hS.div_const 2
  have hφS2 : ContDiff ℝ 2 (fun W => φ (S W / 2)) := hφ.comp hhalfS
  have hφS1 : ContDiff ℝ 1 (fun W => φ (S W / 2)) := hφS2.of_le (by norm_num)
  have hφ'cd : ContDiff ℝ 1 φ' := by
    have heq : φ' = deriv φ := funext fun x => (hφ1 x).deriv.symm
    rw [heq]
    exact hφ.deriv'
  have hφ'S1 : ContDiff ℝ 1 (fun W => φ' (S W / 2)) := hφ'cd.comp (hhalfS.of_le (by norm_num))
  -- Helper for first derivative of `ψ(S(W)/2)` along `D_{l,a}`
  have hchain : ∀ {ψ ψ' : ℝ → ℝ} (_ : ∀ x, HasDerivAt ψ (ψ' x) x)
      (l : ι) (a : GellMannIndex N) (W : BoxMatSpace ι N),
      boxLeftDerivAmb l a (fun Z => ψ (S Z / 2)) W =
        (1 / 2 : ℝ) * ψ' (S W / 2) * boxLeftDerivAmb l a S W := by
    intro ψ ψ' hψ l a W
    unfold boxLeftDerivAmb boxLeftDerivMatAmb
    have hdS : HasFDerivAt (fun Z => S Z / 2) ((1 / 2 : ℝ) • fderiv ℝ S W) W := by
      have h := ((hS1.differentiable one_ne_zero W).hasFDerivAt).const_mul (1 / 2 : ℝ)
      have heqS : (fun Z => (1 / 2 : ℝ) * S Z) = (fun Z => S Z / 2) := by
        funext Z; ring
      rwa [heqS] at h
    have hdcomp := (hψ (S W / 2)).comp_hasFDerivAt W hdS
    change (fderiv ℝ (ψ ∘ fun Z => S Z / 2) W) ((singleLinkLeftMulCLM l (gellMann N a)) W) = _
    rw [hdcomp.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hD1 : ∀ (l : ι) (a : GellMannIndex N) (W : BoxMatSpace ι N),
      boxLeftDerivAmb l a (fun Z => φ (S Z / 2) * w Z) W =
        (1 / 2 : ℝ) * φ' (S W / 2) * boxLeftDerivAmb l a S W * w W +
          φ (S W / 2) * boxLeftDerivAmb l a w W := by
    intro l a W
    rw [boxLeftDerivAmb, boxLeftDerivMatAmb_mul l (gellMann N a) hφS1 hw1 W]
    change boxLeftDerivAmb l a (fun Z => φ (S Z / 2)) W * w W +
      φ (S W / 2) * boxLeftDerivAmb l a w W = _
    rw [hchain hφ1 l a W]
  have hD2 : ∀ (l : ι) (a : GellMannIndex N),
      boxLeftDerivAmb l a (boxLeftDerivAmb l a (fun Z => φ (S Z / 2) * w Z)) V =
        (1 / 4 : ℝ) * φ'' (S V / 2) * (boxLeftDerivAmb l a S V) ^ 2 * w V +
        (1 / 2 : ℝ) * φ' (S V / 2) * boxLeftDerivAmb l a (boxLeftDerivAmb l a S) V * w V +
        φ' (S V / 2) * boxLeftDerivAmb l a S V * boxLeftDerivAmb l a w V +
        φ (S V / 2) * boxLeftDerivAmb l a (boxLeftDerivAmb l a w) V := by
    intro l a
    have hfun : boxLeftDerivAmb l a (fun Z => φ (S Z / 2) * w Z) =
        fun Z => ((1 / 2 : ℝ) * (φ' (S Z / 2) * (boxLeftDerivAmb l a S Z * w Z))) +
          (φ (S Z / 2) * boxLeftDerivAmb l a w Z) := by
      funext Z; rw [hD1 l a Z]; ring
    have hDS1 : ContDiff ℝ 1 (boxLeftDerivAmb l a S) := contDiff_boxLeftDerivAmb l a hS (by norm_num)
    have hDw1 : ContDiff ℝ 1 (boxLeftDerivAmb l a w) := contDiff_boxLeftDerivAmb l a hw (by norm_num)
    rw [hfun]
    change boxLeftDerivMatAmb l (gellMann N a)
        (fun Z => (1 / 2 : ℝ) * (φ' (S Z / 2) * (boxLeftDerivAmb l a S Z * w Z)) +
          φ (S Z / 2) * boxLeftDerivAmb l a w Z) V = _
    rw [boxLeftDerivMatAmb_add l (gellMann N a)
          (contDiff_const.mul (hφ'S1.mul (hDS1.mul hw1))) (hφS1.mul hDw1) V,
        boxLeftDerivMatAmb_const_mul l (gellMann N a) (1 / 2 : ℝ) (hφ'S1.mul (hDS1.mul hw1)) V,
        boxLeftDerivMatAmb_mul l (gellMann N a) hφ'S1 (hDS1.mul hw1) V,
        boxLeftDerivMatAmb_mul l (gellMann N a) hDS1 hw1 V,
        boxLeftDerivMatAmb_mul l (gellMann N a) hφS1 hDw1 V]
    change (1 / 2 : ℝ) * (boxLeftDerivAmb l a (fun Z => φ' (S Z / 2)) V * (boxLeftDerivAmb l a S V * w V) +
        φ' (S V / 2) * (boxLeftDerivAmb l a (boxLeftDerivAmb l a S) V * w V +
          boxLeftDerivAmb l a S V * boxLeftDerivAmb l a w V)) +
      (boxLeftDerivAmb l a (fun Z => φ (S Z / 2)) V * boxLeftDerivAmb l a w V +
        φ (S V / 2) * boxLeftDerivAmb l a (boxLeftDerivAmb l a w) V) = _
    rw [hchain hφ2 l a V, hchain hφ1 l a V]
    ring
  unfold langevinAmb boxLaplacianAmb boxSingleLinkLapAmb boxGammaAmb boxGammaBilinAmb
  simp_rw [hD2, hD1]
  have h1 : (∑ l : ι, ∑ a : GellMannIndex N,
      ((1 / 4 : ℝ) * φ'' (S V / 2) * (boxLeftDerivAmb l a S V) ^ 2 * w V +
       (1 / 2 : ℝ) * φ' (S V / 2) * boxLeftDerivAmb l a (boxLeftDerivAmb l a S) V * w V +
       φ' (S V / 2) * boxLeftDerivAmb l a S V * boxLeftDerivAmb l a w V +
       φ (S V / 2) * boxLeftDerivAmb l a (boxLeftDerivAmb l a w) V)) =
      (1 / 4 : ℝ) * φ'' (S V / 2) *
        (∑ l : ι, ∑ a : GellMannIndex N, boxLeftDerivAmb l a S V * boxLeftDerivAmb l a S V) * w V +
      (1 / 2 : ℝ) * φ' (S V / 2) *
        (∑ l : ι, ∑ a : GellMannIndex N, boxLeftDerivAmb l a (boxLeftDerivAmb l a S) V) * w V +
      φ' (S V / 2) *
        (∑ l : ι, ∑ a : GellMannIndex N, boxLeftDerivAmb l a S V * boxLeftDerivAmb l a w V) +
      φ (S V / 2) *
        (∑ l : ι, ∑ a : GellMannIndex N, boxLeftDerivAmb l a (boxLeftDerivAmb l a w) V) := by
    simp_rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, sq]
    have ht1 : (∑ l : ι, ∑ a : GellMannIndex N,
        1 / 4 * φ'' (S V / 2) * (boxLeftDerivAmb l a S V * boxLeftDerivAmb l a S V) * w V) =
        ∑ l : ι, ∑ a : GellMannIndex N,
        1 / 4 * φ'' (S V / 2) * (boxLeftDerivAmb l a S V * boxLeftDerivAmb l a S V) * w V := rfl
    have ht2 : (∑ l : ι, ∑ a : GellMannIndex N,
        1 / 2 * φ' (S V / 2) * boxLeftDerivAmb l a (boxLeftDerivAmb l a S) V * w V) =
        ∑ l : ι, ∑ a : GellMannIndex N,
        1 / 2 * φ' (S V / 2) * boxLeftDerivAmb l a (boxLeftDerivAmb l a S) V * w V := rfl
    have ht3 : (∑ l : ι, ∑ a : GellMannIndex N,
        φ' (S V / 2) * boxLeftDerivAmb l a S V * boxLeftDerivAmb l a w V) =
        ∑ l : ι, ∑ a : GellMannIndex N,
        φ' (S V / 2) * (boxLeftDerivAmb l a S V * boxLeftDerivAmb l a w V) :=
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
    rw [ht3]
  have h2 : (∑ l : ι, ∑ a : GellMannIndex N,
      boxLeftDerivAmb l a S V *
        ((1 / 2 : ℝ) * φ' (S V / 2) * boxLeftDerivAmb l a S V * w V +
          φ (S V / 2) * boxLeftDerivAmb l a w V)) =
      (1 / 2 : ℝ) * φ' (S V / 2) *
        (∑ l : ι, ∑ a : GellMannIndex N, boxLeftDerivAmb l a S V * boxLeftDerivAmb l a S V) * w V +
      φ (S V / 2) *
        (∑ l : ι, ∑ a : GellMannIndex N, boxLeftDerivAmb l a S V * boxLeftDerivAmb l a w V) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
    · exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2]
  ring

/-- **Exact Ground-State Schrödinger Conjugation**:
    `-L_{Λ,β}(e^{S_W/2} w) = e^{S_W/2}(-Δ w + V_W w)`. -/
theorem schrodinger_conj_wilsonLangevin {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (w : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) (U : FiniteBoxConfig N Λ) :
    -wilsonLangevinOp β Λ (fun V => Real.exp (wilsonActionBox β Λ V / 2) * evalProdMvPoly w V) U =
      Real.exp (wilsonActionBox β Λ U / 2) *
        (-boxLaplacian N Λ (evalProdMvPoly w) U +
          evalProdMvPoly (wilsonSchrodingerPotPoly N β Λ) U * evalProdMvPoly w U) := by
  have hS2 : ContDiff ℝ 2 (wilsonActionAmb (N := N) β Λ) := contDiff_wilsonActionAmb β Λ 2
  have hw2 : ContDiff ℝ 2 (evalProdMvPolyAmb w) := contDiff_evalProdMvPolyAmb 2 w
  have hprod2 : ContDiff ℝ 2 (fun V => Real.exp (wilsonActionAmb β Λ V / 2) * evalProdMvPolyAmb w V) :=
    (Real.contDiff_exp.comp (hS2.div_const 2)).mul hw2
  have hext : ∀ V : FiniteBoxConfig N Λ,
      Real.exp (wilsonActionBox β Λ V / 2) * evalProdMvPoly w V =
        Real.exp (wilsonActionAmb β Λ (boxMatrixVal V) / 2) * evalProdMvPolyAmb w (boxMatrixVal V) := by
    intro V; rw [wilsonActionAmb_boxMatrixVal]; rfl
  rw [wilsonLangevinOp_eq_amb β hprod2 hext U,
    langevinAmb_comp_half_mul Real.contDiff_exp Real.hasDerivAt_exp Real.hasDerivAt_exp hS2 hw2 (boxMatrixVal U),
    boxLaplacian_eq_amb (F := evalProdMvPoly w) hw2 (fun _ => rfl) U,
    ← evalProdMvPolyAmb_boxMatrixVal, evalProdMvPolyAmb_wilsonSchrodingerPotPoly,
    wilsonActionAmb_boxMatrixVal, evalProdMvPolyAmb_boxMatrixVal]
  unfold langevinAmb wilsonActionBox
  ring

/-- Real Taylor polynomial `∑_{j < K} t^j / j!` of `Real.exp`. -/
def expTaylorPoly (K : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range K, t ^ j / (j.factorial : ℝ)

/-- Real Taylor remainder `exp t - ∑_{j < K} t^j / j!`. -/
def expTaylorRem (K : ℕ) (t : ℝ) : ℝ :=
  Real.exp t - expTaylorPoly K t

lemma hasDerivAt_expTaylorPoly (K : ℕ) (t : ℝ) :
    HasDerivAt (expTaylorPoly (K + 1)) (expTaylorPoly K t) t := by
  induction K with
  | zero =>
      have h1 : expTaylorPoly 1 = fun _ => (1 : ℝ) := by
        funext x; simp [expTaylorPoly]
      have h0 : expTaylorPoly 0 t = 0 := by simp [expTaylorPoly]
      rw [h1, h0]
      exact hasDerivAt_const t 1
  | succ k ih =>
      have hsucc : expTaylorPoly (k + 2) =
          fun x => expTaylorPoly (k + 1) x + x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        funext x; simp [expTaylorPoly, Finset.sum_range_succ]
      rw [hsucc]
      have hterm : HasDerivAt (fun x : ℝ => x ^ (k + 1) / ((k + 1).factorial : ℝ))
          (t ^ k / (k.factorial : ℝ)) t := by
        have hp := (hasDerivAt_pow (k + 1) t).div_const (((k + 1).factorial : ℝ))
        have hfac : (((k + 1).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        convert hp using 1
        rw [hfac, Nat.add_sub_cancel]; field_simp [hne]
      have hsum := ih.add hterm
      have hrhs : expTaylorPoly k t + t ^ k / (k.factorial : ℝ) = expTaylorPoly (k + 1) t := by
        simp [expTaylorPoly, Finset.sum_range_succ]
      rwa [hrhs] at hsum

lemma hasDerivAt_expTaylorRem (K : ℕ) (t : ℝ) :
    HasDerivAt (expTaylorRem (K + 1)) (expTaylorRem K t) t :=
  (Real.hasDerivAt_exp t).sub (hasDerivAt_expTaylorPoly K t)

lemma contDiff_expTaylorRem (K : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (expTaylorRem K) := by
  unfold expTaylorRem expTaylorPoly
  refine Real.contDiff_exp.sub (ContDiff.sum fun j _ => ?_)
  exact (contDiff_id.pow j).div_const _

/-- Uniform Taylor remainder bound on `[-M, M]` for arbitrary `M ≥ 0` via `Complex.exp_bound'`. -/
lemma abs_expTaylorRem_le {M : ℝ} (hM : 0 ≤ M) {K : ℕ} (hK : M / (K.succ : ℝ) ≤ 1 / 2)
    {t : ℝ} (ht : |t| ≤ M) :
    |expTaylorRem K t| ≤ M ^ K / (K.factorial : ℝ) * 2 := by
  have hx : ‖(t : ℂ)‖ / (K.succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)).trans hK
  have hb := Complex.exp_bound' (x := (t : ℂ)) (n := K) hx
  have hcast : ((expTaylorRem K t : ℝ) : ℂ) =
      Complex.exp (t : ℂ) - ∑ m ∈ Finset.range K, (t : ℂ) ^ m / (m.factorial : ℂ) := by
    unfold expTaylorRem expTaylorPoly
    push_cast
    rfl
  have hnorm_eq : |expTaylorRem K t| =
      ‖Complex.exp (t : ℂ) - ∑ m ∈ Finset.range K, (t : ℂ) ^ m / (m.factorial : ℂ)‖ := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  refine hb.trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hpow : |t| ^ K ≤ M ^ K := pow_le_pow_left₀ (abs_nonneg t) ht K
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) (by norm_num)

/-- Polynomial representation of `(∑_{j < K} (S_W/2)^j / j!) * w`. -/
def expTaylorMulPoly (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (K : ℕ)
    (w : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) :
    MvPolynomial (Λ.boxLinks × MatCoord N) ℝ :=
  (∑ j ∈ Finset.range K,
    MvPolynomial.C ((j.factorial : ℝ)⁻¹) *
      (MvPolynomial.C (1 / 2 : ℝ) * wilsonActionPoly N β Λ) ^ j) * w

lemma evalProdMvPolyAmb_expTaylorMulPoly (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (K : ℕ)
    (w : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) (V : BoxMatSpace Λ.boxLinks N) :
    evalProdMvPolyAmb (expTaylorMulPoly N β Λ K w) V =
      expTaylorPoly K (wilsonActionAmb β Λ V / 2) * evalProdMvPolyAmb w V := by
  unfold expTaylorMulPoly expTaylorPoly
  rw [evalProdMvPolyAmb_mul, evalProdMvPolyAmb_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalProdMvPolyAmb_mul, evalProdMvPolyAmb_C]
  have hpow : evalProdMvPolyAmb ((MvPolynomial.C (1 / 2 : ℝ) * wilsonActionPoly N β Λ) ^ j) V =
      (wilsonActionAmb β Λ V / 2) ^ j := by
    simp only [evalProdMvPolyAmb, map_pow, map_mul, MvPolynomial.eval_C]
    have hS := evalProdMvPolyAmb_wilsonActionPoly N β Λ V
    unfold evalProdMvPolyAmb at hS
    rw [hS]; ring
  rw [hpow]; ring

private lemma taylor_langevin_diff_eq {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (lam : ℝ)
    (w : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) (K : ℕ) (U : FiniteBoxConfig N Λ) :
    (lam * evalProdMvPoly (expTaylorMulPoly N β Λ (K + 2) w) U -
        wilsonLangevinOp β Λ (evalProdMvPoly (expTaylorMulPoly N β Λ (K + 2) w)) U) -
      (lam * (Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly w U) -
        wilsonLangevinOp β Λ (fun V => Real.exp (wilsonActionBox β Λ V / 2) * evalProdMvPoly w V) U) =
    -(expTaylorRem (K + 2) (wilsonActionBox β Λ U / 2) *
        (lam * evalProdMvPolyAmb w (boxMatrixVal U) -
          langevinAmb (wilsonActionAmb β Λ) (evalProdMvPolyAmb w) (boxMatrixVal U)) -
      expTaylorRem (K + 1) (wilsonActionBox β Λ U / 2) *
        (boxGammaBilinAmb (wilsonActionAmb β Λ) (evalProdMvPolyAmb w) (boxMatrixVal U) +
          (1 / 2 : ℝ) * boxLaplacianAmb (wilsonActionAmb β Λ) (boxMatrixVal U) * evalProdMvPolyAmb w (boxMatrixVal U) -
          (1 / 2 : ℝ) * boxGammaAmb (wilsonActionAmb β Λ) (boxMatrixVal U) * evalProdMvPolyAmb w (boxMatrixVal U)) -
      expTaylorRem K (wilsonActionBox β Λ U / 2) *
        ((1 / 4 : ℝ) * boxGammaAmb (wilsonActionAmb β Λ) (boxMatrixVal U) * evalProdMvPolyAmb w (boxMatrixVal U))) := by
  have hS2 : ContDiff ℝ 2 (wilsonActionAmb (N := N) β Λ) := contDiff_wilsonActionAmb β Λ 2
  have hw2 : ContDiff ℝ 2 (evalProdMvPolyAmb w) := contDiff_evalProdMvPolyAmb 2 w
  let p := expTaylorMulPoly N β Λ (K + 2) w
  let R_amb : BoxMatSpace Λ.boxLinks N → ℝ := fun V =>
    expTaylorRem (K + 2) (wilsonActionAmb β Λ V / 2) * evalProdMvPolyAmb w V
  have hdiff_amb : ∀ V : BoxMatSpace Λ.boxLinks N,
      (Real.exp (wilsonActionAmb β Λ V / 2) * evalProdMvPolyAmb w V) - evalProdMvPolyAmb p V = R_amb V := by
    intro V
    rw [evalProdMvPolyAmb_expTaylorMulPoly]
    dsimp only [R_amb, expTaylorRem]
    ring
  have hdiff_lang :
      (lam * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) -
      (lam * (Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly w U) -
        wilsonLangevinOp β Λ (fun V => Real.exp (wilsonActionBox β Λ V / 2) * evalProdMvPoly w V) U) =
      -(lam * R_amb (boxMatrixVal U) - langevinAmb (wilsonActionAmb β Λ) R_amb (boxMatrixVal U)) := by
    have hprod2 : ContDiff ℝ 2 (fun V => Real.exp (wilsonActionAmb β Λ V / 2) * evalProdMvPolyAmb w V) :=
      (Real.contDiff_exp.comp (hS2.div_const 2)).mul hw2
    have hp2 : ContDiff ℝ 2 (evalProdMvPolyAmb p) := contDiff_evalProdMvPolyAmb 2 p
    have hext_e : ∀ V : FiniteBoxConfig N Λ,
        Real.exp (wilsonActionBox β Λ V / 2) * evalProdMvPoly w V =
          Real.exp (wilsonActionAmb β Λ (boxMatrixVal V) / 2) * evalProdMvPolyAmb w (boxMatrixVal V) := by
      intro V; rw [wilsonActionAmb_boxMatrixVal]; rfl
    rw [wilsonLangevinOp_eq_amb (F := evalProdMvPoly p) β hp2 (fun _ => rfl) U,
      wilsonLangevinOp_eq_amb β hprod2 hext_e U,
      ← evalProdMvPolyAmb_boxMatrixVal]
    have hlang_sub :
        langevinAmb (wilsonActionAmb β Λ) (fun V => Real.exp (wilsonActionAmb β Λ V / 2) * evalProdMvPolyAmb w V)
          (boxMatrixVal U) -
        langevinAmb (wilsonActionAmb β Λ) (evalProdMvPolyAmb p) (boxMatrixVal U) =
        langevinAmb (wilsonActionAmb β Λ) R_amb (boxMatrixVal U) := by
      have hReq : R_amb = fun V =>
          (Real.exp (wilsonActionAmb β Λ V / 2) * evalProdMvPolyAmb w V) - evalProdMvPolyAmb p V :=
        funext fun V => (hdiff_amb V).symm
      rw [hReq]
      unfold langevinAmb boxLaplacianAmb boxSingleLinkLapAmb boxGammaBilinAmb
      have hDsub : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
          boxLeftDerivAmb l a (fun V => Real.exp (wilsonActionAmb β Λ V / 2) * evalProdMvPolyAmb w V -
            evalProdMvPolyAmb p V) =
          fun V => boxLeftDerivAmb l a (fun Z => Real.exp (wilsonActionAmb β Λ Z / 2) * evalProdMvPolyAmb w Z) V -
            boxLeftDerivAmb l a (evalProdMvPolyAmb p) V := fun l a =>
        funext fun V => boxLeftDerivMatAmb_sub l (gellMann N a) (hprod2.of_le (by norm_num))
          (hp2.of_le (by norm_num)) V
      have hD2sub : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
          boxLeftDerivAmb l a (boxLeftDerivAmb l a (fun V => Real.exp (wilsonActionAmb β Λ V / 2) * evalProdMvPolyAmb w V -
            evalProdMvPolyAmb p V)) (boxMatrixVal U) =
          boxLeftDerivAmb l a (boxLeftDerivAmb l a (fun Z => Real.exp (wilsonActionAmb β Λ Z / 2) * evalProdMvPolyAmb w Z)) (boxMatrixVal U) -
            boxLeftDerivAmb l a (boxLeftDerivAmb l a (evalProdMvPolyAmb p)) (boxMatrixVal U) := by
        intro l a
        rw [hDsub l a]
        exact boxLeftDerivMatAmb_sub l (gellMann N a)
          (contDiff_boxLeftDerivAmb l a hprod2 (by norm_num))
          (contDiff_boxLeftDerivAmb l a hp2 (by norm_num)) (boxMatrixVal U)
      simp_rw [hD2sub, hDsub, mul_sub, Finset.sum_sub_distrib]
      ring
    have hval_diff : evalProdMvPolyAmb p (boxMatrixVal U) -
        Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly w U = -R_amb (boxMatrixVal U) := by
      have h := hdiff_amb (boxMatrixVal U)
      rw [wilsonActionAmb_boxMatrixVal] at h
      have h' : Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly w U -
          evalProdMvPolyAmb p (boxMatrixVal U) = R_amb (boxMatrixVal U) := h
      linarith
    have hlam_diff : lam * evalProdMvPolyAmb p (boxMatrixVal U) -
        lam * (Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly w U) =
        -(lam * R_amb (boxMatrixVal U)) := by
      rw [← mul_sub, hval_diff, mul_neg]
    linarith
  rw [hdiff_lang]
  refine congrArg Neg.neg ?_
  have hformula := langevinAmb_comp_half_mul (contDiff_expTaylorRem (K + 2) 2)
    (hasDerivAt_expTaylorRem (K + 1)) (hasDerivAt_expTaylorRem K) hS2 hw2 (boxMatrixVal U)
  dsimp only [R_amb] at hformula ⊢
  rw [hformula, wilsonActionAmb_boxMatrixVal]
  unfold wilsonActionBox
  ring

set_option maxHeartbeats 800000 in
/-- `C²` uniform approximation of `(λ - L_{Λ,β})(e^{S_W/2} w)` by polynomials `p_K = expTaylorMulPoly`. -/
lemma exists_poly_taylor_langevin_approx {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (lam : ℝ)
    (w : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ,
      ∀ U : FiniteBoxConfig N Λ,
        |(lam * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) -
          (lam * (Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly w U) -
            wilsonLangevinOp β Λ (fun V => Real.exp (wilsonActionBox β Λ V / 2) * evalProdMvPoly w V) U)| < ε := by
  have hS2 : ContDiff ℝ 2 (wilsonActionAmb (N := N) β Λ) := contDiff_wilsonActionAmb β Λ 2
  have hw2 : ContDiff ℝ 2 (evalProdMvPolyAmb w) := contDiff_evalProdMvPolyAmb 2 w
  -- Abstract uniform bound `M > 0` on `|S_W/2|`
  obtain ⟨M, hM_pos, hS_le⟩ : ∃ M : ℝ, 0 < M ∧ ∀ U : FiniteBoxConfig N Λ, |wilsonActionBox β Λ U / 2| ≤ M := by
    have hS_cont : Continuous (fun U : FiniteBoxConfig N Λ => |wilsonActionBox β Λ U / 2|) :=
      ((continuous_of_amb hS2.continuous (fun U => (wilsonActionAmb_boxMatrixVal β Λ U).symm)).div_const 2).abs
    obtain ⟨U_S, _, hmax_S⟩ := isCompact_univ.exists_isMaxOn ⟨fun _ => 1, Set.mem_univ _⟩ hS_cont.continuousOn
    exact ⟨max (|wilsonActionBox β Λ U_S / 2|) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun U => (hmax_S (Set.mem_univ U)).trans (le_max_left _ _)⟩
  let A0 : BoxMatSpace Λ.boxLinks N → ℝ := fun V =>
    lam * evalProdMvPolyAmb w V - langevinAmb (wilsonActionAmb β Λ) (evalProdMvPolyAmb w) V
  let A1 : BoxMatSpace Λ.boxLinks N → ℝ := fun V =>
    boxGammaBilinAmb (wilsonActionAmb β Λ) (evalProdMvPolyAmb w) V +
      (1 / 2 : ℝ) * boxLaplacianAmb (wilsonActionAmb β Λ) V * evalProdMvPolyAmb w V -
      (1 / 2 : ℝ) * boxGammaAmb (wilsonActionAmb β Λ) V * evalProdMvPolyAmb w V
  let A2 : BoxMatSpace Λ.boxLinks N → ℝ := fun V =>
    (1 / 4 : ℝ) * boxGammaAmb (wilsonActionAmb β Λ) V * evalProdMvPolyAmb w V
  -- Abstract uniform strict bound `B > 0` on `|A0| + |A1| + |A2|`
  obtain ⟨B, hB_pos, hB_lt⟩ : ∃ B : ℝ, 0 < B ∧ ∀ U : FiniteBoxConfig N Λ,
      |A0 (boxMatrixVal U)| + |A1 (boxMatrixVal U)| + |A2 (boxMatrixVal U)| < B := by
    have hA0_c : Continuous (fun U : FiniteBoxConfig N Λ => |A0 (boxMatrixVal U)|) :=
      (continuous_of_amb ((continuous_const.mul hw2.continuous).sub
        (contDiff_langevinAmb hS2 hw2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous)
        (fun _ => rfl)).abs
    have hA1_c : Continuous (fun U : FiniteBoxConfig N Λ => |A1 (boxMatrixVal U)|) :=
      (continuous_of_amb
        (((contDiff_boxGammaBilinAmb hS2 hw2 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuous.add
          ((continuous_const.mul (contDiff_boxLaplacianAmb hS2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous).mul
            hw2.continuous)).sub
          ((continuous_const.mul (contDiff_boxGammaAmb hS2 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuous).mul
            hw2.continuous))
        (fun _ => rfl)).abs
    have hA2_c : Continuous (fun U : FiniteBoxConfig N Λ => |A2 (boxMatrixVal U)|) :=
      (continuous_of_amb
        ((continuous_const.mul (contDiff_boxGammaAmb hS2 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuous).mul
          hw2.continuous)
        (fun _ => rfl)).abs
    have hB_c : Continuous (fun U : FiniteBoxConfig N Λ =>
        |A0 (boxMatrixVal U)| + |A1 (boxMatrixVal U)| + |A2 (boxMatrixVal U)|) :=
      (hA0_c.add hA1_c).add hA2_c
    obtain ⟨U_B, _, hmax_B⟩ := isCompact_univ.exists_isMaxOn ⟨fun _ => 1, Set.mem_univ _⟩ hB_c.continuousOn
    refine ⟨(|A0 (boxMatrixVal U_B)| + |A1 (boxMatrixVal U_B)| + |A2 (boxMatrixVal U_B)|) + 1, by positivity,
      fun U => ?_⟩
    have hle : |A0 (boxMatrixVal U)| + |A1 (boxMatrixVal U)| + |A2 (boxMatrixVal U)| ≤
        |A0 (boxMatrixVal U_B)| + |A1 (boxMatrixVal U_B)| + |A2 (boxMatrixVal U_B)| :=
      hmax_B (Set.mem_univ U)
    linarith
  -- Choose `K : ℕ` large enough that `2 * M < K` and `M^j / j! < ε / (2 * B)` for `j ≥ K`
  obtain ⟨K, hK0, hK1⟩ : ∃ K : ℕ,
      (∀ j : ℕ, K ≤ j → M ^ j / (j.factorial : ℝ) < ε / (2 * B)) ∧ 2 * M < (K : ℝ) := by
    have htend : Tendsto (fun k : ℕ => M ^ k / (k.factorial : ℝ)) atTop (nhds 0) :=
      FloorSemiring.tendsto_pow_div_factorial_atTop M
    have hlt_ev : ∀ᶠ k : ℕ in atTop, M ^ k / (k.factorial : ℝ) < ε / (2 * B) :=
      htend.eventually (Iio_mem_nhds (div_pos hε (by positivity)))
    obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hlt_ev
    obtain ⟨K1, hK1⟩ := exists_nat_gt (2 * M)
    refine ⟨max K0 K1, fun j hj => hK0 j ((le_max_left K0 K1).trans hj), ?_⟩
    have hle : (K1 : ℝ) ≤ ((max K0 K1 : ℕ) : ℝ) := by exact_mod_cast le_max_right K0 K1
    linarith
  have h2M_le : ∀ j : ℕ, K ≤ j → M / (j.succ : ℝ) ≤ 1 / 2 := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j.succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    rw [div_le_div_iff₀ hj_pos two_pos]
    have hK_le : (K : ℝ) ≤ (j.succ : ℝ) := by exact_mod_cast (hj.trans (Nat.le_succ j))
    linarith
  have hrem_bound : ∀ j : ℕ, K ≤ j → ∀ U : FiniteBoxConfig N Λ,
      |expTaylorRem j (wilsonActionBox β Λ U / 2)| < ε / B := by
    intro j hj U
    have hb := abs_expTaylorRem_le hM_pos.le (h2M_le j hj) (hS_le U)
    have hlt := hK0 j hj
    calc |expTaylorRem j (wilsonActionBox β Λ U / 2)|
        ≤ M ^ j / (j.factorial : ℝ) * 2 := hb
      _ < (ε / (2 * B)) * 2 := by linarith
      _ = ε / B := by field_simp [hB_pos.ne']
  refine ⟨expTaylorMulPoly N β Λ (K + 2) w, fun U => ?_⟩
  rw [taylor_langevin_diff_eq β Λ lam w K U, abs_neg]
  have hr2 := hrem_bound (K + 2) (by omega) U
  have hr1 := hrem_bound (K + 1) (by omega) U
  have hr0 := hrem_bound K le_rfl U
  calc |expTaylorRem (K + 2) (wilsonActionBox β Λ U / 2) * A0 (boxMatrixVal U) -
        expTaylorRem (K + 1) (wilsonActionBox β Λ U / 2) * A1 (boxMatrixVal U) -
        expTaylorRem K (wilsonActionBox β Λ U / 2) * A2 (boxMatrixVal U)|
      ≤ |expTaylorRem (K + 2) (wilsonActionBox β Λ U / 2) * A0 (boxMatrixVal U) -
          expTaylorRem (K + 1) (wilsonActionBox β Λ U / 2) * A1 (boxMatrixVal U)| +
        |expTaylorRem K (wilsonActionBox β Λ U / 2) * A2 (boxMatrixVal U)| := abs_sub _ _
    _ ≤ |expTaylorRem (K + 2) (wilsonActionBox β Λ U / 2) * A0 (boxMatrixVal U)| +
        |expTaylorRem (K + 1) (wilsonActionBox β Λ U / 2) * A1 (boxMatrixVal U)| +
        |expTaylorRem K (wilsonActionBox β Λ U / 2) * A2 (boxMatrixVal U)| :=
          add_le_add (abs_sub _ _) le_rfl
    _ = |expTaylorRem (K + 2) (wilsonActionBox β Λ U / 2)| * |A0 (boxMatrixVal U)| +
        |expTaylorRem (K + 1) (wilsonActionBox β Λ U / 2)| * |A1 (boxMatrixVal U)| +
        |expTaylorRem K (wilsonActionBox β Λ U / 2)| * |A2 (boxMatrixVal U)| := by
          rw [abs_mul, abs_mul, abs_mul]
    _ ≤ (ε / B) * |A0 (boxMatrixVal U)| + (ε / B) * |A1 (boxMatrixVal U)| +
        (ε / B) * |A2 (boxMatrixVal U)| := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_right hr2.le (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right hr1.le (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right hr0.le (abs_nonneg _)
    _ = (ε / B) * (|A0 (boxMatrixVal U)| + |A1 (boxMatrixVal U)| + |A2 (boxMatrixVal U)|) := by ring
    _ < (ε / B) * B := mul_lt_mul_of_pos_left (hB_lt U) (div_pos hε hB_pos)
    _ = ε := div_mul_cancel₀ ε hB_pos.ne'

/-- Algebra homomorphism embedding `MvPolynomial (Λ.boxLinks × MatCoord N) ℝ` into
    `C(FiniteBoxConfig N Λ, ℝ)`. -/
def evalBoxPolyAlgHom (N : ℕ) (Λ : SymmetricBox) :
    MvPolynomial (Λ.boxLinks × MatCoord N) ℝ →ₐ[ℝ] C(FiniteBoxConfig N Λ, ℝ) where
  toFun P := ⟨evalProdMvPoly P, continuous_evalProdMvPoly P⟩
  map_one' := by ext U; simp [evalProdMvPoly]
  map_mul' P Q := by ext U; simp [evalProdMvPoly]
  map_zero' := by ext U; simp [evalProdMvPoly]
  map_add' P Q := by ext U; simp [evalProdMvPoly]
  commutes' r := by ext U; simp [evalProdMvPoly, Algebra.algebraMap_eq_smul_one]

/-- Stone–Weierstrass uniform polynomial approximation on `FiniteBoxConfig N Λ`. -/
theorem exists_poly_uniform_approx {N : ℕ} (Λ : SymmetricBox)
    {h : FiniteBoxConfig N Λ → ℝ} (hh : Continuous h) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ,
      ∀ U : FiniteBoxConfig N Λ, |evalProdMvPoly P U - h U| < ε := by
  have hsep : (evalBoxPolyAlgHom N Λ).range.SeparatesPoints := by
    intro U V hne
    have hl : ∃ l : Λ.boxLinks, U l ≠ V l := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨l, hl⟩ := hl
    have hij : ∃ i j : Fin N, (U l).1 i j ≠ (V l).1 i j := by
      by_contra hall; push Not at hall
      apply hl; apply Subtype.ext; ext i j; exact hall i j
    obtain ⟨i, j, hij⟩ := hij
    simp only [Set.mem_image, SetLike.mem_coe, exists_exists_and_eq_and]
    by_cases hre : ((U l).1 i j).re ≠ ((V l).1 i j).re
    · refine ⟨evalBoxPolyAlgHom N Λ (MvPolynomial.X (l, (i, j, false))),
        ⟨MvPolynomial.X (l, (i, j, false)), rfl⟩, ?_⟩
      simpa [evalBoxPolyAlgHom, evalProdMvPoly, matCoordVal] using hre
    · push Not at hre
      have him : ((U l).1 i j).im ≠ ((V l).1 i j).im := fun him =>
        hij (Complex.ext hre him)
      refine ⟨evalBoxPolyAlgHom N Λ (MvPolynomial.X (l, (i, j, true))),
        ⟨MvPolynomial.X (l, (i, j, true)), rfl⟩, ?_⟩
      simpa [evalBoxPolyAlgHom, evalProdMvPoly, matCoordVal] using him
  obtain ⟨⟨f, ⟨P, rfl⟩⟩, hf⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (evalBoxPolyAlgHom N Λ).range hsep h hh ε hε
  refine ⟨P, fun U => ?_⟩
  simpa [evalBoxPolyAlgHom, Real.norm_eq_abs] using hf U

/-- `L²` Minkowski triangle inequality for real continuous functions on any probability measure. -/
lemma sqrt_integral_add_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) (hfg : Integrable (fun x => f x * g x) μ) :
    Real.sqrt (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) + Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have ha : 0 ≤ ∫ x, (f x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hc : 0 ≤ ∫ x, (g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hcs : ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
    refine le_sqrt_mul_sqrt_of_quadratic_nonneg ha hc fun t => ?_
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * (f x) ^ 2 - (2 * t) * (f x * g x)) + (g x) ^ 2 := by
      funext x; ring
    have hi1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := hf2.const_mul (t ^ 2)
    have hi2 : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul (2 * t)
    have hi12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 - (2 * t) * (f x * g x)) μ := hi1.sub hi2
    rw [hexp, integral_add hi12 hg2, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hexp : (fun x => (f x + g x) ^ 2) = fun x => ((f x) ^ 2 + 2 * (f x * g x)) + (g x) ^ 2 := by
    funext x; ring
  have hsum : ∫ x, (f x + g x) ^ 2 ∂μ =
      (∫ x, (f x) ^ 2 ∂μ) + 2 * (∫ x, f x * g x ∂μ) + (∫ x, (g x) ^ 2 ∂μ) := by
    have hi2 : Integrable (fun x => 2 * (f x * g x)) μ := hfg.const_mul 2
    have hi12 : Integrable (fun x => (f x) ^ 2 + 2 * (f x * g x)) μ := hf2.add hi2
    rw [hexp, integral_add hi12 hg2, integral_add hf2 hi2, integral_const_mul]
  have hsq : ∫ x, (f x + g x) ^ 2 ∂μ ≤
      (Real.sqrt (∫ x, (f x) ^ 2 ∂μ) + Real.sqrt (∫ x, (g x) ^ 2 ∂μ)) ^ 2 := by
    rw [hsum, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hc]
    linarith
  calc Real.sqrt (∫ x, (f x + g x) ^ 2 ∂μ)
      ≤ Real.sqrt ((Real.sqrt (∫ x, (f x) ^ 2 ∂μ) + Real.sqrt (∫ x, (g x) ^ 2 ∂μ)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∫ x, (f x) ^ 2 ∂μ) + Real.sqrt (∫ x, (g x) ^ 2 ∂μ) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) (hfg : Integrable (fun x => f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hpos : ∫ x, f x * g x ∂μ ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
    refine le_sqrt_mul_sqrt_of_quadratic_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _) fun t => ?_
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * (f x) ^ 2 - (2 * t) * (f x * g x)) + (g x) ^ 2 := by
      funext x; ring
    have hi1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := hf2.const_mul (t ^ 2)
    have hi2 : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul (2 * t)
    have hi12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 - (2 * t) * (f x * g x)) μ := hi1.sub hi2
    rw [hexp, integral_add hi12 hg2, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hneg : -(∫ x, f x * g x ∂μ) ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
    refine le_sqrt_mul_sqrt_of_quadratic_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _) fun t => ?_
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => (t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) + (g x) ^ 2 := by
      funext x; ring
    have hi1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := hf2.const_mul (t ^ 2)
    have hi2 : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul (2 * t)
    have hi12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) μ := hi1.add hi2
    rw [hexp, integral_add hi12 hg2, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  exact abs_le.mpr ⟨by linarith, hpos⟩

set_option maxHeartbeats 1600000 in
/-- **Density of `Range((λ₀ - L_{Λ,β})|_𝒫)` in `L²(μ_{Λ,β})`** at `λ₀ = M_V + 1` via
    ground-state conjugation, telescoping Neumann series, Stone–Weierstrass, and Taylor `exp`. -/
theorem exists_poly_shifted_langevin_approx {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (h : FiniteBoxConfig N Λ → ℝ), Continuous h →
      ∀ (ε : ℝ), 0 < ε →
        ∃ p : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ,
          Real.sqrt (∫ U, ((lam₀ * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) -
            h U) ^ 2 ∂(boxWilsonMeasure N β Λ)) < ε := by
  let V_poly := wilsonSchrodingerPotPoly N β Λ
  have hV_cont : Continuous (fun U : FiniteBoxConfig N Λ => |evalProdMvPoly V_poly U|) :=
    (continuous_evalProdMvPoly V_poly).abs
  obtain ⟨U_V, _, hmax_V⟩ := isCompact_univ.exists_isMaxOn ⟨fun _ => 1, Set.mem_univ _⟩ hV_cont.continuousOn
  set M_V := |evalProdMvPoly V_poly U_V|
  have hM_V_nn : 0 ≤ M_V := abs_nonneg _
  have hV_le : ∀ U : FiniteBoxConfig N Λ, |evalProdMvPoly V_poly U| ≤ M_V :=
    fun U => hmax_V (Set.mem_univ U)
  set lam₀ := M_V + 1
  have hlam₀_pos : 0 < lam₀ := by positivity
  refine ⟨lam₀, hlam₀_pos, fun h hh ε hε => ?_⟩
  set Z := boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ
  have hZpos : 0 < Z := boxWilsonPartitionFn_pos N β Λ
  -- Step A: Stone–Weierstrass approximation of `e^{-S_W/2} h`
  have hS_cont : Continuous (wilsonActionBox (N := N) β Λ) :=
    continuous_of_amb (contDiff_wilsonActionAmb β Λ 0).continuous
      (fun U => (wilsonActionAmb_boxMatrixVal β Λ U).symm)
  have hscaled_cont : Continuous (fun U => Real.exp (-(wilsonActionBox β Λ U / 2)) * h U) :=
    (Real.continuous_exp.comp (hS_cont.div_const 2).neg).mul hh
  have hδ1_pos : 0 < (ε / 3) * Real.sqrt Z := by positivity
  obtain ⟨g0, hg0⟩ := exists_poly_uniform_approx Λ hscaled_cont hδ1_pos
  have hA_bound : Real.sqrt (∫ U, (Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly g0 U - h U) ^ 2
      ∂(boxWilsonMeasure N β Λ)) < ε / 3 := by
    rw [integral_boxWilsonMeasure_eq]
    have hpt_eq : ∀ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U * (Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly g0 U - h U) ^ 2 =
          (evalProdMvPoly g0 U - Real.exp (-(wilsonActionBox β Λ U / 2)) * h U) ^ 2 := by
      intro U
      have hexp_split : boxWilsonWeight β Λ U =
          (Real.exp (-(wilsonActionBox β Λ U / 2))) ^ 2 := by
        unfold boxWilsonWeight wilsonActionBox
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hcancel : Real.exp (-(wilsonActionBox β Λ U / 2)) * Real.exp (wilsonActionBox β Λ U / 2) = 1 := by
        rw [← Real.exp_add]; simp
      rw [hexp_split, ← mul_pow]
      congr 1
      calc Real.exp (-(wilsonActionBox β Λ U / 2)) *
            (Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly g0 U - h U)
          = (Real.exp (-(wilsonActionBox β Λ U / 2)) * Real.exp (wilsonActionBox β Λ U / 2)) *
              evalProdMvPoly g0 U - Real.exp (-(wilsonActionBox β Λ U / 2)) * h U := by ring
        _ = evalProdMvPoly g0 U - Real.exp (-(wilsonActionBox β Λ U / 2)) * h U := by rw [hcancel, one_mul]
    simp_rw [hpt_eq]
    have hlt_sq : ∫ U, (evalProdMvPoly g0 U - Real.exp (-(wilsonActionBox β Λ U / 2)) * h U) ^ 2
        ∂(boxHaarMeasure N Λ) < ((ε / 3) * Real.sqrt Z) ^ 2 := by
      -- Since `|...| < (ε/3) √Z` on compact nonempty space, its max is strictly `< (ε/3) √Z`
      have hcont_d : Continuous (fun U => (evalProdMvPoly g0 U - Real.exp (-(wilsonActionBox β Λ U / 2)) * h U) ^ 2) :=
        ((continuous_evalProdMvPoly g0).sub hscaled_cont).pow 2
      obtain ⟨U0, _, hmax0⟩ := isCompact_univ.exists_isMaxOn ⟨fun _ => 1, Set.mem_univ _⟩ hcont_d.continuousOn
      have hle_max : ∫ U, (evalProdMvPoly g0 U - Real.exp (-(wilsonActionBox β Λ U / 2)) * h U) ^ 2
          ∂(boxHaarMeasure N Λ) ≤
          (evalProdMvPoly g0 U0 - Real.exp (-(wilsonActionBox β Λ U0 / 2)) * h U0) ^ 2 := by
        have hm := integral_mono (integrable_of_continuous_prod hcont_d)
          (integrable_const (μ := boxHaarMeasure N Λ) _)
          (fun U => hmax0 (Set.mem_univ U))
        simpa [integral_const] using hm
      have hU0_lt : (evalProdMvPoly g0 U0 - Real.exp (-(wilsonActionBox β Λ U0 / 2)) * h U0) ^ 2 <
          ((ε / 3) * Real.sqrt Z) ^ 2 := by
        rw [← sq_abs]
        exact pow_lt_pow_left₀ (hg0 U0) (abs_nonneg _) two_ne_zero
      exact lt_of_le_of_lt hle_max hU0_lt
    have hprod_lt : Z⁻¹ * ∫ U, (evalProdMvPoly g0 U - Real.exp (-(wilsonActionBox β Λ U / 2)) * h U) ^ 2
        ∂(boxHaarMeasure N Λ) < (ε / 3) ^ 2 := by
      calc Z⁻¹ * _ < Z⁻¹ * ((ε / 3) * Real.sqrt Z) ^ 2 :=
            mul_lt_mul_of_pos_left hlt_sq (inv_pos.mpr hZpos)
        _ = (ε / 3) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hZpos.le]; field_simp [hZpos.ne']
    calc Real.sqrt (Z⁻¹ * _) < Real.sqrt ((ε / 3) ^ 2) :=
          Real.sqrt_lt_sqrt (mul_nonneg (inv_nonneg.mpr hZpos.le) (integral_nonneg fun _ => sq_nonneg _)) hprod_lt
      _ = ε / 3 := Real.sqrt_sq (by positivity)
  -- Step B: Finite telescoping Neumann series in `MvPolynomial`
  let invStep : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ → MvPolynomial (Λ.boxLinks × MatCoord N) ℝ :=
    fun g => (exists_poly_shifted_laplacian_inv Λ hlam₀_pos g).choose
  have hinv_eq : ∀ g U, lam₀ * evalProdMvPoly (invStep g) U -
      boxLaplacian N Λ (evalProdMvPoly (invStep g)) U = evalProdMvPoly g U :=
    fun g => (exists_poly_shifted_laplacian_inv Λ hlam₀_pos g).choose_spec.2.1
  have hinv_norm : ∀ g,
      ∫ U, (evalProdMvPoly (invStep g) U) ^ 2 ∂(boxHaarMeasure N Λ) ≤
        lam₀⁻¹ ^ 2 * ∫ U, (evalProdMvPoly g U) ^ 2 ∂(boxHaarMeasure N Λ) :=
    fun g => (exists_poly_shifted_laplacian_inv Λ hlam₀_pos g).choose_spec.2.2
  let gSeq : ℕ → MvPolynomial (Λ.boxLinks × MatCoord N) ℝ :=
    Nat.rec g0 (fun _ prev => -(V_poly * invStep prev))
  set q := M_V / lam₀
  have hq_nn : 0 ≤ q := div_nonneg hM_V_nn hlam₀_pos.le
  have hq_lt : q < 1 := (div_lt_one hlam₀_pos).mpr (by dsimp only [lam₀]; linarith)
  have hgSeq_bound : ∀ m : ℕ,
      ∫ U, (evalProdMvPoly (gSeq m) U) ^ 2 ∂(boxHaarMeasure N Λ) ≤
        (q ^ 2) ^ m * ∫ U, (evalProdMvPoly g0 U) ^ 2 ∂(boxHaarMeasure N Λ) := by
    intro m
    induction m with
    | zero => simp [gSeq]
    | succ k ih =>
        have hstep_pt : ∀ U, (evalProdMvPoly (gSeq (k + 1)) U) ^ 2 ≤
            M_V ^ 2 * (evalProdMvPoly (invStep (gSeq k)) U) ^ 2 := by
          intro U
          have heq : evalProdMvPoly (gSeq (k + 1)) U =
              -(evalProdMvPoly V_poly U * evalProdMvPoly (invStep (gSeq k)) U) := by
            simp [gSeq, evalProdMvPoly]
          rw [heq, neg_sq, mul_pow]
          have hVs : (evalProdMvPoly V_poly U) ^ 2 ≤ M_V ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hV_le U) 2
          exact mul_le_mul_of_nonneg_right hVs (sq_nonneg _)
        have h1 : ∫ U, (evalProdMvPoly (gSeq (k + 1)) U) ^ 2 ∂(boxHaarMeasure N Λ) ≤
            M_V ^ 2 * ∫ U, (evalProdMvPoly (invStep (gSeq k)) U) ^ 2 ∂(boxHaarMeasure N Λ) := by
          rw [← integral_const_mul]
          exact integral_mono (integrable_of_continuous_prod ((continuous_evalProdMvPoly _).pow 2))
            (integrable_of_continuous_prod (continuous_const.mul ((continuous_evalProdMvPoly _).pow 2)))
            hstep_pt
        have h2 := mul_le_mul_of_nonneg_left (hinv_norm (gSeq k)) (sq_nonneg M_V)
        have h3 : M_V ^ 2 * lam₀⁻¹ ^ 2 = q ^ 2 := by
          dsimp only [q]; rw [div_eq_mul_inv, mul_pow]
        calc ∫ U, (evalProdMvPoly (gSeq (k + 1)) U) ^ 2 ∂(boxHaarMeasure N Λ)
            ≤ M_V ^ 2 * (lam₀⁻¹ ^ 2 * ∫ U, (evalProdMvPoly (gSeq k) U) ^ 2 ∂(boxHaarMeasure N Λ)) :=
              h1.trans h2
          _ = q ^ 2 * ∫ U, (evalProdMvPoly (gSeq k) U) ^ 2 ∂(boxHaarMeasure N Λ) := by
              rw [← mul_assoc, h3]
          _ ≤ q ^ 2 * ((q ^ 2) ^ k * ∫ U, (evalProdMvPoly g0 U) ^ 2 ∂(boxHaarMeasure N Λ)) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg q)
          _ = (q ^ 2) ^ (k + 1) * ∫ U, (evalProdMvPoly g0 U) ^ 2 ∂(boxHaarMeasure N Λ) := by
              rw [pow_succ']; ring
  -- Choose `m` so `Z⁻¹ * (q^2)^m * ∫ g0² < (ε/3)²`
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have htend_q : Tendsto (fun m : ℕ => Z⁻¹ * ((q ^ 2) ^ m *
      ∫ U, (evalProdMvPoly g0 U) ^ 2 ∂(boxHaarMeasure N Λ))) atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hq2_nn hq2_lt
    simpa using (h0.mul_const (∫ U, (evalProdMvPoly g0 U) ^ 2 ∂(boxHaarMeasure N Λ))).const_mul Z⁻¹
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (htend_q.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (ε / 3) ^ 2)))
  specialize hm m le_rfl
  let w_m : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ :=
    ∑ j ∈ Finset.range m, invStep (gSeq j)
  -- Telescoping pointwise identity: `(λ₀ - Δ + V_W) w_m = g0 - gSeq m`
  have htelescope : ∀ U : FiniteBoxConfig N Λ,
      lam₀ * evalProdMvPoly w_m U - boxLaplacian N Λ (evalProdMvPoly w_m) U +
        evalProdMvPoly V_poly U * evalProdMvPoly w_m U =
      evalProdMvPoly g0 U - evalProdMvPoly (gSeq m) U := by
    intro U
    have hlap_sum : boxLaplacian N Λ (evalProdMvPoly w_m) U =
        ∑ j ∈ Finset.range m, boxLaplacian N Λ (evalProdMvPoly (invStep (gSeq j))) U := by
      rw [boxLaplacian_evalProdMvPoly]
      have hderiv_sum : ∀ (l : Λ.boxLinks) (a : GellMannIndex N) (s : Finset ℕ)
          (f : ℕ → MvPolynomial (Λ.boxLinks × MatCoord N) ℝ),
          prodPolyLeftDeriv l a (∑ j ∈ s, f j) = ∑ j ∈ s, prodPolyLeftDeriv l a (f j) := by
        intro l a s f
        unfold prodPolyLeftDeriv
        simp_rw [map_sum, Finset.sum_mul]
        exact Finset.sum_comm
      have hlap_poly : prodPolyLaplacian w_m = ∑ j ∈ Finset.range m, prodPolyLaplacian (invStep (gSeq j)) := by
        dsimp only [w_m]
        unfold prodPolyLaplacian
        simp_rw [hderiv_sum]
        calc (∑ i : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ j ∈ Finset.range m,
                prodPolyLeftDeriv i a (prodPolyLeftDeriv i a (invStep (gSeq j))))
            = ∑ i : Λ.boxLinks, ∑ j ∈ Finset.range m, ∑ a : GellMannIndex N,
                prodPolyLeftDeriv i a (prodPolyLeftDeriv i a (invStep (gSeq j))) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ j ∈ Finset.range m, ∑ i : Λ.boxLinks, ∑ a : GellMannIndex N,
                prodPolyLeftDeriv i a (prodPolyLeftDeriv i a (invStep (gSeq j))) := Finset.sum_comm
      rw [hlap_poly]
      simp_rw [boxLaplacian_evalProdMvPoly, evalProdMvPoly, map_sum]
    have hev_w : evalProdMvPoly w_m U = ∑ j ∈ Finset.range m, evalProdMvPoly (invStep (gSeq j)) U := by
      simp [w_m, evalProdMvPoly]
    rw [hlap_sum, hev_w, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hterm : ∀ j : ℕ,
        lam₀ * evalProdMvPoly (invStep (gSeq j)) U -
          boxLaplacian N Λ (evalProdMvPoly (invStep (gSeq j))) U +
          evalProdMvPoly V_poly U * evalProdMvPoly (invStep (gSeq j)) U =
        evalProdMvPoly (gSeq j) U - evalProdMvPoly (gSeq (j + 1)) U := by
      intro j
      rw [hinv_eq (gSeq j) U]
      have hnext : evalProdMvPoly (gSeq (j + 1)) U =
          -(evalProdMvPoly V_poly U * evalProdMvPoly (invStep (gSeq j)) U) := by
        simp [gSeq, evalProdMvPoly]
      rw [hnext]; ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun j => evalProdMvPoly (gSeq j) U) m]
    rfl
  let v_fun : FiniteBoxConfig N Λ → ℝ := fun U => Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly w_m U
  have hB_bound : Real.sqrt (∫ U, ((lam₀ * v_fun U - wilsonLangevinOp β Λ v_fun U) -
      Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly g0 U) ^ 2 ∂(boxWilsonMeasure N β Λ)) < ε / 3 := by
    have hpt : ∀ U : FiniteBoxConfig N Λ,
        (lam₀ * v_fun U - wilsonLangevinOp β Λ v_fun U) -
          Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly g0 U =
        -(Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly (gSeq m) U) := by
      intro U
      have hconj := schrodinger_conj_wilsonLangevin β Λ w_m U
      have htel := htelescope U
      dsimp only [v_fun, V_poly] at hconj htel ⊢
      calc lam₀ * (Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly w_m U) -
            wilsonLangevinOp β Λ (fun V => Real.exp (wilsonActionBox β Λ V / 2) * evalProdMvPoly w_m V) U -
            Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly g0 U
          = lam₀ * (Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly w_m U) +
            (-wilsonLangevinOp β Λ (fun V => Real.exp (wilsonActionBox β Λ V / 2) * evalProdMvPoly w_m V) U) -
            Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly g0 U := by ring
        _ = Real.exp (wilsonActionBox β Λ U / 2) *
              (lam₀ * evalProdMvPoly w_m U - boxLaplacian N Λ (evalProdMvPoly w_m) U +
                evalProdMvPoly (wilsonSchrodingerPotPoly N β Λ) U * evalProdMvPoly w_m U -
                evalProdMvPoly g0 U) := by rw [hconj]; ring
        _ = Real.exp (wilsonActionBox β Λ U / 2) * (-evalProdMvPoly (gSeq m) U) := by
              rw [htel]; ring
        _ = -(Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly (gSeq m) U) := by ring
    simp_rw [hpt, neg_sq]
    rw [integral_boxWilsonMeasure_eq]
    have hcancel : ∀ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U * (Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly (gSeq m) U) ^ 2 =
        (evalProdMvPoly (gSeq m) U) ^ 2 := by
      intro U
      rw [mul_pow, ← mul_assoc]
      have h1 : boxWilsonWeight β Λ U * (Real.exp (wilsonActionBox β Λ U / 2)) ^ 2 = 1 := by
        unfold boxWilsonWeight wilsonActionBox
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        have h0 : -wilsonAction β Λ.boxPlaquettes (extendBoxConfig U) +
            (2 : ℕ) * (wilsonAction β Λ.boxPlaquettes (extendBoxConfig U) / 2) = 0 := by
          push_cast; ring
        rw [h0, Real.exp_zero]
      rw [h1, one_mul]
    simp_rw [hcancel]
    have hle := (mul_le_mul_of_nonneg_left (hgSeq_bound m) (inv_nonneg.mpr hZpos.le)).trans_lt hm
    calc Real.sqrt (Z⁻¹ * _) < Real.sqrt ((ε / 3) ^ 2) :=
          Real.sqrt_lt_sqrt (mul_nonneg (inv_nonneg.mpr hZpos.le) (integral_nonneg fun _ => sq_nonneg _)) hle
      _ = ε / 3 := Real.sqrt_sq (by positivity)
  -- Step C: `C²` Taylor approximation of `e^{S_W/2} w_m`
  obtain ⟨p, hp⟩ := exists_poly_taylor_langevin_approx β Λ lam₀ w_m (show 0 < ε / 3 by positivity)
  have hS2 := contDiff_wilsonActionAmb (N := N) β Λ 2
  have hLp_c : Continuous (wilsonLangevinOp β Λ (evalProdMvPoly p)) :=
    continuous_of_amb (contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 p)
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
      (fun U => wilsonLangevinOp_eq_amb β (contDiff_evalProdMvPolyAmb 2 p) (fun _ => rfl) U)
  have hv2 : ContDiff ℝ 2 (fun V => Real.exp (wilsonActionAmb β Λ V / 2) * evalProdMvPolyAmb w_m V) :=
    (Real.contDiff_exp.comp (hS2.div_const 2)).mul (contDiff_evalProdMvPolyAmb 2 w_m)
  have hLv_c : Continuous (wilsonLangevinOp β Λ v_fun) :=
    continuous_of_amb (contDiff_langevinAmb hS2 hv2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
      (fun U => wilsonLangevinOp_eq_amb β hv2 (fun V => by
        dsimp only [v_fun]; rw [wilsonActionAmb_boxMatrixVal]; rfl) U)
  have hC_bound : Real.sqrt (∫ U, ((lam₀ * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) -
      (lam₀ * v_fun U - wilsonLangevinOp β Λ v_fun U)) ^ 2 ∂(boxWilsonMeasure N β Λ)) < ε / 3 := by
    have hdiff_c : Continuous (fun U =>
        ((lam₀ * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) -
          (lam₀ * v_fun U - wilsonLangevinOp β Λ v_fun U)) ^ 2) :=
      (((continuous_const.mul (continuous_evalProdMvPoly p)).sub hLp_c).sub
        ((continuous_const.mul ((Real.continuous_exp.comp (hS_cont.div_const 2)).mul
          (continuous_evalProdMvPoly w_m))).sub hLv_c)).pow 2
    obtain ⟨U0, _, hmax0⟩ := isCompact_univ.exists_isMaxOn ⟨fun _ => 1, Set.mem_univ _⟩ hdiff_c.continuousOn
    have hle : ∫ U, ((lam₀ * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) -
        (lam₀ * v_fun U - wilsonLangevinOp β Λ v_fun U)) ^ 2 ∂(boxWilsonMeasure N β Λ) ≤
        ((lam₀ * evalProdMvPoly p U0 - wilsonLangevinOp β Λ (evalProdMvPoly p) U0) -
          (lam₀ * v_fun U0 - wilsonLangevinOp β Λ v_fun U0)) ^ 2 := by
      have hm := integral_mono (integrable_of_continuous_prod (μ := boxWilsonMeasure N β Λ) hdiff_c)
        (integrable_const (μ := boxWilsonMeasure N β Λ) _)
        (fun U => hmax0 (Set.mem_univ U))
      simpa [integral_const] using hm
    have hlt : ((lam₀ * evalProdMvPoly p U0 - wilsonLangevinOp β Λ (evalProdMvPoly p) U0) -
        (lam₀ * v_fun U0 - wilsonLangevinOp β Λ v_fun U0)) ^ 2 < (ε / 3) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ (hp U0) (abs_nonneg _) two_ne_zero
    calc Real.sqrt _ < Real.sqrt ((ε / 3) ^ 2) :=
          Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) (lt_of_le_of_lt hle hlt)
      _ = ε / 3 := Real.sqrt_sq (by positivity)
  -- Combine Steps A, B, C via L² Minkowski triangle inequality
  refine ⟨p, ?_⟩
  let d1 : FiniteBoxConfig N Λ → ℝ := fun U =>
    (lam₀ * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) -
      (lam₀ * v_fun U - wilsonLangevinOp β Λ v_fun U)
  let d2 : FiniteBoxConfig N Λ → ℝ := fun U =>
    (lam₀ * v_fun U - wilsonLangevinOp β Λ v_fun U) -
      Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly g0 U
  let d3 : FiniteBoxConfig N Λ → ℝ := fun U =>
    Real.exp (wilsonActionBox β Λ U / 2) * evalProdMvPoly g0 U - h U
  have hd1_c : Continuous d1 :=
    ((continuous_const.mul (continuous_evalProdMvPoly p)).sub hLp_c).sub
      ((continuous_const.mul ((Real.continuous_exp.comp (hS_cont.div_const 2)).mul
        (continuous_evalProdMvPoly w_m))).sub hLv_c)
  have hd2_c : Continuous d2 :=
    ((continuous_const.mul ((Real.continuous_exp.comp (hS_cont.div_const 2)).mul
      (continuous_evalProdMvPoly w_m))).sub hLv_c).sub
      ((Real.continuous_exp.comp (hS_cont.div_const 2)).mul (continuous_evalProdMvPoly g0))
  have hd3_c : Continuous d3 :=
    ((Real.continuous_exp.comp (hS_cont.div_const 2)).mul (continuous_evalProdMvPoly g0)).sub hh
  have hsum_eq : (fun U => ((lam₀ * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) - h U) ^ 2) =
      fun U => ((d1 U + d2 U) + d3 U) ^ 2 := by
    funext U; dsimp only [d1, d2, d3]; ring
  rw [hsum_eq]
  have htri1 := sqrt_integral_add_sq_le (μ := boxWilsonMeasure N β Λ)
    (f := fun U => d1 U + d2 U) (g := d3)
    (integrable_of_continuous_prod ((hd1_c.add hd2_c).pow 2))
    (integrable_of_continuous_prod (hd3_c.pow 2))
    (integrable_of_continuous_prod ((hd1_c.add hd2_c).mul hd3_c))
  have htri2 := sqrt_integral_add_sq_le (μ := boxWilsonMeasure N β Λ)
    (integrable_of_continuous_prod (hd1_c.pow 2))
    (integrable_of_continuous_prod (hd2_c.pow 2))
    (integrable_of_continuous_prod (hd1_c.mul hd2_c))
  linarith

/-- Mean-zero projection for `(λ₀ - L_{Λ,β})`: if `E[h] = 0`, we may take `u` to also have `E[u] = 0`. -/
lemma exists_meanZero_poly_shifted_langevin_approx {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (happrox : ∀ (h : FiniteBoxConfig N Λ → ℝ), Continuous h → ∀ ε : ℝ, 0 < ε →
      ∃ p : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ,
        Real.sqrt (∫ U, ((lam₀ * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) -
          h U) ^ 2 ∂(boxWilsonMeasure N β Λ)) < ε)
    {h : FiniteBoxConfig N Λ → ℝ} (hh : Continuous h)
    (hmean : ∫ U, h U ∂(boxWilsonMeasure N β Λ) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ,
      (∫ U, evalProdMvPoly u U ∂(boxWilsonMeasure N β Λ) = 0) ∧
      Real.sqrt (∫ U, ((lam₀ * evalProdMvPoly u U - wilsonLangevinOp β Λ (evalProdMvPoly u) U) -
        h U) ^ 2 ∂(boxWilsonMeasure N β Λ)) < ε := by
  obtain ⟨p, hp⟩ := happrox h hh ε hε
  set c := ∫ U, evalProdMvPoly p U ∂(boxWilsonMeasure N β Λ)
  let u := p - MvPolynomial.C c
  have hu_ev : ∀ U, evalProdMvPoly u U = evalProdMvPoly p U - c := fun U => by
    simp [u, evalProdMvPoly]
  have hu_mean : ∫ U, evalProdMvPoly u U ∂(boxWilsonMeasure N β Λ) = 0 := by
    simp_rw [hu_ev]
    rw [integral_sub (integrable_of_continuous_prod (continuous_evalProdMvPoly p)) (integrable_const c),
      integral_const]
    simp [c]
  have hLu_eq : ∀ U, wilsonLangevinOp β Λ (evalProdMvPoly u) U =
      wilsonLangevinOp β Λ (evalProdMvPoly p) U := by
    intro U
    have hD : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
        WilsonHessianBakryEmery.boxDeriv Λ l a (evalProdMvPoly u) =
          WilsonHessianBakryEmery.boxDeriv Λ l a (evalProdMvPoly p) := by
      intro l a; funext V
      rw [boxDeriv_evalProdMvPoly, boxDeriv_evalProdMvPoly]
      have hsub : prodPolyLeftDeriv l a u = prodPolyLeftDeriv l a p := by
        unfold prodPolyLeftDeriv u
        simp_rw [map_sub, MvPolynomial.pderiv_C, sub_zero]
      rw [hsub]
    unfold wilsonLangevinOp boxLaplacian boxGammaBilin
    simp_rw [hD]
  -- Pythagoras: `∫ (r_u)² + (lam₀ * c)² = ∫ (r_p)²` since `∫ r_u = 0`
  let r_u : FiniteBoxConfig N Λ → ℝ := fun U =>
    (lam₀ * evalProdMvPoly u U - wilsonLangevinOp β Λ (evalProdMvPoly u) U) - h U
  have hS2 := contDiff_wilsonActionAmb (N := N) β Λ 2
  have hLu_c : Continuous (wilsonLangevinOp β Λ (evalProdMvPoly u)) :=
    continuous_of_amb (contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 u)
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
      (fun U => wilsonLangevinOp_eq_amb β (contDiff_evalProdMvPolyAmb 2 u) (fun _ => rfl) U)
  have hru_c : Continuous r_u :=
    ((continuous_const.mul (continuous_evalProdMvPoly u)).sub hLu_c).sub hh
  have hru_mean : ∫ U, r_u U ∂(boxWilsonMeasure N β Λ) = 0 := by
    dsimp only [r_u]
    have hi1 : Integrable (fun U : FiniteBoxConfig N Λ => lam₀ * evalProdMvPoly u U) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod (continuous_const.mul (continuous_evalProdMvPoly u))
    have hi2 : Integrable (fun U : FiniteBoxConfig N Λ => wilsonLangevinOp β Λ (evalProdMvPoly u) U)
        (boxWilsonMeasure N β Λ) := integrable_of_continuous_prod hLu_c
    have hi12 : Integrable (fun U : FiniteBoxConfig N Λ =>
        lam₀ * evalProdMvPoly u U - wilsonLangevinOp β Λ (evalProdMvPoly u) U) (boxWilsonMeasure N β Λ) :=
      hi1.sub hi2
    rw [integral_sub hi12 (integrable_of_continuous_prod hh),
      integral_sub hi1 hi2,
      integral_const_mul, hu_mean,
      integral_boxWilsonMeasure_wilsonLangevinOp_eq_zero β Λ (isBoxC3_to_isBoxC2 (isBoxC3_evalProdMvPoly u)),
      hmean]
    ring
  have hpyth : ∫ U, ((lam₀ * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) - h U) ^ 2
      ∂(boxWilsonMeasure N β Λ) =
      (∫ U, (r_u U) ^ 2 ∂(boxWilsonMeasure N β Λ)) + (lam₀ * c) ^ 2 := by
    have hpt : (fun U => ((lam₀ * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) - h U) ^ 2) =
        fun U => ((r_u U) ^ 2 + (2 * (lam₀ * c)) * r_u U) + (lam₀ * c) ^ 2 := by
      funext U; dsimp only [r_u]; rw [hu_ev, hLu_eq]; ring
    have hi1 : Integrable (fun U : FiniteBoxConfig N Λ => (r_u U) ^ 2) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod (hru_c.pow 2)
    have hi2 : Integrable (fun U : FiniteBoxConfig N Λ => (2 * (lam₀ * c)) * r_u U) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod (continuous_const.mul hru_c)
    have hi12 : Integrable (fun U : FiniteBoxConfig N Λ => (r_u U) ^ 2 + (2 * (lam₀ * c)) * r_u U)
        (boxWilsonMeasure N β Λ) := hi1.add hi2
    rw [hpt, integral_add hi12 (integrable_const (μ := boxWilsonMeasure N β Λ) _),
      integral_add hi1 hi2, integral_const_mul, hru_mean, integral_const]
    simp
  have hle : ∫ U, (r_u U) ^ 2 ∂(boxWilsonMeasure N β Λ) ≤
      ∫ U, ((lam₀ * evalProdMvPoly p U - wilsonLangevinOp β Λ (evalProdMvPoly p) U) - h U) ^ 2
        ∂(boxWilsonMeasure N β Λ) := by
    rw [hpyth]; linarith [sq_nonneg (lam₀ * c)]
  refine ⟨u, hu_mean, lt_of_le_of_lt (Real.sqrt_le_sqrt hle) hp⟩

set_option maxHeartbeats 1200000 in
/-- **Theorem 3.4 (Unconditional Polynomial Core Density of `Range(-L_{Λ,β}|_𝒫)` for ALL `β ≥ 0`)**:
    For every `N ≥ 2`, `Λ : SymmetricBox`, `β ≥ 0`, every continuous mean-zero observable `f`,
    and every `ε > 0`, there exist `d : ℕ` and `v : BoxPolyDegLe N Λ d` with
    `∫ (-L_{Λ,β}(evalBoxPoly v) - f)² dμ_{Λ,β} < ε²`. -/
theorem exists_poly_langevin_approx {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ} (hβ : 0 ≤ β)
    {f : FiniteBoxConfig N Λ → ℝ} (hf : Continuous f)
    (hf_mean : ∫ U, f U ∂(boxWilsonMeasure N β Λ) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (v : BoxPolyDegLe N Λ d),
      ∫ U : FiniteBoxConfig N Λ,
        (-wilsonLangevinOp β Λ (evalBoxPoly v) U - f U) ^ 2 ∂(boxWilsonMeasure N β Λ) < ε ^ 2 := by
  obtain ⟨lam₀, hlam₀, happrox⟩ := exists_poly_shifted_langevin_approx (N := N) β Λ
  -- Holley–Stroock spectral gap `ρ_HS > 0` for all `β ≥ 0`
  set C_HS := Real.exp (2 * β * (Λ.boxPlaquettes.card : ℝ)) *
    (4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1)))
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hCHS_pos : 0 < C_HS := by
    dsimp only [C_HS]
    refine mul_pos (Real.exp_pos _) (div_pos ?_ ?_) <;> nlinarith
  set rho := C_HS⁻¹
  have hrho_pos : 0 < rho := inv_pos.mpr hCHS_pos
  set q₀ := lam₀ / (lam₀ + rho)
  have hq₀_pos : 0 < q₀ := div_pos hlam₀ (by linarith)
  have hq₀_lt : q₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  -- Contraction estimate on mean-zero polynomials: `‖λ₀ u‖ ≤ q₀ ‖(λ₀ - L) u‖`
  have hcontr : ∀ u : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ,
      (∫ U, evalProdMvPoly u U ∂(boxWilsonMeasure N β Λ) = 0) →
      Real.sqrt (∫ U, (lam₀ * evalProdMvPoly u U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤
        q₀ * Real.sqrt (∫ U, (lam₀ * evalProdMvPoly u U - wilsonLangevinOp β Λ (evalProdMvPoly u) U) ^ 2
          ∂(boxWilsonMeasure N β Λ)) := by
    intro u hu_mean
    let u_sub : BoxPolyDegLe N Λ u.totalDegree := ⟨u, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
    have hhs := wilson_poincare_holley_stroock_poly hN Λ hβ u.totalDegree u_sub
    have hvar_eq : boxWilsonVar N β Λ (evalBoxPoly u_sub) =
        ∫ U, (evalProdMvPoly u U) ^ 2 ∂(boxWilsonMeasure N β Λ) := by
      unfold boxWilsonVar evalBoxPoly
      dsimp only [u_sub]
      simp_rw [hu_mean, sub_zero]
    rw [hvar_eq] at hhs
    have hgam_eq : ∫ U, SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly u_sub) U ∂(boxWilsonMeasure N β Λ) =
        ∫ U, evalProdMvPoly u U * (-wilsonLangevinOp β Λ (evalProdMvPoly u) U) ∂(boxWilsonMeasure N β Λ) := by
      have h := integral_boxWilsonMeasure_boxGammaBilin_intrinsic β Λ (isBoxC1_evalProdMvPoly u)
        (isBoxC3_to_isBoxC2 (isBoxC3_evalProdMvPoly u))
      have heq : (fun U => SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly u_sub) U) =
          fun U => boxGammaBilin N Λ (evalProdMvPoly u) (evalProdMvPoly u) U := by
        funext U; rw [← wilson_boxGamma_eq_tensor_boxGamma]; rfl
      rw [heq, h]
    rw [hgam_eq] at hhs
    have hrho_le : rho * ∫ U, (evalProdMvPoly u U) ^ 2 ∂(boxWilsonMeasure N β Λ) ≤
        ∫ U, evalProdMvPoly u U * (-wilsonLangevinOp β Λ (evalProdMvPoly u) U) ∂(boxWilsonMeasure N β Λ) := by
      have hm := mul_le_mul_of_nonneg_left hhs hrho_pos.le
      have hcancel : rho * (C_HS * ∫ U, evalProdMvPoly u U * (-wilsonLangevinOp β Λ (evalProdMvPoly u) U)
          ∂(boxWilsonMeasure N β Λ)) =
          ∫ U, evalProdMvPoly u U * (-wilsonLangevinOp β Λ (evalProdMvPoly u) U) ∂(boxWilsonMeasure N β Λ) := by
        dsimp only [rho]; field_simp [hCHS_pos.ne']
      linarith
    have hS2 := contDiff_wilsonActionAmb (N := N) β Λ 2
    have hLu_c : Continuous (wilsonLangevinOp β Λ (evalProdMvPoly u)) :=
      continuous_of_amb (contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 u)
        (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
        (fun U => wilsonLangevinOp_eq_amb β (contDiff_evalProdMvPolyAmb 2 u) (fun _ => rfl) U)
    have hcombine : (lam₀ + rho) * ∫ U, (evalProdMvPoly u U) ^ 2 ∂(boxWilsonMeasure N β Λ) ≤
        ∫ U, evalProdMvPoly u U * (lam₀ * evalProdMvPoly u U - wilsonLangevinOp β Λ (evalProdMvPoly u) U)
          ∂(boxWilsonMeasure N β Λ) := by
      have hpt : (fun U => evalProdMvPoly u U * (lam₀ * evalProdMvPoly u U - wilsonLangevinOp β Λ (evalProdMvPoly u) U)) =
          fun U => lam₀ * (evalProdMvPoly u U) ^ 2 + evalProdMvPoly u U * (-wilsonLangevinOp β Λ (evalProdMvPoly u) U) := by
        funext U; ring
      have hi1 : Integrable (fun U : FiniteBoxConfig N Λ => lam₀ * (evalProdMvPoly u U) ^ 2)
          (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod (continuous_const.mul ((continuous_evalProdMvPoly u).pow 2))
      have hi2 : Integrable (fun U : FiniteBoxConfig N Λ =>
          evalProdMvPoly u U * (-wilsonLangevinOp β Λ (evalProdMvPoly u) U)) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod ((continuous_evalProdMvPoly u).mul hLu_c.neg)
      rw [hpt, integral_add hi1 hi2, integral_const_mul]
      linarith
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ := boxWilsonMeasure N β Λ)
      (f := evalProdMvPoly u)
      (g := fun U => lam₀ * evalProdMvPoly u U - wilsonLangevinOp β Λ (evalProdMvPoly u) U)
      (integrable_of_continuous_prod ((continuous_evalProdMvPoly u).pow 2))
      (integrable_of_continuous_prod (((continuous_const.mul (continuous_evalProdMvPoly u)).sub hLu_c).pow 2))
      (integrable_of_continuous_prod ((continuous_evalProdMvPoly u).mul
        ((continuous_const.mul (continuous_evalProdMvPoly u)).sub hLu_c)))
    have hcs' := (le_abs_self _).trans hcs
    set nu := Real.sqrt (∫ U, (evalProdMvPoly u U) ^ 2 ∂(boxWilsonMeasure N β Λ))
    set nLu := Real.sqrt (∫ U, (lam₀ * evalProdMvPoly u U - wilsonLangevinOp β Λ (evalProdMvPoly u) U) ^ 2
      ∂(boxWilsonMeasure N β Λ))
    have hnu_sq : ∫ U, (evalProdMvPoly u U) ^ 2 ∂(boxWilsonMeasure N β Λ) = nu ^ 2 :=
      (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
    have hquad : (lam₀ + rho) * nu ^ 2 ≤ nu * nLu := by
      rw [hnu_sq] at hcombine
      linarith
    have hnu_le : (lam₀ + rho) * nu ≤ nLu := by
      by_cases hnu0 : nu = 0
      · rw [hnu0, mul_zero]; exact Real.sqrt_nonneg _
      · have hnupos : 0 < nu := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnu0)
        nlinarith
    have hscale : Real.sqrt (∫ U, (lam₀ * evalProdMvPoly u U) ^ 2 ∂(boxWilsonMeasure N β Λ)) = lam₀ * nu := by
      have hsq : (fun U => (lam₀ * evalProdMvPoly u U) ^ 2) = fun U => lam₀ ^ 2 * (evalProdMvPoly u U) ^ 2 := by
        funext U; ring
      rw [hsq, integral_const_mul, Real.sqrt_mul (sq_nonneg lam₀), Real.sqrt_sq hlam₀.le]
    rw [hscale]
    calc lam₀ * nu = q₀ * ((lam₀ + rho) * nu) := by
            dsimp only [q₀]; field_simp [show lam₀ + rho ≠ 0 by linarith]
      _ ≤ q₀ * nLu := mul_le_mul_of_nonneg_left hnu_le hq₀_pos.le
  -- Choose `K` and `δ` for the `K`-step approximate Neumann shift `λ₀ → 0`
  set nf := Real.sqrt (∫ U, (f U) ^ 2 ∂(boxWilsonMeasure N β Λ))
  have htend_q₀ : Tendsto (fun k : ℕ => q₀ ^ k * nf) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_pos.le hq₀_lt).mul_const nf
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend_q₀.eventually (Iio_mem_nhds (show 0 < ε / 2 by positivity)))
  specialize hK K le_rfl
  set denom := (K : ℝ) + q₀ / (1 - q₀) + 1
  have hdenom_pos : 0 < denom := by
    have h1 : 0 < 1 - q₀ := by linarith
    have h2 : 0 ≤ q₀ / (1 - q₀) := div_nonneg hq₀_pos.le h1.le
    positivity
  set δ := (ε / 2) / denom
  have hδ_pos : 0 < δ := div_pos (by positivity) hdenom_pos
  -- Build recursive sequence `(f_k, u_k)` of continuous mean-zero targets & mean-zero polynomials
  let step : { g : FiniteBoxConfig N Λ → ℝ // Continuous g ∧ ∫ U, g U ∂(boxWilsonMeasure N β Λ) = 0 } →
      MvPolynomial (Λ.boxLinks × MatCoord N) ℝ := fun g =>
    (exists_meanZero_poly_shifted_langevin_approx β Λ hlam₀ happrox g.2.1 g.2.2 hδ_pos).choose
  have hstep_mean : ∀ g, ∫ U, evalProdMvPoly (step g) U ∂(boxWilsonMeasure N β Λ) = 0 :=
    fun g => (exists_meanZero_poly_shifted_langevin_approx β Λ hlam₀ happrox g.2.1 g.2.2 hδ_pos).choose_spec.1
  have hstep_err : ∀ g,
      Real.sqrt (∫ U, ((lam₀ * evalProdMvPoly (step g) U -
        wilsonLangevinOp β Λ (evalProdMvPoly (step g)) U) - g.1 U) ^ 2 ∂(boxWilsonMeasure N β Λ)) < δ :=
    fun g => (exists_meanZero_poly_shifted_langevin_approx β Λ hlam₀ happrox g.2.1 g.2.2 hδ_pos).choose_spec.2
  let fSeq : ℕ → { g : FiniteBoxConfig N Λ → ℝ // Continuous g ∧ ∫ U, g U ∂(boxWilsonMeasure N β Λ) = 0 } :=
    Nat.rec ⟨f, hf, hf_mean⟩ fun _ prev =>
      ⟨fun U => lam₀ * evalProdMvPoly (step prev) U,
       continuous_const.mul (continuous_evalProdMvPoly (step prev)),
       by rw [integral_const_mul, hstep_mean prev, mul_zero]⟩
  let uSeq : ℕ → MvPolynomial (Λ.boxLinks × MatCoord N) ℝ := fun k => step (fSeq k)
  -- Norm contraction along `fSeq`
  have hfSeq_norm : ∀ k : ℕ,
      Real.sqrt (∫ U, ((fSeq k).1 U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤
        q₀ ^ k * nf + (q₀ / (1 - q₀)) * δ := by
    intro k
    induction k with
    | zero =>
        have hnn : 0 ≤ (q₀ / (1 - q₀)) * δ := mul_nonneg (div_nonneg hq₀_pos.le (by linarith)) hδ_pos.le
        change nf ≤ q₀ ^ 0 * nf + (q₀ / (1 - q₀)) * δ
        rw [pow_zero, one_mul]
        linarith
    | succ j ih =>
        have hS2 := contDiff_wilsonActionAmb (N := N) β Λ 2
        have hLu_c : Continuous (wilsonLangevinOp β Λ (evalProdMvPoly (uSeq j))) :=
          continuous_of_amb (contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 (uSeq j))
            (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
            (fun U => wilsonLangevinOp_eq_amb β (contDiff_evalProdMvPolyAmb 2 (uSeq j)) (fun _ => rfl) U)
        have htri : Real.sqrt (∫ U, (lam₀ * evalProdMvPoly (uSeq j) U -
              wilsonLangevinOp β Λ (evalProdMvPoly (uSeq j)) U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤
            Real.sqrt (∫ U, ((fSeq j).1 U) ^ 2 ∂(boxWilsonMeasure N β Λ)) + δ := by
          let e := fun U => (lam₀ * evalProdMvPoly (uSeq j) U -
            wilsonLangevinOp β Λ (evalProdMvPoly (uSeq j)) U) - (fSeq j).1 U
          have he_c : Continuous e :=
            ((continuous_const.mul (continuous_evalProdMvPoly (uSeq j))).sub hLu_c).sub (fSeq j).2.1
          have hrew : (fun U => (lam₀ * evalProdMvPoly (uSeq j) U -
              wilsonLangevinOp β Λ (evalProdMvPoly (uSeq j)) U) ^ 2) =
              fun U => ((fSeq j).1 U + e U) ^ 2 := by funext U; dsimp only [e]; ring
          rw [hrew]
          have h1 := sqrt_integral_add_sq_le (μ := boxWilsonMeasure N β Λ)
            (integrable_of_continuous_prod ((fSeq j).2.1.pow 2))
            (integrable_of_continuous_prod (he_c.pow 2))
            (integrable_of_continuous_prod ((fSeq j).2.1.mul he_c))
          have h2 := (hstep_err (fSeq j)).le
          linarith
        have hc := hcontr (uSeq j) (hstep_mean (fSeq j))
        have hstep1 : Real.sqrt (∫ U, ((fSeq (j + 1)).1 U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤
            q₀ * (Real.sqrt (∫ U, ((fSeq j).1 U) ^ 2 ∂(boxWilsonMeasure N β Λ)) + δ) :=
          hc.trans (mul_le_mul_of_nonneg_left htri hq₀_pos.le)
        have hstep2 : q₀ * (q₀ ^ j * nf + (q₀ / (1 - q₀)) * δ + δ) =
            q₀ ^ (j + 1) * nf + (q₀ / (1 - q₀)) * δ := by
          have h1mq : 1 - q₀ ≠ 0 := by linarith
          rw [pow_succ']
          field_simp [h1mq]
          ring
        calc Real.sqrt (∫ U, ((fSeq (j + 1)).1 U) ^ 2 ∂(boxWilsonMeasure N β Λ))
            ≤ q₀ * (Real.sqrt (∫ U, ((fSeq j).1 U) ^ 2 ∂(boxWilsonMeasure N β Λ)) + δ) := hstep1
          _ ≤ q₀ * (q₀ ^ j * nf + (q₀ / (1 - q₀)) * δ + δ) :=
              mul_le_mul_of_nonneg_left (by linarith) hq₀_pos.le
          _ = q₀ ^ (j + 1) * nf + (q₀ / (1 - q₀)) * δ := hstep2
  -- Telescoping sum `v = ∑_{k < K} u_k`
  let v_poly : MvPolynomial (Λ.boxLinks × MatCoord N) ℝ := ∑ k ∈ Finset.range K, uSeq k
  have hLv_sum : ∀ U, wilsonLangevinOp β Λ (evalProdMvPoly v_poly) U =
      ∑ k ∈ Finset.range K, wilsonLangevinOp β Λ (evalProdMvPoly (uSeq k)) U := by
    intro U
    have hS1 := contDiff_wilsonActionAmb (N := N) β Λ 1
    have hSext : ∀ V : FiniteBoxConfig N Λ, wilsonActionBox β Λ V = wilsonActionAmb β Λ (boxMatrixVal V) :=
      fun V => (wilsonActionAmb_boxMatrixVal β Λ V).symm
    have hderiv_sum : ∀ (l : Λ.boxLinks) (a : GellMannIndex N) (s : Finset ℕ)
        (g : ℕ → MvPolynomial (Λ.boxLinks × MatCoord N) ℝ),
        prodPolyLeftDeriv l a (∑ j ∈ s, g j) = ∑ j ∈ s, prodPolyLeftDeriv l a (g j) := by
      intro l a s g
      unfold prodPolyLeftDeriv
      simp_rw [map_sum, Finset.sum_mul]
      exact Finset.sum_comm
    have hD_sum : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
        WilsonHessianBakryEmery.boxDeriv Λ l a (evalProdMvPoly v_poly) U =
          ∑ k ∈ Finset.range K, WilsonHessianBakryEmery.boxDeriv Λ l a (evalProdMvPoly (uSeq k)) U := by
      intro l a
      simp_rw [boxDeriv_evalProdMvPoly, v_poly, hderiv_sum, evalProdMvPoly, map_sum]
    have hlap_sum : boxLaplacian N Λ (evalProdMvPoly v_poly) U =
        ∑ k ∈ Finset.range K, boxLaplacian N Λ (evalProdMvPoly (uSeq k)) U := by
      simp_rw [boxLaplacian_evalProdMvPoly, v_poly]
      have hlap_poly : prodPolyLaplacian (∑ k ∈ Finset.range K, uSeq k) =
          ∑ k ∈ Finset.range K, prodPolyLaplacian (uSeq k) := by
        unfold prodPolyLaplacian
        simp_rw [hderiv_sum]
        calc (∑ i : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k ∈ Finset.range K,
                prodPolyLeftDeriv i a (prodPolyLeftDeriv i a (uSeq k)))
            = ∑ i : Λ.boxLinks, ∑ k ∈ Finset.range K, ∑ a : GellMannIndex N,
                prodPolyLeftDeriv i a (prodPolyLeftDeriv i a (uSeq k)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k ∈ Finset.range K, ∑ i : Λ.boxLinks, ∑ a : GellMannIndex N,
                prodPolyLeftDeriv i a (prodPolyLeftDeriv i a (uSeq k)) := Finset.sum_comm
      rw [hlap_poly]
      simp [evalProdMvPoly]
    unfold wilsonLangevinOp boxGammaBilin
    rw [hlap_sum, Finset.sum_sub_distrib]
    congr 1
    simp_rw [hD_sum, Finset.mul_sum]
    calc (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k ∈ Finset.range K,
            WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U *
              WilsonHessianBakryEmery.boxDeriv Λ l a (evalProdMvPoly (uSeq k)) U)
        = ∑ l : Λ.boxLinks, ∑ k ∈ Finset.range K, ∑ a : GellMannIndex N,
            WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U *
              WilsonHessianBakryEmery.boxDeriv Λ l a (evalProdMvPoly (uSeq k)) U := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range K, ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U *
              WilsonHessianBakryEmery.boxDeriv Λ l a (evalProdMvPoly (uSeq k)) U := Finset.sum_comm
  let errTerm : ℕ → FiniteBoxConfig N Λ → ℝ := fun k U =>
    (lam₀ * evalProdMvPoly (uSeq k) U - wilsonLangevinOp β Λ (evalProdMvPoly (uSeq k)) U) - (fSeq k).1 U
  have herr_c : ∀ k, Continuous (errTerm k) := by
    intro k
    have hS2 := contDiff_wilsonActionAmb (N := N) β Λ 2
    have hLu_c : Continuous (wilsonLangevinOp β Λ (evalProdMvPoly (uSeq k))) :=
      continuous_of_amb (contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 (uSeq k))
        (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
        (fun U => wilsonLangevinOp_eq_amb β (contDiff_evalProdMvPolyAmb 2 (uSeq k)) (fun _ => rfl) U)
    exact ((continuous_const.mul (continuous_evalProdMvPoly (uSeq k))).sub hLu_c).sub (fSeq k).2.1
  have htel_pt : ∀ U : FiniteBoxConfig N Λ,
      -wilsonLangevinOp β Λ (evalProdMvPoly v_poly) U - f U =
        (∑ k ∈ Finset.range K, errTerm k U) - (fSeq K).1 U := by
    intro U
    rw [hLv_sum U]
    have hsum_err : ∑ k ∈ Finset.range K, errTerm k U =
        (∑ k ∈ Finset.range K, ((fSeq (k + 1)).1 U - (fSeq k).1 U)) -
          ∑ k ∈ Finset.range K, wilsonLangevinOp β Λ (evalProdMvPoly (uSeq k)) U := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (lam₀ * evalProdMvPoly (uSeq k) U - wilsonLangevinOp β Λ (evalProdMvPoly (uSeq k)) U) - (fSeq k).1 U =
        (lam₀ * evalProdMvPoly (uSeq k) U - (fSeq k).1 U) - wilsonLangevinOp β Λ (evalProdMvPoly (uSeq k)) U
      ring
    rw [hsum_err, Finset.sum_range_sub (fun k => (fSeq k).1 U) K]
    change -_ - f U = ((fSeq K).1 U - f U) - _ - (fSeq K).1 U
    ring
  -- Bound `‖∑_{k < K} errTerm k‖ ≤ K * δ` by induction
  have hsum_err_norm : ∀ m : ℕ,
      Real.sqrt (∫ U, (∑ k ∈ Finset.range m, errTerm k U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤ (m : ℝ) * δ := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
        simp_rw [Finset.sum_range_succ]
        have hprev_c : Continuous (fun U => ∑ k ∈ Finset.range j, errTerm k U) :=
          continuous_finsetSum _ fun k _ => herr_c k
        have htri := sqrt_integral_add_sq_le (μ := boxWilsonMeasure N β Λ)
          (integrable_of_continuous_prod (hprev_c.pow 2))
          (integrable_of_continuous_prod ((herr_c j).pow 2))
          (integrable_of_continuous_prod (hprev_c.mul (herr_c j)))
        have hj_err : Real.sqrt (∫ U, (errTerm j U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤ δ :=
          (hstep_err (fSeq j)).le
        push_cast
        linarith
  -- Final L² norm bound `< ε`
  have hfinal_lt : Real.sqrt (∫ U, (-wilsonLangevinOp β Λ (evalProdMvPoly v_poly) U - f U) ^ 2
      ∂(boxWilsonMeasure N β Λ)) < ε := by
    simp_rw [htel_pt]
    have hsum_c : Continuous (fun U => ∑ k ∈ Finset.range K, errTerm k U) :=
      continuous_finsetSum _ fun k _ => herr_c k
    have hrew : (fun U => ((∑ k ∈ Finset.range K, errTerm k U) - (fSeq K).1 U) ^ 2) =
        fun U => ((∑ k ∈ Finset.range K, errTerm k U) + (-(fSeq K).1 U)) ^ 2 := by
      funext U; ring
    rw [hrew]
    have htri := sqrt_integral_add_sq_le (μ := boxWilsonMeasure N β Λ)
      (f := fun U => ∑ k ∈ Finset.range K, errTerm k U)
      (g := fun U => -(fSeq K).1 U)
      (integrable_of_continuous_prod (hsum_c.pow 2))
      (integrable_of_continuous_prod ((fSeq K).2.1.neg.pow 2))
      (integrable_of_continuous_prod (hsum_c.mul (fSeq K).2.1.neg))
    have hneg_sq : (fun U => (-(fSeq K).1 U) ^ 2) = fun U => ((fSeq K).1 U) ^ 2 := by
      funext U; ring
    rw [hneg_sq] at htri
    have h1 := hsum_err_norm K
    have h2 := hfSeq_norm K
    have hδ_sum : ((K : ℝ) + q₀ / (1 - q₀)) * δ < ε / 2 := by
      dsimp only [δ]
      have hlt : (K : ℝ) + q₀ / (1 - q₀) < denom := by dsimp only [denom]; linarith
      calc ((K : ℝ) + q₀ / (1 - q₀)) * ((ε / 2) / denom)
          < denom * ((ε / 2) / denom) := mul_lt_mul_of_pos_right hlt (div_pos (by positivity) hdenom_pos)
        _ = ε / 2 := mul_div_cancel₀ _ hdenom_pos.ne'
    linarith
  refine ⟨v_poly.totalDegree, ⟨v_poly, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl⟩, ?_⟩
  have hsq := pow_lt_pow_left₀ hfinal_lt (Real.sqrt_nonneg _) two_ne_zero
  rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq

set_option maxHeartbeats 1200000 in
/-- **Unconditional Volume-Uniform 4D Wilson Poincaré Spectral Gap on `0 ≤ β < N² / 48`**
    (discharges `YM-W630` `CRIT-2` Pillar 1 completely for ALL intrinsic `IsBoxC1` observables). -/
theorem unconditional_wilson_poincare_uniform {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) (hβ_lt : β < (N : ℝ) ^ 2 / 48)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : SUNHaarPoincareTensor.IsBoxC1 N Λ F) :
    boxWilsonVar N β Λ F ≤
      ((N : ℝ) / 4 - 12 * β / (N : ℝ))⁻¹ *
        ∫ U : FiniteBoxConfig N Λ,
          SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set κ := (N : ℝ) / 4 - 12 * β / (N : ℝ)
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have h1 : 48 * β < (N : ℝ) ^ 2 := by linarith
    have h2 : 12 * β / (N : ℝ) < (N : ℝ) / 4 := by
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]; nlinarith
    linarith
  set mF := ∫ V, F V ∂(boxWilsonMeasure N β Λ)
  let F0 : FiniteBoxConfig N Λ → ℝ := fun U => F U - mF
  have hF0_cont : Continuous F0 := hF.1.sub continuous_const
  have hF0_mean : ∫ U, F0 U ∂(boxWilsonMeasure N β Λ) = 0 := by
    dsimp only [F0]
    rw [integral_sub (integrable_of_continuous_prod hF.1) (integrable_const mF), integral_const]
    simp [mF]
  have hF0_c1 : SUNHaarPoincareTensor.IsBoxC1 N Λ F0 := by
    refine ⟨hF0_cont, fun l a => ⟨?_, fun U => ?_⟩⟩
    · have heq : SUNHaarPoincareTensor.boxDeriv N Λ l a F0 = SUNHaarPoincareTensor.boxDeriv N Λ l a F := by
        funext U; unfold SUNHaarPoincareTensor.boxDeriv prodDeriv F0
        exact deriv_sub_const mF
      rw [heq]; exact (hF.2 l a).1
    · have hd := ((hF.2 l a).2 U).sub_const mF
      have heq : SUNHaarPoincareTensor.boxDeriv N Λ l a F0 U = SUNHaarPoincareTensor.boxDeriv N Λ l a F U := by
        unfold SUNHaarPoincareTensor.boxDeriv prodDeriv F0; exact deriv_sub_const mF
      rwa [heq]
  set V := boxWilsonVar N β Λ F
  set E := ∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ)
  have hV_nn : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hE_nn : 0 ≤ E := integral_nonneg fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hkey : V ≤ Real.sqrt (κ⁻¹ * E) * Real.sqrt V := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set C := Real.sqrt (κ⁻¹ * E) + Real.sqrt V + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨d, v, hv⟩ := exists_poly_langevin_approx hN Λ hβ hF0_cont hF0_mean (div_pos hε hC_pos)
    let Lv : FiniteBoxConfig N Λ → ℝ := fun U => -wilsonLangevinOp β Λ (evalBoxPoly v) U
    let r : FiniteBoxConfig N Λ → ℝ := fun U => F0 U - Lv U
    have hS2 := contDiff_wilsonActionAmb (N := N) β Λ 2
    have hLv_c : Continuous Lv :=
      (continuous_of_amb (contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 v.1)
        (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
        (fun U => wilsonLangevinOp_eq_amb β (contDiff_evalProdMvPolyAmb 2 v.1) (fun _ => rfl) U)).neg
    have hr_c : Continuous r := hF0_cont.sub hLv_c
    have hr_norm : Real.sqrt (∫ U, (r U) ^ 2 ∂(boxWilsonMeasure N β Λ)) < ε / C := by
      have hr_eq : (fun U => (r U) ^ 2) = fun U => (Lv U - F0 U) ^ 2 := by
        funext U; dsimp only [r]; ring
      rw [hr_eq]
      calc Real.sqrt (∫ U, (Lv U - F0 U) ^ 2 ∂(boxWilsonMeasure N β Λ))
          < Real.sqrt ((ε / C) ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) hv
        _ = ε / C := Real.sqrt_sq (div_pos hε hC_pos).le
    have hLv_norm : Real.sqrt (∫ U, (Lv U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤ Real.sqrt V + ε / C := by
      have hrew : (fun U => (Lv U) ^ 2) = fun U => (F0 U + (-r U)) ^ 2 := by
        funext U; dsimp only [r]; ring
      rw [hrew]
      have htri := sqrt_integral_add_sq_le (μ := boxWilsonMeasure N β Λ)
        (f := F0) (g := fun U => -r U)
        (integrable_of_continuous_prod (hF0_cont.pow 2))
        (integrable_of_continuous_prod (hr_c.neg.pow 2))
        (integrable_of_continuous_prod (hF0_cont.mul hr_c.neg))
      have hneg_sq : (fun U => (-r U) ^ 2) = fun U => (r U) ^ 2 := by funext U; ring
      have hF0_sq : ∫ U, (F0 U) ^ 2 ∂(boxWilsonMeasure N β Λ) = V := by
        dsimp only [V, F0, mF, boxWilsonVar]
      rw [hneg_sq, hF0_sq] at htri
      linarith [htri, hr_norm]
    -- Lichnerowicz on polynomial `v`
    have hlich := gibbs_lichnerowicz_ineq hN Λ β hβ (isBoxC3_evalProdMvPoly v.1)
    have hlich_rhs : (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ fun V =>
        (wilsonLangevinOp β Λ (evalProdMvPoly v.1) (restrictBox V) : ℂ) ^ 2).re =
        (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ fun V =>
        (((wilsonLangevinOp β Λ (evalProdMvPoly v.1) (restrictBox V)) ^ 2 : ℝ) : ℂ)).re := by
      refine congrArg Complex.re (congrArg (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ) ?_)
      funext V; exact (Complex.ofReal_pow _ 2).symm
    rw [hlich_rhs, ← integral_boxWilsonMeasure_eq_re_expectation,
      ← integral_boxWilsonMeasure_eq_re_expectation N β Λ
        (fun U => (wilsonLangevinOp β Λ (evalProdMvPoly v.1) U) ^ 2)] at hlich
    have hEv_le : ∫ U, SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U ∂(boxWilsonMeasure N β Λ) ≤
        κ⁻¹ * ∫ U, (Lv U) ^ 2 ∂(boxWilsonMeasure N β Λ) := by
      have heq1 : (fun U => WilsonHessianBakryEmery.boxGamma N Λ (evalBoxPoly v) U) =
          fun U => SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U :=
        funext fun U => wilson_boxGamma_eq_tensor_boxGamma Λ (evalBoxPoly v) U
      have heq2 : (fun U => (wilsonLangevinOp β Λ (evalBoxPoly v) U) ^ 2) = fun U => (Lv U) ^ 2 := by
        funext U; dsimp only [Lv]; ring
      change κ * ∫ U, WilsonHessianBakryEmery.boxGamma N Λ (evalBoxPoly v) U ∂(boxWilsonMeasure N β Λ) ≤
        ∫ U, (wilsonLangevinOp β Λ (evalBoxPoly v) U) ^ 2 ∂(boxWilsonMeasure N β Λ) at hlich
      rw [heq1, heq2] at hlich
      have hm := mul_le_mul_of_nonneg_left hlich (inv_nonneg.mpr hκ_pos.le)
      have hcancel : κ⁻¹ * (κ * ∫ U, SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U ∂(boxWilsonMeasure N β Λ)) =
          ∫ U, SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U ∂(boxWilsonMeasure N β Λ) := by
        field_simp [hκ_pos.ne']
      linarith
    have hsqrt_Ev : Real.sqrt (∫ U, SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U ∂(boxWilsonMeasure N β Λ)) ≤
        Real.sqrt κ⁻¹ * (Real.sqrt V + ε / C) := by
      calc Real.sqrt _ ≤ Real.sqrt (κ⁻¹ * ∫ U, (Lv U) ^ 2 ∂(boxWilsonMeasure N β Λ)) :=
            Real.sqrt_le_sqrt hEv_le
        _ = Real.sqrt κ⁻¹ * Real.sqrt (∫ U, (Lv U) ^ 2 ∂(boxWilsonMeasure N β Λ)) :=
            Real.sqrt_mul (inv_nonneg.mpr hκ_pos.le) _
        _ ≤ Real.sqrt κ⁻¹ * (Real.sqrt V + ε / C) :=
            mul_le_mul_of_nonneg_left hLv_norm (Real.sqrt_nonneg _)
    -- Split `V = ∫ F0 * Lv + ∫ F0 * r = ∫ Γ(F, v) + ∫ F0 * r`
    have hV_split : V = (∫ U, boxGammaBilin N Λ F0 (evalBoxPoly v) U ∂(boxWilsonMeasure N β Λ)) +
        ∫ U, F0 U * r U ∂(boxWilsonMeasure N β Λ) := by
      have hv_c2 : HelfferSjostrandDecay.IsBoxC2 N Λ (evalBoxPoly v) :=
        isBoxC3_to_isBoxC2 (isBoxC3_evalProdMvPoly v.1)
      have hibp := integral_boxWilsonMeasure_boxGammaBilin_intrinsic β Λ hF0_c1 hv_c2
      rw [hibp]
      have hpt : (fun U => (F0 U) ^ 2) = fun U => F0 U * Lv U + F0 U * r U := by
        funext U; dsimp only [r, Lv]; ring
      change ∫ U, (F0 U) ^ 2 ∂(boxWilsonMeasure N β Λ) = _
      have hi1 : Integrable (fun U : FiniteBoxConfig N Λ => F0 U * Lv U) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod (hF0_cont.mul hLv_c)
      have hi2 : Integrable (fun U : FiniteBoxConfig N Λ => F0 U * r U) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod (hF0_cont.mul hr_c)
      rw [hpt, integral_add hi1 hi2]
    have hgam_eq : ∀ U, boxGammaBilin N Λ F0 (evalBoxPoly v) U = boxGammaBilin N Λ F (evalBoxPoly v) U := by
      intro U; unfold boxGammaBilin
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
      have hd : WilsonHessianBakryEmery.boxDeriv Λ l a F0 U = WilsonHessianBakryEmery.boxDeriv Λ l a F U := by
        change SUNHaarPoincareTensor.boxDeriv N Λ l a F0 U = SUNHaarPoincareTensor.boxDeriv N Λ l a F U
        unfold SUNHaarPoincareTensor.boxDeriv prodDeriv F0; exact deriv_sub_const mF
      rw [hd]
    have hterm1 : ∫ U, boxGammaBilin N Λ F0 (evalBoxPoly v) U ∂(boxWilsonMeasure N β Λ) ≤
        Real.sqrt E * Real.sqrt (∫ U, SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U
          ∂(boxWilsonMeasure N β Λ)) := by
      simp_rw [hgam_eq]
      have hcont_gF : Continuous (SUNHaarPoincareTensor.boxGamma N Λ F) :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ((hF.2 l a).1).pow 2
      have hcont_gv : Continuous (SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v)) :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
          ((isBoxC1_evalProdMvPoly v.1).2 l a).1.pow 2
      have hcont_bil : Continuous (boxGammaBilin N Λ F (evalBoxPoly v)) :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
          ((hF.2 l a).1).mul ((isBoxC1_evalProdMvPoly v.1).2 l a).1
      have hpt_le : ∀ U, boxGammaBilin N Λ F (evalBoxPoly v) U ≤
          Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ F U) *
            Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U) := fun U =>
        (le_abs_self _).trans (abs_boxGammaBilin_le_sqrt_mul_sqrt Λ F (evalBoxPoly v) U)
      have hint_r : Integrable (fun U =>
          Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ F U) *
          Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U)) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod ((Real.continuous_sqrt.comp hcont_gF).mul
          (Real.continuous_sqrt.comp hcont_gv))
      have h1 := integral_mono (integrable_of_continuous_prod (μ := boxWilsonMeasure N β Λ) hcont_bil)
        hint_r hpt_le
      have h2 := abs_integral_mul_le_sqrt_mul_sqrt (μ := boxWilsonMeasure N β Λ)
        (f := fun U => Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ F U))
        (g := fun U => Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U))
        (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hcont_gF).pow 2))
        (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hcont_gv).pow 2))
        (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hcont_gF).mul
          (Real.continuous_sqrt.comp hcont_gv)))
      have hsqF : ∀ U, (Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ F U)) ^ 2 =
          SUNHaarPoincareTensor.boxGamma N Λ F U := fun U =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsqv : ∀ U, (Real.sqrt (SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U)) ^ 2 =
          SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U := fun U =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      simp_rw [hsqF, hsqv] at h2
      exact h1.trans ((le_abs_self _).trans h2)
    have hterm2 : ∫ U, F0 U * r U ∂(boxWilsonMeasure N β Λ) ≤ Real.sqrt V * (ε / C) := by
      have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt (μ := boxWilsonMeasure N β Λ)
        (f := F0) (g := r)
        (integrable_of_continuous_prod (hF0_cont.pow 2))
        (integrable_of_continuous_prod (hr_c.pow 2))
        (integrable_of_continuous_prod (hF0_cont.mul hr_c)))
      have hF0_sq : ∫ U, (F0 U) ^ 2 ∂(boxWilsonMeasure N β Λ) = V := by
        dsimp only [V, F0, mF, boxWilsonVar]
      rw [hF0_sq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hr_norm.le (Real.sqrt_nonneg _))
    have hmul_sqrt : Real.sqrt E * Real.sqrt κ⁻¹ = Real.sqrt (κ⁻¹ * E) := by
      rw [mul_comm, Real.sqrt_mul (inv_nonneg.mpr hκ_pos.le)]
    have hbound1 : Real.sqrt E * Real.sqrt (∫ U, SUNHaarPoincareTensor.boxGamma N Λ (evalBoxPoly v) U
        ∂(boxWilsonMeasure N β Λ)) ≤ Real.sqrt (κ⁻¹ * E) * (Real.sqrt V + ε / C) := by
      calc Real.sqrt E * _ ≤ Real.sqrt E * (Real.sqrt κ⁻¹ * (Real.sqrt V + ε / C)) :=
            mul_le_mul_of_nonneg_left hsqrt_Ev (Real.sqrt_nonneg _)
        _ = (Real.sqrt E * Real.sqrt κ⁻¹) * (Real.sqrt V + ε / C) := by ring
        _ = Real.sqrt (κ⁻¹ * E) * (Real.sqrt V + ε / C) := by rw [hmul_sqrt]
    have hrem_le : (Real.sqrt (κ⁻¹ * E) + Real.sqrt V) * (ε / C) ≤ ε := by
      have hle : Real.sqrt (κ⁻¹ * E) + Real.sqrt V ≤ C := by dsimp only [C]; linarith
      calc (Real.sqrt (κ⁻¹ * E) + Real.sqrt V) * (ε / C)
          ≤ C * (ε / C) := mul_le_mul_of_nonneg_right hle (div_pos hε hC_pos).le
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    linarith
  by_cases hV0 : V = 0
  · rw [hV0]; exact mul_nonneg (inv_nonneg.mpr hκ_pos.le) hE_nn
  · have hVpos : 0 < Real.sqrt V := Real.sqrt_pos.mpr (lt_of_le_of_ne hV_nn (Ne.symm hV0))
    have hsqV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV_nn
    have hle_sqrt : Real.sqrt V ≤ Real.sqrt (κ⁻¹ * E) := by nlinarith
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg V) hle_sqrt 2
    rwa [Real.sq_sqrt hV_nn, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hκ_pos.le) hE_nn)] at hpow

/-! ## 4. Exact Non-Abelian Weighted Weitzenböck Identity on 1-Forms -/

/-- Formal Gibbs adjoint derivative `D*_{l,a} h = -D_{l,a} h + (D_{l,a} S_W) h`. -/
def oneFormAdjDeriv {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (l : Λ.boxLinks) (a : GellMannIndex N)
    (h : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  -WilsonHessianBakryEmery.boxDeriv Λ l a h U +
    WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ) U * h U

/-- Formal Gibbs divergence `d*_μ ψ = ∑_{l,a} D*_{l,a} ψ_{l,a}` of a box 1-form `ψ`. -/
def boxOneFormDiv {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (ψ : Λ.boxLinks → GellMannIndex N → FiniteBoxConfig N Λ → ℝ)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, oneFormAdjDeriv β Λ l a (ψ l a) U

/-- Non-Abelian exterior derivative `(d₁ ψ)_{(l,a),(k,b)} = D_{l,a} ψ_{k,b} - D_{k,b} ψ_{l,a} + δ_{lk} ∑_c f_{abc} ψ_{l,c}`. -/
def boxOneFormCurl {N : ℕ} (Λ : SymmetricBox)
    (ψ : Λ.boxLinks → GellMannIndex N → FiniteBoxConfig N Λ → ℝ)
    (l : Λ.boxLinks) (a : GellMannIndex N) (k : Λ.boxLinks) (b : GellMannIndex N)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U -
  WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U +
  if l = k then ∑ c : GellMannIndex N, structureConst N a b c * ψ l c U else 0

/-- Unprojected symmetric Hodge–Witten bilinear form on 1-forms:
    `𝒬₀(ψ, φ) = ⟨d*_μ ψ, d*_μ φ⟩_μ + (1/2) ∑_{l,a,k,b} ⟨(d₁ ψ)_{(l,a),(k,b)}, (d₁ φ)_{(l,a),(k,b)}⟩_μ`. -/
def wittenFormQ0 (N : ℕ) (Λ : SymmetricBox) (β : ℝ)
    (ψ φ : Λ.boxLinks → GellMannIndex N → FiniteBoxConfig N Λ → ℝ) : ℝ :=
  (∫ U, boxOneFormDiv β Λ ψ U * boxOneFormDiv β Λ φ U ∂(boxWilsonMeasure N β Λ)) +
  (1 / 2 : ℝ) * ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
    ∫ U, boxOneFormCurl Λ ψ l a k b U * boxOneFormCurl Λ φ l a k b U ∂(boxWilsonMeasure N β Λ)

/-- Link-only scalar weighting `(W_ω ψ)_{l,a}(U) = ω(l) ψ_{l,a}(U)`. -/
def weightOneForm {N : ℕ} {Λ : SymmetricBox} (ω : Λ.boxLinks → ℝ)
    (ψ : Λ.boxLinks → GellMannIndex N → FiniteBoxConfig N Λ → ℝ) :
    Λ.boxLinks → GellMannIndex N → FiniteBoxConfig N Λ → ℝ :=
  fun l a U => ω l * ψ l a U

lemma wittenFormQ0_symm (N : ℕ) (Λ : SymmetricBox) (β : ℝ)
    (ψ φ : Λ.boxLinks → GellMannIndex N → FiniteBoxConfig N Λ → ℝ) :
    wittenFormQ0 N Λ β ψ φ = wittenFormQ0 N Λ β φ ψ := by
  unfold wittenFormQ0
  refine congrArg₂ (· + ·)
    (integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _))
    (congrArg ((1 / 2 : ℝ) * ·) ?_)
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
      integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)

/-- Exact vanishing of `d₁ (dv) = 0` for any ambient `C²` scalar function `v`. -/
lemma boxOneFormCurl_grad_eq_zero {N : ℕ} (Λ : SymmetricBox)
    {v : FiniteBoxConfig N Λ → ℝ} (hv : HelfferSjostrandDecay.IsBoxC2 N Λ v)
    (l : Λ.boxLinks) (a : GellMannIndex N) (k : Λ.boxLinks) (b : GellMannIndex N)
    (U : FiniteBoxConfig N Λ) :
    boxOneFormCurl Λ (fun j c => WilsonHessianBakryEmery.boxDeriv Λ j c v) l a k b U = 0 := by
  rcases hv with ⟨v_amb, hv2, hExt⟩
  have hv1 : ContDiff ℝ 1 v_amb := hv2.of_le (by norm_num)
  have h1 : WilsonHessianBakryEmery.boxDeriv Λ l a (WilsonHessianBakryEmery.boxDeriv Λ k b v) U =
      boxLeftDerivAmb l a (boxLeftDerivAmb k b v_amb) (boxMatrixVal U) :=
    boxDeriv_eq_amb l a (contDiff_boxLeftDerivAmb k b hv2 (by norm_num))
      (fun V => boxDeriv_eq_amb k b hv1 hExt V) U
  have h2 : WilsonHessianBakryEmery.boxDeriv Λ k b (WilsonHessianBakryEmery.boxDeriv Λ l a v) U =
      boxLeftDerivAmb k b (boxLeftDerivAmb l a v_amb) (boxMatrixVal U) :=
    boxDeriv_eq_amb k b (contDiff_boxLeftDerivAmb l a hv2 (by norm_num))
      (fun V => boxDeriv_eq_amb l a hv1 hExt V) U
  unfold boxOneFormCurl
  rw [h1, h2]
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte]
    have hcomm := boxLeftDerivAmb_comm_same l a b hv2 (boxMatrixVal U)
    have h3 : ∀ c : GellMannIndex N,
        WilsonHessianBakryEmery.boxDeriv Λ l c v U = boxLeftDerivAmb l c v_amb (boxMatrixVal U) :=
      fun c => boxDeriv_eq_amb l c hv1 hExt U
    simp_rw [h3]
    linarith
  · simp only [hlk, ↓reduceIte, add_zero]
    rw [boxLeftDerivAmb_comm_ne hlk a b hv2 (boxMatrixVal U), sub_self]

/-- Exact identity `d*_μ (dv) = -L_{Λ,β} v`. -/
lemma boxOneFormDiv_grad_eq_neg_langevin {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (v : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) :
    boxOneFormDiv β Λ (fun l a => WilsonHessianBakryEmery.boxDeriv Λ l a v) U =
      -wilsonLangevinOp β Λ v U := by
  unfold boxOneFormDiv oneFormAdjDeriv wilsonLangevinOp boxLaplacian boxGammaBilin
  rw [neg_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Exact commutator Lemma 3.1: `D_{l,a}(D*_{k,b} g) = D*_{k,b}(D_{l,a} g) + (D_{l,a} D_{k,b} S_W) g + δ_{lk} ∑_c f_{abc} D_{l,c} g`. -/
lemma boxDeriv_oneFormAdjDeriv_comm {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (l : Λ.boxLinks) (a : GellMannIndex N) (k : Λ.boxLinks) (b : GellMannIndex N)
    {g : FiniteBoxConfig N Λ → ℝ} (hg : HelfferSjostrandDecay.IsBoxC2 N Λ g)
    (U : FiniteBoxConfig N Λ) :
    WilsonHessianBakryEmery.boxDeriv Λ l a (oneFormAdjDeriv β Λ k b g) U =
      oneFormAdjDeriv β Λ k b (WilsonHessianBakryEmery.boxDeriv Λ l a g) U +
      boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) * g U +
      if l = k then ∑ c : GellMannIndex N, structureConst N a b c *
        WilsonHessianBakryEmery.boxDeriv Λ l c g U else 0 := by
  rcases hg with ⟨g_amb, hg2, hExt⟩
  have hg1 : ContDiff ℝ 1 g_amb := hg2.of_le (by norm_num)
  have hS2 : ContDiff ℝ 2 (wilsonActionAmb (N := N) β Λ) := contDiff_wilsonActionAmb β Λ 2
  have hS1 : ContDiff ℝ 1 (wilsonActionAmb (N := N) β Λ) := hS2.of_le (by norm_num)
  have hSext : ∀ V : FiniteBoxConfig N Λ, wilsonActionBox β Λ V = wilsonActionAmb β Λ (boxMatrixVal V) :=
    fun V => (wilsonActionAmb_boxMatrixVal β Λ V).symm
  let adj_amb : BoxMatSpace Λ.boxLinks N → ℝ := fun V =>
    -boxLeftDerivAmb k b g_amb V + boxLeftDerivAmb k b (wilsonActionAmb β Λ) V * g_amb V
  have hadj1 : ContDiff ℝ 1 adj_amb :=
    (contDiff_boxLeftDerivAmb k b hg2 (by norm_num)).neg.add
      ((contDiff_boxLeftDerivAmb k b hS2 (by norm_num)).mul hg1)
  have hadj_ext : ∀ V, oneFormAdjDeriv β Λ k b g V = adj_amb (boxMatrixVal V) := fun V => by
    unfold oneFormAdjDeriv adj_amb
    rw [boxDeriv_eq_amb k b hg1 hExt V, boxDeriv_eq_amb k b hS1 hSext V, hExt V]
  rw [boxDeriv_eq_amb l a hadj1 hadj_ext U]
  have hD_adj : boxLeftDerivAmb l a adj_amb (boxMatrixVal U) =
      -boxLeftDerivAmb l a (boxLeftDerivAmb k b g_amb) (boxMatrixVal U) +
      boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) * g_amb (boxMatrixVal U) +
      boxLeftDerivAmb k b (wilsonActionAmb β Λ) (boxMatrixVal U) * boxLeftDerivAmb l a g_amb (boxMatrixVal U) := by
    dsimp only [adj_amb]
    have hDneg : ∀ (F : BoxMatSpace Λ.boxLinks N → ℝ), ContDiff ℝ 1 F →
        boxLeftDerivAmb l a (fun V => -F V) (boxMatrixVal U) = -boxLeftDerivAmb l a F (boxMatrixVal U) := by
      intro F hF
      have heq : (fun V => -F V) = fun V => (-1 : ℝ) * F V := by funext V; ring
      rw [heq, boxLeftDerivAmb, boxLeftDerivMatAmb_const_mul l (gellMann N a) (-1) hF]
      change (-1 : ℝ) * boxLeftDerivAmb l a F (boxMatrixVal U) = _
      ring
    have h1 : ContDiff ℝ 1 (fun V => -boxLeftDerivAmb k b g_amb V) :=
      (contDiff_boxLeftDerivAmb k b hg2 (by norm_num)).neg
    have h2 : ContDiff ℝ 1 (fun V => boxLeftDerivAmb k b (wilsonActionAmb β Λ) V * g_amb V) :=
      (contDiff_boxLeftDerivAmb k b hS2 (by norm_num)).mul hg1
    change boxLeftDerivMatAmb l (gellMann N a)
      (fun V => -boxLeftDerivAmb k b g_amb V + boxLeftDerivAmb k b (wilsonActionAmb β Λ) V * g_amb V)
      (boxMatrixVal U) = _
    rw [boxLeftDerivMatAmb_add l (gellMann N a) h1 h2 (boxMatrixVal U),
        boxLeftDerivMatAmb_mul l (gellMann N a)
          (contDiff_boxLeftDerivAmb k b hS2 (by norm_num)) hg1 (boxMatrixVal U)]
    change boxLeftDerivAmb l a (fun V => -boxLeftDerivAmb k b g_amb V) (boxMatrixVal U) +
      (boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) * g_amb (boxMatrixVal U) +
       boxLeftDerivAmb k b (wilsonActionAmb β Λ) (boxMatrixVal U) * boxLeftDerivAmb l a g_amb (boxMatrixVal U)) = _
    rw [hDneg _ (contDiff_boxLeftDerivAmb k b hg2 (by norm_num))]
    ring
  rw [hD_adj]
  unfold oneFormAdjDeriv
  rw [boxDeriv_eq_amb k b (contDiff_boxLeftDerivAmb l a hg2 (by norm_num))
        (fun V => boxDeriv_eq_amb l a hg1 hExt V) U,
      boxDeriv_eq_amb k b hS1 hSext U, boxDeriv_eq_amb l a hg1 hExt U, hExt U]
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte]
    have hcomm := boxLeftDerivAmb_comm_same l a b hg2 (boxMatrixVal U)
    have h3 : ∀ c, WilsonHessianBakryEmery.boxDeriv Λ l c g U =
        boxLeftDerivAmb l c g_amb (boxMatrixVal U) := fun c => boxDeriv_eq_amb l c hg1 hExt U
    simp_rw [h3]
    linarith
  · simp only [hlk, ↓reduceIte, add_zero]
    rw [boxLeftDerivAmb_comm_ne hlk a b hg2 (boxMatrixVal U)]
    ring

/-- **Purely Algebraic Weighted Weitzenböck Identity** (zero integrals, zero derivatives):
    combines the off-diagonal derivative cross-term, commutator cross-term, and weighted curl
    into two nonnegative squares plus the exact Ricci curvature term `(N/4) ∑ ω_l ψ_{l,a}²`. -/
lemma pointwise_weighted_weitzenbock_alg {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 1 ≤ N)
    (ω : ι → ℝ) (ψ : ι → GellMannIndex N → ℝ)
    (X : ι → GellMannIndex N → ι → GellMannIndex N → ℝ) :
    let F : ι → GellMannIndex N → GellMannIndex N → ℝ :=
      fun l a b => ∑ c : GellMannIndex N, structureConst N a b c * ψ l c
    let C : ι → GellMannIndex N → ι → GellMannIndex N → ℝ :=
      fun l a k b => X l a k b - X k b l a + if l = k then F l a b else 0
    let CW : ι → GellMannIndex N → ι → GellMannIndex N → ℝ :=
      fun l a k b => ω k * X l a k b - ω l * X k b l a + if l = k then ω l * F l a b else 0
    (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω l * (X k b l a * X l a k b)) +
    (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
      ω l * structureConst N a b c * (ψ l a * X l c l b)) +
    (1 / 2 : ℝ) * ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
      CW l a k b * C l a k b =
    (∑ l : ι, ∑ k : ι, if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) +
    (∑ l : ι, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
      ω l * (X l c l b - (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a) ^ 2) +
    ((N : ℝ) / 4) * ∑ l : ι, ∑ a : GellMannIndex N, ω l * (ψ l a) ^ 2 := by
  intro F C CW
  have hF_anti : ∀ l a b, F l b a = -F l a b := fun l a b => by
    dsimp only [F]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [structureConst_antisymm_left]; ring
  -- Part 1: Pure X-X sum in `(1/2) ∑ CW * C`
  have hXX : (1 / 2 : ℝ) * ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
      (ω k * X l a k b - ω l * X k b l a) * (X l a k b - X k b l a) =
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2) -
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω l * (X k b l a * X l a k b)) := by
    have hexp : ∀ l a k b,
        (ω k * X l a k b - ω l * X k b l a) * (X l a k b - X k b l a) =
        (ω k * (X l a k b) ^ 2 + ω l * (X k b l a) ^ 2) -
        (ω k * (X l a k b * X k b l a) + ω l * (X k b l a * X l a k b)) := fun l a k b => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hswap1 :
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω l * (X k b l a) ^ 2) =
        ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 := by
      calc ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω l * (X k b l a) ^ 2
          = ∑ l : ι, ∑ k : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * (X k b l a) ^ 2 :=
              Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ k : ι, ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * (X k b l a) ^ 2 :=
              Finset.sum_comm
        _ = ∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N, ω l * (X k b l a) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              calc ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * (X k b l a) ^ 2
                  = ∑ l : ι, ∑ b : GellMannIndex N, ∑ a : GellMannIndex N, ω l * (X k b l a) ^ 2 :=
                      Finset.sum_congr rfl fun l _ => Finset.sum_comm
                _ = ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N, ω l * (X k b l a) ^ 2 :=
                      Finset.sum_comm
    have hswap2 :
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω k * (X l a k b * X k b l a)) =
        ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω l * (X k b l a * X l a k b) := by
      calc ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω k * (X l a k b * X k b l a)
          = ∑ l : ι, ∑ k : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b * X k b l a) :=
              Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ k : ι, ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b * X k b l a) :=
              Finset.sum_comm
        _ = ∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N, ω k * (X l a k b * X k b l a) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              calc ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b * X k b l a)
                  = ∑ l : ι, ∑ b : GellMannIndex N, ∑ a : GellMannIndex N, ω k * (X l a k b * X k b l a) :=
                      Finset.sum_congr rfl fun l _ => Finset.sum_comm
                _ = ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N, ω k * (X l a k b * X k b l a) :=
                      Finset.sum_comm
    rw [hswap1, hswap2]
    ring
  -- Part 2: Mixed X-F sum (only `l = k`)
  have hXF : (1 / 2 : ℝ) * ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
      ((ω k * X l a k b - ω l * X k b l a) * (if l = k then F l a b else 0) +
       (if l = k then ω l * F l a b else 0) * (X l a k b - X k b l a)) =
      -2 * ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * structureConst N a b c * (ψ l a * X l c l b) := by
    have hdiag : ∀ (l : ι) (a : GellMannIndex N),
        (∑ k : ι, ∑ b : GellMannIndex N,
          ((ω k * X l a k b - ω l * X k b l a) * (if l = k then F l a b else 0) +
           (if l = k then ω l * F l a b else 0) * (X l a k b - X k b l a))) =
        ∑ b : GellMannIndex N, 2 * ω l * (X l a l b - X l b l a) * F l a b := by
      intro l a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc ∑ k : ι, ((ω k * X l a k b - ω l * X k b l a) * (if l = k then F l a b else 0) +
              (if l = k then ω l * F l a b else 0) * (X l a k b - X k b l a))
          = ∑ k : ι, if k = l then 2 * ω l * (X l a l b - X l b l a) * F l a b else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : k = l
              · subst hk; simp; ring
              · have hne : l ≠ k := Ne.symm hk
                simp [hk, hne]
        _ = 2 * ω l * (X l a l b - X l b l a) * F l a b := by simp
    simp_rw [hdiag]
    rw [Finset.mul_sum]
    rw [show -2 * ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c * (ψ l a * X l c l b) =
        ∑ l : ι, (-2 * ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c * (ψ l a * X l c l b)) by rw [Finset.mul_sum]]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hanti : ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        (2 * ω l * (X l a l b - X l b l a) * F l a b) =
        4 * ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * X l a l b * F l a b := by
      have h1 : ∀ a b, 2 * ω l * (X l a l b - X l b l a) * F l a b =
          2 * (ω l * X l a l b * F l a b) - 2 * (ω l * X l b l a * F l a b) := fun a b => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hswap : ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * X l b l a * F l a b =
          -∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * X l a l b * F l a b := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hF_anti l a b]; ring
      rw [hswap]; ring
    rw [hanti]
    have hrelabel : ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * X l a l b * F l a b =
        -∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c * (ψ l a * X l c l b) := by
      dsimp only [F]
      simp_rw [Finset.mul_sum]
      -- Swap `a` and `c` using `f_{cba} = -f_{abc}`
      calc ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
            ω l * X l a l b * (structureConst N a b c * ψ l c)
          = ∑ c : GellMannIndex N, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              ω l * X l a l b * (structureConst N a b c * ψ l c) := by
                calc _ = ∑ a : GellMannIndex N, ∑ c : GellMannIndex N, ∑ b : GellMannIndex N,
                          ω l * X l a l b * (structureConst N a b c * ψ l c) :=
                          Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm
        _ = ∑ c : GellMannIndex N, ∑ b : GellMannIndex N, ∑ a : GellMannIndex N,
              ω l * X l a l b * (structureConst N a b c * ψ l c) :=
                Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = -∑ c : GellMannIndex N, ∑ b : GellMannIndex N, ∑ a : GellMannIndex N,
              ω l * structureConst N c b a * (ψ l c * X l a l b) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [structureConst_swap_outer N a b c]; ring
    rw [hrelabel]; ring
  -- Part 3: Pure F-F sum (only `l = k`), evaluated via Killing form `∑_{a,b} f_{abc} f_{abd} = N δ_{cd}`
  have hFF : (1 / 2 : ℝ) * ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
      (if l = k then ω l * F l a b else 0) * (if l = k then F l a b else 0) =
      ((N : ℝ) / 2) * ∑ l : ι, ∑ c : GellMannIndex N, ω l * (ψ l c) ^ 2 := by
    have hdiag : ∀ (l : ι) (a : GellMannIndex N),
        (∑ k : ι, ∑ b : GellMannIndex N,
          (if l = k then ω l * F l a b else 0) * (if l = k then F l a b else 0)) =
        ∑ b : GellMannIndex N, ω l * (F l a b) ^ 2 := by
      intro l a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc ∑ k : ι, (if l = k then ω l * F l a b else 0) * (if l = k then F l a b else 0)
          = ∑ k : ι, if k = l then ω l * (F l a b) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : k = l
              · subst hk; simp [sq]; ring
              · simp [hk, Ne.symm hk]
        _ = ω l * (F l a b) ^ 2 := by simp
    simp_rw [hdiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hkill : ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * (F l a b) ^ 2 =
        (N : ℝ) * ∑ c : GellMannIndex N, ω l * (ψ l c) ^ 2 := by
      have hexp : ∀ a b, ω l * (F l a b) ^ 2 =
          ∑ c : GellMannIndex N, ∑ d : GellMannIndex N,
            (structureConst N a b c * structureConst N a b d) * (ω l * (ψ l c * ψ l d)) := by
        intro a b; dsimp only [F]; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      simp_rw [hexp]
      -- Pull `∑ c, ∑ d` outside `∑ a, ∑ b`
      calc ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ∑ d : GellMannIndex N,
            (structureConst N a b c * structureConst N a b d) * (ω l * (ψ l c * ψ l d))
          = ∑ c : GellMannIndex N, ∑ d : GellMannIndex N, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              (structureConst N a b c * structureConst N a b d) * (ω l * (ψ l c * ψ l d)) := by
                have h1 : ∀ a : GellMannIndex N,
                    (∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ∑ d : GellMannIndex N,
                      (structureConst N a b c * structureConst N a b d) * (ω l * (ψ l c * ψ l d))) =
                    ∑ c : GellMannIndex N, ∑ d : GellMannIndex N, ∑ b : GellMannIndex N,
                      (structureConst N a b c * structureConst N a b d) * (ω l * (ψ l c * ψ l d)) := fun a => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
                simp_rw [h1]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ c : GellMannIndex N, ∑ d : GellMannIndex N,
              (if c = d then (N : ℝ) else 0) * (ω l * (ψ l c * ψ l d)) := by
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
                simp_rw [← Finset.sum_mul, killingForm_gellMann hN c d]
        _ = ∑ c : GellMannIndex N, (N : ℝ) * (ω l * (ψ l c) ^ 2) := by
                refine Finset.sum_congr rfl fun c _ => ?_
                calc ∑ d : GellMannIndex N, (if c = d then (N : ℝ) else 0) * (ω l * (ψ l c * ψ l d))
                    = ∑ d : GellMannIndex N, if d = c then (N : ℝ) * (ω l * (ψ l c) ^ 2) else 0 := by
                        refine Finset.sum_congr rfl fun d _ => ?_
                        by_cases hd : d = c
                        · subst hd; simp [sq]
                        · simp [hd, Ne.symm hd]
                  _ = (N : ℝ) * (ω l * (ψ l c) ^ 2) := by simp
        _ = (N : ℝ) * ∑ c : GellMannIndex N, ω l * (ψ l c) ^ 2 := by rw [Finset.mul_sum]
    simp_rw [← Finset.mul_sum] at hkill ⊢
    rw [hkill]; ring
  -- Part 4: Combine `(1/2) ∑ CW * C = hXX + hXF + hFF`
  have hcurl_split :
      (1 / 2 : ℝ) * ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        CW l a k b * C l a k b =
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2) -
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω l * (X k b l a * X l a k b)) -
      2 * (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * structureConst N a b c * (ψ l a * X l c l b)) +
      ((N : ℝ) / 2) * ∑ l : ι, ∑ c : GellMannIndex N, ω l * (ψ l c) ^ 2 := by
    have hmul : ∀ l a k b, CW l a k b * C l a k b =
        ((ω k * X l a k b - ω l * X k b l a) * (X l a k b - X k b l a)) +
        ((ω k * X l a k b - ω l * X k b l a) * (if l = k then F l a b else 0) +
         (if l = k then ω l * F l a b else 0) * (X l a k b - X k b l a)) +
        ((if l = k then ω l * F l a b else 0) * (if l = k then F l a b else 0)) := fun l a k b => by
      dsimp only [CW, C]; ring
    have h123 :
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, CW l a k b * C l a k b) =
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          (ω k * X l a k b - ω l * X k b l a) * (X l a k b - X k b l a)) +
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ((ω k * X l a k b - ω l * X k b l a) * (if l = k then F l a b else 0) +
           (if l = k then ω l * F l a b else 0) * (X l a k b - X k b l a))) +
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          (if l = k then ω l * F l a b else 0) * (if l = k then F l a b else 0)) := by
      simp_rw [← Finset.sum_add_distrib, hmul]
    rw [h123, mul_add, mul_add, hXX, hXF, hFF]; ring
  -- Part 5: Split `∑ ω k (X l a k b)²` into `l ≠ k` and `l = k`
  have hsplit_lk :
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2) =
      (∑ l : ι, ∑ k : ι, if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) +
      (∑ l : ι, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ω l * (X l c l b) ^ 2) := by
    have hreord :
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2) =
        ∑ l : ι, ∑ k : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 :=
      Finset.sum_congr rfl fun l _ => Finset.sum_comm
    rw [hreord]
    have hsplit_inner : ∀ l : ι,
        (∑ k : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2) =
        (∑ k : ι, if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) +
        (∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ω l * (X l c l b) ^ 2) := by
      intro l
      have hite : ∀ k : ι,
          (∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2) =
          (if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) +
          (if k = l then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) := by
        intro k; by_cases hk : k = l
        · subst hk; simp
        · simp [hk, Ne.symm hk]
      rw [Finset.sum_congr rfl fun k _ => hite k, Finset.sum_add_distrib]
      congr 1
      have hdiag : (∑ k : ι, if k = l then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) =
          ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * (X l a l b) ^ 2 := by simp
      rw [hdiag, Finset.sum_comm]
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
  -- Part 6: Completing the Levi-Civita covariant square on `l = k`
  have hlevi : ∀ l : ι,
      (∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * (X l c l b - (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a) ^ 2) =
      (∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ω l * (X l c l b) ^ 2) -
      (∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * structureConst N a b c * (ψ l a * X l c l b)) +
      ((N : ℝ) / 4) * ∑ a : GellMannIndex N, ω l * (ψ l a) ^ 2 := by
    intro l
    have hexp : ∀ b c,
        ω l * (X l c l b - (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a) ^ 2 =
        ω l * (X l c l b) ^ 2 -
        (∑ a : GellMannIndex N, ω l * structureConst N a b c * (ψ l a * X l c l b)) +
        (1 / 4 : ℝ) * (∑ a : GellMannIndex N, ∑ a' : GellMannIndex N,
          (structureConst N b c a * structureConst N b c a') * (ω l * (ψ l a * ψ l a'))) := by
      intro b c
      rw [sub_sq, mul_pow, sq (∑ a, structureConst N a b c * ψ l a), Finset.sum_mul]
      have hmid : ω l * (2 * X l c l b * ((1 / 2 : ℝ) * ∑ a, structureConst N a b c * ψ l a)) =
          ∑ a, ω l * structureConst N a b c * (ψ l a * X l c l b) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hlast : ω l * ((1 / 2 : ℝ) ^ 2 *
          ∑ a, ∑ a', (structureConst N a b c * ψ l a) * (structureConst N a' b c * ψ l a')) =
          (1 / 4 : ℝ) * ∑ a, ∑ a',
            (structureConst N b c a * structureConst N b c a') * (ω l * (ψ l a * ψ l a')) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [structureConst_cyclic N a b c, structureConst_cyclic N a' b c]
        ring
      have hsq_dist : ∑ a : GellMannIndex N, (structureConst N a b c * ψ l a) *
          ∑ a' : GellMannIndex N, structureConst N a' b c * ψ l a' =
          ∑ a : GellMannIndex N, ∑ a' : GellMannIndex N,
            (structureConst N a b c * ψ l a) * (structureConst N a' b c * ψ l a') :=
        Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      rw [hsq_dist]
      calc ω l * ((X l c l b) ^ 2 - 2 * X l c l b * ((1 / 2 : ℝ) * ∑ a, structureConst N a b c * ψ l a) +
              (1 / 2 : ℝ) ^ 2 * ∑ a, ∑ a', (structureConst N a b c * ψ l a) * (structureConst N a' b c * ψ l a'))
          = ω l * (X l c l b) ^ 2 -
            ω l * (2 * X l c l b * ((1 / 2 : ℝ) * ∑ a, structureConst N a b c * ψ l a)) +
            ω l * ((1 / 2 : ℝ) ^ 2 * ∑ a, ∑ a', (structureConst N a b c * ψ l a) * (structureConst N a' b c * ψ l a')) := by ring
        _ = _ := by rw [hmid, hlast]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmid_swap :
        (∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ∑ a : GellMannIndex N,
          ω l * structureConst N a b c * (ψ l a * X l c l b)) =
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c * (ψ l a * X l c l b) := by
      calc _ = ∑ b : GellMannIndex N, ∑ a : GellMannIndex N, ∑ c : GellMannIndex N,
                ω l * structureConst N a b c * (ψ l a * X l c l b) :=
                Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hkill2 :
        (∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ∑ a : GellMannIndex N, ∑ a' : GellMannIndex N,
          (structureConst N b c a * structureConst N b c a') * (ω l * (ψ l a * ψ l a'))) =
        (N : ℝ) * ∑ a : GellMannIndex N, ω l * (ψ l a) ^ 2 := by
      calc _ = ∑ a : GellMannIndex N, ∑ a' : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
                (structureConst N b c a * structureConst N b c a') * (ω l * (ψ l a * ψ l a')) := by
                  have h1 : ∀ b : GellMannIndex N,
                      (∑ c : GellMannIndex N, ∑ a : GellMannIndex N, ∑ a' : GellMannIndex N,
                        (structureConst N b c a * structureConst N b c a') * (ω l * (ψ l a * ψ l a'))) =
                      ∑ a : GellMannIndex N, ∑ a' : GellMannIndex N, ∑ c : GellMannIndex N,
                        (structureConst N b c a * structureConst N b c a') * (ω l * (ψ l a * ψ l a')) := fun b => by
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
                  simp_rw [h1]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : GellMannIndex N, ∑ a' : GellMannIndex N,
              (if a = a' then (N : ℝ) else 0) * (ω l * (ψ l a * ψ l a')) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
                simp_rw [← Finset.sum_mul, killingForm_gellMann hN a a']
        _ = ∑ a : GellMannIndex N, (N : ℝ) * (ω l * (ψ l a) ^ 2) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                calc ∑ a' : GellMannIndex N, (if a = a' then (N : ℝ) else 0) * (ω l * (ψ l a * ψ l a'))
                    = ∑ a' : GellMannIndex N, if a' = a then (N : ℝ) * (ω l * (ψ l a) ^ 2) else 0 := by
                        refine Finset.sum_congr rfl fun a' _ => ?_
                        by_cases ha' : a' = a
                        · subst ha'; simp [sq]
                        · simp [ha', Ne.symm ha']
                  _ = (N : ℝ) * (ω l * (ψ l a) ^ 2) := by simp
        _ = (N : ℝ) * ∑ a : GellMannIndex N, ω l * (ψ l a) ^ 2 := by rw [Finset.mul_sum]
    rw [hmid_swap, hkill2, ← Finset.mul_sum]
    ring
  have hlevi_sum :
      (∑ l : ι, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * (X l c l b - (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a) ^ 2) =
      (∑ l : ι, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ω l * (X l c l b) ^ 2) -
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * structureConst N a b c * (ψ l a * X l c l b)) +
      ((N : ℝ) / 4) * ∑ l : ι, ∑ a : GellMannIndex N, ω l * (ψ l a) ^ 2 := by
    simp_rw [hlevi, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcurl_split, hsplit_lk, hlevi_sum]
  ring

set_option maxHeartbeats 1200000 in
/-- **Theorem 3.2 (Exact Weighted Weitzenböck Identity on 1-Forms over `SU(N)^{|E_Λ|}`)**:
    for any link-only weight `ω : Λ.boxLinks → ℝ` and any `C²` 1-form `ψ`. -/
theorem weighted_oneForm_weitzenbock_eq {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox) (β : ℝ)
    (ω : Λ.boxLinks → ℝ) (ψ : Λ.boxLinks → GellMannIndex N → FiniteBoxConfig N Λ → ℝ)
    (hψ : ∀ l a, HelfferSjostrandDecay.IsBoxC2 N Λ (ψ l a)) :
    wittenFormQ0 N Λ β (weightOneForm ω ψ) ψ =
      (∫ U, (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
          if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
            ω k * (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) ^ 2 else 0)
        ∂(boxWilsonMeasure N β Λ)) +
      (∫ U, (∑ l : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * (WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U -
            (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a U) ^ 2)
        ∂(boxWilsonMeasure N β Λ)) +
      ((N : ℝ) / 4) * (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ∫ U, ω l * (ψ l a U) ^ 2 ∂(boxWilsonMeasure N β Λ)) +
      (∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω l * ψ l a U * ψ k b U *
            boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U))
        ∂(boxWilsonMeasure N β Λ)) := by
  have hS2 : ContDiff ℝ 2 (wilsonActionAmb (N := N) β Λ) := contDiff_wilsonActionAmb β Λ 2
  have hS1 : ContDiff ℝ 1 (wilsonActionAmb (N := N) β Λ) := hS2.of_le (by norm_num)
  have hSext : ∀ U : FiniteBoxConfig N Λ, wilsonActionBox β Λ U = wilsonActionAmb β Λ (boxMatrixVal U) :=
    fun U => (wilsonActionAmb_boxMatrixVal β Λ U).symm
  have hψ_c1 : ∀ l a, SUNHaarPoincareTensor.IsBoxC1 N Λ (ψ l a) := fun l a => by
    rcases hψ l a with ⟨amb, hamb2, hext⟩
    exact isBoxC1_of_amb (hamb2.of_le (by norm_num)) hext
  have hDψ_c1 : ∀ l a k b, SUNHaarPoincareTensor.IsBoxC1 N Λ (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b)) := by
    intro l a k b
    rcases hψ k b with ⟨amb, hamb2, hext⟩
    exact isBoxC1_of_amb (contDiff_boxLeftDerivAmb l a hamb2 (by norm_num))
      (fun U => boxDeriv_eq_amb l a (hamb2.of_le (by norm_num)) hext U)
  have hadj_c1 : ∀ k b, SUNHaarPoincareTensor.IsBoxC1 N Λ (oneFormAdjDeriv β Λ k b (ψ k b)) := by
    intro k b
    rcases hψ k b with ⟨amb, hamb2, hext⟩
    have hadj1 : ContDiff ℝ 1 (fun V => -boxLeftDerivAmb k b amb V +
        boxLeftDerivAmb k b (wilsonActionAmb β Λ) V * amb V) :=
      (contDiff_boxLeftDerivAmb k b hamb2 (by norm_num)).neg.add
        ((contDiff_boxLeftDerivAmb k b hS2 (by norm_num)).mul (hamb2.of_le (by norm_num)))
    refine isBoxC1_of_amb hadj1 fun U => ?_
    unfold oneFormAdjDeriv
    rw [boxDeriv_eq_amb k b (hamb2.of_le (by norm_num)) hext U,
      boxDeriv_eq_amb k b hS1 hSext U, hext U]
  have hhess_c : ∀ l a k b, Continuous (fun U : FiniteBoxConfig N Λ =>
      boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U)) := fun l a k b =>
    continuous_of_amb (contDiff_boxLeftDerivAmb l a (contDiff_boxLeftDerivAmb k b hS2 (by norm_num))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous (fun _ => rfl)
  -- Step 1: Divergence term `⟨d*_μ(W_ω ψ), d*_μ ψ⟩_μ` via two single-link IBPs + Lemma 3.1
  have hdiv_term : ∀ l a k b,
      ∫ U, oneFormAdjDeriv β Λ l a (weightOneForm ω ψ l a) U *
        oneFormAdjDeriv β Λ k b (ψ k b) U ∂(boxWilsonMeasure N β Λ) =
      ∫ U, (ω l * (WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
          WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) +
        ω l * ψ l a U * ψ k b U *
          boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) +
        if l = k then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
          (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0)
        ∂(boxWilsonMeasure N β Λ) := by
    intro l a k b
    -- Pull constant `ω l` out of `oneFormAdjDeriv`
    have hW_adj : ∀ U, oneFormAdjDeriv β Λ l a (weightOneForm ω ψ l a) U =
        ω l * oneFormAdjDeriv β Λ l a (ψ l a) U := by
      intro U
      unfold oneFormAdjDeriv weightOneForm
      have hDmul : WilsonHessianBakryEmery.boxDeriv Λ l a (fun V => ω l * ψ l a V) U =
          ω l * WilsonHessianBakryEmery.boxDeriv Λ l a (ψ l a) U := by
        rcases hψ l a with ⟨amb, hamb2, hext⟩
        rw [boxDeriv_eq_amb l a (contDiff_const.mul (hamb2.of_le (by norm_num)))
              (fun V => by rw [hext V]) U,
            boxDeriv_eq_amb l a (hamb2.of_le (by norm_num)) hext U]
        exact boxLeftDerivMatAmb_const_mul l (gellMann N a) (ω l) (hamb2.of_le (by norm_num)) (boxMatrixVal U)
      rw [hDmul]; ring
    simp_rw [hW_adj, mul_assoc]
    rw [integral_const_mul]
    -- First IBP: move `D*_{l,a}` onto `D*_{k,b} ψ_{k,b}`
    have hibp1 := integral_boxWilsonMeasure_boxDeriv_mul β Λ l a (hadj_c1 k b) (hψ_c1 l a)
    have hcomm_mul : ∫ U, oneFormAdjDeriv β Λ l a (ψ l a) U * oneFormAdjDeriv β Λ k b (ψ k b) U
        ∂(boxWilsonMeasure N β Λ) =
        ∫ U, ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l a (oneFormAdjDeriv β Λ k b (ψ k b)) U
          ∂(boxWilsonMeasure N β Λ) := by
      calc ∫ U, oneFormAdjDeriv β Λ l a (ψ l a) U * oneFormAdjDeriv β Λ k b (ψ k b) U ∂(boxWilsonMeasure N β Λ)
          = ∫ U, oneFormAdjDeriv β Λ k b (ψ k b) U * oneFormAdjDeriv β Λ l a (ψ l a) U ∂(boxWilsonMeasure N β Λ) :=
              integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
        _ = ∫ U, WilsonHessianBakryEmery.boxDeriv Λ l a (oneFormAdjDeriv β Λ k b (ψ k b)) U * ψ l a U
              ∂(boxWilsonMeasure N β Λ) := hibp1.symm
        _ = _ := integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
    rw [hcomm_mul]
    -- Substitute Lemma 3.1
    have hcomm_pt : ∀ U,
        ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l a (oneFormAdjDeriv β Λ k b (ψ k b)) U =
        ψ l a U * oneFormAdjDeriv β Λ k b (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b)) U +
        (ψ l a U * ψ k b U * boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) +
        if l = k then ∑ c : GellMannIndex N, structureConst N a b c *
          (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0) := by
      intro U
      rw [boxDeriv_oneFormAdjDeriv_comm β Λ l a k b (hψ k b) U]
      by_cases hlk : l = k
      · subst hlk; simp only [↓reduceIte, mul_add, Finset.mul_sum]
        rw [add_assoc]
        refine congrArg (_ + ·) (congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun c _ => by ring))
      · simp only [hlk, ↓reduceIte, add_zero]; ring
    simp_rw [hcomm_pt]
    -- Second IBP on the first term: `⟨ψ_{l,a}, D*_{k,b}(D_{l,a} ψ_{k,b})⟩ = ⟨D_{k,b} ψ_{l,a}, D_{l,a} ψ_{k,b}⟩`
    have hibp2 := integral_boxWilsonMeasure_boxDeriv_mul β Λ k b (hψ_c1 l a) (hDψ_c1 l a k b)
    have hDadj_c : Continuous (oneFormAdjDeriv β Λ k b (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b))) := by
      rcases hψ k b with ⟨amb, hamb2, hext⟩
      have h1 : Continuous (WilsonHessianBakryEmery.boxDeriv Λ k b (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b))) :=
        ((hDψ_c1 l a k b).2 k b).1
      have h2 : Continuous (WilsonHessianBakryEmery.boxDeriv Λ k b (wilsonActionBox β Λ)) :=
        continuous_of_amb (contDiff_boxLeftDerivAmb k b hS1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
          (fun U => boxDeriv_eq_amb k b hS1 hSext U)
      exact h1.neg.add (h2.mul (hDψ_c1 l a k b).1)
    have hcomm_c : Continuous (fun U => if l = k then ∑ c : GellMannIndex N, structureConst N a b c *
        (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0) := by
      by_cases hlk : l = k
      · subst hlk; simp only [↓reduceIte]
        exact continuous_finsetSum _ fun c _ => continuous_const.mul ((hψ_c1 l a).1.mul (hDψ_c1 l c l b).1)
      · simp only [hlk, ↓reduceIte]; exact continuous_const
    have hint_t1 : Integrable (fun U => ψ l a U *
        oneFormAdjDeriv β Λ k b (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b)) U) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod ((hψ_c1 l a).1.mul hDadj_c)
    have hint_t2 : Integrable (fun U =>
        ψ l a U * ψ k b U * boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) +
        if l = k then ∑ c : GellMannIndex N, structureConst N a b c *
          (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod
        ((((hψ_c1 l a).1.mul (hψ_c1 k b).1).mul (hhess_c l a k b)).add hcomm_c)
    have hint_d : Integrable (fun U =>
        WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
          WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod ((hDψ_c1 k b l a).1.mul (hDψ_c1 l a k b).1)
    have hibp2' : ∫ U, WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
        WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U ∂(boxWilsonMeasure N β Λ) =
      ∫ U, ψ l a U * oneFormAdjDeriv β Λ k b (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b)) U
        ∂(boxWilsonMeasure N β Λ) := hibp2
    rw [integral_add hint_t1 hint_t2, ← hibp2', ← integral_add hint_d hint_t2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    by_cases hlk : l = k
    · subst hlk; simp only [↓reduceIte, mul_add, Finset.mul_sum]
      rw [← add_assoc]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun c _ => by ring)
    · simp only [hlk, ↓reduceIte, add_zero]; ring
  -- Step 2: Sum `hdiv_term` over `l, a, k, b` and combine with curl integral
  have hdiv_all :
      ∫ U, boxOneFormDiv β Λ (weightOneForm ω ψ) U * boxOneFormDiv β Λ ψ U ∂(boxWilsonMeasure N β Λ) =
      ∫ U, ((∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω l * (WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
            WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U)) +
        (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c * (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U)) +
        (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω l * ψ l a U * ψ k b U *
            boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U)))
        ∂(boxWilsonMeasure N β Λ) := by
    have hprod_sum : ∀ U,
        boxOneFormDiv β Λ (weightOneForm ω ψ) U * boxOneFormDiv β Λ ψ U =
        ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          oneFormAdjDeriv β Λ l a (weightOneForm ω ψ l a) U * oneFormAdjDeriv β Λ k b (ψ k b) U := by
      intro U; unfold boxOneFormDiv
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    simp_rw [hprod_sum]
    have hWadj_c : ∀ l a, Continuous (oneFormAdjDeriv β Λ l a (weightOneForm ω ψ l a)) := by
      intro l a
      have heq : oneFormAdjDeriv β Λ l a (weightOneForm ω ψ l a) =
          fun U => ω l * oneFormAdjDeriv β Λ l a (ψ l a) U := by
        funext U; unfold oneFormAdjDeriv weightOneForm
        rcases hψ l a with ⟨amb, hamb2, hext⟩
        rw [boxDeriv_eq_amb l a (contDiff_const.mul (hamb2.of_le (by norm_num)))
              (fun V => by rw [hext V]) U,
            boxDeriv_eq_amb l a (hamb2.of_le (by norm_num)) hext U]
        unfold boxLeftDerivAmb
        rw [boxLeftDerivMatAmb_const_mul l (gellMann N a) (ω l) (hamb2.of_le (by norm_num))]
        ring
      rw [heq]; exact continuous_const.mul (hadj_c1 l a).1
    have hint_lhs : ∀ l a k b, Integrable (fun U =>
        oneFormAdjDeriv β Λ l a (weightOneForm ω ψ l a) U * oneFormAdjDeriv β Λ k b (ψ k b) U)
        (boxWilsonMeasure N β Λ) := fun l a k b =>
      integrable_of_continuous_prod ((hWadj_c l a).mul (hadj_c1 k b).1)
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ =>
          integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => hint_lhs l a k b]
    have hstep_sum : ∀ l : Λ.boxLinks,
        ∫ U, (∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          oneFormAdjDeriv β Λ l a (weightOneForm ω ψ l a) U * oneFormAdjDeriv β Λ k b (ψ k b) U)
          ∂(boxWilsonMeasure N β Λ) =
        ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ∫ U, (ω l * (WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
              WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) +
            ω l * ψ l a U * ψ k b U *
              boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) +
            if l = k then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
              (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0)
            ∂(boxWilsonMeasure N β Λ) := by
      intro l
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun k _ =>
            integrable_finsetSum _ fun b _ => hint_lhs l a k b]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => hint_lhs l a k b]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun b _ => hint_lhs l a k b]
      exact Finset.sum_congr rfl fun b _ => hdiv_term l a k b
    simp_rw [hstep_sum]
    have hint_rhs : ∀ l a k b, Integrable (fun U =>
        ω l * (WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
            WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) +
          ω l * ψ l a U * ψ k b U *
            boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) +
          if l = k then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
            (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0)
        (boxWilsonMeasure N β Λ) := by
      intro l a k b
      have hc3 : Continuous (fun U => if l = k then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
          (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0) := by
        by_cases hlk : l = k
        · subst hlk; simp only [↓reduceIte]
          exact continuous_finsetSum _ fun c _ => continuous_const.mul ((hψ_c1 l a).1.mul (hDψ_c1 l c l b).1)
        · simp only [hlk, ↓reduceIte]; exact continuous_const
      exact integrable_of_continuous_prod
        (((continuous_const.mul ((hDψ_c1 k b l a).1.mul (hDψ_c1 l a k b).1)).add
          (((continuous_const.mul (hψ_c1 l a).1).mul (hψ_c1 k b).1).mul (hhess_c l a k b))).add hc3)
    have hpull : ∀ l,
        (∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ∫ U, (ω l * (WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
              WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) +
            ω l * ψ l a U * ψ k b U *
              boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) +
            if l = k then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
              (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0)
            ∂(boxWilsonMeasure N β Λ)) =
        ∫ U, (∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          (ω l * (WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
              WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) +
            ω l * ψ l a U * ψ k b U *
              boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) +
            if l = k then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
              (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0))
          ∂(boxWilsonMeasure N β Λ) := by
      intro l
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun k _ =>
            integrable_finsetSum _ fun b _ => hint_rhs l a k b]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => hint_rhs l a k b]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (integral_finsetSum _ fun b _ => hint_rhs l a k b).symm
    have hrecomb :
        (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ∫ U, (ω l * (WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
              WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) +
            ω l * ψ l a U * ψ k b U *
              boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) +
            if l = k then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
              (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0)
            ∂(boxWilsonMeasure N β Λ)) =
        ∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          (ω l * (WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
              WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) +
            ω l * ψ l a U * ψ k b U *
              boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) +
            if l = k then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
              (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0))
          ∂(boxWilsonMeasure N β Λ) := by
      simp_rw [hpull]
      exact (integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => hint_rhs l a k b).symm
    rw [hrecomb]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp_rw [Finset.sum_add_distrib]
    have hdiag_c :
        (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          if l = k then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
            (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0) =
        ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c * (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc ∑ k : Λ.boxLinks, (if l = k then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
              (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0)
          = ∑ k : Λ.boxLinks, if k = l then ∑ c : GellMannIndex N, ω l * structureConst N a b c *
              (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U) else 0 := by
                refine Finset.sum_congr rfl fun k _ => by by_cases hk : k = l <;> simp [hk, Ne.symm]
        _ = _ := by simp
    rw [hdiag_c]; ring
  -- Step 3: Pull the curl sum inside a single integral and apply `pointwise_weighted_weitzenbock_alg`
  have hcurl_W : ∀ l a k b U,
      boxOneFormCurl Λ (weightOneForm ω ψ) l a k b U =
        ω k * WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U -
        ω l * WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U +
        if l = k then ω l * ∑ c : GellMannIndex N, structureConst N a b c * ψ l c U else 0 := by
    intro l a k b U
    unfold boxOneFormCurl weightOneForm
    have hD1 : WilsonHessianBakryEmery.boxDeriv Λ l a (fun V => ω k * ψ k b V) U =
        ω k * WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U := by
      rcases hψ k b with ⟨amb, hamb2, hext⟩
      rw [boxDeriv_eq_amb l a (contDiff_const.mul (hamb2.of_le (by norm_num)))
            (fun V => by rw [hext V]) U,
          boxDeriv_eq_amb l a (hamb2.of_le (by norm_num)) hext U]
      exact boxLeftDerivMatAmb_const_mul l (gellMann N a) (ω k) (hamb2.of_le (by norm_num)) (boxMatrixVal U)
    have hD2 : WilsonHessianBakryEmery.boxDeriv Λ k b (fun V => ω l * ψ l a V) U =
        ω l * WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U := by
      rcases hψ l a with ⟨amb, hamb2, hext⟩
      rw [boxDeriv_eq_amb k b (contDiff_const.mul (hamb2.of_le (by norm_num)))
            (fun V => by rw [hext V]) U,
          boxDeriv_eq_amb k b (hamb2.of_le (by norm_num)) hext U]
      exact boxLeftDerivMatAmb_const_mul k (gellMann N b) (ω l) (hamb2.of_le (by norm_num)) (boxMatrixVal U)
    rw [hD1, hD2]
    congr 1
    by_cases hlk : l = k
    · subst hlk; simp only [↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    · simp [hlk]
  have hcurl_c : ∀ l a k b, Continuous (boxOneFormCurl Λ ψ l a k b) := by
    intro l a k b
    unfold boxOneFormCurl
    have h3 : Continuous (fun U => if l = k then ∑ c : GellMannIndex N, structureConst N a b c * ψ l c U else 0) := by
      by_cases hlk : l = k
      · subst hlk; simp only [↓reduceIte]
        exact continuous_finsetSum _ fun c _ => continuous_const.mul (hψ_c1 l c).1
      · simp only [hlk, ↓reduceIte]; exact continuous_const
    exact ((hDψ_c1 l a k b).1.sub (hDψ_c1 k b l a).1).add h3
  have hcurlW_c : ∀ l a k b, Continuous (boxOneFormCurl Λ (weightOneForm ω ψ) l a k b) := by
    intro l a k b
    have heq : boxOneFormCurl Λ (weightOneForm ω ψ) l a k b = fun U =>
        ω k * WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U -
        ω l * WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U +
        if l = k then ω l * ∑ c : GellMannIndex N, structureConst N a b c * ψ l c U else 0 :=
      funext (hcurl_W l a k b)
    rw [heq]
    have h3 : Continuous (fun U => if l = k then ω l * ∑ c : GellMannIndex N, structureConst N a b c * ψ l c U else 0) := by
      by_cases hlk : l = k
      · subst hlk; simp only [↓reduceIte]
        exact continuous_const.mul (continuous_finsetSum _ fun c _ => continuous_const.mul (hψ_c1 l c).1)
      · simp only [hlk, ↓reduceIte]; exact continuous_const
    exact ((continuous_const.mul (hDψ_c1 l a k b).1).sub (continuous_const.mul (hDψ_c1 k b l a).1)).add h3
  have hint_curl : ∀ l a k b, Integrable (fun U =>
      boxOneFormCurl Λ (weightOneForm ω ψ) l a k b U * boxOneFormCurl Λ ψ l a k b U)
      (boxWilsonMeasure N β Λ) := fun l a k b =>
    integrable_of_continuous_prod ((hcurlW_c l a k b).mul (hcurl_c l a k b))
  have hcurl_int :
      (1 / 2 : ℝ) * ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
        ∫ U, boxOneFormCurl Λ (weightOneForm ω ψ) l a k b U * boxOneFormCurl Λ ψ l a k b U
          ∂(boxWilsonMeasure N β Λ) =
      ∫ U, ((1 / 2 : ℝ) * ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
        boxOneFormCurl Λ (weightOneForm ω ψ) l a k b U * boxOneFormCurl Λ ψ l a k b U)
        ∂(boxWilsonMeasure N β Λ) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ =>
          integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => hint_curl l a k b]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun k _ =>
          integrable_finsetSum _ fun b _ => hint_curl l a k b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => hint_curl l a k b]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (integral_finsetSum _ fun b _ => hint_curl l a k b).symm
  -- Integrability of the 4 RHS terms
  have hR1_c : Continuous (fun U : FiniteBoxConfig N Λ =>
      ∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
        if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          ω k * (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) ^ 2 else 0) :=
    continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ => by
      by_cases hlk : l = k
      · simp only [hlk, ne_eq, not_true_eq_false, ↓reduceIte]
        exact continuous_const
      · simp only [hlk, ne_eq, not_false_eq_true, ↓reduceIte]
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul ((hDψ_c1 l a k b).1.pow 2)
  have hR2_c : Continuous (fun U : FiniteBoxConfig N Λ =>
      ∑ l : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * (WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U -
          (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a U) ^ 2) :=
    continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
      continuous_const.mul (((hDψ_c1 l c l b).1.sub
        (continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_const.mul (hψ_c1 l a).1))).pow 2)
  have hR3_c : Continuous (fun U : FiniteBoxConfig N Λ =>
      ((N : ℝ) / 4) * ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ l a U) ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
      continuous_const.mul ((hψ_c1 l a).1.pow 2))
  have hR4_c : Continuous (fun U : FiniteBoxConfig N Λ =>
      ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
        ω l * ψ l a U * ψ k b U *
          boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U)) :=
    continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
        (((continuous_const.mul (hψ_c1 l a).1).mul (hψ_c1 k b).1).mul (hhess_c l a k b))
  have hdiv_c : Continuous (fun U : FiniteBoxConfig N Λ =>
      (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω l * (WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U *
            WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U)) +
        (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c * (ψ l a U * WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U)) +
        (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω l * ψ l a U * ψ k b U *
            boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U))) :=
    ((continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
        continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul ((hDψ_c1 k b l a).1.mul (hDψ_c1 l a k b).1)).add
      (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
        continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
          continuous_const.mul ((hψ_c1 l a).1.mul (hDψ_c1 l c l b).1))).add hR4_c
  have hcurl_sum_c : Continuous (fun U : FiniteBoxConfig N Λ =>
      (1 / 2 : ℝ) * ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
        boxOneFormCurl Λ (weightOneForm ω ψ) l a k b U * boxOneFormCurl Λ ψ l a k b U) :=
    continuous_const.mul (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
        (hcurlW_c l a k b).mul (hcurl_c l a k b))
  have hR3_eq :
      ((N : ℝ) / 4) * (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ∫ U, ω l * (ψ l a U) ^ 2 ∂(boxWilsonMeasure N β Λ)) =
      ∫ U, (((N : ℝ) / 4) * ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ l a U) ^ 2)
        ∂(boxWilsonMeasure N β Λ) := by
    have hint_ω : ∀ l a, Integrable (fun U => ω l * (ψ l a U) ^ 2) (boxWilsonMeasure N β Λ) := fun l a =>
      integrable_of_continuous_prod (continuous_const.mul ((hψ_c1 l a).1.pow 2))
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_ω l a]
    refine Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun a _ => hint_ω l a).symm
  have hR12_c : Continuous (fun U : FiniteBoxConfig N Λ =>
      (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
        if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          ω k * (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) ^ 2 else 0) +
      (∑ l : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * (WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U -
          (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a U) ^ 2)) :=
    hR1_c.add hR2_c
  have hR123_c : Continuous (fun U : FiniteBoxConfig N Λ =>
      ((∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
        if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          ω k * (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) ^ 2 else 0) +
      (∑ l : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * (WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U -
          (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a U) ^ 2)) +
      (((N : ℝ) / 4) * ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ l a U) ^ 2)) :=
    hR12_c.add hR3_c
  unfold wittenFormQ0
  rw [hdiv_all, hcurl_int, hR3_eq,
    ← integral_add (integrable_of_continuous_prod hdiv_c) (integrable_of_continuous_prod hcurl_sum_c),
    ← integral_add (integrable_of_continuous_prod hR1_c) (integrable_of_continuous_prod hR2_c),
    ← integral_add (integrable_of_continuous_prod hR12_c) (integrable_of_continuous_prod hR3_c),
    ← integral_add (integrable_of_continuous_prod hR123_c) (integrable_of_continuous_prod hR4_c)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have halg := pointwise_weighted_weitzenbock_alg hN ω (fun l a => ψ l a U)
    (fun l a k b => WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U)
  dsimp only at halg
  have hcurl_match :
      (1 / 2 : ℝ) * ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
        boxOneFormCurl Λ (weightOneForm ω ψ) l a k b U * boxOneFormCurl Λ ψ l a k b U =
      (1 / 2 : ℝ) * ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
        (ω k * WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U -
          ω l * WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U +
          if l = k then ω l * ∑ c : GellMannIndex N, structureConst N a b c * ψ l c U else 0) *
        (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U -
          WilsonHessianBakryEmery.boxDeriv Λ k b (ψ l a) U +
          if l = k then ∑ c : GellMannIndex N, structureConst N a b c * ψ l c U else 0) := by
    refine congrArg ((1 / 2 : ℝ) * ·) ?_
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hcurl_W l a k b U]; rfl
  dsimp only
  rw [hcurl_match]
  linarith

/-- **Corollary 3.3 (Weighted Coercivity of `𝒬₀` on `0 ≤ β < N² / 48`)**:
    for `ω_α(l) = exp(2 α x₀(l))` (`α ≥ 0`), `κ_α ‖e^{α x₀} ψ‖²_{μ} ≤ 𝒬₀(W_α ψ, ψ)`. -/
theorem weighted_wittenFormQ0_coercive {N : ℕ} (hN : 1 ≤ N) (Λ : SymmetricBox) {β α : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (ψ : Λ.boxLinks → GellMannIndex N → FiniteBoxConfig N Λ → ℝ)
    (hψ : ∀ l a, HelfferSjostrandDecay.IsBoxC2 N Λ (ψ l a)) :
    ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)) *
      (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ∫ U, Real.exp (2 * α * (l.1.site 0 : ℝ)) * (ψ l a U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤
    wittenFormQ0 N Λ β
      (weightOneForm (fun l : Λ.boxLinks => Real.exp (2 * α * (l.1.site 0 : ℝ))) ψ) ψ := by
  let ω : Λ.boxLinks → ℝ := fun l => Real.exp (2 * α * (l.1.site 0 : ℝ))
  have hω_nn : ∀ l, 0 ≤ ω l := fun l => (Real.exp_pos _).le
  rw [weighted_oneForm_weitzenbock_eq hN Λ β ω ψ hψ]
  have hsq1_nn : 0 ≤ ∫ U, (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
      if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        ω k * (WilsonHessianBakryEmery.boxDeriv Λ l a (ψ k b) U) ^ 2 else 0)
      ∂(boxWilsonMeasure N β Λ) :=
    integral_nonneg fun U => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hω_nn k) (sq_nonneg _)
      · exact le_rfl
  have hsq2_nn : 0 ≤ ∫ U, (∑ l : Λ.boxLinks, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
      ω l * (WilsonHessianBakryEmery.boxDeriv Λ l c (ψ l b) U -
        (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a U) ^ 2)
      ∂(boxWilsonMeasure N β Λ) :=
    integral_nonneg fun U => Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => mul_nonneg (hω_nn l) (sq_nonneg _)
  -- Pointwise lower bound on the Hessian term via `HelfferSjostrandDecay.abs_weighted_wilsonHessian_le`
  have hψ_c : ∀ l a, Continuous (ψ l a) := fun l a => by
    rcases hψ l a with ⟨amb, hamb2, hext⟩
    exact continuous_of_amb hamb2.continuous hext
  have hS2 := contDiff_wilsonActionAmb (N := N) β Λ 2
  have hhess_c : Continuous (fun U : FiniteBoxConfig N Λ =>
      ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
        ω l * ψ l a U * ψ k b U *
          boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U)) :=
    continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
        (((continuous_const.mul (hψ_c l a)).mul (hψ_c k b)).mul
          (continuous_of_amb (contDiff_boxLeftDerivAmb l a (contDiff_boxLeftDerivAmb k b hS2 (by norm_num))
            (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous (fun _ => rfl)))
  have hbound_c : Continuous (fun U : FiniteBoxConfig N Λ =>
      -((3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) *
        ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ l a U) ^ 2)) :=
    (continuous_const.mul (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
      continuous_const.mul ((hψ_c l a).pow 2))).neg
  have hhess_int :
      -((3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)) *
        (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∫ U, ω l * (ψ l a U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤
      ∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ω l * ψ l a U * ψ k b U *
            boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U))
        ∂(boxWilsonMeasure N β Λ) := by
    have hpull :
        -((3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)) *
          (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∫ U, ω l * (ψ l a U) ^ 2 ∂(boxWilsonMeasure N β Λ)) =
        ∫ U, -((3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) *
          ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ l a U) ^ 2) ∂(boxWilsonMeasure N β Λ) := by
      have hint_ω : ∀ l a, Integrable (fun U => ω l * (ψ l a U) ^ 2) (boxWilsonMeasure N β Λ) := fun l a =>
        integrable_of_continuous_prod (continuous_const.mul ((hψ_c l a).pow 2))
      rw [integral_neg, integral_const_mul,
        integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_ω l a]
      have hinner : ∀ l : Λ.boxLinks,
          ∫ U, (∑ a : GellMannIndex N, ω l * (ψ l a U) ^ 2) ∂(boxWilsonMeasure N β Λ) =
          ∑ a : GellMannIndex N, ∫ U, ω l * (ψ l a U) ^ 2 ∂(boxWilsonMeasure N β Λ) := fun l =>
        integral_finsetSum _ fun a _ => hint_ω l a
      simp_rw [hinner]; ring
    rw [hpull]
    refine integral_mono (integrable_of_continuous_prod hbound_c)
      (integrable_of_continuous_prod hhess_c) fun U => ?_
    exact (abs_le.mp (abs_weighted_wilsonHessian_le Λ hβ hα U (fun l a => ψ l a U))).1
  linarith

/-! ## 5. Finite-Dimensional 1-Form Witten–Galerkin & Unconditional Helffer–Sjöstrand Decay -/

set_option maxHeartbeats 1200000 in
/-- Dedicated wrapper for the finite-dimensional real inner product space of polynomial 1-forms
    of degree `≤ d` equipped with the `boxWilsonMeasure N β Λ` `L²` inner product. -/
structure BoxOneFormPolyL2 (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) where
  toFun : Λ.boxLinks → GellMannIndex N → ↥(BoxPolyFunSpace N Λ d)

namespace BoxOneFormPolyL2

@[ext] lemma ext {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    {ψ φ : BoxOneFormPolyL2 N Λ β d}
    (h : ∀ l a U, (ψ.toFun l a).1 U = (φ.toFun l a).1 U) : ψ = φ := by
  cases ψ; cases φ
  congr 1; funext l a; apply Subtype.ext; funext U; exact h l a U

instance instZero (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    Zero (BoxOneFormPolyL2 N Λ β d) := ⟨⟨fun _ _ => 0⟩⟩
instance instAdd (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    Add (BoxOneFormPolyL2 N Λ β d) := ⟨fun ψ φ => ⟨fun l a => ψ.toFun l a + φ.toFun l a⟩⟩
instance instNeg (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    Neg (BoxOneFormPolyL2 N Λ β d) := ⟨fun ψ => ⟨fun l a => -ψ.toFun l a⟩⟩
instance instSub (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    Sub (BoxOneFormPolyL2 N Λ β d) := ⟨fun ψ φ => ⟨fun l a => ψ.toFun l a - φ.toFun l a⟩⟩

instance instAddCommGroup (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    AddCommGroup (BoxOneFormPolyL2 N Λ β d) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by ext l a U; exact add_assoc _ _ _
  zero_add x := by ext l a U; exact zero_add _
  add_zero x := by ext l a U; exact add_zero _
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg x y := by ext l a U; exact sub_eq_add_neg _ _
  neg_add_cancel x := by ext l a U; exact neg_add_cancel _
  add_comm x y := by ext l a U; exact add_comm _ _

instance instModule (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    Module ℝ (BoxOneFormPolyL2 N Λ β d) where
  smul c ψ := ⟨fun l a => c • ψ.toFun l a⟩
  one_smul x := by ext l a U; exact one_mul _
  mul_smul c e x := by ext l a U; exact mul_assoc _ _ _
  smul_zero c := by ext l a U; exact mul_zero _
  smul_add c x y := by ext l a U; exact mul_add _ _ _
  add_smul c e x := by ext l a U; exact add_mul _ _ _
  zero_smul x := by ext l a U; exact zero_mul _

@[simp] lemma zero_val {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ} (l : Λ.boxLinks)
    (a : GellMannIndex N) (U : FiniteBoxConfig N Λ) :
    ((0 : BoxOneFormPolyL2 N Λ β d).toFun l a).1 U = 0 := rfl
@[simp] lemma add_val {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ φ : BoxOneFormPolyL2 N Λ β d) (l : Λ.boxLinks) (a : GellMannIndex N) (U : FiniteBoxConfig N Λ) :
    ((ψ + φ).toFun l a).1 U = (ψ.toFun l a).1 U + (φ.toFun l a).1 U := rfl
@[simp] lemma smul_val {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (c : ℝ) (ψ : BoxOneFormPolyL2 N Λ β d) (l : Λ.boxLinks) (a : GellMannIndex N) (U : FiniteBoxConfig N Λ) :
    ((c • ψ).toFun l a).1 U = c * (ψ.toFun l a).1 U := rfl

def toFunEquiv (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    BoxOneFormPolyL2 N Λ β d ≃ₗ[ℝ] (Λ.boxLinks → GellMannIndex N → ↥(BoxPolyFunSpace N Λ d)) where
  toFun := BoxOneFormPolyL2.toFun
  invFun := BoxOneFormPolyL2.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    Module.Finite ℝ (BoxOneFormPolyL2 N Λ β d) :=
  haveI : Module.Finite ℝ (BoxPolyFunSpace N Λ d) :=
    LinearMap.finiteDimensional_range (evalBoxPolyLin N Λ d)
  Module.Finite.equiv (toFunEquiv N Λ β d).symm

/-- Raw 1-form function underlying `ψ : BoxOneFormPolyL2 N Λ β d`. -/
def toRaw {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ} (ψ : BoxOneFormPolyL2 N Λ β d) :
    Λ.boxLinks → GellMannIndex N → FiniteBoxConfig N Λ → ℝ :=
  fun l a => (ψ.toFun l a).1

lemma isBoxC2_comp {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ : BoxOneFormPolyL2 N Λ β d) (l : Λ.boxLinks) (a : GellMannIndex N) :
    HelfferSjostrandDecay.IsBoxC2 N Λ (ψ.toRaw l a) := by
  obtain ⟨P, hP⟩ := (ψ.toFun l a).2
  exact ⟨evalProdMvPolyAmb P.1, contDiff_evalProdMvPolyAmb 2 P.1, fun U => (congrFun hP U).symm⟩

lemma isBoxC1_comp {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ : BoxOneFormPolyL2 N Λ β d) (l : Λ.boxLinks) (a : GellMannIndex N) :
    SUNHaarPoincareTensor.IsBoxC1 N Λ (ψ.toRaw l a) := by
  rcases isBoxC2_comp ψ l a with ⟨amb, hamb2, hext⟩
  exact isBoxC1_of_amb (hamb2.of_le (by norm_num)) hext

lemma continuous_comp {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ : BoxOneFormPolyL2 N Λ β d) (l : Λ.boxLinks) (a : GellMannIndex N) :
    Continuous (ψ.toRaw l a) :=
  (isBoxC1_comp ψ l a).1

@[instance_reducible]
def innerCore (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    InnerProductSpace.Core ℝ (BoxOneFormPolyL2 N Λ β d) where
  inner ψ φ := ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
    ∫ U, ψ.toRaw l a U * φ.toRaw l a U ∂(boxWilsonMeasure N β Λ)
  conj_inner_symm ψ φ := by
    simp only [starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
  re_inner_nonneg ψ := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
      integral_nonneg fun U => mul_self_nonneg _
  add_left ψ φ χ := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
    have h1 := integrable_of_continuous_prod (μ := boxWilsonMeasure N β Λ)
      ((continuous_comp ψ l a).mul (continuous_comp χ l a))
    have h2 := integrable_of_continuous_prod (μ := boxWilsonMeasure N β Λ)
      ((continuous_comp φ l a).mul (continuous_comp χ l a))
    have hpt : (fun U => (ψ + φ).toRaw l a U * χ.toRaw l a U) =
        fun U => ψ.toRaw l a U * χ.toRaw l a U + φ.toRaw l a U * χ.toRaw l a U := by
      funext U; change (ψ.toRaw l a U + φ.toRaw l a U) * χ.toRaw l a U = _; ring
    rw [hpt]
    exact integral_add h1 h2
  smul_left ψ φ r := by
    simp only [starRingEnd_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
    have hpt : (fun U => (r • ψ).toRaw l a U * φ.toRaw l a U) =
        fun U => r * (ψ.toRaw l a U * φ.toRaw l a U) := by
      funext U; change (r * ψ.toRaw l a U) * φ.toRaw l a U = _; ring
    rw [hpt, integral_const_mul]
  definite ψ hψ := by
    have hzero_l : ∀ l ∈ (Finset.univ : Finset Λ.boxLinks),
        ∑ a : GellMannIndex N, ∫ U, ψ.toRaw l a U * ψ.toRaw l a U ∂(boxWilsonMeasure N β Λ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
        integral_nonneg fun U => mul_self_nonneg _).mp hψ
    ext l a U
    rw [zero_val]
    have hzero_la : ∫ V, ψ.toRaw l a V * ψ.toRaw l a V ∂(boxWilsonMeasure N β Λ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => integral_nonneg fun V => mul_self_nonneg _).mp
        (hzero_l l (Finset.mem_univ l)) a (Finset.mem_univ a)
    rw [integral_boxWilsonMeasure_eq_density] at hzero_la
    by_contra hne
    have hcont : Continuous (fun V => boxWilsonDensity N β Λ V * (ψ.toRaw l a V * ψ.toRaw l a V)) :=
      (continuous_boxWilsonDensity N β Λ).mul ((continuous_comp ψ l a).mul (continuous_comp ψ l a))
    have hint := integrable_of_continuous_prod (μ := boxHaarMeasure N Λ) hcont
    have hpos : 0 < ∫ V, boxWilsonDensity N β Λ V * (ψ.toRaw l a V * ψ.toRaw l a V) ∂(boxHaarMeasure N Λ) :=
      MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hcont hint
        (fun V => mul_nonneg (boxWilsonDensity_nonneg N β Λ V) (mul_self_nonneg _))
        (mul_ne_zero (boxWilsonDensity_pos N β Λ U).ne' (mul_self_ne_zero.mpr hne))
    exact hpos.ne' hzero_la

instance instNormedAddCommGroup (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    NormedAddCommGroup (BoxOneFormPolyL2 N Λ β d) :=
  (innerCore N Λ β d).toNormedAddCommGroup

instance instInnerProductSpace (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (d : ℕ) :
    InnerProductSpace ℝ (BoxOneFormPolyL2 N Λ β d) :=
  InnerProductSpace.ofCore (innerCore N Λ β d).toCore

lemma inner_eq {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ φ : BoxOneFormPolyL2 N Λ β d) :
    inner ℝ ψ φ = ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
      ∫ U, ψ.toRaw l a U * φ.toRaw l a U ∂(boxWilsonMeasure N β Λ) := rfl

lemma norm_sq_eq {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ : BoxOneFormPolyL2 N Λ β d) :
    ‖ψ‖ ^ 2 = ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
      ∫ U, (ψ.toRaw l a U) ^ 2 ∂(boxWilsonMeasure N β Λ) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
    integral_congr_ae (Eventually.of_forall fun U => (sq _).symm)

/-- Link-only weighting is an exact endomorphism of `BoxOneFormPolyL2 N Λ β d`. -/
def weight {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ} (ω : Λ.boxLinks → ℝ)
    (ψ : BoxOneFormPolyL2 N Λ β d) : BoxOneFormPolyL2 N Λ β d :=
  ⟨fun l a => ω l • ψ.toFun l a⟩

lemma toRaw_weight {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ} (ω : Λ.boxLinks → ℝ)
    (ψ : BoxOneFormPolyL2 N Λ β d) :
    (weight ω ψ).toRaw = weightOneForm ω ψ.toRaw := rfl

/-- Exterior derivative `dv` of any scalar polynomial `v : BoxPolyDegLe N Λ d` lands in `BoxOneFormPolyL2 N Λ β d`. -/
def gradPoly {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ} (v : BoxPolyDegLe N Λ d) :
    BoxOneFormPolyL2 N Λ β d :=
  ⟨fun l a => ⟨WilsonHessianBakryEmery.boxDeriv Λ l a (evalBoxPoly v),
    ⟨⟨prodPolyLeftDeriv l a v.1, by
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact (totalDegree_prodPolyLeftDeriv_le l a v.1).trans
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp v.2)⟩,
     funext fun U => (boxDeriv_evalProdMvPoly l a v.1 U).symm⟩⟩⟩

lemma toRaw_gradPoly {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ} (v : BoxPolyDegLe N Λ d) :
    (gradPoly (β := β) v).toRaw = fun l a => WilsonHessianBakryEmery.boxDeriv Λ l a (evalBoxPoly v) := rfl

lemma continuous_boxOneFormDiv {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ : BoxOneFormPolyL2 N Λ β d) : Continuous (boxOneFormDiv β Λ ψ.toRaw) := by
  have hS1 := contDiff_wilsonActionAmb (N := N) β Λ 1
  have hSext : ∀ U : FiniteBoxConfig N Λ, wilsonActionBox β Λ U = wilsonActionAmb β Λ (boxMatrixVal U) :=
    fun U => (wilsonActionAmb_boxMatrixVal β Λ U).symm
  unfold boxOneFormDiv oneFormAdjDeriv
  refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ?_
  have hDS_c : Continuous (WilsonHessianBakryEmery.boxDeriv Λ l a (wilsonActionBox β Λ)) :=
    continuous_of_amb (contDiff_boxLeftDerivAmb l a hS1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxDeriv_eq_amb l a hS1 hSext U)
  exact ((isBoxC1_comp ψ l a).2 l a).1.neg.add (hDS_c.mul (continuous_comp ψ l a))

lemma continuous_boxOneFormCurl {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ : BoxOneFormPolyL2 N Λ β d) (l : Λ.boxLinks) (a : GellMannIndex N)
    (k : Λ.boxLinks) (b : GellMannIndex N) :
    Continuous (boxOneFormCurl Λ ψ.toRaw l a k b) := by
  unfold boxOneFormCurl
  have h3 : Continuous (fun U => if l = k then ∑ c : GellMannIndex N, structureConst N a b c * ψ.toRaw l c U else 0) := by
    by_cases hlk : l = k
    · subst hlk; simp only [↓reduceIte]
      exact continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_comp ψ l c)
    · simp only [hlk, ↓reduceIte]; exact continuous_const
  exact (((isBoxC1_comp ψ k b).2 l a).1.sub ((isBoxC1_comp ψ l a).2 k b).1).add h3

lemma boxOneFormDiv_add {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ φ : BoxOneFormPolyL2 N Λ β d) (U : FiniteBoxConfig N Λ) :
    boxOneFormDiv β Λ (ψ + φ).toRaw U = boxOneFormDiv β Λ ψ.toRaw U + boxOneFormDiv β Λ φ.toRaw U := by
  unfold boxOneFormDiv oneFormAdjDeriv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hD : WilsonHessianBakryEmery.boxDeriv Λ l a ((ψ + φ).toRaw l a) U =
      WilsonHessianBakryEmery.boxDeriv Λ l a (ψ.toRaw l a) U +
      WilsonHessianBakryEmery.boxDeriv Λ l a (φ.toRaw l a) U := by
    rcases isBoxC2_comp ψ l a with ⟨amb1, h1, he1⟩
    rcases isBoxC2_comp φ l a with ⟨amb2, h2, he2⟩
    rw [boxDeriv_eq_amb l a ((h1.of_le (by norm_num)).add (h2.of_le (by norm_num)))
          (fun V => by change ψ.toRaw l a V + φ.toRaw l a V = _; rw [he1 V, he2 V]) U,
        boxDeriv_eq_amb l a (h1.of_le (by norm_num)) he1 U,
        boxDeriv_eq_amb l a (h2.of_le (by norm_num)) he2 U]
    exact boxLeftDerivMatAmb_add l (gellMann N a) (h1.of_le (by norm_num)) (h2.of_le (by norm_num)) (boxMatrixVal U)
  rw [hD]; change -_ + _ * (ψ.toRaw l a U + φ.toRaw l a U) = _; ring

lemma boxOneFormDiv_smul {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (r : ℝ) (ψ : BoxOneFormPolyL2 N Λ β d) (U : FiniteBoxConfig N Λ) :
    boxOneFormDiv β Λ (r • ψ).toRaw U = r * boxOneFormDiv β Λ ψ.toRaw U := by
  unfold boxOneFormDiv oneFormAdjDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hD : WilsonHessianBakryEmery.boxDeriv Λ l a ((r • ψ).toRaw l a) U =
      r * WilsonHessianBakryEmery.boxDeriv Λ l a (ψ.toRaw l a) U := by
    rcases isBoxC2_comp ψ l a with ⟨amb, h1, he1⟩
    rw [boxDeriv_eq_amb l a ((contDiff_const (c := r)).mul (h1.of_le (by norm_num)))
          (fun V => by change r * ψ.toRaw l a V = _; rw [he1 V]) U,
        boxDeriv_eq_amb l a (h1.of_le (by norm_num)) he1 U]
    exact boxLeftDerivMatAmb_const_mul l (gellMann N a) r (h1.of_le (by norm_num)) (boxMatrixVal U)
  rw [hD]; change -_ + _ * (r * ψ.toRaw l a U) = _; ring

lemma boxOneFormCurl_add {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ φ : BoxOneFormPolyL2 N Λ β d) (l : Λ.boxLinks) (a : GellMannIndex N)
    (k : Λ.boxLinks) (b : GellMannIndex N) (U : FiniteBoxConfig N Λ) :
    boxOneFormCurl Λ (ψ + φ).toRaw l a k b U =
      boxOneFormCurl Λ ψ.toRaw l a k b U + boxOneFormCurl Λ φ.toRaw l a k b U := by
  unfold boxOneFormCurl
  have hD1 : WilsonHessianBakryEmery.boxDeriv Λ l a ((ψ + φ).toRaw k b) U =
      WilsonHessianBakryEmery.boxDeriv Λ l a (ψ.toRaw k b) U +
      WilsonHessianBakryEmery.boxDeriv Λ l a (φ.toRaw k b) U := by
    rcases isBoxC2_comp ψ k b with ⟨amb1, h1, he1⟩
    rcases isBoxC2_comp φ k b with ⟨amb2, h2, he2⟩
    rw [boxDeriv_eq_amb l a ((h1.of_le (by norm_num)).add (h2.of_le (by norm_num)))
          (fun V => by change ψ.toRaw k b V + φ.toRaw k b V = _; rw [he1 V, he2 V]) U,
        boxDeriv_eq_amb l a (h1.of_le (by norm_num)) he1 U,
        boxDeriv_eq_amb l a (h2.of_le (by norm_num)) he2 U]
    exact boxLeftDerivMatAmb_add l (gellMann N a) (h1.of_le (by norm_num)) (h2.of_le (by norm_num)) (boxMatrixVal U)
  have hD2 : WilsonHessianBakryEmery.boxDeriv Λ k b ((ψ + φ).toRaw l a) U =
      WilsonHessianBakryEmery.boxDeriv Λ k b (ψ.toRaw l a) U +
      WilsonHessianBakryEmery.boxDeriv Λ k b (φ.toRaw l a) U := by
    rcases isBoxC2_comp ψ l a with ⟨amb1, h1, he1⟩
    rcases isBoxC2_comp φ l a with ⟨amb2, h2, he2⟩
    rw [boxDeriv_eq_amb k b ((h1.of_le (by norm_num)).add (h2.of_le (by norm_num)))
          (fun V => by change ψ.toRaw l a V + φ.toRaw l a V = _; rw [he1 V, he2 V]) U,
        boxDeriv_eq_amb k b (h1.of_le (by norm_num)) he1 U,
        boxDeriv_eq_amb k b (h2.of_le (by norm_num)) he2 U]
    exact boxLeftDerivMatAmb_add k (gellMann N b) (h1.of_le (by norm_num)) (h2.of_le (by norm_num)) (boxMatrixVal U)
  rw [hD1, hD2]
  by_cases hlk : l = k
  · subst hlk; simp only [↓reduceIte]
    have hsum : ∑ c : GellMannIndex N, structureConst N a b c * (ψ + φ).toRaw l c U =
        (∑ c : GellMannIndex N, structureConst N a b c * ψ.toRaw l c U) +
        (∑ c : GellMannIndex N, structureConst N a b c * φ.toRaw l c U) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      change _ * (ψ.toRaw l c U + φ.toRaw l c U) = _; ring
    rw [hsum]; ring
  · simp only [hlk, ↓reduceIte, add_zero]; ring

lemma boxOneFormCurl_smul {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (r : ℝ) (ψ : BoxOneFormPolyL2 N Λ β d) (l : Λ.boxLinks) (a : GellMannIndex N)
    (k : Λ.boxLinks) (b : GellMannIndex N) (U : FiniteBoxConfig N Λ) :
    boxOneFormCurl Λ (r • ψ).toRaw l a k b U = r * boxOneFormCurl Λ ψ.toRaw l a k b U := by
  unfold boxOneFormCurl
  have hD1 : WilsonHessianBakryEmery.boxDeriv Λ l a ((r • ψ).toRaw k b) U =
      r * WilsonHessianBakryEmery.boxDeriv Λ l a (ψ.toRaw k b) U := by
    rcases isBoxC2_comp ψ k b with ⟨amb, h1, he1⟩
    rw [boxDeriv_eq_amb l a ((contDiff_const (c := r)).mul (h1.of_le (by norm_num)))
          (fun V => by change r * ψ.toRaw k b V = _; rw [he1 V]) U,
        boxDeriv_eq_amb l a (h1.of_le (by norm_num)) he1 U]
    exact boxLeftDerivMatAmb_const_mul l (gellMann N a) r (h1.of_le (by norm_num)) (boxMatrixVal U)
  have hD2 : WilsonHessianBakryEmery.boxDeriv Λ k b ((r • ψ).toRaw l a) U =
      r * WilsonHessianBakryEmery.boxDeriv Λ k b (ψ.toRaw l a) U := by
    rcases isBoxC2_comp ψ l a with ⟨amb, h1, he1⟩
    rw [boxDeriv_eq_amb k b ((contDiff_const (c := r)).mul (h1.of_le (by norm_num)))
          (fun V => by change r * ψ.toRaw l a V = _; rw [he1 V]) U,
        boxDeriv_eq_amb k b (h1.of_le (by norm_num)) he1 U]
    exact boxLeftDerivMatAmb_const_mul k (gellMann N b) r (h1.of_le (by norm_num)) (boxMatrixVal U)
  rw [hD1, hD2]
  by_cases hlk : l = k
  · subst hlk; simp only [↓reduceIte]
    have hsum : ∑ c : GellMannIndex N, structureConst N a b c * (r • ψ).toRaw l c U =
        r * ∑ c : GellMannIndex N, structureConst N a b c * ψ.toRaw l c U := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      change _ * (r * ψ.toRaw l c U) = _; ring
    rw [hsum]; ring
  · simp only [hlk, ↓reduceIte, add_zero]; ring

lemma wittenFormQ0_add_left {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ₁ ψ₂ φ : BoxOneFormPolyL2 N Λ β d) :
    wittenFormQ0 N Λ β (ψ₁ + ψ₂).toRaw φ.toRaw =
      wittenFormQ0 N Λ β ψ₁.toRaw φ.toRaw + wittenFormQ0 N Λ β ψ₂.toRaw φ.toRaw := by
  unfold wittenFormQ0
  have hdiv : ∫ U, boxOneFormDiv β Λ (ψ₁ + ψ₂).toRaw U * boxOneFormDiv β Λ φ.toRaw U ∂(boxWilsonMeasure N β Λ) =
      (∫ U, boxOneFormDiv β Λ ψ₁.toRaw U * boxOneFormDiv β Λ φ.toRaw U ∂(boxWilsonMeasure N β Λ)) +
      (∫ U, boxOneFormDiv β Λ ψ₂.toRaw U * boxOneFormDiv β Λ φ.toRaw U ∂(boxWilsonMeasure N β Λ)) := by
    have hpt : (fun U => boxOneFormDiv β Λ (ψ₁ + ψ₂).toRaw U * boxOneFormDiv β Λ φ.toRaw U) =
        fun U => boxOneFormDiv β Λ ψ₁.toRaw U * boxOneFormDiv β Λ φ.toRaw U +
          boxOneFormDiv β Λ ψ₂.toRaw U * boxOneFormDiv β Λ φ.toRaw U := by
      funext U; rw [boxOneFormDiv_add]; ring
    rw [hpt]
    exact integral_add (integrable_of_continuous_prod ((continuous_boxOneFormDiv ψ₁).mul (continuous_boxOneFormDiv φ)))
      (integrable_of_continuous_prod ((continuous_boxOneFormDiv ψ₂).mul (continuous_boxOneFormDiv φ)))
  have hcurl : ∀ l a k b,
      ∫ U, boxOneFormCurl Λ (ψ₁ + ψ₂).toRaw l a k b U * boxOneFormCurl Λ φ.toRaw l a k b U ∂(boxWilsonMeasure N β Λ) =
      (∫ U, boxOneFormCurl Λ ψ₁.toRaw l a k b U * boxOneFormCurl Λ φ.toRaw l a k b U ∂(boxWilsonMeasure N β Λ)) +
      (∫ U, boxOneFormCurl Λ ψ₂.toRaw l a k b U * boxOneFormCurl Λ φ.toRaw l a k b U ∂(boxWilsonMeasure N β Λ)) := by
    intro l a k b
    have hpt : (fun U => boxOneFormCurl Λ (ψ₁ + ψ₂).toRaw l a k b U * boxOneFormCurl Λ φ.toRaw l a k b U) =
        fun U => boxOneFormCurl Λ ψ₁.toRaw l a k b U * boxOneFormCurl Λ φ.toRaw l a k b U +
          boxOneFormCurl Λ ψ₂.toRaw l a k b U * boxOneFormCurl Λ φ.toRaw l a k b U := by
      funext U; rw [boxOneFormCurl_add]; ring
    rw [hpt]
    exact integral_add
      (integrable_of_continuous_prod ((continuous_boxOneFormCurl ψ₁ l a k b).mul (continuous_boxOneFormCurl φ l a k b)))
      (integrable_of_continuous_prod ((continuous_boxOneFormCurl ψ₂ l a k b).mul (continuous_boxOneFormCurl φ l a k b)))
  simp_rw [hdiv, hcurl, Finset.sum_add_distrib]
  ring

lemma wittenFormQ0_smul_left {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (r : ℝ) (ψ φ : BoxOneFormPolyL2 N Λ β d) :
    wittenFormQ0 N Λ β (r • ψ).toRaw φ.toRaw = r * wittenFormQ0 N Λ β ψ.toRaw φ.toRaw := by
  unfold wittenFormQ0
  have hdiv : ∫ U, boxOneFormDiv β Λ (r • ψ).toRaw U * boxOneFormDiv β Λ φ.toRaw U ∂(boxWilsonMeasure N β Λ) =
      r * ∫ U, boxOneFormDiv β Λ ψ.toRaw U * boxOneFormDiv β Λ φ.toRaw U ∂(boxWilsonMeasure N β Λ) := by
    have hpt : (fun U => boxOneFormDiv β Λ (r • ψ).toRaw U * boxOneFormDiv β Λ φ.toRaw U) =
        fun U => r * (boxOneFormDiv β Λ ψ.toRaw U * boxOneFormDiv β Λ φ.toRaw U) := by
      funext U; rw [boxOneFormDiv_smul]; ring
    rw [hpt, integral_const_mul]
  have hcurl : ∀ l a k b,
      ∫ U, boxOneFormCurl Λ (r • ψ).toRaw l a k b U * boxOneFormCurl Λ φ.toRaw l a k b U ∂(boxWilsonMeasure N β Λ) =
      r * ∫ U, boxOneFormCurl Λ ψ.toRaw l a k b U * boxOneFormCurl Λ φ.toRaw l a k b U ∂(boxWilsonMeasure N β Λ) := by
    intro l a k b
    have hpt : (fun U => boxOneFormCurl Λ (r • ψ).toRaw l a k b U * boxOneFormCurl Λ φ.toRaw l a k b U) =
        fun U => r * (boxOneFormCurl Λ ψ.toRaw l a k b U * boxOneFormCurl Λ φ.toRaw l a k b U) := by
      funext U; rw [boxOneFormCurl_smul]; ring
    rw [hpt, integral_const_mul]
  simp_rw [hdiv, hcurl, ← Finset.mul_sum]
  ring

lemma wittenFormQ0_add_right {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (ψ φ₁ φ₂ : BoxOneFormPolyL2 N Λ β d) :
    wittenFormQ0 N Λ β ψ.toRaw (φ₁ + φ₂).toRaw =
      wittenFormQ0 N Λ β ψ.toRaw φ₁.toRaw + wittenFormQ0 N Λ β ψ.toRaw φ₂.toRaw := by
  rw [wittenFormQ0_symm, wittenFormQ0_add_left, wittenFormQ0_symm, wittenFormQ0_symm N Λ β φ₂.toRaw]

lemma wittenFormQ0_smul_right {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ}
    (r : ℝ) (ψ φ : BoxOneFormPolyL2 N Λ β d) :
    wittenFormQ0 N Λ β ψ.toRaw (r • φ).toRaw = r * wittenFormQ0 N Λ β ψ.toRaw φ.toRaw := by
  rw [wittenFormQ0_symm, wittenFormQ0_smul_left, wittenFormQ0_symm]

lemma wittenFormQ0_sum_right {N : ℕ} {Λ : SymmetricBox} {β : ℝ} {d : ℕ} {ι : Type*}
    (s : Finset ι) (ψ : BoxOneFormPolyL2 N Λ β d) (φ : ι → BoxOneFormPolyL2 N Λ β d) :
    wittenFormQ0 N Λ β ψ.toRaw (∑ i ∈ s, φ i).toRaw =
      ∑ i ∈ s, wittenFormQ0 N Λ β ψ.toRaw (φ i).toRaw := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : wittenFormQ0 N Λ β ψ.toRaw (0 : BoxOneFormPolyL2 N Λ β d).toRaw =
          wittenFormQ0 N Λ β ψ.toRaw ((0 : ℝ) • ψ).toRaw := by
        congr 1; simp
      rw [h0, wittenFormQ0_smul_right, zero_mul]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, wittenFormQ0_add_right, ih]

/-- **Finite-Dimensional 1-Form Witten–Galerkin Solver** on `BoxOneFormPolyL2 N Λ β d`:
    for `0 ≤ β < N² / 48` and any intrinsic `IsBoxC1` observable `F`, there exists a unique
    polynomial 1-form `ψ_d ∈ BoxOneFormPolyL2 N Λ β d` solving `𝒬₀(ψ_d, φ) = ⟨dF, φ⟩_μ` for all `φ`. -/
theorem exists_galerkin_oneForm_solution {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) (hκ0 : 0 < (N : ℝ) / 4 - 12 * β / (N : ℝ)) (d : ℕ)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : SUNHaarPoincareTensor.IsBoxC1 N Λ F) :
    ∃ ψ : BoxOneFormPolyL2 N Λ β d,
      ∀ φ : BoxOneFormPolyL2 N Λ β d,
        wittenFormQ0 N Λ β ψ.toRaw φ.toRaw =
          ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            ∫ U, WilsonHessianBakryEmery.boxDeriv Λ l a F U * φ.toRaw l a U
              ∂(boxWilsonMeasure N β Λ) := by
  let E := BoxOneFormPolyL2 N Λ β d
  let b := stdOrthonormalBasis ℝ E
  let A : E →ₗ[ℝ] E :=
    { toFun := fun ψ => ∑ i, wittenFormQ0 N Λ β ψ.toRaw (b i).toRaw • b i
      map_add' := fun ψ₁ ψ₂ => by
        dsimp only [E] at *
        simp_rw [wittenFormQ0_add_left, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r ψ => by
        dsimp only [E] at *
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [wittenFormQ0_smul_left, mul_smul] }
  have hA_inner : ∀ ψ φ : E, inner ℝ (A ψ) φ = wittenFormQ0 N Λ β ψ.toRaw φ.toRaw := by
    intro ψ φ
    dsimp only [A]
    rw [LinearMap.coe_mk, AddHom.coe_mk, sum_inner]
    simp_rw [real_inner_smul_left]
    have hrepr : φ = ∑ i, inner ℝ (b i) φ • b i := (b.sum_repr' φ).symm
    conv_rhs => rw [hrepr]
    rw [wittenFormQ0_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wittenFormQ0_smul_right]; ring
  -- Coercivity at `α = 0` proves `A` is injective, hence surjective by finite-dimensionality
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    have hcoerc := weighted_wittenFormQ0_coercive (show 1 ≤ N by omega) Λ hβ le_rfl ψ.toRaw (isBoxC2_comp ψ)
    have hcoeff : (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp 0) = (N : ℝ) / 4 - 12 * β / (N : ℝ) := by
      rw [Real.exp_zero]; ring
    have hW1 : weightOneForm (fun l : Λ.boxLinks => Real.exp (2 * 0 * (l.1.site 0 : ℝ))) ψ.toRaw = ψ.toRaw := by
      funext l a U; simp [weightOneForm]
    have hnorm : (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ∫ U, Real.exp (2 * 0 * (l.1.site 0 : ℝ)) * (ψ.toRaw l a U) ^ 2 ∂(boxWilsonMeasure N β Λ)) = ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq]; simp
    rw [hcoeff, hW1, hnorm, ← hA_inner ψ ψ, hψ, inner_zero_left] at hcoerc
    have hnorm0 : ‖ψ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ψ‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hA_surj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hA_inj
  -- Linear functional `φ ↦ ⟨dF, φ⟩_μ` represented via orthonormal basis `b`
  let L_F : E →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ∫ U, WilsonHessianBakryEmery.boxDeriv Λ l a F U * φ.toRaw l a U ∂(boxWilsonMeasure N β Λ)
      map_add' := fun φ₁ φ₂ => by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
        have hpt : (fun U => WilsonHessianBakryEmery.boxDeriv Λ l a F U * (φ₁ + φ₂).toRaw l a U) =
            fun U => WilsonHessianBakryEmery.boxDeriv Λ l a F U * φ₁.toRaw l a U +
              WilsonHessianBakryEmery.boxDeriv Λ l a F U * φ₂.toRaw l a U := by
          funext U; change _ * (φ₁.toRaw l a U + φ₂.toRaw l a U) = _; ring
        rw [hpt]
        exact integral_add (integrable_of_continuous_prod ((hF.2 l a).1.mul (continuous_comp φ₁ l a)))
          (integrable_of_continuous_prod ((hF.2 l a).1.mul (continuous_comp φ₂ l a)))
      map_smul' := fun r φ => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
        have hpt : (fun U => WilsonHessianBakryEmery.boxDeriv Λ l a F U * (r • φ).toRaw l a U) =
            fun U => r * (WilsonHessianBakryEmery.boxDeriv Λ l a F U * φ.toRaw l a U) := by
          funext U; change _ * (r * φ.toRaw l a U) = _; ring
        rw [hpt, integral_const_mul] }
  let η : E := ∑ i, L_F (b i) • b i
  have hη_inner : ∀ φ : E, inner ℝ η φ = L_F φ := by
    intro φ
    dsimp only [η]
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    have hrepr : φ = ∑ i, inner ℝ (b i) φ • b i := (b.sum_repr' φ).symm
    conv_rhs => rw [hrepr, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  obtain ⟨ψ, hψ⟩ := hA_surj η
  refine ⟨ψ, fun φ => ?_⟩
  rw [← hA_inner ψ φ, hψ, hη_inner φ]
  rfl

end BoxOneFormPolyL2

set_option maxHeartbeats 1200000 in
/-- **Theorem 3.5 (Unconditional Volume-Uniform Weighted Helffer–Sjöstrand Exponential Decay)**:
    completely discharges `YM-W601`'s `C³` Poisson regularity hypothesis `hPoisson` for ALL
    intrinsic `SUNHaarPoincareTensor.IsBoxC1` observables on `0 ≤ β < N² / 48`
    (`κ_α = N / 4 - (3 β / N) (1 + 3 e^α) > 0`), via single-degree `ε`-elimination on
    `BoxOneFormPolyL2 N Λ β d₀` + `exists_poly_langevin_approx`. -/
theorem unconditional_weighted_helffer_sjostrand_decay {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hκ : 0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))
    {F G : FiniteBoxConfig N Λ → ℝ} (tF tG : ℤ)
    (hF : SUNHaarPoincareTensor.IsBoxC1 N Λ F)
    (hG : SUNHaarPoincareTensor.IsBoxC1 N Λ G)
    (hsuppF : ∀ l : Λ.boxLinks, tF < l.1.site 0 → ∀ a U, WilsonHessianBakryEmery.boxDeriv Λ l a F U = 0)
    (hsuppG : ∀ l : Λ.boxLinks, l.1.site 0 < tG → ∀ a U, WilsonHessianBakryEmery.boxDeriv Λ l a G U = 0) :
    |(boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re| ≤
      ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
        Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
        Real.sqrt (boxDirichletEnergy N Λ β F) *
        Real.sqrt (boxDirichletEnergy N Λ β G) := by
  set κ_α := (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)
  set κ_0 := (N : ℝ) / 4 - 12 * β / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hexp_ge1 : 1 ≤ Real.exp α := Real.one_le_exp hα
  have hκ0_ge : κ_α ≤ κ_0 := by
    dsimp only [κ_α, κ_0]
    have h1 : 4 ≤ 1 + 3 * Real.exp α := by linarith
    have h2 : (3 * β / (N : ℝ)) * 4 ≤ (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h2' : 12 * β / (N : ℝ) = (3 * β / (N : ℝ)) * 4 := by ring
    linarith
  have hκ0_pos : 0 < κ_0 := lt_of_lt_of_le hκ hκ0_ge
  -- Identify `boxDirichletEnergy` with `∫ boxGamma dμ_{Λ,β}`
  have hEF_eq : boxDirichletEnergy N Λ β F =
      ∫ U, WilsonHessianBakryEmery.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ) := by
    rw [boxDirichletEnergy_eq, integral_boxWilsonMeasure_eq]; rfl
  have hEG_eq : boxDirichletEnergy N Λ β G =
      ∫ U, WilsonHessianBakryEmery.boxGamma N Λ G U ∂(boxWilsonMeasure N β Λ) := by
    rw [boxDirichletEnergy_eq, integral_boxWilsonMeasure_eq]; rfl
  set E_F := boxDirichletEnergy N Λ β F
  set E_G := boxDirichletEnergy N Λ β G
  have hEF_nn : 0 ≤ E_F := boxDirichletEnergy_nonneg Λ β F
  have hEG_nn : 0 ≤ E_G := boxDirichletEnergy_nonneg Λ β G
  -- Mean-zero versions `F0`, `G0` and exact covariance representation
  set mF := ∫ U, F U ∂(boxWilsonMeasure N β Λ)
  set mG := ∫ U, G U ∂(boxWilsonMeasure N β Λ)
  let F0 : FiniteBoxConfig N Λ → ℝ := fun U => F U - mF
  let G0 : FiniteBoxConfig N Λ → ℝ := fun U => G U - mG
  have hF0_c : Continuous F0 := hF.1.sub continuous_const
  have hG0_c : Continuous G0 := hG.1.sub continuous_const
  have hG0_mean : ∫ U, G0 U ∂(boxWilsonMeasure N β Λ) = 0 := by
    dsimp only [G0]
    rw [integral_sub (integrable_of_continuous_prod hG.1) (integrable_const mG), integral_const]
    simp [mG]
  have hcov_eq : (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re =
      ∫ U, F0 U * G0 U ∂(boxWilsonMeasure N β Λ) := by
    rw [re_boxWilsonCovariance_ofReal β Λ hF.1 hG.1,
      ← integral_boxWilsonMeasure_eq_re_expectation N β Λ F]
    change (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * ((F U - mF) * G U) ∂(boxHaarMeasure N Λ) = _
    rw [← integral_boxWilsonMeasure_eq N β Λ]
    have hpt : (fun U => (F U - mF) * G U) = fun U => F0 U * G0 U + mG * F0 U := by
      funext U; dsimp only [F0, G0]; ring
    have hF0_mean : ∫ U, F0 U ∂(boxWilsonMeasure N β Λ) = 0 := by
      dsimp only [F0]
      rw [integral_sub (integrable_of_continuous_prod hF.1) (integrable_const mF), integral_const]
      simp [mF]
    have hint1 : Integrable (fun U => F0 U * G0 U) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod (hF0_c.mul hG0_c)
    have hint2 : Integrable (fun U => mG * F0 U) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod (continuous_const.mul hF0_c)
    rw [hpt, integral_add hint1 hint2, integral_const_mul, hF0_mean, mul_zero, add_zero]
  -- Single-`d` `ε`-elimination via `le_of_forall_pos_le_add`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C_F := Real.sqrt (κ_0⁻¹ * E_F) + Real.sqrt (∫ U, (F0 U) ^ 2 ∂(boxWilsonMeasure N β Λ))
  have hCF_nn : 0 ≤ C_F := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hCF1_pos : 0 < C_F + 1 := by linarith
  -- Step 1: Pick ONE polynomial `v ∈ BoxPolyDegLe N Λ d₀` with `‖-L v - G0‖_{μ_β} < ε / (C_F + 1)`
  obtain ⟨d₀, v, hv_err⟩ := exists_poly_langevin_approx hN Λ hβ hG0_c hG0_mean (div_pos hε hCF1_pos)
  -- Step 2: Solve the finite-dimensional 1-form Witten–Galerkin equation at degree `d₀`
  obtain ⟨ψ, hψ_eq⟩ := BoxOneFormPolyL2.exists_galerkin_oneForm_solution hN Λ hβ hκ0_pos d₀ hF
  -- Helper: Cauchy–Schwarz for weighted 1-form against `dF` and `dG`
  let ω : Λ.boxLinks → ℝ := fun l => Real.exp (2 * α * (l.1.site 0 : ℝ))
  set A_ψ := ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
    ∫ U, ω l * (ψ.toRaw l a U) ^ 2 ∂(boxWilsonMeasure N β Λ)
  have hAψ_nn : 0 ≤ A_ψ := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
    integral_nonneg fun U => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  -- Test 1: `φ = W_α ψ` gives `√A_ψ ≤ κ_α⁻¹ * exp(α tF) * √E_F`
  have hAψ_bound : Real.sqrt A_ψ ≤ κ_α⁻¹ * Real.exp (α * (tF : ℝ)) * Real.sqrt E_F := by
    have hcoerc := weighted_wittenFormQ0_coercive (show 1 ≤ N by omega) Λ hβ hα ψ.toRaw
      (BoxOneFormPolyL2.isBoxC2_comp ψ)
    have htest := hψ_eq (BoxOneFormPolyL2.weight ω ψ)
    rw [wittenFormQ0_symm, BoxOneFormPolyL2.toRaw_weight] at htest
    -- Pointwise weighted Cauchy–Schwarz on `supp(dF) ⊆ {x₀ ≤ tF}`
    have hDF_bound :
        ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          ∫ U, WilsonHessianBakryEmery.boxDeriv Λ l a F U * (ω l * ψ.toRaw l a U) ∂(boxWilsonMeasure N β Λ) ≤
        Real.exp (α * (tF : ℝ)) * Real.sqrt A_ψ * Real.sqrt E_F := by
      let S_idx := Finset.univ (α := Λ.boxLinks × GellMannIndex N)
      have hsum_int :
          (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            ∫ U, WilsonHessianBakryEmery.boxDeriv Λ l a F U * (ω l * ψ.toRaw l a U) ∂(boxWilsonMeasure N β Λ)) =
          ∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            WilsonHessianBakryEmery.boxDeriv Λ l a F U * (ω l * ψ.toRaw l a U)) ∂(boxWilsonMeasure N β Λ) := by
        have hint_DF : ∀ l a, Integrable (fun U => WilsonHessianBakryEmery.boxDeriv Λ l a F U *
            (ω l * ψ.toRaw l a U)) (boxWilsonMeasure N β Λ) := fun l a =>
          integrable_of_continuous_prod ((hF.2 l a).1.mul (continuous_const.mul (BoxOneFormPolyL2.continuous_comp ψ l a)))
        rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_DF l a]
        refine Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun a _ => hint_DF l a).symm
      have hA_int : A_ψ = ∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2)
          ∂(boxWilsonMeasure N β Λ) := by
        dsimp only [A_ψ]
        have hint_A : ∀ l a, Integrable (fun U => ω l * (ψ.toRaw l a U) ^ 2) (boxWilsonMeasure N β Λ) := fun l a =>
          integrable_of_continuous_prod (continuous_const.mul ((BoxOneFormPolyL2.continuous_comp ψ l a).pow 2))
        rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_A l a]
        refine Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun a _ => hint_A l a).symm
      have hpt_cs : ∀ U : FiniteBoxConfig N Λ,
          (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            WilsonHessianBakryEmery.boxDeriv Λ l a F U * (ω l * ψ.toRaw l a U)) ≤
          Real.exp (α * (tF : ℝ)) *
            Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2) *
            Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ F U) := by
        intro U
        let x : Λ.boxLinks × GellMannIndex N → ℝ := fun p =>
          Real.exp (α * (p.1.1.site 0 : ℝ)) * ψ.toRaw p.1 p.2 U
        let y : Λ.boxLinks × GellMannIndex N → ℝ := fun p =>
          Real.exp (α * (p.1.1.site 0 : ℝ)) * WilsonHessianBakryEmery.boxDeriv Λ p.1 p.2 F U
        have hxy : (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            WilsonHessianBakryEmery.boxDeriv Λ l a F U * (ω l * ψ.toRaw l a U)) = ∑ p ∈ S_idx, x p * y p := by
          rw [← Fintype.sum_prod_type']
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [x, y, ω]
          have hexp : Real.exp (α * (p.1.1.site 0 : ℝ)) * Real.exp (α * (p.1.1.site 0 : ℝ)) =
              Real.exp (2 * α * (p.1.1.site 0 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          calc WilsonHessianBakryEmery.boxDeriv Λ p.1 p.2 F U * (Real.exp (2 * α * (p.1.1.site 0 : ℝ)) * ψ.toRaw p.1 p.2 U)
              = WilsonHessianBakryEmery.boxDeriv Λ p.1 p.2 F U *
                  ((Real.exp (α * (p.1.1.site 0 : ℝ)) * Real.exp (α * (p.1.1.site 0 : ℝ))) * ψ.toRaw p.1 p.2 U) := by rw [hexp]
            _ = _ := by ring
        have hx2 : ∑ p ∈ S_idx, (x p) ^ 2 =
            ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2 := by
          rw [← Fintype.sum_prod_type']
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [x, ω]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        have hy2 : ∑ p ∈ S_idx, (y p) ^ 2 ≤ Real.exp (2 * α * (tF : ℝ)) * WilsonHessianBakryEmery.boxGamma N Λ F U := by
          unfold WilsonHessianBakryEmery.boxGamma boxGammaBilin
          rw [← Fintype.sum_prod_type', Finset.mul_sum]
          refine Finset.sum_le_sum fun p _ => ?_
          dsimp only [y]
          by_cases hgt : tF < p.1.1.site 0
          · rw [hsuppF p.1 hgt p.2 U]; simp
          · push Not at hgt
            have hle : (p.1.1.site 0 : ℝ) ≤ (tF : ℝ) := by exact_mod_cast hgt
            have hexp : Real.exp (2 * α * (p.1.1.site 0 : ℝ)) ≤ Real.exp (2 * α * (tF : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            rw [mul_pow, ← Real.exp_nat_mul, ← sq]
            have hrew : (2 : ℕ) * (α * (p.1.1.site 0 : ℝ)) = 2 * α * (p.1.1.site 0 : ℝ) := by push_cast; ring
            rw [hrew]; exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_idx x y
        rw [hx2] at hcs
        have hsqA_nn : 0 ≤ ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2 :=
          Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        have hprod := hcs.trans (mul_le_mul_of_nonneg_left hy2 hsqA_nn)
        have hsqrt : ∑ p ∈ S_idx, x p * y p ≤
            Real.sqrt ((∑ l, ∑ a, ω l * (ψ.toRaw l a U) ^ 2) * (Real.exp (2 * α * (tF : ℝ)) * WilsonHessianBakryEmery.boxGamma N Λ F U)) := by
          calc ∑ p ∈ S_idx, x p * y p ≤ |∑ p ∈ S_idx, x p * y p| := le_abs_self _
            _ = Real.sqrt ((∑ p ∈ S_idx, x p * y p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ _ := Real.sqrt_le_sqrt hprod
        rw [Real.sqrt_mul hsqA_nn, Real.sqrt_mul (Real.exp_pos _).le] at hsqrt
        have hexp_sq : Real.sqrt (Real.exp (2 * α * (tF : ℝ))) = Real.exp (α * (tF : ℝ)) := by
          have h2 : Real.exp (2 * α * (tF : ℝ)) = (Real.exp (α * (tF : ℝ))) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [h2, Real.sqrt_sq (Real.exp_pos _).le]
        rw [hexp_sq] at hsqrt; rw [hxy]; linarith
      have hc_l : Continuous (fun U => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          WilsonHessianBakryEmery.boxDeriv Λ l a F U * (ω l * ψ.toRaw l a U)) :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
          (hF.2 l a).1.mul (continuous_const.mul (BoxOneFormPolyL2.continuous_comp ψ l a))
      have hc_A : Continuous (fun U => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2) :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
          continuous_const.mul ((BoxOneFormPolyL2.continuous_comp ψ l a).pow 2)
      have hc_F : Continuous (WilsonHessianBakryEmery.boxGamma N Λ F) :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ((hF.2 l a).1).mul (hF.2 l a).1
      rw [hsum_int]
      have hint_r : Integrable (fun U => Real.exp (α * (tF : ℝ)) *
          Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2) *
          Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ F U)) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod ((continuous_const.mul (Real.continuous_sqrt.comp hc_A)).mul
          (Real.continuous_sqrt.comp hc_F))
      have hm := integral_mono (integrable_of_continuous_prod (μ := boxWilsonMeasure N β Λ) hc_l) hint_r hpt_cs
      have hfactor : (fun U => Real.exp (α * (tF : ℝ)) *
          Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2) *
          Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ F U)) =
          fun U => Real.exp (α * (tF : ℝ)) *
            (Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2) *
             Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ F U)) := by funext U; ring
      rw [hfactor, integral_const_mul] at hm
      have hics := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt (μ := boxWilsonMeasure N β Λ)
        (f := fun U => Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2))
        (g := fun U => Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ F U))
        (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hc_A).pow 2))
        (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hc_F).pow 2))
        (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hc_A).mul (Real.continuous_sqrt.comp hc_F))))
      have hsq1 : ∀ U, (Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2)) ^ 2 =
          ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2 := fun U =>
        Real.sq_sqrt (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      have hsq2 : ∀ U, (Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ F U)) ^ 2 =
          WilsonHessianBakryEmery.boxGamma N Λ F U := fun U =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      simp_rw [hsq1, hsq2] at hics
      rw [← hA_int, ← hEF_eq] at hics
      calc _ ≤ Real.exp (α * (tF : ℝ)) * (Real.sqrt A_ψ * Real.sqrt E_F) :=
            hm.trans (mul_le_mul_of_nonneg_left hics (Real.exp_pos _).le)
        _ = Real.exp (α * (tF : ℝ)) * Real.sqrt A_ψ * Real.sqrt E_F := by ring
    have hquad : κ_α * (Real.sqrt A_ψ) ^ 2 ≤ Real.exp (α * (tF : ℝ)) * Real.sqrt A_ψ * Real.sqrt E_F := by
      have hcoerc' : κ_α * A_ψ ≤ wittenFormQ0 N Λ β (weightOneForm ω ψ.toRaw) ψ.toRaw := hcoerc
      rw [Real.sq_sqrt hAψ_nn]
      exact hcoerc'.trans (htest.le.trans hDF_bound)
    by_cases hA0 : Real.sqrt A_ψ = 0
    · rw [hA0]; positivity
    · have hApos : 0 < Real.sqrt A_ψ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
      have hle : κ_α * Real.sqrt A_ψ ≤ Real.exp (α * (tF : ℝ)) * Real.sqrt E_F := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hκ.le)
      have hcancel : κ_α⁻¹ * (κ_α * Real.sqrt A_ψ) = Real.sqrt A_ψ := by field_simp [hκ.ne']
      linarith
  -- Bound `|⟨ψ, dG⟩_μ| ≤ κ_α⁻¹ * exp(-α (tG - tF)) * √E_F * √E_G`
  set pairingG := ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
    ∫ U, ψ.toRaw l a U * WilsonHessianBakryEmery.boxDeriv Λ l a G U ∂(boxWilsonMeasure N β Λ)
  have hpairingG_bound : |pairingG| ≤
      κ_α⁻¹ * Real.exp (-α * ((tG - tF : ℤ) : ℝ)) * Real.sqrt E_F * Real.sqrt E_G := by
    let S_idx := Finset.univ (α := Λ.boxLinks × GellMannIndex N)
    have hsum_int : pairingG =
        ∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          ψ.toRaw l a U * WilsonHessianBakryEmery.boxDeriv Λ l a G U) ∂(boxWilsonMeasure N β Λ) := by
      dsimp only [pairingG]
      have hint_DG : ∀ l a, Integrable (fun U => ψ.toRaw l a U *
          WilsonHessianBakryEmery.boxDeriv Λ l a G U) (boxWilsonMeasure N β Λ) := fun l a =>
        integrable_of_continuous_prod ((BoxOneFormPolyL2.continuous_comp ψ l a).mul (hG.2 l a).1)
      rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_DG l a]
      refine Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun a _ => hint_DG l a).symm
    have hA_int : A_ψ = ∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2)
        ∂(boxWilsonMeasure N β Λ) := by
      dsimp only [A_ψ]
      have hint_A : ∀ l a, Integrable (fun U => ω l * (ψ.toRaw l a U) ^ 2) (boxWilsonMeasure N β Λ) := fun l a =>
        integrable_of_continuous_prod (continuous_const.mul ((BoxOneFormPolyL2.continuous_comp ψ l a).pow 2))
      rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_A l a]
      refine Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun a _ => hint_A l a).symm
    have hpt_cs : ∀ U : FiniteBoxConfig N Λ,
        |∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          ψ.toRaw l a U * WilsonHessianBakryEmery.boxDeriv Λ l a G U| ≤
        Real.exp (-α * (tG : ℝ)) *
          Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2) *
          Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ G U) := by
      intro U
      let x : Λ.boxLinks × GellMannIndex N → ℝ := fun p =>
        Real.exp (α * (p.1.1.site 0 : ℝ)) * ψ.toRaw p.1 p.2 U
      let y : Λ.boxLinks × GellMannIndex N → ℝ := fun p =>
        Real.exp (-α * (p.1.1.site 0 : ℝ)) * WilsonHessianBakryEmery.boxDeriv Λ p.1 p.2 G U
      have hxy : (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          ψ.toRaw l a U * WilsonHessianBakryEmery.boxDeriv Λ l a G U) = ∑ p ∈ S_idx, x p * y p := by
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [x, y]
        have hexp : Real.exp (α * (p.1.1.site 0 : ℝ)) * Real.exp (-α * (p.1.1.site 0 : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        calc ψ.toRaw p.1 p.2 U * WilsonHessianBakryEmery.boxDeriv Λ p.1 p.2 G U
            = (Real.exp (α * (p.1.1.site 0 : ℝ)) * Real.exp (-α * (p.1.1.site 0 : ℝ))) *
                ψ.toRaw p.1 p.2 U * WilsonHessianBakryEmery.boxDeriv Λ p.1 p.2 G U := by rw [hexp, one_mul]
          _ = _ := by ring
      have hx2 : ∑ p ∈ S_idx, (x p) ^ 2 =
          ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2 := by
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [x, ω]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      have hy2 : ∑ p ∈ S_idx, (y p) ^ 2 ≤ Real.exp (-2 * α * (tG : ℝ)) * WilsonHessianBakryEmery.boxGamma N Λ G U := by
        unfold WilsonHessianBakryEmery.boxGamma boxGammaBilin
        rw [← Fintype.sum_prod_type', Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        dsimp only [y]
        by_cases hlt : p.1.1.site 0 < tG
        · rw [hsuppG p.1 hlt p.2 U]; simp
        · push Not at hlt
          have hge : (tG : ℝ) ≤ (p.1.1.site 0 : ℝ) := by exact_mod_cast hlt
          have hexp : Real.exp (-2 * α * (p.1.1.site 0 : ℝ)) ≤ Real.exp (-2 * α * (tG : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          rw [mul_pow, ← Real.exp_nat_mul, ← sq]
          have hrew : (2 : ℕ) * (-α * (p.1.1.site 0 : ℝ)) = -2 * α * (p.1.1.site 0 : ℝ) := by push_cast; ring
          rw [hrew]; exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_idx x y
      rw [hx2] at hcs
      have hsqA_nn : 0 ≤ ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2 :=
        Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hprod := hcs.trans (mul_le_mul_of_nonneg_left hy2 hsqA_nn)
      have hsqrt : |∑ p ∈ S_idx, x p * y p| ≤
          Real.sqrt ((∑ l, ∑ a, ω l * (ψ.toRaw l a U) ^ 2) * (Real.exp (-2 * α * (tG : ℝ)) * WilsonHessianBakryEmery.boxGamma N Λ G U)) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hprod
      rw [Real.sqrt_mul hsqA_nn, Real.sqrt_mul (Real.exp_pos _).le] at hsqrt
      have hexp_sq : Real.sqrt (Real.exp (-2 * α * (tG : ℝ))) = Real.exp (-α * (tG : ℝ)) := by
        have h2 : Real.exp (-2 * α * (tG : ℝ)) = (Real.exp (-α * (tG : ℝ))) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [h2, Real.sqrt_sq (Real.exp_pos _).le]
      rw [hexp_sq] at hsqrt; rw [hxy]; linarith
    have hc_l : Continuous (fun U => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ψ.toRaw l a U * WilsonHessianBakryEmery.boxDeriv Λ l a G U) :=
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
        (BoxOneFormPolyL2.continuous_comp ψ l a).mul (hG.2 l a).1
    have hc_A : Continuous (fun U => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2) :=
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
        continuous_const.mul ((BoxOneFormPolyL2.continuous_comp ψ l a).pow 2)
    have hc_G : Continuous (WilsonHessianBakryEmery.boxGamma N Λ G) :=
      continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ((hG.2 l a).1).mul (hG.2 l a).1
    rw [hsum_int]
    have habs_int : |∫ U, (∑ l, ∑ a, ψ.toRaw l a U * WilsonHessianBakryEmery.boxDeriv Λ l a G U)
        ∂(boxWilsonMeasure N β Λ)| ≤
        ∫ U, |∑ l, ∑ a, ψ.toRaw l a U * WilsonHessianBakryEmery.boxDeriv Λ l a G U|
          ∂(boxWilsonMeasure N β Λ) := abs_integral_le_integral_abs
    have hint_r : Integrable (fun U => Real.exp (-α * (tG : ℝ)) *
        Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2) *
        Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ G U)) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod ((continuous_const.mul (Real.continuous_sqrt.comp hc_A)).mul
        (Real.continuous_sqrt.comp hc_G))
    have hm := integral_mono (integrable_of_continuous_prod (μ := boxWilsonMeasure N β Λ) hc_l.abs) hint_r hpt_cs
    have hfactor : (fun U => Real.exp (-α * (tG : ℝ)) *
        Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2) *
        Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ G U)) =
        fun U => Real.exp (-α * (tG : ℝ)) *
          (Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2) *
           Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ G U)) := by funext U; ring
    rw [hfactor, integral_const_mul] at hm
    have hics := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt (μ := boxWilsonMeasure N β Λ)
      (f := fun U => Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2))
      (g := fun U => Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ G U))
      (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hc_A).pow 2))
      (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hc_G).pow 2))
      (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hc_A).mul (Real.continuous_sqrt.comp hc_G))))
    have hsq1 : ∀ U, (Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2)) ^ 2 =
        ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ω l * (ψ.toRaw l a U) ^ 2 := fun U =>
      Real.sq_sqrt (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hsq2 : ∀ U, (Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ G U)) ^ 2 =
        WilsonHessianBakryEmery.boxGamma N Λ G U := fun U =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    simp_rw [hsq1, hsq2] at hics
    rw [← hA_int, ← hEG_eq] at hics
    have hexp_comb : Real.exp (-α * (tG : ℝ)) * Real.exp (α * (tF : ℝ)) =
        Real.exp (-α * ((tG - tF : ℤ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc |∫ U, (∑ l, ∑ a, ψ.toRaw l a U * WilsonHessianBakryEmery.boxDeriv Λ l a G U) ∂(boxWilsonMeasure N β Λ)|
        ≤ Real.exp (-α * (tG : ℝ)) * (Real.sqrt A_ψ * Real.sqrt E_G) :=
          habs_int.trans (hm.trans (mul_le_mul_of_nonneg_left hics (Real.exp_pos _).le))
      _ ≤ Real.exp (-α * (tG : ℝ)) * ((κ_α⁻¹ * Real.exp (α * (tF : ℝ)) * Real.sqrt E_F) * Real.sqrt E_G) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAψ_bound (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ = κ_α⁻¹ * (Real.exp (-α * (tG : ℝ)) * Real.exp (α * (tF : ℝ))) * Real.sqrt E_F * Real.sqrt E_G := by ring
      _ = κ_α⁻¹ * Real.exp (-α * ((tG - tF : ℤ) : ℝ)) * Real.sqrt E_F * Real.sqrt E_G := by rw [hexp_comb]
  -- Test 2: `φ = ψ` bounds `‖d*_μ ψ - F0‖_{μ_β} ≤ C_F`
  have hdiv_norm : Real.sqrt (∫ U, (boxOneFormDiv β Λ ψ.toRaw U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤
      Real.sqrt (κ_0⁻¹ * E_F) := by
    have htest0 := hψ_eq ψ
    have hcoerc0 := weighted_wittenFormQ0_coercive (show 1 ≤ N by omega) Λ hβ le_rfl ψ.toRaw
      (BoxOneFormPolyL2.isBoxC2_comp ψ)
    have hcoeff0 : (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp 0) = κ_0 := by
      dsimp only [κ_0]; rw [Real.exp_zero]; ring
    have hW1 : weightOneForm (fun l : Λ.boxLinks => Real.exp (2 * 0 * (l.1.site 0 : ℝ))) ψ.toRaw = ψ.toRaw := by
      funext l a U; simp [weightOneForm]
    have hnorm0 : (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ∫ U, Real.exp (2 * 0 * (l.1.site 0 : ℝ)) * (ψ.toRaw l a U) ^ 2 ∂(boxWilsonMeasure N β Λ)) = ‖ψ‖ ^ 2 := by
      rw [BoxOneFormPolyL2.norm_sq_eq]; simp
    rw [hcoeff0, hW1, hnorm0] at hcoerc0
    -- Cauchy–Schwarz on `⟨dF, ψ⟩_μ ≤ ‖ψ‖ * √E_F`
    have hdF_cs : ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ∫ U, WilsonHessianBakryEmery.boxDeriv Λ l a F U * ψ.toRaw l a U ∂(boxWilsonMeasure N β Λ) ≤
        ‖ψ‖ * Real.sqrt E_F := by
      have hsum_int :
          (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            ∫ U, WilsonHessianBakryEmery.boxDeriv Λ l a F U * ψ.toRaw l a U ∂(boxWilsonMeasure N β Λ)) =
          ∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            WilsonHessianBakryEmery.boxDeriv Λ l a F U * ψ.toRaw l a U) ∂(boxWilsonMeasure N β Λ) := by
        have hint_DF : ∀ l a, Integrable (fun U => WilsonHessianBakryEmery.boxDeriv Λ l a F U *
            ψ.toRaw l a U) (boxWilsonMeasure N β Λ) := fun l a =>
          integrable_of_continuous_prod ((hF.2 l a).1.mul (BoxOneFormPolyL2.continuous_comp ψ l a))
        rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_DF l a]
        refine Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun a _ => hint_DF l a).symm
      have hnorm_int : ‖ψ‖ ^ 2 = ∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, (ψ.toRaw l a U) ^ 2)
          ∂(boxWilsonMeasure N β Λ) := by
        have hint_ψ : ∀ l a, Integrable (fun U => (ψ.toRaw l a U) ^ 2) (boxWilsonMeasure N β Λ) := fun l a =>
          integrable_of_continuous_prod ((BoxOneFormPolyL2.continuous_comp ψ l a).pow 2)
        rw [BoxOneFormPolyL2.norm_sq_eq,
          integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_ψ l a]
        refine Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun a _ => hint_ψ l a).symm
      have hc_l : Continuous (fun U => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          WilsonHessianBakryEmery.boxDeriv Λ l a F U * ψ.toRaw l a U) :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
          (hF.2 l a).1.mul (BoxOneFormPolyL2.continuous_comp ψ l a)
      have hc_ψ : Continuous (fun U => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, (ψ.toRaw l a U) ^ 2) :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
          (BoxOneFormPolyL2.continuous_comp ψ l a).pow 2
      have hc_F : Continuous (WilsonHessianBakryEmery.boxGamma N Λ F) :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ((hF.2 l a).1).mul (hF.2 l a).1
      have hpt : ∀ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
          WilsonHessianBakryEmery.boxDeriv Λ l a F U * ψ.toRaw l a U) ≤
          Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, (ψ.toRaw l a U) ^ 2) *
            Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ F U) := by
        intro U
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Λ.boxLinks × GellMannIndex N))
          (fun p => ψ.toRaw p.1 p.2 U) (fun p => WilsonHessianBakryEmery.boxDeriv Λ p.1 p.2 F U)
        have h1 : (∑ p : Λ.boxLinks × GellMannIndex N, ψ.toRaw p.1 p.2 U * WilsonHessianBakryEmery.boxDeriv Λ p.1 p.2 F U) =
            ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, WilsonHessianBakryEmery.boxDeriv Λ l a F U * ψ.toRaw l a U := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
        have h2 : (∑ p : Λ.boxLinks × GellMannIndex N, (ψ.toRaw p.1 p.2 U) ^ 2) =
            ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, (ψ.toRaw l a U) ^ 2 := Fintype.sum_prod_type _
        have h3 : (∑ p : Λ.boxLinks × GellMannIndex N, (WilsonHessianBakryEmery.boxDeriv Λ p.1 p.2 F U) ^ 2) =
            WilsonHessianBakryEmery.boxGamma N Λ F U := by
          rw [Fintype.sum_prod_type]; unfold WilsonHessianBakryEmery.boxGamma boxGammaBilin
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => sq _
        rw [h1, h2, h3] at hcs
        have hψ_nn : 0 ≤ ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, (ψ.toRaw l a U) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc _ ≤ |∑ l, ∑ a, WilsonHessianBakryEmery.boxDeriv Λ l a F U * ψ.toRaw l a U| := le_abs_self _
          _ = Real.sqrt ((∑ l, ∑ a, WilsonHessianBakryEmery.boxDeriv Λ l a F U * ψ.toRaw l a U) ^ 2) :=
                (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt ((∑ l, ∑ a, (ψ.toRaw l a U) ^ 2) * WilsonHessianBakryEmery.boxGamma N Λ F U) := Real.sqrt_le_sqrt hcs
          _ = _ := Real.sqrt_mul hψ_nn _
      rw [hsum_int]
      have hint_r : Integrable (fun U =>
          Real.sqrt (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, (ψ.toRaw l a U) ^ 2) *
          Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ F U)) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod ((Real.continuous_sqrt.comp hc_ψ).mul (Real.continuous_sqrt.comp hc_F))
      have hm := integral_mono (integrable_of_continuous_prod (μ := boxWilsonMeasure N β Λ) hc_l) hint_r hpt
      have hics := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt (μ := boxWilsonMeasure N β Λ)
        (f := fun U => Real.sqrt (∑ l, ∑ a, (ψ.toRaw l a U) ^ 2))
        (g := fun U => Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ F U))
        (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hc_ψ).pow 2))
        (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hc_F).pow 2))
        (integrable_of_continuous_prod ((Real.continuous_sqrt.comp hc_ψ).mul (Real.continuous_sqrt.comp hc_F))))
      have hsq1 : ∀ U, (Real.sqrt (∑ l, ∑ a, (ψ.toRaw l a U) ^ 2)) ^ 2 = ∑ l, ∑ a, (ψ.toRaw l a U) ^ 2 :=
        fun U => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsq2 : ∀ U, (Real.sqrt (WilsonHessianBakryEmery.boxGamma N Λ F U)) ^ 2 =
          WilsonHessianBakryEmery.boxGamma N Λ F U :=
        fun U => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      simp_rw [hsq1, hsq2] at hics
      rw [← hnorm_int, Real.sqrt_sq (norm_nonneg ψ), ← hEF_eq] at hics
      exact hm.trans hics
    have hψ_le : ‖ψ‖ ≤ κ_0⁻¹ * Real.sqrt E_F := by
      have hq : κ_0 * ‖ψ‖ ^ 2 ≤ ‖ψ‖ * Real.sqrt E_F := hcoerc0.trans (htest0.le.trans hdF_cs)
      by_cases h0 : ‖ψ‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm h0)
        have hle : κ_0 * ‖ψ‖ ≤ Real.sqrt E_F := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hκ0_pos.le)
        have hcancel : κ_0⁻¹ * (κ_0 * ‖ψ‖) = ‖ψ‖ := by field_simp [hκ0_pos.ne']
        linarith
    have hcurl_nn : 0 ≤ (1 / 2 : ℝ) * ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
          ∫ U, boxOneFormCurl Λ ψ.toRaw l a k b U * boxOneFormCurl Λ ψ.toRaw l a k b U
            ∂(boxWilsonMeasure N β Λ) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          integral_nonneg fun U => mul_self_nonneg _)
    have hdiv_sq : ∫ U, (boxOneFormDiv β Λ ψ.toRaw U) ^ 2 ∂(boxWilsonMeasure N β Λ) ≤ κ_0⁻¹ * E_F := by
      have hsq_eq : (fun U => (boxOneFormDiv β Λ ψ.toRaw U) ^ 2) =
          fun U => boxOneFormDiv β Λ ψ.toRaw U * boxOneFormDiv β Λ ψ.toRaw U := funext fun U => sq _
      rw [hsq_eq]
      have h1 : ∫ U, boxOneFormDiv β Λ ψ.toRaw U * boxOneFormDiv β Λ ψ.toRaw U ∂(boxWilsonMeasure N β Λ) ≤
          wittenFormQ0 N Λ β ψ.toRaw ψ.toRaw := by unfold wittenFormQ0; linarith
      calc _ ≤ wittenFormQ0 N Λ β ψ.toRaw ψ.toRaw := h1
        _ ≤ ‖ψ‖ * Real.sqrt E_F := htest0.le.trans hdF_cs
        _ ≤ (κ_0⁻¹ * Real.sqrt E_F) * Real.sqrt E_F := mul_le_mul_of_nonneg_right hψ_le (Real.sqrt_nonneg _)
        _ = κ_0⁻¹ * (Real.sqrt E_F * Real.sqrt E_F) := by ring
        _ = κ_0⁻¹ * E_F := by rw [Real.mul_self_sqrt hEF_nn]
    exact Real.sqrt_le_sqrt hdiv_sq
  let r : FiniteBoxConfig N Λ → ℝ := fun U => boxOneFormDiv β Λ ψ.toRaw U - F0 U
  have hr_c : Continuous r := (BoxOneFormPolyL2.continuous_boxOneFormDiv ψ).sub hF0_c
  have hr_norm : Real.sqrt (∫ U, (r U) ^ 2 ∂(boxWilsonMeasure N β Λ)) ≤ C_F := by
    have hrew : (fun U => (r U) ^ 2) = fun U => (boxOneFormDiv β Λ ψ.toRaw U + (-F0 U)) ^ 2 := by
      funext U; dsimp only [r]; ring
    rw [hrew]
    have htri := sqrt_integral_add_sq_le (μ := boxWilsonMeasure N β Λ)
      (f := boxOneFormDiv β Λ ψ.toRaw) (g := fun U => -F0 U)
      (integrable_of_continuous_prod ((BoxOneFormPolyL2.continuous_boxOneFormDiv ψ).pow 2))
      (integrable_of_continuous_prod (hF0_c.neg.pow 2))
      (integrable_of_continuous_prod ((BoxOneFormPolyL2.continuous_boxOneFormDiv ψ).mul hF0_c.neg))
    have hneg_sq : (fun U => (-F0 U) ^ 2) = fun U => (F0 U) ^ 2 := by funext U; ring
    rw [hneg_sq] at htri
    dsimp only [C_F]
    linarith [htri, hdiv_norm]
  have hS2_main := contDiff_wilsonActionAmb (N := N) β Λ 2
  have hLv_c_main : Continuous (fun U => -wilsonLangevinOp β Λ (evalBoxPoly v) U) :=
    (continuous_of_amb (contDiff_langevinAmb hS2_main (contDiff_evalProdMvPolyAmb 2 v.1)
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
      (fun U => wilsonLangevinOp_eq_amb β (contDiff_evalProdMvPolyAmb 2 v.1) (fun _ => rfl) U)).neg
  -- Test 3: `φ = d(evalBoxPoly v)` gives EXACT orthogonality `∫ r * (-L v) dμ_β = 0`
  have horth : ∫ U, r U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U) ∂(boxWilsonMeasure N β Λ) = 0 := by
    have htestv := hψ_eq (BoxOneFormPolyL2.gradPoly (β := β) v)
    rw [BoxOneFormPolyL2.toRaw_gradPoly] at htestv
    -- Left side of `htestv` reduces to `∫ (d*_μ ψ) * (-L v)` since `d₁(dv) = 0`
    have hcurl_v : ∀ l a k b U,
        boxOneFormCurl Λ (fun j c => WilsonHessianBakryEmery.boxDeriv Λ j c (evalBoxPoly v)) l a k b U = 0 :=
      fun l a k b U => boxOneFormCurl_grad_eq_zero Λ (isBoxC3_to_isBoxC2 (isBoxC3_evalProdMvPoly v.1)) l a k b U
    have hlhs : wittenFormQ0 N Λ β ψ.toRaw
        (fun l a => WilsonHessianBakryEmery.boxDeriv Λ l a (evalBoxPoly v)) =
        ∫ U, boxOneFormDiv β Λ ψ.toRaw U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U)
          ∂(boxWilsonMeasure N β Λ) := by
      unfold wittenFormQ0
      simp_rw [hcurl_v, mul_zero, integral_zero, Finset.sum_const_zero, mul_zero, add_zero,
        boxOneFormDiv_grad_eq_neg_langevin]
    -- Right side of `htestv` equals `∫ F0 * (-L v)` by intrinsic Gibbs IBP + `∫ (-L v) = 0`
    have hrhs : (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        ∫ U, WilsonHessianBakryEmery.boxDeriv Λ l a F U *
          WilsonHessianBakryEmery.boxDeriv Λ l a (evalBoxPoly v) U ∂(boxWilsonMeasure N β Λ)) =
        ∫ U, F0 U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U) ∂(boxWilsonMeasure N β Λ) := by
      have hsum_eq :
          (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
            ∫ U, WilsonHessianBakryEmery.boxDeriv Λ l a F U *
              WilsonHessianBakryEmery.boxDeriv Λ l a (evalBoxPoly v) U ∂(boxWilsonMeasure N β Λ)) =
          ∫ U, boxGammaBilin N Λ F (evalBoxPoly v) U ∂(boxWilsonMeasure N β Λ) := by
        have hint_gb : ∀ l a, Integrable (fun U => WilsonHessianBakryEmery.boxDeriv Λ l a F U *
            WilsonHessianBakryEmery.boxDeriv Λ l a (evalBoxPoly v) U) (boxWilsonMeasure N β Λ) := fun l a =>
          integrable_of_continuous_prod ((hF.2 l a).1.mul ((isBoxC1_evalProdMvPoly v.1).2 l a).1)
        unfold boxGammaBilin
        rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_gb l a]
        refine Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun a _ => hint_gb l a).symm
      rw [hsum_eq]
      have hv_c2 : HelfferSjostrandDecay.IsBoxC2 N Λ (evalBoxPoly v) :=
        isBoxC3_to_isBoxC2 (isBoxC3_evalProdMvPoly v.1)
      rw [integral_boxWilsonMeasure_boxGammaBilin_intrinsic β Λ hF hv_c2]
      have hsplit : (fun U => F0 U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U)) =
          fun U => F U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U) -
            mF * (-wilsonLangevinOp β Λ (evalBoxPoly v) U) := by funext U; dsimp only [F0]; ring
      have hint1 : Integrable (fun U => F U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U)) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod (hF.1.mul hLv_c_main)
      have hint2 : Integrable (fun U => mF * (-wilsonLangevinOp β Λ (evalBoxPoly v) U)) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod (continuous_const.mul hLv_c_main)
      rw [hsplit, integral_sub hint1 hint2, integral_const_mul, integral_neg,
        integral_boxWilsonMeasure_wilsonLangevinOp_eq_zero β Λ hv_c2]
      simp
    rw [hlhs, hrhs] at htestv
    have hsub : (fun U => r U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U)) =
        fun U => boxOneFormDiv β Λ ψ.toRaw U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U) -
          F0 U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U) := by funext U; dsimp only [r]; ring
    have hint1 : Integrable (fun U => boxOneFormDiv β Λ ψ.toRaw U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U))
        (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod ((BoxOneFormPolyL2.continuous_boxOneFormDiv ψ).mul hLv_c_main)
    have hint2 : Integrable (fun U => F0 U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U)) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod (hF0_c.mul hLv_c_main)
    rw [hsub, integral_sub hint1 hint2, htestv, sub_self]
  -- Step 3: Identify `pairingG = ∫ (d*_μ ψ) * G0 dμ_β` via intrinsic Gibbs IBP on `G`
  have hpairingG_eq : pairingG = ∫ U, boxOneFormDiv β Λ ψ.toRaw U * G0 U ∂(boxWilsonMeasure N β Λ) := by
    have hibpG : pairingG = ∫ U, boxOneFormDiv β Λ ψ.toRaw U * G U ∂(boxWilsonMeasure N β Λ) := by
      dsimp only [pairingG]
      have hterm : ∀ l a,
          ∫ U, ψ.toRaw l a U * WilsonHessianBakryEmery.boxDeriv Λ l a G U ∂(boxWilsonMeasure N β Λ) =
          ∫ U, oneFormAdjDeriv β Λ l a (ψ.toRaw l a) U * G U ∂(boxWilsonMeasure N β Λ) := by
        intro l a
        have h1 := integral_boxWilsonMeasure_boxDeriv_mul β Λ l a hG (BoxOneFormPolyL2.isBoxC1_comp ψ l a)
        calc ∫ U, ψ.toRaw l a U * WilsonHessianBakryEmery.boxDeriv Λ l a G U ∂(boxWilsonMeasure N β Λ)
            = ∫ U, WilsonHessianBakryEmery.boxDeriv Λ l a G U * ψ.toRaw l a U ∂(boxWilsonMeasure N β Λ) :=
                integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
          _ = ∫ U, G U * oneFormAdjDeriv β Λ l a (ψ.toRaw l a) U ∂(boxWilsonMeasure N β Λ) := h1
          _ = _ := integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
      simp_rw [hterm]
      have hS1 := contDiff_wilsonActionAmb (N := N) β Λ 1
      have hSext : ∀ U : FiniteBoxConfig N Λ, wilsonActionBox β Λ U = wilsonActionAmb β Λ (boxMatrixVal U) :=
        fun U => (wilsonActionAmb_boxMatrixVal β Λ U).symm
      have hint_adj : ∀ l a, Integrable (fun U => oneFormAdjDeriv β Λ l a (ψ.toRaw l a) U * G U)
          (boxWilsonMeasure N β Λ) := by
        intro l a
        have hDS := continuous_of_amb (contDiff_boxLeftDerivAmb l a hS1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
          (fun U => boxDeriv_eq_amb l a hS1 hSext U)
        exact integrable_of_continuous_prod
          ((((BoxOneFormPolyL2.isBoxC1_comp ψ l a).2 l a).1.neg.add (hDS.mul (BoxOneFormPolyL2.continuous_comp ψ l a))).mul hG.1)
      have hprod : (fun U => boxOneFormDiv β Λ ψ.toRaw U * G U) =
          fun U => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, oneFormAdjDeriv β Λ l a (ψ.toRaw l a) U * G U := by
        funext U; unfold boxOneFormDiv; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
      rw [hprod, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_adj l a]
      refine Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun a _ => hint_adj l a).symm
    have hdiv_mean0 : ∫ U, boxOneFormDiv β Λ ψ.toRaw U ∂(boxWilsonMeasure N β Λ) = 0 := by
      have h1_c1 : SUNHaarPoincareTensor.IsBoxC1 N Λ (fun _ => (1 : ℝ)) :=
        isBoxC1_of_amb contDiff_const (fun _ => rfl)
      have hterm : ∀ l a, ∫ U, oneFormAdjDeriv β Λ l a (ψ.toRaw l a) U ∂(boxWilsonMeasure N β Λ) = 0 := by
        intro l a
        have h := integral_boxWilsonMeasure_boxDeriv_mul β Λ l a h1_c1 (BoxOneFormPolyL2.isBoxC1_comp ψ l a)
        have hd0 : ∀ U, WilsonHessianBakryEmery.boxDeriv Λ l a (fun _ => (1 : ℝ)) U = 0 := fun U => by
          unfold WilsonHessianBakryEmery.boxDeriv; simp
        simp_rw [hd0, zero_mul, integral_zero, one_mul] at h
        exact h.symm
      have hS1 := contDiff_wilsonActionAmb (N := N) β Λ 1
      have hSext : ∀ U : FiniteBoxConfig N Λ, wilsonActionBox β Λ U = wilsonActionAmb β Λ (boxMatrixVal U) :=
        fun U => (wilsonActionAmb_boxMatrixVal β Λ U).symm
      have hint_adj : ∀ l a, Integrable (fun U => oneFormAdjDeriv β Λ l a (ψ.toRaw l a) U)
          (boxWilsonMeasure N β Λ) := by
        intro l a
        have hDS := continuous_of_amb (contDiff_boxLeftDerivAmb l a hS1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
          (fun U => boxDeriv_eq_amb l a hS1 hSext U)
        exact integrable_of_continuous_prod
          (((BoxOneFormPolyL2.isBoxC1_comp ψ l a).2 l a).1.neg.add (hDS.mul (BoxOneFormPolyL2.continuous_comp ψ l a)))
      unfold boxOneFormDiv
      rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_adj l a]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [integral_finsetSum _ fun a _ => hint_adj l a]
      exact Finset.sum_eq_zero fun a _ => hterm l a
    rw [hibpG]
    have hsplit : (fun U => boxOneFormDiv β Λ ψ.toRaw U * G0 U) =
        fun U => boxOneFormDiv β Λ ψ.toRaw U * G U - mG * boxOneFormDiv β Λ ψ.toRaw U := by
      funext U; dsimp only [G0]; ring
    have hint1 : Integrable (fun U => boxOneFormDiv β Λ ψ.toRaw U * G U) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod ((BoxOneFormPolyL2.continuous_boxOneFormDiv ψ).mul hG.1)
    have hint2 : Integrable (fun U => mG * boxOneFormDiv β Λ ψ.toRaw U) (boxWilsonMeasure N β Λ) :=
      integrable_of_continuous_prod (continuous_const.mul (BoxOneFormPolyL2.continuous_boxOneFormDiv ψ))
    rw [hsplit, integral_sub hint1 hint2, integral_const_mul, hdiv_mean0, mul_zero, sub_zero]
  -- Step 4: Difference `|pairingG - Re Cov(F, G)| ≤ C_F * (ε / (C_F + 1)) < ε`
  have hdiff_lt : |pairingG - (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re| ≤ ε := by
    rw [hpairingG_eq, hcov_eq]
    have hsub1 : (∫ U, boxOneFormDiv β Λ ψ.toRaw U * G0 U ∂(boxWilsonMeasure N β Λ)) -
        (∫ U, F0 U * G0 U ∂(boxWilsonMeasure N β Λ)) =
        ∫ U, r U * (G0 U - (-wilsonLangevinOp β Λ (evalBoxPoly v) U)) ∂(boxWilsonMeasure N β Λ) := by
      have hint_a : Integrable (fun U => boxOneFormDiv β Λ ψ.toRaw U * G0 U) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod ((BoxOneFormPolyL2.continuous_boxOneFormDiv ψ).mul hG0_c)
      have hint_b : Integrable (fun U => F0 U * G0 U) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod (hF0_c.mul hG0_c)
      rw [← integral_sub hint_a hint_b]
      have h1 : (fun U => boxOneFormDiv β Λ ψ.toRaw U * G0 U - F0 U * G0 U) =
          fun U => r U * G0 U := by funext U; dsimp only [r]; ring
      rw [h1]
      have h2 : (fun U => r U * (G0 U - (-wilsonLangevinOp β Λ (evalBoxPoly v) U))) =
          fun U => r U * G0 U - r U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U) := by funext U; ring
      have hint_c : Integrable (fun U => r U * G0 U) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod (hr_c.mul hG0_c)
      have hint_d : Integrable (fun U => r U * (-wilsonLangevinOp β Λ (evalBoxPoly v) U)) (boxWilsonMeasure N β Λ) :=
        integrable_of_continuous_prod (hr_c.mul hLv_c_main)
      rw [h2, integral_sub hint_c hint_d, horth, sub_zero]
    rw [hsub1]
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ := boxWilsonMeasure N β Λ)
      (f := r) (g := fun U => G0 U - (-wilsonLangevinOp β Λ (evalBoxPoly v) U))
      (integrable_of_continuous_prod (hr_c.pow 2))
      (integrable_of_continuous_prod ((hG0_c.sub hLv_c_main).pow 2))
      (integrable_of_continuous_prod (hr_c.mul (hG0_c.sub hLv_c_main)))
    have hv_norm : Real.sqrt (∫ U, (G0 U - (-wilsonLangevinOp β Λ (evalBoxPoly v) U)) ^ 2
        ∂(boxWilsonMeasure N β Λ)) ≤ ε / (C_F + 1) := by
      have hsq : (fun U => (G0 U - (-wilsonLangevinOp β Λ (evalBoxPoly v) U)) ^ 2) =
          fun U => (-wilsonLangevinOp β Λ (evalBoxPoly v) U - G0 U) ^ 2 := by funext U; ring
      rw [hsq]
      calc Real.sqrt _ ≤ Real.sqrt ((ε / (C_F + 1)) ^ 2) := Real.sqrt_le_sqrt hv_err.le
        _ = ε / (C_F + 1) := Real.sqrt_sq (div_pos hε hCF1_pos).le
    calc |∫ U, r U * (G0 U - (-wilsonLangevinOp β Λ (evalBoxPoly v) U)) ∂(boxWilsonMeasure N β Λ)|
        ≤ C_F * (ε / (C_F + 1)) := hcs.trans (mul_le_mul hr_norm hv_norm (Real.sqrt_nonneg _) hCF_nn)
      _ ≤ (C_F + 1) * (ε / (C_F + 1)) := mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hCF1_pos).le
      _ = ε := mul_div_cancel₀ ε hCF1_pos.ne'
  -- Triangle inequality completes single-`d` `ε`-elimination
  have htri : |(boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re| ≤
      |pairingG| + |pairingG - (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re| := by
    have h := abs_sub_abs_le_abs_sub pairingG
      (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re
    have h2 := abs_sub_abs_le_abs_sub
      (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re pairingG
    rw [abs_sub_comm] at h2
    linarith
  linarith

/-- **Unconditional Osterwalder–Schrader Two-Point Exponential Decay** on `0 ≤ β < N² / 48`
    for `Defs.wilsonOSConnectedTwoPoint` — ZERO `C³` Poisson regularity assumption! -/
theorem unconditional_os_twoPoint_decay {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β α : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hκ : 0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))
    (n : ℕ) {F : GaugeConfig N → ℝ}
    (hpos : ∀ U V : GaugeConfig N, (∀ m : Link, 0 ≤ m.site 0 → U m = V m) → F U = F V)
    (hRefl : SUNHaarPoincareTensor.IsBoxC1 N Λ (fun W => F (timeReflectConfig (extendBoxConfig W))))
    (hShift : SUNHaarPoincareTensor.IsBoxC1 N Λ (fun W => F (timeShiftConfig n (extendBoxConfig W)))) :
    |wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ))| ≤
      ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
        Real.exp (-α * (n : ℝ)) *
        Real.sqrt (boxDirichletEnergy N Λ β (fun W => F (timeReflectConfig (extendBoxConfig W)))) *
        Real.sqrt (boxDirichletEnergy N Λ β (fun W => F (timeShiftConfig n (extendBoxConfig W)))) := by
  let F_refl : FiniteBoxConfig N Λ → ℝ := fun W => F (timeReflectConfig (extendBoxConfig W))
  let F_shift : FiniteBoxConfig N Λ → ℝ := fun W => F (timeShiftConfig n (extendBoxConfig W))
  have hcov_eq :
      wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ)) =
      (boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F_refl (restrictBox V) : ℂ)) (fun V => (F_shift (restrictBox V) : ℂ))).re := by
    unfold wilsonOSConnectedTwoPoint boxWilsonCovariance boxWilsonExpectation
    simp only [F_refl, F_shift, restrictBox_extendBoxConfig]
  rw [hcov_eq]
  have h := unconditional_weighted_helffer_sjostrand_decay hN Λ hβ hα hκ (0 : ℤ) (n : ℤ)
    hRefl hShift
    (fun l hl a U => boxDeriv_timeReflect_eq_zero_of_pos Λ hpos l hl a U)
    (fun l hl a U => boxDeriv_timeShift_eq_zero_of_lt Λ n hpos l hl a U)
  simpa only [sub_zero, Int.cast_natCast] using h

/-- Direct corollary for ambient `HelfferSjostrandDecay.IsBoxC1` observables (upgrading `YM-W601`). -/
theorem unconditional_weighted_helffer_sjostrand_decay_amb {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hκ : 0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))
    {F G : FiniteBoxConfig N Λ → ℝ} (tF tG : ℤ)
    (hF : HelfferSjostrandDecay.IsBoxC1 N Λ F) (hG : HelfferSjostrandDecay.IsBoxC1 N Λ G)
    (hsuppF : ∀ l : Λ.boxLinks, tF < l.1.site 0 → ∀ a U, WilsonHessianBakryEmery.boxDeriv Λ l a F U = 0)
    (hsuppG : ∀ l : Λ.boxLinks, l.1.site 0 < tG → ∀ a U, WilsonHessianBakryEmery.boxDeriv Λ l a G U = 0) :
    |(boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re| ≤
      ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
        Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
        Real.sqrt (boxDirichletEnergy N Λ β F) *
        Real.sqrt (boxDirichletEnergy N Λ β G) := by
  rcases hF with ⟨F_amb, hF1, hExtF⟩
  rcases hG with ⟨G_amb, hG1, hExtG⟩
  exact unconditional_weighted_helffer_sjostrand_decay hN Λ hβ hα hκ tF tG
    (isBoxC1_of_amb hF1 hExtF) (isBoxC1_of_amb hG1 hExtG) hsuppF hsuppG

/-- Direct corollary for degree-`≤ d` polynomial observables `BoxPolyDegLe`. -/
theorem unconditional_weighted_helffer_sjostrand_decay_poly {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hκ : 0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))
    {dF dG : ℕ} (F : BoxPolyDegLe N Λ dF) (G : BoxPolyDegLe N Λ dG) (tF tG : ℤ)
    (hsuppF : ∀ l : Λ.boxLinks, tF < l.1.site 0 → ∀ a U,
      WilsonHessianBakryEmery.boxDeriv Λ l a (evalBoxPoly F) U = 0)
    (hsuppG : ∀ l : Λ.boxLinks, l.1.site 0 < tG → ∀ a U,
      WilsonHessianBakryEmery.boxDeriv Λ l a (evalBoxPoly G) U = 0) :
    |(boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (evalBoxPoly F (restrictBox V) : ℂ))
        (fun V => (evalBoxPoly G (restrictBox V) : ℂ))).re| ≤
      ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
        Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
        Real.sqrt (boxDirichletEnergy N Λ β (evalBoxPoly F)) *
        Real.sqrt (boxDirichletEnergy N Λ β (evalBoxPoly G)) :=
  unconditional_weighted_helffer_sjostrand_decay hN Λ hβ hα hκ tF tG
    (isBoxC1_evalProdMvPoly F.1) (isBoxC1_evalProdMvPoly G.1) hsuppF hsuppG

/-! ## 6. Piecewise-Continuous BBD Multiscale Polchinski LSI & Two-Regime End-to-End Closure -/

/-- Piecewise-constant two-regime Polchinski curvature profile: `-κ_UV` on `[0, T]` and `+κ_IR` on `(T, ∞)`. -/
def twoRegimeCurvature (T κ_UV κ_IR t : ℝ) : ℝ :=
  if t ≤ T then -κ_UV else κ_IR

/-- **Lemma 3.7 (Finite-Breakpoint Antitonicity)**:
    if `Φ` is continuous on `[0, ∞)` and has nonpositive derivative outside a finite breakpoint
    set `S : Finset ℝ`, then `Φ` is antitone on `[0, ∞)`. -/
lemma antitoneOn_of_hasDerivAt_nonpos_finite_exc (S : Finset ℝ) {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0) :
    AntitoneOn Φ (Set.Ici 0) := by
  have hbase : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (S.filter (fun x => a < x ∧ x < b)).card = 0 → Φ b ≤ Φ a := by
    intro a b ha hab hcard
    have hempty : S.filter (fun x => a < x ∧ x < b) = ∅ := Finset.card_eq_zero.mp hcard
    have hnoS : ∀ x ∈ Set.Ioo a b, x ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ) := by
      intro x hx
      refine ⟨lt_of_le_of_lt ha hx.1, fun hxS => ?_⟩
      have hmem : x ∈ S.filter (fun y => a < y ∧ y < b) :=
        Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    have hcont_Icc : ContinuousOn Φ (Set.Icc a b) :=
      hcont.mono fun x hx => le_trans ha hx.1
    have hdiff : DifferentiableOn ℝ Φ (interior (Set.Icc a b)) := by
      rw [interior_Icc]
      intro x hx
      obtain ⟨d, hd, _⟩ := hderiv x (hnoS x hx)
      exact hd.differentiableAt.differentiableWithinAt
    have hnonpos : ∀ x ∈ interior (Set.Icc a b), deriv Φ x ≤ 0 := by
      rw [interior_Icc]
      intro x hx
      obtain ⟨d, hd, hle⟩ := hderiv x (hnoS x hx)
      rwa [hd.deriv]
    exact (antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont_Icc hdiff hnonpos)
      ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  have hstrong : ∀ m : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (S.filter (fun x => a < x ∧ x < b)).card ≤ m → Φ b ≤ Φ a := by
    intro m
    induction m with
    | zero =>
        intro a b ha hab hm
        exact hbase a b ha hab (Nat.eq_zero_of_le_zero hm)
    | succ k ih =>
        intro a b ha hab hm
        by_cases h0 : (S.filter (fun x => a < x ∧ x < b)).card = 0
        · exact hbase a b ha hab h0
        · let F := S.filter (fun x => a < x ∧ x < b)
          have hne : F.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          let c := F.min' hne
          have hc_mem : c ∈ F := Finset.min'_mem F hne
          have hc_lt : a < c ∧ c < b := (Finset.mem_filter.mp hc_mem).2
          have hcard_ac : (S.filter (fun x => a < x ∧ x < c)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have hxF : x ∈ F := Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1,
                lt_trans (Finset.mem_filter.mp hx).2.2 hc_lt.2⟩
            have hle : c ≤ x := Finset.min'_le F x hxF
            linarith [(Finset.mem_filter.mp hx).2.2]
          have hsub_cb : S.filter (fun x => c < x ∧ x < b) ⊂ F := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · have hxf := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hxf.1, lt_trans hc_lt.1 hxf.2.1, hxf.2.2⟩
            · have hc_in : c ∈ S.filter (fun x => c < x ∧ x < b) := heq ▸ hc_mem
              exact lt_irrefl c (Finset.mem_filter.mp hc_in).2.1
          have hcard_cb : (S.filter (fun x => c < x ∧ x < b)).card ≤ k :=
            Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub_cb).trans_le hm)
          have h1 : Φ c ≤ Φ a := hbase a c ha hc_lt.1.le hcard_ac
          have h2 : Φ b ≤ Φ c := ih c b (le_trans ha hc_lt.1.le) hc_lt.2.le hcard_cb
          exact h2.trans h1
  intro a ha b hb hab
  exact hstrong (S.filter (fun x => a < x ∧ x < b)).card a b ha hab le_rfl

/-- **Piecewise-Continuous BBD Grönwall Inequality** with finite breakpoint set `S : Finset ℝ`. -/
theorem bbd_gronwall_piecewise (I α_dot : ℝ → ℝ) (S : Finset ℝ)
    (hI_cont : ContinuousOn I (Set.Ici 0))
    (hI_deriv : ∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * α_dot t * I t)
    (hα_int : ∀ t ≥ 0, IntervalIntegrable α_dot volume 0 t)
    (hα_cont : ∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ContinuousAt α_dot t) :
    ∀ t ≥ 0, I t ≤ I 0 * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s) := by
  let A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, α_dot s
  let Φ : ℝ → ℝ := fun t => Real.exp (2 * A t) * I t
  -- Continuity of `A` on `[0, ∞)`
  have hA_cont : ContinuousOn A (Set.Ici 0) := by
    intro t ht
    have ht1 : 0 ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
    have hprim : ContinuousWithinAt A (Set.Icc 0 (t + 1)) t := by
      have h := intervalIntegral.continuousWithinAt_primitive (a := (0 : ℝ)) (b₁ := 0) (b₂ := t + 1)
        (b₀ := t) (μ := volume) (f := α_dot) (measure_singleton t)
      have hmin : min (0 : ℝ) 0 = 0 := min_self 0
      have hmax : max (0 : ℝ) (t + 1) = t + 1 := max_eq_right ht1
      rw [hmin, hmax] at h
      exact h (hα_int (t + 1) ht1)
    have hnhds : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici (0 : ℝ)] t := by
      have hmem : Set.Iio (t + 1) ∈ 𝓝 t := Iio_mem_nhds (lt_add_one t)
      have hsub : Set.Ici (0 : ℝ) ∩ Set.Iio (t + 1) ⊆ Set.Icc 0 (t + 1) :=
        fun x hx => ⟨hx.1, le_of_lt hx.2⟩
      exact Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) hmem) hsub
    exact hprim.mono_of_mem_nhdsWithin hnhds
  -- Differentiability of `A` on `U := (0, ∞) \ S`
  let U : Set ℝ := Set.Ioi (0 : ℝ) \ (S : Set ℝ)
  have hU_open : IsOpen U := isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hA_deriv : ∀ t ∈ U, HasDerivAt A (α_dot t) t := by
    intro t ht
    have hmeas : StronglyMeasurableAtFilter α_dot (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter hU_open hα_cont t ht
    exact intervalIntegral.integral_hasDerivAt_right (hα_int t (le_of_lt ht.1)) hmeas (hα_cont t ht)
  have hΦ_cont : ContinuousOn Φ (Set.Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hA_cont)).mul hI_cont
  have hΦ_deriv : ∀ t ∈ U, ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht
    obtain ⟨I', hId, hIle⟩ := hI_deriv t ht
    have hE : HasDerivAt (fun s => Real.exp (2 * A s))
        (Real.exp (2 * A t) * (2 * α_dot t)) t := by
      simpa [mul_assoc] using ((hA_deriv t ht).const_mul 2).exp
    refine ⟨Real.exp (2 * A t) * (2 * α_dot t) * I t + Real.exp (2 * A t) * I', hE.mul hId, ?_⟩
    have hfac : Real.exp (2 * A t) * (2 * α_dot t) * I t + Real.exp (2 * A t) * I' =
        Real.exp (2 * A t) * (2 * α_dot t * I t + I') := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hanti : AntitoneOn Φ (Set.Ici 0) :=
    antitoneOn_of_hasDerivAt_nonpos_finite_exc S hΦ_cont hΦ_deriv
  intro t ht
  have hle : Φ t ≤ Φ 0 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  have hΦ0 : Φ 0 = I 0 := by dsimp only [Φ, A]; simp
  rw [hΦ0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * A t)).le
  have hcancel : Real.exp (-2 * A t) * Φ t = I t := by
    dsimp only [Φ]
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : -2 * A t + 2 * A t = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  linarith

/-- **Piecewise-Continuous BBD Multiscale Polchinski LSI Theorem** (`S : Finset ℝ`). -/
theorem bbd_multiscale_polchinski_lsi_piecewise (E I c α_dot : ℝ → ℝ) (S : Finset ℝ) (C_BBD : ℝ)
    (hE : ∀ t ≥ 0, HasDerivAt E (-(c t * I t)) t)
    (hE_lim : Filter.Tendsto E Filter.atTop (nhds 0))
    (hnn : ∀ t ≥ 0, 0 ≤ c t ∧ 0 ≤ I t)
    (hI_cont : ContinuousOn I (Set.Ici 0))
    (hI_deriv : ∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * α_dot t * I t)
    (hα_int : ∀ t ≥ 0, IntervalIntegrable α_dot volume 0 t)
    (hα_cont : ∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ContinuousAt α_dot t)
    (hInt : MeasureTheory.Integrable
      (fun t => c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s))
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hVal : (∫ t, c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s)
      ∂(MeasureTheory.volume.restrict (Set.Ici 0))) = C_BBD) :
    E 0 ≤ C_BBD * I 0 := by
  let g : ℝ → ℝ := fun t => c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s)
  have hgron := bbd_gronwall_piecewise I α_dot S hI_cont hI_deriv hα_int hα_cont
  have hg_nn : ∀ t ≥ 0, 0 ≤ g t := fun t ht => mul_nonneg (hnn t ht).1 (Real.exp_pos _).le
  have hprod_le : ∀ t ≥ 0, c t * I t ≤ I 0 * g t := fun t ht => by
    have h := mul_le_mul_of_nonneg_left (hgron t ht) (hnn t ht).1
    dsimp only [g]; linarith
  have hstep : ∀ T : ℝ, 0 ≤ T → E 0 - C_BBD * I 0 ≤ E T := by
    intro T hT
    have hsub_set : Set.Ioc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := fun x hx => le_of_lt hx.1
    have hInt_Ioc : IntegrableOn g (Set.Ioc 0 T) volume := IntegrableOn.mono_set hInt hsub_set
    have hdom_Ioc : IntegrableOn (fun t => I 0 * g t) (Set.Ioc 0 T) volume := hInt_Ioc.const_mul (I 0)
    have hmeas_neg : AEStronglyMeasurable (fun t => -(c t * I t))
        (volume.restrict (Set.Ioc 0 T)) := by
      refine (aestronglyMeasurable_deriv E (volume.restrict (Set.Ioc 0 T))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hE t (le_of_lt ht.1)).deriv
    have hint_neg_Ioc : IntegrableOn (fun t => -(c t * I t)) (Set.Ioc 0 T) volume := by
      refine hdom_Ioc.mono' hmeas_neg ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht.1
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (hnn t ht0).1 (hnn t ht0).2)]
      exact hprod_le t ht0
    have hint_pos_Ioc : IntegrableOn (fun t => c t * I t) (Set.Ioc 0 T) volume := by
      have heq : (fun t => c t * I t) = -(fun t => -(c t * I t)) := by funext t; simp
      rw [heq]; exact hint_neg_Ioc.neg
    have hint_ivl : IntervalIntegrable (fun t => -(c t * I t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_neg_Ioc
    have hftc : ∫ t in (0 : ℝ)..T, -(c t * I t) = E T - E 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) hint_ivl
      rw [Set.uIcc_of_le hT] at hx; exact hE x hx.1
    have hsub_eq : E 0 - E T = ∫ t in Set.Ioc 0 T, c t * I t := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hT] at hftc; linarith
    have hmono1 : ∫ t in Set.Ioc 0 T, c t * I t ≤ ∫ t in Set.Ioc 0 T, I 0 * g t := by
      refine setIntegral_mono_ae_restrict hint_pos_Ioc hdom_Ioc ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hprod_le t (le_of_lt ht.1)
    have hmono2 : ∫ t in Set.Ioc 0 T, g t ≤ ∫ t in Set.Ici (0 : ℝ), g t := by
      refine setIntegral_mono_set hInt ?_ (Eventually.of_forall hsub_set)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact hg_nn t ht
    have hI0_nn : 0 ≤ I 0 := (hnn 0 le_rfl).2
    rw [integral_const_mul] at hmono1
    have hbound : E 0 - E T ≤ I 0 * C_BBD := by
      rw [hsub_eq]
      calc ∫ t in Set.Ioc 0 T, c t * I t ≤ I 0 * ∫ t in Set.Ioc 0 T, g t := hmono1
        _ ≤ I 0 * ∫ t in Set.Ici (0 : ℝ), g t := mul_le_mul_of_nonneg_left hmono2 hI0_nn
        _ = I 0 * C_BBD := by rw [hVal]
    linarith
  have hlim_le : E 0 - C_BBD * I 0 ≤ 0 :=
    ge_of_tendsto hE_lim (Filter.eventually_atTop.mpr ⟨0, hstep⟩)
  linarith

lemma twoRegimeCurvature_intervalIntegrable (T κ_UV κ_IR : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (twoRegimeCurvature T κ_UV κ_IR) volume 0 t := by
  by_cases hle : t ≤ T
  · refine (intervalIntegrable_const (c := -κ_UV)).congr ?_
    intro x hx
    rw [Set.uIoc_of_le ht] at hx
    simp [twoRegimeCurvature, hx.2.trans hle]
  · push Not at hle
    by_cases hT0 : 0 ≤ T
    · have h1 : IntervalIntegrable (twoRegimeCurvature T κ_UV κ_IR) volume 0 T := by
        refine (intervalIntegrable_const (c := -κ_UV)).congr ?_
        intro x hx; rw [Set.uIoc_of_le hT0] at hx; simp [twoRegimeCurvature, hx.2]
      have h2 : IntervalIntegrable (twoRegimeCurvature T κ_UV κ_IR) volume T t := by
        refine (intervalIntegrable_const (c := κ_IR)).congr ?_
        intro x hx; rw [Set.uIoc_of_le hle.le] at hx
        simp [twoRegimeCurvature, not_le.mpr hx.1]
      exact h1.trans h2
    · push Not at hT0
      refine (intervalIntegrable_const (c := κ_IR)).congr ?_
      intro x hx; rw [Set.uIoc_of_le ht] at hx
      simp [twoRegimeCurvature, not_le.mpr (lt_trans hT0 hx.1)]

lemma twoRegimeCurvature_integral_eq {T κ_UV κ_IR : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : 0 ≤ t) :
    -2 * ∫ s in (0 : ℝ)..t, twoRegimeCurvature T κ_UV κ_IR s =
      twoRegimeExponent T κ_UV κ_IR t := by
  unfold twoRegimeExponent
  by_cases hle : t ≤ T
  · simp only [hle, ↓reduceIte]
    have hcongr : ∫ s in (0 : ℝ)..t, twoRegimeCurvature T κ_UV κ_IR s =
        ∫ _s in (0 : ℝ)..t, (-κ_UV) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le ht] at hx
      simp [twoRegimeCurvature, hx.2.trans hle]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  · simp only [hle, ↓reduceIte]
    push Not at hle
    have h1 : IntervalIntegrable (twoRegimeCurvature T κ_UV κ_IR) volume 0 T :=
      twoRegimeCurvature_intervalIntegrable T κ_UV κ_IR hT
    have h2 : IntervalIntegrable (twoRegimeCurvature T κ_UV κ_IR) volume T t := by
      refine (intervalIntegrable_const (c := κ_IR)).congr ?_
      intro x hx; rw [Set.uIoc_of_le hle.le] at hx
      simp [twoRegimeCurvature, not_le.mpr hx.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hi1 : ∫ s in (0 : ℝ)..T, twoRegimeCurvature T κ_UV κ_IR s = ∫ _s in (0 : ℝ)..T, (-κ_UV) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hT] at hx; simp [twoRegimeCurvature, hx.2]
    have hi2 : ∫ s in T..t, twoRegimeCurvature T κ_UV κ_IR s = ∫ _s in T..t, κ_IR := by
      rw [intervalIntegral.integral_of_le hle.le, intervalIntegral.integral_of_le hle.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      simp [twoRegimeCurvature, not_le.mpr hx.1]
    rw [hi1, hi2, intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    ring

/-- **End-to-End Two-Regime UV/IR BBD Polchinski LSI Corollary**:
    directly plugs `twoRegimeCurvature T κ_UV κ_IR` (`S = {T}`) into
    `bbd_multiscale_polchinski_lsi_piecewise` and `HelfferSjostrandDecay.bbd_two_regime_closed_form`. -/
theorem bbd_two_regime_polchinski_lsi (E I : ℝ → ℝ) {T κ_UV κ_IR : ℝ}
    (hT : 0 ≤ T) (hUV : 0 < κ_UV) (hIR : 0 < κ_IR)
    (hE : ∀ t ≥ 0, HasDerivAt E (-(I t)) t)
    (hE_lim : Filter.Tendsto E Filter.atTop (nhds 0))
    (hI_nn : ∀ t ≥ 0, 0 ≤ I t)
    (hI_cont : ContinuousOn I (Set.Ici 0))
    (hI_deriv : ∀ t : ℝ, 0 < t → t ≠ T →
      ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * twoRegimeCurvature T κ_UV κ_IR t * I t) :
    E 0 ≤ ((Real.exp (2 * κ_UV * T) - 1) / (2 * κ_UV) +
      Real.exp (2 * κ_UV * T) / (2 * κ_IR)) * I 0 := by
  have hclosed := bbd_two_regime_closed_form hT hUV hIR
  have hEqOn : Set.EqOn
      (fun t => (1 : ℝ) * Real.exp (-2 * ∫ s in (0 : ℝ)..t, twoRegimeCurvature T κ_UV κ_IR s))
      (fun t => Real.exp (twoRegimeExponent T κ_UV κ_IR t)) (Set.Ici 0) := by
    intro t ht
    dsimp only
    rw [one_mul, twoRegimeCurvature_integral_eq hT (Set.mem_Ici.mp ht)]
  have hInt : Integrable
      (fun t => (1 : ℝ) * Real.exp (-2 * ∫ s in (0 : ℝ)..t, twoRegimeCurvature T κ_UV κ_IR s))
      (volume.restrict (Set.Ici 0)) :=
    IntegrableOn.congr_fun hclosed.1 hEqOn.symm measurableSet_Ici
  have hVal : (∫ t, (1 : ℝ) * Real.exp (-2 * ∫ s in (0 : ℝ)..t, twoRegimeCurvature T κ_UV κ_IR s)
      ∂(volume.restrict (Set.Ici 0))) =
      (Real.exp (2 * κ_UV * T) - 1) / (2 * κ_UV) + Real.exp (2 * κ_UV * T) / (2 * κ_IR) := by
    rw [setIntegral_congr_fun measurableSet_Ici hEqOn, hclosed.2]
  have hα_cont : ∀ t ∈ Set.Ioi (0 : ℝ) \ ({T} : Finset ℝ),
      ContinuousAt (twoRegimeCurvature T κ_UV κ_IR) t := by
    intro t ht
    have hne : t ≠ T := by simpa using ht.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : twoRegimeCurvature T κ_UV κ_IR =ᶠ[𝓝 t] fun _ => -κ_UV := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        simp [twoRegimeCurvature, le_of_lt (Set.mem_Iio.mp hx)]
      exact continuousAt_const.congr hev.symm
    · have hev : twoRegimeCurvature T κ_UV κ_IR =ᶠ[𝓝 t] fun _ => κ_IR := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        simp [twoRegimeCurvature, not_le.mpr (Set.mem_Ioi.mp hx)]
      exact continuousAt_const.congr hev.symm
  refine bbd_multiscale_polchinski_lsi_piecewise E I (fun _ => 1) (twoRegimeCurvature T κ_UV κ_IR)
    {T} _ (fun t ht => by simpa using hE t ht) hE_lim (fun t ht => ⟨zero_le_one, hI_nn t ht⟩)
    hI_cont (fun t ht => hI_deriv t ht.1 (by simpa using ht.2))
    (fun t ht => twoRegimeCurvature_intervalIntegrable T κ_UV κ_IR ht) hα_cont hInt hVal

/-! ## 7. Concrete Gauge-Invariant Non-Vacuity Witness (Spatial Plaquette Observable) -/

/-- Elementary spatial plaquette at the origin in the `(1, 2)` plane (`x₀ = 0`). -/
def originSpatialPlaq : Plaquette := ⟨fun _ => 0, 1, 2, by decide⟩

/-- Concrete gauge-invariant positive-time observable `F(U) = Re Tr(U_{p₀})`. -/
def originSpatialPlaqObs (N : ℕ) (U : GaugeConfig N) : ℝ :=
  (Matrix.trace (plaquetteHolonomy U originSpatialPlaq).1).re

lemma originSpatialPlaqObs_posTime {N : ℕ} (U V : GaugeConfig N)
    (h : ∀ m : Link, 0 ≤ m.site 0 → U m = V m) :
    originSpatialPlaqObs N U = originSpatialPlaqObs N V := by
  unfold originSpatialPlaqObs plaquetteHolonomy originSpatialPlaq
  have h1 : U ⟨fun _ => 0, 1⟩ = V ⟨fun _ => 0, 1⟩ := h _ (by simp)
  have h2 : U ⟨shiftSite (fun _ => 0) 1, 2⟩ = V ⟨shiftSite (fun _ => 0) 1, 2⟩ :=
    h _ (by simp [shiftSite, unitStep])
  have h3 : U ⟨shiftSite (fun _ => 0) 2, 1⟩ = V ⟨shiftSite (fun _ => 0) 2, 1⟩ :=
    h _ (by simp [shiftSite, unitStep])
  have h4 : U ⟨fun _ => 0, 2⟩ = V ⟨fun _ => 0, 2⟩ := h _ (by simp)
  rw [h1, h2, h3, h4]

lemma isBoxC1_plaq_link_pullback {N : ℕ} (Λ : SymmetricBox) (l1 l2 l3 l4 : Link) :
    SUNHaarPoincareTensor.IsBoxC1 N Λ (fun W : FiniteBoxConfig N Λ =>
      (Matrix.trace ((extendBoxConfig W l1 * extendBoxConfig W l2 *
        (extendBoxConfig W l3)⁻¹ * (extendBoxConfig W l4)⁻¹ : SUN N).1)).re) := by
  let amb : BoxMatSpace Λ.boxLinks N → ℝ := fun V =>
    (∑ i : Fin N,
      matMulAmb (matMulAmb (matMulAmb (extendBoxMat V l1) (extendBoxMat V l2))
        (matStarAmb (extendBoxMat V l3))) (matStarAmb (extendBoxMat V l4)) i i).re
  have hamb1 : ContDiff ℝ 1 amb := by
    refine Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => ?_)
    have hm := contDiff_matMulAmb (contDiff_matMulAmb (contDiff_matMulAmb
      (contDiff_extendBoxMat (N := N) (Λ := Λ) l1 1)
      (contDiff_extendBoxMat (N := N) (Λ := Λ) l2 1))
      (contDiff_matStarAmb (contDiff_extendBoxMat (N := N) (Λ := Λ) l3 1)))
      (contDiff_matStarAmb (contDiff_extendBoxMat (N := N) (Λ := Λ) l4 1))
    exact (contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ i).comp hm)
  refine isBoxC1_of_amb hamb1 fun W => ?_
  have hext : ∀ l : Link, extendBoxMat (boxMatrixVal W) l = (extendBoxConfig W l).1 := by
    intro l; unfold extendBoxMat extendBoxConfig boxMatrixVal
    by_cases hl : l ∈ Λ.boxLinks <;> simp [hl] <;> rfl
  have hstar : ∀ g : SUN N, matStarAmb g.1 = (g⁻¹).1 := fun _ => rfl
  dsimp only [amb]
  rw [hext l1, hext l2, hext l3, hext l4, hstar, hstar]
  rfl

/-- Concrete unconditional OS two-point exponential decay witness for `originSpatialPlaqObs`. -/
theorem unconditional_originSpatialPlaq_os_decay {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hκ : 0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)) (n : ℕ) :
    |wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (originSpatialPlaqObs N V : ℂ))
        (fun V => (originSpatialPlaqObs N (timeShiftConfig n V) : ℂ))| ≤
      ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
        Real.exp (-α * (n : ℝ)) *
        Real.sqrt (boxDirichletEnergy N Λ β
          (fun W => originSpatialPlaqObs N (timeReflectConfig (extendBoxConfig W)))) *
        Real.sqrt (boxDirichletEnergy N Λ β
          (fun W => originSpatialPlaqObs N (timeShiftConfig n (extendBoxConfig W)))) := by
  have hRefl : SUNHaarPoincareTensor.IsBoxC1 N Λ
      (fun W => originSpatialPlaqObs N (timeReflectConfig (extendBoxConfig W))) := by
    have hfun : (fun W : FiniteBoxConfig N Λ => originSpatialPlaqObs N (timeReflectConfig (extendBoxConfig W))) =
        fun W => (Matrix.trace ((extendBoxConfig W ⟨timeReflectSite (fun _ => 0), 1⟩ *
          extendBoxConfig W ⟨timeReflectSite (shiftSite (fun _ => 0) 1), 2⟩ *
          (extendBoxConfig W ⟨timeReflectSite (shiftSite (fun _ => 0) 2), 1⟩)⁻¹ *
          (extendBoxConfig W ⟨timeReflectSite (fun _ => 0), 2⟩)⁻¹ : SUN N).1)).re := by
      funext W
      unfold originSpatialPlaqObs plaquetteHolonomy originSpatialPlaq timeReflectConfig
      simp
    rw [hfun]
    exact isBoxC1_plaq_link_pullback Λ _ _ _ _
  have hShift : SUNHaarPoincareTensor.IsBoxC1 N Λ
      (fun W => originSpatialPlaqObs N (timeShiftConfig n (extendBoxConfig W))) := by
    have hfun : (fun W : FiniteBoxConfig N Λ => originSpatialPlaqObs N (timeShiftConfig n (extendBoxConfig W))) =
        fun W => (Matrix.trace ((extendBoxConfig W ⟨timeShiftSite n (fun _ => 0), 1⟩ *
          extendBoxConfig W ⟨timeShiftSite n (shiftSite (fun _ => 0) 1), 2⟩ *
          (extendBoxConfig W ⟨timeShiftSite n (shiftSite (fun _ => 0) 2), 1⟩)⁻¹ *
          (extendBoxConfig W ⟨timeShiftSite n (fun _ => 0), 2⟩)⁻¹ : SUN N).1)).re := by
      funext W
      unfold originSpatialPlaqObs plaquetteHolonomy originSpatialPlaq timeShiftConfig
      rfl
    rw [hfun]
    exact isBoxC1_plaq_link_pullback Λ _ _ _ _
  exact unconditional_os_twoPoint_decay hN Λ hβ hα hκ n originSpatialPlaqObs_posTime hRefl hShift

/-! ## 8. Canonical Gap Statement & Proof (`YM-W806`) -/

/-- **Gap YM-W806 (`Stmt_UnconditionalHelfferSjostrandDecay4D`)**:
    Completely discharges `YM-W601`'s `C³` Poisson regularity hypothesis (`hPoisson`),
    `YM-W630`'s `CRIT-2` Pillar 1 Poincaré regularity hypothesis, and `YM-W601`'s `Continuous α_dot`
    vs piecewise two-regime BBD mismatch:
    1. Unconditional polynomial core density of `Range((-L_{Λ,β})|_𝒫)` in mean-zero continuous
       observables for ALL `β ≥ 0`;
    2. Unconditional volume-uniform 4D Wilson Poincaré spectral gap on `0 ≤ β < N² / 48` for ALL
       intrinsic `SUNHaarPoincareTensor.IsBoxC1` observables;
    3. Unconditional volume-uniform weighted Helffer–Sjöstrand exponential covariance decay on
       `0 ≤ β < N² / 48` (`κ_α = N/4 - (3β/N)(1 + 3 e^α) > 0`) for ALL intrinsic
       `SUNHaarPoincareTensor.IsBoxC1` observables (ZERO `C³` Poisson `u`!);
    4. Unconditional Osterwalder–Schrader two-point exponential decay for
       `Defs.wilsonOSConnectedTwoPoint` (ZERO `C³` Poisson `u`!), plus a concrete gauge-invariant
       spatial-plaquette non-vacuity witness;
    5. Piecewise-continuous BBD multiscale Polchinski LSI (`S : Finset ℝ`) and its end-to-end
       two-regime UV/IR corollary directly instantiating `twoRegimeCurvature T κ_UV κ_IR`. -/
def Stmt_UnconditionalHelfferSjostrandDecay4D : Prop :=
  -- (1) Polynomial core density of `Range(-L_{Λ,β}|_𝒫)` in mean-zero continuous observables (ALL β ≥ 0)
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β →
    ∀ (f : FiniteBoxConfig N Λ → ℝ), Continuous f →
      (∫ U, f U ∂(boxWilsonMeasure N β Λ) = 0) →
      ∀ (ε : ℝ), 0 < ε →
        ∃ (d : ℕ) (v : BoxPolyDegLe N Λ d),
          ∫ U, (-wilsonLangevinOp β Λ (evalBoxPoly v) U - f U) ^ 2
            ∂(boxWilsonMeasure N β Λ) < ε ^ 2) ∧
  -- (2) Unconditional volume-uniform 4D Wilson Poincaré spectral gap on `0 ≤ β < N² / 48` (all `IsBoxC1`)
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β → β < (N : ℝ) ^ 2 / 48 →
    ∀ (F : FiniteBoxConfig N Λ → ℝ), SUNHaarPoincareTensor.IsBoxC1 N Λ F →
      boxWilsonVar N β Λ F ≤
        ((N : ℝ) / 4 - 12 * β / (N : ℝ))⁻¹ *
          ∫ U, SUNHaarPoincareTensor.boxGamma N Λ F U ∂(boxWilsonMeasure N β Λ)) ∧
  -- (3) Unconditional weighted Helffer–Sjöstrand exponential decay on `0 ≤ β < N² / 48` (ZERO Poisson `u`!)
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β α : ℝ),
    0 ≤ β → 0 ≤ α →
    0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) →
    ∀ (F G : FiniteBoxConfig N Λ → ℝ) (tF tG : ℤ),
      SUNHaarPoincareTensor.IsBoxC1 N Λ F →
      SUNHaarPoincareTensor.IsBoxC1 N Λ G →
      (∀ l : Λ.boxLinks, tF < l.1.site 0 → ∀ a U, WilsonHessianBakryEmery.boxDeriv Λ l a F U = 0) →
      (∀ l : Λ.boxLinks, l.1.site 0 < tG → ∀ a U, WilsonHessianBakryEmery.boxDeriv Λ l a G U = 0) →
      |(boxWilsonCovariance (SUNHaar.sunHaarMeasure N) β Λ
          (fun V => (F (restrictBox V) : ℂ)) (fun V => (G (restrictBox V) : ℂ))).re| ≤
        ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
          Real.exp (-α * ((tG - tF : ℤ) : ℝ)) *
          Real.sqrt (boxDirichletEnergy N Λ β F) *
          Real.sqrt (boxDirichletEnergy N Λ β G)) ∧
  -- (4) Unconditional OS two-point exponential decay for `Defs.wilsonOSConnectedTwoPoint` (ZERO Poisson `u`!)
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β α : ℝ),
    0 ≤ β → 0 ≤ α →
    0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) →
    ∀ (n : ℕ) (F : GaugeConfig N → ℝ),
      (∀ U V : GaugeConfig N, (∀ m : Link, 0 ≤ m.site 0 → U m = V m) → F U = F V) →
      SUNHaarPoincareTensor.IsBoxC1 N Λ (fun W => F (timeReflectConfig (extendBoxConfig W))) →
      SUNHaarPoincareTensor.IsBoxC1 N Λ (fun W => F (timeShiftConfig n (extendBoxConfig W))) →
      |wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure N) β Λ
          (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ))| ≤
        ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
          Real.exp (-α * (n : ℝ)) *
          Real.sqrt (boxDirichletEnergy N Λ β (fun W => F (timeReflectConfig (extendBoxConfig W)))) *
          Real.sqrt (boxDirichletEnergy N Λ β (fun W => F (timeShiftConfig n (extendBoxConfig W))))) ∧
  -- (5) Piecewise-continuous BBD multiscale Polchinski LSI (`S : Finset ℝ`)
  (∀ (E I c α_dot : ℝ → ℝ) (S : Finset ℝ) (C_BBD : ℝ),
    (∀ t ≥ 0, HasDerivAt E (-(c t * I t)) t) →
    Filter.Tendsto E Filter.atTop (nhds 0) →
    (∀ t ≥ 0, 0 ≤ c t ∧ 0 ≤ I t) →
    ContinuousOn I (Set.Ici 0) →
    (∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * α_dot t * I t) →
    (∀ t ≥ 0, IntervalIntegrable α_dot MeasureTheory.volume 0 t) →
    (∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ContinuousAt α_dot t) →
    MeasureTheory.Integrable (fun t => c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s))
      (MeasureTheory.volume.restrict (Set.Ici 0)) →
    (∫ t, c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s)
      ∂(MeasureTheory.volume.restrict (Set.Ici 0))) = C_BBD →
    E 0 ≤ C_BBD * I 0) ∧
  -- (6) End-to-end two-regime UV/IR BBD corollary directly plugging `twoRegimeCurvature` into (5)
  (∀ (E I : ℝ → ℝ) (T κ_UV κ_IR : ℝ),
    0 ≤ T → 0 < κ_UV → 0 < κ_IR →
    (∀ t ≥ 0, HasDerivAt E (-(I t)) t) →
    Filter.Tendsto E Filter.atTop (nhds 0) →
    (∀ t ≥ 0, 0 ≤ I t) →
    ContinuousOn I (Set.Ici 0) →
    (∀ t : ℝ, 0 < t → t ≠ T →
      ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * twoRegimeCurvature T κ_UV κ_IR t * I t) →
    E 0 ≤ ((Real.exp (2 * κ_UV * T) - 1) / (2 * κ_UV) +
      Real.exp (2 * κ_UV * T) / (2 * κ_IR)) * I 0)

theorem unconditional_helffer_sjostrand_decay_4d :
    Stmt_UnconditionalHelfferSjostrandDecay4D := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN Λ β hβ f hf hmean ε hε
    exact exists_poly_langevin_approx hN Λ hβ hf hmean hε
  · intro N hN Λ β hβ hβ_lt F hF
    exact unconditional_wilson_poincare_uniform hN Λ hβ hβ_lt hF
  · intro N hN Λ β α hβ hα hκ F G tF tG hF hG hsuppF hsuppG
    exact unconditional_weighted_helffer_sjostrand_decay hN Λ hβ hα hκ tF tG hF hG hsuppF hsuppG
  · intro N hN Λ β α hβ hα hκ n F hpos hRefl hShift
    exact unconditional_os_twoPoint_decay hN Λ hβ hα hκ n hpos hRefl hShift
  · intro E I c α_dot S C_BBD hE hElim hnn hIcont hIderiv hαint hαcont hInt hVal
    exact bbd_multiscale_polchinski_lsi_piecewise E I c α_dot S C_BBD hE hElim hnn
      hIcont hIderiv hαint hαcont hInt hVal
  · intro E I T κ_UV κ_IR hT hUV hIR hE hElim hInn hIcont hIderiv
    exact bbd_two_regime_polchinski_lsi E I hT hUV hIR hE hElim hInn hIcont hIderiv

end YangMillsMassGap.Research.UnconditionalHelfferSjostrand4D
