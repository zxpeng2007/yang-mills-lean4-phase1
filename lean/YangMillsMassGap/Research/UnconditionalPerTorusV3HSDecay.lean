import YangMillsMassGap.Defs
import YangMillsMassGap.V3Defs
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
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.ZMod.Basic

/-!
# Unconditional Weighted Helffer–Sjöstrand Exponential Decay on Sacred `V3Defs.PerTorusV3` & Piecewise-Continuous BBD Multiscale Polchinski LSI (`YM-W807`)

This module resolves both analytical bottlenecks of `YM-W601` (`HelfferSjostrandDecay`) and lifts
the full unconditional Helffer–Sjöstrand / Poincaré engine directly onto the sacred V3 anisotropic
even periodic 4D torus `YangMillsMassGap.V3.PerTorusV3 Λ`:

1. **Zero-PDE Schrödinger–Neumann Polynomial Core Density (Generic `ι → SU(N)`, ALL `β ≥ 0`)**:
   Using exact ground-state conjugation `(-L_S)(e^{S/2} g) = e^{S/2}(-Δ g + V_S g)`, exact
   finite-dimensional inversion of `λ I - Δ` on `ProdPolyFunSpace N ι d`, Stone–Weierstrass
   uniform approximation on compact `ι → SU(N)`, `C²` Taylor approximation of `e^{S/2}` via
   `Complex.exp_bound'`, and an approximate Neumann shift from `λ₀ = M_V + 1` down to `0` via
   Holley–Stroock Poincaré (`SUNHaarPoincareTensor.prodHaar_poincare_poly`), we prove that
   `Range((-L_S)|_𝒫)` is `L²(μ_S)`-dense in mean-zero continuous observables with zero elliptic
   PDE regularity hypotheses.
2. **Exact Non-Abelian Weighted Weitzenböck Identity on 1-Forms & Single-`d` Witten–Galerkin**:
   On finite-dimensional polynomial 1-forms `V_d^{(1)}`, multiplication by a link-only exponential
   weight `W_ω` is an exact linear automorphism. The Hodge–Witten form `Q₀(W_ω ψ, ψ)` satisfies the
   zero-error weighted Weitzenböck identity with exact Ricci term `(N/4) ∑ ω_l ‖ψ_{l,a}‖²`.
   Solving `Q₀(ψ_d, φ) = ⟨dF, φ⟩` via `Subspace.dual_finrank_eq` and eliminating the residual at a
   single finite degree `d₀` yields unconditional volume-uniform Poincaré and weighted
   Helffer–Sjöstrand exponential covariance decay for all intrinsic `C¹` observables (`IsPerC1`).
3. **Direct Lift onto Sacred `V3Defs.PerTorusV3 Λ` via 1-Lipschitz Circular Distance `φ_R(t)`**:
   For all `N ≥ 2`, `Λ : SymmetricBox`, `0 ≤ β < N² / 48`, and `n + R + 1 ≤ Λ.Lt`, the periodic
   distance `perSlabDist Λ.Lt R` to the reflected slab `{-R-1, …, 0} (mod 2 Λ.Lt)` is 1-Lipschitz,
   vanishes on the reflected support, is `≥ n` on the shifted support, and yields unconditional
   volume-uniform Poincaré and `V3.perOSConnectedPairingV3` exponential decay surviving the sacred
   V3 iterated thermodynamic limit `lim_{Ls → ∞} lim_{Lt → ∞}`, witnessed non-vacuously by
   gauge-invariant spatial plaquette observables.
4. **Piecewise-Continuous BBD Multiscale Polchinski LSI (`S : Finset ℝ`)**:
   Replaces `Continuous α_dot` in `YM-W601` by `IntervalIntegrable` + continuity off a finite
   breakpoint set `S : Finset ℝ`, allowing the discontinuous `twoRegimeCurvature T κ_UV κ_IR`
   (`S = {T}`) to plug directly into the main BBD theorem and recover the exact closed-form
   two-regime bound end-to-end.
-/

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.V3

namespace YangMillsMassGap.Research.UnconditionalPerTorusV3HSDecay

open ChatterjeeRecursion BakryEmerySUN

/-! ## 1. Generic `ι → SU(N)` Product Haar Calculus, Ambient Bridge & Intrinsic Gibbs IBP -/

section GenericProductCalculus

/-- Normalized product Haar probability measure on `ι → SU(N)`. -/
def prodHaarMeasure (N : ℕ) (ι : Type*) [Fintype ι] : Measure (ι → SUN N) :=
  Measure.pi (fun _ : ι => SUNHaar.sunHaarMeasure N)

instance instIsProbabilityMeasure_prodHaarMeasure (N : ℕ) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (prodHaarMeasure N ι) := by
  unfold prodHaarMeasure
  infer_instance

instance instIsOpenPosMeasure_prodHaarMeasure (N : ℕ) (ι : Type*) [Fintype ι] :
    Measure.IsOpenPosMeasure (prodHaarMeasure N ι) := by
  unfold prodHaarMeasure
  infer_instance

/-- Left-multiply coordinate `l` of `U : ι → SU(N)` by `g ∈ SU(N)`. -/
def prodPerturb {N : ℕ} {ι : Type*} [DecidableEq ι]
    (U : ι → SUN N) (l : ι) (g : SUN N) : ι → SUN N :=
  Function.update U l (g * U l)

@[simp] lemma prodPerturb_one {N : ℕ} {ι : Type*} [DecidableEq ι]
    (U : ι → SUN N) (l : ι) : prodPerturb U l 1 = U := by
  funext k
  by_cases hk : k = l
  · subst hk; simp [prodPerturb]
  · simp [prodPerturb, hk]

lemma prodPerturb_mul {N : ℕ} {ι : Type*} [DecidableEq ι]
    (U : ι → SUN N) (l : ι) (g₁ g₂ : SUN N) :
    prodPerturb (prodPerturb U l g₁) l g₂ = prodPerturb U l (g₂ * g₁) := by
  funext k
  by_cases hk : k = l
  · subst hk; simp [prodPerturb, mul_assoc]
  · simp [prodPerturb, hk]

lemma continuous_prodPerturb_right {N : ℕ} {ι : Type*} [DecidableEq ι]
    (l : ι) (g : SUN N) : Continuous (fun U : ι → SUN N => prodPerturb U l g) := by
  refine continuous_pi fun k => ?_
  by_cases hk : k = l
  · subst hk
    simp only [prodPerturb, Function.update_self]
    exact (continuous_const_mul g).comp (continuous_apply k)
  · simp only [prodPerturb, Function.update_of_ne hk]
    exact continuous_apply k

lemma continuous_prodPerturb_expSU {N : ℕ} {ι : Type*} [DecidableEq ι]
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    Continuous (fun p : ℝ × (ι → SUN N) =>
      prodPerturb p.2 l (LatticeSchwingerDyson.expSU X hX p.1)) := by
  refine continuous_pi fun k => ?_
  by_cases hk : k = l
  · subst hk
    simp only [prodPerturb, Function.update_self]
    have hexp : Continuous (fun t : ℝ => LatticeSchwingerDyson.expSU X hX t) :=
      LatticeSchwingerDyson.continuous_expSU X hX
    exact Continuous.mul (hexp.comp continuous_fst) ((continuous_apply k).comp continuous_snd)
  · simp only [prodPerturb, Function.update_of_ne hk]
    exact (continuous_apply k).comp continuous_snd

/-- Left-translation invariance of `prodHaarMeasure N ι` on coordinate `l`. -/
theorem integral_prodPerturb_eq_self {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : ι) (g : SUN N) {Φ : (ι → SUN N) → ℝ} (hΦ : Continuous Φ) :
    ∫ U : ι → SUN N, Φ (prodPerturb U l g) ∂(prodHaarMeasure N ι) =
      ∫ U : ι → SUN N, Φ U ∂(prodHaarMeasure N ι) := by
  let μ1 := SUNHaar.sunHaarMeasure N
  let ι' := { i : ι // i ≠ l }
  let μ' := Measure.pi (fun _ : ι' => μ1)
  let e := CharacterExpansion.splitCoordEquiv (α := SUN N) l
  have hmp := CharacterExpansion.measurePreserving_splitCoordEquiv_symm μ1 l
  have he_cont : Continuous e.symm := by
    refine continuous_pi fun i => ?_
    change Continuous (fun p : SUN N × (ι' → SUN N) => if hi : i = l then p.1 else p.2 ⟨i, hi⟩)
    by_cases hi : i = l
    · simp only [hi, ↓reduceDIte]; exact continuous_fst
    · simp only [hi, ↓reduceDIte]; exact (continuous_apply (⟨i, hi⟩ : ι')).comp continuous_snd
  have h1_int : Integrable (fun p : SUN N × (ι' → SUN N) => Φ (prodPerturb (e.symm p) l g)) (μ1.prod μ') :=
    ((hΦ.comp (continuous_prodPerturb_right l g)).comp he_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2_int : Integrable (fun p : SUN N × (ι' → SUN N) => Φ (e.symm p)) (μ1.prod μ') :=
    (hΦ.comp he_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : ∀ (u : SUN N) (rest : ι' → SUN N),
      prodPerturb (e.symm (u, rest)) l g = e.symm (g * u, rest) := by
    intro u rest
    funext i
    by_cases hi : i = l
    · subst hi; simp [prodPerturb, e, CharacterExpansion.splitCoordEquiv]
    · simp [prodPerturb, hi, e, CharacterExpansion.splitCoordEquiv]
  unfold prodHaarMeasure
  rw [← hmp.integral_comp' (fun U => Φ (prodPerturb U l g)), ← hmp.integral_comp' Φ,
    MeasureTheory.integral_prod_symm _ h1_int, MeasureTheory.integral_prod_symm _ h2_int]
  refine integral_congr_ae (Eventually.of_forall fun rest => ?_)
  simp_rw [hsplit]
  exact MeasureTheory.integral_mul_left_eq_self (fun u : SUN N => Φ (e.symm (u, rest))) g

/-- Translating the derivative at `t = 0` along the one-parameter subgroup to arbitrary `s : ℝ`. -/
lemma hasDerivAt_prodPerturb_all {N : ℕ} {ι : Type*} [DecidableEq ι]
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
    (Φ DΦ : (ι → SUN N) → ℝ)
    (hderiv : ∀ U : ι → SUN N,
      HasDerivAt (fun t : ℝ => Φ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX t))) (DΦ U) 0)
    (U : ι → SUN N) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Φ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX t)))
      (DΦ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX s))) s := by
  let V := prodPerturb U l (LatticeSchwingerDyson.expSU X hX s)
  have hV := hderiv V
  have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
  have hcomp : HasDerivAt (fun t : ℝ =>
      Φ (prodPerturb V l (LatticeSchwingerDyson.expSU X hX (t - s)))) ((1 : ℝ) • DΦ V) s := by
    have hV' : HasDerivAt
        (fun t : ℝ => Φ (prodPerturb V l (LatticeSchwingerDyson.expSU X hX t)))
        (DΦ V) ((fun t : ℝ => t - s) s) := by
      simpa only [sub_self] using hV
    exact HasDerivAt.scomp (h := fun t : ℝ => t - s) s hV' hsub
  have heq : (fun t : ℝ => Φ (prodPerturb V l (LatticeSchwingerDyson.expSU X hX (t - s)))) =
      (fun t : ℝ => Φ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX t))) := by
    funext t
    dsimp only [V]
    rw [prodPerturb_mul, ← MultiLinkLoopEq.expSU_add, sub_add_cancel]
  rw [heq, one_smul] at hcomp
  exact hcomp

/-- Real-valued generic product Haar integration by parts on `ι → SU(N)`. -/
theorem prod_haar_integration_by_parts {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X)
    (Φ DΦ : (ι → SUN N) → ℝ) (hΦ : Continuous Φ) (hDΦ : Continuous DΦ)
    (hderiv : ∀ U : ι → SUN N,
      HasDerivAt (fun t : ℝ => Φ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX t))) (DΦ U) 0) :
    ∫ U : ι → SUN N, DΦ U ∂(prodHaarMeasure N ι) = 0 := by
  have hpath := continuous_prodPerturb_expSU (N := N) (ι := ι) l X hX
  have hG'cont : Continuous (fun p : ℝ × (ι → SUN N) =>
      DΦ (prodPerturb p.2 l (LatticeSchwingerDyson.expSU X hX p.1))) :=
    hDΦ.comp hpath
  have hGcont : ∀ s : ℝ, Continuous (fun U : ι → SUN N =>
      Φ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX s))) := fun s =>
    hΦ.comp (continuous_prodPerturb_right l (LatticeSchwingerDyson.expSU X hX s))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set (ι → SUN N)))).exists_bound_of_continuousOn
    hG'cont.continuousOn
  have hG0_int : Integrable (fun U : ι → SUN N =>
      Φ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX 0))) (prodHaarMeasure N ι) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (hGcont 0)
  have hG'0_cont : Continuous (fun U : ι → SUN N =>
      DΦ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX 0))) :=
    hDΦ.comp (continuous_prodPerturb_right l (LatticeSchwingerDyson.expSU X hX 0))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := prodHaarMeasure N ι)
    (F := fun s U => Φ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX s)))
    (F' := fun s U => DΦ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX s)))
    (x₀ := 0) (bound := fun _ => C) (s := Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun s => (hGcont s).aestronglyMeasurable)
    hG0_int
    hG'0_cont.aestronglyMeasurable
    (ae_of_all _ fun U s hs => hC (s, U) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ _⟩)
    (integrable_const C)
    (ae_of_all _ fun U s _ => hasDerivAt_prodPerturb_all l X hX Φ DΦ hderiv U s)
  have hconst :
      (fun s : ℝ => ∫ U : ι → SUN N,
        Φ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX s)) ∂(prodHaarMeasure N ι)) =
      fun _ => ∫ U : ι → SUN N, Φ U ∂(prodHaarMeasure N ι) :=
    funext fun s => integral_prodPerturb_eq_self l (LatticeSchwingerDyson.expSU X hX s) hΦ
  have h0 := key.2
  rw [hconst] at h0
  have h1 := h0.unique (hasDerivAt_const 0 _)
  have hG0 : (fun U : ι → SUN N =>
      DΦ (prodPerturb U l (LatticeSchwingerDyson.expSU X hX 0))) = DΦ :=
    funext fun U => by simp [MultiLinkLoopEq.expSU_zero, prodPerturb_one]
  rw [hG0] at h1
  exact h1

/-- Ambient matrix representation of `U : ι → SU(N)`. -/
def prodMatrixVal {N : ℕ} {ι : Type*} (U : ι → SUN N) :
    WilsonHessianBakryEmery.BoxMatSpace ι N :=
  fun l => (U l).1

lemma continuous_prodMatrixVal {N : ℕ} {ι : Type*} :
    Continuous (prodMatrixVal (N := N) (ι := ι)) := by
  refine continuous_pi fun l => ?_
  have h1 : Continuous (fun g : SUN N => (g.1 : Fin N → Fin N → ℂ)) := continuous_subtype_val
  exact h1.comp (continuous_apply l)

/-- Intrinsic `C¹` regularity along every link and Gell-Mann generator on `ι → SU(N)`. -/
def IsProdC1 (N : ℕ) {ι : Type*} [DecidableEq ι] (F : (ι → SUN N) → ℝ) : Prop :=
  Continuous F ∧
  ∀ (l : ι) (a : GellMannIndex N),
    Continuous (SUNHaarPoincareTensor.prodDeriv l a F) ∧
    ∀ (U : ι → SUN N),
      HasDerivAt (fun t : ℝ => F (prodPerturb U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (SUNHaarPoincareTensor.prodDeriv l a F U) 0

/-- Intrinsic bilinear carré du champ on `ι → SU(N)`. -/
def prodGammaBilin {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : (ι → SUN N) → ℝ) (U : ι → SUN N) : ℝ :=
  ∑ l : ι, ∑ a : GellMannIndex N,
    SUNHaarPoincareTensor.prodDeriv l a F U * SUNHaarPoincareTensor.prodDeriv l a G U

/-- Intrinsic product Casimir Laplacian on `ι → SU(N)`. -/
def prodLaplacian {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → SUN N) → ℝ) (U : ι → SUN N) : ℝ :=
  ∑ l : ι, ∑ a : GellMannIndex N,
    SUNHaarPoincareTensor.prodDeriv l a (SUNHaarPoincareTensor.prodDeriv l a F) U

/-- Intrinsic Langevin operator `L_S F = Δ F - Γ(S, F)` on `ι → SU(N)`. -/
def prodLangevinOp {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S F : (ι → SUN N) → ℝ) (U : ι → SUN N) : ℝ :=
  prodLaplacian F U - prodGammaBilin S F U

/-- Formal `L²(μ_S)` adjoint of `D_{l,a}`: `D_{l,a}^* H = -D_{l,a} H + (D_{l,a} S) H`. -/
def prodAdjDeriv {N : ℕ} {ι : Type*} [DecidableEq ι]
    (S : (ι → SUN N) → ℝ) (l : ι) (a : GellMannIndex N)
    (H : (ι → SUN N) → ℝ) (U : ι → SUN N) : ℝ :=
  -SUNHaarPoincareTensor.prodDeriv l a H U +
    SUNHaarPoincareTensor.prodDeriv l a S U * H U

/-- Bridge: any function with a `C¹` ambient extension has directional derivative equal to
    `WilsonHessianBakryEmery.boxLeftDerivAmb` along every single-link Gell-Mann geodesic. -/
lemma hasDerivAt_prodPerturb_of_amb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : ι) (a : GellMannIndex N) {F : (ι → SUN N) → ℝ}
    {F_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 1 F_amb) (hExt : ∀ U : ι → SUN N, F U = F_amb (prodMatrixVal U))
    (U : ι → SUN N) :
    HasDerivAt
      (fun t : ℝ => F (prodPerturb U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
      (WilsonHessianBakryEmery.boxLeftDerivAmb l a F_amb (prodMatrixVal U)) 0 := by
  let γl : ℝ → (Fin N → Fin N → ℂ) := fun t =>
    (NormedSpace.exp (t • gellMann N a) * (U l).1 : Matrix (Fin N) (Fin N) ℂ)
  have hpath : (fun t : ℝ => prodMatrixVal (prodPerturb U l
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))) =
      fun t : ℝ => WilsonHessianBakryEmery.embedLink (prodMatrixVal U) l (γl t) := by
    funext t k
    by_cases hk : k = l
    · subst hk
      change (prodPerturb U k
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t) k).1 =
        Function.update (prodMatrixVal U) k (γl t) k
      rw [Function.update_self]
      simp [prodPerturb, γl]
    · change (prodPerturb U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t) k).1 =
        Function.update (prodMatrixVal U) l (γl t) k
      simp [prodPerturb, hk, prodMatrixVal]
  have hfun : (fun t : ℝ => F (prodPerturb U l
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))) =
      fun t : ℝ => F_amb (WilsonHessianBakryEmery.embedLink (prodMatrixVal U) l (γl t)) := by
    funext t; rw [hExt]; exact congrArg F_amb (congrFun hpath t)
  rw [hfun]
  have hmat : HasDerivAt γl
      ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (U l).1 : Matrix (Fin N) (Fin N) ℂ) :
        Fin N → Fin N → ℂ) 0 :=
    LatticeSchwingerDyson.hasDerivAt_expMat_mul (gellMann N a) (U l).1 0
  have hemb : HasDerivAt (fun t : ℝ => WilsonHessianBakryEmery.embedLink (prodMatrixVal U) l (γl t))
      (WilsonHessianBakryEmery.singleLinkEmbedCLM l
        ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (U l).1 : Matrix (Fin N) (Fin N) ℂ) :
          Fin N → Fin N → ℂ)) 0 :=
    (WilsonHessianBakryEmery.hasFDerivAt_embedLink (prodMatrixVal U) l (γl 0)).comp_hasDerivAt 0 hmat
  have h0 : γl 0 = prodMatrixVal U l := by
    change (NormedSpace.exp ((0 : ℝ) • gellMann N a) * (U l).1 : Matrix (Fin N) (Fin N) ℂ) = (U l).1
    simp [NormedSpace.exp_zero]
  have h0emb : WilsonHessianBakryEmery.embedLink (prodMatrixVal U) l (γl 0) = prodMatrixVal U := by
    rw [h0]
    exact Function.update_eq_self l (prodMatrixVal U)
  have hdir : WilsonHessianBakryEmery.singleLinkEmbedCLM l
      ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (U l).1 : Matrix (Fin N) (Fin N) ℂ) :
        Fin N → Fin N → ℂ) =
      WilsonHessianBakryEmery.singleLinkLeftMulCLM l (gellMann N a) (prodMatrixVal U) := by
    have hmul : ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (U l).1 :
        Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℂ) =
        leftMulCLM (gellMann N a) (prodMatrixVal U l) := by
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
      rfl
    rw [hmul]
    have hs := WilsonHessianBakryEmery.singleLinkEmbedCLM_leftMul
      (prodMatrixVal U) l (gellMann N a) (prodMatrixVal U l)
    have hupd : WilsonHessianBakryEmery.embedLink (prodMatrixVal U) l (prodMatrixVal U l) =
        prodMatrixVal U := Function.update_eq_self l (prodMatrixVal U)
    rw [hupd] at hs
    exact hs
  have hcomp := (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hemb
  rw [h0emb, hdir] at hcomp
  exact hcomp

lemma prodDeriv_eq_amb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : ι) (a : GellMannIndex N) {F : (ι → SUN N) → ℝ}
    {F_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 1 F_amb) (hExt : ∀ U : ι → SUN N, F U = F_amb (prodMatrixVal U))
    (U : ι → SUN N) :
    SUNHaarPoincareTensor.prodDeriv l a F U =
      WilsonHessianBakryEmery.boxLeftDerivAmb l a F_amb (prodMatrixVal U) :=
  (hasDerivAt_prodPerturb_of_amb l a hF hExt U).deriv

lemma isProdC1_of_amb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → SUN N) → ℝ} {F_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 1 F_amb) (hExt : ∀ U : ι → SUN N, F U = F_amb (prodMatrixVal U)) :
    IsProdC1 N F := by
  have hFcont : Continuous F := by
    rw [show F = fun U => F_amb (prodMatrixVal U) from funext hExt]
    exact hF.continuous.comp continuous_prodMatrixVal
  refine ⟨hFcont, fun l a => ⟨?_, fun U => ?_⟩⟩
  · have hDcont : Continuous (WilsonHessianBakryEmery.boxLeftDerivAmb l a F_amb) :=
      (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hF
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    rw [show SUNHaarPoincareTensor.prodDeriv l a F =
        fun U => WilsonHessianBakryEmery.boxLeftDerivAmb l a F_amb (prodMatrixVal U) from
        funext fun U => prodDeriv_eq_amb l a hF hExt U]
    exact hDcont.comp continuous_prodMatrixVal
  · rw [prodDeriv_eq_amb l a hF hExt U]
    exact hasDerivAt_prodPerturb_of_amb l a hF hExt U

lemma prodGammaBilin_eq_amb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → SUN N) → ℝ} {F_amb G_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 1 F_amb) (hG : ContDiff ℝ 1 G_amb)
    (hExtF : ∀ U, F U = F_amb (prodMatrixVal U)) (hExtG : ∀ U, G U = G_amb (prodMatrixVal U))
    (U : ι → SUN N) :
    prodGammaBilin F G U =
      WilsonHessianBakryEmery.boxGammaBilinAmb F_amb G_amb (prodMatrixVal U) := by
  unfold prodGammaBilin WilsonHessianBakryEmery.boxGammaBilinAmb
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  rw [prodDeriv_eq_amb l a hF hExtF U, prodDeriv_eq_amb l a hG hExtG U]

lemma prodLaplacian_eq_amb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → SUN N) → ℝ} {F_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 2 F_amb) (hExtF : ∀ U, F U = F_amb (prodMatrixVal U))
    (U : ι → SUN N) :
    prodLaplacian F U = WilsonHessianBakryEmery.boxLaplacianAmb F_amb (prodMatrixVal U) := by
  unfold prodLaplacian WilsonHessianBakryEmery.boxLaplacianAmb
    WilsonHessianBakryEmery.boxSingleLinkLapAmb
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  have hF1 : ContDiff ℝ 1 F_amb := hF.of_le (by norm_num)
  have hDa1 : ContDiff ℝ 1 (WilsonHessianBakryEmery.boxLeftDerivAmb l a F_amb) :=
    WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hF (by norm_num)
  exact prodDeriv_eq_amb l a hDa1 (fun V => prodDeriv_eq_amb l a hF1 hExtF V) U

lemma prodLangevinOp_eq_amb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S F : (ι → SUN N) → ℝ} {S_amb F_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hS : ContDiff ℝ 1 S_amb) (hF : ContDiff ℝ 2 F_amb)
    (hExtS : ∀ U, S U = S_amb (prodMatrixVal U)) (hExtF : ∀ U, F U = F_amb (prodMatrixVal U))
    (U : ι → SUN N) :
    prodLangevinOp S F U = WilsonHessianBakryEmery.langevinAmb S_amb F_amb (prodMatrixVal U) := by
  unfold prodLangevinOp WilsonHessianBakryEmery.langevinAmb
  rw [prodLaplacian_eq_amb hF hExtF U,
    prodGammaBilin_eq_amb hS (hF.of_le (by norm_num)) hExtS hExtF U]

/-! ### Generic Gibbs Probability Measure & Intrinsic Integration by Parts -/

/-- Boltzmann weight `exp(-S(U))` on `ι → SU(N)`. -/
def gibbsWeight {N : ℕ} {ι : Type*} (S : (ι → SUN N) → ℝ) (U : ι → SUN N) : ℝ :=
  Real.exp (-S U)

/-- Partition function `Z_S = ∫ exp(-S(U)) dμ_Haar`. -/
def gibbsPartitionFn {N : ℕ} {ι : Type*} [Fintype ι] (S : (ι → SUN N) → ℝ) : ℝ :=
  ∫ U : ι → SUN N, gibbsWeight S U ∂(prodHaarMeasure N ι)

/-- Normalized Radon–Nikodym density `Z_S⁻¹ exp(-S(U))`. -/
def gibbsDensity {N : ℕ} {ι : Type*} [Fintype ι] (S : (ι → SUN N) → ℝ) (U : ι → SUN N) : ℝ :=
  (gibbsPartitionFn S)⁻¹ * gibbsWeight S U

/-- Normalized Gibbs probability measure `dμ_S = Z_S⁻¹ exp(-S) dμ_Haar`. -/
def gibbsMeasure {N : ℕ} {ι : Type*} [Fintype ι] (S : (ι → SUN N) → ℝ) : Measure (ι → SUN N) :=
  (prodHaarMeasure N ι).withDensity (fun U => ENNReal.ofReal (gibbsDensity S U))

lemma gibbsPartitionFn_pos {N : ℕ} {ι : Type*} [Fintype ι]
    {S : (ι → SUN N) → ℝ} (hS : Continuous S) : 0 < gibbsPartitionFn S := by
  have hw_cont : Continuous (gibbsWeight S) := Real.continuous_exp.comp hS.neg
  have hw_int : Integrable (gibbsWeight S) (prodHaarMeasure N ι) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod hw_cont
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hw_cont hw_int
    (fun U => (Real.exp_pos _).le)
    (x := fun _ => 1) (Real.exp_pos _).ne'

lemma continuous_gibbsDensity {N : ℕ} {ι : Type*} [Fintype ι]
    {S : (ι → SUN N) → ℝ} (hS : Continuous S) : Continuous (gibbsDensity S) :=
  continuous_const.mul (Real.continuous_exp.comp hS.neg)

lemma gibbsDensity_pos {N : ℕ} {ι : Type*} [Fintype ι]
    {S : (ι → SUN N) → ℝ} (hS : Continuous S) (U : ι → SUN N) :
    0 < gibbsDensity S U :=
  mul_pos (inv_pos.mpr (gibbsPartitionFn_pos hS)) (Real.exp_pos _)

lemma gibbsMeasure_isProbability {N : ℕ} {ι : Type*} [Fintype ι]
    {S : (ι → SUN N) → ℝ} (hS : Continuous S) : IsProbabilityMeasure (gibbsMeasure S) := by
  constructor
  unfold gibbsMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (continuous_gibbsDensity hS))
      (Eventually.of_forall fun U => (gibbsDensity_pos hS U).le)]
  have h1 : ∫ U : ι → SUN N, gibbsDensity S U ∂(prodHaarMeasure N ι) = 1 := by
    unfold gibbsDensity
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (gibbsPartitionFn_pos hS).ne'
  rw [h1, ENNReal.ofReal_one]

lemma integral_gibbsMeasure_eq_density {N : ℕ} {ι : Type*} [Fintype ι]
    {S : (ι → SUN N) → ℝ} (hS : Continuous S) (f : (ι → SUN N) → ℝ) :
    ∫ U : ι → SUN N, f U ∂(gibbsMeasure S) =
      ∫ U : ι → SUN N, gibbsDensity S U * f U ∂(prodHaarMeasure N ι) := by
  unfold gibbsMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun U => ENNReal.ofReal (gibbsDensity S U))
    (ENNReal.continuous_ofReal.comp (continuous_gibbsDensity hS)).measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gibbsDensity_pos hS U).le, smul_eq_mul]

lemma integral_gibbsMeasure_eq {N : ℕ} {ι : Type*} [Fintype ι]
    {S : (ι → SUN N) → ℝ} (hS : Continuous S) (f : (ι → SUN N) → ℝ) :
    ∫ U : ι → SUN N, f U ∂(gibbsMeasure S) =
      (gibbsPartitionFn S)⁻¹ *
        ∫ U : ι → SUN N, gibbsWeight S U * f U ∂(prodHaarMeasure N ι) := by
  rw [integral_gibbsMeasure_eq_density hS]
  unfold gibbsDensity
  have hmul : (fun U : ι → SUN N => (gibbsPartitionFn S)⁻¹ * gibbsWeight S U * f U) =
      fun U => (gibbsPartitionFn S)⁻¹ * (gibbsWeight S U * f U) := by
    funext U; ring
  rw [hmul, integral_const_mul]

/-- Definiteness of weighted continuous `L²` integral on `ι → SU(N)`. -/
lemma eq_zero_of_integral_sq_eq_zero {N : ℕ} {ι : Type*} [Fintype ι]
    {w f : (ι → SUN N) → ℝ} (hw : Continuous w) (hw_pos : ∀ U, 0 < w U)
    (hf : Continuous f) (h0 : ∫ U : ι → SUN N, w U * (f U) ^ 2 ∂(prodHaarMeasure N ι) = 0) :
    ∀ U, f U = 0 := by
  intro U
  by_contra hne
  have hcont : Continuous (fun V => w V * (f V) ^ 2) := hw.mul (hf.pow 2)
  have hint : Integrable (fun V => w V * (f V) ^ 2) (prodHaarMeasure N ι) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod hcont
  have hpos : 0 < ∫ V : ι → SUN N, w V * (f V) ^ 2 ∂(prodHaarMeasure N ι) :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hcont hint
      (fun V => mul_nonneg (hw_pos V).le (sq_nonneg _))
      (mul_pos (hw_pos U) (sq_pos_of_ne_zero hne)).ne'
  exact hpos.ne' h0

/-- **Intrinsic Single-Link Gibbs Integration by Parts** for ALL `IsProdC1` observables `G, H`:
    `∫ (D_{l,a} G) H dμ_S = ∫ G (D_{l,a}^* H) dμ_S`. -/
theorem integral_gibbs_prodDeriv_mul {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : (ι → SUN N) → ℝ} (hS : IsProdC1 N S) (l : ι) (a : GellMannIndex N)
    {G H : (ι → SUN N) → ℝ} (hG : IsProdC1 N G) (hH : IsProdC1 N H) :
    ∫ U : ι → SUN N, SUNHaarPoincareTensor.prodDeriv l a G U * H U ∂(gibbsMeasure S) =
      ∫ U : ι → SUN N, G U * prodAdjDeriv S l a H U ∂(gibbsMeasure S) := by
  rw [integral_gibbsMeasure_eq hS.1, integral_gibbsMeasure_eq hS.1]
  congr 1
  let Φ : (ι → SUN N) → ℝ := fun U => gibbsWeight S U * (G U * H U)
  let DΦ : (ι → SUN N) → ℝ := fun U =>
    gibbsWeight S U * (SUNHaarPoincareTensor.prodDeriv l a G U * H U) -
      gibbsWeight S U * (G U * prodAdjDeriv S l a H U)
  have hw_cont : Continuous (gibbsWeight S) := Real.continuous_exp.comp hS.1.neg
  have hDS_cont := (hS.2 l a).1
  have hDG_cont := (hG.2 l a).1
  have hDH_cont := (hH.2 l a).1
  have hΦ_cont : Continuous Φ := hw_cont.mul (hG.1.mul hH.1)
  have hAdj_cont : Continuous (prodAdjDeriv S l a H) :=
    hDH_cont.neg.add (hDS_cont.mul hH.1)
  have hDΦ_cont : Continuous DΦ :=
    (hw_cont.mul (hDG_cont.mul hH.1)).sub (hw_cont.mul (hG.1.mul hAdj_cont))
  have hzero : ∫ U : ι → SUN N, DΦ U ∂(prodHaarMeasure N ι) = 0 := by
    refine prod_haar_integration_by_parts l (gellMann N a) (gellMann_isInsuN N a) Φ DΦ
      hΦ_cont hDΦ_cont fun U => ?_
    have hdS := (hS.2 l a).2 U
    have hdG := (hG.2 l a).2 U
    have hdH := (hH.2 l a).2 U
    have hdW : HasDerivAt
        (fun t : ℝ => gibbsWeight S (prodPerturb U l
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (-(SUNHaarPoincareTensor.prodDeriv l a S U) * gibbsWeight S U) 0 := by
      have h := hdS.fun_neg.exp
      have hval : Real.exp (-S (prodPerturb U l
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0))) *
            -(SUNHaarPoincareTensor.prodDeriv l a S U) =
            -(SUNHaarPoincareTensor.prodDeriv l a S U) * gibbsWeight S U := by
        simp only [MultiLinkLoopEq.expSU_zero, prodPerturb_one, gibbsWeight]
        ring
      rw [hval] at h
      exact h
    have hdR := hdW.fun_mul (hdG.fun_mul hdH)
    have hRval :
        -(SUNHaarPoincareTensor.prodDeriv l a S U) * gibbsWeight S U *
          (G (prodPerturb U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
           H (prodPerturb U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0))) +
        gibbsWeight S (prodPerturb U l
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
          (SUNHaarPoincareTensor.prodDeriv l a G U *
             H (prodPerturb U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) +
           G (prodPerturb U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
             SUNHaarPoincareTensor.prodDeriv l a H U) = DΦ U := by
      simp only [MultiLinkLoopEq.expSU_zero, prodPerturb_one, DΦ, prodAdjDeriv]
      ring
    rw [hRval] at hdR
    exact hdR
  have hint1 : Integrable (fun U => gibbsWeight S U * (SUNHaarPoincareTensor.prodDeriv l a G U * H U))
      (prodHaarMeasure N ι) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (hw_cont.mul (hDG_cont.mul hH.1))
  have hint2 : Integrable (fun U => gibbsWeight S U * (G U * prodAdjDeriv S l a H U))
      (prodHaarMeasure N ι) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (hw_cont.mul (hG.1.mul hAdj_cont))
  change ∫ U, (gibbsWeight S U * (SUNHaarPoincareTensor.prodDeriv l a G U * H U) -
    gibbsWeight S U * (G U * prodAdjDeriv S l a H U)) ∂(prodHaarMeasure N ι) = 0 at hzero
  rw [integral_sub hint1 hint2] at hzero
  linarith

/-- Symmetric Gibbs integration by parts for `prodGammaBilin` and `-prodLangevinOp` when `G` is
    intrinsic `IsProdC1` and `H` has a `C²` ambient extension. -/
theorem integral_gibbs_prodGammaBilin_eq {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : (ι → SUN N) → ℝ} (hS : IsProdC1 N S)
    {G H : (ι → SUN N) → ℝ} (hG : IsProdC1 N G)
    {H_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hH2 : ContDiff ℝ 2 H_amb) (hExtH : ∀ U, H U = H_amb (prodMatrixVal U)) :
    ∫ U : ι → SUN N, prodGammaBilin G H U ∂(gibbsMeasure S) =
      ∫ U : ι → SUN N, G U * (-prodLangevinOp S H U) ∂(gibbsMeasure S) := by
  haveI : IsProbabilityMeasure (gibbsMeasure S) := gibbsMeasure_isProbability hS.1
  have hH1 : ContDiff ℝ 1 H_amb := hH2.of_le (by norm_num)
  have hDH_c1 : ∀ (l : ι) (a : GellMannIndex N),
      IsProdC1 N (SUNHaarPoincareTensor.prodDeriv l a H) := fun l a =>
    isProdC1_of_amb (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hH2 (by norm_num))
      (fun U => prodDeriv_eq_amb l a hH1 hExtH U)
  have hterm : ∀ (l : ι) (a : GellMannIndex N),
      ∫ U : ι → SUN N,
        SUNHaarPoincareTensor.prodDeriv l a G U * SUNHaarPoincareTensor.prodDeriv l a H U
        ∂(gibbsMeasure S) =
      ∫ U : ι → SUN N,
        G U * prodAdjDeriv S l a (SUNHaarPoincareTensor.prodDeriv l a H) U
        ∂(gibbsMeasure S) := fun l a =>
    integral_gibbs_prodDeriv_mul hS l a hG (hDH_c1 l a)
  unfold prodGammaBilin
  have hint_lhs : ∀ (l : ι) (a : GellMannIndex N),
      Integrable (fun U => SUNHaarPoincareTensor.prodDeriv l a G U *
        SUNHaarPoincareTensor.prodDeriv l a H U) (gibbsMeasure S) := fun l a =>
    SUNHaarPoincareTensor.integrable_of_continuous_prod ((hG.2 l a).1.mul (hDH_c1 l a).1)
  have hint_rhs : ∀ (l : ι) (a : GellMannIndex N),
      Integrable (fun U => G U * prodAdjDeriv S l a (SUNHaarPoincareTensor.prodDeriv l a H) U)
        (gibbsMeasure S) := fun l a =>
    SUNHaarPoincareTensor.integrable_of_continuous_prod
      (hG.1.mul (((hDH_c1 l a).2 l a).1.neg.add ((hS.2 l a).1.mul (hDH_c1 l a).1)))
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_lhs l a]
  simp_rw [integral_finsetSum _ fun a _ => hint_lhs _ a, hterm,
    ← integral_finsetSum _ fun a _ => hint_rhs _ a]
  rw [← integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_rhs l a]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [← Finset.mul_sum]
  congr 1
  unfold prodLangevinOp prodLaplacian prodGammaBilin prodAdjDeriv
  simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- Elementary `L²(μ)` norm helper `√(∫ f² dμ)` avoiding `Lp` quotient boilerplate. -/
def l2Norm {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  Real.sqrt (∫ x, (f x) ^ 2 ∂μ)

lemma l2Norm_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    0 ≤ l2Norm μ f := Real.sqrt_nonneg _

lemma l2Norm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    (l2Norm μ f) ^ 2 = ∫ x, (f x) ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma abs_integral_mul_le_l2Norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    |∫ x, f x * g x ∂μ| ≤ l2Norm μ f * l2Norm μ g := by
  have hcs := ZegarlinskiDobrushinLSI.sq_integral_mul_le_mul_integral_sq hf2 hfg hg2
  have ha : 0 ≤ ∫ x, (f x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ ∫ x, (g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  calc |∫ x, f x * g x ∂μ|
      = Real.sqrt ((∫ x, f x * g x ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ)) := Real.sqrt_le_sqrt hcs
    _ = l2Norm μ f * l2Norm μ g := Real.sqrt_mul ha _

lemma l2Norm_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    l2Norm μ (fun x => f x + g x) ≤ l2Norm μ f + l2Norm μ g := by
  have h12 : Integrable (fun x => (f x) ^ 2 + 2 * (f x * g x)) μ :=
    hf2.add (hfg.const_mul 2)
  have hsq : (l2Norm μ (fun x => f x + g x)) ^ 2 ≤ (l2Norm μ f + l2Norm μ g) ^ 2 := by
    rw [l2Norm_sq, add_sq, l2Norm_sq, l2Norm_sq]
    have hexp : (fun x => (f x + g x) ^ 2) = fun x => ((f x) ^ 2 + 2 * (f x * g x)) + (g x) ^ 2 := by
      funext x; ring
    rw [hexp, integral_add h12 hg2, integral_add hf2 (hfg.const_mul 2),
      integral_const_mul]
    have hcs := (le_abs_self _).trans (abs_integral_mul_le_l2Norm hf2 hfg hg2)
    linarith
  nlinarith [l2Norm_nonneg μ (fun x => f x + g x), l2Norm_nonneg μ f, l2Norm_nonneg μ g]

lemma l2Norm_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    l2Norm μ (fun x => f x - g x) ≤ l2Norm μ f + l2Norm μ g := by
  have hneg : l2Norm μ (fun x => -g x) = l2Norm μ g := by
    unfold l2Norm; simp_rw [neg_sq]
  have h := l2Norm_add_le (f := f) (g := fun x => -g x) hf2
    (by simpa [mul_neg] using hfg.neg) (by simpa [neg_sq] using hg2)
  rw [hneg] at h
  simpa [sub_eq_add_neg] using h

lemma l2Norm_const_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ) (f : α → ℝ) :
    l2Norm μ (fun x => c * f x) = |c| * l2Norm μ f := by
  unfold l2Norm
  have hpt : (fun x => (c * f x) ^ 2) = fun x => c ^ 2 * (f x) ^ 2 := funext fun x => mul_pow c (f x) 2
  rw [hpt, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma l2Norm_finsetSum_le {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) (f : κ → α → ℝ)
    (hcont : ∀ i ∈ s, Integrable (fun x => (f i x) ^ 2) μ)
    (hmul : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) μ) :
    l2Norm μ (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, l2Norm μ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [l2Norm]
  | insert a s ha ih =>
      have h1 : Integrable (fun x => (f a x) ^ 2) μ := hcont a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun x => (∑ i ∈ s, f i x) ^ 2) μ := by
        have hsq : (fun x => (∑ i ∈ s, f i x) ^ 2) =
            fun x => ∑ i ∈ s, ∑ j ∈ s, f i x * f j x := by
          funext x; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        rw [hsq]
        exact integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
          hmul i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      have h12 : Integrable (fun x => f a x * ∑ i ∈ s, f i x) μ := by
        have hm : (fun x => f a x * ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, f a x * f i x := by
          funext x; rw [Finset.mul_sum]
        rw [hm]
        exact integrable_finsetSum _ fun i hi =>
          hmul a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
      have hstep := l2Norm_add_le h1 h12 h2
      have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hrew, Finset.sum_insert ha]
      exact hstep.trans (add_le_add le_rfl
        (ih (fun i hi => hcont i (Finset.mem_insert_of_mem hi))
          (fun i hi j hj => hmul i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))))

lemma l2Norm_le_sup {N : ℕ} {ι : Type*} [Fintype ι] {μ : Measure (ι → SUN N)}
    [IsProbabilityMeasure μ] {f : (ι → SUN N) → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ U, |f U| ≤ B) : l2Norm μ f ≤ B := by
  have hf2 : Integrable (fun U => (f U) ^ 2) μ :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (hf.pow 2)
  have hsq : ∫ U, (f U) ^ 2 ∂μ ≤ B ^ 2 := by
    have h := integral_mono hf2 (integrable_const (B ^ 2)) fun U => by
      rw [← sq_abs (f U)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hle U) 2
    simpa [integral_const] using h
  calc l2Norm μ f
      = Real.sqrt (∫ U, (f U) ^ 2 ∂μ) := rfl
    _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = B := Real.sqrt_sq hB

end GenericProductCalculus

/-! ## 2. Formal Polynomial Calculus on `ι → SU(N)` & Exact Finite-Dim Inversion of `λ I - Δ` -/

section ProductPolynomials

/-- Ambient evaluation of `P : MvPolynomial (ι × MatCoord N) ℝ` on `BoxMatSpace ι N`. -/
def evalProdMvPolyAmb {N : ℕ} {ι : Type*} (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) : ℝ :=
  MvPolynomial.eval (fun p => SUNHaarPoincareTensor.matCoordVal (V p.1) p.2) P

@[simp] lemma evalProdMvPolyAmb_prodMatrixVal {N : ℕ} {ι : Type*}
    (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) (U : ι → SUN N) :
    evalProdMvPolyAmb P (prodMatrixVal U) = SUNHaarPoincareTensor.evalProdMvPoly P U := rfl

lemma contDiff_evalProdMvPolyAmb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : WithTop ℕ∞) (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) :
    ContDiff ℝ n (evalProdMvPolyAmb P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have h : evalProdMvPolyAmb (MvPolynomial.C c :
          MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) = fun _ => c := by
        funext V; simp [evalProdMvPolyAmb]
      rw [h]; exact contDiff_const
  | add P Q hP hQ =>
      have h : evalProdMvPolyAmb (P + Q) = fun V => evalProdMvPolyAmb P V + evalProdMvPolyAmb Q V := by
        funext V; simp [evalProdMvPolyAmb]
      rw [h]; exact hP.add hQ
  | mul_X P p hP =>
      have h : evalProdMvPolyAmb (P * MvPolynomial.X p) =
          fun V => evalProdMvPolyAmb P V * SUNHaarPoincareTensor.matCoordCLM N p.2 (V p.1) := by
        funext V; simp [evalProdMvPolyAmb]
      rw [h]
      exact hP.mul ((SUNHaarPoincareTensor.matCoordCLM N p.2).contDiff.comp (contDiff_apply ℝ _ p.1))

/-- Formal algebraic single-link Gell-Mann derivation on `MvPolynomial (ι × MatCoord N) ℝ`. -/
def prodPolyLeftDeriv {N : ℕ} {ι : Type*} [DecidableEq ι]
    (l : ι) (a : GellMannIndex N)
    (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) :
    MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ :=
  ∑ v : SUNHaarPoincareTensor.MatCoord N,
    MvPolynomial.pderiv (l, v) P *
      MvPolynomial.rename (fun w => (l, w)) (SUNHaarPoincareTensor.polyDerivCoeff N a v)

/-- Formal algebraic Casimir Laplacian on `MvPolynomial (ι × MatCoord N) ℝ`. -/
def prodPolyLaplacian {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) :
    MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ :=
  ∑ l : ι, ∑ a : GellMannIndex N, prodPolyLeftDeriv l a (prodPolyLeftDeriv l a P)

lemma totalDegree_prodPolyLeftDeriv_le {N : ℕ} {ι : Type*} [DecidableEq ι]
    (l : ι) (a : GellMannIndex N)
    (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) :
    (prodPolyLeftDeriv l a P).totalDegree ≤ P.totalDegree := by
  unfold prodPolyLeftDeriv
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ => ?_)
  exact SUNHaarPoincareTensor.totalDegree_pderiv_mul_le (l, v) P _
    ((MvPolynomial.totalDegree_rename_le _ _).trans
      (SUNHaarPoincareTensor.totalDegree_polyDerivCoeff_le_one N a v))

lemma totalDegree_prodPolyLaplacian_le {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) :
    (prodPolyLaplacian P).totalDegree ≤ P.totalDegree := by
  unfold prodPolyLaplacian
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
  exact (totalDegree_prodPolyLeftDeriv_le l a _).trans (totalDegree_prodPolyLeftDeriv_le l a P)

lemma evalProdMvPolyAmb_rename_single {N : ℕ} {ι : Type*} (l : ι)
    (q : MvPolynomial (SUNHaarPoincareTensor.MatCoord N) ℝ)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    evalProdMvPolyAmb (MvPolynomial.rename (fun w => (l, w)) q) V =
      SUNHaarPoincareTensor.evalMvPoly q (V l) := by
  unfold evalProdMvPolyAmb SUNHaarPoincareTensor.evalMvPoly
  rw [MvPolynomial.eval_rename]
  rfl

lemma evalProdMvPolyAmb_prodPolyLeftDeriv {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : ι) (a : GellMannIndex N)
    (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    evalProdMvPolyAmb (prodPolyLeftDeriv l a P) V =
      WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb P) V := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have h1 : prodPolyLeftDeriv l a (MvPolynomial.C c) = 0 := by
        unfold prodPolyLeftDeriv; simp
      have h2 : evalProdMvPolyAmb (MvPolynomial.C c :
          MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) = fun _ => c := by
        funext W; simp [evalProdMvPolyAmb]
      rw [h1, h2]
      simp [evalProdMvPolyAmb, WilsonHessianBakryEmery.boxLeftDerivAmb,
        WilsonHessianBakryEmery.boxLeftDerivMatAmb]
  | add P Q hP hQ =>
      have hadd_p : prodPolyLeftDeriv l a (P + Q) =
          prodPolyLeftDeriv l a P + prodPolyLeftDeriv l a Q := by
        unfold prodPolyLeftDeriv
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      have hadd_e : evalProdMvPolyAmb (P + Q) =
          fun W => evalProdMvPolyAmb P W + evalProdMvPolyAmb Q W := by
        funext W; simp [evalProdMvPolyAmb]
      rw [hadd_p, hadd_e]
      have hE : evalProdMvPolyAmb (prodPolyLeftDeriv l a P + prodPolyLeftDeriv l a Q) V =
          evalProdMvPolyAmb (prodPolyLeftDeriv l a P) V +
            evalProdMvPolyAmb (prodPolyLeftDeriv l a Q) V := by
        simp [evalProdMvPolyAmb]
      rw [hE, hP, hQ]
      exact (WilsonHessianBakryEmery.boxLeftDerivMatAmb_add l (gellMann N a)
        (contDiff_evalProdMvPolyAmb 1 P) (contDiff_evalProdMvPolyAmb 1 Q) V).symm
  | mul_X P p hP =>
      have hmul_p : prodPolyLeftDeriv l a (P * MvPolynomial.X p) =
          prodPolyLeftDeriv l a P * MvPolynomial.X p +
            (if p.1 = l then
              P * MvPolynomial.rename (fun w => (l, w)) (SUNHaarPoincareTensor.polyDerivCoeff N a p.2)
            else 0) := by
        unfold prodPolyLeftDeriv
        simp_rw [MvPolynomial.pderiv_mul, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
        · simp_rw [MvPolynomial.pderiv_X, Pi.single_apply]
          by_cases hp : p.1 = l
          · simp only [hp, ↓reduceIte]
            calc ∑ v : SUNHaarPoincareTensor.MatCoord N,
                  (P * (if p = (l, v) then (1 : MvPolynomial _ ℝ) else 0)) *
                    MvPolynomial.rename (fun w => (l, w)) (SUNHaarPoincareTensor.polyDerivCoeff N a v)
                = ∑ v : SUNHaarPoincareTensor.MatCoord N,
                    if v = p.2 then
                      P * MvPolynomial.rename (fun w => (l, w))
                        (SUNHaarPoincareTensor.polyDerivCoeff N a v)
                    else 0 := by
                    refine Finset.sum_congr rfl fun v _ => ?_
                    rcases p with ⟨k, w⟩
                    simp only at hp
                    subst hp
                    by_cases hv : v = w
                    · subst hv; simp
                    · simp [hv, Ne.symm hv]
              _ = P * MvPolynomial.rename (fun w => (l, w))
                    (SUNHaarPoincareTensor.polyDerivCoeff N a p.2) := by simp
          · simp only [hp, ↓reduceIte]
            refine Finset.sum_eq_zero fun v _ => ?_
            have hne : p ≠ (l, v) := fun h => hp (congrArg Prod.fst h)
            simp [hne]
      have hX_deriv : WilsonHessianBakryEmery.boxLeftDerivAmb l a
          (evalProdMvPolyAmb (MvPolynomial.X p)) V =
          if p.1 = l then
            evalProdMvPolyAmb (MvPolynomial.rename (fun w => (l, w))
              (SUNHaarPoincareTensor.polyDerivCoeff N a p.2)) V
          else 0 := by
        have hXfun : evalProdMvPolyAmb (MvPolynomial.X p) =
            ((SUNHaarPoincareTensor.matCoordCLM N p.2).comp (ContinuousLinearMap.proj p.1) :
              WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ) := by
          funext W; simp [evalProdMvPolyAmb]
        rw [hXfun]
        unfold WilsonHessianBakryEmery.boxLeftDerivAmb WilsonHessianBakryEmery.boxLeftDerivMatAmb
        rw [ContinuousLinearMap.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
        by_cases hp : p.1 = l
        · simp only [hp, ↓reduceIte, evalProdMvPolyAmb_rename_single]
          rw [SUNHaarPoincareTensor.evalMvPoly_polyDerivCoeff]
          have hX1 : SUNHaarPoincareTensor.evalMvPoly (MvPolynomial.X p.2) =
              (SUNHaarPoincareTensor.matCoordCLM N p.2 : (Fin N → Fin N → ℂ) → ℝ) := by
            funext M; simp [SUNHaarPoincareTensor.evalMvPoly]
          rw [hX1]
          unfold leftDerivSUN leftDerivMat
          rw [(SUNHaarPoincareTensor.matCoordCLM N p.2).fderiv]
          have hs : WilsonHessianBakryEmery.singleLinkLeftMulCLM l (gellMann N a) V l =
              leftMulCLM (gellMann N a) (V l) := by
            simp [WilsonHessianBakryEmery.singleLinkLeftMulCLM_apply]
          rw [hs]
        · simp only [hp, ↓reduceIte]
          have hs : WilsonHessianBakryEmery.singleLinkLeftMulCLM l (gellMann N a) V p.1 = 0 := by
            simp [WilsonHessianBakryEmery.singleLinkLeftMulCLM_apply, hp]
          rw [hs, map_zero]
      have hmul_e : evalProdMvPolyAmb (P * MvPolynomial.X p) =
          fun W => evalProdMvPolyAmb P W * evalProdMvPolyAmb (MvPolynomial.X p) W := by
        funext W; simp [evalProdMvPolyAmb]
      rw [hmul_p, hmul_e]
      change evalProdMvPolyAmb _ V =
        WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a)
          (fun W => evalProdMvPolyAmb P W * evalProdMvPolyAmb (MvPolynomial.X p) W) V
      rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_mul l (gellMann N a)
          (contDiff_evalProdMvPolyAmb 1 P) (contDiff_evalProdMvPolyAmb 1 (MvPolynomial.X p)) V]
      change evalProdMvPolyAmb _ V =
        WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb P) V *
          evalProdMvPolyAmb (MvPolynomial.X p) V +
        evalProdMvPolyAmb P V *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb (MvPolynomial.X p)) V
      rw [hX_deriv, ← hP]
      by_cases hp : p.1 = l <;> simp [hp, evalProdMvPolyAmb]

lemma evalProdMvPoly_prodPolyLeftDeriv {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : ι) (a : GellMannIndex N)
    (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) (U : ι → SUN N) :
    SUNHaarPoincareTensor.evalProdMvPoly (prodPolyLeftDeriv l a P) U =
      SUNHaarPoincareTensor.prodDeriv l a (SUNHaarPoincareTensor.evalProdMvPoly P) U := by
  rw [← evalProdMvPolyAmb_prodMatrixVal, evalProdMvPolyAmb_prodPolyLeftDeriv,
    prodDeriv_eq_amb l a (F := SUNHaarPoincareTensor.evalProdMvPoly P)
      (contDiff_evalProdMvPolyAmb 1 P) (fun _ => rfl) U]

lemma evalProdMvPoly_prodPolyLaplacian {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) (U : ι → SUN N) :
    SUNHaarPoincareTensor.evalProdMvPoly (prodPolyLaplacian P) U =
      prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly P) U := by
  unfold prodPolyLaplacian prodLaplacian
  simp only [SUNHaarPoincareTensor.evalProdMvPoly, map_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  change SUNHaarPoincareTensor.evalProdMvPoly (prodPolyLeftDeriv l a (prodPolyLeftDeriv l a P)) U = _
  rw [evalProdMvPoly_prodPolyLeftDeriv]
  congr 1
  funext W
  exact evalProdMvPoly_prodPolyLeftDeriv l a P W

/-! ### Finite-Dimensional Function Space `ProdPolyFunSpace` & Exact Inversion of `λ I - Δ` -/

/-- Evaluation of degree-`≤ d` product polynomials as functions on `ι → SU(N)`. -/
def evalProdPolyLin (N : ℕ) (ι : Type*) (d : ℕ) :
    SUNHaarPoincareTensor.ProdPolyDegLe N ι d →ₗ[ℝ] ((ι → SUN N) → ℝ) where
  toFun P U := SUNHaarPoincareTensor.evalProdMvPoly P.1 U
  map_add' P Q := by funext U; simp [SUNHaarPoincareTensor.evalProdMvPoly]
  map_smul' c P := by funext U; simp [SUNHaarPoincareTensor.evalProdMvPoly, smul_eq_mul]

/-- Finite-dimensional real subspace of `(ι → SU(N)) → ℝ` spanned by degree-`≤ d` polynomials. -/
abbrev ProdPolyFunSpace (N : ℕ) (ι : Type*) (d : ℕ) : Submodule ℝ ((ι → SUN N) → ℝ) :=
  LinearMap.range (evalProdPolyLin N ι d)

instance instModuleFinite_ProdPolyFunSpace (N : ℕ) (ι : Type*) [Fintype ι] (d : ℕ) :
    Module.Finite ℝ (ProdPolyFunSpace N ι d) :=
  LinearMap.finiteDimensional_range _

lemma prodPolyFunSpace_mem_of_totalDegree_le {N : ℕ} {ι : Type*} {d : ℕ}
    {P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ} (hdeg : P.totalDegree ≤ d) :
    SUNHaarPoincareTensor.evalProdMvPoly P ∈ ProdPolyFunSpace N ι d :=
  ⟨⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hdeg⟩, rfl⟩

lemma prodPolyFunSpace_prodDeriv_mem {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (l : ι) (a : GellMannIndex N) (f : ProdPolyFunSpace N ι d) :
    SUNHaarPoincareTensor.prodDeriv l a f.1 ∈ ProdPolyFunSpace N ι d := by
  rcases f.2 with ⟨P, hP⟩
  rw [← hP]
  have heq : SUNHaarPoincareTensor.prodDeriv l a (evalProdPolyLin N ι d P) =
      SUNHaarPoincareTensor.evalProdMvPoly (prodPolyLeftDeriv l a P.1) :=
    funext fun U => (evalProdMvPoly_prodPolyLeftDeriv l a P.1 U).symm
  rw [heq]
  exact prodPolyFunSpace_mem_of_totalDegree_le
    ((totalDegree_prodPolyLeftDeriv_le l a P.1).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp P.2))

lemma prodPolyFunSpace_prodLaplacian_mem {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (f : ProdPolyFunSpace N ι d) : prodLaplacian f.1 ∈ ProdPolyFunSpace N ι d := by
  rcases f.2 with ⟨P, hP⟩
  rw [← hP]
  have heq : prodLaplacian (evalProdPolyLin N ι d P) =
      SUNHaarPoincareTensor.evalProdMvPoly (prodPolyLaplacian P.1) :=
    funext fun U => (evalProdMvPoly_prodPolyLaplacian P.1 U).symm
  rw [heq]
  exact prodPolyFunSpace_mem_of_totalDegree_le
    ((totalDegree_prodPolyLaplacian_le P.1).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp P.2))

lemma prodLaplacian_add_of_poly {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (f g : ProdPolyFunSpace N ι d) (U : ι → SUN N) :
    prodLaplacian (fun W => f.1 W + g.1 W) U = prodLaplacian f.1 U + prodLaplacian g.1 U := by
  rcases f.2 with ⟨P, hP⟩
  rcases g.2 with ⟨Q, hQ⟩
  have hf : f.1 = SUNHaarPoincareTensor.evalProdMvPoly P.1 := hP.symm
  have hg : g.1 = SUNHaarPoincareTensor.evalProdMvPoly Q.1 := hQ.symm
  have hfg : (fun W => f.1 W + g.1 W) = SUNHaarPoincareTensor.evalProdMvPoly (P.1 + Q.1) := by
    funext W; rw [hf, hg]; simp [SUNHaarPoincareTensor.evalProdMvPoly]
  rw [hfg, hf, hg, ← evalProdMvPoly_prodPolyLaplacian, ← evalProdMvPoly_prodPolyLaplacian,
    ← evalProdMvPoly_prodPolyLaplacian]
  have hlin : prodPolyLaplacian (P.1 + Q.1) = prodPolyLaplacian P.1 + prodPolyLaplacian Q.1 := by
    have hD : ∀ (l : ι) (a : GellMannIndex N)
        (A B : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ),
        prodPolyLeftDeriv l a (A + B) = prodPolyLeftDeriv l a A + prodPolyLeftDeriv l a B := by
      intro l a A B
      unfold prodPolyLeftDeriv
      simp_rw [map_add, add_mul, Finset.sum_add_distrib]
    unfold prodPolyLaplacian
    simp_rw [hD, Finset.sum_add_distrib]
  rw [hlin]
  simp [SUNHaarPoincareTensor.evalProdMvPoly]

lemma prodLaplacian_smul_of_poly {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (c : ℝ) (f : ProdPolyFunSpace N ι d) (U : ι → SUN N) :
    prodLaplacian (fun W => c * f.1 W) U = c * prodLaplacian f.1 U := by
  rcases f.2 with ⟨P, hP⟩
  have hf : f.1 = SUNHaarPoincareTensor.evalProdMvPoly P.1 := hP.symm
  have hcf : (fun W => c * f.1 W) = SUNHaarPoincareTensor.evalProdMvPoly (c • P.1) := by
    funext W; rw [hf]; simp [SUNHaarPoincareTensor.evalProdMvPoly]
  rw [hcf, hf, ← evalProdMvPoly_prodPolyLaplacian, ← evalProdMvPoly_prodPolyLaplacian]
  have hlin : prodPolyLaplacian (c • P.1) = c • prodPolyLaplacian P.1 := by
    have hD : ∀ (l : ι) (a : GellMannIndex N)
        (A : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ),
        prodPolyLeftDeriv l a (c • A) = c • prodPolyLeftDeriv l a A := by
      intro l a A
      unfold prodPolyLeftDeriv
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C_mul,
        ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, smul_mul_assoc]
    unfold prodPolyLaplacian
    simp_rw [hD, Finset.smul_sum]
  rw [hlin]
  simp [SUNHaarPoincareTensor.evalProdMvPoly]

/-- The shifted Casimir operator `λ I - Δ` as a linear endomorphism of `ProdPolyFunSpace N ι d`. -/
def shiftedLapLin (N : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) (lam : ℝ) :
    ProdPolyFunSpace N ι d →ₗ[ℝ] ProdPolyFunSpace N ι d where
  toFun f := ⟨fun U => lam * f.1 U - prodLaplacian f.1 U,
    Submodule.sub_mem _ (Submodule.smul_mem _ lam f.2) (prodPolyFunSpace_prodLaplacian_mem f)⟩
  map_add' f g := by
    apply Subtype.ext; funext U
    change lam * (f.1 U + g.1 U) - prodLaplacian (fun W => f.1 W + g.1 W) U =
      (lam * f.1 U - prodLaplacian f.1 U) + (lam * g.1 U - prodLaplacian g.1 U)
    rw [prodLaplacian_add_of_poly]; ring
  map_smul' c f := by
    apply Subtype.ext; funext U
    change lam * (c * f.1 U) - prodLaplacian (fun W => c * f.1 W) U =
      c * (lam * f.1 U - prodLaplacian f.1 U)
    rw [prodLaplacian_smul_of_poly]; ring

/-- Haar integration by parts for `-Δ` on polynomials: `∫ f (-Δ f) dμ₀ = ∫ Γ(f) dμ₀ ≥ 0`. -/
lemma integral_haar_mul_neg_prodLaplacian_eq {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) :
    ∫ U : ι → SUN N,
      SUNHaarPoincareTensor.evalProdMvPoly P U *
        (-prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly P) U)
      ∂(prodHaarMeasure N ι) =
    ∫ U : ι → SUN N,
      SUNHaarPoincareTensor.prodGamma (SUNHaarPoincareTensor.evalProdMvPoly P) U
      ∂(prodHaarMeasure N ι) := by
  have hS0 : IsProdC1 N (fun _ : ι → SUN N => (0 : ℝ)) :=
    isProdC1_of_amb contDiff_const (fun _ => rfl)
  have hP_c1 : IsProdC1 N (SUNHaarPoincareTensor.evalProdMvPoly P) :=
    isProdC1_of_amb (contDiff_evalProdMvPolyAmb 1 P) (fun _ => rfl)
  have hibp := integral_gibbs_prodGammaBilin_eq hS0 hP_c1
    (H := SUNHaarPoincareTensor.evalProdMvPoly P)
    (contDiff_evalProdMvPolyAmb 2 P) (fun _ => rfl)
  have hμ : gibbsMeasure (fun _ : ι → SUN N => (0 : ℝ)) = prodHaarMeasure N ι := by
    unfold gibbsMeasure
    have hd : ∀ U : ι → SUN N, gibbsDensity (fun _ => (0 : ℝ)) U = 1 := by
      intro U
      unfold gibbsDensity gibbsPartitionFn gibbsWeight
      simp [integral_const]
    simp_rw [hd, ENNReal.ofReal_one]
    exact MeasureTheory.withDensity_one
  rw [hμ] at hibp
  have hL0 : ∀ U, prodLangevinOp (fun _ => (0 : ℝ)) (SUNHaarPoincareTensor.evalProdMvPoly P) U =
      prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly P) U := by
    intro U
    unfold prodLangevinOp prodGammaBilin
    have hD0 : ∀ (l : ι) (a : GellMannIndex N),
        SUNHaarPoincareTensor.prodDeriv l a (fun _ : ι → SUN N => (0 : ℝ)) U = 0 := fun l a => by
      unfold SUNHaarPoincareTensor.prodDeriv; simp
    simp [hD0]
  have hgam : ∀ U, prodGammaBilin (SUNHaarPoincareTensor.evalProdMvPoly P)
      (SUNHaarPoincareTensor.evalProdMvPoly P) U =
      SUNHaarPoincareTensor.prodGamma (SUNHaarPoincareTensor.evalProdMvPoly P) U := by
    intro U
    unfold prodGammaBilin SUNHaarPoincareTensor.prodGamma
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => (sq _).symm
  have h1 : ∫ U : ι → SUN N,
        prodGammaBilin (SUNHaarPoincareTensor.evalProdMvPoly P)
          (SUNHaarPoincareTensor.evalProdMvPoly P) U ∂(prodHaarMeasure N ι) =
      ∫ U : ι → SUN N,
        SUNHaarPoincareTensor.prodGamma (SUNHaarPoincareTensor.evalProdMvPoly P) U
        ∂(prodHaarMeasure N ι) :=
    integral_congr_ae (Eventually.of_forall hgam)
  have h2 : ∫ U : ι → SUN N,
        SUNHaarPoincareTensor.evalProdMvPoly P U *
          (-prodLangevinOp (fun _ => (0 : ℝ)) (SUNHaarPoincareTensor.evalProdMvPoly P) U)
        ∂(prodHaarMeasure N ι) =
      ∫ U : ι → SUN N,
        SUNHaarPoincareTensor.evalProdMvPoly P U *
          (-prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly P) U)
        ∂(prodHaarMeasure N ι) :=
    integral_congr_ae (Eventually.of_forall fun U => by dsimp only; rw [hL0 U])
  rw [← h2, ← hibp, h1]

/-- **Exact Finite-Dimensional Inversion of `λ I - Δ` on `ProdPolyDegLe N ι d`**:
    for every `λ > 0` and degree-`≤ d` polynomial `P`, there exists `Q` of degree `≤ d` solving
    `(λ - Δ) Q = P` everywhere on `ι → SU(N)` with `‖Q‖_{L²(μ₀)} ≤ λ⁻¹ ‖P‖_{L²(μ₀)}`. -/
theorem exists_poly_shifted_laplacian_inv {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (P : SUNHaarPoincareTensor.ProdPolyDegLe N ι d) {lam : ℝ} (hlam : 0 < lam) :
    ∃ Q : SUNHaarPoincareTensor.ProdPolyDegLe N ι d,
      (∀ U : ι → SUN N,
        lam * SUNHaarPoincareTensor.evalProdMvPoly Q.1 U -
          prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly Q.1) U =
        SUNHaarPoincareTensor.evalProdMvPoly P.1 U) ∧
      l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly Q.1) ≤
        lam⁻¹ * l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly P.1) := by
  have hcoerc : ∀ f : ProdPolyFunSpace N ι d,
      lam * ∫ U, (f.1 U) ^ 2 ∂(prodHaarMeasure N ι) ≤
        ∫ U, f.1 U * (shiftedLapLin N ι d lam f).1 U ∂(prodHaarMeasure N ι) := by
    intro f
    rcases f.2 with ⟨R, hR⟩
    have hf : f.1 = SUNHaarPoincareTensor.evalProdMvPoly R.1 := hR.symm
    have hcont : Continuous f.1 := by rw [hf]; exact SUNHaarPoincareTensor.continuous_evalProdMvPoly R.1
    have hlap_cont : Continuous (prodLaplacian f.1) := by
      rw [hf]
      have heq : prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly R.1) =
          SUNHaarPoincareTensor.evalProdMvPoly (prodPolyLaplacian R.1) :=
        funext fun U => (evalProdMvPoly_prodPolyLaplacian R.1 U).symm
      rw [heq]; exact SUNHaarPoincareTensor.continuous_evalProdMvPoly _
    have hpt : (fun U => f.1 U * (shiftedLapLin N ι d lam f).1 U) =
        fun U => lam * (f.1 U) ^ 2 + f.1 U * (-prodLaplacian f.1 U) := by
      funext U; change f.1 U * (lam * f.1 U - prodLaplacian f.1 U) = _; ring
    have hint1 : Integrable (fun U => lam * (f.1 U) ^ 2) (prodHaarMeasure N ι) :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod (continuous_const.mul (hcont.pow 2))
    have hint2 : Integrable (fun U => f.1 U * (-prodLaplacian f.1 U)) (prodHaarMeasure N ι) :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod (hcont.mul hlap_cont.neg)
    rw [hpt, integral_add hint1 hint2, integral_const_mul, hf, integral_haar_mul_neg_prodLaplacian_eq R.1]
    have hgam_nn : 0 ≤ ∫ U, SUNHaarPoincareTensor.prodGamma
        (SUNHaarPoincareTensor.evalProdMvPoly R.1) U ∂(prodHaarMeasure N ι) :=
      integral_nonneg fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hinj : Function.Injective (shiftedLapLin N ι d lam) := by
    rw [injective_iff_map_eq_zero]
    intro f hf0
    have hc := hcoerc f
    rw [hf0] at hc
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, mul_zero, integral_zero] at hc
    have hsq_nn : 0 ≤ ∫ U, (f.1 U) ^ 2 ∂(prodHaarMeasure N ι) := integral_nonneg fun _ => sq_nonneg _
    have hsq0 : ∫ U, (f.1 U) ^ 2 ∂(prodHaarMeasure N ι) = 0 := by nlinarith
    rcases f.2 with ⟨R, hR⟩
    have hf_cont : Continuous f.1 := by
      rw [← hR]; exact SUNHaarPoincareTensor.continuous_evalProdMvPoly R.1
    apply Subtype.ext; funext U
    exact eq_zero_of_integral_sq_eq_zero continuous_const (fun _ => zero_lt_one) hf_cont
      (by simpa only [one_mul] using hsq0) U
  have hsurj : Function.Surjective (shiftedLapLin N ι d lam) :=
    LinearMap.injective_iff_surjective.mp hinj
  let y : ProdPolyFunSpace N ι d := ⟨evalProdPolyLin N ι d P, ⟨P, rfl⟩⟩
  obtain ⟨x, hx⟩ := hsurj y
  rcases x.2 with ⟨Q, hQ⟩
  refine ⟨Q, fun U => ?_, ?_⟩
  · have hU := congrFun (congrArg Subtype.val hx) U
    simpa only [shiftedLapLin, LinearMap.coe_mk, AddHom.coe_mk, ← hQ, y, evalProdPolyLin] using hU
  · have hQ_cont : Continuous (SUNHaarPoincareTensor.evalProdMvPoly Q.1) :=
      SUNHaarPoincareTensor.continuous_evalProdMvPoly Q.1
    have hP_cont : Continuous (SUNHaarPoincareTensor.evalProdMvPoly P.1) :=
      SUNHaarPoincareTensor.continuous_evalProdMvPoly P.1
    have hc := hcoerc x
    have hxe : x.1 = SUNHaarPoincareTensor.evalProdMvPoly Q.1 := hQ.symm
    have hye : (shiftedLapLin N ι d lam x).1 = SUNHaarPoincareTensor.evalProdMvPoly P.1 := by
      rw [hx]; rfl
    rw [hxe, hye] at hc
    have hcs := (le_abs_self _).trans (abs_integral_mul_le_l2Norm (μ := prodHaarMeasure N ι)
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (hQ_cont.pow 2))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (hQ_cont.mul hP_cont))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (hP_cont.pow 2)))
    rw [← l2Norm_sq] at hc
    have hbound : lam * l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly Q.1) ≤
        l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly P.1) := by
      by_cases h0 : l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly Q.1) = 0
      · rw [h0, mul_zero]; exact l2Norm_nonneg _ _
      · have hpos : 0 < l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly Q.1) :=
          lt_of_le_of_ne (l2Norm_nonneg _ _) (Ne.symm h0)
        nlinarith
    calc l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly Q.1)
        = lam⁻¹ * (lam * l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly Q.1)) := by
          field_simp [hlam.ne']
      _ ≤ lam⁻¹ * l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly P.1) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hlam.le)

end ProductPolynomials

/-! ## 3. Ground-State Schrödinger–Neumann Polynomial Core Density (ALL Polynomial Potentials) -/

section PolynomialCoreDensity

/-- Stone–Weierstrass uniform approximation by coordinate polynomials on compact `ι → SU(N)`. -/
theorem exists_poly_uniform_approx {N : ℕ} {ι : Type*} [Fintype ι]
    {f : (ι → SUN N) → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ,
      ∀ U : ι → SUN N, |SUNHaarPoincareTensor.evalProdMvPoly P U - f U| < ε := by
  let A : Subalgebra ℝ C(ι → SUN N, ℝ) :=
    { carrier := { g | ∃ P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ,
        ∀ U, g U = SUNHaarPoincareTensor.evalProdMvPoly P U }
      mul_mem' := by
        rintro g₁ g₂ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩
        refine ⟨P₁ * P₂, fun U => ?_⟩
        simp [SUNHaarPoincareTensor.evalProdMvPoly, h₁ U, h₂ U]
      add_mem' := by
        rintro g₁ g₂ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩
        refine ⟨P₁ + P₂, fun U => ?_⟩
        simp [SUNHaarPoincareTensor.evalProdMvPoly, h₁ U, h₂ U]
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, fun U => by
        simp [SUNHaarPoincareTensor.evalProdMvPoly]⟩ }
  have hsep : A.SeparatesPoints := by
    intro U V hne
    have hlink : ∃ l : ι, U l ≠ V l := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨l, hl⟩ := hlink
    have hent : ∃ (i j : Fin N), (U l).1 i j ≠ (V l).1 i j := by
      by_contra hall
      push Not at hall
      apply hl
      apply Subtype.ext; ext i j; exact hall i j
    obtain ⟨i, j, hij⟩ := hent
    by_cases hre : ((U l).1 i j).re ≠ ((V l).1 i j).re
    · refine ⟨SUNHaarPoincareTensor.evalProdMvPoly (MvPolynomial.X (l, (i, j, false))),
        ⟨⟨_, SUNHaarPoincareTensor.continuous_evalProdMvPoly _⟩,
          ⟨MvPolynomial.X (l, (i, j, false)), fun _ => rfl⟩, rfl⟩, ?_⟩
      simpa [SUNHaarPoincareTensor.evalProdMvPoly, SUNHaarPoincareTensor.matCoordVal] using hre
    · push Not at hre
      have him : ((U l).1 i j).im ≠ ((V l).1 i j).im := fun h => hij (Complex.ext hre h)
      refine ⟨SUNHaarPoincareTensor.evalProdMvPoly (MvPolynomial.X (l, (i, j, true))),
        ⟨⟨_, SUNHaarPoincareTensor.continuous_evalProdMvPoly _⟩,
          ⟨MvPolynomial.X (l, (i, j, true)), fun _ => rfl⟩, rfl⟩, ?_⟩
      simpa [SUNHaarPoincareTensor.evalProdMvPoly, SUNHaarPoincareTensor.matCoordVal] using him
  obtain ⟨⟨g, ⟨P, hP⟩⟩, hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep f hf ε hε
  refine ⟨P, fun U => ?_⟩
  have hU := hnear U
  rw [Real.norm_eq_abs] at hU
  simpa only [hP U] using hU

/-- Formal polynomial Schrödinger potential `V_S = (1/4) Γ(S, S) - (1/2) Δ S`. -/
def schrodingerPotPoly {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_poly : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) :
    MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ :=
  (1 / 4 : ℝ) • (∑ l : ι, ∑ a : GellMannIndex N, (prodPolyLeftDeriv l a S_poly) ^ 2) -
    (1 / 2 : ℝ) • prodPolyLaplacian S_poly

/-- Chain rule for `boxLeftDerivMatAmb` composed with a `C¹` scalar function `φ : ℝ → ℝ`. -/
lemma boxLeftDerivMatAmb_comp_real {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ)
    {φ φ' : ℝ → ℝ} {h : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hh : ContDiff ℝ 1 h) (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    WilsonHessianBakryEmery.boxLeftDerivMatAmb l X (fun W => φ (h W)) V =
      φ' (h V) * WilsonHessianBakryEmery.boxLeftDerivMatAmb l X h V := by
  unfold WilsonHessianBakryEmery.boxLeftDerivMatAmb
  have hcomp : HasFDerivAt (fun W => φ (h W))
      ((ContinuousLinearMap.toSpanSingleton ℝ (φ' (h V))).comp (fderiv ℝ h V)) V :=
    (hφ (h V)).hasFDerivAt.comp V (hh.differentiable one_ne_zero V).hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_comm]

/-- Second-order chain + product rule for `D_{l,a}(φ(h) * w)` and `L_S(φ(h) * w)`. -/
lemma langevinAmb_comp_mul {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_amb h_amb w_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (_hS : ContDiff ℝ 1 S_amb) (hh : ContDiff ℝ 2 h_amb) (hw : ContDiff ℝ 2 w_amb)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ1 : ∀ x, HasDerivAt φ (φ' x) x) (hφ2 : ∀ x, HasDerivAt φ' (φ'' x) x)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    WilsonHessianBakryEmery.langevinAmb S_amb (fun W => φ (h_amb W) * w_amb W) V =
      φ (h_amb V) * WilsonHessianBakryEmery.langevinAmb S_amb w_amb V +
      φ' (h_amb V) * (WilsonHessianBakryEmery.langevinAmb S_amb h_amb V * w_amb V +
        2 * WilsonHessianBakryEmery.boxGammaBilinAmb h_amb w_amb V) +
      φ'' (h_amb V) * (WilsonHessianBakryEmery.boxGammaAmb h_amb V * w_amb V) := by
  have hh1 : ContDiff ℝ 1 h_amb := hh.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w_amb := hw.of_le (by norm_num)
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ'_c1 : ContDiff ℝ 1 φ' := by
    have heq : φ' = deriv φ := funext fun x => (hφ1 x).deriv.symm
    rw [heq]
    exact (contDiff_succ_iff_deriv.mp hφ).2.2
  have hφh1 : ContDiff ℝ 1 (fun W => φ (h_amb W)) := hφ_c1.comp hh1
  have hφ'h1 : ContDiff ℝ 1 (fun W => φ' (h_amb W)) := hφ'_c1.comp hh1
  have h1 : ∀ (l : ι) (a : GellMannIndex N) (W : WilsonHessianBakryEmery.BoxMatSpace ι N),
      WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun Z => φ (h_amb Z) * w_amb Z) W =
        φ' (h_amb W) * WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb W * w_amb W +
        φ (h_amb W) * WilsonHessianBakryEmery.boxLeftDerivAmb l a w_amb W := by
    intro l a W
    change WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a)
      (fun Z => φ (h_amb Z) * w_amb Z) W = _
    rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_mul l (gellMann N a) hφh1 hw1 W,
      boxLeftDerivMatAmb_comp_real l (gellMann N a) hh1 hφ1 W]
    rfl
  have h2 : ∀ (l : ι) (a : GellMannIndex N),
      WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun Z => φ (h_amb Z) * w_amb Z)) V =
      φ'' (h_amb V) * (WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb V) ^ 2 * w_amb V +
      φ' (h_amb V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb) V * w_amb V +
      2 * φ' (h_amb V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb V *
        WilsonHessianBakryEmery.boxLeftDerivAmb l a w_amb V +
      φ (h_amb V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb l a w_amb) V := by
    intro l a
    have hDh1 : ContDiff ℝ 1 (WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb) :=
      WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hh (by norm_num)
    have hDw1 : ContDiff ℝ 1 (WilsonHessianBakryEmery.boxLeftDerivAmb l a w_amb) :=
      WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hw (by norm_num)
    have hfun : WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun Z => φ (h_amb Z) * w_amb Z) =
        fun Z => (φ' (h_amb Z) * WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb Z) * w_amb Z +
          φ (h_amb Z) * WilsonHessianBakryEmery.boxLeftDerivAmb l a w_amb Z :=
      funext fun Z => h1 l a Z
    rw [hfun]
    change WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a) _ V = _
    rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_add l (gellMann N a)
          ((hφ'h1.mul hDh1).mul hw1) (hφh1.mul hDw1) V,
      WilsonHessianBakryEmery.boxLeftDerivMatAmb_mul l (gellMann N a) (hφ'h1.mul hDh1) hw1 V,
      WilsonHessianBakryEmery.boxLeftDerivMatAmb_mul l (gellMann N a) hφ'h1 hDh1 V,
      WilsonHessianBakryEmery.boxLeftDerivMatAmb_mul l (gellMann N a) hφh1 hDw1 V,
      boxLeftDerivMatAmb_comp_real l (gellMann N a) hh1 hφ2 V,
      boxLeftDerivMatAmb_comp_real l (gellMann N a) hh1 hφ1 V]
    change (φ'' (h_amb V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb V *
        WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb V +
        φ' (h_amb V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb) V) * w_amb V +
      φ' (h_amb V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb V *
        WilsonHessianBakryEmery.boxLeftDerivAmb l a w_amb V +
      (φ' (h_amb V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a h_amb V *
        WilsonHessianBakryEmery.boxLeftDerivAmb l a w_amb V +
        φ (h_amb V) * WilsonHessianBakryEmery.boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.boxLeftDerivAmb l a w_amb) V) = _
    ring
  unfold WilsonHessianBakryEmery.langevinAmb WilsonHessianBakryEmery.boxLaplacianAmb
    WilsonHessianBakryEmery.boxSingleLinkLapAmb WilsonHessianBakryEmery.boxGammaAmb
    WilsonHessianBakryEmery.boxGammaBilinAmb
  simp_rw [h2, h1]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring

/-- **Exact Ground-State Schrödinger Conjugation**:
    `(-L_S)(e^{S/2} g) = e^{S/2} (-Δ g + V_S g)` identically on `ι → SU(N)`. -/
theorem schrodinger_conj_langevin {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_poly : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ)
    {g_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ} (hg : ContDiff ℝ 2 g_amb)
    (U : ι → SUN N) :
    -WilsonHessianBakryEmery.langevinAmb (evalProdMvPolyAmb S_poly)
        (fun W => Real.exp (evalProdMvPolyAmb S_poly W / 2) * g_amb W) (prodMatrixVal U) =
      Real.exp (SUNHaarPoincareTensor.evalProdMvPoly S_poly U / 2) *
        (-WilsonHessianBakryEmery.boxLaplacianAmb g_amb (prodMatrixVal U) +
          SUNHaarPoincareTensor.evalProdMvPoly (schrodingerPotPoly S_poly) U *
            g_amb (prodMatrixVal U)) := by
  let S_amb := evalProdMvPolyAmb S_poly
  have hS2 : ContDiff ℝ 2 S_amb := contDiff_evalProdMvPolyAmb 2 S_poly
  have hhalf2 : ContDiff ℝ 2 (fun W => S_amb W / 2) := hS2.div_const 2
  have hL := langevinAmb_comp_mul (S_amb := S_amb) (h_amb := fun W => S_amb W / 2) (w_amb := g_amb)
    (hS2.of_le (by norm_num)) hhalf2 hg Real.contDiff_exp Real.hasDerivAt_exp Real.hasDerivAt_exp
    (prodMatrixVal U)
  have hDhalf : ∀ (l : ι) (a : GellMannIndex N) (W : WilsonHessianBakryEmery.BoxMatSpace ι N),
      WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun Z => S_amb Z / 2) W =
        (1 / 2 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb W := by
    intro l a W
    have heq : (fun Z => S_amb Z / 2) = fun Z => (1 / 2 : ℝ) * S_amb Z := funext fun Z => by ring
    rw [heq]
    exact WilsonHessianBakryEmery.boxLeftDerivMatAmb_const_mul l (gellMann N a) (1 / 2)
      (hS2.of_le (by norm_num)) W
  have hD2half : ∀ (l : ι) (a : GellMannIndex N),
      WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun Z => S_amb Z / 2)) (prodMatrixVal U) =
      (1 / 2 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb) (prodMatrixVal U) := by
    intro l a
    have heq : WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun Z => S_amb Z / 2) =
        fun Z => (1 / 2 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb Z :=
      funext fun Z => hDhalf l a Z
    rw [heq]
    exact WilsonHessianBakryEmery.boxLeftDerivMatAmb_const_mul l (gellMann N a) (1 / 2)
      (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hS2 (by norm_num)) (prodMatrixVal U)
  have hLapHalf : WilsonHessianBakryEmery.boxLaplacianAmb (fun Z => S_amb Z / 2) (prodMatrixVal U) =
      (1 / 2 : ℝ) * WilsonHessianBakryEmery.boxLaplacianAmb S_amb (prodMatrixVal U) := by
    unfold WilsonHessianBakryEmery.boxLaplacianAmb WilsonHessianBakryEmery.boxSingleLinkLapAmb
    simp_rw [hD2half, ← Finset.mul_sum]
  have hGamSHalf : WilsonHessianBakryEmery.boxGammaBilinAmb S_amb (fun Z => S_amb Z / 2)
      (prodMatrixVal U) = (1 / 2 : ℝ) * WilsonHessianBakryEmery.boxGammaAmb S_amb (prodMatrixVal U) := by
    unfold WilsonHessianBakryEmery.boxGammaAmb WilsonHessianBakryEmery.boxGammaBilinAmb
    simp_rw [hDhalf]
    have hmul : ∀ (l : ι) (a : GellMannIndex N),
        WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb (prodMatrixVal U) *
          ((1 / 2 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb (prodMatrixVal U)) =
        (1 / 2 : ℝ) * (WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb (prodMatrixVal U) *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb (prodMatrixVal U)) := fun _ _ => by ring
    simp_rw [hmul, ← Finset.mul_sum]
  have hGamHalfG : WilsonHessianBakryEmery.boxGammaBilinAmb (fun Z => S_amb Z / 2) g_amb
      (prodMatrixVal U) =
      (1 / 2 : ℝ) * WilsonHessianBakryEmery.boxGammaBilinAmb S_amb g_amb (prodMatrixVal U) := by
    unfold WilsonHessianBakryEmery.boxGammaBilinAmb
    simp_rw [hDhalf, mul_assoc, ← Finset.mul_sum]
  have hGamHalfSq : WilsonHessianBakryEmery.boxGammaAmb (fun Z => S_amb Z / 2) (prodMatrixVal U) =
      (1 / 4 : ℝ) * WilsonHessianBakryEmery.boxGammaAmb S_amb (prodMatrixVal U) := by
    unfold WilsonHessianBakryEmery.boxGammaAmb WilsonHessianBakryEmery.boxGammaBilinAmb
    simp_rw [hDhalf]
    have hmul : ∀ (l : ι) (a : GellMannIndex N),
        (1 / 2 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb (prodMatrixVal U) *
          ((1 / 2 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb (prodMatrixVal U)) =
        (1 / 4 : ℝ) * (WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb (prodMatrixVal U) *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a S_amb (prodMatrixVal U)) := fun _ _ => by ring
    simp_rw [hmul, ← Finset.mul_sum]
  have hV_eq : SUNHaarPoincareTensor.evalProdMvPoly (schrodingerPotPoly S_poly) U =
      (1 / 4 : ℝ) * WilsonHessianBakryEmery.boxGammaAmb S_amb (prodMatrixVal U) -
        (1 / 2 : ℝ) * WilsonHessianBakryEmery.boxLaplacianAmb S_amb (prodMatrixVal U) := by
    unfold schrodingerPotPoly
    simp only [SUNHaarPoincareTensor.evalProdMvPoly, Algebra.smul_def, map_sub, map_mul,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, map_sum, map_pow]
    congr 1
    · congr 1
      unfold WilsonHessianBakryEmery.boxGammaAmb WilsonHessianBakryEmery.boxGammaBilinAmb
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
      change (evalProdMvPolyAmb (prodPolyLeftDeriv l a S_poly) (prodMatrixVal U)) ^ 2 = _
      rw [evalProdMvPolyAmb_prodPolyLeftDeriv, sq]
    · congr 1
      change SUNHaarPoincareTensor.evalProdMvPoly (prodPolyLaplacian S_poly) U = _
      rw [evalProdMvPoly_prodPolyLaplacian,
        prodLaplacian_eq_amb (F := SUNHaarPoincareTensor.evalProdMvPoly S_poly) hS2 (fun _ => rfl)]
  rw [hV_eq, hL]
  unfold WilsonHessianBakryEmery.langevinAmb
  rw [hLapHalf, hGamSHalf, hGamHalfG, hGamHalfSq]
  change -(Real.exp (S_amb (prodMatrixVal U) / 2) * _ + _ + _) =
    Real.exp (S_amb (prodMatrixVal U) / 2) * _
  ring

/-- `K`-th Taylor remainder of `Real.exp`: `exp(x) - ∑_{j < K} x^j / j!`. -/
def expTaylorRem (K : ℕ) (x : ℝ) : ℝ :=
  Real.exp x - ∑ j ∈ Finset.range K, x ^ j / (j.factorial : ℝ)

lemma contDiff_expTaylorRem (K : ℕ) (n : WithTop ℕ∞) : ContDiff ℝ n (expTaylorRem K) := by
  unfold expTaylorRem
  exact Real.contDiff_exp.sub (ContDiff.sum fun j _ => (contDiff_id.pow j).div_const _)

lemma hasDerivAt_expTaylorRem_succ (K : ℕ) (x : ℝ) :
    HasDerivAt (expTaylorRem (K + 1)) (expTaylorRem K x) x := by
  unfold expTaylorRem
  have hsum : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (K + 1), y ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range K, x ^ j / (j.factorial : ℝ)) x := by
    have hsplit : (fun y : ℝ => ∑ j ∈ Finset.range (K + 1), y ^ j / (j.factorial : ℝ)) =
        fun y => (∑ j ∈ Finset.range K, y ^ (j + 1) / ((j + 1).factorial : ℝ)) + 1 := by
      funext y; rw [Finset.sum_range_succ']; simp
    rw [hsplit]
    have h1 : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range K, y ^ (j + 1) / ((j + 1).factorial : ℝ))
        (∑ j ∈ Finset.range K, x ^ j / (j.factorial : ℝ)) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hd := (hasDerivAt_pow (j + 1) x).div_const ((j + 1).factorial : ℝ)
      have hcoef : ((j + 1 : ℕ) : ℝ) * x ^ j / ((j + 1).factorial : ℝ) =
          x ^ j / (j.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      simpa only [Nat.add_sub_cancel, hcoef] using hd
    exact h1.add_const (1 : ℝ)
  exact (Real.hasDerivAt_exp x).sub hsum

/-- Uniform bound on `|expTaylorRem K x|` for arbitrary radius `B ≥ 0` via `Complex.exp_bound'`. -/
lemma abs_expTaylorRem_le {K : ℕ} {x B : ℝ} (_hB : 0 ≤ B) (hx : |x| ≤ B)
    (hK : B / (K.succ : ℝ) ≤ 1 / 2) :
    |expTaylorRem K x| ≤ B ^ K / (K.factorial : ℝ) * 2 := by
  have hx' : ‖(x : ℂ)‖ / (K.succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right hx (by positivity)).trans hK
  have hcb := Complex.exp_bound' (x := (x : ℂ)) (n := K) hx'
  have hlhs : ‖Complex.exp (x : ℂ) - ∑ m ∈ Finset.range K, (x : ℂ) ^ m / (m.factorial : ℂ)‖ =
      |expTaylorRem K x| := by
    have hsum : (∑ m ∈ Finset.range K, (x : ℂ) ^ m / (m.factorial : ℂ)) =
        ((∑ m ∈ Finset.range K, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [← Complex.ofReal_exp, hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rfl
  rw [hlhs, Complex.norm_real, Real.norm_eq_abs] at hcb
  refine hcb.trans ?_
  have hpow : |x| ^ K ≤ B ^ K := pow_le_pow_left₀ (abs_nonneg _) hx K
  gcongr

set_option maxHeartbeats 800000 in
/-- **Step 3 of Theorem 3.4**: Density of `Range((λ₀ - L_S)|_𝒫)` in continuous observables at
    `λ₀ = M_V + 1`. -/
theorem exists_poly_shifted_langevin_approx {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_poly : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) :
    ∃ lam0 : ℝ, 0 < lam0 ∧
      ∀ (h : (ι → SUN N) → ℝ), Continuous h → ∀ (ε : ℝ), 0 < ε →
        ∃ P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ,
          l2Norm (gibbsMeasure (SUNHaarPoincareTensor.evalProdMvPoly S_poly))
            (fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly P U -
              prodLangevinOp (SUNHaarPoincareTensor.evalProdMvPoly S_poly)
                (SUNHaarPoincareTensor.evalProdMvPoly P) U - h U) < ε := by
  let S := SUNHaarPoincareTensor.evalProdMvPoly S_poly
  let S_amb := evalProdMvPolyAmb S_poly
  let V_poly := schrodingerPotPoly S_poly
  let V_S := SUNHaarPoincareTensor.evalProdMvPoly V_poly
  have hS_cont : Continuous S := SUNHaarPoincareTensor.continuous_evalProdMvPoly S_poly
  have hS2 : ContDiff ℝ 2 S_amb := contDiff_evalProdMvPolyAmb 2 S_poly
  have hV_cont : Continuous V_S := SUNHaarPoincareTensor.continuous_evalProdMvPoly V_poly
  haveI : IsProbabilityMeasure (gibbsMeasure S) := gibbsMeasure_isProbability hS_cont
  have hZpos : 0 < gibbsPartitionFn S := gibbsPartitionFn_pos hS_cont
  -- Bound `|V_S(U)| ≤ M_V` on compact `ι → SU(N)`
  obtain ⟨M_raw, hM_raw⟩ := isCompact_univ.exists_bound_of_continuousOn hV_cont.continuousOn
  let M_V : ℝ := max M_raw 0
  have hMV_nn : 0 ≤ M_V := le_max_right _ _
  have hV_bdd : ∀ U, |V_S U| ≤ M_V := fun U =>
    ((Real.norm_eq_abs _).symm.trans_le (hM_raw U (Set.mem_univ U))).trans (le_max_left _ _)
  let lam0 : ℝ := M_V + 1
  have hlam0_pos : 0 < lam0 := by linarith
  refine ⟨lam0, hlam0_pos, fun h hh ε hε => ?_⟩
  -- Substep 3a: Stone–Weierstrass approximation of `e^{-S/2} * h`
  have htarget_cont : Continuous (fun U => Real.exp (-(S U / 2)) * h U) :=
    (Real.continuous_exp.comp (hS_cont.div_const 2).neg).mul hh
  have hδ1_pos : 0 < (ε / 3) * Real.sqrt (gibbsPartitionFn S) := by positivity
  obtain ⟨g_poly, hg_near⟩ := exists_poly_uniform_approx htarget_cont hδ1_pos
  have hstep1 : l2Norm (gibbsMeasure S)
      (fun U => Real.exp (S U / 2) * SUNHaarPoincareTensor.evalProdMvPoly g_poly U - h U) < ε / 3 := by
    have hsq_eq : ∫ U, (Real.exp (S U / 2) * SUNHaarPoincareTensor.evalProdMvPoly g_poly U - h U) ^ 2
        ∂(gibbsMeasure S) =
        (gibbsPartitionFn S)⁻¹ * ∫ U,
          (SUNHaarPoincareTensor.evalProdMvPoly g_poly U - Real.exp (-(S U / 2)) * h U) ^ 2
          ∂(prodHaarMeasure N ι) := by
      rw [integral_gibbsMeasure_eq hS_cont]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      have hexp : gibbsWeight S U = Real.exp (-(S U / 2)) ^ 2 := by
        unfold gibbsWeight; rw [sq, ← Real.exp_add]; congr 1; ring
      have hcancel : Real.exp (-(S U / 2)) * Real.exp (S U / 2) = 1 := by
        rw [← Real.exp_add]; simp
      rw [hexp, ← mul_pow]
      congr 1
      calc Real.exp (-(S U / 2)) * (Real.exp (S U / 2) *
              SUNHaarPoincareTensor.evalProdMvPoly g_poly U - h U)
          = (Real.exp (-(S U / 2)) * Real.exp (S U / 2)) *
              SUNHaarPoincareTensor.evalProdMvPoly g_poly U - Real.exp (-(S U / 2)) * h U := by ring
        _ = SUNHaarPoincareTensor.evalProdMvPoly g_poly U - Real.exp (-(S U / 2)) * h U := by
            rw [hcancel, one_mul]
    have hpt_lt : ∀ U, (SUNHaarPoincareTensor.evalProdMvPoly g_poly U -
        Real.exp (-(S U / 2)) * h U) ^ 2 < ((ε / 3) * Real.sqrt (gibbsPartitionFn S)) ^ 2 := by
      intro U
      rw [← sq_abs]
      exact pow_lt_pow_left₀ (hg_near U) (abs_nonneg _) (by norm_num)
    have hcomp_cont : Continuous (fun U =>
        (SUNHaarPoincareTensor.evalProdMvPoly g_poly U - Real.exp (-(S U / 2)) * h U) ^ 2) :=
      ((SUNHaarPoincareTensor.continuous_evalProdMvPoly g_poly).sub htarget_cont).pow 2
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨fun _ => 1, Set.mem_univ _⟩
      hcomp_cont.continuousOn
    have hint_le : ∫ U, (SUNHaarPoincareTensor.evalProdMvPoly g_poly U -
        Real.exp (-(S U / 2)) * h U) ^ 2 ∂(prodHaarMeasure N ι) <
        ((ε / 3) * Real.sqrt (gibbsPartitionFn S)) ^ 2 := by
      have hle : ∫ U, (SUNHaarPoincareTensor.evalProdMvPoly g_poly U -
          Real.exp (-(S U / 2)) * h U) ^ 2 ∂(prodHaarMeasure N ι) ≤
          (SUNHaarPoincareTensor.evalProdMvPoly g_poly U₀ -
            Real.exp (-(S U₀ / 2)) * h U₀) ^ 2 := by
        have h := integral_mono (μ := prodHaarMeasure N ι)
          (SUNHaarPoincareTensor.integrable_of_continuous_prod hcomp_cont)
          (integrable_const _) fun U => hmax (Set.mem_univ U)
        simpa [integral_const] using h
      exact hle.trans_lt (hpt_lt U₀)
    have hlt_sq : (l2Norm (gibbsMeasure S) (fun U => Real.exp (S U / 2) *
        SUNHaarPoincareTensor.evalProdMvPoly g_poly U - h U)) ^ 2 < (ε / 3) ^ 2 := by
      rw [l2Norm_sq, hsq_eq]
      calc (gibbsPartitionFn S)⁻¹ * ∫ U, (SUNHaarPoincareTensor.evalProdMvPoly g_poly U -
              Real.exp (-(S U / 2)) * h U) ^ 2 ∂(prodHaarMeasure N ι)
          < (gibbsPartitionFn S)⁻¹ * (((ε / 3) * Real.sqrt (gibbsPartitionFn S)) ^ 2) :=
            mul_lt_mul_of_pos_left hint_le (inv_pos.mpr hZpos)
        _ = (ε / 3) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hZpos.le]
            field_simp [hZpos.ne']
    nlinarith [l2Norm_nonneg (gibbsMeasure S)
      (fun U => Real.exp (S U / 2) * SUNHaarPoincareTensor.evalProdMvPoly g_poly U - h U)]
  -- Substep 3b: Finite telescoping Neumann series in `MvPolynomial`
  let q : ℝ := M_V / lam0
  have hq_nn : 0 ≤ q := div_nonneg hMV_nn hlam0_pos.le
  have hq_lt : q < 1 := (div_lt_one hlam0_pos).mpr (by dsimp [lam0]; linarith)
  have hneumann : ∀ m : ℕ, ∃ (w_m r_m : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ),
      (∀ U, lam0 * SUNHaarPoincareTensor.evalProdMvPoly w_m U -
          prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly w_m) U +
          V_S U * SUNHaarPoincareTensor.evalProdMvPoly w_m U =
        SUNHaarPoincareTensor.evalProdMvPoly g_poly U -
          SUNHaarPoincareTensor.evalProdMvPoly r_m U) ∧
      l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly r_m) ≤
        q ^ m * l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly g_poly) := by
    intro m
    induction m with
    | zero =>
        refine ⟨0, g_poly, fun U => ?_, by simp⟩
        have hlap0 : prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly
            (0 : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ)) U = 0 := by
          rw [← evalProdMvPoly_prodPolyLaplacian]
          have h0 : prodPolyLaplacian (0 : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) = 0 := by
            unfold prodPolyLaplacian prodPolyLeftDeriv; simp
          rw [h0]; simp [SUNHaarPoincareTensor.evalProdMvPoly]
        simp [hlap0, SUNHaarPoincareTensor.evalProdMvPoly]
    | succ m ih =>
        obtain ⟨w_m, r_m, heq_m, hnorm_m⟩ := ih
        let d_r := r_m.totalDegree
        obtain ⟨q_m, hq_eq, hq_norm⟩ := exists_poly_shifted_laplacian_inv d_r
          ⟨r_m, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl⟩ hlam0_pos
        refine ⟨w_m + q_m.1, -(V_poly * q_m.1), fun U => ?_, ?_⟩
        · have hlap_add : prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly (w_m + q_m.1)) U =
              prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly w_m) U +
                prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly q_m.1) U := by
            let dmax := max w_m.totalDegree q_m.1.totalDegree
            have hw_mem : SUNHaarPoincareTensor.evalProdMvPoly w_m ∈ ProdPolyFunSpace N ι dmax :=
              prodPolyFunSpace_mem_of_totalDegree_le (le_max_left _ _)
            have hq_mem : SUNHaarPoincareTensor.evalProdMvPoly q_m.1 ∈ ProdPolyFunSpace N ι dmax :=
              prodPolyFunSpace_mem_of_totalDegree_le (le_max_right _ _)
            have hsum_eq : SUNHaarPoincareTensor.evalProdMvPoly (w_m + q_m.1) =
                fun W => SUNHaarPoincareTensor.evalProdMvPoly w_m W +
                  SUNHaarPoincareTensor.evalProdMvPoly q_m.1 W := by
              funext W; simp [SUNHaarPoincareTensor.evalProdMvPoly]
            rw [hsum_eq]
            exact prodLaplacian_add_of_poly ⟨_, hw_mem⟩ ⟨_, hq_mem⟩ U
          have hev_add : SUNHaarPoincareTensor.evalProdMvPoly (w_m + q_m.1) U =
              SUNHaarPoincareTensor.evalProdMvPoly w_m U +
                SUNHaarPoincareTensor.evalProdMvPoly q_m.1 U := by
            simp [SUNHaarPoincareTensor.evalProdMvPoly]
          have hev_r : SUNHaarPoincareTensor.evalProdMvPoly (-(V_poly * q_m.1)) U =
              -(V_S U * SUNHaarPoincareTensor.evalProdMvPoly q_m.1 U) := by
            simp [SUNHaarPoincareTensor.evalProdMvPoly, V_S]
          rw [hev_add, hlap_add, hev_r]
          linarith [heq_m U, hq_eq U]
        · have hr_sq : ∫ U, (SUNHaarPoincareTensor.evalProdMvPoly (-(V_poly * q_m.1)) U) ^ 2
              ∂(prodHaarMeasure N ι) ≤
              M_V ^ 2 * ∫ U, (SUNHaarPoincareTensor.evalProdMvPoly q_m.1 U) ^ 2
                ∂(prodHaarMeasure N ι) := by
            rw [← integral_const_mul]
            refine integral_mono
              (SUNHaarPoincareTensor.integrable_of_continuous_prod
                ((SUNHaarPoincareTensor.continuous_evalProdMvPoly _).pow 2))
              (SUNHaarPoincareTensor.integrable_of_continuous_prod
                (continuous_const.mul ((SUNHaarPoincareTensor.continuous_evalProdMvPoly _).pow 2)))
              fun U => ?_
            have hpt : SUNHaarPoincareTensor.evalProdMvPoly (-(V_poly * q_m.1)) U =
                -(V_S U * SUNHaarPoincareTensor.evalProdMvPoly q_m.1 U) := by
              simp [SUNHaarPoincareTensor.evalProdMvPoly, V_S]
            rw [hpt, neg_sq, mul_pow]
            have hV2 : (V_S U) ^ 2 ≤ M_V ^ 2 := by
              rw [← sq_abs (V_S U)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hV_bdd U) 2
            exact mul_le_mul_of_nonneg_right hV2 (sq_nonneg _)
          have hnorm_step : l2Norm (prodHaarMeasure N ι)
              (SUNHaarPoincareTensor.evalProdMvPoly (-(V_poly * q_m.1))) ≤
              M_V * l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly q_m.1) := by
            unfold l2Norm
            calc Real.sqrt (∫ U, (SUNHaarPoincareTensor.evalProdMvPoly (-(V_poly * q_m.1)) U) ^ 2
                    ∂(prodHaarMeasure N ι))
                ≤ Real.sqrt (M_V ^ 2 * ∫ U, (SUNHaarPoincareTensor.evalProdMvPoly q_m.1 U) ^ 2
                    ∂(prodHaarMeasure N ι)) := Real.sqrt_le_sqrt hr_sq
              _ = Real.sqrt (M_V ^ 2) * Real.sqrt (∫ U, (SUNHaarPoincareTensor.evalProdMvPoly q_m.1 U) ^ 2
                    ∂(prodHaarMeasure N ι)) := Real.sqrt_mul (sq_nonneg M_V) _
              _ = M_V * Real.sqrt _ := by rw [Real.sqrt_sq hMV_nn]
          calc l2Norm (prodHaarMeasure N ι)
                (SUNHaarPoincareTensor.evalProdMvPoly (-(V_poly * q_m.1)))
              ≤ M_V * (lam0⁻¹ * l2Norm (prodHaarMeasure N ι)
                  (SUNHaarPoincareTensor.evalProdMvPoly r_m)) :=
                hnorm_step.trans (mul_le_mul_of_nonneg_left hq_norm hMV_nn)
            _ = q * l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly r_m) := by
                dsimp [q]; ring
            _ ≤ q * (q ^ m * l2Norm (prodHaarMeasure N ι)
                  (SUNHaarPoincareTensor.evalProdMvPoly g_poly)) :=
                mul_le_mul_of_nonneg_left hnorm_m hq_nn
            _ = q ^ (m + 1) * l2Norm (prodHaarMeasure N ι)
                  (SUNHaarPoincareTensor.evalProdMvPoly g_poly) := by rw [pow_succ']; ring
  -- Choose `m` so `(gibbsPartitionFn S)^{-1/2} * q^m * ‖g‖ < ε / 3`
  have htend_q : Tendsto (fun m : ℕ =>
      (Real.sqrt (gibbsPartitionFn S))⁻¹ *
        (q ^ m * l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly g_poly)))
      atTop (nhds 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const
      (l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly g_poly))).const_mul
      (Real.sqrt (gibbsPartitionFn S))⁻¹
    simpa only [zero_mul, mul_zero] using h0
  obtain ⟨m, hm_lt⟩ := (htend_q.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  obtain ⟨w_m, r_m, hwm_eq, hrm_norm⟩ := hneumann m
  let w_amb := evalProdMvPolyAmb w_m
  have hw2 : ContDiff ℝ 2 w_amb := contDiff_evalProdMvPolyAmb 2 w_m
  let v_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ :=
    fun W => Real.exp (S_amb W / 2) * w_amb W
  have hv2 : ContDiff ℝ 2 v_amb :=
    (Real.contDiff_exp.comp (hS2.div_const 2)).mul hw2
  have hstep2 : l2Norm (gibbsMeasure S)
      (fun U => (lam0 * v_amb (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U)) -
        Real.exp (S U / 2) * SUNHaarPoincareTensor.evalProdMvPoly g_poly U) < ε / 3 := by
    have hpt : ∀ U, (lam0 * v_amb (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U)) -
        Real.exp (S U / 2) * SUNHaarPoincareTensor.evalProdMvPoly g_poly U =
        -(Real.exp (S U / 2) * SUNHaarPoincareTensor.evalProdMvPoly r_m U) := by
      intro U
      have hconj := schrodinger_conj_langevin S_poly hw2 U
      have hlap : WilsonHessianBakryEmery.boxLaplacianAmb w_amb (prodMatrixVal U) =
          prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly w_m) U :=
        (prodLaplacian_eq_amb hw2 (fun _ => rfl) U).symm
      dsimp only [v_amb]
      have h1 : lam0 * (Real.exp (S_amb (prodMatrixVal U) / 2) * w_amb (prodMatrixVal U)) -
          WilsonHessianBakryEmery.langevinAmb S_amb
            (fun W => Real.exp (S_amb W / 2) * w_amb W) (prodMatrixVal U) =
          Real.exp (S U / 2) *
            (lam0 * SUNHaarPoincareTensor.evalProdMvPoly w_m U -
              prodLaplacian (SUNHaarPoincareTensor.evalProdMvPoly w_m) U +
              V_S U * SUNHaarPoincareTensor.evalProdMvPoly w_m U) := by
        rw [sub_eq_add_neg, hconj, hlap]
        dsimp only [S, V_S, V_poly, S_amb, w_amb]
        rw [evalProdMvPolyAmb_prodMatrixVal, evalProdMvPolyAmb_prodMatrixVal]
        ring
      rw [h1, hwm_eq U]
      ring
    have hsq_eq : ∫ U, ((lam0 * v_amb (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U)) -
        Real.exp (S U / 2) * SUNHaarPoincareTensor.evalProdMvPoly g_poly U) ^ 2
        ∂(gibbsMeasure S) =
        (gibbsPartitionFn S)⁻¹ * ∫ U, (SUNHaarPoincareTensor.evalProdMvPoly r_m U) ^ 2
          ∂(prodHaarMeasure N ι) := by
      simp_rw [hpt]
      rw [integral_gibbsMeasure_eq hS_cont]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [neg_sq, mul_pow]
      have hexp : gibbsWeight S U * Real.exp (S U / 2) ^ 2 = 1 := by
        unfold gibbsWeight; rw [sq, ← Real.exp_add, ← Real.exp_add]
        have h0 : -S U + (S U / 2 + S U / 2) = 0 := by ring
        rw [h0, Real.exp_zero]
      calc gibbsWeight S U * (Real.exp (S U / 2) ^ 2 *
              SUNHaarPoincareTensor.evalProdMvPoly r_m U ^ 2)
          = (gibbsWeight S U * Real.exp (S U / 2) ^ 2) *
              SUNHaarPoincareTensor.evalProdMvPoly r_m U ^ 2 := by ring
        _ = SUNHaarPoincareTensor.evalProdMvPoly r_m U ^ 2 := by rw [hexp, one_mul]
    calc l2Norm (gibbsMeasure S) _
        = Real.sqrt ((gibbsPartitionFn S)⁻¹ * ∫ U, (SUNHaarPoincareTensor.evalProdMvPoly r_m U) ^ 2
            ∂(prodHaarMeasure N ι)) := by unfold l2Norm; rw [hsq_eq]
      _ = (Real.sqrt (gibbsPartitionFn S))⁻¹ *
            l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly r_m) := by
          rw [Real.sqrt_mul (inv_nonneg.mpr hZpos.le), Real.sqrt_inv]; rfl
      _ ≤ (Real.sqrt (gibbsPartitionFn S))⁻¹ *
            (q ^ m * l2Norm (prodHaarMeasure N ι) (SUNHaarPoincareTensor.evalProdMvPoly g_poly)) :=
          mul_le_mul_of_nonneg_left hrm_norm (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ < ε / 3 := hm_lt
  -- Substep 3c: `C²` Taylor approximation of `e^{S/2} * w_m` by polynomial `p_K`
  obtain ⟨B_raw, hB_raw⟩ := isCompact_univ.exists_bound_of_continuousOn (hS_cont.div_const 2).continuousOn
  let B : ℝ := max B_raw 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hS_half_bdd : ∀ U, |S U / 2| ≤ B := fun U =>
    ((Real.norm_eq_abs _).symm.trans_le (hB_raw U (Set.mem_univ U))).trans (le_max_left _ _)
  let h_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ := fun W => S_amb W / 2
  have hh2 : ContDiff ℝ 2 h_amb := hS2.div_const 2
  let A0 : (ι → SUN N) → ℝ := fun U =>
    lam0 * w_amb (prodMatrixVal U) - WilsonHessianBakryEmery.langevinAmb S_amb w_amb (prodMatrixVal U)
  let A1 : (ι → SUN N) → ℝ := fun U =>
    -(WilsonHessianBakryEmery.langevinAmb S_amb h_amb (prodMatrixVal U) * w_amb (prodMatrixVal U) +
      2 * WilsonHessianBakryEmery.boxGammaBilinAmb h_amb w_amb (prodMatrixVal U))
  let A2 : (ι → SUN N) → ℝ := fun U =>
    -(WilsonHessianBakryEmery.boxGammaAmb h_amb (prodMatrixVal U) * w_amb (prodMatrixVal U))
  have hA0_cont : Continuous A0 :=
    (continuous_const.mul (hw2.continuous.comp continuous_prodMatrixVal)).sub
      ((WilsonHessianBakryEmery.contDiff_langevinAmb hS2 hw2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp
        continuous_prodMatrixVal)
  have hA1_cont : Continuous A1 :=
    (((WilsonHessianBakryEmery.contDiff_langevinAmb hS2 hh2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp
      continuous_prodMatrixVal).mul (hw2.continuous.comp continuous_prodMatrixVal) |>.add
      (continuous_const.mul ((WilsonHessianBakryEmery.contDiff_boxGammaBilinAmb hh2 hw2
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuous.comp continuous_prodMatrixVal))).neg
  have hA2_cont : Continuous A2 :=
    (((WilsonHessianBakryEmery.contDiff_boxGammaAmb hh2
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 2)).continuous.comp continuous_prodMatrixVal).mul
      (hw2.continuous.comp continuous_prodMatrixVal)).neg
  obtain ⟨C0, hC0⟩ := isCompact_univ.exists_bound_of_continuousOn hA0_cont.continuousOn
  obtain ⟨C1, hC1⟩ := isCompact_univ.exists_bound_of_continuousOn hA1_cont.continuousOn
  obtain ⟨C2, hC2⟩ := isCompact_univ.exists_bound_of_continuousOn hA2_cont.continuousOn
  let C_A : ℝ := max (max (max C0 C1) C2) 1
  have hCA_pos : 0 < C_A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hA0_le : ∀ U, |A0 U| ≤ C_A := fun U =>
    ((Real.norm_eq_abs _).symm.trans_le (hC0 U (Set.mem_univ U))).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hA1_le : ∀ U, |A1 U| ≤ C_A := fun U =>
    ((Real.norm_eq_abs _).symm.trans_le (hC1 U (Set.mem_univ U))).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hA2_le : ∀ U, |A2 U| ≤ C_A := fun U =>
    ((Real.norm_eq_abs _).symm.trans_le (hC2 U (Set.mem_univ U))).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have htend_fac : Tendsto (fun k : ℕ => B ^ k / (k.factorial : ℝ)) atTop (nhds 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop B
  have hδ3_pos : 0 < ε / (18 * C_A) := by positivity
  obtain ⟨K0, hK0⟩ := (Filter.eventually_atTop.mp (htend_fac.eventually (gt_mem_nhds hδ3_pos)))
  let K : ℕ := max K0 (Nat.ceil (2 * B)) + 2
  have hK_ge2 : 2 ≤ K := by omega
  have hK_div : ∀ j : ℕ, K - 2 ≤ j → B / (j.succ : ℝ) ≤ 1 / 2 := by
    intro j hj
    have hj_ge : 2 * B ≤ (j.succ : ℝ) := by
      have hc : 2 * B ≤ (Nat.ceil (2 * B) : ℝ) := Nat.le_ceil _
      have hj' : (Nat.ceil (2 * B) : ℝ) ≤ (j.succ : ℝ) := by exact_mod_cast (show Nat.ceil (2 * B) ≤ j.succ by omega)
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hrem_small : ∀ j : ℕ, K - 2 ≤ j → ∀ U, |expTaylorRem j (S U / 2)| < ε / (9 * C_A) := by
    intro j hj U
    have hb := abs_expTaylorRem_le hB_pos.le (hS_half_bdd U) (hK_div j hj)
    have hlt := hK0 j (by omega)
    calc |expTaylorRem j (S U / 2)|
        ≤ B ^ j / (j.factorial : ℝ) * 2 := hb
      _ < (ε / (18 * C_A)) * 2 := by linarith
      _ = ε / (9 * C_A) := by field_simp [hCA_pos.ne']; ring
  let p_K : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ :=
    (∑ j ∈ Finset.range K, (((j.factorial : ℝ)⁻¹ : ℝ) • ((1 / 2 : ℝ) • S_poly) ^ j)) * w_m
  have hpK_sub : ∀ W, v_amb W - evalProdMvPolyAmb p_K W = expTaylorRem K (h_amb W) * w_amb W := by
    intro W
    have hev : evalProdMvPolyAmb p_K W =
        (∑ j ∈ Finset.range K, (h_amb W) ^ j / (j.factorial : ℝ)) * w_amb W := by
      simp only [p_K, evalProdMvPolyAmb, Algebra.smul_def, map_mul, map_sum,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, map_pow, h_amb, S_amb, w_amb]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hev]
    unfold v_amb expTaylorRem h_amb
    ring
  have hstep3 : l2Norm (gibbsMeasure S)
      (fun U => (lam0 * SUNHaarPoincareTensor.evalProdMvPoly p_K U -
          prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly p_K) U) -
        (lam0 * v_amb (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U))) < ε / 3 := by
    have hpt_eq : ∀ U,
        (lam0 * SUNHaarPoincareTensor.evalProdMvPoly p_K U -
          prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly p_K) U) -
        (lam0 * v_amb (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U)) =
        -(expTaylorRem K (S U / 2) * A0 U +
          expTaylorRem (K - 1) (S U / 2) * A1 U +
          expTaylorRem (K - 2) (S U / 2) * A2 U) := by
      intro U
      have hp_amb := prodLangevinOp_eq_amb (S := S) (F := SUNHaarPoincareTensor.evalProdMvPoly p_K)
        (hS2.of_le (by norm_num)) (contDiff_evalProdMvPolyAmb 2 p_K) (fun _ => rfl) (fun _ => rfl) U
      rw [hp_amb]
      have hdiff_L : WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb p_K) (prodMatrixVal U) =
          WilsonHessianBakryEmery.langevinAmb S_amb
            (fun W => expTaylorRem K (h_amb W) * w_amb W) (prodMatrixVal U) := by
        have hsub : (fun W => expTaylorRem K (h_amb W) * w_amb W) =
            fun W => v_amb W - evalProdMvPolyAmb p_K W := funext fun W => (hpK_sub W).symm
        rw [hsub]
        have hp2 := contDiff_evalProdMvPolyAmb 2 p_K
        have hD1 : ∀ (l : ι) (a : GellMannIndex N) (W : WilsonHessianBakryEmery.BoxMatSpace ι N),
            WilsonHessianBakryEmery.boxLeftDerivAmb l a
              (fun Z => v_amb Z - evalProdMvPolyAmb p_K Z) W =
            WilsonHessianBakryEmery.boxLeftDerivAmb l a v_amb W -
              WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb p_K) W := fun l a W =>
          WilsonHessianBakryEmery.boxLeftDerivMatAmb_sub l (gellMann N a)
            (hv2.of_le (by norm_num)) (hp2.of_le (by norm_num)) W
        have hD2 : ∀ (l : ι) (a : GellMannIndex N),
            WilsonHessianBakryEmery.boxLeftDerivAmb l a
              (WilsonHessianBakryEmery.boxLeftDerivAmb l a
                (fun Z => v_amb Z - evalProdMvPolyAmb p_K Z)) (prodMatrixVal U) =
            WilsonHessianBakryEmery.boxLeftDerivAmb l a
              (WilsonHessianBakryEmery.boxLeftDerivAmb l a v_amb) (prodMatrixVal U) -
            WilsonHessianBakryEmery.boxLeftDerivAmb l a
              (WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb p_K)) (prodMatrixVal U) := by
          intro l a
          rw [show WilsonHessianBakryEmery.boxLeftDerivAmb l a
              (fun Z => v_amb Z - evalProdMvPolyAmb p_K Z) =
              fun Z => WilsonHessianBakryEmery.boxLeftDerivAmb l a v_amb Z -
                WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb p_K) Z from
              funext fun Z => hD1 l a Z]
          exact WilsonHessianBakryEmery.boxLeftDerivMatAmb_sub l (gellMann N a)
            (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hv2 (by norm_num))
            (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hp2 (by norm_num))
            (prodMatrixVal U)
        unfold WilsonHessianBakryEmery.langevinAmb WilsonHessianBakryEmery.boxLaplacianAmb
          WilsonHessianBakryEmery.boxSingleLinkLapAmb WilsonHessianBakryEmery.boxGammaBilinAmb
        simp_rw [hD2, hD1, mul_sub, Finset.sum_sub_distrib]
        ring
      have hK1 : K - 1 + 1 = K := by omega
      have hK2 : K - 2 + 1 = K - 1 := by omega
      have hLrem := langevinAmb_comp_mul (S_amb := S_amb) (h_amb := h_amb) (w_amb := w_amb)
        (hS2.of_le (by norm_num)) hh2 hw2 (contDiff_expTaylorRem K 2)
        (fun x => by rw [← hK1]; exact hasDerivAt_expTaylorRem_succ (K - 1) x)
        (fun x => by rw [← hK2]; exact hasDerivAt_expTaylorRem_succ (K - 2) x)
        (prodMatrixVal U)
      have hvp : v_amb (prodMatrixVal U) - evalProdMvPolyAmb p_K (prodMatrixVal U) =
          expTaylorRem K (S U / 2) * w_amb (prodMatrixVal U) := hpK_sub (prodMatrixVal U)
      change (lam0 * evalProdMvPolyAmb p_K (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb p_K) (prodMatrixVal U)) -
        (lam0 * v_amb (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U)) = _
      have hcalc : (lam0 * evalProdMvPolyAmb p_K (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb p_K) (prodMatrixVal U)) -
        (lam0 * v_amb (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U)) =
        -(lam0 * (v_amb (prodMatrixVal U) - evalProdMvPolyAmb p_K (prodMatrixVal U)) -
          (WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U) -
            WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb p_K) (prodMatrixVal U))) := by ring
      rw [hcalc, hvp, hdiff_L, hLrem]
      dsimp only [A0, A1, A2, h_amb, S_amb]
      change -(lam0 * (expTaylorRem K (S U / 2) * w_amb (prodMatrixVal U)) -
        (expTaylorRem K (S U / 2) * _ + expTaylorRem (K - 1) (S U / 2) * _ +
          expTaylorRem (K - 2) (S U / 2) * _)) = _
      ring
    -- Strictly `< ε / 3` since `hrem_small` is strict and `C_A > 0`
    have hpt_lt : ∀ U, |(lam0 * SUNHaarPoincareTensor.evalProdMvPoly p_K U -
          prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly p_K) U) -
        (lam0 * v_amb (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U))| < ε / 3 := by
      intro U
      rw [hpt_eq U, abs_neg]
      have htri : |expTaylorRem K (S U / 2) * A0 U +
            expTaylorRem (K - 1) (S U / 2) * A1 U +
            expTaylorRem (K - 2) (S U / 2) * A2 U| ≤
          |expTaylorRem K (S U / 2)| * C_A +
          |expTaylorRem (K - 1) (S U / 2)| * C_A +
          |expTaylorRem (K - 2) (S U / 2)| * C_A := by
        calc _ ≤ |expTaylorRem K (S U / 2) * A0 U| + |expTaylorRem (K - 1) (S U / 2) * A1 U| +
                |expTaylorRem (K - 2) (S U / 2) * A2 U| := by
              linarith [abs_add_le (expTaylorRem K (S U / 2) * A0 U +
                expTaylorRem (K - 1) (S U / 2) * A1 U) (expTaylorRem (K - 2) (S U / 2) * A2 U),
                abs_add_le (expTaylorRem K (S U / 2) * A0 U)
                  (expTaylorRem (K - 1) (S U / 2) * A1 U)]
          _ = |expTaylorRem K (S U / 2)| * |A0 U| + |expTaylorRem (K - 1) (S U / 2)| * |A1 U| +
                |expTaylorRem (K - 2) (S U / 2)| * |A2 U| := by simp only [abs_mul]
          _ ≤ _ := by
              gcongr
              · exact hA0_le U
              · exact hA1_le U
              · exact hA2_le U
      have h0 : |expTaylorRem K (S U / 2)| * C_A < (ε / (9 * C_A)) * C_A :=
        mul_lt_mul_of_pos_right (hrem_small K (by omega) U) hCA_pos
      have h1 : |expTaylorRem (K - 1) (S U / 2)| * C_A < (ε / (9 * C_A)) * C_A :=
        mul_lt_mul_of_pos_right (hrem_small (K - 1) (by omega) U) hCA_pos
      have h2 : |expTaylorRem (K - 2) (S U / 2)| * C_A < (ε / (9 * C_A)) * C_A :=
        mul_lt_mul_of_pos_right (hrem_small (K - 2) (by omega) U) hCA_pos
      have hsum3 : (ε / (9 * C_A)) * C_A + (ε / (9 * C_A)) * C_A + (ε / (9 * C_A)) * C_A = ε / 3 := by
        field_simp [hCA_pos.ne']; ring
      linarith
    have hcont3 : Continuous (fun U => (lam0 * SUNHaarPoincareTensor.evalProdMvPoly p_K U -
          prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly p_K) U) -
        (lam0 * v_amb (prodMatrixVal U) -
          WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U))) := by
      simp_rw [hpt_eq]
      exact ((((contDiff_expTaylorRem K 0).continuous.comp (hS_cont.div_const 2)).mul hA0_cont).add
        (((contDiff_expTaylorRem (K - 1) 0).continuous.comp (hS_cont.div_const 2)).mul hA1_cont) |>.add
        (((contDiff_expTaylorRem (K - 2) 0).continuous.comp (hS_cont.div_const 2)).mul hA2_cont)).neg
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨fun _ => 1, Set.mem_univ _⟩
      (continuous_abs.comp hcont3).continuousOn
    exact (l2Norm_le_sup hcont3 (abs_nonneg _) (fun U => hmax (Set.mem_univ U))).trans_lt (hpt_lt U₀)
  -- Combine Steps 3a, 3b, 3c by triangle inequality
  refine ⟨p_K, ?_⟩
  let f1 : (ι → SUN N) → ℝ := fun U =>
    (lam0 * SUNHaarPoincareTensor.evalProdMvPoly p_K U -
      prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly p_K) U) -
    (lam0 * v_amb (prodMatrixVal U) -
      WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U))
  let f2 : (ι → SUN N) → ℝ := fun U =>
    (lam0 * v_amb (prodMatrixVal U) -
      WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U)) -
    Real.exp (S U / 2) * SUNHaarPoincareTensor.evalProdMvPoly g_poly U
  let f3 : (ι → SUN N) → ℝ := fun U =>
    Real.exp (S U / 2) * SUNHaarPoincareTensor.evalProdMvPoly g_poly U - h U
  have hf1_cont : Continuous f1 := by
    have hL1 : Continuous (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly p_K) U) := by
      have heq : (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly p_K) U) =
          fun U => WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb p_K) (prodMatrixVal U) :=
        funext fun U => prodLangevinOp_eq_amb (hS2.of_le (by norm_num))
          (contDiff_evalProdMvPolyAmb 2 p_K) (fun _ => rfl) (fun _ => rfl) U
      rw [heq]
      exact (WilsonHessianBakryEmery.contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 p_K)
        (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal
    have hL2 : Continuous (fun U => WilsonHessianBakryEmery.langevinAmb S_amb v_amb (prodMatrixVal U)) :=
      (WilsonHessianBakryEmery.contDiff_langevinAmb hS2 hv2
        (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal
    exact ((continuous_const.mul (SUNHaarPoincareTensor.continuous_evalProdMvPoly p_K)).sub hL1).sub
      ((continuous_const.mul (hv2.continuous.comp continuous_prodMatrixVal)).sub hL2)
  have hf2_cont : Continuous f2 :=
    ((continuous_const.mul (hv2.continuous.comp continuous_prodMatrixVal)).sub
      ((WilsonHessianBakryEmery.contDiff_langevinAmb hS2 hv2
        (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal)).sub
      ((Real.continuous_exp.comp (hS_cont.div_const 2)).mul
        (SUNHaarPoincareTensor.continuous_evalProdMvPoly g_poly))
  have hf3_cont : Continuous f3 :=
    ((Real.continuous_exp.comp (hS_cont.div_const 2)).mul
      (SUNHaarPoincareTensor.continuous_evalProdMvPoly g_poly)).sub hh
  have hsum_eq : (fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly p_K U -
      prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly p_K) U - h U) =
      fun U => (f1 U + f2 U) + f3 U := by
    funext U; dsimp only [f1, f2, f3]; ring
  rw [hsum_eq]
  have htri1 := l2Norm_add_le (μ := gibbsMeasure S) (f := fun U => f1 U + f2 U) (g := f3)
    (SUNHaarPoincareTensor.integrable_of_continuous_prod ((hf1_cont.add hf2_cont).pow 2))
    (SUNHaarPoincareTensor.integrable_of_continuous_prod ((hf1_cont.add hf2_cont).mul hf3_cont))
    (SUNHaarPoincareTensor.integrable_of_continuous_prod (hf3_cont.pow 2))
  have htri2 := l2Norm_add_le (μ := gibbsMeasure S) (f := f1) (g := f2)
    (SUNHaarPoincareTensor.integrable_of_continuous_prod (hf1_cont.pow 2))
    (SUNHaarPoincareTensor.integrable_of_continuous_prod (hf1_cont.mul hf2_cont))
    (SUNHaarPoincareTensor.integrable_of_continuous_prod (hf2_cont.pow 2))
  change l2Norm (gibbsMeasure S) (fun U => (f1 U + f2 U) + f3 U) < ε
  linarith [hstep1, hstep2, hstep3, htri1, htri2]

/-- Generic Holley–Stroock Poincaré inequality on `(ι → SU(N), gibbsMeasure S)` for any bounded
    continuous potential `S` and any polynomial `P`. -/
theorem prodGibbs_poincare_holley_stroock_poly {N : ℕ} (hN : 2 ≤ N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : (ι → SUN N) → ℝ} (hS : Continuous S)
    (P : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) :
    ∃ ρ_HS : ℝ, 0 < ρ_HS ∧
      ∀ Q : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ,
        ∫ U, (SUNHaarPoincareTensor.evalProdMvPoly Q U -
            ∫ V, SUNHaarPoincareTensor.evalProdMvPoly Q V ∂(gibbsMeasure S)) ^ 2
          ∂(gibbsMeasure S) ≤
        ρ_HS⁻¹ * ∫ U, SUNHaarPoincareTensor.prodGamma
          (SUNHaarPoincareTensor.evalProdMvPoly Q) U ∂(gibbsMeasure S) := by
  -- Use `P` trivially; actually prove uniform `ρ_HS` independent of `Q`
  have _ := P
  haveI : IsProbabilityMeasure (gibbsMeasure S) := gibbsMeasure_isProbability hS
  obtain ⟨U_min, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨fun _ => 1, Set.mem_univ _⟩ hS.continuousOn
  obtain ⟨U_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨fun _ => 1, Set.mem_univ _⟩ hS.continuousOn
  let S_min := S U_min
  let S_max := S U_max
  let osc : ℝ := S_max - S_min
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let C_lich : ℝ := 4 * ((N : ℝ) ^ 2 - 2) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))
  have hC_pos : 0 < C_lich := by
    have h1 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
    have h2 : (0 : ℝ) < (N : ℝ) ^ 2 - 2 := by nlinarith
    exact div_pos (by linarith) (mul_pos (by linarith) h1)
  let ρ_HS : ℝ := (Real.exp osc * C_lich)⁻¹
  have hρ_pos : 0 < ρ_HS := inv_pos.mpr (mul_pos (Real.exp_pos _) hC_pos)
  refine ⟨ρ_HS, hρ_pos, fun Q => ?_⟩
  rw [inv_inv]
  let f := SUNHaarPoincareTensor.evalProdMvPoly Q
  have hf_cont : Continuous f := SUNHaarPoincareTensor.continuous_evalProdMvPoly Q
  let mH := ∫ V, f V ∂(prodHaarMeasure N ι)
  let Z := gibbsPartitionFn S
  have hZpos : 0 < Z := gibbsPartitionFn_pos hS
  have hdens_hi : ∀ U, gibbsDensity S U ≤ Z⁻¹ * Real.exp (-S_min) := fun U =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hmin (Set.mem_univ U))))
      (inv_nonneg.mpr hZpos.le)
  have hdens_lo : ∀ U, Z⁻¹ * Real.exp (-S_max) ≤ gibbsDensity S U := fun U =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hmax (Set.mem_univ U))))
      (inv_nonneg.mpr hZpos.le)
  have hstep1 : ∫ U, (f U - ∫ V, f V ∂(gibbsMeasure S)) ^ 2 ∂(gibbsMeasure S) ≤
      Z⁻¹ * Real.exp (-S_min) * SUNHaarPoincareTensor.prodHaarVar N f := by
    have hvar_le := ZegarlinskiDobrushinLSI.variance_le_integral_sq_sub_const
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := gibbsMeasure S) hf_cont)
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := gibbsMeasure S) (hf_cont.pow 2)) mH
    calc ∫ U, (f U - ∫ V, f V ∂(gibbsMeasure S)) ^ 2 ∂(gibbsMeasure S)
        ≤ ∫ U, (f U - mH) ^ 2 ∂(gibbsMeasure S) := hvar_le
      _ = ∫ U, gibbsDensity S U * (f U - mH) ^ 2 ∂(prodHaarMeasure N ι) :=
          integral_gibbsMeasure_eq_density hS _
      _ ≤ ∫ U, (Z⁻¹ * Real.exp (-S_min)) * (f U - mH) ^ 2 ∂(prodHaarMeasure N ι) := by
          refine integral_mono
            (SUNHaarPoincareTensor.integrable_of_continuous_prod
              ((continuous_gibbsDensity hS).mul ((hf_cont.sub continuous_const).pow 2)))
            (SUNHaarPoincareTensor.integrable_of_continuous_prod
              (continuous_const.mul ((hf_cont.sub continuous_const).pow 2))) fun U =>
            mul_le_mul_of_nonneg_right (hdens_hi U) (sq_nonneg _)
      _ = Z⁻¹ * Real.exp (-S_min) * SUNHaarPoincareTensor.prodHaarVar N f :=
          integral_const_mul _ _
  have hhaar := SUNHaarPoincareTensor.prodHaar_poincare_poly hN Q.totalDegree
    (Fintype.card ι) rfl ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  have hgam_cont : Continuous (SUNHaarPoincareTensor.prodGamma f) :=
    continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
      (SUNHaarPoincareTensor.continuous_prodDeriv_evalProdMvPoly l a Q).pow 2
  have hgam_nn : ∀ U, 0 ≤ SUNHaarPoincareTensor.prodGamma f U :=
    fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep3 : ∫ U, SUNHaarPoincareTensor.prodGamma f U ∂(prodHaarMeasure N ι) ≤
      Z * Real.exp S_max * ∫ U, SUNHaarPoincareTensor.prodGamma f U ∂(gibbsMeasure S) := by
    rw [integral_gibbsMeasure_eq_density hS, ← integral_const_mul]
    refine integral_mono (SUNHaarPoincareTensor.integrable_of_continuous_prod hgam_cont)
      (SUNHaarPoincareTensor.integrable_of_continuous_prod
        (continuous_const.mul ((continuous_gibbsDensity hS).mul hgam_cont))) fun U => ?_
    have hmul := mul_le_mul_of_nonneg_left (hdens_lo U)
      (mul_nonneg hZpos.le (Real.exp_pos S_max).le)
    have hcancel : Z * Real.exp S_max * (Z⁻¹ * Real.exp (-S_max)) = 1 := by
      have hexp : Real.exp S_max * Real.exp (-S_max) = 1 := by rw [← Real.exp_add]; simp
      calc Z * Real.exp S_max * (Z⁻¹ * Real.exp (-S_max))
          = (Z * Z⁻¹) * (Real.exp S_max * Real.exp (-S_max)) := by ring
        _ = 1 * 1 := by rw [mul_inv_cancel₀ hZpos.ne', hexp]
        _ = 1 := one_mul 1
    rw [hcancel] at hmul
    calc SUNHaarPoincareTensor.prodGamma f U
        = 1 * SUNHaarPoincareTensor.prodGamma f U := (one_mul _).symm
      _ ≤ (Z * Real.exp S_max * gibbsDensity S U) * SUNHaarPoincareTensor.prodGamma f U :=
          mul_le_mul_of_nonneg_right hmul (hgam_nn U)
      _ = Z * Real.exp S_max * (gibbsDensity S U * SUNHaarPoincareTensor.prodGamma f U) := by ring
  have hconst_eq : (Z⁻¹ * Real.exp (-S_min)) * (C_lich * (Z * Real.exp S_max)) =
      Real.exp osc * C_lich := by
    have hexp : Real.exp (-S_min) * Real.exp S_max = Real.exp osc := by
      rw [← Real.exp_add]; congr 1; dsimp [osc]; ring
    calc (Z⁻¹ * Real.exp (-S_min)) * (C_lich * (Z * Real.exp S_max))
        = (Z⁻¹ * Z) * (Real.exp (-S_min) * Real.exp S_max) * C_lich := by ring
      _ = 1 * Real.exp osc * C_lich := by rw [inv_mul_cancel₀ hZpos.ne', hexp]
      _ = Real.exp osc * C_lich := by ring
  calc ∫ U, (f U - ∫ V, f V ∂(gibbsMeasure S)) ^ 2 ∂(gibbsMeasure S)
      ≤ Z⁻¹ * Real.exp (-S_min) * SUNHaarPoincareTensor.prodHaarVar N f := hstep1
    _ ≤ Z⁻¹ * Real.exp (-S_min) *
          (C_lich * ∫ U, SUNHaarPoincareTensor.prodGamma f U ∂(prodHaarMeasure N ι)) :=
        mul_le_mul_of_nonneg_left hhaar (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le)
    _ ≤ Z⁻¹ * Real.exp (-S_min) *
          (C_lich * (Z * Real.exp S_max * ∫ U, SUNHaarPoincareTensor.prodGamma f U ∂(gibbsMeasure S))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 hC_pos.le)
          (mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le)
    _ = Real.exp osc * C_lich * ∫ U, SUNHaarPoincareTensor.prodGamma f U ∂(gibbsMeasure S) := by
        rw [← hconst_eq]; ring

/-- **Theorem 3.4 (Unconditional Polynomial Core Density of `Range((-L_S)|_𝒫)`)**:
    for all `N ≥ 2`, finite `ι`, polynomial potential `S_poly`, mean-zero continuous `f`, and `ε > 0`,
    there exists a polynomial `v` with `‖-L_S v - f‖_{L²(μ_S)} < ε`. -/
theorem exists_poly_langevin_approx {N : ℕ} (hN : 2 ≤ N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_poly : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ)
    {f : (ι → SUN N) → ℝ} (hf : Continuous f)
    (hf_mean : ∫ U, f U ∂(gibbsMeasure (SUNHaarPoincareTensor.evalProdMvPoly S_poly)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ,
      l2Norm (gibbsMeasure (SUNHaarPoincareTensor.evalProdMvPoly S_poly))
        (fun U => -prodLangevinOp (SUNHaarPoincareTensor.evalProdMvPoly S_poly)
            (SUNHaarPoincareTensor.evalProdMvPoly v) U - f U) < ε := by
  let S := SUNHaarPoincareTensor.evalProdMvPoly S_poly
  let S_amb := evalProdMvPolyAmb S_poly
  let μ := gibbsMeasure S
  have hS_cont : Continuous S := SUNHaarPoincareTensor.continuous_evalProdMvPoly S_poly
  have hS2 : ContDiff ℝ 2 S_amb := contDiff_evalProdMvPolyAmb 2 S_poly
  have hS_c1 : IsProdC1 N S := isProdC1_of_amb (hS2.of_le (by norm_num)) (fun _ => rfl)
  haveI : IsProbabilityMeasure μ := gibbsMeasure_isProbability hS_cont
  obtain ⟨lam0, hlam0_pos, hshift⟩ := exists_poly_shifted_langevin_approx S_poly
  obtain ⟨ρ_HS, hρ_pos, hpoinc⟩ := prodGibbs_poincare_holley_stroock_poly hN hS_cont S_poly
  -- Mean-zero projection preserves approximation accuracy for `(λ₀ - L_S)`
  have hshift_zero : ∀ (g : (ι → SUN N) → ℝ), Continuous g → (∫ U, g U ∂μ = 0) →
      ∀ δ > 0, ∃ u : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ,
        (∫ U, SUNHaarPoincareTensor.evalProdMvPoly u U ∂μ = 0) ∧
        l2Norm μ (fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly u U -
          prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u) U - g U) < δ := by
    intro g hg hg0 δ hδ
    obtain ⟨P, hP⟩ := hshift g hg δ hδ
    let c : ℝ := ∫ U, SUNHaarPoincareTensor.evalProdMvPoly P U ∂μ
    let u := P - MvPolynomial.C c
    have hu_ev : ∀ U, SUNHaarPoincareTensor.evalProdMvPoly u U =
        SUNHaarPoincareTensor.evalProdMvPoly P U - c := fun U => by
      simp [u, SUNHaarPoincareTensor.evalProdMvPoly]
    have hu_mean : ∫ U, SUNHaarPoincareTensor.evalProdMvPoly u U ∂μ = 0 := by
      simp_rw [hu_ev]
      rw [integral_sub (SUNHaarPoincareTensor.integrable_of_continuous_prod
            (SUNHaarPoincareTensor.continuous_evalProdMvPoly P)) (integrable_const c),
        integral_const, probReal_univ, one_smul]
      dsimp [c]; ring
    have hLu_eq : ∀ U, prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u) U =
        prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U := by
      intro U
      rw [prodLangevinOp_eq_amb (S := S) (F := SUNHaarPoincareTensor.evalProdMvPoly u)
            (hS2.of_le (by norm_num)) (contDiff_evalProdMvPolyAmb 2 u)
            (fun _ => rfl) (fun _ => rfl) U,
          prodLangevinOp_eq_amb (S := S) (F := SUNHaarPoincareTensor.evalProdMvPoly P)
            (hS2.of_le (by norm_num)) (contDiff_evalProdMvPolyAmb 2 P)
            (fun _ => rfl) (fun _ => rfl) U]
      have hD1 : ∀ (l : ι) (a : GellMannIndex N) (W : WilsonHessianBakryEmery.BoxMatSpace ι N),
          WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb u) W =
            WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb P) W := by
        intro l a W
        have hsub : evalProdMvPolyAmb u = fun Z => evalProdMvPolyAmb P Z - c := funext fun Z => by
          simp [u, evalProdMvPolyAmb]
        rw [hsub]
        change WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a) _ W = _
        rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_sub l (gellMann N a)
          (contDiff_evalProdMvPolyAmb 1 P) contDiff_const W]
        have h0 : WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a) (fun _ => c) W = 0 := by
          unfold WilsonHessianBakryEmery.boxLeftDerivMatAmb; rw [fderiv_const_apply]; rfl
        rw [h0, sub_zero]; rfl
      unfold WilsonHessianBakryEmery.langevinAmb WilsonHessianBakryEmery.boxLaplacianAmb
        WilsonHessianBakryEmery.boxSingleLinkLapAmb WilsonHessianBakryEmery.boxGammaBilinAmb
      congr 1
      · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
        rw [show WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb u) =
            WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb P) from
            funext fun W => hD1 l a W]
      · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [hD1 l a]
    have hL_mean0 : ∫ U, prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U ∂μ = 0 := by
      have hibp := integral_gibbs_prodGammaBilin_eq hS_c1
        (isProdC1_of_amb contDiff_const (fun _ => rfl : ∀ U : ι → SUN N, (1 : ℝ) = (fun _ => 1) (prodMatrixVal U)))
        (contDiff_evalProdMvPolyAmb 2 P) (fun _ => rfl)
      have h0 : ∀ U, prodGammaBilin (fun _ : ι → SUN N => (1 : ℝ))
          (SUNHaarPoincareTensor.evalProdMvPoly P) U = 0 := fun U => by
        unfold prodGammaBilin
        refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun a _ => ?_
        have hd0 : SUNHaarPoincareTensor.prodDeriv l a (fun _ : ι → SUN N => (1 : ℝ)) U = 0 := by
          unfold SUNHaarPoincareTensor.prodDeriv; simp
        rw [hd0, zero_mul]
      have hlhs : ∫ U : ι → SUN N, prodGammaBilin (fun _ : ι → SUN N => (1 : ℝ))
          (SUNHaarPoincareTensor.evalProdMvPoly P) U ∂μ = 0 := by
        rw [integral_congr_ae (Eventually.of_forall h0), integral_zero]
      have hrhs : ∫ U : ι → SUN N, (1 : ℝ) *
          (-prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U) ∂μ =
          -(∫ U : ι → SUN N, prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U ∂μ) := by
        simp only [one_mul, integral_neg]
      change ∫ U, prodGammaBilin (fun _ : ι → SUN N => (1 : ℝ))
          (SUNHaarPoincareTensor.evalProdMvPoly P) U ∂μ =
        ∫ U, (1 : ℝ) * (-prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U) ∂μ at hibp
      rw [hlhs, hrhs] at hibp
      linarith
    -- Pythagoras: `‖r_P‖² = ‖r_u‖² + (lam0 * c)²`
    let r_u : (ι → SUN N) → ℝ := fun U =>
      lam0 * SUNHaarPoincareTensor.evalProdMvPoly u U -
        prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u) U - g U
    have hru_cont : Continuous r_u := by
      have hLcont : Continuous (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u) U) := by
        rw [show (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u) U) =
            fun U => WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb u) (prodMatrixVal U) from
            funext fun U => prodLangevinOp_eq_amb (S := S) (F := SUNHaarPoincareTensor.evalProdMvPoly u)
              (hS2.of_le (by norm_num)) (contDiff_evalProdMvPolyAmb 2 u) (fun _ => rfl) (fun _ => rfl) U]
        exact (WilsonHessianBakryEmery.contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 u)
          (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal
      exact ((continuous_const.mul (SUNHaarPoincareTensor.continuous_evalProdMvPoly u)).sub hLcont).sub hg
    have hru_mean0 : ∫ U, r_u U ∂μ = 0 := by
      have hLcont : Continuous (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U) := by
        rw [show (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U) =
            fun U => WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb P) (prodMatrixVal U) from
            funext fun U => prodLangevinOp_eq_amb (S := S) (F := SUNHaarPoincareTensor.evalProdMvPoly P)
              (hS2.of_le (by norm_num)) (contDiff_evalProdMvPolyAmb 2 P) (fun _ => rfl) (fun _ => rfl) U]
        exact (WilsonHessianBakryEmery.contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 P)
          (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal
      have hrew : r_u = fun U => (lam0 * SUNHaarPoincareTensor.evalProdMvPoly u U -
          prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U) - g U := by
        funext U; simp only [r_u, hLu_eq U]
      have hi1 : Integrable (fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly u U) μ :=
        SUNHaarPoincareTensor.integrable_of_continuous_prod
          (continuous_const.mul (SUNHaarPoincareTensor.continuous_evalProdMvPoly u))
      have hi2 : Integrable (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U) μ :=
        SUNHaarPoincareTensor.integrable_of_continuous_prod hLcont
      have hi12 : Integrable (fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly u U -
          prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U) μ := hi1.sub hi2
      have hi3 : Integrable g μ := SUNHaarPoincareTensor.integrable_of_continuous_prod hg
      rw [hrew]
      dsimp only
      rw [integral_sub hi12 hi3, integral_sub hi1 hi2, integral_const_mul, hu_mean, hL_mean0, hg0]
      ring
    have hpyth : ∫ U, (r_u U) ^ 2 ∂μ ≤ ∫ U, (lam0 * SUNHaarPoincareTensor.evalProdMvPoly P U -
        prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U - g U) ^ 2 ∂μ := by
      have hrel : (fun U => (lam0 * SUNHaarPoincareTensor.evalProdMvPoly P U -
          prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U - g U) ^ 2) =
          fun U => ((r_u U) ^ 2 + (2 * (lam0 * c)) * r_u U) + (lam0 * c) ^ 2 := by
        funext U
        have h1 : lam0 * SUNHaarPoincareTensor.evalProdMvPoly P U -
            prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly P) U - g U =
            r_u U + lam0 * c := by
          dsimp only [r_u]; rw [hu_ev U, hLu_eq U]; ring
        rw [h1]; ring
      have hir1 : Integrable (fun U => (r_u U) ^ 2) μ :=
        SUNHaarPoincareTensor.integrable_of_continuous_prod (hru_cont.pow 2)
      have hir2 : Integrable (fun U => (2 * (lam0 * c)) * r_u U) μ :=
        (SUNHaarPoincareTensor.integrable_of_continuous_prod hru_cont).const_mul _
      have hir12 : Integrable (fun U => (r_u U) ^ 2 + (2 * (lam0 * c)) * r_u U) μ := hir1.add hir2
      rw [hrel, integral_add hir12 (integrable_const _), integral_add hir1 hir2,
        integral_const_mul, hru_mean0, integral_const, probReal_univ, one_smul]
      nlinarith [sq_nonneg (lam0 * c)]
    exact ⟨u, hu_mean, (Real.sqrt_le_sqrt hpyth).trans_lt hP⟩
  -- Contraction bound for mean-zero polynomials: `(lam0 + ρ_HS) ‖u‖ ≤ ‖(lam0 - L_S) u‖`
  have hcontr_poly : ∀ u : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ,
      (∫ U, SUNHaarPoincareTensor.evalProdMvPoly u U ∂μ = 0) →
      (lam0 + ρ_HS) * l2Norm μ (SUNHaarPoincareTensor.evalProdMvPoly u) ≤
        l2Norm μ (fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly u U -
          prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u) U) := by
    intro u hu0
    let fu := SUNHaarPoincareTensor.evalProdMvPoly u
    have hfu_cont : Continuous fu := SUNHaarPoincareTensor.continuous_evalProdMvPoly u
    have hLu_cont : Continuous (fun U => prodLangevinOp S fu U) := by
      rw [show (fun U => prodLangevinOp S fu U) =
          fun U => WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb u) (prodMatrixVal U) from
          funext fun U => prodLangevinOp_eq_amb (hS2.of_le (by norm_num))
            (contDiff_evalProdMvPolyAmb 2 u) (fun _ => rfl) (fun _ => rfl) U]
      exact (WilsonHessianBakryEmery.contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 u)
        (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal
    have hpoinc_u := hpoinc u
    have hu0' : ∫ V, SUNHaarPoincareTensor.evalProdMvPoly u V ∂(gibbsMeasure S) = 0 := hu0
    simp only [hu0', sub_zero] at hpoinc_u
    have hρ_var : ρ_HS * ∫ U, (fu U) ^ 2 ∂μ ≤ ∫ U, SUNHaarPoincareTensor.prodGamma fu U ∂μ := by
      have hmul := mul_le_mul_of_nonneg_left hpoinc_u hρ_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul] at hmul
      exact hmul
    have hibp := integral_gibbs_prodGammaBilin_eq hS_c1
      (isProdC1_of_amb (contDiff_evalProdMvPolyAmb 1 u) (fun _ => rfl))
      (H := fu) (contDiff_evalProdMvPolyAmb 2 u) (fun _ => rfl)
    have hgam_eq : ∀ U, prodGammaBilin fu fu U = SUNHaarPoincareTensor.prodGamma fu U := fun U => by
      unfold prodGammaBilin SUNHaarPoincareTensor.prodGamma
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => (sq _).symm
    have hibp' : ∫ U : ι → SUN N, SUNHaarPoincareTensor.prodGamma fu U ∂μ =
        ∫ U : ι → SUN N, fu U * (-prodLangevinOp S fu U) ∂μ := by
      rw [← integral_congr_ae (Eventually.of_forall hgam_eq)]
      exact hibp
    have hinner : (lam0 + ρ_HS) * ∫ U, (fu U) ^ 2 ∂μ ≤
        ∫ U, fu U * (lam0 * fu U - prodLangevinOp S fu U) ∂μ := by
      have hpt : (fun U => fu U * (lam0 * fu U - prodLangevinOp S fu U)) =
          fun U => lam0 * (fu U) ^ 2 + fu U * (-prodLangevinOp S fu U) := by funext U; ring
      have hi1 : Integrable (fun U => lam0 * (fu U) ^ 2) μ :=
        SUNHaarPoincareTensor.integrable_of_continuous_prod (continuous_const.mul (hfu_cont.pow 2))
      have hi2 : Integrable (fun U => fu U * (-prodLangevinOp S fu U)) μ :=
        SUNHaarPoincareTensor.integrable_of_continuous_prod (hfu_cont.mul hLu_cont.neg)
      rw [hpt, integral_add hi1 hi2, integral_const_mul, ← hibp']
      linarith
    have hcs := (le_abs_self _).trans (abs_integral_mul_le_l2Norm
      (f := fu) (g := fun U => lam0 * fu U - prodLangevinOp S fu U)
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) (hfu_cont.pow 2))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
        (hfu_cont.mul ((continuous_const (y := lam0) |>.mul hfu_cont).sub hLu_cont)))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
        (((continuous_const (y := lam0) |>.mul hfu_cont).sub hLu_cont).pow 2)))
    rw [← l2Norm_sq] at hinner
    by_cases h0 : l2Norm μ fu = 0
    · rw [h0, mul_zero]; exact l2Norm_nonneg _ _
    · have hpos : 0 < l2Norm μ fu := lt_of_le_of_ne (l2Norm_nonneg _ _) (Ne.symm h0)
      nlinarith
  -- Step 4: Approximate Neumann shift from `lam0` down to `0`
  let q0 : ℝ := lam0 / (lam0 + ρ_HS)
  have hq0_pos : 0 < q0 := div_pos hlam0_pos (by linarith)
  have hq0_lt : q0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htend_q0 : Tendsto (fun K : ℕ => q0 ^ K * l2Norm μ f) atTop (nhds 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0_pos.le hq0_lt).mul_const (l2Norm μ f)
    simpa only [zero_mul] using h0
  obtain ⟨K, hK_lt⟩ := (htend_q0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
  let denom : ℝ := (K : ℝ) + q0 / (1 - q0) + 1
  have hdenom_pos : 0 < denom := by
    have : 0 ≤ q0 / (1 - q0) := div_nonneg hq0_pos.le (by linarith)
    dsimp [denom]; positivity
  let δ : ℝ := (ε / 2) / denom
  have hδ_pos : 0 < δ := div_pos (by positivity) hdenom_pos
  -- Finite induction building `(v_k, f_k)` with exact telescoping error
  have hiter : ∀ k : ℕ, ∃ (v_k : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ)
      (f_k : (ι → SUN N) → ℝ),
      Continuous f_k ∧ (∫ U, f_k U ∂μ = 0) ∧
      l2Norm μ (fun U => -prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly v_k) U - f U + f_k U) ≤
        (k : ℝ) * δ ∧
      l2Norm μ f_k ≤ q0 ^ k * l2Norm μ f + (q0 / (1 - q0)) * δ := by
    intro k
    induction k with
    | zero =>
        refine ⟨0, f, hf, hf_mean, ?_, ?_⟩
        · have hL0 : ∀ U, prodLangevinOp S
              (SUNHaarPoincareTensor.evalProdMvPoly (0 : MvPolynomial _ ℝ)) U = 0 := by
            intro U
            rw [prodLangevinOp_eq_amb (S := S)
              (F := SUNHaarPoincareTensor.evalProdMvPoly (0 : MvPolynomial _ ℝ))
              (hS2.of_le (by norm_num)) (contDiff_evalProdMvPolyAmb 2 0)
              (fun _ => rfl) (fun _ => rfl) U]
            have hz : evalProdMvPolyAmb (0 : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ) =
                fun _ => 0 := by funext W; simp [evalProdMvPolyAmb]
            rw [hz]
            unfold WilsonHessianBakryEmery.langevinAmb WilsonHessianBakryEmery.boxLaplacianAmb
              WilsonHessianBakryEmery.boxSingleLinkLapAmb WilsonHessianBakryEmery.boxGammaBilinAmb
            have hD0 : ∀ (l : ι) (a : GellMannIndex N) (W : WilsonHessianBakryEmery.BoxMatSpace ι N),
                WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun _ => (0 : ℝ)) W = 0 := fun l a W => by
              unfold WilsonHessianBakryEmery.boxLeftDerivAmb WilsonHessianBakryEmery.boxLeftDerivMatAmb
              rw [fderiv_const_apply]; rfl
            have hD0' : ∀ (l : ι) (a : GellMannIndex N),
                WilsonHessianBakryEmery.boxLeftDerivAmb l a (fun _ => (0 : ℝ)) = fun _ => 0 :=
              fun l a => funext (hD0 l a)
            simp [hD0', hD0]
          simp [hL0, l2Norm]
        · have h1 : 0 ≤ (q0 / (1 - q0)) * δ := mul_nonneg (div_nonneg hq0_pos.le (by linarith)) hδ_pos.le
          simp only [pow_zero, one_mul]; linarith
    | succ k ih =>
        obtain ⟨v_k, f_k, hfk_cont, hfk_mean, herr_k, hfnorm_k⟩ := ih
        obtain ⟨u_k, huk_mean, huk_approx⟩ := hshift_zero f_k hfk_cont hfk_mean δ hδ_pos
        let f_next : (ι → SUN N) → ℝ := fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly u_k U
        have hfnext_cont : Continuous f_next :=
          continuous_const.mul (SUNHaarPoincareTensor.continuous_evalProdMvPoly u_k)
        have hfnext_mean : ∫ U, f_next U ∂μ = 0 := by
          dsimp only [f_next]; rw [integral_const_mul, huk_mean, mul_zero]
        have hLu_cont : Continuous (fun U => prodLangevinOp S
            (SUNHaarPoincareTensor.evalProdMvPoly u_k) U) := by
          rw [show (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u_k) U) =
              fun U => WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb u_k) (prodMatrixVal U) from
              funext fun U => prodLangevinOp_eq_amb (hS2.of_le (by norm_num))
                (contDiff_evalProdMvPolyAmb 2 u_k) (fun _ => rfl) (fun _ => rfl) U]
          exact (WilsonHessianBakryEmery.contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 u_k)
            (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal
        have hLv_cont : Continuous (fun U => prodLangevinOp S
            (SUNHaarPoincareTensor.evalProdMvPoly v_k) U) := by
          rw [show (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly v_k) U) =
              fun U => WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb v_k) (prodMatrixVal U) from
              funext fun U => prodLangevinOp_eq_amb (hS2.of_le (by norm_num))
                (contDiff_evalProdMvPolyAmb 2 v_k) (fun _ => rfl) (fun _ => rfl) U]
          exact (WilsonHessianBakryEmery.contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 v_k)
            (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal
        have hL_add : ∀ U, prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly (v_k + u_k)) U =
            prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly v_k) U +
              prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u_k) U := by
          intro U
          rw [prodLangevinOp_eq_amb (S := S) (F := SUNHaarPoincareTensor.evalProdMvPoly (v_k + u_k))
                (hS2.of_le (by norm_num)) (contDiff_evalProdMvPolyAmb 2 (v_k + u_k))
                (fun _ => rfl) (fun _ => rfl) U,
              prodLangevinOp_eq_amb (S := S) (F := SUNHaarPoincareTensor.evalProdMvPoly v_k)
                (hS2.of_le (by norm_num)) (contDiff_evalProdMvPolyAmb 2 v_k)
                (fun _ => rfl) (fun _ => rfl) U,
              prodLangevinOp_eq_amb (S := S) (F := SUNHaarPoincareTensor.evalProdMvPoly u_k)
                (hS2.of_le (by norm_num)) (contDiff_evalProdMvPolyAmb 2 u_k)
                (fun _ => rfl) (fun _ => rfl) U]
          have hadd_amb : evalProdMvPolyAmb (v_k + u_k) =
              fun W => evalProdMvPolyAmb v_k W + evalProdMvPolyAmb u_k W := by
            funext W; simp [evalProdMvPolyAmb]
          rw [hadd_amb]
          have hD1 : ∀ (l : ι) (a : GellMannIndex N) (W : WilsonHessianBakryEmery.BoxMatSpace ι N),
              WilsonHessianBakryEmery.boxLeftDerivAmb l a
                (fun Z => evalProdMvPolyAmb v_k Z + evalProdMvPolyAmb u_k Z) W =
              WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb v_k) W +
                WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb u_k) W := fun l a W =>
            WilsonHessianBakryEmery.boxLeftDerivMatAmb_add l (gellMann N a)
              (contDiff_evalProdMvPolyAmb 1 v_k) (contDiff_evalProdMvPolyAmb 1 u_k) W
          have hD2 : ∀ (l : ι) (a : GellMannIndex N),
              WilsonHessianBakryEmery.boxLeftDerivAmb l a
                (WilsonHessianBakryEmery.boxLeftDerivAmb l a
                  (fun Z => evalProdMvPolyAmb v_k Z + evalProdMvPolyAmb u_k Z)) (prodMatrixVal U) =
              WilsonHessianBakryEmery.boxLeftDerivAmb l a
                (WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb v_k)) (prodMatrixVal U) +
              WilsonHessianBakryEmery.boxLeftDerivAmb l a
                (WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb u_k)) (prodMatrixVal U) := by
            intro l a
            rw [show WilsonHessianBakryEmery.boxLeftDerivAmb l a
                (fun Z => evalProdMvPolyAmb v_k Z + evalProdMvPolyAmb u_k Z) =
                fun Z => WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb v_k) Z +
                  WilsonHessianBakryEmery.boxLeftDerivAmb l a (evalProdMvPolyAmb u_k) Z from
                funext fun Z => hD1 l a Z]
            exact WilsonHessianBakryEmery.boxLeftDerivMatAmb_add l (gellMann N a)
              (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a (contDiff_evalProdMvPolyAmb 2 v_k) (by norm_num))
              (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a (contDiff_evalProdMvPolyAmb 2 u_k) (by norm_num))
              (prodMatrixVal U)
          unfold WilsonHessianBakryEmery.langevinAmb WilsonHessianBakryEmery.boxLaplacianAmb
            WilsonHessianBakryEmery.boxSingleLinkLapAmb WilsonHessianBakryEmery.boxGammaBilinAmb
          simp_rw [hD2, hD1, mul_add, Finset.sum_add_distrib]
          ring
        refine ⟨v_k + u_k, f_next, hfnext_cont, hfnext_mean, ?_, ?_⟩
        · have htel : (fun U => -prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly (v_k + u_k)) U -
              f U + f_next U) =
              fun U => (-prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly v_k) U - f U + f_k U) +
                (lam0 * SUNHaarPoincareTensor.evalProdMvPoly u_k U -
                  prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u_k) U - f_k U) := by
            funext U; rw [hL_add U]; dsimp only [f_next]; ring
          rw [htel]
          have h1c : Continuous (fun U => -prodLangevinOp S
              (SUNHaarPoincareTensor.evalProdMvPoly v_k) U - f U + f_k U) :=
            (hLv_cont.neg.sub hf).add hfk_cont
          have h2c : Continuous (fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly u_k U -
              prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u_k) U - f_k U) :=
            (hfnext_cont.sub hLu_cont).sub hfk_cont
          have htri := l2Norm_add_le (μ := μ)
            (SUNHaarPoincareTensor.integrable_of_continuous_prod (h1c.pow 2))
            (SUNHaarPoincareTensor.integrable_of_continuous_prod (h1c.mul h2c))
            (SUNHaarPoincareTensor.integrable_of_continuous_prod (h2c.pow 2))
          push_cast
          linarith [huk_approx]
        · have hcu := hcontr_poly u_k huk_mean
          have hstep_norm : l2Norm μ (fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly u_k U -
              prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u_k) U) ≤
              l2Norm μ f_k + δ := by
            have hadd : (fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly u_k U -
                prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u_k) U) =
                fun U => f_k U + (lam0 * SUNHaarPoincareTensor.evalProdMvPoly u_k U -
                  prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u_k) U - f_k U) := by
              funext U; ring
            rw [hadd]
            have h2c : Continuous (fun U => lam0 * SUNHaarPoincareTensor.evalProdMvPoly u_k U -
                prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly u_k) U - f_k U) :=
              (hfnext_cont.sub hLu_cont).sub hfk_cont
            have htri := l2Norm_add_le (μ := μ)
              (SUNHaarPoincareTensor.integrable_of_continuous_prod (hfk_cont.pow 2))
              (SUNHaarPoincareTensor.integrable_of_continuous_prod (hfk_cont.mul h2c))
              (SUNHaarPoincareTensor.integrable_of_continuous_prod (h2c.pow 2))
            linarith [huk_approx]
          have hfnext_le : l2Norm μ f_next ≤ q0 * (l2Norm μ f_k + δ) := by
            have hl : l2Norm μ f_next = lam0 * l2Norm μ (SUNHaarPoincareTensor.evalProdMvPoly u_k) := by
              dsimp only [f_next]
              rw [l2Norm_const_mul, abs_of_pos hlam0_pos]
            rw [hl]
            have hdiv : l2Norm μ (SUNHaarPoincareTensor.evalProdMvPoly u_k) ≤
                (lam0 + ρ_HS)⁻¹ * (l2Norm μ f_k + δ) := by
              have h1 := hcu.trans hstep_norm
              have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ lam0 + ρ_HS))
              rw [← mul_assoc, inv_mul_cancel₀ (by linarith : lam0 + ρ_HS ≠ 0), one_mul] at hmul
              exact hmul
            calc lam0 * l2Norm μ (SUNHaarPoincareTensor.evalProdMvPoly u_k)
                ≤ lam0 * ((lam0 + ρ_HS)⁻¹ * (l2Norm μ f_k + δ)) :=
                  mul_le_mul_of_nonneg_left hdiv hlam0_pos.le
              _ = q0 * (l2Norm μ f_k + δ) := by dsimp [q0]; ring
          have hgeom : q0 * ((q0 / (1 - q0)) * δ + δ) = (q0 / (1 - q0)) * δ := by
            have h1mq : 1 - q0 ≠ 0 := by linarith
            field_simp [h1mq]; ring
          calc l2Norm μ f_next
              ≤ q0 * (l2Norm μ f_k + δ) := hfnext_le
            _ ≤ q0 * (q0 ^ k * l2Norm μ f + (q0 / (1 - q0)) * δ + δ) :=
                mul_le_mul_of_nonneg_left (by linarith) hq0_pos.le
            _ = q0 ^ (k + 1) * l2Norm μ f + q0 * ((q0 / (1 - q0)) * δ + δ) := by
                rw [pow_succ']; ring
            _ = q0 ^ (k + 1) * l2Norm μ f + (q0 / (1 - q0)) * δ := by rw [hgeom]
  obtain ⟨v_K, f_K, hfK_cont, _, herr_K, hfK_norm⟩ := hiter K
  refine ⟨v_K, ?_⟩
  have hLvK_cont : Continuous (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly v_K) U) := by
    rw [show (fun U => prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly v_K) U) =
        fun U => WilsonHessianBakryEmery.langevinAmb S_amb (evalProdMvPolyAmb v_K) (prodMatrixVal U) from
        funext fun U => prodLangevinOp_eq_amb (hS2.of_le (by norm_num))
          (contDiff_evalProdMvPolyAmb 2 v_K) (fun _ => rfl) (fun _ => rfl) U]
    exact (WilsonHessianBakryEmery.contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 v_K)
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal
  have hsub_eq : (fun U => -prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly v_K) U - f U) =
      fun U => (-prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly v_K) U - f U + f_K U) - f_K U := by
    funext U; ring
  rw [hsub_eq]
  have h1c : Continuous (fun U => -prodLangevinOp S (SUNHaarPoincareTensor.evalProdMvPoly v_K) U -
      f U + f_K U) := (hLvK_cont.neg.sub hf).add hfK_cont
  have htri := l2Norm_sub_le (μ := μ)
    (SUNHaarPoincareTensor.integrable_of_continuous_prod (h1c.pow 2))
    (SUNHaarPoincareTensor.integrable_of_continuous_prod (h1c.mul hfK_cont))
    (SUNHaarPoincareTensor.integrable_of_continuous_prod (hfK_cont.pow 2))
  have hδ_bound : ((K : ℝ) + q0 / (1 - q0)) * δ < ε / 2 := by
    dsimp only [δ]
    have hlt : (K : ℝ) + q0 / (1 - q0) < denom := by dsimp [denom]; linarith
    calc ((K : ℝ) + q0 / (1 - q0)) * ((ε / 2) / denom)
        < denom * ((ε / 2) / denom) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = ε / 2 := by field_simp [hdenom_pos.ne']
  linarith

end PolynomialCoreDensity

/-! ## 4. Exact Non-Abelian Weighted Weitzenböck Identity on 1-Forms & Single-`d` Witten–Galerkin -/

section WeightedOneFormWittenGalerkin

/-- Intrinsic divergence `d^*_μ ψ = ∑_{l,a} (-D_{l,a} ψ_{l,a} + (D_{l,a} S) ψ_{l,a})` of a 1-form. -/
def oneFormDiv {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : (ι → SUN N) → ℝ) (ψ : ι → GellMannIndex N → (ι → SUN N) → ℝ)
    (U : ι → SUN N) : ℝ :=
  ∑ l : ι, ∑ a : GellMannIndex N, prodAdjDeriv S l a (ψ l a) U

/-- Intrinsic exterior derivative `(d₁ ψ)_{(l,a),(k,b)} = D_{l,a} ψ_{k,b} - D_{k,b} ψ_{l,a} + δ_{lk} ∑_c f_{abc} ψ_{l,c}`. -/
def oneFormCurl {N : ℕ} {ι : Type*} [DecidableEq ι]
    (ψ : ι → GellMannIndex N → (ι → SUN N) → ℝ)
    (l : ι) (a : GellMannIndex N) (k : ι) (b : GellMannIndex N) (U : ι → SUN N) : ℝ :=
  SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U -
  SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U +
  if l = k then ∑ c : GellMannIndex N, structureConst N a b c * ψ l c U else 0

/-- Link-only scalar weighting of a 1-form: `(W_ω ψ)_{l,a} = ω(l) ψ_{l,a}`. -/
def oneFormWeight {N : ℕ} {ι : Type*} (ω : ι → ℝ)
    (ψ : ι → GellMannIndex N → (ι → SUN N) → ℝ) :
    ι → GellMannIndex N → (ι → SUN N) → ℝ :=
  fun l a U => ω l * ψ l a U

/-- Unprojected symmetric Hodge–Witten bilinear form `Q₀(ψ, φ)` on 1-forms. -/
def wittenFormQ0 {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : (ι → SUN N) → ℝ) (ψ φ : ι → GellMannIndex N → (ι → SUN N) → ℝ) : ℝ :=
  (∫ U : ι → SUN N, oneFormDiv S ψ U * oneFormDiv S φ U ∂(gibbsMeasure S)) +
  (1 / 2 : ℝ) * ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
    ∫ U : ι → SUN N, oneFormCurl ψ l a k b U * oneFormCurl φ l a k b U ∂(gibbsMeasure S)

/-- Exterior derivative vanishes identically on gradients: `d₁(dv) = 0`. -/
lemma oneFormCurl_grad_eq_zero {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : (ι → SUN N) → ℝ} {v_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hv2 : ContDiff ℝ 2 v_amb) (hExtV : ∀ U, v U = v_amb (prodMatrixVal U))
    (l : ι) (a : GellMannIndex N) (k : ι) (b : GellMannIndex N) (U : ι → SUN N) :
    oneFormCurl (fun i c => SUNHaarPoincareTensor.prodDeriv i c v) l a k b U = 0 := by
  have hv1 : ContDiff ℝ 1 v_amb := hv2.of_le (by norm_num)
  have hDkb : SUNHaarPoincareTensor.prodDeriv l a (SUNHaarPoincareTensor.prodDeriv k b v) U =
      WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb k b v_amb) (prodMatrixVal U) :=
    prodDeriv_eq_amb l a (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb k b hv2 (by norm_num))
      (fun W => prodDeriv_eq_amb k b hv1 hExtV W) U
  have hDla : SUNHaarPoincareTensor.prodDeriv k b (SUNHaarPoincareTensor.prodDeriv l a v) U =
      WilsonHessianBakryEmery.boxLeftDerivAmb k b
        (WilsonHessianBakryEmery.boxLeftDerivAmb l a v_amb) (prodMatrixVal U) :=
    prodDeriv_eq_amb k b (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hv2 (by norm_num))
      (fun W => prodDeriv_eq_amb l a hv1 hExtV W) U
  unfold oneFormCurl
  rw [hDkb, hDla]
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte]
    rw [WilsonHessianBakryEmery.boxLeftDerivAmb_comm_same l a b hv2 (prodMatrixVal U)]
    have hsum : ∑ c : GellMannIndex N,
        structureConst N a b c * SUNHaarPoincareTensor.prodDeriv l c v U =
        ∑ c : GellMannIndex N,
          structureConst N a b c * WilsonHessianBakryEmery.boxLeftDerivAmb l c v_amb (prodMatrixVal U) :=
      Finset.sum_congr rfl fun c _ => by rw [prodDeriv_eq_amb l c hv1 hExtV U]
    rw [hsum]; ring
  · simp only [hlk, ↓reduceIte, add_zero]
    rw [WilsonHessianBakryEmery.boxLeftDerivAmb_comm_ne hlk a b hv2 (prodMatrixVal U), sub_self]

/-- Divergence of a gradient equals `-L_S v`: `d^*_μ(dv) = -L_S v`. -/
lemma oneFormDiv_grad_eq_neg_langevin {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S v : (ι → SUN N) → ℝ) (U : ι → SUN N) :
    oneFormDiv S (fun i c => SUNHaarPoincareTensor.prodDeriv i c v) U = -prodLangevinOp S v U := by
  unfold oneFormDiv prodAdjDeriv prodLangevinOp prodLaplacian prodGammaBilin
  simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- **Lemma 3.1 (Exact Commutator `[D_{l,a}, D_{k,b}^*]`)** on ambient `C²` functions. -/
lemma prodDeriv_prodAdjDeriv_eq {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S g : (ι → SUN N) → ℝ} {S_amb g_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hS2 : ContDiff ℝ 2 S_amb) (hg2 : ContDiff ℝ 2 g_amb)
    (hExtS : ∀ U, S U = S_amb (prodMatrixVal U)) (hExtG : ∀ U, g U = g_amb (prodMatrixVal U))
    (l : ι) (a : GellMannIndex N) (k : ι) (b : GellMannIndex N) (U : ι → SUN N) :
    SUNHaarPoincareTensor.prodDeriv l a (prodAdjDeriv S k b g) U =
      prodAdjDeriv S k b (SUNHaarPoincareTensor.prodDeriv l a g) U +
      WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * g U +
      if l = k then ∑ c : GellMannIndex N,
        structureConst N a b c * SUNHaarPoincareTensor.prodDeriv l c g U
      else 0 := by
  have hS1 : ContDiff ℝ 1 S_amb := hS2.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g_amb := hg2.of_le (by norm_num)
  have hDkb_g1 : ContDiff ℝ 1 (WilsonHessianBakryEmery.boxLeftDerivAmb k b g_amb) :=
    WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb k b hg2 (by norm_num)
  have hDkb_S1 : ContDiff ℝ 1 (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) :=
    WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb k b hS2 (by norm_num)
  have hDla_g1 : ContDiff ℝ 1 (WilsonHessianBakryEmery.boxLeftDerivAmb l a g_amb) :=
    WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hg2 (by norm_num)
  let adj_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ := fun W =>
    -WilsonHessianBakryEmery.boxLeftDerivAmb k b g_amb W +
      WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb W * g_amb W
  have hadj1 : ContDiff ℝ 1 adj_amb := hDkb_g1.neg.add (hDkb_S1.mul hg1)
  have hExtAdj : ∀ W, prodAdjDeriv S k b g W = adj_amb (prodMatrixVal W) := fun W => by
    unfold prodAdjDeriv
    rw [prodDeriv_eq_amb k b hg1 hExtG W, prodDeriv_eq_amb k b hS1 hExtS W, hExtG W]
  rw [prodDeriv_eq_amb l a hadj1 hExtAdj U]
  have hadj_eq : adj_amb = fun W =>
      (-1 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb k b g_amb W +
        WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb W * g_amb W := by
    funext W; dsimp only [adj_amb]; ring
  rw [hadj_eq]
  change WilsonHessianBakryEmery.boxLeftDerivMatAmb l (gellMann N a)
    (fun W => (-1 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb k b g_amb W +
      WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb W * g_amb W) (prodMatrixVal U) = _
  rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_add l (gellMann N a)
        (contDiff_const.mul hDkb_g1) (hDkb_S1.mul hg1) (prodMatrixVal U),
    WilsonHessianBakryEmery.boxLeftDerivMatAmb_const_mul l (gellMann N a) (-1) hDkb_g1 (prodMatrixVal U),
    WilsonHessianBakryEmery.boxLeftDerivMatAmb_mul l (gellMann N a) hDkb_S1 hg1 (prodMatrixVal U)]
  unfold prodAdjDeriv
  rw [prodDeriv_eq_amb k b hDla_g1 (fun W => prodDeriv_eq_amb l a hg1 hExtG W) U,
    prodDeriv_eq_amb k b hS1 hExtS U, prodDeriv_eq_amb l a hg1 hExtG U, hExtG U]
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte]
    have hcomm := WilsonHessianBakryEmery.boxLeftDerivAmb_comm_same l a b hg2 (prodMatrixVal U)
    have hsum : ∑ c : GellMannIndex N,
        structureConst N a b c * SUNHaarPoincareTensor.prodDeriv l c g U =
        ∑ c : GellMannIndex N,
          structureConst N a b c * WilsonHessianBakryEmery.boxLeftDerivAmb l c g_amb (prodMatrixVal U) :=
      Finset.sum_congr rfl fun c _ => by rw [prodDeriv_eq_amb l c hg1 hExtG U]
    rw [hsum]
    change (-1 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb l b g_amb) (prodMatrixVal U) +
      (WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb l b S_amb) (prodMatrixVal U) * g_amb (prodMatrixVal U) +
       WilsonHessianBakryEmery.boxLeftDerivAmb l b S_amb (prodMatrixVal U) *
        WilsonHessianBakryEmery.boxLeftDerivAmb l a g_amb (prodMatrixVal U)) = _
    linarith
  · simp only [hlk, ↓reduceIte, add_zero]
    have hcomm := WilsonHessianBakryEmery.boxLeftDerivAmb_comm_ne hlk a b hg2 (prodMatrixVal U)
    change (-1 : ℝ) * WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb k b g_amb) (prodMatrixVal U) +
      (WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * g_amb (prodMatrixVal U) +
       WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb (prodMatrixVal U) *
        WilsonHessianBakryEmery.boxLeftDerivAmb l a g_amb (prodMatrixVal U)) = _
    linarith

/-- Step 1 of Theorem 3.2: exact weighted divergence integral identity. -/
lemma weighted_oneFormDiv_integral_eq {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω : ι → ℝ) {S : (ι → SUN N) → ℝ} {S_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hS2 : ContDiff ℝ 2 S_amb) (hExtS : ∀ U, S U = S_amb (prodMatrixVal U))
    {ψ : ι → GellMannIndex N → (ι → SUN N) → ℝ}
    {ψ_amb : ι → GellMannIndex N → WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hψ2 : ∀ l a, ContDiff ℝ 2 (ψ_amb l a))
    (hExtψ : ∀ l a U, ψ l a U = ψ_amb l a (prodMatrixVal U)) :
    ∫ U : ι → SUN N, oneFormDiv S (oneFormWeight ω ψ) U * oneFormDiv S ψ U ∂(gibbsMeasure S) =
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ∫ U, ω l * (SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U *
          SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ∂(gibbsMeasure S)) +
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ∫ U, ω l * (ψ l a U * (WilsonHessianBakryEmery.boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * ψ k b U))
          ∂(gibbsMeasure S)) +
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ∫ U, ω l * structureConst N a b c *
          (ψ l a U * SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U) ∂(gibbsMeasure S)) := by
  have hS1 : ContDiff ℝ 1 S_amb := hS2.of_le (by norm_num)
  have hS_c1 : IsProdC1 N S := isProdC1_of_amb hS1 hExtS
  haveI : IsProbabilityMeasure (gibbsMeasure S) := gibbsMeasure_isProbability hS_c1.1
  have hψ_c1 : ∀ l a, IsProdC1 N (ψ l a) := fun l a =>
    isProdC1_of_amb ((hψ2 l a).of_le (by norm_num)) (hExtψ l a)
  have hAdj_amb : ∀ k b, ∃ F_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ,
      ContDiff ℝ 1 F_amb ∧ ∀ U, prodAdjDeriv S k b (ψ k b) U = F_amb (prodMatrixVal U) := by
    intro k b
    refine ⟨fun W => -WilsonHessianBakryEmery.boxLeftDerivAmb k b (ψ_amb k b) W +
        WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb W * ψ_amb k b W,
      (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb k b (hψ2 k b) (by norm_num)).neg.add
        ((WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb k b hS2 (by norm_num)).mul
          ((hψ2 k b).of_le (by norm_num))), fun U => ?_⟩
    unfold prodAdjDeriv
    rw [prodDeriv_eq_amb k b ((hψ2 k b).of_le (by norm_num)) (hExtψ k b) U,
      prodDeriv_eq_amb k b hS1 hExtS U, hExtψ k b U]
  have hAdj_c1 : ∀ k b, IsProdC1 N (prodAdjDeriv S k b (ψ k b)) := fun k b => by
    obtain ⟨F, hF1, hExt⟩ := hAdj_amb k b
    exact isProdC1_of_amb hF1 hExt
  have hWadj : ∀ l a U, prodAdjDeriv S l a (oneFormWeight ω ψ l a) U =
      ω l * prodAdjDeriv S l a (ψ l a) U := by
    intro l a U
    unfold prodAdjDeriv oneFormWeight
    have hD : SUNHaarPoincareTensor.prodDeriv l a (fun W => ω l * ψ l a W) U =
        ω l * SUNHaarPoincareTensor.prodDeriv l a (ψ l a) U := by
      have hc : ContDiff ℝ 1 (fun W => ω l * ψ_amb l a W) :=
        contDiff_const.mul ((hψ2 l a).of_le (by norm_num))
      rw [prodDeriv_eq_amb l a hc (fun W => by simp [hExtψ l a W]) U,
        prodDeriv_eq_amb l a ((hψ2 l a).of_le (by norm_num)) (hExtψ l a) U]
      exact WilsonHessianBakryEmery.boxLeftDerivMatAmb_const_mul l (gellMann N a) (ω l)
        ((hψ2 l a).of_le (by norm_num)) (prodMatrixVal U)
    rw [hD]; ring
  have hdiv_expand : (fun U => oneFormDiv S (oneFormWeight ω ψ) U * oneFormDiv S ψ U) =
      fun U => ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ω l * (prodAdjDeriv S l a (ψ l a) U * prodAdjDeriv S k b (ψ k b) U) := by
    funext U
    unfold oneFormDiv
    simp_rw [hWadj, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hdiv_expand]
  have hint_prod : ∀ l a k b, Integrable (fun U =>
      ω l * (prodAdjDeriv S l a (ψ l a) U * prodAdjDeriv S k b (ψ k b) U)) (gibbsMeasure S) :=
    fun l a k b => SUNHaarPoincareTensor.integrable_of_continuous_prod
      (continuous_const.mul ((hAdj_c1 l a).1.mul (hAdj_c1 k b).1))
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => hint_prod l a k b]
  simp_rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun b _ => hint_prod _ a k b,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => hint_prod _ _ k b,
    integral_finsetSum _ fun b _ => hint_prod _ _ _ b]
  -- Evaluate each `(l,a,k,b)` term via two IBPs + Lemma 3.1
  have hterm : ∀ l a k b,
      ∫ U, ω l * (prodAdjDeriv S l a (ψ l a) U * prodAdjDeriv S k b (ψ k b) U) ∂(gibbsMeasure S) =
      (∫ U, ω l * (SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U *
          SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ∂(gibbsMeasure S)) +
      (∫ U, ω l * (ψ l a U * (WilsonHessianBakryEmery.boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * ψ k b U))
          ∂(gibbsMeasure S)) +
      if l = k then ∑ c : GellMannIndex N,
        ∫ U, ω l * structureConst N a b c *
          (ψ l a U * SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U) ∂(gibbsMeasure S)
      else 0 := by
    intro l a k b
    rw [integral_const_mul]
    have hibp1 : ∫ U, prodAdjDeriv S l a (ψ l a) U * prodAdjDeriv S k b (ψ k b) U ∂(gibbsMeasure S) =
        ∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a (prodAdjDeriv S k b (ψ k b)) U
          ∂(gibbsMeasure S) := by
      have h1 := integral_gibbs_prodDeriv_mul hS_c1 l a (hAdj_c1 k b) (hψ_c1 l a)
      have hcomm1 : (fun U => prodAdjDeriv S l a (ψ l a) U * prodAdjDeriv S k b (ψ k b) U) =
          fun U => prodAdjDeriv S k b (ψ k b) U * prodAdjDeriv S l a (ψ l a) U :=
        funext fun U => mul_comm _ _
      have hcomm2 : (fun U => SUNHaarPoincareTensor.prodDeriv l a (prodAdjDeriv S k b (ψ k b)) U *
            ψ l a U) =
          fun U => ψ l a U * SUNHaarPoincareTensor.prodDeriv l a (prodAdjDeriv S k b (ψ k b)) U :=
        funext fun U => mul_comm _ _
      rw [hcomm1, ← h1, hcomm2]
    rw [hibp1]
    simp_rw [prodDeriv_prodAdjDeriv_eq hS2 (hψ2 k b) hExtS (hExtψ k b) l a k b]
    have hD_kb_c1 : IsProdC1 N (SUNHaarPoincareTensor.prodDeriv l a (ψ k b)) :=
      isProdC1_of_amb (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a (hψ2 k b) (by norm_num))
        (fun U => prodDeriv_eq_amb l a ((hψ2 k b).of_le (by norm_num)) (hExtψ k b) U)
    have hibp2 := integral_gibbs_prodDeriv_mul hS_c1 k b (hψ_c1 l a) hD_kb_c1
    have hcont_t1 : Continuous (fun U => ψ l a U *
        prodAdjDeriv S k b (SUNHaarPoincareTensor.prodDeriv l a (ψ k b)) U) :=
      (hψ_c1 l a).1.mul (((hD_kb_c1.2 k b).1.neg).add ((hS_c1.2 k b).1.mul hD_kb_c1.1))
    have hcont_t2 : Continuous (fun U => ψ l a U *
        (WilsonHessianBakryEmery.boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * ψ k b U)) := by
      have hH_cont : Continuous (fun U => WilsonHessianBakryEmery.boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U)) :=
        (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb k b hS2 (by norm_num))
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.comp continuous_prodMatrixVal
      exact (hψ_c1 l a).1.mul (hH_cont.mul (hψ_c1 k b).1)
    have hcont_t3 : Continuous (fun U => ψ l a U *
        if l = k then ∑ c : GellMannIndex N,
          structureConst N a b c * SUNHaarPoincareTensor.prodDeriv l c (ψ k b) U else 0) := by
      by_cases hlk : l = k
      · simp only [hlk, ↓reduceIte]
        exact (hψ_c1 k a).1.mul (continuous_finsetSum _ fun c _ =>
          continuous_const.mul ((hψ_c1 k b).2 k c).1)
      · simp only [hlk, ↓reduceIte, mul_zero]; exact continuous_const
    have hsplit : (fun U => ψ l a U *
          (prodAdjDeriv S k b (SUNHaarPoincareTensor.prodDeriv l a (ψ k b)) U +
            WilsonHessianBakryEmery.boxLeftDerivAmb l a
              (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * ψ k b U +
            if l = k then ∑ c : GellMannIndex N,
              structureConst N a b c * SUNHaarPoincareTensor.prodDeriv l c (ψ k b) U else 0)) =
        fun U => (ψ l a U * prodAdjDeriv S k b (SUNHaarPoincareTensor.prodDeriv l a (ψ k b)) U +
          ψ l a U * (WilsonHessianBakryEmery.boxLeftDerivAmb l a
            (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * ψ k b U)) +
          ψ l a U * (if l = k then ∑ c : GellMannIndex N,
            structureConst N a b c * SUNHaarPoincareTensor.prodDeriv l c (ψ k b) U else 0) := by
      funext U; ring
    have hi1 : Integrable (fun U =>
        ψ l a U * prodAdjDeriv S k b (SUNHaarPoincareTensor.prodDeriv l a (ψ k b)) U) (gibbsMeasure S) :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod hcont_t1
    have hi2 : Integrable (fun U =>
        ψ l a U * (WilsonHessianBakryEmery.boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * ψ k b U)) (gibbsMeasure S) :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod hcont_t2
    have hi12 : Integrable (fun U =>
        ψ l a U * prodAdjDeriv S k b (SUNHaarPoincareTensor.prodDeriv l a (ψ k b)) U +
        ψ l a U * (WilsonHessianBakryEmery.boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * ψ k b U)) (gibbsMeasure S) :=
      hi1.add hi2
    have hi3 : Integrable (fun U => ψ l a U * (if l = k then ∑ c : GellMannIndex N,
        structureConst N a b c * SUNHaarPoincareTensor.prodDeriv l c (ψ k b) U else 0)) (gibbsMeasure S) :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod hcont_t3
    rw [hsplit, integral_add hi12 hi3, integral_add hi1 hi2,
      ← hibp2, mul_add, mul_add, ← integral_const_mul, ← integral_const_mul]
    congr 1
    by_cases hlk : l = k
    · subst hlk
      simp only [↓reduceIte]
      simp_rw [Finset.mul_sum]
      have hic : ∀ c : GellMannIndex N, Integrable
          (fun U => ψ l a U * (structureConst N a b c * SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U))
          (gibbsMeasure S) := fun c =>
        SUNHaarPoincareTensor.integrable_of_continuous_prod
          ((hψ_c1 l a).1.mul (continuous_const.mul ((hψ_c1 l b).2 l c).1))
      rw [integral_finsetSum _ fun c _ => hic c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun U => by ring)
    · simp [hlk]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  -- Collapse the `if l = k` sum over `k`
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp

/-- Pointwise algebraic identity for the weighted exterior-derivative sum `(1/2) ∑ (d₁(W_ω ψ)) (d₁ ψ)`
    plus the Levi-Civita square completion. -/
lemma pointwise_weighted_curl_algebra {N : ℕ} (hN : 1 ≤ N) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ω : ι → ℝ) (X : ι → GellMannIndex N → ι → GellMannIndex N → ℝ)
    (v : ι → GellMannIndex N → ℝ) :
    (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ω l * (X k b l a * X l a k b)) +
    (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * structureConst N a b c * (v l a * X l c l b)) +
    (1 / 2 : ℝ) * (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
      (ω k * X l a k b - ω l * X k b l a +
        if l = k then ω l * ∑ c : GellMannIndex N, structureConst N a b c * v l c else 0) *
      (X l a k b - X k b l a +
        if l = k then ∑ c : GellMannIndex N, structureConst N a b c * v l c else 0)) =
    (∑ l : ι, ∑ k : ι, if l ≠ k then
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) +
    (∑ l : ι, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * (X l c l b - (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * v l a) ^ 2) +
    ((N : ℝ) / 4) * (∑ l : ι, ∑ a : GellMannIndex N, ω l * (v l a) ^ 2) := by
  let F : ι → GellMannIndex N → GellMannIndex N → ℝ :=
    fun l a b => ∑ c : GellMannIndex N, structureConst N a b c * v l c
  have hF_anti : ∀ l a b, F l b a = -F l a b := fun l a b => by
    dsimp only [F]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [structureConst_antisymm_left]; ring
  -- Expand the curl product into XX + XF + FF
  have hcurl_split :
      (1 / 2 : ℝ) * (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        (ω k * X l a k b - ω l * X k b l a + if l = k then ω l * F l a b else 0) *
        (X l a k b - X k b l a + if l = k then F l a b else 0)) =
      (1 / 2 : ℝ) * (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        (ω k * X l a k b - ω l * X k b l a) * (X l a k b - X k b l a)) +
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        ω l * (X l a l b - X l b l a) * F l a b) +
      (1 / 2 : ℝ) * (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        ω l * (F l a b) ^ 2) := by
    have hpt : ∀ l a k b,
        (ω k * X l a k b - ω l * X k b l a + if l = k then ω l * F l a b else 0) *
        (X l a k b - X k b l a + if l = k then F l a b else 0) =
        (ω k * X l a k b - ω l * X k b l a) * (X l a k b - X k b l a) +
        (if l = k then 2 * (ω l * (X l a l b - X l b l a) * F l a b) else 0) +
        (if l = k then ω l * (F l a b) ^ 2 else 0) := by
      intro l a k b
      by_cases hlk : l = k
      · subst hlk; simp only [↓reduceIte]; ring
      · simp only [hlk, ↓reduceIte, add_zero]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hXF : ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        (if l = k then 2 * (ω l * (X l a l b - X l b l a) * F l a b) else 0) =
        2 * ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          ω l * (X l a l b - X l b l a) * F l a b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by simp
    have hFF : ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        (if l = k then ω l * (F l a b) ^ 2 else 0) =
        ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * (F l a b) ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => by simp
    rw [hXF, hFF]; ring
  -- Part 1: XX sum via index swap `(l, a) ↔ (k, b)`
  have hXX : (1 / 2 : ℝ) * (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        (ω k * X l a k b - ω l * X k b l a) * (X l a k b - X k b l a)) =
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2) -
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ω l * (X k b l a * X l a k b)) := by
    have hexp : ∀ l a k b,
        (ω k * X l a k b - ω l * X k b l a) * (X l a k b - X k b l a) =
        ω k * (X l a k b) ^ 2 + ω l * (X k b l a) ^ 2 -
        ω k * (X l a k b * X k b l a) - ω l * (X k b l a * X l a k b) := fun _ _ _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hswap1 : (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ω l * (X k b l a) ^ 2) =
        ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 := by
      calc (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N, ω l * (X k b l a) ^ 2)
          = ∑ l : ι, ∑ k : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * (X k b l a) ^ 2 :=
            Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ k : ι, ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * (X k b l a) ^ 2 :=
            Finset.sum_comm
        _ = ∑ k : ι, ∑ l : ι, ∑ b : GellMannIndex N, ∑ a : GellMannIndex N, ω l * (X k b l a) ^ 2 :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N, ω l * (X k b l a) ^ 2 :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
    have hswap2 : (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ω k * (X l a k b * X k b l a)) =
        ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ω l * (X k b l a * X l a k b) := by
      calc (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
              ω k * (X l a k b * X k b l a))
          = ∑ l : ι, ∑ k : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              ω k * (X l a k b * X k b l a) :=
            Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ k : ι, ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              ω k * (X l a k b * X k b l a) :=
            Finset.sum_comm
        _ = ∑ k : ι, ∑ l : ι, ∑ b : GellMannIndex N, ∑ a : GellMannIndex N,
              ω k * (X l a k b * X k b l a) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N,
              ω k * (X l a k b * X k b l a) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [hswap1, hswap2]; ring
  -- Part 2: XF sum = `-2 ∑ ω_l f_{abc} v_{l,a} X_{l,c,l,b}`
  have hXF_eq : (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        ω l * (X l a l b - X l b l a) * F l a b) =
      -2 * (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * structureConst N a b c * (v l a * X l c l b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsub : (∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          ω l * (X l a l b - X l b l a) * F l a b) =
        2 * ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * X l a l b * F l a b := by
      have h1 : ∀ a b, ω l * (X l a l b - X l b l a) * F l a b =
          ω l * X l a l b * F l a b - ω l * X l b l a * F l a b := fun _ _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib]
      have hswap : (∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * X l b l a * F l a b) =
          -(∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * X l a l b * F l a b) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hF_anti l b a]; ring
      rw [hswap]; ring
    rw [hsub]
    have hrelabel : (∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * X l a l b * F l a b) =
        -(∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c * (v l a * X l c l b)) := by
      dsimp only [F]
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [structureConst_swap_outer N a b c]; ring
    rw [hrelabel]; ring
  -- Part 3: FF sum = `(N / 2) ∑ ω_l v_{l,a}^2` via `killingForm_gellMann`
  have hFF_eq : (1 / 2 : ℝ) * (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        ω l * (F l a b) ^ 2) =
      ((N : ℝ) / 2) * (∑ l : ι, ∑ c : GellMannIndex N, ω l * (v l c) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hinner : (∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω l * (F l a b) ^ 2) =
        (N : ℝ) * ∑ c : GellMannIndex N, ω l * (v l c) ^ 2 := by
      have hexp : ∀ a b, ω l * (F l a b) ^ 2 =
          ∑ c : GellMannIndex N, ∑ d : GellMannIndex N,
            (structureConst N a b c * structureConst N a b d) * (ω l * v l c * v l d) := by
        intro a b
        dsimp only [F]
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      simp_rw [hexp]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext c; arg 2; ext a; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext c; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, killingForm_gellMann hN]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hinner]; ring
  -- Part 4: Split `∑ ω_k X^2` into `l ≠ k` and `l = k`, and expand the Levi-Civita square
  have hsplit_X : (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ω k * (X l a k b) ^ 2) =
      (∑ l : ι, ∑ k : ι, if l ≠ k then
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) +
      (∑ l : ι, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ω l * (X l c l b) ^ 2) := by
    have hreord : (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ω k * (X l a k b) ^ 2) =
        ∑ l : ι, ∑ k : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 :=
      Finset.sum_congr rfl fun l _ => Finset.sum_comm
    rw [hreord]
    have hite : ∀ l k,
        (∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2) =
        (if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) +
        (if l = k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) := by
      intro l k; by_cases hlk : l = k <;> simp [hlk]
    have hsplit2 : (∑ l : ι, ∑ k : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2) =
        (∑ l : ι, ∑ k : ι, if l ≠ k then
          ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) +
        (∑ l : ι, ∑ k : ι, if l = k then
          ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ω k * (X l a k b) ^ 2 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => hite l k
    rw [hsplit2]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_comm
  have hLC : ∀ l : ι,
      (∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * (X l c l b - (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * v l a) ^ 2) =
      (∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ω l * (X l c l b) ^ 2) -
      (∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * structureConst N a b c * (v l a * X l c l b)) +
      ((N : ℝ) / 4) * (∑ a : GellMannIndex N, ω l * (v l a) ^ 2) := by
    intro l
    have hexp : ∀ b c,
        ω l * (X l c l b - (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * v l a) ^ 2 =
        ω l * (X l c l b) ^ 2 -
        (∑ a : GellMannIndex N, ω l * structureConst N a b c * (v l a * X l c l b)) +
        (1 / 4 : ℝ) * (∑ a : GellMannIndex N, ∑ d : GellMannIndex N,
          (structureConst N b c a * structureConst N b c d) * (ω l * v l a * v l d)) := by
      intro b c
      rw [sub_sq, mul_add, mul_sub, mul_pow]
      have hmid : ω l * (2 * X l c l b * ((1 / 2 : ℝ) * ∑ a : GellMannIndex N,
          structureConst N a b c * v l a)) =
          ∑ a : GellMannIndex N, ω l * structureConst N a b c * (v l a * X l c l b) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hsq : ω l * ((1 / 2 : ℝ) ^ 2 * (∑ a : GellMannIndex N, structureConst N a b c * v l a) ^ 2) =
          (1 / 4 : ℝ) * ∑ a : GellMannIndex N, ∑ d : GellMannIndex N,
            (structureConst N b c a * structureConst N b c d) * (ω l * v l a * v l d) := by
        rw [sq (∑ a : GellMannIndex N, structureConst N a b c * v l a)]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        rw [structureConst_cyclic N a b c, structureConst_cyclic N d b c]
        ring
      rw [hmid, hsq]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hmid_swap : (∑ b : GellMannIndex N, ∑ c : GellMannIndex N, ∑ a : GellMannIndex N,
        ω l * structureConst N a b c * (v l a * X l c l b)) =
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c * (v l a * X l c l b) := by
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have hlast : (∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        (1 / 4 : ℝ) * ∑ a : GellMannIndex N, ∑ d : GellMannIndex N,
          (structureConst N b c a * structureConst N b c d) * (ω l * v l a * v l d)) =
        ((N : ℝ) / 4) * ∑ a : GellMannIndex N, ω l * (v l a) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      conv_lhs =>
        arg 2; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs => arg 2; arg 2; ext a; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, killingForm_gellMann hN]
      have hr : ((N : ℝ) / 4) * (ω l * ∑ a : GellMannIndex N, (v l a) ^ 2) =
          ∑ a : GellMannIndex N, ((N : ℝ) / 4) * (ω l * (v l a) ^ 2) := by
        simp only [Finset.mul_sum]
      rw [Finset.mul_sum, hr]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hmid_swap, hlast]
  rw [hcurl_split, hXX, hXF_eq, hFF_eq, hsplit_X]
  simp_rw [hLC, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma integral_sum4 {α β γ δ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (s₄ : Finset δ)
    (f : α → β → γ → δ → Ω → ℝ)
    (hf : ∀ a ∈ s₁, ∀ b ∈ s₂, ∀ c ∈ s₃, ∀ d ∈ s₄, Integrable (f a b c d) μ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∫ x, f a b c d x ∂μ =
      ∫ x, ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d x ∂μ := by
  rw [integral_finsetSum s₁ fun a ha => integrable_finsetSum s₂ fun b hb =>
    integrable_finsetSum s₃ fun c hc => integrable_finsetSum s₄ fun d hd => hf a ha b hb c hc d hd]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [integral_finsetSum s₂ fun b hb => integrable_finsetSum s₃ fun c hc =>
    integrable_finsetSum s₄ fun d hd => hf a ha b hb c hc d hd]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [integral_finsetSum s₃ fun c hc => integrable_finsetSum s₄ fun d hd => hf a ha b hb c hc d hd]
  refine Finset.sum_congr rfl fun c hc => ?_
  exact (integral_finsetSum s₄ fun d hd => hf a ha b hb c hc d hd).symm

set_option maxHeartbeats 800000 in
/-- **Theorem 3.2 (Exact Weighted Weitzenböck Identity on 1-Forms on `ι → SU(N)`)**:
    for any link-only weight `ω : ι → ℝ`, `C²` potential `S`, and `C²` 1-form `ψ`,
    `Q₀(W_ω ψ, ψ)` decomposes with zero error into two nonnegative squares + `(N/4) ∑ ω_l ‖ψ_{l,a}‖²`
    + the weighted Hessian form of `S`. -/
theorem weighted_oneForm_weitzenbock_eq {N : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → ℝ)
    {S : (ι → SUN N) → ℝ} {S_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hS2 : ContDiff ℝ 2 S_amb) (hExtS : ∀ U, S U = S_amb (prodMatrixVal U))
    {ψ : ι → GellMannIndex N → (ι → SUN N) → ℝ}
    {ψ_amb : ι → GellMannIndex N → WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hψ2 : ∀ l a, ContDiff ℝ 2 (ψ_amb l a))
    (hExtψ : ∀ l a U, ψ l a U = ψ_amb l a (prodMatrixVal U)) :
    wittenFormQ0 S (oneFormWeight ω ψ) ψ =
      (∫ U : ι → SUN N,
        ((∑ l : ι, ∑ k : ι, if l ≠ k then
            ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              ω k * (SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ^ 2 else 0) +
         (∑ l : ι, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
            ω l * (SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U -
              (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a U) ^ 2))
        ∂(gibbsMeasure S)) +
      ((N : ℝ) / 4) * (∑ l : ι, ∑ a : GellMannIndex N,
        ω l * ∫ U : ι → SUN N, (ψ l a U) ^ 2 ∂(gibbsMeasure S)) +
      ∫ U : ι → SUN N,
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ω l * ψ l a U * ψ k b U *
            WilsonHessianBakryEmery.boxLeftDerivAmb l a
              (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U))
        ∂(gibbsMeasure S) := by
  have hS_c1 : IsProdC1 N S := isProdC1_of_amb (hS2.of_le (by norm_num)) hExtS
  haveI : IsProbabilityMeasure (gibbsMeasure S) := gibbsMeasure_isProbability hS_c1.1
  have hψ_c1 : ∀ l a, IsProdC1 N (ψ l a) := fun l a =>
    isProdC1_of_amb ((hψ2 l a).of_le (by norm_num)) (hExtψ l a)
  have hD_w : ∀ l a k b U,
      SUNHaarPoincareTensor.prodDeriv l a (oneFormWeight ω ψ k b) U =
        ω k * SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U := by
    intro l a k b U
    unfold oneFormWeight
    have hc : ContDiff ℝ 1 (fun W => ω k * ψ_amb k b W) :=
      contDiff_const.mul ((hψ2 k b).of_le (by norm_num))
    rw [prodDeriv_eq_amb l a hc (fun W => by simp [hExtψ k b W]) U,
      prodDeriv_eq_amb l a ((hψ2 k b).of_le (by norm_num)) (hExtψ k b) U]
    exact WilsonHessianBakryEmery.boxLeftDerivMatAmb_const_mul l (gellMann N a) (ω k)
      ((hψ2 k b).of_le (by norm_num)) (prodMatrixVal U)
  have hcurl_w : ∀ l a k b U,
      oneFormCurl (oneFormWeight ω ψ) l a k b U =
        ω k * SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U -
        ω l * SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U +
        if l = k then ω l * ∑ c : GellMannIndex N, structureConst N a b c * ψ l c U else 0 := by
    intro l a k b U
    unfold oneFormCurl
    rw [hD_w l a k b U, hD_w k b l a U]
    by_cases hlk : l = k
    · subst hlk; simp only [↓reduceIte, oneFormWeight, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by ring
    · simp [hlk]
  have hcurl_cont : ∀ l a k b,
      Continuous (fun U => oneFormCurl (oneFormWeight ω ψ) l a k b U * oneFormCurl ψ l a k b U) := by
    intro l a k b
    have hc1 : Continuous (oneFormCurl (oneFormWeight ω ψ) l a k b) := by
      have heq : oneFormCurl (oneFormWeight ω ψ) l a k b = fun U =>
          ω k * SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U -
          ω l * SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U +
          if l = k then ω l * ∑ c : GellMannIndex N, structureConst N a b c * ψ l c U else 0 :=
        funext fun U => hcurl_w l a k b U
      rw [heq]
      refine ((continuous_const.mul ((hψ_c1 k b).2 l a).1).sub
        (continuous_const.mul ((hψ_c1 l a).2 k b).1)).add ?_
      by_cases hlk : l = k
      · subst hlk; simp only [↓reduceIte]
        exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
          continuous_const.mul (hψ_c1 l c).1)
      · simp only [hlk, ↓reduceIte]; exact continuous_const
    have hc2 : Continuous (oneFormCurl ψ l a k b) := by
      unfold oneFormCurl
      refine (((hψ_c1 k b).2 l a).1.sub ((hψ_c1 l a).2 k b).1).add ?_
      by_cases hlk : l = k
      · subst hlk; simp only [↓reduceIte]
        exact continuous_finsetSum _ fun c _ => continuous_const.mul (hψ_c1 l c).1
      · simp only [hlk, ↓reduceIte]; exact continuous_const
    exact hc1.mul hc2
  -- Assemble both sides under one integral and apply `pointwise_weighted_curl_algebra`
  unfold wittenFormQ0
  rw [weighted_oneFormDiv_integral_eq ω hS2 hExtS hψ2 hExtψ]
  have h1_int : ∀ l a k b, Integrable (fun U =>
      ω l * (SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U *
        SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U)) (gibbsMeasure S) := fun l a k b =>
    SUNHaarPoincareTensor.integrable_of_continuous_prod
      (continuous_const.mul (((hψ_c1 l a).2 k b).1.mul ((hψ_c1 k b).2 l a).1))
  have h2_int : ∀ l a k b, Integrable (fun U =>
      ω l * (ψ l a U * (WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * ψ k b U)))
      (gibbsMeasure S) := fun l a k b =>
    SUNHaarPoincareTensor.integrable_of_continuous_prod
      (continuous_const.mul ((hψ_c1 l a).1.mul
        (((WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a
          (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb k b hS2 (by norm_num))
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.comp continuous_prodMatrixVal).mul
          (hψ_c1 k b).1)))
  have h3_int : ∀ l a b c, Integrable (fun U =>
      ω l * structureConst N a b c *
        (ψ l a U * SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U)) (gibbsMeasure S) := fun l a b c =>
    SUNHaarPoincareTensor.integrable_of_continuous_prod
      (continuous_const.mul ((hψ_c1 l a).1.mul ((hψ_c1 l b).2 l c).1))
  have hcurl_int : ∀ l a k b, Integrable (fun U =>
      oneFormCurl (oneFormWeight ω ψ) l a k b U * oneFormCurl ψ l a k b U) (gibbsMeasure S) :=
    fun l a k b => SUNHaarPoincareTensor.integrable_of_continuous_prod (hcurl_cont l a k b)
  have hsum1 : (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
      ∫ U, ω l * (SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U *
        SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ∂(gibbsMeasure S)) =
      ∫ U, ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ω l * (SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U *
          SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ∂(gibbsMeasure S) :=
    integral_sum4 _ _ _ _ _ fun l _ a _ k _ b _ => h1_int l a k b
  have hsum2 : (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
      ∫ U, ω l * (ψ l a U * (WilsonHessianBakryEmery.boxLeftDerivAmb l a
        (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U) * ψ k b U))
        ∂(gibbsMeasure S)) =
      ∫ U, ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ω l * ψ l a U * ψ k b U *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a
            (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U)
        ∂(gibbsMeasure S) := by
    rw [integral_sum4 _ _ _ _ _ fun l _ a _ k _ b _ => h2_int l a k b]
    refine integral_congr_ae (Eventually.of_forall fun U =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring)
  have hsum3 : (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
      ∫ U, ω l * structureConst N a b c *
        (ψ l a U * SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U) ∂(gibbsMeasure S)) =
      ∫ U, ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
        ω l * structureConst N a b c *
          (ψ l a U * SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U) ∂(gibbsMeasure S) :=
    integral_sum4 _ _ _ _ _ fun l _ a _ b _ c _ => h3_int l a b c
  have hsum4 : (1 / 2 : ℝ) * (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
      ∫ U, oneFormCurl (oneFormWeight ω ψ) l a k b U * oneFormCurl ψ l a k b U ∂(gibbsMeasure S)) =
      ∫ U, (1 / 2 : ℝ) * ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        oneFormCurl (oneFormWeight ω ψ) l a k b U * oneFormCurl ψ l a k b U ∂(gibbsMeasure S) := by
    rw [integral_const_mul, integral_sum4 _ _ _ _ _ fun l _ a _ k _ b _ => hcurl_int l a k b]
  have hsum_ricci : ((N : ℝ) / 4) * (∑ l : ι, ∑ a : GellMannIndex N,
      ω l * ∫ U, (ψ l a U) ^ 2 ∂(gibbsMeasure S)) =
      ∫ U, ((N : ℝ) / 4) * (∑ l : ι, ∑ a : GellMannIndex N, ω l * (ψ l a U) ^ 2)
        ∂(gibbsMeasure S) := by
    have hint_r : ∀ l a, Integrable (fun U => ω l * (ψ l a U) ^ 2) (gibbsMeasure S) := fun l a =>
      SUNHaarPoincareTensor.integrable_of_continuous_prod
        (continuous_const.mul ((hψ_c1 l a).1.pow 2))
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_r l a]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun a _ => hint_r l a]
    refine Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
  rw [hsum1, hsum2, hsum3, hsum4, hsum_ricci]
  have hcomb_lhs :
      (∫ U, ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ω l * (SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U *
            SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ∂(gibbsMeasure S)) +
      (∫ U, ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c *
            (ψ l a U * SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U) ∂(gibbsMeasure S)) +
      (∫ U, (1 / 2 : ℝ) * ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          oneFormCurl (oneFormWeight ω ψ) l a k b U * oneFormCurl ψ l a k b U ∂(gibbsMeasure S)) =
      (∫ U,
        ((∑ l : ι, ∑ k : ι, if l ≠ k then
            ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              ω k * (SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ^ 2 else 0) +
         (∑ l : ι, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
            ω l * (SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U -
              (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a U) ^ 2))
        ∂(gibbsMeasure S)) +
      (∫ U, ((N : ℝ) / 4) * (∑ l : ι, ∑ a : GellMannIndex N, ω l * (ψ l a U) ^ 2)
        ∂(gibbsMeasure S)) := by
    have hi1 : Integrable (fun U => ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ω l * (SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U *
          SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U)) (gibbsMeasure S) :=
      integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => h1_int l a k b
    have hi3 : Integrable (fun U => ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        ∑ c : GellMannIndex N, ω l * structureConst N a b c *
          (ψ l a U * SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U)) (gibbsMeasure S) :=
      integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => h3_int l a b c
    have hi4 : Integrable (fun U => (1 / 2 : ℝ) * ∑ l : ι, ∑ a : GellMannIndex N,
        ∑ k : ι, ∑ b : GellMannIndex N,
        oneFormCurl (oneFormWeight ω ψ) l a k b U * oneFormCurl ψ l a k b U) (gibbsMeasure S) :=
      (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun b _ => hcurl_int l a k b).const_mul _
    have hir1 : Integrable (fun U =>
        (∑ l : ι, ∑ k : ι, if l ≠ k then
            ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              ω k * (SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ^ 2 else 0) +
         (∑ l : ι, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
            ω l * (SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U -
              (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a U) ^ 2))
        (gibbsMeasure S) := by
      refine SUNHaarPoincareTensor.integrable_of_continuous_prod (Continuous.add ?_ ?_)
      · exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ => by
          by_cases hlk : l ≠ k
          · rw [show (fun U => if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
                ω k * (SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ^ 2 else 0) =
                fun U => ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
                  ω k * (SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ^ 2 from
                funext fun _ => if_pos hlk]
            exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
              continuous_const.mul (((hψ_c1 k b).2 l a).1.pow 2)
          · rw [show (fun U => if l ≠ k then ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
                ω k * (SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ^ 2 else 0) =
                fun _ => (0 : ℝ) from funext fun _ => if_neg hlk]
            exact continuous_const
      · exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun b _ =>
          continuous_finsetSum _ fun c _ =>
            continuous_const.mul ((((hψ_c1 l b).2 l c).1.sub
              (continuous_const.mul (continuous_finsetSum _ fun a _ =>
                continuous_const.mul (hψ_c1 l a).1))).pow 2)
    have hir2 : Integrable (fun U => ((N : ℝ) / 4) *
        ∑ l : ι, ∑ a : GellMannIndex N, ω l * (ψ l a U) ^ 2) (gibbsMeasure S) :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod
        (continuous_const.mul (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
          continuous_const.mul ((hψ_c1 l a).1.pow 2)))
    have hi13 : Integrable (fun U =>
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ω l * (SUNHaarPoincareTensor.prodDeriv k b (ψ l a) U *
            SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U)) +
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * structureConst N a b c *
            (ψ l a U * SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U))) (gibbsMeasure S) :=
      hi1.add hi3
    rw [← integral_add hi1 hi3, ← integral_add hi13 hi4, ← integral_add hir1 hir2]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    have hpt := pointwise_weighted_curl_algebra hN ω
      (fun l a k b => SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U)
      (fun l a => ψ l a U)
    simp_rw [hcurl_w]
    unfold oneFormCurl
    exact hpt
  linarith

/-- **Corollary 3.3 (Weighted Coercivity from Weighted Hessian Bound)**:
    if `ω ≥ 0` and the weighted Hessian of `S` is bounded by `((N/4) - κ) ∑ ω_l d_{l,a}²`,
    then `κ ∑ ω_l ∫ ψ_{l,a}² dμ_S ≤ Q₀(W_ω ψ, ψ)`. -/
theorem weighted_wittenFormQ0_coercive {N : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (hω : ∀ l, 0 ≤ ω l)
    {S : (ι → SUN N) → ℝ} {S_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hS2 : ContDiff ℝ 2 S_amb) (hExtS : ∀ U, S U = S_amb (prodMatrixVal U))
    {κ : ℝ}
    (hHess : ∀ (U : ι → SUN N) (d : ι → GellMannIndex N → ℝ),
      |∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ω l * d l a * d k b *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a
            (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U)| ≤
      ((N : ℝ) / 4 - κ) * ∑ l : ι, ∑ a : GellMannIndex N, ω l * (d l a) ^ 2)
    {ψ : ι → GellMannIndex N → (ι → SUN N) → ℝ}
    {ψ_amb : ι → GellMannIndex N → WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hψ2 : ∀ l a, ContDiff ℝ 2 (ψ_amb l a))
    (hExtψ : ∀ l a U, ψ l a U = ψ_amb l a (prodMatrixVal U)) :
    κ * (∑ l : ι, ∑ a : GellMannIndex N, ω l * ∫ U, (ψ l a U) ^ 2 ∂(gibbsMeasure S)) ≤
      wittenFormQ0 S (oneFormWeight ω ψ) ψ := by
  have hS_c1 : IsProdC1 N S := isProdC1_of_amb (hS2.of_le (by norm_num)) hExtS
  haveI : IsProbabilityMeasure (gibbsMeasure S) := gibbsMeasure_isProbability hS_c1.1
  have hψ_c1 : ∀ l a, IsProdC1 N (ψ l a) := fun l a =>
    isProdC1_of_amb ((hψ2 l a).of_le (by norm_num)) (hExtψ l a)
  rw [weighted_oneForm_weitzenbock_eq hN ω hS2 hExtS hψ2 hExtψ]
  have hsq_nn : 0 ≤ ∫ U : ι → SUN N,
      ((∑ l : ι, ∑ k : ι, if l ≠ k then
          ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
            ω k * (SUNHaarPoincareTensor.prodDeriv l a (ψ k b) U) ^ 2 else 0) +
       (∑ l : ι, ∑ b : GellMannIndex N, ∑ c : GellMannIndex N,
          ω l * (SUNHaarPoincareTensor.prodDeriv l c (ψ l b) U -
            (1 / 2 : ℝ) * ∑ a : GellMannIndex N, structureConst N a b c * ψ l a U) ^ 2))
      ∂(gibbsMeasure S) := by
    refine integral_nonneg fun U => add_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun k _ => ?_
      split_ifs
      · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (hω k) (sq_nonneg _)
      · exact le_rfl
    · exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => mul_nonneg (hω l) (sq_nonneg _)
  have hhess_lo : -(((N : ℝ) / 4 - κ) * ∑ l : ι, ∑ a : GellMannIndex N,
        ω l * ∫ U, (ψ l a U) ^ 2 ∂(gibbsMeasure S)) ≤
      ∫ U : ι → SUN N,
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ω l * ψ l a U * ψ k b U *
            WilsonHessianBakryEmery.boxLeftDerivAmb l a
              (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U))
        ∂(gibbsMeasure S) := by
    have hrew : -(((N : ℝ) / 4 - κ) * ∑ l : ι, ∑ a : GellMannIndex N,
          ω l * ∫ U, (ψ l a U) ^ 2 ∂(gibbsMeasure S)) =
        ∫ U, -(((N : ℝ) / 4 - κ) * ∑ l : ι, ∑ a : GellMannIndex N, ω l * (ψ l a U) ^ 2)
          ∂(gibbsMeasure S) := by
      have hint_la : ∀ l a, Integrable (fun U => ω l * (ψ l a U) ^ 2) (gibbsMeasure S) := fun l a =>
        SUNHaarPoincareTensor.integrable_of_continuous_prod
          (continuous_const.mul ((hψ_c1 l a).1.pow 2))
      rw [integral_neg, integral_const_mul]
      congr 2
      rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_la l a]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_finsetSum _ fun a _ => hint_la l a]
      refine Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
    rw [hrew]
    refine integral_mono
      (SUNHaarPoincareTensor.integrable_of_continuous_prod
        ((continuous_const.mul (continuous_finsetSum _ fun l _ =>
          continuous_finsetSum _ fun a _ => continuous_const.mul ((hψ_c1 l a).1.pow 2))).neg))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod
        (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
          continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
            ((continuous_const.mul (hψ_c1 l a).1).mul (hψ_c1 k b).1).mul
              ((WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a
                (WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb k b hS2 (by norm_num))
                (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.comp continuous_prodMatrixVal)))
      fun U => (abs_le.mp (hHess U (fun l a => ψ l a U))).1
  linarith

/-- Helper: linearity of `prodDeriv` on `ProdPolyFunSpace`. -/
lemma prodDeriv_add_of_poly {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (l : ι) (a : GellMannIndex N) (f g : ProdPolyFunSpace N ι d) (U : ι → SUN N) :
    SUNHaarPoincareTensor.prodDeriv l a (fun W => f.1 W + g.1 W) U =
      SUNHaarPoincareTensor.prodDeriv l a f.1 U + SUNHaarPoincareTensor.prodDeriv l a g.1 U := by
  rcases f.2 with ⟨P, hP⟩
  rcases g.2 with ⟨Q, hQ⟩
  have hf : f.1 = SUNHaarPoincareTensor.evalProdMvPoly P.1 := hP.symm
  have hg : g.1 = SUNHaarPoincareTensor.evalProdMvPoly Q.1 := hQ.symm
  have hfg : (fun W => f.1 W + g.1 W) = SUNHaarPoincareTensor.evalProdMvPoly (P.1 + Q.1) := by
    funext W; rw [hf, hg]; simp [SUNHaarPoincareTensor.evalProdMvPoly]
  rw [hfg, hf, hg,
    prodDeriv_eq_amb l a (F := SUNHaarPoincareTensor.evalProdMvPoly (P.1 + Q.1))
      (contDiff_evalProdMvPolyAmb 1 (P.1 + Q.1)) (fun _ => rfl) U,
    prodDeriv_eq_amb l a (F := SUNHaarPoincareTensor.evalProdMvPoly P.1)
      (contDiff_evalProdMvPolyAmb 1 P.1) (fun _ => rfl) U,
    prodDeriv_eq_amb l a (F := SUNHaarPoincareTensor.evalProdMvPoly Q.1)
      (contDiff_evalProdMvPolyAmb 1 Q.1) (fun _ => rfl) U]
  have hadd : evalProdMvPolyAmb (P.1 + Q.1) =
      fun W => evalProdMvPolyAmb P.1 W + evalProdMvPolyAmb Q.1 W := by
    funext W; simp [evalProdMvPolyAmb]
  rw [hadd]
  exact WilsonHessianBakryEmery.boxLeftDerivMatAmb_add l (gellMann N a)
    (contDiff_evalProdMvPolyAmb 1 P.1) (contDiff_evalProdMvPolyAmb 1 Q.1) (prodMatrixVal U)

lemma prodDeriv_smul_of_poly {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (l : ι) (a : GellMannIndex N) (c : ℝ) (f : ProdPolyFunSpace N ι d) (U : ι → SUN N) :
    SUNHaarPoincareTensor.prodDeriv l a (fun W => c * f.1 W) U =
      c * SUNHaarPoincareTensor.prodDeriv l a f.1 U := by
  rcases f.2 with ⟨P, hP⟩
  have hf : f.1 = SUNHaarPoincareTensor.evalProdMvPoly P.1 := hP.symm
  have hcf : (fun W => c * f.1 W) = SUNHaarPoincareTensor.evalProdMvPoly (c • P.1) := by
    funext W; rw [hf]; simp [SUNHaarPoincareTensor.evalProdMvPoly]
  rw [hcf, hf,
    prodDeriv_eq_amb l a (F := SUNHaarPoincareTensor.evalProdMvPoly (c • P.1))
      (contDiff_evalProdMvPolyAmb 1 (c • P.1)) (fun _ => rfl) U,
    prodDeriv_eq_amb l a (F := SUNHaarPoincareTensor.evalProdMvPoly P.1)
      (contDiff_evalProdMvPolyAmb 1 P.1) (fun _ => rfl) U]
  have hsmul : evalProdMvPolyAmb (c • P.1) = fun W => c * evalProdMvPolyAmb P.1 W := by
    funext W; simp [evalProdMvPolyAmb]
  rw [hsmul]
  exact WilsonHessianBakryEmery.boxLeftDerivMatAmb_const_mul l (gellMann N a) c
    (contDiff_evalProdMvPolyAmb 1 P.1) (prodMatrixVal U)

private lemma exists_unique_of_dual_coercive {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (Q : V →ₗ[ℝ] Module.Dual ℝ V) (L : Module.Dual ℝ V)
    (hinj : ∀ v : V, Q v v = 0 → v = 0) :
    ∃ v : V, Q v = L := by
  have hQ_inj : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hinj v (by rw [hv]; rfl)
  have hQ_surj : Function.Surjective Q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm).mp hQ_inj
  exact hQ_surj L

private lemma oneForm_add_val {N : ℕ} {ι : Type*} {d : ℕ}
    (ψ₁ ψ₂ : ι → GellMannIndex N → ProdPolyFunSpace N ι d) (l : ι) (a : GellMannIndex N) :
    ((ψ₁ + ψ₂) l a).1 = fun U => (ψ₁ l a).1 U + (ψ₂ l a).1 U := by
  funext U
  simp only [Pi.add_apply, Submodule.coe_add]

private lemma oneForm_smul_val {N : ℕ} {ι : Type*} {d : ℕ} (r : ℝ)
    (ψ : ι → GellMannIndex N → ProdPolyFunSpace N ι d) (l : ι) (a : GellMannIndex N) :
    ((r • ψ) l a).1 = fun U => r * (ψ l a).1 U := by
  funext U
  simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, smul_eq_mul]

private lemma exists_galerkin_Q_lin {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : (ι → SUN N) → ℝ} (hS_c1 : IsProdC1 N S) (d : ℕ) :
    ∃ Q_lin : (ι → GellMannIndex N → ProdPolyFunSpace N ι d) →ₗ[ℝ]
        Module.Dual ℝ (ι → GellMannIndex N → ProdPolyFunSpace N ι d),
      ∀ ψ φ : ι → GellMannIndex N → ProdPolyFunSpace N ι d,
        Q_lin ψ φ = wittenFormQ0 S (fun l a => (ψ l a).1) (fun l a => (φ l a).1) := by
  have : IsProbabilityMeasure (gibbsMeasure S) := gibbsMeasure_isProbability hS_c1.1
  let V := ι → GellMannIndex N → ProdPolyFunSpace N ι d
  have hdiv_cont : ∀ ψ : V, Continuous (oneFormDiv S (fun l a => (ψ l a).1)) := fun ψ => by
    unfold oneFormDiv prodAdjDeriv
    refine continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ?_
    rcases (ψ l a).2 with ⟨P, hP⟩
    have hψ_c1 := isProdC1_of_amb (contDiff_evalProdMvPolyAmb 1 P.1) (fun U => (congrFun hP U).symm)
    exact (hψ_c1.2 l a).1.neg.add ((hS_c1.2 l a).1.mul hψ_c1.1)
  have hcurl_cont : ∀ (ψ : V) (l : ι) (a : GellMannIndex N) (k : ι) (b : GellMannIndex N),
      Continuous (oneFormCurl (fun i c => (ψ i c).1) l a k b) := fun ψ l a k b => by
    unfold oneFormCurl
    rcases (ψ k b).2 with ⟨Pkb, hPkb⟩
    rcases (ψ l a).2 with ⟨Pla, hPla⟩
    have h1 := isProdC1_of_amb (contDiff_evalProdMvPolyAmb 1 Pkb.1) (fun U => (congrFun hPkb U).symm)
    have h2 := isProdC1_of_amb (contDiff_evalProdMvPolyAmb 1 Pla.1) (fun U => (congrFun hPla U).symm)
    refine ((h1.2 l a).1.sub (h2.2 k b).1).add ?_
    by_cases hlk : l = k
    · subst hlk; simp only [↓reduceIte]
      refine continuous_finsetSum _ fun c _ => ?_
      rcases (ψ l c).2 with ⟨Plc, hPlc⟩
      have h3 := isProdC1_of_amb (contDiff_evalProdMvPolyAmb 1 Plc.1) (fun U => (congrFun hPlc U).symm)
      exact continuous_const.mul h3.1
    · simp only [hlk, ↓reduceIte]; exact continuous_const
  have hdiv_add : ∀ (ψ₁ ψ₂ : V) (U : ι → SUN N),
      oneFormDiv S (fun l a => ((ψ₁ + ψ₂) l a).1) U =
        oneFormDiv S (fun l a => (ψ₁ l a).1) U + oneFormDiv S (fun l a => (ψ₂ l a).1) U := by
    intro ψ₁ ψ₂ U
    unfold oneFormDiv prodAdjDeriv
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
    rw [oneForm_add_val ψ₁ ψ₂ l a, prodDeriv_add_of_poly]; ring
  have hdiv_smul : ∀ (r : ℝ) (ψ : V) (U : ι → SUN N),
      oneFormDiv S (fun l a => ((r • ψ) l a).1) U = r * oneFormDiv S (fun l a => (ψ l a).1) U := by
    intro r ψ U
    unfold oneFormDiv prodAdjDeriv
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
    rw [oneForm_smul_val r ψ l a, prodDeriv_smul_of_poly]; ring
  have hcurl_add : ∀ (ψ₁ ψ₂ : V) l a k b U,
      oneFormCurl (fun i c => ((ψ₁ + ψ₂) i c).1) l a k b U =
        oneFormCurl (fun i c => (ψ₁ i c).1) l a k b U +
        oneFormCurl (fun i c => (ψ₂ i c).1) l a k b U := by
    intro ψ₁ ψ₂ l a k b U
    unfold oneFormCurl; dsimp only
    rw [oneForm_add_val ψ₁ ψ₂ k b, oneForm_add_val ψ₁ ψ₂ l a,
      prodDeriv_add_of_poly, prodDeriv_add_of_poly]
    by_cases hlk : l = k
    · subst hlk
      simp only [↓reduceIte]
      have hs : ∑ c : GellMannIndex N, structureConst N a b c * ((ψ₁ + ψ₂) l c).1 U =
          (∑ c : GellMannIndex N, structureConst N a b c * (ψ₁ l c).1 U) +
          (∑ c : GellMannIndex N, structureConst N a b c * (ψ₂ l c).1 U) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [oneForm_add_val ψ₁ ψ₂ l c]; ring
      rw [hs]; ring
    · simp only [hlk, ↓reduceIte, add_zero]; ring
  have hcurl_smul : ∀ (r : ℝ) (ψ : V) l a k b U,
      oneFormCurl (fun i c => ((r • ψ) i c).1) l a k b U =
        r * oneFormCurl (fun i c => (ψ i c).1) l a k b U := by
    intro r ψ l a k b U
    unfold oneFormCurl; dsimp only
    rw [oneForm_smul_val r ψ k b, oneForm_smul_val r ψ l a,
      prodDeriv_smul_of_poly, prodDeriv_smul_of_poly]
    by_cases hlk : l = k
    · subst hlk
      simp only [↓reduceIte]
      have hs : ∑ c : GellMannIndex N, structureConst N a b c * ((r • ψ) l c).1 U =
          r * ∑ c : GellMannIndex N, structureConst N a b c * (ψ l c).1 U := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [oneForm_smul_val r ψ l c]; ring
      rw [hs]; ring
    · simp only [hlk, ↓reduceIte, add_zero]; ring
  have hint_div : ∀ (a b : V), Integrable (fun U =>
      oneFormDiv S (fun l c => (a l c).1) U * oneFormDiv S (fun l c => (b l c).1) U)
      (gibbsMeasure S) := fun a b =>
    SUNHaarPoincareTensor.integrable_of_continuous_prod ((hdiv_cont a).mul (hdiv_cont b))
  have hint_curl : ∀ (a b : V) l c k e, Integrable (fun U =>
      oneFormCurl (fun i d => (a i d).1) l c k e U * oneFormCurl (fun i d => (b i d).1) l c k e U)
      (gibbsMeasure S) := fun a b l c k e =>
    SUNHaarPoincareTensor.integrable_of_continuous_prod
      ((hcurl_cont a l c k e).mul (hcurl_cont b l c k e))
  have hQ_symm : ∀ ψ φ : V,
      wittenFormQ0 S (fun l a => (ψ l a).1) (fun l a => (φ l a).1) =
      wittenFormQ0 S (fun l a => (φ l a).1) (fun l a => (ψ l a).1) := by
    intro ψ φ
    unfold wittenFormQ0
    refine congrArg₂ (· + ·) ?_ (congrArg ((1 / 2 : ℝ) * ·) ?_)
    · congr 1; funext U; ring
    · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
      congr 1; funext U; ring
  have hQ_add_right : ∀ ψ φ₁ φ₂ : V,
      wittenFormQ0 S (fun l a => (ψ l a).1) (fun l a => ((φ₁ + φ₂) l a).1) =
      wittenFormQ0 S (fun l a => (ψ l a).1) (fun l a => (φ₁ l a).1) +
      wittenFormQ0 S (fun l a => (ψ l a).1) (fun l a => (φ₂ l a).1) := by
    intro ψ φ₁ φ₂
    unfold wittenFormQ0
    have h1 : (fun U => oneFormDiv S (fun l a => (ψ l a).1) U *
        oneFormDiv S (fun l a => ((φ₁ + φ₂) l a).1) U) =
        fun U => oneFormDiv S (fun l a => (ψ l a).1) U *
            oneFormDiv S (fun l a => (φ₁ l a).1) U +
          oneFormDiv S (fun l a => (ψ l a).1) U *
            oneFormDiv S (fun l a => (φ₂ l a).1) U := by
      funext U; rw [hdiv_add]; ring
    rw [h1, integral_add (hint_div ψ φ₁) (hint_div ψ φ₂)]
    have h2 : ∀ l a k b,
        ∫ U, oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => ((φ₁ + φ₂) i c).1) l a k b U ∂(gibbsMeasure S) =
        (∫ U, oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => (φ₁ i c).1) l a k b U ∂(gibbsMeasure S)) +
        (∫ U, oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => (φ₂ i c).1) l a k b U ∂(gibbsMeasure S)) := by
      intro l a k b
      have hpt : (fun U => oneFormCurl (fun i c => (ψ i c).1) l a k b U *
          oneFormCurl (fun i c => ((φ₁ + φ₂) i c).1) l a k b U) =
          fun U => oneFormCurl (fun i c => (ψ i c).1) l a k b U *
              oneFormCurl (fun i c => (φ₁ i c).1) l a k b U +
            oneFormCurl (fun i c => (ψ i c).1) l a k b U *
              oneFormCurl (fun i c => (φ₂ i c).1) l a k b U := by
        funext U; rw [hcurl_add]; ring
      rw [hpt, integral_add (hint_curl ψ φ₁ l a k b) (hint_curl ψ φ₂ l a k b)]
    have h2s : (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ∫ U, oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => ((φ₁ + φ₂) i c).1) l a k b U ∂(gibbsMeasure S)) =
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ∫ U, oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => (φ₁ i c).1) l a k b U ∂(gibbsMeasure S)) +
        (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ∫ U, oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => (φ₂ i c).1) l a k b U ∂(gibbsMeasure S)) := by
      simp only [h2, Finset.sum_add_distrib]
    rw [h2s]; ring
  have hQ_smul_right : ∀ (ψ : V) (r : ℝ) (φ : V),
      wittenFormQ0 S (fun l a => (ψ l a).1) (fun l a => ((r • φ) l a).1) =
      r * wittenFormQ0 S (fun l a => (ψ l a).1) (fun l a => (φ l a).1) := by
    intro ψ r φ
    unfold wittenFormQ0
    have h1 : (fun U => oneFormDiv S (fun l a => (ψ l a).1) U *
        oneFormDiv S (fun l a => ((r • φ) l a).1) U) =
        fun U => r * (oneFormDiv S (fun l a => (ψ l a).1) U *
          oneFormDiv S (fun l a => (φ l a).1) U) := by
      funext U; rw [hdiv_smul]; ring
    rw [h1, integral_const_mul]
    have h2 : ∀ l a k b,
        ∫ U, oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => ((r • φ) i c).1) l a k b U ∂(gibbsMeasure S) =
        r * ∫ U, oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => (φ i c).1) l a k b U ∂(gibbsMeasure S) := by
      intro l a k b
      have hpt : (fun U => oneFormCurl (fun i c => (ψ i c).1) l a k b U *
          oneFormCurl (fun i c => ((r • φ) i c).1) l a k b U) =
          fun U => r * (oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => (φ i c).1) l a k b U) := by
        funext U; rw [hcurl_smul]; ring
      rw [hpt, integral_const_mul]
    have h2s : (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        ∫ U, oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => ((r • φ) i c).1) l a k b U ∂(gibbsMeasure S)) =
        r * (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ∫ U, oneFormCurl (fun i c => (ψ i c).1) l a k b U *
            oneFormCurl (fun i c => (φ i c).1) l a k b U ∂(gibbsMeasure S)) := by
      simp only [h2, ← Finset.mul_sum]
    rw [h2s]; ring
  let Q_row : V → Module.Dual ℝ V := fun ψ =>
    { toFun := fun φ => wittenFormQ0 S (fun l a => (ψ l a).1) (fun l a => (φ l a).1),
      map_add' := fun φ₁ φ₂ => hQ_add_right ψ φ₁ φ₂,
      map_smul' := fun r φ => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact hQ_smul_right ψ r φ }
  let Q_val : V →ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := Q_row,
      map_add' := fun ψ₁ ψ₂ => LinearMap.ext fun φ => by
        simp only [LinearMap.add_apply, Q_row, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hQ_symm (ψ₁ + ψ₂) φ, hQ_add_right, hQ_symm φ ψ₁, hQ_symm φ ψ₂],
      map_smul' := fun r ψ => LinearMap.ext fun φ => by
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Q_row,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [hQ_symm (r • ψ) φ, hQ_smul_right, hQ_symm φ ψ] }
  exact ⟨Q_val, fun _ _ => rfl⟩

private lemma exists_galerkin_L_F {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : (ι → SUN N) → ℝ} (hS_c1 : IsProdC1 N S)
    {F : (ι → SUN N) → ℝ} (hF : IsProdC1 N F) (d : ℕ) :
    ∃ L_F : Module.Dual ℝ (ι → GellMannIndex N → ProdPolyFunSpace N ι d),
      ∀ φ : ι → GellMannIndex N → ProdPolyFunSpace N ι d,
        L_F φ = ∑ l : ι, ∑ a : GellMannIndex N,
          ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U * (φ l a).1 U ∂(gibbsMeasure S) := by
  have : IsProbabilityMeasure (gibbsMeasure S) := gibbsMeasure_isProbability hS_c1.1
  let V := ι → GellMannIndex N → ProdPolyFunSpace N ι d
  let LF_val : Module.Dual ℝ V :=
    { toFun := fun φ => ∑ l : ι, ∑ a : GellMannIndex N,
        ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U * (φ l a).1 U ∂(gibbsMeasure S),
      map_add' := fun φ₁ φ₂ => by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
        rcases (φ₁ l a).2 with ⟨P1, hP1⟩
        rcases (φ₂ l a).2 with ⟨P2, hP2⟩
        have hc1 : Continuous (φ₁ l a).1 := by
          rw [← hP1]; exact SUNHaarPoincareTensor.continuous_evalProdMvPoly P1.1
        have hc2 : Continuous (φ₂ l a).1 := by
          rw [← hP2]; exact SUNHaarPoincareTensor.continuous_evalProdMvPoly P2.1
        have hpt : (fun U => SUNHaarPoincareTensor.prodDeriv l a F U * ((φ₁ + φ₂) l a).1 U) =
            fun U => SUNHaarPoincareTensor.prodDeriv l a F U * (φ₁ l a).1 U +
              SUNHaarPoincareTensor.prodDeriv l a F U * (φ₂ l a).1 U := by
          funext U; rw [oneForm_add_val φ₁ φ₂ l a]; ring
        have hi1 : Integrable (fun U => SUNHaarPoincareTensor.prodDeriv l a F U * (φ₁ l a).1 U)
            (gibbsMeasure S) :=
          SUNHaarPoincareTensor.integrable_of_continuous_prod ((hF.2 l a).1.mul hc1)
        have hi2 : Integrable (fun U => SUNHaarPoincareTensor.prodDeriv l a F U * (φ₂ l a).1 U)
            (gibbsMeasure S) :=
          SUNHaarPoincareTensor.integrable_of_continuous_prod ((hF.2 l a).1.mul hc2)
        rw [hpt, integral_add hi1 hi2],
      map_smul' := fun r φ => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
        have hpt : (fun U => SUNHaarPoincareTensor.prodDeriv l a F U * ((r • φ) l a).1 U) =
            fun U => r * (SUNHaarPoincareTensor.prodDeriv l a F U * (φ l a).1 U) := by
          funext U; rw [oneForm_smul_val r φ l a]; ring
        rw [hpt, integral_const_mul] }
  exact ⟨LF_val, fun _ => rfl⟩

/-- **Finite-Dimensional 1-Form Witten–Galerkin Existence via `Subspace.dual_finrank_eq`**:
    on `V_d^{(1)} = ι → GellMannIndex N → ProdPolyFunSpace N ι d`, strict coercivity at `α = 0`
    implies unique solvability of `Q₀(ψ_d, φ) = ⟨dF, φ⟩_{μ_S}` for ALL `φ ∈ V_d^{(1)}`. -/
theorem exists_galerkin_oneForm_solution {N : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : (ι → SUN N) → ℝ} {S_amb : WilsonHessianBakryEmery.BoxMatSpace ι N → ℝ}
    (hS2 : ContDiff ℝ 2 S_amb) (hExtS : ∀ U, S U = S_amb (prodMatrixVal U))
    {κ0 : ℝ} (hκ0 : 0 < κ0)
    (hHess0 : ∀ (U : ι → SUN N) (d : ι → GellMannIndex N → ℝ),
      |∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        (1 : ℝ) * d l a * d k b *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a
            (WilsonHessianBakryEmery.boxLeftDerivAmb k b S_amb) (prodMatrixVal U)| ≤
      ((N : ℝ) / 4 - κ0) * ∑ l : ι, ∑ a : GellMannIndex N, (1 : ℝ) * (d l a) ^ 2)
    {F : (ι → SUN N) → ℝ} (hF : IsProdC1 N F) (d : ℕ) :
    ∃ ψ : ι → GellMannIndex N → ProdPolyFunSpace N ι d,
      ∀ φ : ι → GellMannIndex N → ProdPolyFunSpace N ι d,
        wittenFormQ0 S (fun l a => (ψ l a).1) (fun l a => (φ l a).1) =
          ∑ l : ι, ∑ a : GellMannIndex N,
            ∫ U : ι → SUN N, SUNHaarPoincareTensor.prodDeriv l a F U * (φ l a).1 U
              ∂(gibbsMeasure S) := by
  have hS_c1 : IsProdC1 N S := isProdC1_of_amb (hS2.of_le (by norm_num)) hExtS
  have : IsProbabilityMeasure (gibbsMeasure S) := gibbsMeasure_isProbability hS_c1.1
  obtain ⟨Q_lin, hQ_eq⟩ := exists_galerkin_Q_lin hS_c1 d
  obtain ⟨L_F, hLF_eq⟩ := exists_galerkin_L_F hS_c1 hF d
  have hinj : ∀ ψ : ι → GellMannIndex N → ProdPolyFunSpace N ι d, Q_lin ψ ψ = 0 → ψ = 0 := by
    intro ψ hψ0
    have hq0 : wittenFormQ0 S (fun l a => (ψ l a).1) (fun l a => (ψ l a).1) = 0 := by
      rw [← hQ_eq, hψ0]
    choose Pψ hPψ using fun l a => (ψ l a).2
    have hcoerc := weighted_wittenFormQ0_coercive hN (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      hS2 hExtS hHess0 (ψ := fun l a => (ψ l a).1) (ψ_amb := fun l a => evalProdMvPolyAmb (Pψ l a).1)
      (fun l a => contDiff_evalProdMvPolyAmb 2 (Pψ l a).1)
      (fun l a U => (congrFun (hPψ l a) U).symm)
    have hW1 : oneFormWeight (fun _ => (1 : ℝ)) (fun l a => (ψ l a).1) = fun l a => (ψ l a).1 := by
      funext l a U; simp [oneFormWeight]
    rw [hW1, hq0] at hcoerc
    have hsum_nn : 0 ≤ ∑ l : ι, ∑ a : GellMannIndex N,
        (1 : ℝ) * ∫ U, ((ψ l a).1 U) ^ 2 ∂(gibbsMeasure S) :=
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg zero_le_one (integral_nonneg fun _ => sq_nonneg _)
    have hsum0 : ∑ l : ι, ∑ a : GellMannIndex N,
        (1 : ℝ) * ∫ U, ((ψ l a).1 U) ^ 2 ∂(gibbsMeasure S) = 0 := by nlinarith
    funext l a
    apply Subtype.ext; funext U
    have hl0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg zero_le_one (integral_nonneg fun _ => sq_nonneg _))).mp hsum0 l (Finset.mem_univ l)
    have hla0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
      mul_nonneg zero_le_one (integral_nonneg fun _ => sq_nonneg _))).mp hl0 a (Finset.mem_univ a)
    rw [one_mul, integral_gibbsMeasure_eq_density hS_c1.1] at hla0
    have hcont : Continuous (ψ l a).1 := by
      rw [← hPψ l a]; exact SUNHaarPoincareTensor.continuous_evalProdMvPoly (Pψ l a).1
    exact eq_zero_of_integral_sq_eq_zero (continuous_gibbsDensity hS_c1.1)
      (gibbsDensity_pos hS_c1.1) hcont hla0 U
  obtain ⟨ψ, hψ⟩ := exists_unique_of_dual_coercive Q_lin L_F hinj
  exact ⟨ψ, fun φ => by rw [← hQ_eq, hψ, hLF_eq]⟩

set_option maxHeartbeats 800000 in
/-- **Generic Single-`d` `ε`-Elimination Unconditional Weighted Helffer–Sjöstrand Decay**:
    proves `|Cov_{μ_S}(F, G)| ≤ κ_α⁻¹ e^{-α(tG - tF)} √E_F √E_G` for ALL intrinsic `IsProdC1`
    observables `F, G` without any `C³` Poisson regularity hypothesis! -/
theorem unconditional_weighted_hs_decay_generic {N : ℕ} (hN : 2 ≤ N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_poly : MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ)
    (φ_link : ι → ℝ) {α κ_α κ0 : ℝ} (hα : 0 ≤ α) (hκα : 0 < κ_α) (hκ0 : 0 < κ0)
    (hHess_α : ∀ (U : ι → SUN N) (d : ι → GellMannIndex N → ℝ),
      |∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        Real.exp (2 * α * φ_link l) * d l a * d k b *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a
            (WilsonHessianBakryEmery.boxLeftDerivAmb k b (evalProdMvPolyAmb S_poly))
            (prodMatrixVal U)| ≤
      ((N : ℝ) / 4 - κ_α) * ∑ l : ι, ∑ a : GellMannIndex N,
        Real.exp (2 * α * φ_link l) * (d l a) ^ 2)
    (hHess_0 : ∀ (U : ι → SUN N) (d : ι → GellMannIndex N → ℝ),
      |∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        (1 : ℝ) * d l a * d k b *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a
            (WilsonHessianBakryEmery.boxLeftDerivAmb k b (evalProdMvPolyAmb S_poly))
            (prodMatrixVal U)| ≤
      ((N : ℝ) / 4 - κ0) * ∑ l : ι, ∑ a : GellMannIndex N, (1 : ℝ) * (d l a) ^ 2)
    {F G : (ι → SUN N) → ℝ} (hF : IsProdC1 N F) (hG : IsProdC1 N G)
    (tF tG : ℝ)
    (hsuppF : ∀ l : ι, tF < φ_link l → ∀ a U, SUNHaarPoincareTensor.prodDeriv l a F U = 0)
    (hsuppG : ∀ l : ι, φ_link l < tG → ∀ a U, SUNHaarPoincareTensor.prodDeriv l a G U = 0) :
    let S := SUNHaarPoincareTensor.evalProdMvPoly S_poly
    let μ := gibbsMeasure S
    |∫ U, (F U - ∫ V, F V ∂μ) * (G U - ∫ V, G V ∂μ) ∂μ| ≤
      κ_α⁻¹ * Real.exp (-α * (tG - tF)) *
        Real.sqrt (∫ U, SUNHaarPoincareTensor.prodGamma F U ∂μ) *
        Real.sqrt (∫ U, SUNHaarPoincareTensor.prodGamma G U ∂μ) := by
  intro S μ
  have hS_cont : Continuous S := SUNHaarPoincareTensor.continuous_evalProdMvPoly S_poly
  have hS2 : ContDiff ℝ 2 (evalProdMvPolyAmb S_poly) := contDiff_evalProdMvPolyAmb 2 S_poly
  have hS_c1 : IsProdC1 N S := isProdC1_of_amb (hS2.of_le (by norm_num)) (fun _ => rfl)
  haveI : IsProbabilityMeasure μ := gibbsMeasure_isProbability hS_cont
  let F0 : (ι → SUN N) → ℝ := fun U => F U - ∫ V, F V ∂μ
  let G0 : (ι → SUN N) → ℝ := fun U => G U - ∫ V, G V ∂μ
  have hF0_cont : Continuous F0 := hF.1.sub continuous_const
  have hG0_cont : Continuous G0 := hG.1.sub continuous_const
  have hG0_mean : ∫ U, G0 U ∂μ = 0 := by
    dsimp only [G0]
    rw [integral_sub (SUNHaarPoincareTensor.integrable_of_continuous_prod hG.1) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  let E_F : ℝ := ∫ U, SUNHaarPoincareTensor.prodGamma F U ∂μ
  let E_G : ℝ := ∫ U, SUNHaarPoincareTensor.prodGamma G U ∂μ
  have hEF_nn : 0 ≤ E_F := integral_nonneg fun U =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEG_nn : 0 ≤ E_G := integral_nonneg fun U =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEF_eq : E_F = ∑ l : ι, ∑ a : GellMannIndex N,
      ∫ U, (SUNHaarPoincareTensor.prodDeriv l a F U) ^ 2 ∂μ := by
    have hiF : ∀ l a, Integrable (fun U => (SUNHaarPoincareTensor.prodDeriv l a F U) ^ 2) μ :=
      fun l a => SUNHaarPoincareTensor.integrable_of_continuous_prod ((hF.2 l a).1.pow 2)
    dsimp only [E_F]; unfold SUNHaarPoincareTensor.prodGamma
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hiF l a]
    exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun a _ => hiF l a
  have hEG_eq : E_G = ∑ l : ι, ∑ a : GellMannIndex N,
      ∫ U, (SUNHaarPoincareTensor.prodDeriv l a G U) ^ 2 ∂μ := by
    have hiG : ∀ l a, Integrable (fun U => (SUNHaarPoincareTensor.prodDeriv l a G U) ^ 2) μ :=
      fun l a => SUNHaarPoincareTensor.integrable_of_continuous_prod ((hG.2 l a).1.pow 2)
    dsimp only [E_G]; unfold SUNHaarPoincareTensor.prodGamma
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hiG l a]
    exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun a _ => hiG l a
  let C_F : ℝ := Real.sqrt (κ0⁻¹ * E_F) + l2Norm μ F0
  have hCF_nn : 0 ≤ C_F := add_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _)
  -- Prove `|Cov| ≤ RHS + ε` for every `ε > 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Step 1: Pick a SINGLE polynomial `v_poly` approximating `G₀` via Theorem 3.4
  obtain ⟨v_poly, hv_approx⟩ := exists_poly_langevin_approx hN S_poly hG0_cont hG0_mean
    (ε := ε / (C_F + 1)) (by positivity)
  let d0 : ℕ := v_poly.totalDegree
  -- Step 2: Solve the finite-dim 1-form Witten–Galerkin problem at degree `d0`
  obtain ⟨ψ_sub, hψ_sol⟩ := exists_galerkin_oneForm_solution (by omega : 1 ≤ N)
    (S := S) hS2 (fun _ => rfl) hκ0 hHess_0 hF d0
  let ψ : ι → GellMannIndex N → (ι → SUN N) → ℝ := fun l a => (ψ_sub l a).1
  choose Pψ hPψ using fun l a => (ψ_sub l a).2
  have hψ_c1 : ∀ l a, IsProdC1 N (ψ l a) := fun l a =>
    isProdC1_of_amb (contDiff_evalProdMvPolyAmb 1 (Pψ l a).1) (fun U => (congrFun (hPψ l a) U).symm)
  -- Step 3: Uniform weighted bound via testing `φ = W_α ψ ∈ V_{d0}^{(1)}`
  let ω : ι → ℝ := fun l => Real.exp (2 * α * φ_link l)
  let ψ_W : ι → GellMannIndex N → ProdPolyFunSpace N ι d0 :=
    fun l a => ω l • ψ_sub l a
  have htest_W := hψ_sol ψ_W
  have hQ_symm : wittenFormQ0 S ψ (oneFormWeight ω ψ) = wittenFormQ0 S (oneFormWeight ω ψ) ψ := by
    unfold wittenFormQ0
    refine congrArg₂ (· + ·)
      (integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _))
      (congrArg ((1 / 2 : ℝ) * ·) ?_)
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
        integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
  have hcoerc_α := weighted_wittenFormQ0_coercive (by omega : 1 ≤ N) ω
    (fun l => (Real.exp_pos _).le) (S := S) hS2 (fun _ => rfl) hHess_α
    (ψ := ψ) (ψ_amb := fun l a => evalProdMvPolyAmb (Pψ l a).1)
    (fun l a => contDiff_evalProdMvPolyAmb 2 (Pψ l a).1)
    (fun l a U => (congrFun (hPψ l a) U).symm)
  let Wsq : ℝ := ∑ l : ι, ∑ a : GellMannIndex N, ω l * ∫ U, (ψ l a U) ^ 2 ∂μ
  have hWsq_nn : 0 ≤ Wsq := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => sq_nonneg _)
  let M : ℝ := Real.sqrt Wsq
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : M ^ 2 = Wsq := Real.sq_sqrt hWsq_nn
  -- Cauchy–Schwarz on `⟨dF, W_α ψ⟩` using `hsuppF`
  have hbound_dF : ∑ l : ι, ∑ a : GellMannIndex N,
      ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U * (ψ_W l a).1 U ∂μ ≤
      Real.exp (α * tF) * Real.sqrt E_F * M := by
    have hpair : ∀ l a,
        ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U * (ψ_W l a).1 U ∂μ ≤
          Real.exp (α * tF) *
            (l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a F) *
             Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ)) := by
      intro l a
      by_cases hl : tF < φ_link l
      · have h0 : ∀ U, SUNHaarPoincareTensor.prodDeriv l a F U * (ψ_W l a).1 U = 0 := fun U => by
          rw [hsuppF l hl a U, zero_mul]
        simp_rw [h0, integral_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (l2Norm_nonneg _ _) (Real.sqrt_nonneg _))
      · push Not at hl
        have hcs := (le_abs_self _).trans (abs_integral_mul_le_l2Norm
          (f := SUNHaarPoincareTensor.prodDeriv l a F) (g := fun U => (ψ_W l a).1 U)
          (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) ((hF.2 l a).1.pow 2))
          (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
            ((hF.2 l a).1.mul (continuous_const (y := ω l) |>.mul (hψ_c1 l a).1)))
          (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
            ((continuous_const (y := ω l) |>.mul (hψ_c1 l a).1).pow 2)))
        have hl2W : l2Norm μ (fun U => (ψ_W l a).1 U) =
            Real.exp (α * φ_link l) * Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ) := by
          change l2Norm μ (fun U => ω l * ψ l a U) = _
          rw [l2Norm_const_mul, abs_of_pos (Real.exp_pos _),
            Real.sqrt_mul (Real.exp_pos _).le]
          have hsqrt_ω : Real.sqrt (ω l) = Real.exp (α * φ_link l) := by
            dsimp only [ω]
            rw [show 2 * α * φ_link l = (α * φ_link l) + (α * φ_link l) by ring,
              Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
          rw [hsqrt_ω]
          have hω_sq : Real.exp (2 * α * φ_link l) =
              Real.exp (α * φ_link l) * Real.exp (α * φ_link l) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hω_sq]; unfold l2Norm; ring
        have hexp_le : Real.exp (α * φ_link l) ≤ Real.exp (α * tF) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hα)
        calc ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U * (ψ_W l a).1 U ∂μ
            ≤ l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a F) *
                l2Norm μ (fun U => (ψ_W l a).1 U) := hcs
          _ = Real.exp (α * φ_link l) *
                (l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a F) *
                 Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ)) := by rw [hl2W]; ring
          _ ≤ Real.exp (α * tF) *
                (l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a F) *
                 Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ)) :=
              mul_le_mul_of_nonneg_right hexp_le
                (mul_nonneg (l2Norm_nonneg _ _) (Real.sqrt_nonneg _))
    have hcs_fin : ∑ l : ι, ∑ a : GellMannIndex N,
        l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a F) *
          Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ) ≤
        Real.sqrt E_F * M := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × GellMannIndex N))
        (fun p => l2Norm μ (SUNHaarPoincareTensor.prodDeriv p.1 p.2 F))
        (fun p => Real.sqrt (ω p.1 * ∫ U, (ψ p.1 p.2 U) ^ 2 ∂μ))
      have hsum_F : ∑ p : ι × GellMannIndex N,
          (l2Norm μ (SUNHaarPoincareTensor.prodDeriv p.1 p.2 F)) ^ 2 = E_F := by
        rw [Fintype.sum_prod_type, hEF_eq]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => l2Norm_sq _ _
      have hsum_W : ∑ p : ι × GellMannIndex N,
          (Real.sqrt (ω p.1 * ∫ U, (ψ p.1 p.2 U) ^ 2 ∂μ)) ^ 2 = Wsq := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
          Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => sq_nonneg _))
      rw [hsum_F, hsum_W] at h1
      rw [← Fintype.sum_prod_type (f := fun p : ι × GellMannIndex N =>
        l2Norm μ (SUNHaarPoincareTensor.prodDeriv p.1 p.2 F) *
          Real.sqrt (ω p.1 * ∫ U, (ψ p.1 p.2 U) ^ 2 ∂μ)), ← Real.sqrt_mul hEF_nn]
      exact Real.le_sqrt_of_sq_le h1
    calc ∑ l : ι, ∑ a : GellMannIndex N,
          ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U * (ψ_W l a).1 U ∂μ
        ≤ ∑ l : ι, ∑ a : GellMannIndex N, Real.exp (α * tF) *
            (l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a F) *
             Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ)) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => hpair l a
      _ = Real.exp (α * tF) * ∑ l : ι, ∑ a : GellMannIndex N,
            l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a F) *
              Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ Real.exp (α * tF) * (Real.sqrt E_F * M) :=
          mul_le_mul_of_nonneg_left hcs_fin (Real.exp_pos _).le
      _ = Real.exp (α * tF) * Real.sqrt E_F * M := by ring
  have hM_le : M ≤ κ_α⁻¹ * Real.exp (α * tF) * Real.sqrt E_F := by
    have h1 : κ_α * M ^ 2 ≤ Real.exp (α * tF) * Real.sqrt E_F * M := by
      rw [hM_sq]
      calc κ_α * Wsq ≤ wittenFormQ0 S (oneFormWeight ω ψ) ψ := hcoerc_α
        _ = wittenFormQ0 S ψ (oneFormWeight ω ψ) := hQ_symm.symm
        _ = ∑ l : ι, ∑ a : GellMannIndex N,
              ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U * (ψ_W l a).1 U ∂μ := htest_W
        _ ≤ Real.exp (α * tF) * Real.sqrt E_F * M := hbound_dF
    have h2 : κ_α * M ≤ Real.exp (α * tF) * Real.sqrt E_F := by
      by_cases h0 : M = 0
      · rw [h0, mul_zero]; exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
      · have hpos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm h0)
        nlinarith
    have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hκα.le)
    rw [← mul_assoc, inv_mul_cancel₀ hκα.ne', one_mul] at hmul
    linarith
  -- Bound `|⟨ψ, dG⟩|` using `hsuppG`
  have hbound_dG : |∑ l : ι, ∑ a : GellMannIndex N,
      ∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U ∂μ| ≤
      κ_α⁻¹ * Real.exp (-α * (tG - tF)) * Real.sqrt E_F * Real.sqrt E_G := by
    have hpair : ∀ l a,
        |∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U ∂μ| ≤
          Real.exp (-α * tG) *
            (Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ) *
             l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a G)) := by
      intro l a
      by_cases hl : φ_link l < tG
      · have h0 : ∀ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U = 0 := fun U => by
          rw [hsuppG l hl a U, mul_zero]
        simp_rw [h0, integral_zero, abs_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _))
      · push Not at hl
        have hcs := abs_integral_mul_le_l2Norm
          (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) ((hψ_c1 l a).1.pow 2))
          (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
            ((hψ_c1 l a).1.mul (hG.2 l a).1))
          (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) ((hG.2 l a).1.pow 2))
        have hl2_eq : l2Norm μ (ψ l a) =
            Real.exp (-α * φ_link l) * Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ) := by
          rw [Real.sqrt_mul (Real.exp_pos _).le]
          have hsqrt_ω : Real.sqrt (ω l) = Real.exp (α * φ_link l) := by
            dsimp only [ω]
            rw [show 2 * α * φ_link l = (α * φ_link l) + (α * φ_link l) by ring,
              Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
          rw [hsqrt_ω, ← mul_assoc, ← Real.exp_add]
          have h0 : -α * φ_link l + α * φ_link l = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]; rfl
        have hexp_le : Real.exp (-α * φ_link l) ≤ Real.exp (-α * tG) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc |∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U ∂μ|
            ≤ l2Norm μ (ψ l a) * l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a G) := hcs
          _ = Real.exp (-α * φ_link l) *
                (Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ) *
                 l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a G)) := by rw [hl2_eq]; ring
          _ ≤ Real.exp (-α * tG) *
                (Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ) *
                 l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a G)) :=
              mul_le_mul_of_nonneg_right hexp_le
                (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _))
    have hcs_fin : ∑ l : ι, ∑ a : GellMannIndex N,
        Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ) *
          l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a G) ≤
        M * Real.sqrt E_G := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × GellMannIndex N))
        (fun p => Real.sqrt (ω p.1 * ∫ U, (ψ p.1 p.2 U) ^ 2 ∂μ))
        (fun p => l2Norm μ (SUNHaarPoincareTensor.prodDeriv p.1 p.2 G))
      have hsum_W : ∑ p : ι × GellMannIndex N,
          (Real.sqrt (ω p.1 * ∫ U, (ψ p.1 p.2 U) ^ 2 ∂μ)) ^ 2 = Wsq := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
          Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => sq_nonneg _))
      have hsum_G : ∑ p : ι × GellMannIndex N,
          (l2Norm μ (SUNHaarPoincareTensor.prodDeriv p.1 p.2 G)) ^ 2 = E_G := by
        rw [Fintype.sum_prod_type, hEG_eq]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => l2Norm_sq _ _
      rw [hsum_W, hsum_G] at h1
      rw [← Fintype.sum_prod_type (f := fun p : ι × GellMannIndex N =>
        Real.sqrt (ω p.1 * ∫ U, (ψ p.1 p.2 U) ^ 2 ∂μ) *
          l2Norm μ (SUNHaarPoincareTensor.prodDeriv p.1 p.2 G)), ← Real.sqrt_mul hWsq_nn]
      exact Real.le_sqrt_of_sq_le h1
    have hexp_comb : Real.exp (-α * tG) * Real.exp (α * tF) = Real.exp (-α * (tG - tF)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |∑ l : ι, ∑ a : GellMannIndex N,
            ∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U ∂μ|
        ≤ ∑ l : ι, ∑ a : GellMannIndex N,
            |∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U ∂μ| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun l _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ l : ι, ∑ a : GellMannIndex N, Real.exp (-α * tG) *
            (Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ) *
             l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a G)) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => hpair l a
      _ = Real.exp (-α * tG) * ∑ l : ι, ∑ a : GellMannIndex N,
            Real.sqrt (ω l * ∫ U, (ψ l a U) ^ 2 ∂μ) *
              l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a G) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ Real.exp (-α * tG) * (M * Real.sqrt E_G) :=
          mul_le_mul_of_nonneg_left hcs_fin (Real.exp_pos _).le
      _ ≤ Real.exp (-α * tG) * ((κ_α⁻¹ * Real.exp (α * tF) * Real.sqrt E_F) * Real.sqrt E_G) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg _))
            (Real.exp_pos _).le
      _ = κ_α⁻¹ * (Real.exp (-α * tG) * Real.exp (α * tF)) * Real.sqrt E_F * Real.sqrt E_G := by ring
      _ = κ_α⁻¹ * Real.exp (-α * (tG - tF)) * Real.sqrt E_F * Real.sqrt E_G := by rw [hexp_comb]
  -- Step 4: Bound residual `‖d^*_μ ψ - F₀‖_{L²(μ)} ≤ C_F` by testing `φ = ψ`
  have hdiv_cont : Continuous (oneFormDiv S ψ) := by
    unfold oneFormDiv prodAdjDeriv
    exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ =>
      ((hψ_c1 l a).2 l a).1.neg.add ((hS_c1.2 l a).1.mul (hψ_c1 l a).1)
  have hres_norm : l2Norm μ (fun U => oneFormDiv S ψ U - F0 U) ≤ C_F := by
    have htest_self := hψ_sol ψ_sub
    have hcoerc0 := weighted_wittenFormQ0_coercive (by omega : 1 ≤ N) (fun _ => (1 : ℝ))
      (fun _ => zero_le_one) (S := S) hS2 (fun _ => rfl) hHess_0
      (ψ := ψ) (ψ_amb := fun l a => evalProdMvPolyAmb (Pψ l a).1)
      (fun l a => contDiff_evalProdMvPolyAmb 2 (Pψ l a).1)
      (fun l a U => (congrFun (hPψ l a) U).symm)
    have hW1 : oneFormWeight (fun _ => (1 : ℝ)) ψ = ψ := by
      funext l a U; simp [oneFormWeight]
    rw [hW1] at hcoerc0
    let Nψsq : ℝ := ∑ l : ι, ∑ a : GellMannIndex N, ∫ U, (ψ l a U) ^ 2 ∂μ
    have hNψ_nn : 0 ≤ Nψsq := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _
    have hcoerc0' : κ0 * Nψsq ≤ wittenFormQ0 S ψ ψ := by
      simpa only [one_mul] using hcoerc0
    have hcs_self : ∑ l : ι, ∑ a : GellMannIndex N,
        ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U * ψ l a U ∂μ ≤
        Real.sqrt E_F * Real.sqrt Nψsq := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × GellMannIndex N))
        (fun p => l2Norm μ (SUNHaarPoincareTensor.prodDeriv p.1 p.2 F))
        (fun p => l2Norm μ (ψ p.1 p.2))
      have hsum_F : ∑ p : ι × GellMannIndex N,
          (l2Norm μ (SUNHaarPoincareTensor.prodDeriv p.1 p.2 F)) ^ 2 = E_F := by
        rw [Fintype.sum_prod_type, hEF_eq]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => l2Norm_sq _ _
      have hsum_ψ : ∑ p : ι × GellMannIndex N, (l2Norm μ (ψ p.1 p.2)) ^ 2 = Nψsq := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => l2Norm_sq _ _
      rw [hsum_F, hsum_ψ] at h1
      calc ∑ l : ι, ∑ a : GellMannIndex N,
            ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U * ψ l a U ∂μ
          ≤ ∑ l : ι, ∑ a : GellMannIndex N,
              l2Norm μ (SUNHaarPoincareTensor.prodDeriv l a F) * l2Norm μ (ψ l a) :=
            Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ =>
              (le_abs_self _).trans (abs_integral_mul_le_l2Norm
                (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) ((hF.2 l a).1.pow 2))
                (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) ((hF.2 l a).1.mul (hψ_c1 l a).1))
                (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) ((hψ_c1 l a).1.pow 2)))
        _ = ∑ p : ι × GellMannIndex N,
              l2Norm μ (SUNHaarPoincareTensor.prodDeriv p.1 p.2 F) * l2Norm μ (ψ p.1 p.2) :=
            (Fintype.sum_prod_type (f := fun p : ι × GellMannIndex N =>
              l2Norm μ (SUNHaarPoincareTensor.prodDeriv p.1 p.2 F) * l2Norm μ (ψ p.1 p.2))).symm
        _ ≤ Real.sqrt (E_F * Nψsq) := Real.le_sqrt_of_sq_le h1
        _ = Real.sqrt E_F * Real.sqrt Nψsq := Real.sqrt_mul hEF_nn _
    have hNψ_le : Real.sqrt Nψsq ≤ κ0⁻¹ * Real.sqrt E_F := by
      have hsq_eq : (Real.sqrt Nψsq) ^ 2 = Nψsq := Real.sq_sqrt hNψ_nn
      have h1 : κ0 * (Real.sqrt Nψsq) ^ 2 ≤ Real.sqrt E_F * Real.sqrt Nψsq := by
        rw [hsq_eq]; exact hcoerc0'.trans (htest_self.le.trans hcs_self)
      have h2 : κ0 * Real.sqrt Nψsq ≤ Real.sqrt E_F := by
        by_cases h0 : Real.sqrt Nψsq = 0
        · rw [h0, mul_zero]; exact Real.sqrt_nonneg _
        · have hpos : 0 < Real.sqrt Nψsq := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
          nlinarith
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hκ0.le)
      rw [← mul_assoc, inv_mul_cancel₀ hκ0.ne', one_mul] at hmul
      exact hmul
    have hdiv_sq : ∫ U, (oneFormDiv S ψ U) ^ 2 ∂μ ≤ κ0⁻¹ * E_F := by
      have hcurl_nn : 0 ≤ (1 / 2 : ℝ) * ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          ∫ U, oneFormCurl ψ l a k b U * oneFormCurl ψ l a k b U ∂μ :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            integral_nonneg fun _ => mul_self_nonneg _)
      have hQ_ge : ∫ U, (oneFormDiv S ψ U) ^ 2 ∂μ ≤ wittenFormQ0 S ψ ψ := by
        unfold wittenFormQ0
        have hsq_rew : (fun U => (oneFormDiv S ψ U) ^ 2) = fun U => oneFormDiv S ψ U * oneFormDiv S ψ U :=
          funext fun U => sq _
        rw [hsq_rew]; linarith
      calc ∫ U, (oneFormDiv S ψ U) ^ 2 ∂μ
          ≤ wittenFormQ0 S ψ ψ := hQ_ge
        _ = ∑ l : ι, ∑ a : GellMannIndex N,
              ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U * ψ l a U ∂μ := htest_self
        _ ≤ Real.sqrt E_F * Real.sqrt Nψsq := hcs_self
        _ ≤ Real.sqrt E_F * (κ0⁻¹ * Real.sqrt E_F) :=
            mul_le_mul_of_nonneg_left hNψ_le (Real.sqrt_nonneg _)
        _ = κ0⁻¹ * (Real.sqrt E_F * Real.sqrt E_F) := by ring
        _ = κ0⁻¹ * E_F := by rw [Real.mul_self_sqrt hEF_nn]
    have htri := l2Norm_sub_le (μ := μ)
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (hdiv_cont.pow 2))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (hdiv_cont.mul hF0_cont))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (hF0_cont.pow 2))
    exact htri.trans (add_le_add (Real.sqrt_le_sqrt hdiv_sq) le_rfl)
  -- Step 5: Exact orthogonality `⟨d^*_μ ψ - F₀, -L_S v⟩ = 0` by testing `φ = dv ∈ V_{d0}^{(1)}`
  let v_fun : (ι → SUN N) → ℝ := SUNHaarPoincareTensor.evalProdMvPoly v_poly
  have hv_mem : v_fun ∈ ProdPolyFunSpace N ι d0 := prodPolyFunSpace_mem_of_totalDegree_le le_rfl
  let dv_sub : ι → GellMannIndex N → ProdPolyFunSpace N ι d0 := fun l a =>
    ⟨SUNHaarPoincareTensor.prodDeriv l a v_fun, prodPolyFunSpace_prodDeriv_mem l a ⟨v_fun, hv_mem⟩⟩
  have horth : ∫ U, (oneFormDiv S ψ U - F0 U) * (-prodLangevinOp S v_fun U) ∂μ = 0 := by
    have htest_dv := hψ_sol dv_sub
    have hQ_dv : wittenFormQ0 S ψ (fun l a => SUNHaarPoincareTensor.prodDeriv l a v_fun) =
        ∫ U, oneFormDiv S ψ U * (-prodLangevinOp S v_fun U) ∂μ := by
      unfold wittenFormQ0
      have hcurl0 : ∀ l a k b U,
          oneFormCurl (fun i c => SUNHaarPoincareTensor.prodDeriv i c v_fun) l a k b U = 0 :=
        fun l a k b U => oneFormCurl_grad_eq_zero (contDiff_evalProdMvPolyAmb 2 v_poly)
          (fun _ => rfl) l a k b U
      simp_rw [hcurl0, mul_zero, integral_zero, Finset.sum_const_zero, mul_zero, add_zero,
        oneFormDiv_grad_eq_neg_langevin]
      rfl
    have hdF_dv : ∑ l : ι, ∑ a : GellMannIndex N,
        ∫ U, SUNHaarPoincareTensor.prodDeriv l a F U *
          SUNHaarPoincareTensor.prodDeriv l a v_fun U ∂μ =
        ∫ U, F0 U * (-prodLangevinOp S v_fun U) ∂μ := by
      have hF0_c1 : IsProdC1 N F0 := by
        refine ⟨hF0_cont, fun l a => ⟨?_, fun U => ?_⟩⟩
        · have heq : SUNHaarPoincareTensor.prodDeriv l a F0 = SUNHaarPoincareTensor.prodDeriv l a F := by
            funext W; unfold SUNHaarPoincareTensor.prodDeriv F0
            exact ((hF.2 l a).2 W |>.sub_const _).deriv
          rw [heq]; exact (hF.2 l a).1
        · have heq : SUNHaarPoincareTensor.prodDeriv l a F0 U =
              SUNHaarPoincareTensor.prodDeriv l a F U := by
            unfold SUNHaarPoincareTensor.prodDeriv F0
            exact ((hF.2 l a).2 U |>.sub_const _).deriv
          rw [heq]
          exact ((hF.2 l a).2 U).sub_const _
      have hD_eq : ∀ l a U, SUNHaarPoincareTensor.prodDeriv l a F U =
          SUNHaarPoincareTensor.prodDeriv l a F0 U := fun l a U => by
        unfold SUNHaarPoincareTensor.prodDeriv F0
        exact (((hF.2 l a).2 U).sub_const _).deriv.symm
      simp_rw [hD_eq]
      have hibp := integral_gibbs_prodGammaBilin_eq hS_c1 hF0_c1 (H := v_fun)
        (contDiff_evalProdMvPolyAmb 2 v_poly) (fun _ => rfl)
      change _ = ∫ U, F0 U * (-prodLangevinOp S v_fun U) ∂(gibbsMeasure S)
      rw [← hibp]
      unfold prodGammaBilin
      have hi : ∀ l a, Integrable (fun U =>
          SUNHaarPoincareTensor.prodDeriv l a F0 U *
            SUNHaarPoincareTensor.prodDeriv l a v_fun U) (gibbsMeasure S) := fun l a =>
        SUNHaarPoincareTensor.integrable_of_continuous_prod
          ((hF0_c1.2 l a).1.mul (SUNHaarPoincareTensor.continuous_prodDeriv_evalProdMvPoly l a v_poly))
      rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hi l a]
      exact Finset.sum_congr rfl fun l _ => (integral_finsetSum _ fun a _ => hi l a).symm
    have hLv_cont : Continuous (fun U => -prodLangevinOp S v_fun U) := by
      rw [show (fun U => -prodLangevinOp S v_fun U) =
          fun U => -WilsonHessianBakryEmery.langevinAmb (evalProdMvPolyAmb S_poly)
            (evalProdMvPolyAmb v_poly) (prodMatrixVal U) from
          funext fun U => congrArg Neg.neg (prodLangevinOp_eq_amb (S := S) (F := v_fun)
            (hS2.of_le (by norm_num)) (contDiff_evalProdMvPolyAmb 2 v_poly) (fun _ => rfl) (fun _ => rfl) U)]
      exact (WilsonHessianBakryEmery.contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 v_poly)
        (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal |>.neg
    have hsub : (fun U => (oneFormDiv S ψ U - F0 U) * (-prodLangevinOp S v_fun U)) =
        fun U => oneFormDiv S ψ U * (-prodLangevinOp S v_fun U) -
          F0 U * (-prodLangevinOp S v_fun U) := funext fun U => by ring
    have hi1 : Integrable (fun U => oneFormDiv S ψ U * (-prodLangevinOp S v_fun U)) μ :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod (hdiv_cont.mul hLv_cont)
    have hi2 : Integrable (fun U => F0 U * (-prodLangevinOp S v_fun U)) μ :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod (hF0_cont.mul hLv_cont)
    rw [hsub, integral_sub hi1 hi2, ← hQ_dv, ← hdF_dv]
    linarith [htest_dv]
  -- Step 6: Intrinsic Gibbs IBP on `G₀`: `⟨ψ, dG⟩ = ⟨d^*_μ ψ, G₀⟩`, then eliminate `ε`
  have hG_ibp' : ∑ l : ι, ∑ a : GellMannIndex N,
      ∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U ∂μ =
      ∫ U, oneFormDiv S ψ U * G0 U ∂μ := by
    have hG0_c1 : IsProdC1 N G0 := by
      refine ⟨hG0_cont, fun l a => ⟨?_, fun U => ?_⟩⟩
      · have heq : SUNHaarPoincareTensor.prodDeriv l a G0 = SUNHaarPoincareTensor.prodDeriv l a G := by
          funext W; unfold SUNHaarPoincareTensor.prodDeriv G0
          exact ((hG.2 l a).2 W |>.sub_const _).deriv
        rw [heq]; exact (hG.2 l a).1
      · have heq : SUNHaarPoincareTensor.prodDeriv l a G0 U =
            SUNHaarPoincareTensor.prodDeriv l a G U := by
          unfold SUNHaarPoincareTensor.prodDeriv G0
          exact ((hG.2 l a).2 U |>.sub_const _).deriv
        rw [heq]
        exact ((hG.2 l a).2 U).sub_const _
    have hD_eq : ∀ l a U, SUNHaarPoincareTensor.prodDeriv l a G U =
        SUNHaarPoincareTensor.prodDeriv l a G0 U := fun l a U => by
      unfold SUNHaarPoincareTensor.prodDeriv G0
      exact (((hG.2 l a).2 U).sub_const _).deriv.symm
    have hterm : ∀ l a, ∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U ∂μ =
        ∫ U, prodAdjDeriv S l a (ψ l a) U * G0 U ∂μ := by
      intro l a
      have h1 := integral_gibbs_prodDeriv_mul hS_c1 l a hG0_c1 (hψ_c1 l a)
      have hc1 : (fun U => ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U) =
          fun U => SUNHaarPoincareTensor.prodDeriv l a G0 U * ψ l a U :=
        funext fun U => by rw [hD_eq l a U, mul_comm]
      have hc2 : (fun U => prodAdjDeriv S l a (ψ l a) U * G0 U) =
          fun U => G0 U * prodAdjDeriv S l a (ψ l a) U :=
        funext fun U => mul_comm _ _
      rw [hc1, hc2, h1]
    have hint : ∀ l a, Integrable (fun U => prodAdjDeriv S l a (ψ l a) U * G0 U) μ := fun l a =>
      SUNHaarPoincareTensor.integrable_of_continuous_prod
        ((((hψ_c1 l a).2 l a).1.neg.add ((hS_c1.2 l a).1.mul (hψ_c1 l a).1)).mul hG0_cont)
    simp_rw [hterm, ← integral_finsetSum _ fun a _ => hint _ a]
    rw [← integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint l a]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    unfold oneFormDiv
    simp_rw [Finset.sum_mul]
  have hLv_cont : Continuous (fun U => -prodLangevinOp S v_fun U) := by
    rw [show (fun U => -prodLangevinOp S v_fun U) =
        fun U => -WilsonHessianBakryEmery.langevinAmb (evalProdMvPolyAmb S_poly)
          (evalProdMvPolyAmb v_poly) (prodMatrixVal U) from
        funext fun U => congrArg Neg.neg (prodLangevinOp_eq_amb (hS2.of_le (by norm_num))
          (contDiff_evalProdMvPolyAmb 2 v_poly) (fun _ => rfl) (fun _ => rfl) U)]
    exact (WilsonHessianBakryEmery.contDiff_langevinAmb hS2 (contDiff_evalProdMvPolyAmb 2 v_poly)
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous.comp continuous_prodMatrixVal |>.neg
  have hdiff_eq : (∑ l : ι, ∑ a : GellMannIndex N,
      ∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U ∂μ) -
      (∫ U, F0 U * G0 U ∂μ) =
      ∫ U, (oneFormDiv S ψ U - F0 U) * (G0 U - (-prodLangevinOp S v_fun U)) ∂μ := by
    rw [hG_ibp']
    have h1 : (∫ U, oneFormDiv S ψ U * G0 U ∂μ) - (∫ U, F0 U * G0 U ∂μ) =
        ∫ U, (oneFormDiv S ψ U - F0 U) * G0 U ∂μ := by
      have hi1 : Integrable (fun U => oneFormDiv S ψ U * G0 U) μ :=
        SUNHaarPoincareTensor.integrable_of_continuous_prod (hdiv_cont.mul hG0_cont)
      have hi2 : Integrable (fun U => F0 U * G0 U) μ :=
        SUNHaarPoincareTensor.integrable_of_continuous_prod (hF0_cont.mul hG0_cont)
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun U => by ring)
    rw [h1]
    have h2 : (fun U => (oneFormDiv S ψ U - F0 U) * (G0 U - (-prodLangevinOp S v_fun U))) =
        fun U => (oneFormDiv S ψ U - F0 U) * G0 U -
          (oneFormDiv S ψ U - F0 U) * (-prodLangevinOp S v_fun U) := funext fun U => by ring
    have hi3 : Integrable (fun U => (oneFormDiv S ψ U - F0 U) * G0 U) μ :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod ((hdiv_cont.sub hF0_cont).mul hG0_cont)
    have hi4 : Integrable (fun U => (oneFormDiv S ψ U - F0 U) * (-prodLangevinOp S v_fun U)) μ :=
      SUNHaarPoincareTensor.integrable_of_continuous_prod ((hdiv_cont.sub hF0_cont).mul hLv_cont)
    rw [h2, integral_sub hi3 hi4, horth, sub_zero]
  have hdiff_le : |(∑ l : ι, ∑ a : GellMannIndex N,
      ∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U ∂μ) -
      (∫ U, F0 U * G0 U ∂μ)| ≤ ε := by
    rw [hdiff_eq]
    have hcs := abs_integral_mul_le_l2Norm
      (f := fun U => oneFormDiv S ψ U - F0 U)
      (g := fun U => G0 U - (-prodLangevinOp S v_fun U))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) ((hdiv_cont.sub hF0_cont).pow 2))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ)
        ((hdiv_cont.sub hF0_cont).mul (hG0_cont.sub hLv_cont)))
      (SUNHaarPoincareTensor.integrable_of_continuous_prod (μ := μ) ((hG0_cont.sub hLv_cont).pow 2))
    have hneg_norm : l2Norm μ (fun U => G0 U - (-prodLangevinOp S v_fun U)) =
        l2Norm μ (fun U => -prodLangevinOp S v_fun U - G0 U) := by
      unfold l2Norm
      congr 1; refine integral_congr_ae (Eventually.of_forall fun U => by ring)
    rw [hneg_norm] at hcs
    calc |∫ U, (oneFormDiv S ψ U - F0 U) * (G0 U - (-prodLangevinOp S v_fun U)) ∂μ|
        ≤ l2Norm μ (fun U => oneFormDiv S ψ U - F0 U) *
            l2Norm μ (fun U => -prodLangevinOp S v_fun U - G0 U) := hcs
      _ ≤ C_F * (ε / (C_F + 1)) :=
          mul_le_mul hres_norm hv_approx.le (l2Norm_nonneg _ _) hCF_nn
      _ ≤ (C_F + 1) * (ε / (C_F + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by field_simp [show C_F + 1 ≠ 0 by linarith]
  have htri := abs_sub_le (∫ U, F0 U * G0 U ∂μ)
    (∑ l : ι, ∑ a : GellMannIndex N, ∫ U, ψ l a U * SUNHaarPoincareTensor.prodDeriv l a G U ∂μ) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at htri
  linarith

end WeightedOneFormWittenGalerkin

/-! ## 5. Sacred `V3Defs.PerTorusV3 Λ` Circular Distance `φ_R`, Weighted Hessian & Unconditional Decay -/

section PerTorusV3Lift

/-- Intrinsic `C¹` class on sacred `V3.PerConfigV3 N Λ`. -/
def IsPerC1 (N : ℕ) (Λ : SymmetricBox) (F : PerConfigV3 N Λ → ℝ) : Prop :=
  IsProdC1 N F

/-- Carré du champ `Γ(F)(U) = ∑_{l,a} (D_{l,a} F(U))²` on `V3.PerConfigV3 N Λ`. -/
def perGammaV3 (N : ℕ) (Λ : SymmetricBox) (F : PerConfigV3 N Λ → ℝ) (U : PerConfigV3 N Λ) : ℝ :=
  SUNHaarPoincareTensor.prodGamma F U

/-- Normalized 4D `SU(N)` Wilson Gibbs probability measure on sacred `V3.PerTorusV3 Λ`. -/
def perWilsonMeasureV3 (N : ℕ) (β : ℝ) (Λ : SymmetricBox) : Measure (PerConfigV3 N Λ) :=
  gibbsMeasure (perWilsonActionV3 (N := N) β Λ)

/-- Variance of a real observable under `perWilsonMeasureV3 N β Λ`. -/
def perWilsonVarV3 (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (F : PerConfigV3 N Λ → ℝ) : ℝ :=
  ∫ U : PerConfigV3 N Λ,
    (F U - ∫ V : PerConfigV3 N Λ, F V ∂(perWilsonMeasureV3 N β Λ)) ^ 2
    ∂(perWilsonMeasureV3 N β Λ)

/-- Dirichlet energy `E_{Λ,β}^{per}[Γ(F)]` on sacred `V3.PerTorusV3 Λ`. -/
def perDirichletEnergyV3 (N : ℕ) (Λ : SymmetricBox) (β : ℝ) (F : PerConfigV3 N Λ → ℝ) : ℝ :=
  ∫ U : PerConfigV3 N Λ, perGammaV3 N Λ F U ∂(perWilsonMeasureV3 N β Λ)

/-! ### 5.1 1-Lipschitz Periodic Circular Distance `perSlabDist` -/

/-- Graph distance on the cycle `ℤ / mℤ`. -/
def perCycleDist (m : ℕ) (x y : ZMod m) : ℕ :=
  min (x - y).val (m - (x - y).val)

lemma perCycleDist_self (m : ℕ) [NeZero m] (x : ZMod m) : perCycleDist m x x = 0 := by
  unfold perCycleDist
  simp

lemma perCycleDist_step_le (m : ℕ) [NeZero m] (t s : ZMod m) :
    perCycleDist m (t + 1) s ≤ perCycleDist m t s + 1 ∧
    perCycleDist m t s ≤ perCycleDist m (t + 1) s + 1 := by
  have hm : 0 < m := NeZero.pos m
  set d := (t - s).val
  have hd : d < m := ZMod.val_lt (t - s)
  have hstep : (t + 1 - s).val = (d + 1) % m := by
    have heq : t + 1 - s = (t - s) + (1 : ZMod m) := by ring
    rw [heq]
    have h1 : ((t - s) + (1 : ZMod m)).val = ((t - s).val + (1 : ZMod m).val) % m :=
      ZMod.val_add (t - s) 1
    rw [h1]
    by_cases hm1 : m = 1
    · subst hm1; simp [d, Nat.mod_one]
    · have : Fact (1 < m) := ⟨by omega⟩
      rw [ZMod.val_one]
  unfold perCycleDist
  rw [hstep]
  by_cases hwrap : d + 1 < m
  · rw [Nat.mod_eq_of_lt hwrap]
    omega
  · have hEq : d + 1 = m := by omega
    rw [hEq, Nat.mod_self]
    omega

/-- Reflected time slab `B_R = {0, -1, …, -(R+1)} ⊆ ZMod (2 * Lt)`. -/
def perReflSlab (Lt R : ℕ) : Finset (ZMod (2 * Lt)) :=
  (Finset.range (R + 2)).image (fun k : ℕ => -((k : ℕ) : ZMod (2 * Lt)))

lemma zero_mem_perReflSlab (Lt R : ℕ) : (0 : ZMod (2 * Lt)) ∈ perReflSlab Lt R := by
  unfold perReflSlab
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩

/-- Integer-valued periodic circular distance `φ_R(t)` from `t ∈ ZMod (2 * Lt)` to `B_R`. -/
def perSlabDistNat (Lt R : ℕ) (t : ZMod (2 * Lt)) : ℕ :=
  (perReflSlab Lt R).inf' ⟨0, zero_mem_perReflSlab Lt R⟩ (fun s => perCycleDist (2 * Lt) t s)

/-- Real-valued 1-Lipschitz periodic circular distance `φ_R(t)` on `ZMod (2 * Lt)`. -/
def perSlabDist (Lt R : ℕ) (t : ZMod (2 * Lt)) : ℝ :=
  (perSlabDistNat Lt R t : ℝ)

lemma perSlabDist_step_abs_le_one {Lt : ℕ} (hLt : 1 ≤ Lt) (R : ℕ) (t : ZMod (2 * Lt)) :
    |perSlabDist Lt R (t + 1) - perSlabDist Lt R t| ≤ 1 := by
  haveI : NeZero (2 * Lt) := ⟨by omega⟩
  have h1 : perSlabDistNat Lt R (t + 1) ≤ perSlabDistNat Lt R t + 1 := by
    obtain ⟨s, hs, hmin⟩ := Finset.exists_mem_eq_inf' ⟨0, zero_mem_perReflSlab Lt R⟩
      (fun s => perCycleDist (2 * Lt) t s)
    calc perSlabDistNat Lt R (t + 1)
        ≤ perCycleDist (2 * Lt) (t + 1) s := Finset.inf'_le _ hs
      _ ≤ perCycleDist (2 * Lt) t s + 1 := (perCycleDist_step_le (2 * Lt) t s).1
      _ = perSlabDistNat Lt R t + 1 := by rw [← hmin]; rfl
  have h2 : perSlabDistNat Lt R t ≤ perSlabDistNat Lt R (t + 1) + 1 := by
    obtain ⟨s, hs, hmin⟩ := Finset.exists_mem_eq_inf' ⟨0, zero_mem_perReflSlab Lt R⟩
      (fun s => perCycleDist (2 * Lt) (t + 1) s)
    calc perSlabDistNat Lt R t
        ≤ perCycleDist (2 * Lt) t s := Finset.inf'_le _ hs
      _ ≤ perCycleDist (2 * Lt) (t + 1) s + 1 := (perCycleDist_step_le (2 * Lt) t s).2
      _ = perSlabDistNat Lt R (t + 1) + 1 := by rw [← hmin]; rfl
  unfold perSlabDist
  have h1' : (perSlabDistNat Lt R (t + 1) : ℝ) ≤ (perSlabDistNat Lt R t : ℝ) + 1 := by
    exact_mod_cast h1
  have h2' : (perSlabDistNat Lt R t : ℝ) ≤ (perSlabDistNat Lt R (t + 1) : ℝ) + 1 := by
    exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma perSlabDist_eq_zero_of_mem {Lt : ℕ} (hLt : 1 ≤ Lt) (R : ℕ)
    {t : ZMod (2 * Lt)} (ht : t ∈ perReflSlab Lt R) :
    perSlabDist Lt R t = 0 := by
  haveI : NeZero (2 * Lt) := ⟨by omega⟩
  have hle : perSlabDistNat Lt R t ≤ 0 := by
    calc perSlabDistNat Lt R t
        ≤ perCycleDist (2 * Lt) t t := Finset.inf'_le _ ht
      _ = 0 := perCycleDist_self (2 * Lt) t
  have h0 : perSlabDistNat Lt R t = 0 := Nat.eq_zero_of_le_zero hle
  simp [perSlabDist, h0]

lemma perSlabDist_ge_of_shift_slab {Lt R n a : ℕ} (hLt : n + R + 1 ≤ Lt) (ha : a ≤ R) :
    (n : ℝ) ≤ perSlabDist Lt R ((a + n : ℕ) : ZMod (2 * Lt)) := by
  haveI : NeZero (2 * Lt) := ⟨by omega⟩
  have hnat : n ≤ perSlabDistNat Lt R ((a + n : ℕ) : ZMod (2 * Lt)) := by
    unfold perSlabDistNat
    refine Finset.le_inf' _ _ fun s hs => ?_
    rcases Finset.mem_image.mp hs with ⟨k, hk_range, rfl⟩
    have hk : k ≤ R + 1 := by
      have := Finset.mem_range.mp hk_range; omega
    have hdiff : ((a + n : ℕ) : ZMod (2 * Lt)) - (-((k : ℕ) : ZMod (2 * Lt))) =
        ((a + n + k : ℕ) : ZMod (2 * Lt)) := by
      push_cast; ring
    unfold perCycleDist
    rw [hdiff]
    have hlt : a + n + k < 2 * Lt := by omega
    rw [ZMod.val_natCast_of_lt hlt]
    omega
  unfold perSlabDist
  exact_mod_cast hnat

/-! ### 5.2 Exact Plaquette-Link Geometry on `V3.PerTorusV3 Λ` (Degree `≤ 6`) -/

/-- Backward unit step in direction `μ : Fin 4` on `PerTorusV3 Λ`. -/
def perShiftBackV3 {Λ : SymmetricBox} (x : PerTorusV3 Λ) (μ : Fin 4) : PerTorusV3 Λ :=
  Fin.cases (x.1 - 1, x.2) (fun i => (x.1, fun j => x.2 j - if j = i then 1 else 0)) μ

lemma perShiftV3_perShiftBackV3 {Λ : SymmetricBox} (x : PerTorusV3 Λ) (μ : Fin 4) :
    perShiftV3 (perShiftBackV3 x μ) μ = x := by
  cases μ using Fin.cases with
  | zero =>
      ext1
      · change x.1 - 1 + 1 = x.1; ring
      · rfl
  | succ i =>
      ext1
      · rfl
      · funext j
        change x.2 j - (if j = i then 1 else 0) + (if j = i then 1 else 0) = x.2 j
        ring

lemma perShiftBackV3_perShiftV3 {Λ : SymmetricBox} (x : PerTorusV3 Λ) (μ : Fin 4) :
    perShiftBackV3 (perShiftV3 x μ) μ = x := by
  cases μ using Fin.cases with
  | zero =>
      ext1
      · change x.1 + 1 - 1 = x.1; ring
      · rfl
  | succ i =>
      ext1
      · rfl
      · funext j
        change x.2 j + (if j = i then 1 else 0) - (if j = i then 1 else 0) = x.2 j
        ring

lemma perShiftV3_ne_self {Λ : SymmetricBox} (x : PerTorusV3 Λ) (μ : Fin 4) :
    perShiftV3 x μ ≠ x := by
  intro heq
  cases μ using Fin.cases with
  | zero =>
      have h1 : x.1 + 1 = x.1 := congrArg Prod.fst heq
      have h10 : (1 : ZMod (2 * Λ.Lt)) = 0 := by
        have := congrArg (· - x.1) h1
        simpa using this
      have hval := congrArg ZMod.val h10
      haveI : Fact (1 < 2 * Λ.Lt) := ⟨by have := Λ.hLt; omega⟩
      rw [ZMod.val_one, ZMod.val_zero] at hval
      omega
  | succ i =>
      have h2 := congrFun (congrArg Prod.snd heq) i
      simp only [perShiftV3, Fin.cases_succ, ↓reduceIte] at h2
      have h10 : (1 : ZMod (2 * Λ.Ls)) = 0 := by
        have := congrArg (· - x.2 i) h2
        simpa using this
      have hval := congrArg ZMod.val h10
      haveI : Fact (1 < 2 * Λ.Ls) := ⟨by have := Λ.hLs; omega⟩
      rw [ZMod.val_one, ZMod.val_zero] at hval
      omega

/-- The 4 boundary links of a periodic plaquette `p : PerPlaquetteV3 Λ`. -/
def perPlaqL1 {Λ : SymmetricBox} (p : PerPlaquetteV3 Λ) : PerLinkV3 Λ := (p.1, p.2.1.1)
def perPlaqL2 {Λ : SymmetricBox} (p : PerPlaquetteV3 Λ) : PerLinkV3 Λ := (perShiftV3 p.1 p.2.1.1, p.2.1.2)
def perPlaqL3 {Λ : SymmetricBox} (p : PerPlaquetteV3 Λ) : PerLinkV3 Λ := (perShiftV3 p.1 p.2.1.2, p.2.1.1)
def perPlaqL4 {Λ : SymmetricBox} (p : PerPlaquetteV3 Λ) : PerLinkV3 Λ := (p.1, p.2.1.2)

/-- Predicate that a periodic plaquette `p` contains link `l` in its boundary. -/
def perPlaquetteTouchesLink {Λ : SymmetricBox} (p : PerPlaquetteV3 Λ) (l : PerLinkV3 Λ) : Prop :=
  l = perPlaqL1 p ∨ l = perPlaqL2 p ∨ l = perPlaqL3 p ∨ l = perPlaqL4 p

instance instDecidableRel_perPlaquetteTouchesLink (Λ : SymmetricBox) :
    DecidableRel (perPlaquetteTouchesLink (Λ := Λ)) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

lemma perPlaq_links_pairwise_ne {Λ : SymmetricBox} (p : PerPlaquetteV3 Λ) :
    perPlaqL1 p ≠ perPlaqL2 p ∧ perPlaqL1 p ≠ perPlaqL3 p ∧ perPlaqL1 p ≠ perPlaqL4 p ∧
    perPlaqL2 p ≠ perPlaqL3 p ∧ perPlaqL2 p ≠ perPlaqL4 p ∧ perPlaqL3 p ≠ perPlaqL4 p := by
  have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  refine ⟨fun h => hne (congrArg Prod.snd h),
    fun h => (perShiftV3_ne_self p.1 p.2.1.2).symm (congrArg Prod.fst h),
    fun h => hne (congrArg Prod.snd h),
    fun h => hne.symm (congrArg Prod.snd h),
    fun h => perShiftV3_ne_self p.1 p.2.1.1 (congrArg Prod.fst h),
    fun h => hne (congrArg Prod.snd h)⟩

lemma sum_perPlaquetteTouchesLink {Λ : SymmetricBox} (p : PerPlaquetteV3 Λ)
    (f : PerLinkV3 Λ → ℝ) :
    (∑ l : PerLinkV3 Λ, if perPlaquetteTouchesLink p l then f l else 0) =
      f (perPlaqL1 p) + f (perPlaqL2 p) + f (perPlaqL3 p) + f (perPlaqL4 p) := by
  have ⟨h12, h13, h14, h23, h24, h34⟩ := perPlaq_links_pairwise_ne p
  have hfilt : (Finset.univ.filter (fun l : PerLinkV3 Λ => perPlaquetteTouchesLink p l)) =
      {perPlaqL1 p, perPlaqL2 p, perPlaqL3 p, perPlaqL4 p} := by
    ext l
    rw [Finset.mem_filter]
    simp [perPlaquetteTouchesLink]
  rw [← Finset.sum_filter, hfilt,
    Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_insert (by simp [h34]),
    Finset.sum_singleton]
  ring

/-- Every link on `PerTorusV3 Λ` touches at most `6` elementary plaquettes. -/
theorem card_perTouchingPlaquettes_le_six (Λ : SymmetricBox) (l : PerLinkV3 Λ) :
    (Finset.univ.filter (fun p : PerPlaquetteV3 Λ => perPlaquetteTouchesLink p l)).card ≤ 6 := by
  let dirs : Finset (Fin 4) := Finset.univ.erase l.2
  have hdirs_card : dirs.card = 3 := by
    simp [dirs]
  let mkPlaq : { τ : Fin 4 // τ ∈ dirs } × Bool → PerPlaquetteV3 Λ := fun ⟨⟨τ, hτ⟩, b⟩ =>
    have hne : τ ≠ l.2 := Finset.ne_of_mem_erase hτ
    if hlt : l.2 < τ then
      (if b then perShiftBackV3 l.1 τ else l.1, ⟨(l.2, τ), hlt⟩)
    else
      (if b then perShiftBackV3 l.1 τ else l.1, ⟨(τ, l.2), lt_of_le_of_ne (not_lt.mp hlt) hne⟩)
  have hsub : Finset.univ.filter (fun p : PerPlaquetteV3 Λ => perPlaquetteTouchesLink p l) ⊆
      Finset.univ.image mkPlaq := by
    intro p hp
    have ht : perPlaquetteTouchesLink p l := (Finset.mem_filter.mp hp).2
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
    have hμν' : μ < ν := hμν
    rcases ht with h1 | h2 | h3 | h4
    · -- l = (x, μ), τ = ν > μ
      have hx : l.1 = x := congrArg Prod.fst h1
      have hμ : l.2 = μ := congrArg Prod.snd h1
      have hν_mem : ν ∈ dirs := Finset.mem_erase.mpr ⟨by rw [hμ]; exact ne_of_gt hμν', Finset.mem_univ _⟩
      refine Finset.mem_image.mpr ⟨(⟨ν, hν_mem⟩, false), Finset.mem_univ _, ?_⟩
      dsimp only [mkPlaq]
      simp only [hμ, hx, hμν', ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    · -- l = (perShift x μ, ν), τ = μ < ν
      have hx : l.1 = perShiftV3 x μ := congrArg Prod.fst h2
      have hν : l.2 = ν := congrArg Prod.snd h2
      have hμ_mem : μ ∈ dirs := Finset.mem_erase.mpr ⟨by rw [hν]; exact ne_of_lt hμν', Finset.mem_univ _⟩
      refine Finset.mem_image.mpr ⟨(⟨μ, hμ_mem⟩, true), Finset.mem_univ _, ?_⟩
      dsimp only [mkPlaq]
      have hnot : ¬ (ν < μ) := not_lt.mpr hμν'.le
      simp only [hν, hx, hnot, ↓reduceDIte, ↓reduceIte, perShiftBackV3_perShiftV3]
    · -- l = (perShift x ν, μ), τ = ν > μ
      have hx : l.1 = perShiftV3 x ν := congrArg Prod.fst h3
      have hμ : l.2 = μ := congrArg Prod.snd h3
      have hν_mem : ν ∈ dirs := Finset.mem_erase.mpr ⟨by rw [hμ]; exact ne_of_gt hμν', Finset.mem_univ _⟩
      refine Finset.mem_image.mpr ⟨(⟨ν, hν_mem⟩, true), Finset.mem_univ _, ?_⟩
      dsimp only [mkPlaq]
      simp only [hμ, hx, hμν', ↓reduceDIte, ↓reduceIte, perShiftBackV3_perShiftV3]
    · -- l = (x, ν), τ = μ < ν
      have hx : l.1 = x := congrArg Prod.fst h4
      have hν : l.2 = ν := congrArg Prod.snd h4
      have hμ_mem : μ ∈ dirs := Finset.mem_erase.mpr ⟨by rw [hν]; exact ne_of_lt hμν', Finset.mem_univ _⟩
      refine Finset.mem_image.mpr ⟨(⟨μ, hμ_mem⟩, false), Finset.mem_univ _, ?_⟩
      dsimp only [mkPlaq]
      have hnot : ¬ (ν < μ) := not_lt.mpr hμν'.le
      simp only [hν, hx, hnot, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  calc (Finset.univ.filter (fun p : PerPlaquetteV3 Λ => perPlaquetteTouchesLink p l)).card
      ≤ (Finset.univ.image mkPlaq).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ({ τ : Fin 4 // τ ∈ dirs } × Bool)).card := Finset.card_image_le
    _ = dirs.card * 2 := by simp [Fintype.card_prod]
    _ = 6 := by rw [hdirs_card]

lemma perPlaq_link_slabDist_diff_le_one (Λ : SymmetricBox) (R : ℕ) (p : PerPlaquetteV3 Λ) :
    |perSlabDist Λ.Lt R (perPlaqL1 p).1.1 - perSlabDist Λ.Lt R (perPlaqL2 p).1.1| ≤ 1 ∧
    |perSlabDist Λ.Lt R (perPlaqL1 p).1.1 - perSlabDist Λ.Lt R (perPlaqL3 p).1.1| ≤ 1 ∧
    |perSlabDist Λ.Lt R (perPlaqL1 p).1.1 - perSlabDist Λ.Lt R (perPlaqL4 p).1.1| ≤ 1 ∧
    |perSlabDist Λ.Lt R (perPlaqL2 p).1.1 - perSlabDist Λ.Lt R (perPlaqL3 p).1.1| ≤ 1 ∧
    |perSlabDist Λ.Lt R (perPlaqL2 p).1.1 - perSlabDist Λ.Lt R (perPlaqL4 p).1.1| ≤ 1 ∧
    |perSlabDist Λ.Lt R (perPlaqL3 p).1.1 - perSlabDist Λ.Lt R (perPlaqL4 p).1.1| ≤ 1 := by
  have h1 : (perPlaqL1 p).1.1 = p.1.1 := rfl
  have h4 : (perPlaqL4 p).1.1 = p.1.1 := rfl
  have h3 : (perPlaqL3 p).1.1 = p.1.1 := by
    have hν0 : p.2.1.2 ≠ 0 := by have := p.2.2; omega
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hν0
    simp [perPlaqL3, ← hj, perShiftV3]
  have h2_step : |perSlabDist Λ.Lt R (perPlaqL2 p).1.1 - perSlabDist Λ.Lt R p.1.1| ≤ 1 := by
    cases hμ : p.2.1.1 using Fin.cases with
    | zero =>
        have ht : (perPlaqL2 p).1.1 = p.1.1 + 1 := by simp [perPlaqL2, hμ, perShiftV3]
        rw [ht]; exact perSlabDist_step_abs_le_one Λ.hLt R p.1.1
    | succ i =>
        have ht : (perPlaqL2 p).1.1 = p.1.1 := by simp [perPlaqL2, hμ, perShiftV3]
        rw [ht, sub_self, abs_zero]; exact zero_le_one
  rw [h1, h3, h4]
  refine ⟨by rw [abs_sub_comm]; exact h2_step, by simp, by simp, h2_step, h2_step, by simp⟩

/-! ### 5.3 Polynomial & Ambient Representation of `V3.perWilsonActionV3` -/

/-- Pair of real polynomials representing a complex entry `(re, im)`. -/
abbrev CPoly (N : ℕ) (ι : Type*) :=
  MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ ×
  MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ

def cPolyAdd {N : ℕ} {ι : Type*} (z w : CPoly N ι) : CPoly N ι := (z.1 + w.1, z.2 + w.2)
def cPolyMul {N : ℕ} {ι : Type*} (z w : CPoly N ι) : CPoly N ι :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def cPolyConj {N : ℕ} {ι : Type*} (z : CPoly N ι) : CPoly N ι := (z.1, -z.2)
def cPolySum {N : ℕ} {ι κ : Type*} (s : Finset κ) (f : κ → CPoly N ι) : CPoly N ι :=
  (∑ k ∈ s, (f k).1, ∑ k ∈ s, (f k).2)

def evalCPolyAmb {N : ℕ} {ι : Type*} (z : CPoly N ι)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) : ℂ :=
  ⟨evalProdMvPolyAmb z.1 V, evalProdMvPolyAmb z.2 V⟩

lemma evalCPolyAmb_mul {N : ℕ} {ι : Type*} (z w : CPoly N ι)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    evalCPolyAmb (cPolyMul z w) V = evalCPolyAmb z V * evalCPolyAmb w V := by
  apply Complex.ext <;> simp [evalCPolyAmb, cPolyMul, evalProdMvPolyAmb]

lemma evalCPolyAmb_conj {N : ℕ} {ι : Type*} (z : CPoly N ι)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    evalCPolyAmb (cPolyConj z) V = star (evalCPolyAmb z V) := by
  apply Complex.ext <;> simp [evalCPolyAmb, cPolyConj, evalProdMvPolyAmb]

lemma evalCPolyAmb_sum {N : ℕ} {ι κ : Type*} (s : Finset κ) (f : κ → CPoly N ι)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    evalCPolyAmb (cPolySum s f) V = ∑ k ∈ s, evalCPolyAmb (f k) V := by
  apply Complex.ext <;> simp [evalCPolyAmb, cPolySum, evalProdMvPolyAmb]

def matPolyLink {N : ℕ} {ι : Type*} (l : ι) (i j : Fin N) : CPoly N ι :=
  (MvPolynomial.X (l, (i, j, false)), MvPolynomial.X (l, (i, j, true)))

def matPolyStar {N : ℕ} {ι : Type*} (A : Fin N → Fin N → CPoly N ι) (i j : Fin N) : CPoly N ι :=
  cPolyConj (A j i)

def matPolyMul {N : ℕ} {ι : Type*} (A B : Fin N → Fin N → CPoly N ι) (i j : Fin N) : CPoly N ι :=
  cPolySum Finset.univ fun k : Fin N => cPolyMul (A i k) (B k j)

lemma evalCPolyAmb_matPolyLink {N : ℕ} {ι : Type*} (l : ι) (i j : Fin N)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    evalCPolyAmb (matPolyLink l i j) V = V l i j := by
  apply Complex.ext <;> simp [evalCPolyAmb, matPolyLink, evalProdMvPolyAmb,
    SUNHaarPoincareTensor.matCoordVal]

lemma evalCPolyAmb_matPolyStar {N : ℕ} {ι : Type*} (A : Fin N → Fin N → CPoly N ι)
    (M : Fin N → Fin N → ℂ) (V : WilsonHessianBakryEmery.BoxMatSpace ι N)
    (hA : ∀ i j, evalCPolyAmb (A i j) V = M i j) (i j : Fin N) :
    evalCPolyAmb (matPolyStar A i j) V = WilsonHessianBakryEmery.matStarAmb M i j := by
  unfold matPolyStar WilsonHessianBakryEmery.matStarAmb
  rw [evalCPolyAmb_conj, hA j i]

lemma evalCPolyAmb_matPolyMul {N : ℕ} {ι : Type*} (A B : Fin N → Fin N → CPoly N ι)
    (M₁ M₂ : Fin N → Fin N → ℂ) (V : WilsonHessianBakryEmery.BoxMatSpace ι N)
    (hA : ∀ i j, evalCPolyAmb (A i j) V = M₁ i j)
    (hB : ∀ i j, evalCPolyAmb (B i j) V = M₂ i j) (i j : Fin N) :
    evalCPolyAmb (matPolyMul A B i j) V = WilsonHessianBakryEmery.matMulAmb M₁ M₂ i j := by
  unfold matPolyMul WilsonHessianBakryEmery.matMulAmb
  rw [evalCPolyAmb_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [evalCPolyAmb_mul, hA i k, hB k j]

/-- Formal `MvPolynomial` representing the real part of a 4-link plaquette trace `Re Tr(U₁ U₂ U₃^* U₄^*)`. -/
def plaqTraceRePoly {N : ℕ} {ι : Type*} (l1 l2 l3 l4 : ι) :
    MvPolynomial (ι × SUNHaarPoincareTensor.MatCoord N) ℝ :=
  let H := matPolyMul (matPolyMul (matPolyMul (matPolyLink l1) (matPolyLink l2))
    (matPolyStar (matPolyLink l3))) (matPolyStar (matPolyLink l4))
  ∑ i : Fin N, (H i i).1

lemma evalProdMvPolyAmb_plaqTraceRePoly {N : ℕ} {ι : Type*} (l1 l2 l3 l4 : ι)
    (V : WilsonHessianBakryEmery.BoxMatSpace ι N) :
    evalProdMvPolyAmb (plaqTraceRePoly l1 l2 l3 l4) V =
      (∑ i : Fin N, WilsonHessianBakryEmery.matMulAmb
        (WilsonHessianBakryEmery.matMulAmb
          (WilsonHessianBakryEmery.matMulAmb (V l1) (V l2))
          (WilsonHessianBakryEmery.matStarAmb (V l3)))
        (WilsonHessianBakryEmery.matStarAmb (V l4)) i i).re := by
  unfold plaqTraceRePoly
  simp only [evalProdMvPolyAmb, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h12 := fun r s => evalCPolyAmb_matPolyMul (matPolyLink l1) (matPolyLink l2) (V l1) (V l2) V
    (fun a b => evalCPolyAmb_matPolyLink l1 a b V) (fun a b => evalCPolyAmb_matPolyLink l2 a b V) r s
  have h3s := fun r s => evalCPolyAmb_matPolyStar (matPolyLink l3) (V l3) V
    (fun a b => evalCPolyAmb_matPolyLink l3 a b V) r s
  have h4s := fun r s => evalCPolyAmb_matPolyStar (matPolyLink l4) (V l4) V
    (fun a b => evalCPolyAmb_matPolyLink l4 a b V) r s
  have h123 := fun r s => evalCPolyAmb_matPolyMul _ _ _ _ V h12 h3s r s
  have h1234 := evalCPolyAmb_matPolyMul _ _ _ _ V h123 h4s i i
  exact congrArg Complex.re h1234

/-- Formal polynomial representation of `V3.perWilsonActionV3 β Λ`. -/
def perWilsonActionPoly {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    MvPolynomial (PerLinkV3 Λ × SUNHaarPoincareTensor.MatCoord N) ℝ :=
  MvPolynomial.C β * ∑ p : PerPlaquetteV3 Λ,
    (MvPolynomial.C (1 : ℝ) - MvPolynomial.C ((1 : ℝ) / (N : ℝ)) *
      plaqTraceRePoly (perPlaqL1 p) (perPlaqL2 p) (perPlaqL3 p) (perPlaqL4 p))

lemma evalProdMvPoly_perWilsonActionPoly {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : PerConfigV3 N Λ) :
    SUNHaarPoincareTensor.evalProdMvPoly (perWilsonActionPoly β Λ) U =
      perWilsonActionV3 β Λ U := by
  unfold perWilsonActionPoly perWilsonActionV3 perPlaquetteDensityV3
  simp only [SUNHaarPoincareTensor.evalProdMvPoly, map_mul, map_sum, map_sub, MvPolynomial.eval_C]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  change evalProdMvPolyAmb (plaqTraceRePoly (perPlaqL1 p) (perPlaqL2 p) (perPlaqL3 p) (perPlaqL4 p))
    (prodMatrixVal U) = _
  rw [evalProdMvPolyAmb_plaqTraceRePoly]
  rfl

/-- Ambient smooth extension of `V3.perWilsonActionV3 β Λ`. -/
def perWilsonActionAmb {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    WilsonHessianBakryEmery.BoxMatSpace (PerLinkV3 Λ) N → ℝ :=
  evalProdMvPolyAmb (perWilsonActionPoly β Λ)

lemma perWilsonActionAmb_prodMatrixVal {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : PerConfigV3 N Λ) :
    perWilsonActionAmb β Λ (prodMatrixVal U) = perWilsonActionV3 β Λ U :=
  evalProdMvPoly_perWilsonActionPoly β Λ U

lemma continuous_perWilsonActionV3 {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    Continuous (perWilsonActionV3 (N := N) β Λ) := by
  rw [show perWilsonActionV3 (N := N) β Λ =
      SUNHaarPoincareTensor.evalProdMvPoly (perWilsonActionPoly β Λ) from
      funext fun U => (evalProdMvPoly_perWilsonActionPoly β Λ U).symm]
  exact SUNHaarPoincareTensor.continuous_evalProdMvPoly _

/-! ### 5.4 Weighted Bilinear Hessian Bound on `V3.PerTorusV3 Λ` for Any 1-Lipschitz Weight -/

/-- Parallel-transported tangent fields on a periodic plaquette `p`. -/
def perPlaqPT1 {N : ℕ} {Λ : SymmetricBox} (_U : PerConfigV3 N Λ)
    (X : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) (p : PerPlaquetteV3 Λ) : Matrix (Fin N) (Fin N) ℂ :=
  X (perPlaqL1 p)

def perPlaqPT2 {N : ℕ} {Λ : SymmetricBox} (U : PerConfigV3 N Λ)
    (X : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) (p : PerPlaquetteV3 Λ) : Matrix (Fin N) (Fin N) ℂ :=
  (U (perPlaqL1 p)).1 * X (perPlaqL2 p) * ((U (perPlaqL1 p))⁻¹).1

def perPlaqPT3 {N : ℕ} {Λ : SymmetricBox} (U : PerConfigV3 N Λ)
    (X : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) (p : PerPlaquetteV3 Λ) : Matrix (Fin N) (Fin N) ℂ :=
  let W3 := U (perPlaqL1 p) * U (perPlaqL2 p) * (U (perPlaqL3 p))⁻¹;
  -(W3.1 * X (perPlaqL3 p) * (W3⁻¹).1)

def perPlaqPT4 {N : ℕ} {Λ : SymmetricBox} (U : PerConfigV3 N Λ)
    (X : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) (p : PerPlaquetteV3 Λ) : Matrix (Fin N) (Fin N) ℂ :=
  let W4 := perPlaquetteHolonomyV3 U p;
  -(W4.1 * X (perPlaqL4 p) * (W4⁻¹).1)

lemma perPlaqPT_isInsuN {N : ℕ} {Λ : SymmetricBox} (U : PerConfigV3 N Λ)
    {X : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (p : PerPlaquetteV3 Λ) :
    LoopEquations.IsInsuN (perPlaqPT1 U X p) ∧ LoopEquations.IsInsuN (perPlaqPT2 U X p) ∧
    LoopEquations.IsInsuN (perPlaqPT3 U X p) ∧ LoopEquations.IsInsuN (perPlaqPT4 U X p) := by
  refine ⟨hX _, WilsonHessianBakryEmery.isInsuN_conj_sun _ (hX _), ?_, ?_⟩
  · exact WilsonHessianBakryEmery.isInsuN_neg (WilsonHessianBakryEmery.isInsuN_conj_sun _ (hX _))
  · exact WilsonHessianBakryEmery.isInsuN_neg (WilsonHessianBakryEmery.isInsuN_conj_sun _ (hX _))

lemma g1NormSq_perPlaqPT {N : ℕ} {Λ : SymmetricBox} (U : PerConfigV3 N Λ)
    {X : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (p : PerPlaquetteV3 Λ) :
    WilsonHessianBakryEmery.g1NormSq (perPlaqPT1 U X p) =
      WilsonHessianBakryEmery.g1NormSq (X (perPlaqL1 p)) ∧
    WilsonHessianBakryEmery.g1NormSq (perPlaqPT2 U X p) =
      WilsonHessianBakryEmery.g1NormSq (X (perPlaqL2 p)) ∧
    WilsonHessianBakryEmery.g1NormSq (perPlaqPT3 U X p) =
      WilsonHessianBakryEmery.g1NormSq (X (perPlaqL3 p)) ∧
    WilsonHessianBakryEmery.g1NormSq (perPlaqPT4 U X p) =
      WilsonHessianBakryEmery.g1NormSq (X (perPlaqL4 p)) := by
  have ⟨h1, h2, h3, h4⟩ := perPlaqPT_isInsuN U hX p
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [WilsonHessianBakryEmery.g1NormSq_eq_two_mul_frobNormSq h2,
      WilsonHessianBakryEmery.g1NormSq_eq_two_mul_frobNormSq (hX _)]
    exact congrArg (2 * ·) (WilsonHessianBakryEmery.frobNormSq_conj_sun _ _)
  · rw [WilsonHessianBakryEmery.g1NormSq_eq_two_mul_frobNormSq h3,
      WilsonHessianBakryEmery.g1NormSq_eq_two_mul_frobNormSq (hX _)]
    dsimp only [perPlaqPT3]
    rw [WilsonHessianBakryEmery.frobNormSq_neg, WilsonHessianBakryEmery.frobNormSq_conj_sun]
  · rw [WilsonHessianBakryEmery.g1NormSq_eq_two_mul_frobNormSq h4,
      WilsonHessianBakryEmery.g1NormSq_eq_two_mul_frobNormSq (hX _)]
    dsimp only [perPlaqPT4]
    rw [WilsonHessianBakryEmery.frobNormSq_neg, WilsonHessianBakryEmery.frobNormSq_conj_sun]

def perPlaqBilinHessKernel {N : ℕ} {Λ : SymmetricBox} (U : PerConfigV3 N Λ)
    (Z W : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) (p : PerPlaquetteV3 Λ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let Z1 := perPlaqPT1 U Z p; let Z2 := perPlaqPT2 U Z p
  let Z3 := perPlaqPT3 U Z p; let Z4 := perPlaqPT4 U Z p
  let W1 := perPlaqPT1 U W p; let W2 := perPlaqPT2 U W p
  let W3 := perPlaqPT3 U W p; let W4 := perPlaqPT4 U W p
  W1 * Z1 + W2 * Z2 + Z3 * W3 + Z4 * W4 +
    (W1 * Z2 + Z1 * W2) + (W1 * Z3 + Z1 * W3) + (W1 * Z4 + Z1 * W4) +
    (W2 * Z3 + Z2 * W3) + (W2 * Z4 + Z2 * W4) + (W3 * Z4 + Z3 * W4)

def perPlaqBilinCurveMat {N : ℕ} {Λ : SymmetricBox} (U : PerConfigV3 N Λ)
    (Z W : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) (p : PerPlaquetteV3 Λ) (s t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let l1 := perPlaqL1 p; let l2 := perPlaqL2 p; let l3 := perPlaqL3 p; let l4 := perPlaqL4 p
  (NormedSpace.exp (t • W l1) * NormedSpace.exp (s • Z l1) * (U l1).1) *
  (NormedSpace.exp (t • W l2) * NormedSpace.exp (s • Z l2) * (U l2).1) *
  (((U l3)⁻¹).1 * NormedSpace.exp ((-s) • Z l3) * NormedSpace.exp ((-t) • W l3)) *
  (((U l4)⁻¹).1 * NormedSpace.exp ((-s) • Z l4) * NormedSpace.exp ((-t) • W l4))

lemma perPlaqBilinCurveMat_eq_exp_pt {N : ℕ} {Λ : SymmetricBox} (U : PerConfigV3 N Λ)
    (Z W : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) (p : PerPlaquetteV3 Λ) (s t : ℝ) :
    perPlaqBilinCurveMat U Z W p s t =
      (NormedSpace.exp (t • perPlaqPT1 U W p) * NormedSpace.exp (s • perPlaqPT1 U Z p)) *
      (NormedSpace.exp (t • perPlaqPT2 U W p) * NormedSpace.exp (s • perPlaqPT2 U Z p)) *
      (NormedSpace.exp (s • perPlaqPT3 U Z p) * NormedSpace.exp (t • perPlaqPT3 U W p)) *
      (NormedSpace.exp (s • perPlaqPT4 U Z p) * NormedSpace.exp (t • perPlaqPT4 U W p)) *
      (perPlaquetteHolonomyV3 U p).1 := by
  let g1 := U (perPlaqL1 p); let g2 := U (perPlaqL2 p)
  let g3 := U (perPlaqL3 p); let g4 := U (perPlaqL4 p)
  let W3 := g1 * g2 * g3⁻¹; let W4 := perPlaquetteHolonomyV3 U p
  have h2 : NormedSpace.exp (t • perPlaqPT2 U W p) * NormedSpace.exp (s • perPlaqPT2 U Z p) =
      g1.1 * (NormedSpace.exp (t • W (perPlaqL2 p)) *
        NormedSpace.exp (s • Z (perPlaqL2 p))) * (g1⁻¹).1 := by
    rw [HelfferSjostrandDecay.exp_mul_exp_conj_sun g1]
    congr 2
    · change t • (g1.1 * W _ * (g1⁻¹).1) = _; simp only [Matrix.smul_mul, Matrix.mul_smul]
    · change s • (g1.1 * Z _ * (g1⁻¹).1) = _; simp only [Matrix.smul_mul, Matrix.mul_smul]
  have h3 : NormedSpace.exp (s • perPlaqPT3 U Z p) * NormedSpace.exp (t • perPlaqPT3 U W p) =
      W3.1 * (NormedSpace.exp ((-s) • Z (perPlaqL3 p)) *
        NormedSpace.exp ((-t) • W (perPlaqL3 p))) * (W3⁻¹).1 := by
    rw [HelfferSjostrandDecay.exp_mul_exp_conj_sun W3]
    congr 2
    · change s • -(W3.1 * Z _ * (W3⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
    · change t • -(W3.1 * W _ * (W3⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have h4 : NormedSpace.exp (s • perPlaqPT4 U Z p) * NormedSpace.exp (t • perPlaqPT4 U W p) =
      W4.1 * (NormedSpace.exp ((-s) • Z (perPlaqL4 p)) *
        NormedSpace.exp ((-t) • W (perPlaqL4 p))) * (W4⁻¹).1 := by
    rw [HelfferSjostrandDecay.exp_mul_exp_conj_sun W4]
    congr 2
    · change s • -(W4.1 * Z _ * (W4⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
    · change t • -(W4.1 * W _ * (W4⁻¹).1) = _
      simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have hW4invW4 : (W4⁻¹).1 * W4.1 = 1 := by change (W4⁻¹ * W4).1 = 1; rw [inv_mul_cancel]; rfl
  have hW3invW4 : (W3⁻¹).1 * W4.1 = (g4⁻¹).1 := by
    change (W3⁻¹ * (W3 * g4⁻¹)).1 = (g4⁻¹).1; rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hg1invW3 : (g1⁻¹).1 * W3.1 = (g2 * g3⁻¹).1 := by
    change (g1⁻¹ * (g1 * g2 * g3⁻¹)).1 = (g2 * g3⁻¹).1
    rw [mul_assoc g1 g2 g3⁻¹, ← mul_assoc g1⁻¹ g1, inv_mul_cancel, one_mul]
  rw [h2, h3, h4]
  calc perPlaqBilinCurveMat U Z W p s t
      = (NormedSpace.exp (t • W (perPlaqL1 p)) * NormedSpace.exp (s • Z (perPlaqL1 p)) * g1.1) *
        (NormedSpace.exp (t • W (perPlaqL2 p)) * NormedSpace.exp (s • Z (perPlaqL2 p)) * (g2 * g3⁻¹).1) *
        (NormedSpace.exp ((-s) • Z (perPlaqL3 p)) * NormedSpace.exp ((-t) • W (perPlaqL3 p)) * (g4⁻¹).1) *
        (NormedSpace.exp ((-s) • Z (perPlaqL4 p)) * NormedSpace.exp ((-t) • W (perPlaqL4 p))) := by
          unfold perPlaqBilinCurveMat; dsimp only [g1, g2, g3, g4]
          simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = (NormedSpace.exp (t • W (perPlaqL1 p)) * NormedSpace.exp (s • Z (perPlaqL1 p))) *
        (g1.1 * (NormedSpace.exp (t • W (perPlaqL2 p)) * NormedSpace.exp (s • Z (perPlaqL2 p))) *
          ((g1⁻¹).1 * W3.1)) *
        (NormedSpace.exp ((-s) • Z (perPlaqL3 p)) * NormedSpace.exp ((-t) • W (perPlaqL3 p)) *
          ((W3⁻¹).1 * W4.1)) *
        (NormedSpace.exp ((-s) • Z (perPlaqL4 p)) * NormedSpace.exp ((-t) • W (perPlaqL4 p)) *
          ((W4⁻¹).1 * W4.1)) := by
          rw [hg1invW3, hW3invW4, hW4invW4, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by dsimp only [W4]; simp only [perPlaqPT1, Matrix.mul_assoc]

lemma perWilsonActionAmb_eq_sum_plaq {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (V : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) :
    perWilsonActionAmb β Λ (fun l => V l) =
      β * ∑ p : PerPlaquetteV3 Λ,
        (1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (V (perPlaqL1 p) * V (perPlaqL2 p) *
            star (V (perPlaqL3 p)) * star (V (perPlaqL4 p)))).re) := by
  let Vb : WilsonHessianBakryEmery.BoxMatSpace (PerLinkV3 Λ) N := fun l => V l
  change perWilsonActionAmb β Λ Vb = _
  unfold perWilsonActionAmb perWilsonActionPoly
  simp only [evalProdMvPolyAmb, map_mul, map_sum, map_sub, MvPolynomial.eval_C]
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg (fun x => 1 - ((1 : ℝ) / (N : ℝ)) * x) ?_
  have hp := evalProdMvPolyAmb_plaqTraceRePoly (perPlaqL1 p) (perPlaqL2 p) (perPlaqL3 p) (perPlaqL4 p) Vb
  refine hp.trans ?_
  simp only [Vb, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply,
    WilsonHessianBakryEmery.matMulAmb, WilsonHessianBakryEmery.matStarAmb, Complex.star_def]

lemma perWilsonActionAmb_along_bilin_geodesic {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : PerConfigV3 N Λ) (Z W : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
    (hZ : ∀ l, LoopEquations.IsInsuN (Z l)) (hW : ∀ l, LoopEquations.IsInsuN (W l)) (s t : ℝ) :
    perWilsonActionAmb β Λ (fun l => NormedSpace.exp (t • W l) * (NormedSpace.exp (s • Z l) * (U l).1)) =
      β * ∑ p : PerPlaquetteV3 Λ,
        (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (perPlaqBilinCurveMat U Z W p s t)).re) := by
  let V : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ :=
    fun l => NormedSpace.exp (t • W l) * (NormedSpace.exp (s • Z l) * (U l).1)
  have h1 := perWilsonActionAmb_eq_sum_plaq β Λ V
  refine h1.trans (congrArg (β * ·) (Finset.sum_congr rfl fun p _ => ?_))
  have hstar : ∀ l : PerLinkV3 Λ,
      star (V l) = ((U l)⁻¹).1 * NormedSpace.exp ((-s) • Z l) * NormedSpace.exp ((-t) • W l) := by
    intro l
    have hUinv : star (U l).1 = ((U l)⁻¹).1 := rfl
    dsimp only [V]
    rw [star_mul, star_mul, hUinv,
      WilsonHessianBakryEmery.exp_neg_smul_eq_star_exp_smul (hZ l) s,
      WilsonHessianBakryEmery.exp_neg_smul_eq_star_exp_smul (hW l) t]
  have hmat : V (perPlaqL1 p) * V (perPlaqL2 p) * star (V (perPlaqL3 p)) * star (V (perPlaqL4 p)) =
      perPlaqBilinCurveMat U Z W p s t := by
    rw [hstar, hstar]
    dsimp only [V]
    unfold perPlaqBilinCurveMat
    simp only [Matrix.mul_assoc]
  rw [hmat]

lemma sum_boxLeftDerivAmb_perWilsonActionAmb_eq_sum_plaq {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : PerConfigV3 N Λ) (z w : PerLinkV3 Λ → GellMannIndex N → ℝ) :
    ∑ k : PerLinkV3 Λ, ∑ b : GellMannIndex N, ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N,
      z k b * w l a *
        WilsonHessianBakryEmery.boxLeftDerivAmb k b
          (WilsonHessianBakryEmery.boxLeftDerivAmb l a (perWilsonActionAmb β Λ)) (prodMatrixVal U) =
    β * ∑ p : PerPlaquetteV3 Λ,
      (-((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (perPlaqBilinHessKernel U
          (fun k => ∑ b : GellMannIndex N, z k b • gellMann N b)
          (fun l => ∑ a : GellMannIndex N, w l a • gellMann N a) p *
          (perPlaquetteHolonomyV3 U p).1)).re) := by
  let Z : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ := fun k => ∑ b, z k b • gellMann N b
  let W : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ := fun l => ∑ a, w l a • gellMann N a
  have hZ : ∀ k, LoopEquations.IsInsuN (Z k) := fun k =>
    WilsonHessianBakryEmery.isInsuN_sum_real_smul Finset.univ (z k) (gellMann N)
      (fun b _ => gellMann_isInsuN N b)
  have hW : ∀ l, LoopEquations.IsInsuN (W l) := fun l =>
    WilsonHessianBakryEmery.isInsuN_sum_real_smul Finset.univ (w l) (gellMann N)
      (fun a _ => gellMann_isInsuN N a)
  have hS3 : ContDiff ℝ 3 (perWilsonActionAmb (N := N) β Λ) := contDiff_evalProdMvPolyAmb 3 _
  have hS1 : ContDiff ℝ 1 (perWilsonActionAmb (N := N) β Λ) := hS3.of_le (by norm_num)
  have hplaq : ∀ p : PerPlaquetteV3 Λ, ∃ g' : ℝ → ℝ,
      (∀ s : ℝ, HasDerivAt
        (fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (perPlaqBilinCurveMat U Z W p s t)).re) (g' s) 0) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (perPlaqBilinHessKernel U Z W p *
            (perPlaquetteHolonomyV3 U p).1)).re) 0 := by
    intro p
    obtain ⟨g', hg1, hg2⟩ := HelfferSjostrandDecay.hasMixedDeriv_plaquetteDensity (N := N)
      (perPlaqPT1 U Z p) (perPlaqPT2 U Z p) (perPlaqPT3 U Z p) (perPlaqPT4 U Z p)
      (perPlaqPT1 U W p) (perPlaqPT2 U W p) (perPlaqPT3 U W p) (perPlaqPT4 U W p)
      (perPlaquetteHolonomyV3 U p).1
    refine ⟨g', fun s => ?_, hg2⟩
    have heq : (fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (perPlaqBilinCurveMat U Z W p s t)).re) =
        fun t : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (
            (NormedSpace.exp (t • perPlaqPT1 U W p) * NormedSpace.exp (s • perPlaqPT1 U Z p)) *
            (NormedSpace.exp (t • perPlaqPT2 U W p) * NormedSpace.exp (s • perPlaqPT2 U Z p)) *
            (NormedSpace.exp (s • perPlaqPT3 U Z p) * NormedSpace.exp (t • perPlaqPT3 U W p)) *
            (NormedSpace.exp (s • perPlaqPT4 U Z p) * NormedSpace.exp (t • perPlaqPT4 U W p)) *
            (perPlaquetteHolonomyV3 U p).1)).re :=
      funext fun t => by rw [perPlaqBilinCurveMat_eq_exp_pt U Z W p s t]
    rw [heq]; exact hg1 s
  choose g' hg1 hg2 using hplaq
  have hmatch_s : ∀ s : ℝ,
      (∑ l : PerLinkV3 Λ, WilsonHessianBakryEmery.boxLeftDerivMatAmb l (W l) (perWilsonActionAmb β Λ)
        (fun m => NormedSpace.exp (s • Z m) * (U m).1)) =
      β * ∑ p : PerPlaquetteV3 Λ, g' p s := by
    intro s
    let Vs : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ := fun m => NormedSpace.exp (s • Z m) * (U m).1
    have hd_lhs := WilsonHessianBakryEmery.hasDerivAt_comp_boxGeodesic Vs W hS1 0
    have h0 : (fun m : PerLinkV3 Λ => NormedSpace.exp ((0 : ℝ) • W m) * Vs m) = Vs := by
      funext m; simp [NormedSpace.exp_zero]
    rw [h0] at hd_lhs
    have hd_rhs : HasDerivAt
        (fun t : ℝ => perWilsonActionAmb β Λ (fun m => NormedSpace.exp (t • W m) * Vs m))
        (β * ∑ p : PerPlaquetteV3 Λ, g' p s) 0 := by
      have hfun : (fun t : ℝ => perWilsonActionAmb β Λ (fun m => NormedSpace.exp (t • W m) * Vs m)) =
          fun t : ℝ => β * ∑ p : PerPlaquetteV3 Λ,
            (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (perPlaqBilinCurveMat U Z W p s t)).re) :=
        funext fun t => perWilsonActionAmb_along_bilin_geodesic β Λ U Z W hZ hW s t
      rw [hfun]
      exact (HasDerivAt.fun_sum fun p _ => hg1 p s).const_mul β
    exact hd_lhs.unique hd_rhs
  have hG1 : ContDiff ℝ 1 (fun V : WilsonHessianBakryEmery.BoxMatSpace (PerLinkV3 Λ) N =>
      ∑ l : PerLinkV3 Λ, WilsonHessianBakryEmery.boxLeftDerivMatAmb l (W l) (perWilsonActionAmb β Λ) V) :=
    ContDiff.sum fun l _ => WilsonHessianBakryEmery.contDiff_boxLeftDerivMatAmb l (W l) hS3 (by norm_num)
  have hd_s_lhs := WilsonHessianBakryEmery.hasDerivAt_comp_boxGeodesic (fun l => (U l).1) Z hG1 0
  have h0 : (fun m : PerLinkV3 Λ => NormedSpace.exp ((0 : ℝ) • Z m) * (U m).1) = prodMatrixVal U := by
    funext m; simp [prodMatrixVal, NormedSpace.exp_zero]
  rw [h0] at hd_s_lhs
  have hd_s_rhs : HasDerivAt
      (fun s : ℝ => β * ∑ p : PerPlaquetteV3 Λ, g' p s)
      (β * ∑ p : PerPlaquetteV3 Λ,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (perPlaqBilinHessKernel U Z W p * (perPlaquetteHolonomyV3 U p).1)).re)) 0 :=
    (HasDerivAt.fun_sum fun p _ => hg2 p).const_mul β
  rw [funext hmatch_s] at hd_s_lhs
  have heq_main := hd_s_lhs.unique hd_s_rhs
  have hWl1 : ∀ l : PerLinkV3 Λ,
      ContDiff ℝ 1 (WilsonHessianBakryEmery.boxLeftDerivMatAmb l (W l) (perWilsonActionAmb β Λ)) := fun l =>
    WilsonHessianBakryEmery.contDiff_boxLeftDerivMatAmb l (W l) hS3 (by norm_num)
  have hDla1 : ∀ (l : PerLinkV3 Λ) (a : GellMannIndex N),
      ContDiff ℝ 1 (WilsonHessianBakryEmery.boxLeftDerivAmb l a (perWilsonActionAmb β Λ)) := fun l a =>
    WilsonHessianBakryEmery.contDiff_boxLeftDerivAmb l a hS3 (by norm_num)
  have hexpand :
      ∑ k : PerLinkV3 Λ, WilsonHessianBakryEmery.boxLeftDerivMatAmb k (Z k)
        (fun V => ∑ l : PerLinkV3 Λ, WilsonHessianBakryEmery.boxLeftDerivMatAmb l (W l)
          (perWilsonActionAmb β Λ) V) (prodMatrixVal U) =
      ∑ k : PerLinkV3 Λ, ∑ b : GellMannIndex N, ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N,
        z k b * w l a *
          WilsonHessianBakryEmery.boxLeftDerivAmb k b
            (WilsonHessianBakryEmery.boxLeftDerivAmb l a (perWilsonActionAmb β Λ)) (prodMatrixVal U) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_sum_mat k Finset.univ (fun b => z k b • gellMann N b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_smul_mat,
      WilsonHessianBakryEmery.boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
        (fun l => WilsonHessianBakryEmery.boxLeftDerivMatAmb l (W l) (perWilsonActionAmb β Λ))
        (fun l _ => hWl1 l), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hinner : WilsonHessianBakryEmery.boxLeftDerivMatAmb l (W l) (perWilsonActionAmb β Λ) =
        fun V => ∑ a : GellMannIndex N, w l a *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a (perWilsonActionAmb β Λ) V := by
      funext V
      rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_sum_mat l Finset.univ (fun a => w l a • gellMann N a)]
      exact Finset.sum_congr rfl fun a _ =>
        WilsonHessianBakryEmery.boxLeftDerivMatAmb_smul_mat l (w l a) (gellMann N a) _ V
    rw [hinner, WilsonHessianBakryEmery.boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
      (fun a V => w l a * WilsonHessianBakryEmery.boxLeftDerivAmb l a (perWilsonActionAmb β Λ) V)
      (fun a _ => contDiff_const.mul (hDla1 l a)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [WilsonHessianBakryEmery.boxLeftDerivMatAmb_const_mul k (gellMann N b) (w l a) (hDla1 l a)]
    change z k b * (w l a * WilsonHessianBakryEmery.boxLeftDerivAmb k b
      (WilsonHessianBakryEmery.boxLeftDerivAmb l a (perWilsonActionAmb β Λ)) (prodMatrixVal U)) = _
    ring
  rw [← hexpand]
  exact heq_main

/-- Real-weight cross-pair trace bound for `|x - y| ≤ 1`. -/
lemma abs_re_trace_weighted_pair_real_le {N : ℕ} {α x y : ℝ} (hα : 0 ≤ α)
    (hxy : |x - y| ≤ 1)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : LoopEquations.IsInsuN A) (hB : LoopEquations.IsInsuN B)
    (Up : SUN N) :
    |(Matrix.trace (
        (Real.exp (-α * x) • A * (Real.exp (α * y) • B) +
         Real.exp (α * x) • A * (Real.exp (-α * y) • B)) * Up.1)).re| ≤
      Real.exp α * Real.sqrt (WilsonHessianBakryEmery.g1NormSq A) *
        Real.sqrt (WilsonHessianBakryEmery.g1NormSq B) := by
  have ⟨hlo, hhi⟩ := abs_le.mp hxy
  have hcomb :
      (Real.exp (-α * x) • A * (Real.exp (α * y) • B) +
       Real.exp (α * x) • A * (Real.exp (-α * y) • B)) * Up.1 =
      (Real.exp (α * (y - x)) + Real.exp (α * (x - y))) • (A * B * Up.1) := by
    have h1 : Real.exp (-α * x) * Real.exp (α * y) = Real.exp (α * (y - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (α * x) * Real.exp (-α * y) = Real.exp (α * (x - y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, ← add_smul, Matrix.smul_mul]
  rw [hcomb, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, abs_mul]
  have hcoeff_nn : 0 ≤ Real.exp (α * (y - x)) + Real.exp (α * (x - y)) :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [abs_of_nonneg hcoeff_nn]
  have h1 : Real.exp (α * (y - x)) ≤ Real.exp α := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (α * (x - y)) ≤ Real.exp α := Real.exp_le_exp.mpr (by nlinarith)
  have htr := WilsonHessianBakryEmery.abs_re_trace_mul_mul_sun_le hA hB Up
  have hle1 := mul_le_mul (add_le_add h1 h2) htr (abs_nonneg _) (by linarith [Real.exp_pos α])
  linarith

lemma abs_re_trace_weighted_diag_real_le {N : ℕ} (α x : ℝ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : LoopEquations.IsInsuN A) (Up : SUN N) :
    |(Matrix.trace ((Real.exp (-α * x) • A * (Real.exp (α * x) • A)) * Up.1)).re| ≤
      (1 / 2 : ℝ) * WilsonHessianBakryEmery.g1NormSq A := by
  have h1 : Real.exp (-α * x) * Real.exp (α * x) = 1 := by rw [← Real.exp_add]; simp
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, one_smul]
  calc |(Matrix.trace (A * A * Up.1)).re|
      ≤ (1 / 2 : ℝ) * Real.sqrt (WilsonHessianBakryEmery.g1NormSq A) *
          Real.sqrt (WilsonHessianBakryEmery.g1NormSq A) :=
        WilsonHessianBakryEmery.abs_re_trace_mul_mul_sun_le hA hA Up
    _ = (1 / 2 : ℝ) * (Real.sqrt (WilsonHessianBakryEmery.g1NormSq A) *
          Real.sqrt (WilsonHessianBakryEmery.g1NormSq A)) := by ring
    _ = (1 / 2 : ℝ) * WilsonHessianBakryEmery.g1NormSq A := by
        rw [Real.mul_self_sqrt (WilsonHessianBakryEmery.g1NormSq_nonneg_of_isInsuN hA)]

lemma abs_re_trace_weighted_diag_rev_real_le {N : ℕ} (α x : ℝ)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : LoopEquations.IsInsuN A) (Up : SUN N) :
    |(Matrix.trace ((Real.exp (α * x) • A * (Real.exp (-α * x) • A)) * Up.1)).re| ≤
      (1 / 2 : ℝ) * WilsonHessianBakryEmery.g1NormSq A := by
  have h1 : Real.exp (α * x) * Real.exp (-α * x) = 1 := by rw [← Real.exp_add]; simp
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, one_smul]
  calc |(Matrix.trace (A * A * Up.1)).re|
      ≤ (1 / 2 : ℝ) * Real.sqrt (WilsonHessianBakryEmery.g1NormSq A) *
          Real.sqrt (WilsonHessianBakryEmery.g1NormSq A) :=
        WilsonHessianBakryEmery.abs_re_trace_mul_mul_sun_le hA hA Up
    _ = (1 / 2 : ℝ) * (Real.sqrt (WilsonHessianBakryEmery.g1NormSq A) *
          Real.sqrt (WilsonHessianBakryEmery.g1NormSq A)) := by ring
    _ = (1 / 2 : ℝ) * WilsonHessianBakryEmery.g1NormSq A := by
        rw [Real.mul_self_sqrt (WilsonHessianBakryEmery.g1NormSq_nonneg_of_isInsuN hA)]

/-- **Global Weighted Bilinear Hessian Bound on `V3.PerTorusV3 Λ`** for ANY 1-Lipschitz link
    function `φ_link : PerLinkV3 Λ → ℝ` (uniform in torus size `Λ`!). -/
theorem abs_weighted_perWilsonHessian_le {N : ℕ} (Λ : SymmetricBox) {β α : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α) (φ_link : PerLinkV3 Λ → ℝ)
    (hLip : ∀ p : PerPlaquetteV3 Λ,
      |φ_link (perPlaqL1 p) - φ_link (perPlaqL2 p)| ≤ 1 ∧
      |φ_link (perPlaqL1 p) - φ_link (perPlaqL3 p)| ≤ 1 ∧
      |φ_link (perPlaqL1 p) - φ_link (perPlaqL4 p)| ≤ 1 ∧
      |φ_link (perPlaqL2 p) - φ_link (perPlaqL3 p)| ≤ 1 ∧
      |φ_link (perPlaqL2 p) - φ_link (perPlaqL4 p)| ≤ 1 ∧
      |φ_link (perPlaqL3 p) - φ_link (perPlaqL4 p)| ≤ 1)
    (U : PerConfigV3 N Λ) (d : PerLinkV3 Λ → GellMannIndex N → ℝ) :
    |∑ k : PerLinkV3 Λ, ∑ b : GellMannIndex N, ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N,
      Real.exp (2 * α * φ_link k) * d k b * d l a *
        WilsonHessianBakryEmery.boxLeftDerivAmb k b
          (WilsonHessianBakryEmery.boxLeftDerivAmb l a (perWilsonActionAmb β Λ)) (prodMatrixVal U)| ≤
    (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) *
      ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N, Real.exp (2 * α * φ_link l) * (d l a) ^ 2 := by
  let c : PerLinkV3 Λ → GellMannIndex N → ℝ := fun l a => Real.exp (α * φ_link l) * d l a
  let z : PerLinkV3 Λ → GellMannIndex N → ℝ := fun k b => Real.exp (α * φ_link k) * c k b
  let w : PerLinkV3 Λ → GellMannIndex N → ℝ := fun l a => Real.exp (-α * φ_link l) * c l a
  let V : PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ := fun l => ∑ a, c l a • gellMann N a
  have hV : ∀ l, LoopEquations.IsInsuN (V l) := fun l =>
    WilsonHessianBakryEmery.isInsuN_sum_real_smul Finset.univ (c l) (gellMann N)
      (fun a _ => gellMann_isInsuN N a)
  have hzw : ∀ k b l a, Real.exp (2 * α * φ_link k) * d k b * d l a = z k b * w l a := by
    intro k b l a
    have hk : Real.exp (α * φ_link k) * Real.exp (α * φ_link k) = Real.exp (2 * α * φ_link k) := by
      rw [← Real.exp_add]; congr 1; ring
    have hl : Real.exp (-α * φ_link l) * Real.exp (α * φ_link l) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp only [z, w, c]
    calc Real.exp (2 * α * φ_link k) * d k b * d l a
        = (Real.exp (α * φ_link k) * Real.exp (α * φ_link k)) * d k b *
            ((Real.exp (-α * φ_link l) * Real.exp (α * φ_link l)) * d l a) := by
          rw [hk, hl, one_mul]
      _ = _ := by ring
  have hlhs : (∑ k : PerLinkV3 Λ, ∑ b : GellMannIndex N, ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N,
      Real.exp (2 * α * φ_link k) * d k b * d l a *
        WilsonHessianBakryEmery.boxLeftDerivAmb k b
          (WilsonHessianBakryEmery.boxLeftDerivAmb l a (perWilsonActionAmb β Λ)) (prodMatrixVal U)) =
      ∑ k : PerLinkV3 Λ, ∑ b : GellMannIndex N, ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N,
        z k b * w l a *
          WilsonHessianBakryEmery.boxLeftDerivAmb k b
            (WilsonHessianBakryEmery.boxLeftDerivAmb l a (perWilsonActionAmb β Λ)) (prodMatrixVal U) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [hzw]
  rw [hlhs, sum_boxLeftDerivAmb_perWilsonActionAmb_eq_sum_plaq β Λ U z w]
  have hZ_eq : (fun k : PerLinkV3 Λ => ∑ b, z k b • gellMann N b) =
      fun k => Real.exp (α * φ_link k) • V k := by
    funext k; dsimp only [z, V]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => (smul_smul _ _ _).symm
  have hW_eq : (fun l : PerLinkV3 Λ => ∑ a, w l a • gellMann N a) =
      fun l => Real.exp (-α * φ_link l) • V l := by
    funext l; dsimp only [w, V]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => (smul_smul _ _ _).symm
  rw [hZ_eq, hW_eq, abs_mul, abs_of_nonneg hβ]
  -- Single-plaquette bound
  have hplaq_le : ∀ p : PerPlaquetteV3 Λ,
      |-((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (perPlaqBilinHessKernel U
          (fun k => Real.exp (α * φ_link k) • V k)
          (fun l => Real.exp (-α * φ_link l) • V l) p *
          (perPlaquetteHolonomyV3 U p).1)).re| ≤
      ((1 + 3 * Real.exp α) / (2 * (N : ℝ))) *
        (∑ l : PerLinkV3 Λ, if perPlaquetteTouchesLink p l then
          WilsonHessianBakryEmery.g1NormSq (V l) else 0) := by
    intro p
    rw [sum_perPlaquetteTouchesLink p (fun l => WilsonHessianBakryEmery.g1NormSq (V l))]
    let Y1 := perPlaqPT1 U V p; let Y2 := perPlaqPT2 U V p
    let Y3 := perPlaqPT3 U V p; let Y4 := perPlaqPT4 U V p
    let Up := perPlaquetteHolonomyV3 U p
    have ⟨hY1, hY2, hY3, hY4⟩ := perPlaqPT_isInsuN U hV p
    have ⟨hg1, hg2, hg3, hg4⟩ := g1NormSq_perPlaqPT U hV p
    have ⟨h12, h13, h14, h23, h24, h34⟩ := hLip p
    let φP : PerLinkV3 Λ → ℝ := fun l => Real.exp (α * φ_link l)
    let φM : PerLinkV3 Λ → ℝ := fun l => Real.exp (-α * φ_link l)
    have hsc : ∀ (ψ : PerLinkV3 Λ → ℝ),
        perPlaqPT1 U (fun k => ψ k • V k) p = ψ (perPlaqL1 p) • Y1 ∧
        perPlaqPT2 U (fun k => ψ k • V k) p = ψ (perPlaqL2 p) • Y2 ∧
        perPlaqPT3 U (fun k => ψ k • V k) p = ψ (perPlaqL3 p) • Y3 ∧
        perPlaqPT4 U (fun k => ψ k • V k) p = ψ (perPlaqL4 p) • Y4 := fun ψ =>
      ⟨rfl, by simp [perPlaqPT2, Y2, Matrix.mul_smul, Matrix.smul_mul],
       by simp [perPlaqPT3, Y3, Matrix.mul_smul, Matrix.smul_mul, smul_neg],
       by simp [perPlaqPT4, Y4, Matrix.mul_smul, Matrix.smul_mul, smul_neg]⟩
    have ⟨hZ1, hZ2, hZ3, hZ4⟩ := hsc φP
    have ⟨hW1, hW2, hW3, hW4⟩ := hsc φM
    have htr_split :
        (Matrix.trace (perPlaqBilinHessKernel U
          (fun k => φP k • V k) (fun l => φM l • V l) p * Up.1)).re =
        (Matrix.trace ((φM (perPlaqL1 p) • Y1 * (φP (perPlaqL1 p) • Y1)) * Up.1)).re +
        (Matrix.trace ((φM (perPlaqL2 p) • Y2 * (φP (perPlaqL2 p) • Y2)) * Up.1)).re +
        (Matrix.trace ((φP (perPlaqL3 p) • Y3 * (φM (perPlaqL3 p) • Y3)) * Up.1)).re +
        (Matrix.trace ((φP (perPlaqL4 p) • Y4 * (φM (perPlaqL4 p) • Y4)) * Up.1)).re +
        (Matrix.trace ((φM (perPlaqL1 p) • Y1 * (φP (perPlaqL2 p) • Y2) +
                        φP (perPlaqL1 p) • Y1 * (φM (perPlaqL2 p) • Y2)) * Up.1)).re +
        (Matrix.trace ((φM (perPlaqL1 p) • Y1 * (φP (perPlaqL3 p) • Y3) +
                        φP (perPlaqL1 p) • Y1 * (φM (perPlaqL3 p) • Y3)) * Up.1)).re +
        (Matrix.trace ((φM (perPlaqL1 p) • Y1 * (φP (perPlaqL4 p) • Y4) +
                        φP (perPlaqL1 p) • Y1 * (φM (perPlaqL4 p) • Y4)) * Up.1)).re +
        (Matrix.trace ((φM (perPlaqL2 p) • Y2 * (φP (perPlaqL3 p) • Y3) +
                        φP (perPlaqL2 p) • Y2 * (φM (perPlaqL3 p) • Y3)) * Up.1)).re +
        (Matrix.trace ((φM (perPlaqL2 p) • Y2 * (φP (perPlaqL4 p) • Y4) +
                        φP (perPlaqL2 p) • Y2 * (φM (perPlaqL4 p) • Y4)) * Up.1)).re +
        (Matrix.trace ((φM (perPlaqL3 p) • Y3 * (φP (perPlaqL4 p) • Y4) +
                        φP (perPlaqL3 p) • Y3 * (φM (perPlaqL4 p) • Y4)) * Up.1)).re := by
      unfold perPlaqBilinHessKernel
      dsimp only
      rw [hZ1, hZ2, hZ3, hZ4, hW1, hW2, hW3, hW4]
      simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    have hd1 := abs_re_trace_weighted_diag_real_le α (φ_link (perPlaqL1 p)) hY1 Up
    have hd2 := abs_re_trace_weighted_diag_real_le α (φ_link (perPlaqL2 p)) hY2 Up
    have hd3 := abs_re_trace_weighted_diag_rev_real_le α (φ_link (perPlaqL3 p)) hY3 Up
    have hd4 := abs_re_trace_weighted_diag_rev_real_le α (φ_link (perPlaqL4 p)) hY4 Up
    have hc12 := abs_re_trace_weighted_pair_real_le hα h12 hY1 hY2 Up
    have hc13 := abs_re_trace_weighted_pair_real_le hα h13 hY1 hY3 Up
    have hc14 := abs_re_trace_weighted_pair_real_le hα h14 hY1 hY4 Up
    have hc23 := abs_re_trace_weighted_pair_real_le hα h23 hY2 hY3 Up
    have hc24 := abs_re_trace_weighted_pair_real_le hα h24 hY2 hY4 Up
    have hc34 := abs_re_trace_weighted_pair_real_le hα h34 hY3 hY4 Up
    let n1 := Real.sqrt (WilsonHessianBakryEmery.g1NormSq Y1)
    let n2 := Real.sqrt (WilsonHessianBakryEmery.g1NormSq Y2)
    let n3 := Real.sqrt (WilsonHessianBakryEmery.g1NormSq Y3)
    let n4 := Real.sqrt (WilsonHessianBakryEmery.g1NormSq Y4)
    have hsq1 : n1 ^ 2 = WilsonHessianBakryEmery.g1NormSq Y1 :=
      Real.sq_sqrt (WilsonHessianBakryEmery.g1NormSq_nonneg_of_isInsuN hY1)
    have hsq2 : n2 ^ 2 = WilsonHessianBakryEmery.g1NormSq Y2 :=
      Real.sq_sqrt (WilsonHessianBakryEmery.g1NormSq_nonneg_of_isInsuN hY2)
    have hsq3 : n3 ^ 2 = WilsonHessianBakryEmery.g1NormSq Y3 :=
      Real.sq_sqrt (WilsonHessianBakryEmery.g1NormSq_nonneg_of_isInsuN hY3)
    have hsq4 : n4 ^ 2 = WilsonHessianBakryEmery.g1NormSq Y4 :=
      Real.sq_sqrt (WilsonHessianBakryEmery.g1NormSq_nonneg_of_isInsuN hY4)
    have hamgm : n1 * n2 + n1 * n3 + n1 * n4 + n2 * n3 + n2 * n4 + n3 * n4 ≤
        (3 / 2 : ℝ) * (n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2) := by
      nlinarith [sq_nonneg (n1 - n2), sq_nonneg (n1 - n3), sq_nonneg (n1 - n4),
        sq_nonneg (n2 - n3), sq_nonneg (n2 - n4), sq_nonneg (n3 - n4)]
    have habs_tr :
        |(Matrix.trace (perPlaqBilinHessKernel U
          (fun k => φP k • V k) (fun l => φM l • V l) p * Up.1)).re| ≤
        ((1 + 3 * Real.exp α) / 2) *
          (WilsonHessianBakryEmery.g1NormSq (V (perPlaqL1 p)) +
           WilsonHessianBakryEmery.g1NormSq (V (perPlaqL2 p)) +
           WilsonHessianBakryEmery.g1NormSq (V (perPlaqL3 p)) +
           WilsonHessianBakryEmery.g1NormSq (V (perPlaqL4 p))) := by
      rw [htr_split, ← hg1, ← hg2, ← hg3, ← hg4]
      have hmul_amgm : Real.exp α * (n1 * n2 + n1 * n3 + n1 * n4 + n2 * n3 + n2 * n4 + n3 * n4) ≤
          Real.exp α * ((3 / 2 : ℝ) * (WilsonHessianBakryEmery.g1NormSq Y1 +
            WilsonHessianBakryEmery.g1NormSq Y2 + WilsonHessianBakryEmery.g1NormSq Y3 +
            WilsonHessianBakryEmery.g1NormSq Y4)) := by
        rw [← hsq1, ← hsq2, ← hsq3, ← hsq4]
        exact mul_le_mul_of_nonneg_left hamgm (Real.exp_pos α).le
      have htri : ∀ a1 a2 a3 a4 b1 b2 b3 b4 b5 b6 : ℝ,
          |a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 + b5 + b6| ≤
            |a1| + |a2| + |a3| + |a4| + |b1| + |b2| + |b3| + |b4| + |b5| + |b6| :=
        fun a1 a2 a3 a4 b1 b2 b3 b4 b5 b6 => by
        linarith [abs_add_le (a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4 + b5) b6,
          abs_add_le (a1 + a2 + a3 + a4 + b1 + b2 + b3 + b4) b5,
          abs_add_le (a1 + a2 + a3 + a4 + b1 + b2 + b3) b4,
          abs_add_le (a1 + a2 + a3 + a4 + b1 + b2) b3,
          abs_add_le (a1 + a2 + a3 + a4 + b1) b2,
          abs_add_le (a1 + a2 + a3 + a4) b1,
          abs_add_le (a1 + a2 + a3) a4, abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
      refine (htri _ _ _ _ _ _ _ _ _ _).trans ?_
      have heq12 : Real.exp α * n1 * n2 = Real.exp α * (n1 * n2) := by ring
      have heq13 : Real.exp α * n1 * n3 = Real.exp α * (n1 * n3) := by ring
      have heq14 : Real.exp α * n1 * n4 = Real.exp α * (n1 * n4) := by ring
      have heq23 : Real.exp α * n2 * n3 = Real.exp α * (n2 * n3) := by ring
      have heq24 : Real.exp α * n2 * n4 = Real.exp α * (n2 * n4) := by ring
      have heq34 : Real.exp α * n3 * n4 = Real.exp α * (n3 * n4) := by ring
      linarith
    have hN_nn : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
    rw [abs_mul, abs_neg, abs_of_nonneg hN_nn]
    exact (mul_le_mul_of_nonneg_left habs_tr hN_nn).trans_eq (by ring)
  have hswap : ∑ p : PerPlaquetteV3 Λ, ∑ l : PerLinkV3 Λ,
      (if perPlaquetteTouchesLink p l then WilsonHessianBakryEmery.g1NormSq (V l) else 0) ≤
      6 * ∑ l : PerLinkV3 Λ, WilsonHessianBakryEmery.g1NormSq (V l) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hcount : (∑ p : PerPlaquetteV3 Λ,
        if perPlaquetteTouchesLink p l then WilsonHessianBakryEmery.g1NormSq (V l) else 0) =
        ((Finset.univ.filter (fun p : PerPlaquetteV3 Λ => perPlaquetteTouchesLink p l)).card : ℝ) *
          WilsonHessianBakryEmery.g1NormSq (V l) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcount]
    have hcard : ((Finset.univ.filter (fun p : PerPlaquetteV3 Λ =>
        perPlaquetteTouchesLink p l)).card : ℝ) ≤ 6 := by
      exact_mod_cast card_perTouchingPlaquettes_le_six Λ l
    exact mul_le_mul_of_nonneg_right hcard (WilsonHessianBakryEmery.g1NormSq_nonneg_of_isInsuN (hV l))
  have hnorm : ∑ l : PerLinkV3 Λ, WilsonHessianBakryEmery.g1NormSq (V l) =
      ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N, Real.exp (2 * α * φ_link l) * (d l a) ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [WilsonHessianBakryEmery.g1NormSq_sum_gellMann (c l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [c]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hcoeff_nn : (0 : ℝ) ≤ (1 + 3 * Real.exp α) / (2 * (N : ℝ)) := by positivity
  calc β * |∑ p : PerPlaquetteV3 Λ, _|
      ≤ β * ∑ p : PerPlaquetteV3 Λ, |-((1 : ℝ) / (N : ℝ)) * _| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ
    _ ≤ β * ∑ p : PerPlaquetteV3 Λ, ((1 + 3 * Real.exp α) / (2 * (N : ℝ))) *
          (∑ l : PerLinkV3 Λ, if perPlaquetteTouchesLink p l then
            WilsonHessianBakryEmery.g1NormSq (V l) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hplaq_le p) hβ
    _ = β * (((1 + 3 * Real.exp α) / (2 * (N : ℝ))) *
          ∑ p : PerPlaquetteV3 Λ, ∑ l : PerLinkV3 Λ,
            if perPlaquetteTouchesLink p l then WilsonHessianBakryEmery.g1NormSq (V l) else 0) := by
        rw [← Finset.mul_sum]
    _ ≤ β * (((1 + 3 * Real.exp α) / (2 * (N : ℝ))) *
          (6 * ∑ l : PerLinkV3 Λ, WilsonHessianBakryEmery.g1NormSq (V l))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hswap hcoeff_nn) hβ
    _ = (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) *
          ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N, Real.exp (2 * α * φ_link l) * (d l a) ^ 2 := by
        rw [hnorm]; ring

/-! ### 5.5 Unconditional Poincaré, OS Two-Point Decay & Iterated Thermodynamic Limit Survival -/

/-- **Result 1 — Unconditional Volume-Uniform Poincaré Spectral Gap on Sacred `V3.PerTorusV3 Λ`**
    for ALL `N ≥ 2`, `Λ : SymmetricBox`, `0 ≤ β < N² / 48`, and ALL intrinsic `IsPerC1 N Λ F`. -/
theorem perTorusV3_unconditional_poincare {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β : ℝ}
    (hβ : 0 ≤ β) (hβ_lt : β < (N : ℝ) ^ 2 / 48)
    {F : PerConfigV3 N Λ → ℝ} (hF : IsPerC1 N Λ F) :
    perWilsonVarV3 N β Λ F ≤
      ((N : ℝ) / 4 - 12 * β / (N : ℝ))⁻¹ *
        ∫ U : PerConfigV3 N Λ, perGammaV3 N Λ F U ∂(perWilsonMeasureV3 N β Λ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set κ0 : ℝ := (N : ℝ) / 4 - 12 * β / (N : ℝ)
  have hκ0 : 0 < κ0 := by
    have h1 : 12 * β / (N : ℝ) < (N : ℝ) / 4 := by
      rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 4)]; nlinarith
    dsimp [κ0]; linarith
  have hHess0 : ∀ (U : PerConfigV3 N Λ) (d : PerLinkV3 Λ → GellMannIndex N → ℝ),
      |∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N, ∑ k : PerLinkV3 Λ, ∑ b : GellMannIndex N,
        (1 : ℝ) * d l a * d k b *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a
            (WilsonHessianBakryEmery.boxLeftDerivAmb k b (perWilsonActionAmb β Λ))
            (prodMatrixVal U)| ≤
      ((N : ℝ) / 4 - κ0) * ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N, (1 : ℝ) * (d l a) ^ 2 := by
    intro U d
    have h := abs_weighted_perWilsonHessian_le Λ hβ le_rfl (fun _ => (0 : ℝ))
      (fun _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) U d
    simp only [mul_zero, Real.exp_zero] at h
    have hc : (3 * β / (N : ℝ)) * (1 + 3 * (1 : ℝ)) = (N : ℝ) / 4 - κ0 := by dsimp [κ0]; ring
    rw [hc] at h
    exact h
  unfold perWilsonActionAmb at hHess0
  have hmain := unconditional_weighted_hs_decay_generic hN (perWilsonActionPoly β Λ)
    (fun _ => (0 : ℝ)) (α := 0) (κ_α := κ0) (κ0 := κ0) le_rfl hκ0 hκ0
    (by simpa only [mul_zero, Real.exp_zero] using hHess0) hHess0 hF hF 0 0
    (fun _ hl => (lt_irrefl (0 : ℝ) hl).elim) (fun _ hl => (lt_irrefl (0 : ℝ) hl).elim)
  have hS_eq : SUNHaarPoincareTensor.evalProdMvPoly (perWilsonActionPoly β Λ) =
      perWilsonActionV3 (N := N) β Λ :=
    funext fun U => evalProdMvPoly_perWilsonActionPoly β Λ U
  simp only [hS_eq, sub_self, mul_zero, Real.exp_zero, mul_one] at hmain
  have hvar_eq : ∫ U, (F U - ∫ V, F V ∂(perWilsonMeasureV3 N β Λ)) *
      (F U - ∫ V, F V ∂(perWilsonMeasureV3 N β Λ)) ∂(perWilsonMeasureV3 N β Λ) =
      perWilsonVarV3 N β Λ F := by
    unfold perWilsonVarV3
    exact integral_congr_ae (Eventually.of_forall fun U => (sq _).symm)
  have hvar_nn : 0 ≤ perWilsonVarV3 N β Λ F := integral_nonneg fun _ => sq_nonneg _
  have hgam_nn : 0 ≤ ∫ U, perGammaV3 N Λ F U ∂(perWilsonMeasureV3 N β Λ) :=
    integral_nonneg fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change |∫ U, (F U - ∫ V, F V ∂(perWilsonMeasureV3 N β Λ)) *
      (F U - ∫ V, F V ∂(perWilsonMeasureV3 N β Λ)) ∂(perWilsonMeasureV3 N β Λ)| ≤
    κ0⁻¹ * Real.sqrt (∫ U, perGammaV3 N Λ F U ∂(perWilsonMeasureV3 N β Λ)) *
      Real.sqrt (∫ U, perGammaV3 N Λ F U ∂(perWilsonMeasureV3 N β Λ)) at hmain
  rw [hvar_eq, abs_of_nonneg hvar_nn, mul_assoc, Real.mul_self_sqrt hgam_nn] at hmain
  exact hmain

/-- Real part of `V3.perOSConnectedPairingV3` equals the real Gibbs covariance on `PerConfigV3 N Λ`. -/
lemma re_perOSConnectedPairingV3_eq_cov {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {F G : GaugeConfig N → ℝ}
    (hF : Continuous (fun W : PerConfigV3 N Λ => F (timeReflectConfig (liftPerConfigV3 W))))
    (hG : Continuous (fun W : PerConfigV3 N Λ => G (liftPerConfigV3 W))) :
    (perOSConnectedPairingV3 (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => (F V : ℂ)) (fun V => (G V : ℂ))).re =
    ∫ U : PerConfigV3 N Λ,
      (F (timeReflectConfig (liftPerConfigV3 U)) -
        ∫ V, F (timeReflectConfig (liftPerConfigV3 V)) ∂(perWilsonMeasureV3 N β Λ)) *
      (G (liftPerConfigV3 U) -
        ∫ V, G (liftPerConfigV3 V) ∂(perWilsonMeasureV3 N β Λ))
      ∂(perWilsonMeasureV3 N β Λ) := by
  have hS_cont := continuous_perWilsonActionV3 (N := N) β Λ
  haveI : IsProbabilityMeasure (perWilsonMeasureV3 N β Λ) := gibbsMeasure_isProbability hS_cont
  let f : PerConfigV3 N Λ → ℝ := fun W => F (timeReflectConfig (liftPerConfigV3 W))
  let g : PerConfigV3 N Λ → ℝ := fun W => G (liftPerConfigV3 W)
  have hexp_real : ∀ (H : GaugeConfig N → ℝ),
      perTorusExpectationV3 (SUNHaar.sunHaarMeasure N) β Λ (fun V => (H V : ℂ)) =
      ((∫ U : PerConfigV3 N Λ, H (liftPerConfigV3 U) ∂(perWilsonMeasureV3 N β Λ) : ℝ) : ℂ) := by
    intro H
    unfold perTorusExpectationV3
    have hint : (∫ U : PerConfigV3 N Λ,
        ((perWilsonWeightV3 β Λ U : ℂ) * (H (liftPerConfigV3 U) : ℂ))
        ∂(Measure.pi (fun _ : PerLinkV3 Λ => SUNHaar.sunHaarMeasure N))) =
        ((∫ U : PerConfigV3 N Λ, perWilsonWeightV3 β Λ U * H (liftPerConfigV3 U)
          ∂(prodHaarMeasure N (PerLinkV3 Λ)) : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_mul]
      exact integral_ofReal
    rw [hint, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    exact (integral_gibbsMeasure_eq hS_cont (fun U => H (liftPerConfigV3 U))).symm
  have hprod : (fun V : GaugeConfig N => star (F (timeReflectConfig V) : ℂ) * (G V : ℂ)) =
      fun V => ((F (timeReflectConfig V) * G V : ℝ) : ℂ) := by
    funext V; simp [Complex.ofReal_mul]
  unfold perOSConnectedPairingV3
  rw [hprod, hexp_real (fun V => F (timeReflectConfig V) * G V),
    hexp_real (fun V => F (timeReflectConfig V)), hexp_real G]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_re]
  set mf := ∫ V, f V ∂(perWilsonMeasureV3 N β Λ)
  set mg := ∫ V, g V ∂(perWilsonMeasureV3 N β Λ)
  have hsplit : (fun U => (f U - mf) * (g U - mg)) =
      fun U => ((f U * g U - mf * g U) - mg * f U) + mf * mg := by funext U; ring
  have hf_int : Integrable f (perWilsonMeasureV3 N β Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod hF
  have hg_int : Integrable g (perWilsonMeasureV3 N β Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod hG
  have hfg_int : Integrable (fun U => f U * g U) (perWilsonMeasureV3 N β Λ) :=
    SUNHaarPoincareTensor.integrable_of_continuous_prod (hF.mul hG)
  have hmfg_int : Integrable (fun U => mf * g U) (perWilsonMeasureV3 N β Λ) := hg_int.const_mul mf
  have hmgf_int : Integrable (fun U => mg * f U) (perWilsonMeasureV3 N β Λ) := hf_int.const_mul mg
  have h12_int : Integrable (fun U => f U * g U - mf * g U) (perWilsonMeasureV3 N β Λ) :=
    hfg_int.sub hmfg_int
  have h123_int : Integrable (fun U => f U * g U - mf * g U - mg * f U) (perWilsonMeasureV3 N β Λ) :=
    h12_int.sub hmgf_int
  change (∫ U, f U * g U ∂(perWilsonMeasureV3 N β Λ)) - mf * mg =
    ∫ U, (f U - mf) * (g U - mg) ∂(perWilsonMeasureV3 N β Λ)
  rw [hsplit, integral_add h123_int (integrable_const _), integral_sub h12_int hmgf_int,
    integral_sub hfg_int hmfg_int, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  dsimp only [mf, mg]; ring

lemma prodDeriv_perRefl_eq_zero_of_slabDist_pos {N : ℕ} (Λ : SymmetricBox) (R : ℕ)
    {F : GaugeConfig N → ℝ}
    (hsupp : ∀ U V : GaugeConfig N,
      (∀ m : Link, 0 ≤ m.site 0 → m.site 0 ≤ (R : ℤ) → U m = V m) → F U = F V)
    (l : PerLinkV3 Λ) (hl : 0 < perSlabDist Λ.Lt R l.1.1) (a : GellMannIndex N)
    (W : PerConfigV3 N Λ) :
    SUNHaarPoincareTensor.prodDeriv l a
      (fun U => F (timeReflectConfig (liftPerConfigV3 U))) W = 0 := by
  have hconst : (fun t : ℝ => F (timeReflectConfig (liftPerConfigV3
      (Function.update W l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * W l))))) =
      fun _ => F (timeReflectConfig (liftPerConfigV3 W)) := by
    funext t
    refine hsupp _ _ fun m hm0 hmR => ?_
    unfold timeReflectConfig liftPerConfigV3
    have hm_nat : ∃ k : ℕ, m.site 0 = (k : ℤ) ∧ k ≤ R :=
      ⟨m.site 0 |>.toNat, (Int.toNat_of_nonneg hm0).symm, by omega⟩
    obtain ⟨k, hk_eq, hk_le⟩ := hm_nat
    by_cases hdir : m.dir = 0
    · simp only [hdir, ↓reduceIte]
      have hmem : (canonicalWrapV3 Λ (timeReflectSite (shiftSite m.site 0))).1 ∈ perReflSlab Λ.Lt R := by
        refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
        simp [canonicalWrapV3, timeReflectSite, shiftSite, unitStep, hk_eq]
      have hne : (canonicalWrapV3 Λ (timeReflectSite (shiftSite m.site 0)), (0 : Fin 4)) ≠ l := by
        intro heq
        have ht0 := perSlabDist_eq_zero_of_mem Λ.hLt R hmem
        rw [congrArg (fun p : PerLinkV3 Λ => p.1.1) heq] at ht0
        linarith
      rw [Function.update_of_ne hne]
    · simp only [hdir, ↓reduceIte]
      have hmem : (canonicalWrapV3 Λ (timeReflectSite m.site)).1 ∈ perReflSlab Λ.Lt R := by
        refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
        simp [canonicalWrapV3, timeReflectSite, hk_eq]
      have hne : (canonicalWrapV3 Λ (timeReflectSite m.site), m.dir) ≠ l := by
        intro heq
        have ht0 := perSlabDist_eq_zero_of_mem Λ.hLt R hmem
        rw [congrArg (fun p : PerLinkV3 Λ => p.1.1) heq] at ht0
        linarith
      rw [Function.update_of_ne hne]
  unfold SUNHaarPoincareTensor.prodDeriv
  rw [hconst]
  exact deriv_const 0 _

lemma prodDeriv_perShift_eq_zero_of_slabDist_lt {N : ℕ} (Λ : SymmetricBox) (R n : ℕ)
    (hLt : n + R + 1 ≤ Λ.Lt) {F : GaugeConfig N → ℝ}
    (hsupp : ∀ U V : GaugeConfig N,
      (∀ m : Link, 0 ≤ m.site 0 → m.site 0 ≤ (R : ℤ) → U m = V m) → F U = F V)
    (l : PerLinkV3 Λ) (hl : perSlabDist Λ.Lt R l.1.1 < (n : ℝ)) (a : GellMannIndex N)
    (W : PerConfigV3 N Λ) :
    SUNHaarPoincareTensor.prodDeriv l a
      (fun U => F (timeShiftConfig n (liftPerConfigV3 U))) W = 0 := by
  have hconst : (fun t : ℝ => F (timeShiftConfig n (liftPerConfigV3
      (Function.update W l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * W l))))) =
      fun _ => F (timeShiftConfig n (liftPerConfigV3 W)) := by
    funext t
    refine hsupp _ _ fun m hm0 hmR => ?_
    unfold timeShiftConfig liftPerConfigV3
    have hm_nat : ∃ k : ℕ, m.site 0 = (k : ℤ) ∧ k ≤ R :=
      ⟨m.site 0 |>.toNat, (Int.toNat_of_nonneg hm0).symm, by omega⟩
    obtain ⟨k, hk_eq, hk_le⟩ := hm_nat
    have ht_eq : (canonicalWrapV3 Λ (timeShiftSite n m.site)).1 = ((k + n : ℕ) : ZMod (2 * Λ.Lt)) := by
      simp [canonicalWrapV3, timeShiftSite, hk_eq]
    have hge : (n : ℝ) ≤ perSlabDist Λ.Lt R (canonicalWrapV3 Λ (timeShiftSite n m.site)).1 := by
      rw [ht_eq]; exact perSlabDist_ge_of_shift_slab hLt hk_le
    have hne : (canonicalWrapV3 Λ (timeShiftSite n m.site), m.dir) ≠ l := by
      intro heq
      rw [congrArg (fun p : PerLinkV3 Λ => p.1.1) heq] at hge
      linarith
    rw [Function.update_of_ne hne]
  unfold SUNHaarPoincareTensor.prodDeriv
  rw [hconst]
  exact deriv_const 0 _

/-- **Result 2 — Unconditional Weighted Helffer–Sjöstrand OS Two-Point Decay on Sacred
    `V3.PerTorusV3 Λ`** (`0 ≤ β < N² / 48`, zero `C³` Poisson `u` hypothesis!). -/
theorem perTorusV3_unconditional_os_decay {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) {β α : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hκ : 0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))
    (R n : ℕ) (hLt : n + R + 1 ≤ Λ.Lt) {F : GaugeConfig N → ℝ}
    (hsupp : ∀ U V : GaugeConfig N,
      (∀ m : Link, 0 ≤ m.site 0 → m.site 0 ≤ (R : ℤ) → U m = V m) → F U = F V)
    (hRefl : IsPerC1 N Λ (fun W => F (timeReflectConfig (liftPerConfigV3 W))))
    (hShift : IsPerC1 N Λ (fun W => F (timeShiftConfig n (liftPerConfigV3 W)))) :
    |(perOSConnectedPairingV3 (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ))).re| ≤
      ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
        Real.exp (-α * (n : ℝ)) *
        Real.sqrt (perDirichletEnergyV3 N Λ β (fun W => F (timeReflectConfig (liftPerConfigV3 W)))) *
        Real.sqrt (perDirichletEnergyV3 N Λ β (fun W => F (timeShiftConfig n (liftPerConfigV3 W)))) := by
  set κ_α : ℝ := (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α)
  set κ0 : ℝ := (N : ℝ) / 4 - 12 * β / (N : ℝ)
  have hκ0_ge : κ_α ≤ κ0 := by
    have h1 : (1 : ℝ) ≤ Real.exp α := Real.one_le_exp hα
    have hN_nn : (0 : ℝ) ≤ 3 * β / (N : ℝ) := by positivity
    have h12 : 12 * β / (N : ℝ) = (3 * β / (N : ℝ)) * 4 := by ring
    dsimp [κ_α, κ0]; nlinarith
  have hκ0 : 0 < κ0 := lt_of_lt_of_le hκ hκ0_ge
  let φ_link : PerLinkV3 Λ → ℝ := fun l => perSlabDist Λ.Lt R l.1.1
  have hHess_α : ∀ (U : PerConfigV3 N Λ) (d : PerLinkV3 Λ → GellMannIndex N → ℝ),
      |∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N, ∑ k : PerLinkV3 Λ, ∑ b : GellMannIndex N,
        Real.exp (2 * α * φ_link l) * d l a * d k b *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a
            (WilsonHessianBakryEmery.boxLeftDerivAmb k b (perWilsonActionAmb β Λ))
            (prodMatrixVal U)| ≤
      ((N : ℝ) / 4 - κ_α) * ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N,
        Real.exp (2 * α * φ_link l) * (d l a) ^ 2 := by
    intro U d
    have h := abs_weighted_perWilsonHessian_le Λ hβ hα φ_link
      (fun p => perPlaq_link_slabDist_diff_le_one Λ R p) U d
    have hc : (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) = (N : ℝ) / 4 - κ_α := by dsimp [κ_α]; ring
    rw [hc] at h; exact h
  have hHess_0 : ∀ (U : PerConfigV3 N Λ) (d : PerLinkV3 Λ → GellMannIndex N → ℝ),
      |∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N, ∑ k : PerLinkV3 Λ, ∑ b : GellMannIndex N,
        (1 : ℝ) * d l a * d k b *
          WilsonHessianBakryEmery.boxLeftDerivAmb l a
            (WilsonHessianBakryEmery.boxLeftDerivAmb k b (perWilsonActionAmb β Λ))
            (prodMatrixVal U)| ≤
      ((N : ℝ) / 4 - κ0) * ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N, (1 : ℝ) * (d l a) ^ 2 := by
    intro U d
    have h := abs_weighted_perWilsonHessian_le Λ hβ le_rfl (fun _ => (0 : ℝ))
      (fun _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) U d
    simp only [mul_zero, Real.exp_zero] at h
    have hc : (3 * β / (N : ℝ)) * (1 + 3 * (1 : ℝ)) = (N : ℝ) / 4 - κ0 := by dsimp [κ0]; ring
    rw [hc] at h; exact h
  unfold perWilsonActionAmb at hHess_α hHess_0
  have hmain := unconditional_weighted_hs_decay_generic hN (perWilsonActionPoly β Λ) φ_link
    hα hκ hκ0 hHess_α hHess_0 hRefl hShift (0 : ℝ) (n : ℝ)
    (fun l hl a W => prodDeriv_perRefl_eq_zero_of_slabDist_pos Λ R hsupp l hl a W)
    (fun l hl a W => prodDeriv_perShift_eq_zero_of_slabDist_lt Λ R n hLt hsupp l hl a W)
  have hS_eq : SUNHaarPoincareTensor.evalProdMvPoly (perWilsonActionPoly β Λ) =
      perWilsonActionV3 (N := N) β Λ :=
    funext fun U => evalProdMvPoly_perWilsonActionPoly β Λ U
  simp only [hS_eq, sub_zero] at hmain
  rw [re_perOSConnectedPairingV3_eq_cov β Λ hRefl.1 hShift.1]
  exact hmain

/-- **Result 3 — Survival in the Sacred V3 Iterated Thermodynamic Limit `lim_{Ls → ∞} lim_{Lt → ∞}`**:
    any positive-time slab observable with torus-uniform Dirichlet energy bound `M` retains the
    exact exponential decay rate `α` after taking `Lt → ∞` first and `Ls → ∞` second. -/
theorem perTorusV3_iterated_thermo_limit_decay {N : ℕ} (hN : 2 ≤ N) {β α : ℝ}
    (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hκ : 0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))
    (R n : ℕ) {F : GaugeConfig N → ℝ} {M : ℝ}
    (hsupp : ∀ U V : GaugeConfig N,
      (∀ m : Link, 0 ≤ m.site 0 → m.site 0 ≤ (R : ℤ) → U m = V m) → F U = F V)
    (hUnif : ∀ (Λ : SymmetricBox),
      IsPerC1 N Λ (fun W => F (timeReflectConfig (liftPerConfigV3 W))) ∧
      IsPerC1 N Λ (fun W => F (timeShiftConfig n (liftPerConfigV3 W))) ∧
      perDirichletEnergyV3 N Λ β (fun W => F (timeReflectConfig (liftPerConfigV3 W))) ≤ M ∧
      perDirichletEnergyV3 N Λ β (fun W => F (timeShiftConfig n (liftPerConfigV3 W))) ≤ M)
    (cyl : ℕ → ℂ) (infLim : ℂ)
    (hCyl : ∀ (Ls : ℕ) (hLs : 1 ≤ Ls),
      Filter.Tendsto
        (fun Lt : ℕ =>
          perOSConnectedPairingV3 (SUNHaar.sunHaarMeasure N) β
            ⟨Ls, max 1 Lt, hLs, le_max_left 1 Lt⟩
            (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ)))
        Filter.atTop (nhds (cyl Ls)))
    (hInf : Filter.Tendsto cyl Filter.atTop (nhds infLim)) :
    |infLim.re| ≤
      ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
        Real.exp (-α * (n : ℝ)) * M := by
  let B : ℝ := ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
    Real.exp (-α * (n : ℝ)) * M
  have hM_nn : 0 ≤ M := by
    have hE := (hUnif ⟨1, 1, le_rfl, le_rfl⟩).2.2.1
    have hE_nn : 0 ≤ perDirichletEnergyV3 N ⟨1, 1, le_rfl, le_rfl⟩ β
        (fun W => F (timeReflectConfig (liftPerConfigV3 W))) := by
      unfold perDirichletEnergyV3 perGammaV3 SUNHaarPoincareTensor.prodGamma
      exact integral_nonneg fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hE_nn.trans hE
  have hcyl_le : ∀ (Ls : ℕ), 1 ≤ Ls → |(cyl Ls).re| ≤ B := by
    intro Ls hLs
    have htend : Filter.Tendsto
        (fun Lt : ℕ => |(perOSConnectedPairingV3 (SUNHaar.sunHaarMeasure N) β
          ⟨Ls, max 1 Lt, hLs, le_max_left 1 Lt⟩
          (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ))).re|)
        Filter.atTop (nhds |(cyl Ls).re|) :=
      (continuous_abs.comp Complex.continuous_re).continuousAt.tendsto.comp (hCyl Ls hLs)
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n + R + 1, fun Lt hLt => ?_⟩)
    let Λ : SymmetricBox := ⟨Ls, max 1 Lt, hLs, le_max_left 1 Lt⟩
    have hLt' : n + R + 1 ≤ Λ.Lt := hLt.trans (le_max_right 1 Lt)
    have ⟨hR1, hS1, hER, hES⟩ := hUnif Λ
    have hdec := perTorusV3_unconditional_os_decay hN Λ hβ hα hκ R n hLt' hsupp hR1 hS1
    have hsqrt : Real.sqrt (perDirichletEnergyV3 N Λ β (fun W => F (timeReflectConfig (liftPerConfigV3 W)))) *
        Real.sqrt (perDirichletEnergyV3 N Λ β (fun W => F (timeShiftConfig n (liftPerConfigV3 W)))) ≤ M := by
      calc _ ≤ Real.sqrt M * Real.sqrt M :=
            mul_le_mul (Real.sqrt_le_sqrt hER) (Real.sqrt_le_sqrt hES)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = M := Real.mul_self_sqrt hM_nn
    have hpre_nn : 0 ≤ ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
        Real.exp (-α * (n : ℝ)) := mul_nonneg (inv_nonneg.mpr hκ.le) (Real.exp_pos _).le
    calc |(perOSConnectedPairingV3 (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ))).re|
        ≤ (((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ * Real.exp (-α * (n : ℝ))) *
            (Real.sqrt (perDirichletEnergyV3 N Λ β (fun W => F (timeReflectConfig (liftPerConfigV3 W)))) *
             Real.sqrt (perDirichletEnergyV3 N Λ β (fun W => F (timeShiftConfig n (liftPerConfigV3 W))))) := by
          linarith
      _ ≤ (((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ * Real.exp (-α * (n : ℝ))) * M :=
          mul_le_mul_of_nonneg_left hsqrt hpre_nn
  have htend_inf : Filter.Tendsto (fun Ls : ℕ => |(cyl Ls).re|) Filter.atTop (nhds |infLim.re|) :=
    (continuous_abs.comp Complex.continuous_re).continuousAt.tendsto.comp hInf
  exact le_of_tendsto htend_inf (Filter.eventually_atTop.mpr ⟨1, hcyl_le⟩)

/-! ### 5.6 Non-Vacuity Witness: Gauge-Invariant Spatial Plaquette Observable on `PerTorusV3` -/

/-- Canonical spatial `(1, 2)` elementary plaquette at the origin `0 ∈ ℤ⁴` (`R = 0`). -/
def originSpatialPlaquette : Plaquette :=
  ⟨fun _ => 0, (1 : Fin 4), (2 : Fin 4), by decide⟩

/-- Real-valued gauge-invariant spatial plaquette observable `Re Tr(U_{p₀})`. -/
def spatialPlaquetteObs (N : ℕ) (U : GaugeConfig N) : ℝ :=
  (Matrix.trace (plaquetteHolonomy U originSpatialPlaquette).1).re

/-- Concrete gauge-invariant non-vacuity witness certifying that `spatialPlaquetteObs N` satisfies
    exact gauge invariance, `R = 0` positive-time slab support, `IsPerC1`, and a `(Λ, β, n)`-uniform
    Dirichlet energy bound on every sacred `PerTorusV3 Λ`. -/
theorem spatialPlaquetteObs_nonvacuous_witness {N : ℕ} :
    (∀ (g : GaugeTransform N) (U : GaugeConfig N),
      spatialPlaquetteObs N (gaugeAct g U) = spatialPlaquetteObs N U) ∧
    (∀ U V : GaugeConfig N,
      (∀ m : Link, 0 ≤ m.site 0 → m.site 0 ≤ (0 : ℤ) → U m = V m) →
      spatialPlaquetteObs N U = spatialPlaquetteObs N V) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (Λ : SymmetricBox) (β : ℝ) (n : ℕ),
      IsPerC1 N Λ (fun W => spatialPlaquetteObs N (timeReflectConfig (liftPerConfigV3 W))) ∧
      IsPerC1 N Λ (fun W => spatialPlaquetteObs N (timeShiftConfig n (liftPerConfigV3 W))) ∧
      perDirichletEnergyV3 N Λ β
        (fun W => spatialPlaquetteObs N (timeReflectConfig (liftPerConfigV3 W))) ≤ M ∧
      perDirichletEnergyV3 N Λ β
        (fun W => spatialPlaquetteObs N (timeShiftConfig n (liftPerConfigV3 W))) ≤ M := by
  refine ⟨?_, ?_, ?_⟩
  · intro g U
    unfold spatialPlaquetteObs plaquetteHolonomy gaugeAct
    have hhol : (g originSpatialPlaquette.site * U ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir1⟩ *
          (g (shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1))⁻¹ *
        (g (shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1) *
          U ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1, originSpatialPlaquette.dir2⟩ *
          (g (shiftSite (shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1) originSpatialPlaquette.dir2))⁻¹) *
        (g (shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2) *
          U ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2, originSpatialPlaquette.dir1⟩ *
          (g (shiftSite (shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2) originSpatialPlaquette.dir1))⁻¹)⁻¹ *
        (g originSpatialPlaquette.site * U ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir2⟩ *
          (g (shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2))⁻¹)⁻¹) =
        g originSpatialPlaquette.site *
          (U ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir1⟩ *
           U ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1, originSpatialPlaquette.dir2⟩ *
           (U ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2, originSpatialPlaquette.dir1⟩)⁻¹ *
           (U ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir2⟩)⁻¹) *
        (g originSpatialPlaquette.site)⁻¹ := by
      have hcomm : shiftSite (shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1)
            originSpatialPlaquette.dir2 =
          shiftSite (shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2)
            originSpatialPlaquette.dir1 := by
        funext μ; simp [shiftSite, unitStep]; ring
      rw [hcomm]
      group
    rw [hhol]
    have htr : Matrix.trace ((g originSpatialPlaquette.site *
        (U ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir1⟩ *
         U ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1, originSpatialPlaquette.dir2⟩ *
         (U ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2, originSpatialPlaquette.dir1⟩)⁻¹ *
         (U ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir2⟩)⁻¹) *
        (g originSpatialPlaquette.site)⁻¹).1) =
        Matrix.trace ((U ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir1⟩ *
         U ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir1, originSpatialPlaquette.dir2⟩ *
         (U ⟨shiftSite originSpatialPlaquette.site originSpatialPlaquette.dir2, originSpatialPlaquette.dir1⟩)⁻¹ *
         (U ⟨originSpatialPlaquette.site, originSpatialPlaquette.dir2⟩)⁻¹).1) := by
      simp only [Submonoid.coe_mul]
      rw [Matrix.trace_mul_cycle]
      have hinv : ((g originSpatialPlaquette.site)⁻¹).1 * (g originSpatialPlaquette.site).1 = 1 := by
        change ((g originSpatialPlaquette.site)⁻¹ * g originSpatialPlaquette.site).1 = 1
        rw [inv_mul_cancel]; rfl
      rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rw [htr]
  · intro U V hUV
    unfold spatialPlaquetteObs plaquetteHolonomy originSpatialPlaquette
    have h1 : U ⟨fun _ => 0, 1⟩ = V ⟨fun _ => 0, 1⟩ := hUV _ le_rfl le_rfl
    have h2 : U ⟨shiftSite (fun _ => 0) 1, 2⟩ = V ⟨shiftSite (fun _ => 0) 1, 2⟩ :=
      hUV _ (by simp [shiftSite, unitStep]) (by simp [shiftSite, unitStep])
    have h3 : U ⟨shiftSite (fun _ => 0) 2, 1⟩ = V ⟨shiftSite (fun _ => 0) 2, 1⟩ :=
      hUV _ (by simp [shiftSite, unitStep]) (by simp [shiftSite, unitStep])
    have h4 : U ⟨fun _ => 0, 2⟩ = V ⟨fun _ => 0, 2⟩ := hUV _ le_rfl le_rfl
    rw [h1, h2, h3, h4]
  · -- Uniform Dirichlet energy bound `M = 4 * ∑_a (∑_{i,j} ‖T_a i j‖)²` independent of `Λ, β, n`
    let C_gen : ℝ := ∑ a : GellMannIndex N, (∑ i : Fin N, ∑ j : Fin N, ‖gellMann N a i j‖) ^ 2
    let M : ℝ := 4 * C_gen
    have hM_nn : 0 ≤ M := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨M, hM_nn, fun Λ β n => ?_⟩
    -- Generic 4-link plaquette observable bound for any single `p : PerPlaquetteV3 Λ`
    have hplaq_prop : ∀ (p : PerPlaquetteV3 Λ),
        IsPerC1 N Λ (fun W : PerConfigV3 N Λ => (Matrix.trace (perPlaquetteHolonomyV3 W p).1).re) ∧
        perDirichletEnergyV3 N Λ β
          (fun W : PerConfigV3 N Λ => (Matrix.trace (perPlaquetteHolonomyV3 W p).1).re) ≤ M := by
      intro p
      let Qp := plaqTraceRePoly (N := N) (perPlaqL1 p) (perPlaqL2 p) (perPlaqL3 p) (perPlaqL4 p)
      have hExt : ∀ W : PerConfigV3 N Λ,
          (Matrix.trace (perPlaquetteHolonomyV3 W p).1).re =
            evalProdMvPolyAmb Qp (prodMatrixVal W) := fun W => by
        rw [evalProdMvPolyAmb_plaqTraceRePoly]; rfl
      have hC1 : IsPerC1 N Λ (fun W => (Matrix.trace (perPlaquetteHolonomyV3 W p).1).re) :=
        isProdC1_of_amb (contDiff_evalProdMvPolyAmb 1 Qp) hExt
      refine ⟨hC1, ?_⟩
      -- Bound pointwise `perGammaV3 ≤ 4 * C_gen`
      have hgam_le : ∀ W : PerConfigV3 N Λ,
          perGammaV3 N Λ (fun U => (Matrix.trace (perPlaquetteHolonomyV3 U p).1).re) W ≤ M := by
        intro W
        have htr_le : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (V : SUN N),
            |(Matrix.trace (A * V.1)).re| ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ := by
          intro A V
          calc |(Matrix.trace (A * V.1)).re|
              ≤ ‖Matrix.trace (A * V.1)‖ := Complex.abs_re_le_norm _
            _ = ‖∑ i : Fin N, ∑ j : Fin N, A i j * V.1 j i‖ := rfl
            _ ≤ ∑ i : Fin N, ‖∑ j : Fin N, A i j * V.1 j i‖ := norm_sum_le _ _
            _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j * V.1 j i‖ :=
                Finset.sum_le_sum fun i _ => norm_sum_le _ _
            _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                rw [norm_mul]
                have h1 := SUNHaar.entry_norm_le_one_of_mem_specialUnitaryGroup V.2 j i
                calc ‖A i j‖ * ‖V.1 j i‖ ≤ ‖A i j‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
                  _ = ‖A i j‖ := mul_one _
        have hderiv_le : ∀ (l : PerLinkV3 Λ) (a : GellMannIndex N),
            (SUNHaarPoincareTensor.prodDeriv l a
              (fun U => (Matrix.trace (perPlaquetteHolonomyV3 U p).1).re) W) ^ 2 ≤
            if perPlaquetteTouchesLink p l then
              (∑ i : Fin N, ∑ j : Fin N, ‖gellMann N a i j‖) ^ 2
            else 0 := by
          intro l a
          have ⟨h12, h13, h14, h23, h24, h34⟩ := perPlaq_links_pairwise_ne p
          by_cases ht : perPlaquetteTouchesLink p l
          · simp only [ht, ↓reduceIte]
            have hbound_abs : |SUNHaarPoincareTensor.prodDeriv l a
                (fun U => (Matrix.trace (perPlaquetteHolonomyV3 U p).1).re) W| ≤
                ∑ i : Fin N, ∑ j : Fin N, ‖gellMann N a i j‖ := by
              -- Compute the exact derivative at link `l ∈ {l1, l2, l3, l4}` by cyclic invariance of trace
              let X := gellMann N a
              have hX := gellMann_isInsuN N a
              rcases ht with rfl | rfl | rfl | rfl
              · have hcurve : (fun t : ℝ => (Matrix.trace (perPlaquetteHolonomyV3
                    (Function.update W (perPlaqL1 p) (LatticeSchwingerDyson.expSU X hX t * W (perPlaqL1 p))) p).1).re) =
                    fun t => (Matrix.trace (NormedSpace.exp (t • X) * (perPlaquetteHolonomyV3 W p).1)).re := by
                  funext t
                  unfold perPlaquetteHolonomyV3
                  simp only [perPlaqL1, perPlaqL2, perPlaqL3, perPlaqL4] at h12 h13 h14 ⊢
                  rw [Function.update_self, Function.update_of_ne h12.symm,
                    Function.update_of_ne h13.symm, Function.update_of_ne h14.symm]
                  simp only [Submonoid.coe_mul, Matrix.mul_assoc]
                  rfl
                have hd : HasDerivAt (fun t : ℝ => (Matrix.trace (NormedSpace.exp (t • X) *
                    (perPlaquetteHolonomyV3 W p).1)).re)
                    (Matrix.trace (X * (perPlaquetteHolonomyV3 W p).1)).re 0 := by
                  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
                    LinearMap.toContinuousLinearMap
                      { toFun := fun M => (Matrix.trace M).re
                        map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]
                        map_smul' := fun r A => by
                          simp [Matrix.trace_smul, Complex.real_smul] }
                  have hmat := LatticeSchwingerDyson.hasDerivAt_expMat_mul X (perPlaquetteHolonomyV3 W p).1 0
                  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hmat
                  exact L.hasFDerivAt.comp_hasDerivAt 0 hmat
                have heq : SUNHaarPoincareTensor.prodDeriv (perPlaqL1 p) a
                    (fun U => (Matrix.trace (perPlaquetteHolonomyV3 U p).1).re) W =
                    (Matrix.trace (X * (perPlaquetteHolonomyV3 W p).1)).re := by
                  unfold SUNHaarPoincareTensor.prodDeriv; rw [hcurve]; exact hd.deriv
                rw [heq]; exact htr_le X (perPlaquetteHolonomyV3 W p)
              · let V2 : SUN N := W (perPlaqL2 p) * (W (perPlaqL3 p))⁻¹ * (W (perPlaqL4 p))⁻¹ * W (perPlaqL1 p)
                have hcurve : (fun t : ℝ => (Matrix.trace (perPlaquetteHolonomyV3
                    (Function.update W (perPlaqL2 p) (LatticeSchwingerDyson.expSU X hX t * W (perPlaqL2 p))) p).1).re) =
                    fun t => (Matrix.trace (NormedSpace.exp (t • X) * V2.1)).re := by
                  funext t
                  unfold perPlaquetteHolonomyV3
                  simp only [perPlaqL1, perPlaqL2, perPlaqL3, perPlaqL4] at h12 h23 h24 ⊢
                  rw [Function.update_of_ne h12, Function.update_self,
                    Function.update_of_ne h23.symm, Function.update_of_ne h24.symm]
                  simp only [Submonoid.coe_mul, V2, perPlaqL1, perPlaqL2, perPlaqL3, perPlaqL4,
                    Matrix.mul_assoc]
                  rw [Matrix.trace_mul_comm (W (p.1, p.2.1.1)).1]
                  simp only [Matrix.mul_assoc]; rfl
                have hd : HasDerivAt (fun t : ℝ => (Matrix.trace (NormedSpace.exp (t • X) * V2.1)).re)
                    (Matrix.trace (X * V2.1)).re 0 := by
                  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
                    LinearMap.toContinuousLinearMap
                      { toFun := fun M => (Matrix.trace M).re
                        map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]
                        map_smul' := fun r A => by
                          simp [Matrix.trace_smul, Complex.real_smul] }
                  have hmat := LatticeSchwingerDyson.hasDerivAt_expMat_mul X V2.1 0
                  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hmat
                  exact L.hasFDerivAt.comp_hasDerivAt 0 hmat
                have heq : SUNHaarPoincareTensor.prodDeriv (perPlaqL2 p) a
                    (fun U => (Matrix.trace (perPlaquetteHolonomyV3 U p).1).re) W =
                    (Matrix.trace (X * V2.1)).re := by
                  unfold SUNHaarPoincareTensor.prodDeriv; rw [hcurve]; exact hd.deriv
                rw [heq]; exact htr_le X V2
              · let V3 : SUN N := (W (perPlaqL4 p))⁻¹ * W (perPlaqL1 p) * W (perPlaqL2 p) * (W (perPlaqL3 p))⁻¹
                have hcurve : (fun t : ℝ => (Matrix.trace (perPlaquetteHolonomyV3
                    (Function.update W (perPlaqL3 p) (LatticeSchwingerDyson.expSU X hX t * W (perPlaqL3 p))) p).1).re) =
                    fun t => (Matrix.trace (NormedSpace.exp (t • (-X)) * V3.1)).re := by
                  funext t
                  unfold perPlaquetteHolonomyV3
                  simp only [perPlaqL1, perPlaqL2, perPlaqL3, perPlaqL4] at h13 h23 h34 ⊢
                  rw [Function.update_of_ne h13, Function.update_of_ne h23,
                    Function.update_self, Function.update_of_ne h34.symm]
                  have hinv_exp : ((LatticeSchwingerDyson.expSU X hX t * W (perShiftV3 p.1 p.2.1.2, p.2.1.1))⁻¹).1 =
                      ((W (perShiftV3 p.1 p.2.1.2, p.2.1.1))⁻¹).1 * NormedSpace.exp (t • (-X)) := by
                    rw [mul_inv_rev, Submonoid.coe_mul]
                    congr 1
                    have hs : ((LatticeSchwingerDyson.expSU X hX t)⁻¹).1 =
                        star (LatticeSchwingerDyson.expSU X hX t).1 := rfl
                    rw [hs]
                    have hexp_star : star (NormedSpace.exp (t • X)) = NormedSpace.exp (t • (-X)) := by
                      have h1 := (WilsonHessianBakryEmery.exp_neg_smul_eq_star_exp_smul hX t).symm
                      dsimp only [X] at h1 ⊢
                      rw [← h1, neg_smul, ← smul_neg]
                    exact hexp_star
                  simp only [Submonoid.coe_mul, hinv_exp, V3, perPlaqL1, perPlaqL2, perPlaqL3, perPlaqL4]
                  rw [Matrix.trace_mul_comm _ ((W (p.1, p.2.1.2))⁻¹).1,
                    ← Matrix.mul_assoc ((W (p.1, p.2.1.2))⁻¹).1,
                    ← Matrix.mul_assoc _ ((W (perShiftV3 p.1 p.2.1.2, p.2.1.1))⁻¹).1 (NormedSpace.exp (t • (-X))),
                    Matrix.trace_mul_comm _ (NormedSpace.exp (t • (-X)))]
                  simp only [Matrix.mul_assoc]
                have hd : HasDerivAt (fun t : ℝ => (Matrix.trace (NormedSpace.exp (t • (-X)) * V3.1)).re)
                    (Matrix.trace ((-X) * V3.1)).re 0 := by
                  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
                    LinearMap.toContinuousLinearMap
                      { toFun := fun M => (Matrix.trace M).re
                        map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]
                        map_smul' := fun r A => by
                          simp [Matrix.trace_smul, Complex.real_smul] }
                  have hmat := LatticeSchwingerDyson.hasDerivAt_expMat_mul (-X) V3.1 0
                  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hmat
                  exact L.hasFDerivAt.comp_hasDerivAt 0 hmat
                have heq : SUNHaarPoincareTensor.prodDeriv (perPlaqL3 p) a
                    (fun U => (Matrix.trace (perPlaquetteHolonomyV3 U p).1).re) W =
                    -(Matrix.trace (X * V3.1)).re := by
                  unfold SUNHaarPoincareTensor.prodDeriv; rw [hcurve, hd.deriv]
                  simp [Matrix.trace_neg]
                rw [heq, abs_neg]; exact htr_le X V3
              · let V4 : SUN N := perPlaquetteHolonomyV3 W p
                have hcurve : (fun t : ℝ => (Matrix.trace (perPlaquetteHolonomyV3
                    (Function.update W (perPlaqL4 p) (LatticeSchwingerDyson.expSU X hX t * W (perPlaqL4 p))) p).1).re) =
                    fun t => (Matrix.trace (NormedSpace.exp (t • (-X)) * V4.1)).re := by
                  funext t
                  unfold perPlaquetteHolonomyV3
                  simp only [perPlaqL1, perPlaqL2, perPlaqL3, perPlaqL4] at h14 h24 h34 ⊢
                  rw [Function.update_of_ne h14, Function.update_of_ne h24,
                    Function.update_of_ne h34, Function.update_self]
                  have hinv_exp : ((LatticeSchwingerDyson.expSU X hX t * W (p.1, p.2.1.2))⁻¹).1 =
                      ((W (p.1, p.2.1.2))⁻¹).1 * NormedSpace.exp (t • (-X)) := by
                    rw [mul_inv_rev, Submonoid.coe_mul]
                    congr 1
                    have hs : ((LatticeSchwingerDyson.expSU X hX t)⁻¹).1 =
                        star (LatticeSchwingerDyson.expSU X hX t).1 := rfl
                    rw [hs]
                    have hexp_star : star (NormedSpace.exp (t • X)) = NormedSpace.exp (t • (-X)) := by
                      have h1 := (WilsonHessianBakryEmery.exp_neg_smul_eq_star_exp_smul hX t).symm
                      dsimp only [X] at h1 ⊢
                      rw [← h1, neg_smul, ← smul_neg]
                    exact hexp_star
                  simp only [Submonoid.coe_mul, hinv_exp, V4, perPlaquetteHolonomyV3]
                  rw [← Matrix.mul_assoc _ ((W (p.1, p.2.1.2))⁻¹).1 (NormedSpace.exp (t • (-X))),
                    Matrix.trace_mul_comm _ (NormedSpace.exp (t • (-X)))]
                have hd : HasDerivAt (fun t : ℝ => (Matrix.trace (NormedSpace.exp (t • (-X)) * V4.1)).re)
                    (Matrix.trace ((-X) * V4.1)).re 0 := by
                  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
                    LinearMap.toContinuousLinearMap
                      { toFun := fun M => (Matrix.trace M).re
                        map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]
                        map_smul' := fun r A => by
                          simp [Matrix.trace_smul, Complex.real_smul] }
                  have hmat := LatticeSchwingerDyson.hasDerivAt_expMat_mul (-X) V4.1 0
                  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hmat
                  exact L.hasFDerivAt.comp_hasDerivAt 0 hmat
                have heq : SUNHaarPoincareTensor.prodDeriv (perPlaqL4 p) a
                    (fun U => (Matrix.trace (perPlaquetteHolonomyV3 U p).1).re) W =
                    -(Matrix.trace (X * V4.1)).re := by
                  unfold SUNHaarPoincareTensor.prodDeriv; rw [hcurve, hd.deriv]
                  simp [Matrix.trace_neg]
                rw [heq, abs_neg]; exact htr_le X V4
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hbound_abs 2
          · simp only [ht, ↓reduceIte]
            have hconst : (fun t : ℝ => (Matrix.trace (perPlaquetteHolonomyV3
                (Function.update W l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t * W l)) p).1).re) =
                fun _ => (Matrix.trace (perPlaquetteHolonomyV3 W p).1).re := by
              funext t
              unfold perPlaquetteTouchesLink perPlaqL1 perPlaqL2 perPlaqL3 perPlaqL4 at ht
              push Not at ht
              unfold perPlaquetteHolonomyV3
              rw [Function.update_of_ne ht.1.symm, Function.update_of_ne ht.2.1.symm,
                Function.update_of_ne ht.2.2.1.symm, Function.update_of_ne ht.2.2.2.symm]
            unfold SUNHaarPoincareTensor.prodDeriv
            rw [hconst, deriv_const]; simp
        unfold perGammaV3 SUNHaarPoincareTensor.prodGamma
        calc ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N,
              (SUNHaarPoincareTensor.prodDeriv l a
                (fun U => (Matrix.trace (perPlaquetteHolonomyV3 U p).1).re) W) ^ 2
            ≤ ∑ l : PerLinkV3 Λ, ∑ a : GellMannIndex N,
                if perPlaquetteTouchesLink p l then
                  (∑ i : Fin N, ∑ j : Fin N, ‖gellMann N a i j‖) ^ 2 else 0 :=
              Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => hderiv_le l a
          _ = ∑ l : PerLinkV3 Λ, if perPlaquetteTouchesLink p l then C_gen else 0 := by
              refine Finset.sum_congr rfl fun l _ => ?_
              by_cases ht : perPlaquetteTouchesLink p l <;> simp [ht, C_gen]
          _ = M := by
              rw [sum_perPlaquetteTouchesLink p (fun _ => C_gen)]; dsimp [M]; ring
      haveI : IsProbabilityMeasure (perWilsonMeasureV3 N β Λ) :=
        gibbsMeasure_isProbability (continuous_perWilsonActionV3 β Λ)
      have hgam_cont : Continuous (perGammaV3 N Λ
          (fun U => (Matrix.trace (perPlaquetteHolonomyV3 U p).1).re)) :=
        continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun a _ => ((hC1.2 l a).1).pow 2
      have hmono := integral_mono (μ := perWilsonMeasureV3 N β Λ)
        (SUNHaarPoincareTensor.integrable_of_continuous_prod hgam_cont)
        (integrable_const M) hgam_le
      simpa [perDirichletEnergyV3, integral_const] using hmono
    -- Identify reflected and shifted spatial plaquette as single periodic plaquettes
    let p_refl : PerPlaquetteV3 Λ := ((0, fun _ => 0), ⟨((1 : Fin 4), (2 : Fin 4)), by decide⟩)
    let p_shift : PerPlaquetteV3 Λ := (((n : ZMod (2 * Λ.Lt)), fun _ => 0), ⟨((1 : Fin 4), (2 : Fin 4)), by decide⟩)
    have hrefl_eq : (fun W : PerConfigV3 N Λ => spatialPlaquetteObs N (timeReflectConfig (liftPerConfigV3 W))) =
        fun W => (Matrix.trace (perPlaquetteHolonomyV3 W p_refl).1).re := by
      funext W
      unfold spatialPlaquetteObs plaquetteHolonomy perPlaquetteHolonomyV3 originSpatialPlaquette
        timeReflectConfig liftPerConfigV3 p_refl
      have h1 : canonicalWrapV3 Λ (timeReflectSite (fun _ => 0)) = ((0 : ZMod (2 * Λ.Lt)), fun _ => 0) := by
        ext1
        · simp [canonicalWrapV3, timeReflectSite]
        · funext i; simp [canonicalWrapV3, timeReflectSite]
      have h2 : canonicalWrapV3 Λ (timeReflectSite (shiftSite (fun _ => 0) 1)) =
          perShiftV3 ((0 : ZMod (2 * Λ.Lt)), fun _ => 0) 1 := by
        ext1
        · simp [canonicalWrapV3, timeReflectSite, shiftSite, unitStep, perShiftV3]; rfl
        · funext i; fin_cases i <;> simp [canonicalWrapV3, timeReflectSite, shiftSite, unitStep, perShiftV3] <;> rfl
      have h3 : canonicalWrapV3 Λ (timeReflectSite (shiftSite (fun _ => 0) 2)) =
          perShiftV3 ((0 : ZMod (2 * Λ.Lt)), fun _ => 0) 2 := by
        ext1
        · simp [canonicalWrapV3, timeReflectSite, shiftSite, unitStep, perShiftV3]; rfl
        · funext i; fin_cases i <;> simp [canonicalWrapV3, timeReflectSite, shiftSite, unitStep, perShiftV3] <;> rfl
      have hd1 : (1 : Fin 4) ≠ 0 := by decide
      have hd2 : (2 : Fin 4) ≠ 0 := by decide
      simp only [hd1, hd2, ↓reduceIte, h1, h2, h3]
    have hshift_eq : (fun W : PerConfigV3 N Λ => spatialPlaquetteObs N (timeShiftConfig n (liftPerConfigV3 W))) =
        fun W => (Matrix.trace (perPlaquetteHolonomyV3 W p_shift).1).re := by
      funext W
      unfold spatialPlaquetteObs plaquetteHolonomy perPlaquetteHolonomyV3 originSpatialPlaquette
        timeShiftConfig liftPerConfigV3 p_shift
      have h1 : canonicalWrapV3 Λ (timeShiftSite n (fun _ => 0)) = ((n : ZMod (2 * Λ.Lt)), fun _ => 0) := by
        ext1
        · simp [canonicalWrapV3, timeShiftSite]
        · funext i; simp [canonicalWrapV3, timeShiftSite]
      have h2 : canonicalWrapV3 Λ (timeShiftSite n (shiftSite (fun _ => 0) 1)) =
          perShiftV3 ((n : ZMod (2 * Λ.Lt)), fun _ => 0) 1 := by
        ext1
        · simp [canonicalWrapV3, timeShiftSite, shiftSite, unitStep, perShiftV3]; rfl
        · funext i; fin_cases i <;> simp [canonicalWrapV3, timeShiftSite, shiftSite, unitStep, perShiftV3] <;> rfl
      have h3 : canonicalWrapV3 Λ (timeShiftSite n (shiftSite (fun _ => 0) 2)) =
          perShiftV3 ((n : ZMod (2 * Λ.Lt)), fun _ => 0) 2 := by
        ext1
        · simp [canonicalWrapV3, timeShiftSite, shiftSite, unitStep, perShiftV3]; rfl
        · funext i; fin_cases i <;> simp [canonicalWrapV3, timeShiftSite, shiftSite, unitStep, perShiftV3] <;> rfl
      simp only [h1, h2, h3]
    rw [hrefl_eq, hshift_eq]
    exact ⟨(hplaq_prop p_refl).1, (hplaq_prop p_shift).1, (hplaq_prop p_refl).2, (hplaq_prop p_shift).2⟩

end PerTorusV3Lift

/-! ## 6. Piecewise-Continuous BBD Multiscale Polchinski LSI (`S : Finset ℝ`) & Two-Regime Fix -/

section PiecewiseBBD

/-- **Lemma 3.7 (Finite-Breakpoint Antitonicity)**:
    if `Φ` is continuous on `[0, ∞)` and has nonpositive derivative at every `t > 0` outside a
    finite breakpoint set `S : Finset ℝ`, then `Φ` is antitone on `[0, ∞)`. -/
theorem antitoneOn_of_hasDerivAt_nonpos_finite_exc (Φ : ℝ → ℝ) (S : Finset ℝ)
    (hcont : ContinuousOn Φ (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0) :
    AntitoneOn Φ (Set.Ici 0) := by
  have hbase : ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
      (S.filter (fun x => a < x ∧ x < b)).card = 0 → Φ b ≤ Φ a := by
    intro a b ha hab hcard0
    have hdisj : ∀ x ∈ Set.Ioo a b, x ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ) := by
      intro x hx
      refine ⟨lt_of_le_of_lt ha hx.1, ?_⟩
      intro hxS
      have hmem : x ∈ S.filter (fun y => a < y ∧ y < b) := Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩
      have hpos : 0 < (S.filter (fun y => a < y ∧ y < b)).card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    have hsub : Set.Icc a b ⊆ Set.Ici (0 : ℝ) := fun x hx => le_trans ha hx.1
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) (hcont.mono hsub)
      (fun x hx => by
        rw [interior_Icc] at hx
        obtain ⟨d, hd, _⟩ := hderiv x (hdisj x hx)
        exact hd.differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        obtain ⟨d, hd, hle⟩ := hderiv x (hdisj x hx)
        rw [hd.deriv]; exact hle)
    exact hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hind : ∀ (m : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b →
      (S.filter (fun x => a < x ∧ x < b)).card ≤ m → Φ b ≤ Φ a := by
    intro m
    induction m with
    | zero =>
        intro a b ha hab hm
        exact hbase a b ha hab (Nat.eq_zero_of_le_zero hm)
    | succ m ih =>
        intro a b ha hab hm
        let T := S.filter (fun x => a < x ∧ x < b)
        by_cases hT : T.Nonempty
        · let c := T.min' hT
          have hc_mem : c ∈ T := Finset.min'_mem T hT
          have ⟨hcS, hac, hcb⟩ := Finset.mem_filter.mp hc_mem
          have hleft0 : (S.filter (fun x => a < x ∧ x < c)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have ⟨hxS, hax, hxc⟩ := Finset.mem_filter.mp hx
            have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, hax, lt_trans hxc hcb⟩
            have hle : c ≤ x := Finset.min'_le T x hxT
            linarith
          have hright_lt : (S.filter (fun x => c < x ∧ x < b)).card < T.card := by
            refine Finset.card_lt_card ⟨fun x hx => ?_, ?_⟩
            · have ⟨hxS, hcx, hxb⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hxS, lt_trans hac hcx, hxb⟩
            · intro hsub
              have hc' := hsub hc_mem
              have := (Finset.mem_filter.mp hc').2.1
              exact lt_irrefl c this
          have h1 : Φ c ≤ Φ a := hbase a c ha hac.le hleft0
          have hTle : T.card ≤ m + 1 := hm
          have h2 : Φ b ≤ Φ c := ih c b (le_trans ha hac.le) hcb.le (by omega)
          exact le_trans h2 h1
        · rw [Finset.not_nonempty_iff_eq_empty] at hT
          exact hbase a b ha hab (by simp [T, hT])
  intro a ha b hb hab
  exact hind (S.filter (fun x => a < x ∧ x < b)).card a b ha hab le_rfl

/-- **Piecewise-Continuous BBD Grönwall Bound** with finite breakpoint set `S : Finset ℝ`. -/
theorem bbd_gronwall_piecewise (I α_dot : ℝ → ℝ) (S : Finset ℝ)
    (hI_cont : ContinuousOn I (Set.Ici 0))
    (hI : ∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * α_dot t * I t)
    (hα_int : ∀ t ≥ 0, IntervalIntegrable α_dot volume 0 t)
    (hα_cont : ∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ContinuousAt α_dot t) :
    ∀ t ≥ 0, I t ≤ I 0 * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s) := by
  let A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, α_dot s
  let Φ : ℝ → ℝ := fun t => Real.exp (2 * A t) * I t
  let U : Set ℝ := Set.Ioi (0 : ℝ) \ (S : Set ℝ)
  have hU_open : IsOpen U := isOpen_Ioi.sdiff S.finite_toSet.isClosed
  have hA_cont : ContinuousOn A (Set.Ici 0) := by
    intro t₀ ht₀
    have ht0 : 0 ≤ t₀ := ht₀
    let T := t₀ + 1
    have hT : 0 ≤ T := by linarith
    have hprim' : ContinuousOn A (Set.Icc 0 T) := by
      have h := intervalIntegral.continuousOn_primitive_interval' (hα_int T hT) Set.left_mem_uIcc
      rwa [Set.uIcc_of_le hT] at h
    have hmem : Set.Icc 0 T ∈ nhdsWithin t₀ (Set.Ici 0) := by
      have hopen : Set.Iio T ∈ nhds t₀ := isOpen_Iio.mem_nhds (show t₀ < T by dsimp [T]; linarith)
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) hopen) ?_
      intro x hx; exact ⟨hx.1, hx.2.le⟩
    exact (hprim' t₀ ⟨ht0, by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin hmem
  have hA_deriv : ∀ t ∈ U, HasDerivAt A (α_dot t) t := by
    intro t ht
    have hmeas : StronglyMeasurableAtFilter α_dot (nhds t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter hU_open hα_cont t ht
    exact intervalIntegral.integral_hasDerivAt_right (hα_int t ht.1.le) hmeas (hα_cont t ht)
  have hΦ_cont : ContinuousOn Φ (Set.Ici 0) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hA_cont)).mul hI_cont
  have hΦ_deriv : ∀ t ∈ U, ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht
    obtain ⟨I', hId, hIle⟩ := hI t ht
    have hE : HasDerivAt (fun s => Real.exp (2 * A s)) (Real.exp (2 * A t) * (2 * α_dot t)) t := by
      simpa [mul_assoc] using ((hA_deriv t ht).const_mul 2).exp
    refine ⟨Real.exp (2 * A t) * (2 * α_dot t) * I t + Real.exp (2 * A t) * I', hE.mul hId, ?_⟩
    have hfac : Real.exp (2 * A t) * (2 * α_dot t) * I t + Real.exp (2 * A t) * I' =
        Real.exp (2 * A t) * (2 * α_dot t * I t + I') := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hanti : AntitoneOn Φ (Set.Ici 0) :=
    antitoneOn_of_hasDerivAt_nonpos_finite_exc Φ S hΦ_cont hΦ_deriv
  intro t ht
  have hle : Φ t ≤ Φ 0 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  have hΦ0 : Φ 0 = I 0 := by simp [Φ, A]
  rw [hΦ0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * A t)).le
  have hcancel : Real.exp (-2 * A t) * Φ t = I t := by
    dsimp only [Φ]
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : -2 * A t + 2 * A t = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  linarith

/-- **Result 4 — Piecewise-Continuous BBD Multiscale Polchinski LSI Theorem** (fixing `YM-W601`'s
    `Continuous α_dot` restriction via finite breakpoint sets `S : Finset ℝ`). -/
theorem bbd_multiscale_polchinski_lsi_piecewise (E I c α_dot : ℝ → ℝ) (S : Finset ℝ) (C_BBD : ℝ)
    (hE : ∀ t ≥ 0, HasDerivAt E (-(c t * I t)) t)
    (hE_lim : Filter.Tendsto E Filter.atTop (nhds 0))
    (hnn : ∀ t ≥ 0, 0 ≤ c t ∧ 0 ≤ I t)
    (hI_cont : ContinuousOn I (Set.Ici 0))
    (hI : ∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * α_dot t * I t)
    (hα_int : ∀ t ≥ 0, IntervalIntegrable α_dot volume 0 t)
    (hα_cont : ∀ t ∈ Set.Ioi (0 : ℝ) \ (S : Set ℝ), ContinuousAt α_dot t)
    (hInt : MeasureTheory.Integrable
      (fun t => c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s))
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hVal : (∫ t, c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s)
      ∂(MeasureTheory.volume.restrict (Set.Ici 0))) = C_BBD) :
    E 0 ≤ C_BBD * I 0 := by
  let g : ℝ → ℝ := fun t => c t * Real.exp (-2 * ∫ s in (0 : ℝ)..t, α_dot s)
  have hgron := bbd_gronwall_piecewise I α_dot S hI_cont hI hα_int hα_cont
  have hg_nn : ∀ t ≥ 0, 0 ≤ g t := fun t ht => mul_nonneg (hnn t ht).1 (Real.exp_pos _).le
  have hprod_le : ∀ t ≥ 0, c t * I t ≤ I 0 * g t := fun t ht => by
    have h := mul_le_mul_of_nonneg_left (hgron t ht) (hnn t ht).1
    dsimp only [g]; linarith
  have hstep : ∀ T : ℝ, 0 ≤ T → E 0 - C_BBD * I 0 ≤ E T := by
    intro T hT
    have hsub_set : Set.Ioc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := fun x hx => le_of_lt hx.1
    have hInt_on : IntegrableOn g (Set.Ici 0) volume := hInt
    have hInt_Ioc : IntegrableOn g (Set.Ioc 0 T) volume := hInt_on.mono_set hsub_set
    have hdom_Ioc : IntegrableOn (fun t => I 0 * g t) (Set.Ioc 0 T) volume := hInt_Ioc.const_mul (I 0)
    have hmeas_neg : AEStronglyMeasurable (fun t => -(c t * I t)) (volume.restrict (Set.Ioc 0 T)) := by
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
      have heq : (fun t => c t * I t) = -(fun t => -(c t * I t)) := funext fun t => by simp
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
      refine setIntegral_mono_set hInt_on ?_ (Eventually.of_forall hsub_set)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact hg_nn t ht
    have hI0_nn : 0 ≤ I 0 := (hnn 0 le_rfl).2
    rw [integral_const_mul] at hmono1
    have hbound : E 0 - E T ≤ I 0 * C_BBD := by
      rw [hsub_eq]
      calc ∫ t in Set.Ioc 0 T, c t * I t
          ≤ I 0 * ∫ t in Set.Ioc 0 T, g t := hmono1
        _ ≤ I 0 * ∫ t in Set.Ici (0 : ℝ), g t := mul_le_mul_of_nonneg_left hmono2 hI0_nn
        _ = I 0 * C_BBD := by rw [hVal]
    linarith
  have hlim_le : E 0 - C_BBD * I 0 ≤ 0 :=
    ge_of_tendsto hE_lim (Filter.eventually_atTop.mpr ⟨0, hstep⟩)
  linarith

/-- Piecewise-constant UV/IR Polchinski curvature profile `-κ_UV` on `(-∞, T]` and `+κ_IR` on `(T, ∞)`. -/
def twoRegimeCurvature (T κ_UV κ_IR t : ℝ) : ℝ :=
  if t ≤ T then -κ_UV else κ_IR

lemma twoRegimeCurvature_intervalIntegrable (T κ_UV κ_IR : ℝ) (hT : 0 ≤ T) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (twoRegimeCurvature T κ_UV κ_IR) volume 0 t := by
  by_cases hle : t ≤ T
  · have hEq : Set.EqOn (twoRegimeCurvature T κ_UV κ_IR) (fun _ => -κ_UV) (Set.Ioc 0 t) :=
      fun s hs => by simp [twoRegimeCurvature, le_trans hs.2 hle]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
        hEq.symm measurableSet_Ioc)
  · push Not at hle
    have h1 : IntervalIntegrable (twoRegimeCurvature T κ_UV κ_IR) volume 0 T := by
      have hEq : Set.EqOn (twoRegimeCurvature T κ_UV κ_IR) (fun _ => -κ_UV) (Set.Ioc 0 T) :=
        fun s hs => by simp [twoRegimeCurvature, hs.2]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
          hEq.symm measurableSet_Ioc)
    have h2 : IntervalIntegrable (twoRegimeCurvature T κ_UV κ_IR) volume T t := by
      have hEq : Set.EqOn (twoRegimeCurvature T κ_UV κ_IR) (fun _ => κ_IR) (Set.Ioc T t) :=
        fun s hs => by simp [twoRegimeCurvature, not_le.mpr hs.1]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle.le).mpr
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
          hEq.symm measurableSet_Ioc)
    exact h1.trans h2

lemma twoRegimeCurvature_continuousAt (T κ_UV κ_IR t : ℝ) (hne : t ≠ T) :
    ContinuousAt (twoRegimeCurvature T κ_UV κ_IR) t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hEq : twoRegimeCurvature T κ_UV κ_IR =ᶠ[nhds t] fun _ => -κ_UV :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => by
        simp [twoRegimeCurvature, le_of_lt (Set.mem_Iio.mp hs)]
    exact continuousAt_const.congr hEq.symm
  · have hEq : twoRegimeCurvature T κ_UV κ_IR =ᶠ[nhds t] fun _ => κ_IR :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs => by
        simp [twoRegimeCurvature, not_le.mpr (Set.mem_Ioi.mp hs)]
    exact continuousAt_const.congr hEq.symm

/-- Exact integration identity connecting `twoRegimeCurvature` directly to
    `HelfferSjostrandDecay.twoRegimeExponent` for all `t ≥ 0`. -/
theorem twoRegimeCurvature_integral_eq {T κ_UV κ_IR t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) :
    -2 * (∫ s in (0 : ℝ)..t, twoRegimeCurvature T κ_UV κ_IR s) =
      HelfferSjostrandDecay.twoRegimeExponent T κ_UV κ_IR t := by
  unfold HelfferSjostrandDecay.twoRegimeExponent
  by_cases hle : t ≤ T
  · simp only [hle, ↓reduceIte]
    have hEq : Set.EqOn (twoRegimeCurvature T κ_UV κ_IR) (fun _ => -κ_UV) (Set.Ioc 0 t) :=
      fun s hs => by simp [twoRegimeCurvature, le_trans hs.2 hle]
    rw [intervalIntegral.integral_of_le ht, setIntegral_congr_fun measurableSet_Ioc hEq,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht]
    ring
  · push Not at hle
    simp only [not_le.mpr hle, ↓reduceIte]
    have h1 := twoRegimeCurvature_intervalIntegrable T κ_UV κ_IR hT T hT
    have h2 : IntervalIntegrable (twoRegimeCurvature T κ_UV κ_IR) volume T t := by
      have hEq : Set.EqOn (twoRegimeCurvature T κ_UV κ_IR) (fun _ => κ_IR) (Set.Ioc T t) :=
        fun s hs => by simp [twoRegimeCurvature, not_le.mpr hs.1]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle.le).mpr
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
          hEq.symm measurableSet_Ioc)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hEq1 : Set.EqOn (twoRegimeCurvature T κ_UV κ_IR) (fun _ => -κ_UV) (Set.Ioc 0 T) :=
      fun s hs => by simp [twoRegimeCurvature, hs.2]
    have hEq2 : Set.EqOn (twoRegimeCurvature T κ_UV κ_IR) (fun _ => κ_IR) (Set.Ioc T t) :=
      fun s hs => by simp [twoRegimeCurvature, not_le.mpr hs.1]
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hle.le,
      setIntegral_congr_fun measurableSet_Ioc hEq1, setIntegral_congr_fun measurableSet_Ioc hEq2,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Real.volume_real_Ioc_of_le hT, Real.volume_real_Ioc_of_le hle.le]
    ring

/-- **Result 5 — End-to-End Two-Regime UV/IR BBD Corollary**:
    directly plugs discontinuous `twoRegimeCurvature T κ_UV κ_IR` (`S = {T}`) into
    `bbd_multiscale_polchinski_lsi_piecewise` and `HelfferSjostrandDecay.bbd_two_regime_closed_form`. -/
theorem bbd_two_regime_polchinski_lsi (E I : ℝ → ℝ) {T κ_UV κ_IR : ℝ}
    (hT : 0 ≤ T) (hUV : 0 < κ_UV) (hIR : 0 < κ_IR)
    (hE : ∀ t ≥ 0, HasDerivAt E (-(I t)) t)
    (hE_lim : Filter.Tendsto E Filter.atTop (nhds 0))
    (hI_nn : ∀ t ≥ 0, 0 ≤ I t)
    (hI_cont : ContinuousOn I (Set.Ici 0))
    (hI : ∀ t : ℝ, 0 < t → t ≠ T →
      ∃ I' : ℝ, HasDerivAt I I' t ∧ I' ≤ -2 * twoRegimeCurvature T κ_UV κ_IR t * I t) :
    E 0 ≤ ((Real.exp (2 * κ_UV * T) - 1) / (2 * κ_UV) +
      Real.exp (2 * κ_UV * T) / (2 * κ_IR)) * I 0 := by
  have ⟨hInt_exp, hVal_exp⟩ := HelfferSjostrandDecay.bbd_two_regime_closed_form hT hUV hIR
  have hEqOn : Set.EqOn
      (fun t => (1 : ℝ) * Real.exp (-2 * ∫ s in (0 : ℝ)..t, twoRegimeCurvature T κ_UV κ_IR s))
      (fun t => Real.exp (HelfferSjostrandDecay.twoRegimeExponent T κ_UV κ_IR t))
      (Set.Ici 0) := fun t ht => by
    dsimp only
    rw [one_mul, twoRegimeCurvature_integral_eq hT ht]
  have hInt : Integrable
      (fun t => (1 : ℝ) * Real.exp (-2 * ∫ s in (0 : ℝ)..t, twoRegimeCurvature T κ_UV κ_IR s))
      (volume.restrict (Set.Ici 0)) :=
    MeasureTheory.IntegrableOn.congr_fun hInt_exp hEqOn.symm measurableSet_Ici
  have hVal : (∫ t, (1 : ℝ) * Real.exp (-2 * ∫ s in (0 : ℝ)..t, twoRegimeCurvature T κ_UV κ_IR s)
      ∂(volume.restrict (Set.Ici 0))) =
      (Real.exp (2 * κ_UV * T) - 1) / (2 * κ_UV) + Real.exp (2 * κ_UV * T) / (2 * κ_IR) := by
    rw [setIntegral_congr_fun measurableSet_Ici hEqOn, hVal_exp]
  refine bbd_multiscale_polchinski_lsi_piecewise E I (fun _ => 1) (twoRegimeCurvature T κ_UV κ_IR)
    {T} _ (fun t ht => by simpa only [one_mul] using hE t ht) hE_lim
    (fun t ht => ⟨zero_le_one, hI_nn t ht⟩) hI_cont
    (fun t ht => hI t ht.1 (by simpa using ht.2))
    (fun t ht => twoRegimeCurvature_intervalIntegrable T κ_UV κ_IR hT t ht)
    (fun t ht => twoRegimeCurvature_continuousAt T κ_UV κ_IR t (by simpa using ht.2))
    hInt hVal

end PiecewiseBBD

/-! ## 7. Canonical Gap Statement and Complete Proof (`YM-W807`) -/

/-- **Gap YM-W807 — Unconditional Weighted Helffer–Sjöstrand Exponential Decay on Sacred
    `V3Defs.PerTorusV3` & Piecewise-Continuous BBD Multiscale Polchinski LSI**:
    1. Unconditional volume-uniform Poincaré spectral gap on `V3.PerTorusV3 Λ` for ALL `N ≥ 2`,
       `Λ : SymmetricBox`, `0 ≤ β < N² / 48`, and ALL intrinsic `IsPerC1 N Λ F` (zero `C³` Poisson `u`).
    2. Unconditional volume-uniform weighted Helffer–Sjöstrand exponential decay of
       `V3.perOSConnectedPairingV3` on `V3.PerTorusV3 Λ` via the 1-Lipschitz periodic circular
       distance `φ_R(t)` for ALL `N ≥ 2`, `Λ`, `0 ≤ β`, `0 ≤ α` with `κ_α > 0`, and `n + R + 1 ≤ Λ.Lt`.
    3. Unconditional survival in the sacred V3 iterated thermodynamic limit `lim_{Ls → ∞} lim_{Lt → ∞}`,
       plus a concrete gauge-invariant spatial-plaquette non-vacuity witness.
    4. Piecewise-continuous BBD multiscale Polchinski LSI theorem with finite breakpoint set
       `S : Finset ℝ` (curing `YM-W601`'s `Continuous α_dot` restriction).
    5. End-to-end two-regime UV/IR BBD Polchinski LSI corollary plugging `twoRegimeCurvature`
       (`S = {T}`) directly into (4). -/
def Stmt_UnconditionalPerTorusV3HSAndPiecewiseBBD : Prop :=
  -- (1) Unconditional volume-uniform Poincaré on sacred `V3.PerTorusV3 Λ` (`0 ≤ β < N² / 48`)
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β → β < (N : ℝ) ^ 2 / 48 →
    ∀ (F : PerConfigV3 N Λ → ℝ), IsPerC1 N Λ F →
      perWilsonVarV3 N β Λ F ≤
        ((N : ℝ) / 4 - 12 * β / (N : ℝ))⁻¹ *
          ∫ U : PerConfigV3 N Λ, perGammaV3 N Λ F U ∂(perWilsonMeasureV3 N β Λ)) ∧
  -- (2) Unconditional weighted Helffer–Sjöstrand OS two-point exponential decay on `V3.PerTorusV3 Λ`
  (∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β α : ℝ),
    0 ≤ β → 0 ≤ α →
    0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) →
    ∀ (R n : ℕ), n + R + 1 ≤ Λ.Lt →
      ∀ (F : GaugeConfig N → ℝ),
        (∀ U V : GaugeConfig N,
          (∀ m : Link, 0 ≤ m.site 0 → m.site 0 ≤ (R : ℤ) → U m = V m) → F U = F V) →
        IsPerC1 N Λ (fun W => F (timeReflectConfig (liftPerConfigV3 W))) →
        IsPerC1 N Λ (fun W => F (timeShiftConfig n (liftPerConfigV3 W))) →
        |(perOSConnectedPairingV3 (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ))).re| ≤
          ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
            Real.exp (-α * (n : ℝ)) *
            Real.sqrt (perDirichletEnergyV3 N Λ β
              (fun W => F (timeReflectConfig (liftPerConfigV3 W)))) *
            Real.sqrt (perDirichletEnergyV3 N Λ β
              (fun W => F (timeShiftConfig n (liftPerConfigV3 W))))) ∧
  -- (3) Survival in the sacred V3 iterated thermodynamic limit `lim_{Ls → ∞} lim_{Lt → ∞}`
  --     together with a concrete gauge-invariant non-vacuity witness
  ((∀ (N : ℕ), 2 ≤ N → ∀ (β α : ℝ), 0 ≤ β → 0 ≤ α →
    0 < (N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α) →
    ∀ (R n : ℕ) (F : GaugeConfig N → ℝ) (M : ℝ),
      (∀ U V : GaugeConfig N,
        (∀ m : Link, 0 ≤ m.site 0 → m.site 0 ≤ (R : ℤ) → U m = V m) → F U = F V) →
      (∀ (Λ : SymmetricBox),
        IsPerC1 N Λ (fun W => F (timeReflectConfig (liftPerConfigV3 W))) ∧
        IsPerC1 N Λ (fun W => F (timeShiftConfig n (liftPerConfigV3 W))) ∧
        perDirichletEnergyV3 N Λ β
          (fun W => F (timeReflectConfig (liftPerConfigV3 W))) ≤ M ∧
        perDirichletEnergyV3 N Λ β
          (fun W => F (timeShiftConfig n (liftPerConfigV3 W))) ≤ M) →
      ∀ (cyl : ℕ → ℂ) (infLim : ℂ),
        (∀ (Ls : ℕ) (hLs : 1 ≤ Ls),
          Filter.Tendsto
            (fun Lt : ℕ =>
              perOSConnectedPairingV3 (SUNHaar.sunHaarMeasure N) β
                ⟨Ls, max 1 Lt, hLs, le_max_left 1 Lt⟩
                (fun V => (F V : ℂ)) (fun V => (F (timeShiftConfig n V) : ℂ)))
            Filter.atTop (nhds (cyl Ls))) →
        Filter.Tendsto cyl Filter.atTop (nhds infLim) →
        |infLim.re| ≤
          ((N : ℝ) / 4 - (3 * β / (N : ℝ)) * (1 + 3 * Real.exp α))⁻¹ *
            Real.exp (-α * (n : ℝ)) * M) ∧
   (∀ (N : ℕ),
      (∀ (g : GaugeTransform N) (U : GaugeConfig N),
        spatialPlaquetteObs N (gaugeAct g U) = spatialPlaquetteObs N U) ∧
      (∀ U V : GaugeConfig N,
        (∀ m : Link, 0 ≤ m.site 0 → m.site 0 ≤ (0 : ℤ) → U m = V m) →
        spatialPlaquetteObs N U = spatialPlaquetteObs N V) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (Λ : SymmetricBox) (β : ℝ) (n : ℕ),
        IsPerC1 N Λ (fun W => spatialPlaquetteObs N (timeReflectConfig (liftPerConfigV3 W))) ∧
        IsPerC1 N Λ (fun W => spatialPlaquetteObs N (timeShiftConfig n (liftPerConfigV3 W))) ∧
        perDirichletEnergyV3 N Λ β
          (fun W => spatialPlaquetteObs N (timeReflectConfig (liftPerConfigV3 W))) ≤ M ∧
        perDirichletEnergyV3 N Λ β
          (fun W => spatialPlaquetteObs N (timeShiftConfig n (liftPerConfigV3 W))) ≤ M)) ∧
  -- (4) Piecewise-continuous BBD multiscale Polchinski LSI (`S : Finset ℝ`)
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
  -- (5) End-to-end two-regime UV/IR BBD corollary directly plugging `twoRegimeCurvature` into (4)
  (∀ (E I : ℝ → ℝ) (T κ_UV κ_IR : ℝ),
    0 ≤ T → 0 < κ_UV → 0 < κ_IR →
    (∀ t ≥ 0, HasDerivAt E (-(I t)) t) →
    Filter.Tendsto E Filter.atTop (nhds 0) →
    (∀ t ≥ 0, 0 ≤ I t) →
    ContinuousOn I (Set.Ici 0) →
    (∀ t, 0 < t → t ≠ T → ∃ I' : ℝ, HasDerivAt I I' t ∧
      I' ≤ -2 * twoRegimeCurvature T κ_UV κ_IR t * I t) →
    E 0 ≤ ((Real.exp (2 * κ_UV * T) - 1) / (2 * κ_UV) +
      Real.exp (2 * κ_UV * T) / (2 * κ_IR)) * I 0)

theorem unconditional_perTorusV3_hs_and_piecewise_bbd :
    Stmt_UnconditionalPerTorusV3HSAndPiecewiseBBD := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro N hN Λ β hβ hβ_lt F hF
    exact perTorusV3_unconditional_poincare hN Λ hβ hβ_lt hF
  · intro N hN Λ β α hβ hα hκ R n hLt F hsupp hRefl hShift
    exact perTorusV3_unconditional_os_decay hN Λ hβ hα hκ R n hLt hsupp hRefl hShift
  · intro N hN β α hβ hα hκ R n F M hsupp hUnif cyl infLim hCyl hInf
    exact perTorusV3_iterated_thermo_limit_decay hN hβ hα hκ R n hsupp hUnif cyl infLim hCyl hInf
  · intro N
    exact spatialPlaquetteObs_nonvacuous_witness
  · intro E I c α_dot S C_BBD hE hElim hnn hIcont hI hαint hαcont hInt hVal
    exact bbd_multiscale_polchinski_lsi_piecewise E I c α_dot S C_BBD hE hElim hnn hIcont hI
      hαint hαcont hInt hVal
  · intro E I T κ_UV κ_IR hT hUV hIR hE hElim hInn hIcont hI
    exact bbd_two_regime_polchinski_lsi E I hT hUV hIR hE hElim hInn hIcont hI

end YangMillsMassGap.Research.UnconditionalPerTorusV3HSDecay
