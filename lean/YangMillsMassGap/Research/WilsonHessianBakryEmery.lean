import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.LatticeSchwingerDyson
import YangMillsMassGap.Research.MultiLinkLoopEq
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.BakryEmerySUN
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sharp 4D Wilson Hessian, Bakry–Émery Curvature Positivity & Pi-Flux Breakdown (`YM-W516`)

Implements Target 3 of the Ricci / Bakry–Émery pathway for 4D `SU(N)` Wilson lattice gauge theory
on every finite time-reflection-symmetric box `Λ : SymmetricBox`, every `N ≥ 2`, and every `β ≥ 0`:

1. **Exact sharp 4D Wilson Hessian bound**:
   Parallel-transporting the four link variations around each plaquette `p` gives
   `Hess s_p(U)[X, X] = -(1/N) Re Tr((∑_k Y_k² + 2 ∑_{j<k} Y_j Y_k) U_p)`.
   Frobenius Cauchy–Schwarz, unitary invariance, and `MultiLinkLoopEq.card_touchingPlaquettes_le_six`
   yield the sharp uniform bound `|wilsonActionHessian β Λ U X| ≤ (12 β / N) ∑_l g1NormSq (X l)`.
2. **Volume-uniform Bakry–Émery positivity on `0 ≤ β < N² / 48` & Gibbs Lichnerowicz bound**:
   Combining the product `SU(N)^{|E_Λ|}` Ricci curvature `(N / 4) I` (via `BakryEmerySUN`) with
   the 4D Wilson Hessian bound gives `((N / 4) - 12 β / N) * boxGamma N Λ F U ≤ wilsonGamma2 β Λ F U`
   uniformly in `Λ : SymmetricBox`, together with the Gibbs-integrated Lichnerowicz inequality via
   `MultiLinkLoopEq.box_haar_integration_by_parts`.
3. **Exact explicit `π`-flux breakdown witness for `β > N² / 12`**:
   With `Z_N = diag(-1, -1, 1, ..., 1) ∈ SU(N)` and `U_pi(x, μ) = Z_N^{∑_{ν < μ} x_ν}`, every
   plaquette in `Λ.boxPlaquettes` has exact holonomy `Z_N`, and perturbing the origin link
   `l₀ = (0, 0)` along `T_{(0,1)}` produces `wilsonActionHessian β Λ U_pi X₀ = -(3 β / N)`,
   making `Ric + Hess S_W < 0` for all `β > N² / 12`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory YangMillsMassGap

namespace YangMillsMassGap.Research.WilsonHessianBakryEmery

open ChatterjeeRecursion BakryEmerySUN MultiLinkLoopEq

/-! ## 1. `g₁` Metric, Frobenius Norm, Unitary Invariance & Cauchy–Schwarz -/

/-- The bi-invariant `g₁`-norm squared `g₁(X, X) = Re(-2 Tr(X²))` on `M_N(ℂ)`,
    normalized so that `g1NormSq (gellMann N a) = 1` for every generalized Gell-Mann generator. -/
def g1NormSq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (-2 * Matrix.trace (X * X)).re

/-- Squared Frobenius / Hilbert–Schmidt norm `‖M‖_F² = ∑_{i, j} ‖M i j‖²`. -/
def frobNormSq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2

lemma frobNormSq_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ frobNormSq M := by
  unfold frobNormSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma frobNormSq_zero {N : ℕ} : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  unfold frobNormSq
  simp

lemma frobNormSq_neg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : frobNormSq (-M) = frobNormSq M := by
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

lemma re_star_mul_self_eq_norm_sq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm]
  exact SUNHaar.re_mul_star_eq_norm_sq z

lemma frobNormSq_eq_re_trace_star_mul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq M = (Matrix.trace (star M * M)).re := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum,
    re_star_mul_self_eq_norm_sq]
  rw [Finset.sum_comm]

lemma frobNormSq_mul_sun {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (U : SUN N) :
    frobNormSq (M * U.1) = frobNormSq M := by
  rw [frobNormSq_eq_re_trace_star_mul, frobNormSq_eq_re_trace_star_mul]
  congr 1
  have hUu : U.1 * star U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  calc Matrix.trace (star (M * U.1) * (M * U.1))
      = Matrix.trace ((star U.1 * (star M * M)) * U.1) := by
          rw [star_mul]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace (U.1 * (star U.1 * (star M * M))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((U.1 * star U.1) * (star M * M)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (star M * M) := by rw [hUu, Matrix.one_mul]

lemma frobNormSq_sun_mul {N : ℕ} (U : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (U.1 * M) = frobNormSq M := by
  rw [frobNormSq_eq_re_trace_star_mul, frobNormSq_eq_re_trace_star_mul]
  congr 1
  have hUu : star U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  calc Matrix.trace (star (U.1 * M) * (U.1 * M))
      = Matrix.trace (star M * (star U.1 * U.1) * M) := by
          rw [star_mul]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace (star M * M) := by rw [hUu, Matrix.mul_one]

lemma frobNormSq_conj_sun {N : ℕ} (U : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (U.1 * M * (U⁻¹).1) = frobNormSq M := by
  rw [frobNormSq_mul_sun (U.1 * M) U⁻¹, frobNormSq_sun_mul U M]

lemma g1NormSq_zero {N : ℕ} : g1NormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  unfold g1NormSq
  simp

lemma g1NormSq_eq_two_mul_frobNormSq {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    g1NormSq X = 2 * frobNormSq X := by
  unfold g1NormSq
  rw [frobNormSq_eq_re_trace_star_mul, hX.1, Matrix.neg_mul, Matrix.trace_neg]
  have h2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
  rw [h2, Complex.re_ofReal_mul, Complex.neg_re]
  ring

lemma g1NormSq_nonneg_of_isInsuN {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    0 ≤ g1NormSq X := by
  rw [g1NormSq_eq_two_mul_frobNormSq hX]
  linarith [frobNormSq_nonneg X]

lemma g1NormSq_gellMann (N : ℕ) (a : GellMannIndex N) :
    g1NormSq (gellMann N a) = 1 := by
  unfold g1NormSq
  rw [trace_gellMann]
  simp
  norm_num

lemma g1NormSq_sum_gellMann {N : ℕ} (c : GellMannIndex N → ℝ) :
    g1NormSq (∑ a : GellMannIndex N, c a • gellMann N a) = ∑ a : GellMannIndex N, (c a) ^ 2 := by
  unfold g1NormSq
  have hmul :
      (∑ a : GellMannIndex N, c a • gellMann N a) *
        (∑ b : GellMannIndex N, c b • gellMann N b) =
      ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        ((c a * c b : ℝ) : ℂ) • (gellMann N a * gellMann N b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_smul_eq_ofReal_smul, real_smul_eq_ofReal_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.ofReal_mul]
  rw [hmul, Matrix.trace_sum]
  simp_rw [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_gellMann]
  have hsum :
      ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        ((c a * c b : ℝ) : ℂ) * (if a = b then (-1 / 2 : ℂ) else 0) =
      (-1 / 2 : ℂ) * ((∑ a : GellMannIndex N, (c a) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner :
        ∑ b : GellMannIndex N, ((c a * c b : ℝ) : ℂ) * (if a = b then (-1 / 2 : ℂ) else 0) =
        ((c a * c a : ℝ) : ℂ) * (-1 / 2 : ℂ) := by
      simp [mul_ite]
    rw [hinner, Complex.ofReal_pow]
    push_cast
    ring
  rw [hsum]
  have hsimp : (-2 : ℂ) * ((-1 / 2 : ℂ) * ((∑ a : GellMannIndex N, (c a) ^ 2 : ℝ) : ℂ)) =
      ((∑ a : GellMannIndex N, (c a) ^ 2 : ℝ) : ℂ) := by ring
  rw [hsimp, Complex.ofReal_re]

lemma isInsuN_zero {N : ℕ} : LoopEquations.IsInsuN (0 : Matrix (Fin N) (Fin N) ℂ) := by
  exact ⟨by simp, by simp⟩

lemma isInsuN_neg {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ} (hX : LoopEquations.IsInsuN X) :
    LoopEquations.IsInsuN (-X) := by
  exact ⟨by rw [star_neg, hX.1], by rw [Matrix.trace_neg, hX.2, neg_zero]⟩

lemma isInsuN_conj_sun {N : ℕ} (U : SUN N) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    LoopEquations.IsInsuN (U.1 * X * (U⁻¹).1) := by
  have hinv : (U⁻¹).1 = star U.1 := rfl
  have hUu : star U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  constructor
  · rw [hinv, star_mul, star_mul, star_star, hX.1]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · rw [hinv, Matrix.trace_mul_comm (U.1 * X) (star U.1), ← Matrix.mul_assoc, hUu,
      Matrix.one_mul, hX.2]

lemma isInsuN_sum_real_smul {N : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (X : ι → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ i ∈ s, LoopEquations.IsInsuN (X i)) :
    LoopEquations.IsInsuN (∑ i ∈ s, c i • X i) := by
  constructor
  · rw [star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [real_smul_eq_ofReal_smul, star_smul, Complex.star_def, Complex.conj_ofReal, (hX i hi).1,
      smul_neg]
  · rw [Matrix.trace_sum]
    exact Finset.sum_eq_zero fun i hi => by
      rw [Matrix.trace_smul, (hX i hi).2, smul_zero]

/-- Frobenius Cauchy–Schwarz inequality for matrix traces:
    `|Re Tr(A B)| ≤ ‖A‖_F ‖B‖_F`. -/
theorem abs_re_trace_mul_le_sqrt_frobNormSq {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    |(Matrix.trace (A * B)).re| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have h1 : |(Matrix.trace (A * B)).re| ≤ ‖Matrix.trace (A * B)‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖Matrix.trace (A * B)‖ ≤ ∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    have htr : Matrix.trace (A * B) = ∑ p : Fin N × Fin N, A p.1 p.2 * B p.2 p.1 := by
      rw [Fintype.sum_prod_type]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htr]
    calc ‖∑ p : Fin N × Fin N, A p.1 p.2 * B p.2 p.1‖
        ≤ ∑ p : Fin N × Fin N, ‖A p.1 p.2 * B p.2 p.1‖ := norm_sum_le _ _
      _ = ∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
          refine Finset.sum_congr rfl fun p _ => norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
  have hA : ∑ p : Fin N × Fin N, ‖A p.1 p.2‖ ^ 2 = frobNormSq A := by
    rw [Fintype.sum_prod_type]; rfl
  have hB : ∑ p : Fin N × Fin N, ‖B p.2 p.1‖ ^ 2 = frobNormSq B := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  rw [hA, hB] at hcs
  have hsum_nn : 0 ≤ ∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ :=
    Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h3 : ∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ ≤
      Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
    rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
    exact Real.le_sqrt_of_sq_le hcs
  exact (h1.trans h2).trans h3

/-- Unitary-invariant trace bound in the `g₁` metric for `A, B ∈ su(N)` and `U ∈ SU(N)`:
    `|Re Tr(A B U)| ≤ (1 / 2) √g₁(A) √g₁(B)`. -/
theorem abs_re_trace_mul_mul_sun_le {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : LoopEquations.IsInsuN A) (hB : LoopEquations.IsInsuN B)
    (U : SUN N) :
    |(Matrix.trace (A * B * U.1)).re| ≤
      (1 / 2 : ℝ) * Real.sqrt (g1NormSq A) * Real.sqrt (g1NormSq B) := by
  rw [Matrix.mul_assoc]
  have h := abs_re_trace_mul_le_sqrt_frobNormSq A (B * U.1)
  rw [frobNormSq_mul_sun B U] at h
  have hA2 : frobNormSq A = g1NormSq A / 2 := by
    rw [g1NormSq_eq_two_mul_frobNormSq hA]; ring
  have hB2 : frobNormSq B = g1NormSq B / 2 := by
    rw [g1NormSq_eq_two_mul_frobNormSq hB]; ring
  rw [hA2, hB2, Real.sqrt_div (g1NormSq_nonneg_of_isInsuN hA),
    Real.sqrt_div (g1NormSq_nonneg_of_isInsuN hB)] at h
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hrew : Real.sqrt (g1NormSq A) / Real.sqrt 2 * (Real.sqrt (g1NormSq B) / Real.sqrt 2) =
      (1 / 2 : ℝ) * Real.sqrt (g1NormSq A) * Real.sqrt (g1NormSq B) := by
    rw [div_mul_div_comm, hsq2]
    ring
  rw [hrew] at h
  exact h

/-! ## 2. 4D Wilson Action Along Geodesics, Parallel Transport & Sharp Hessian Bound -/

/-- Extend a box tangent vector field `X : Λ.boxLinks → M_N(ℂ)` to all of `Link` by `0` outside. -/
def extendBoxVec {N : ℕ} {Λ : SymmetricBox}
    (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (l : Link) : Matrix (Fin N) (Fin N) ℂ :=
  if hl : l ∈ Λ.boxLinks then X ⟨l, hl⟩ else 0

lemma isInsuN_extendBoxVec {N : ℕ} {Λ : SymmetricBox}
    {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l)) (l : Link) :
    LoopEquations.IsInsuN (extendBoxVec X l) := by
  unfold extendBoxVec
  split_ifs with hl
  · exact hX ⟨l, hl⟩
  · exact isInsuN_zero

lemma shiftSite_comm (x : Site) (μ ν : Fin 4) :
    shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ := by
  funext ρ
  simp only [shiftSite]
  ring

/-- Characterization of link membership in `Λ.boxLinks`. -/
lemma mem_boxLinks_iff {Λ : SymmetricBox} {l : Link} :
    l ∈ Λ.boxLinks ↔ l.site ∈ Λ.boxSites ∧ shiftSite l.site l.dir ∈ Λ.boxSites := by
  unfold SymmetricBox.boxLinks
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨x, μ⟩, hmem, hmk⟩, hshift⟩
    rw [Finset.mem_product] at hmem
    cases hmk
    exact ⟨hmem.1, hshift⟩
  · rintro ⟨hs, hshift⟩
    exact ⟨⟨(l.site, l.dir), Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, rfl⟩, hshift⟩

/-- Every plaquette `p ∈ Λ.boxPlaquettes` has all four corners in `Λ.boxSites` and all four
    boundary links in `Λ.boxLinks`. -/
lemma boxPlaquettes_links_mem_boxLinks {Λ : SymmetricBox} {p : Plaquette}
    (hp : p ∈ Λ.boxPlaquettes) :
    (⟨p.site, p.dir1⟩ : Link) ∈ Λ.boxLinks ∧
    (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ∈ Λ.boxLinks ∧
    (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ∈ Λ.boxLinks ∧
    (⟨p.site, p.dir2⟩ : Link) ∈ Λ.boxLinks := by
  unfold SymmetricBox.boxPlaquettes at hp
  rw [Finset.mem_filter, Finset.mem_image] at hp
  rcases hp with ⟨⟨⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩, hmem, hmk⟩, h1, h2, h12⟩
  rw [Finset.mem_product] at hmem
  have hx : p.site ∈ Λ.boxSites := by
    have : p.site = x := congrArg Plaquette.site hmk.symm
    rw [this]; exact hmem.1
  refine ⟨mem_boxLinks_iff.mpr ⟨hx, h1⟩, mem_boxLinks_iff.mpr ⟨h1, h12⟩,
    mem_boxLinks_iff.mpr ⟨h2, ?_⟩, mem_boxLinks_iff.mpr ⟨hx, h2⟩⟩
  rw [shiftSite_comm]
  exact h12

/-- Plaquette holonomy matrix evaluated along the simultaneous link geodesic `t ↦ exp(t X_l) U_l`. -/
def plaquetteCurveMat {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  let V := extendBoxConfig U
  let X' := extendBoxVec X
  let l1 : Link := ⟨p.site, p.dir1⟩
  let l2 : Link := ⟨shiftSite p.site p.dir1, p.dir2⟩
  let l3 : Link := ⟨shiftSite p.site p.dir2, p.dir1⟩
  let l4 : Link := ⟨p.site, p.dir2⟩
  (NormedSpace.exp (t • X' l1) * (V l1).1) *
  (NormedSpace.exp (t • X' l2) * (V l2).1) *
  (((V l3)⁻¹).1 * NormedSpace.exp ((-t) • X' l3)) *
  (((V l4)⁻¹).1 * NormedSpace.exp ((-t) • X' l4))

/-- The 4D Wilson action evaluated along the simultaneous link geodesic `t ↦ exp(t X_l) U_l`. -/
def wilsonActionAlongGeodesic {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : ℝ :=
  β * ∑ p ∈ Λ.boxPlaquettes,
    (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteCurveMat U X p t)).re)

/-- **Riemannian Hessian quadratic form of the 4D Wilson action** on `SU(N)^{|E_Λ|}`:
    `Hess_{M_Λ} S_W(β, Λ; U)[X, X] = d²/dt²|_{t=0} S_W(β, Λ; t ↦ exp(t X_l) U_l)`. -/
def wilsonActionHessian {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  deriv (deriv (wilsonActionAlongGeodesic β Λ U X)) 0

lemma exp_neg_smul_eq_star_exp_smul {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) (t : ℝ) :
    star (NormedSpace.exp (t • X)) = NormedSpace.exp ((-t) • X) := by
  have hXs : Matrix.conjTranspose X = -X := hX.1
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    hXs, star_trivial, smul_neg, neg_smul]

/-- Along any `su(N)` tangent vector field `X`, `wilsonActionAlongGeodesic` equals the exact
    canonical `Defs.wilsonAction` along the `SU(N)^{|E_Λ|}` geodesic `t ↦ expSU (X l) t * U l`. -/
theorem wilsonActionAlongGeodesic_eq_wilsonAction {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (t : ℝ) :
    wilsonActionAlongGeodesic β Λ U X t =
      wilsonAction β Λ.boxPlaquettes
        (extendBoxConfig (fun l => LatticeSchwingerDyson.expSU (X l) (hX l) t * U l)) := by
  unfold wilsonActionAlongGeodesic wilsonAction wilsonPlaquetteDensity
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg (fun z : ℂ => 1 - ((1 : ℝ) / (N : ℝ)) * z.re) (congrArg Matrix.trace ?_)
  have hlink : ∀ l : Link,
      (extendBoxConfig (fun k => LatticeSchwingerDyson.expSU (X k) (hX k) t * U k) l).1 =
        NormedSpace.exp (t • extendBoxVec X l) * (extendBoxConfig U l).1 := by
    intro l
    unfold extendBoxConfig extendBoxVec
    by_cases hl : l ∈ Λ.boxLinks
    · simp only [hl, ↓reduceDIte]; rfl
    · simp only [hl, ↓reduceDIte, smul_zero, NormedSpace.exp_zero, Matrix.one_mul]
  have hlink_inv : ∀ l : Link,
      ((extendBoxConfig (fun k => LatticeSchwingerDyson.expSU (X k) (hX k) t * U k) l)⁻¹).1 =
        ((extendBoxConfig U l)⁻¹).1 * NormedSpace.exp ((-t) • extendBoxVec X l) := by
    intro l
    have hst : ((extendBoxConfig (fun k => LatticeSchwingerDyson.expSU (X k) (hX k) t * U k) l)⁻¹).1 =
        star (extendBoxConfig (fun k => LatticeSchwingerDyson.expSU (X k) (hX k) t * U k) l).1 := rfl
    rw [hst, hlink l, star_mul, exp_neg_smul_eq_star_exp_smul (isInsuN_extendBoxVec hX l) t]
    rfl
  unfold plaquetteCurveMat plaquetteHolonomy
  change _ = ((extendBoxConfig _ _).1 * (extendBoxConfig _ _).1 *
    ((extendBoxConfig _ _)⁻¹).1 * ((extendBoxConfig _ _)⁻¹).1)
  rw [hlink, hlink, hlink_inv, hlink_inv]

/-- Conjugation of the matrix exponential by an element of `SU(N)`. -/
lemma exp_conj_sun {N : ℕ} (W : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    W.1 * NormedSpace.exp M * (W⁻¹).1 = NormedSpace.exp (W.1 * M * (W⁻¹).1) := by
  have hmul : W.1 * (W⁻¹).1 = 1 := by
    change (W * W⁻¹).1 = 1
    rw [mul_inv_cancel]; rfl
  have hunit : IsUnit W.1 := by
    have hdet : IsUnit W.1.det := by
      rw [((Matrix.mem_specialUnitaryGroup_iff).mp W.2).2]
      exact isUnit_one
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hinv : (W⁻¹).1 = W.1⁻¹ := (Matrix.inv_eq_right_inv hmul).symm
  rw [hinv, Matrix.exp_conj W.1 M hunit]

/-- Parallel-transported first link variation on plaquette `p`. -/
def plaqPT1 {N : ℕ} {Λ : SymmetricBox}
    (_U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette) : Matrix (Fin N) (Fin N) ℂ :=
  extendBoxVec X ⟨p.site, p.dir1⟩

/-- Parallel-transported second link variation on plaquette `p`. -/
def plaqPT2 {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette) : Matrix (Fin N) (Fin N) ℂ :=
  let V := extendBoxConfig U
  (V ⟨p.site, p.dir1⟩).1 * extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩ *
    ((V ⟨p.site, p.dir1⟩)⁻¹).1

/-- Parallel-transported third link variation on plaquette `p` (with orientation sign `-1`). -/
def plaqPT3 {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette) : Matrix (Fin N) (Fin N) ℂ :=
  let V := extendBoxConfig U
  let W := V ⟨p.site, p.dir1⟩ * V ⟨shiftSite p.site p.dir1, p.dir2⟩ *
    (V ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹;
  -(W.1 * extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩ * (W⁻¹).1)

/-- Parallel-transported fourth link variation on plaquette `p` (with orientation sign `-1`). -/
def plaqPT4 {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette) : Matrix (Fin N) (Fin N) ℂ :=
  let W := plaquetteHolonomy (extendBoxConfig U) p;
  -(W.1 * extendBoxVec X ⟨p.site, p.dir2⟩ * (W⁻¹).1)

lemma plaqPT1_isInsuN {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ)
    {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (p : Plaquette) : LoopEquations.IsInsuN (plaqPT1 U X p) :=
  isInsuN_extendBoxVec hX _

lemma plaqPT2_isInsuN {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ)
    {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (p : Plaquette) : LoopEquations.IsInsuN (plaqPT2 U X p) :=
  isInsuN_conj_sun _ (isInsuN_extendBoxVec hX _)

lemma plaqPT3_isInsuN {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ)
    {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (p : Plaquette) : LoopEquations.IsInsuN (plaqPT3 U X p) :=
  isInsuN_neg (isInsuN_conj_sun _ (isInsuN_extendBoxVec hX _))

lemma plaqPT4_isInsuN {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ)
    {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (p : Plaquette) : LoopEquations.IsInsuN (plaqPT4 U X p) :=
  isInsuN_neg (isInsuN_conj_sun _ (isInsuN_extendBoxVec hX _))

lemma g1NormSq_plaqPT1 {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ)
    {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ} (_hX : ∀ l, LoopEquations.IsInsuN (X l))
    (p : Plaquette) :
    g1NormSq (plaqPT1 U X p) = g1NormSq (extendBoxVec X ⟨p.site, p.dir1⟩) := rfl

lemma g1NormSq_plaqPT2 {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ)
    {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (p : Plaquette) :
    g1NormSq (plaqPT2 U X p) = g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩) := by
  rw [g1NormSq_eq_two_mul_frobNormSq (plaqPT2_isInsuN U hX p),
    g1NormSq_eq_two_mul_frobNormSq (isInsuN_extendBoxVec hX _)]
  unfold plaqPT2
  rw [frobNormSq_conj_sun]

lemma g1NormSq_plaqPT3 {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ)
    {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (p : Plaquette) :
    g1NormSq (plaqPT3 U X p) = g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩) := by
  rw [g1NormSq_eq_two_mul_frobNormSq (plaqPT3_isInsuN U hX p),
    g1NormSq_eq_two_mul_frobNormSq (isInsuN_extendBoxVec hX _)]
  unfold plaqPT3
  rw [frobNormSq_neg, frobNormSq_conj_sun]

lemma g1NormSq_plaqPT4 {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ)
    {X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ l, LoopEquations.IsInsuN (X l))
    (p : Plaquette) :
    g1NormSq (plaqPT4 U X p) = g1NormSq (extendBoxVec X ⟨p.site, p.dir2⟩) := by
  rw [g1NormSq_eq_two_mul_frobNormSq (plaqPT4_isInsuN U hX p),
    g1NormSq_eq_two_mul_frobNormSq (isInsuN_extendBoxVec hX _)]
  unfold plaqPT4
  rw [frobNormSq_neg, frobNormSq_conj_sun]

/-- Exact parallel-transport factorization of the geodesic plaquette holonomy curve:
    `U_p(t) = exp(t Y₁) exp(t Y₂) exp(t Y₃) exp(t Y₄) U_p`. -/
theorem plaquetteCurveMat_eq_exp_pt {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette) (t : ℝ) :
    plaquetteCurveMat U X p t =
      NormedSpace.exp (t • plaqPT1 U X p) *
      NormedSpace.exp (t • plaqPT2 U X p) *
      NormedSpace.exp (t • plaqPT3 U X p) *
      NormedSpace.exp (t • plaqPT4 U X p) *
      (plaquetteHolonomy (extendBoxConfig U) p).1 := by
  let V := extendBoxConfig U
  let X' := extendBoxVec X
  let g1 : SUN N := V ⟨p.site, p.dir1⟩
  let g2 : SUN N := V ⟨shiftSite p.site p.dir1, p.dir2⟩
  let g3 : SUN N := V ⟨shiftSite p.site p.dir2, p.dir1⟩
  let g4 : SUN N := V ⟨p.site, p.dir2⟩
  let W3 : SUN N := g1 * g2 * g3⁻¹
  let W4 : SUN N := plaquetteHolonomy V p
  have hW4 : W4 = W3 * g4⁻¹ := rfl
  have h2 : NormedSpace.exp (t • plaqPT2 U X p) =
      g1.1 * NormedSpace.exp (t • X' ⟨shiftSite p.site p.dir1, p.dir2⟩) * (g1⁻¹).1 := by
    rw [exp_conj_sun g1]
    congr 1
    change t • (g1.1 * X' ⟨shiftSite p.site p.dir1, p.dir2⟩ * (g1⁻¹).1) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  have h3 : NormedSpace.exp (t • plaqPT3 U X p) =
      W3.1 * NormedSpace.exp ((-t) • X' ⟨shiftSite p.site p.dir2, p.dir1⟩) * (W3⁻¹).1 := by
    rw [exp_conj_sun W3]
    congr 1
    change t • -(W3.1 * X' ⟨shiftSite p.site p.dir2, p.dir1⟩ * (W3⁻¹).1) = _
    simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have h4 : NormedSpace.exp (t • plaqPT4 U X p) =
      W4.1 * NormedSpace.exp ((-t) • X' ⟨p.site, p.dir2⟩) * (W4⁻¹).1 := by
    rw [exp_conj_sun W4]
    congr 1
    change t • -(W4.1 * X' ⟨p.site, p.dir2⟩ * (W4⁻¹).1) = _
    simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have hW4invW4 : (W4⁻¹).1 * W4.1 = 1 := by
    change (W4⁻¹ * W4).1 = 1
    rw [inv_mul_cancel]; rfl
  have hW3invW4 : (W3⁻¹).1 * W4.1 = (g4⁻¹).1 := by
    change (W3⁻¹ * (W3 * g4⁻¹)).1 = (g4⁻¹).1
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hg1invW3 : (g1⁻¹).1 * W3.1 = (g2 * g3⁻¹).1 := by
    change (g1⁻¹ * (g1 * g2 * g3⁻¹)).1 = (g2 * g3⁻¹).1
    rw [mul_assoc g1 g2 g3⁻¹, ← mul_assoc g1⁻¹ g1, inv_mul_cancel, one_mul]
  rw [h2, h3, h4]
  change _ = NormedSpace.exp (t • X' ⟨p.site, p.dir1⟩) *
    (g1.1 * NormedSpace.exp (t • X' ⟨shiftSite p.site p.dir1, p.dir2⟩) * (g1⁻¹).1) *
    (W3.1 * NormedSpace.exp ((-t) • X' ⟨shiftSite p.site p.dir2, p.dir1⟩) * (W3⁻¹).1) *
    (W4.1 * NormedSpace.exp ((-t) • X' ⟨p.site, p.dir2⟩) * (W4⁻¹).1) * W4.1
  calc plaquetteCurveMat U X p t
      = (NormedSpace.exp (t • X' ⟨p.site, p.dir1⟩) * g1.1) *
        (NormedSpace.exp (t • X' ⟨shiftSite p.site p.dir1, p.dir2⟩) * (g2 * g3⁻¹).1) *
        (NormedSpace.exp ((-t) • X' ⟨shiftSite p.site p.dir2, p.dir1⟩) * (g4⁻¹).1) *
        NormedSpace.exp ((-t) • X' ⟨p.site, p.dir2⟩) := by
          unfold plaquetteCurveMat
          dsimp only [g1, g2, g3, g4, V, X']
          simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = NormedSpace.exp (t • X' ⟨p.site, p.dir1⟩) *
        (g1.1 * NormedSpace.exp (t • X' ⟨shiftSite p.site p.dir1, p.dir2⟩) * ((g1⁻¹).1 * W3.1)) *
        (NormedSpace.exp ((-t) • X' ⟨shiftSite p.site p.dir2, p.dir1⟩) * ((W3⁻¹).1 * W4.1)) *
        (NormedSpace.exp ((-t) • X' ⟨p.site, p.dir2⟩) * ((W4⁻¹).1 * W4.1)) := by
          rw [hg1invW3, hW3invW4, hW4invW4, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Second-order kernel matrix for a single plaquette `p`:
    `∑_{k=1}^4 Y_k² + 2 ∑_{1 ≤ j < k ≤ 4} Y_j Y_k`. -/
def plaqHessKernel {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (p : Plaquette) : Matrix (Fin N) (Fin N) ℂ :=
  let Y1 := plaqPT1 U X p
  let Y2 := plaqPT2 U X p
  let Y3 := plaqPT3 U X p
  let Y4 := plaqPT4 U X p
  Y1 * Y1 + Y2 * Y2 + Y3 * Y3 + Y4 * Y4 +
    (2 : ℂ) • (Y1 * Y2 + Y1 * Y3 + Y1 * Y4 + Y2 * Y3 + Y2 * Y4 + Y3 * Y4)

/-- Second derivative of a product of two curves in a normed ring. -/
private lemma hasDerivAt_mul_second {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {F F' G G' : ℝ → A} {F'' G'' : A}
    (hF : ∀ t, HasDerivAt F (F' t) t) (hG : ∀ t, HasDerivAt G (G' t) t)
    (hF2 : HasDerivAt F' F'' 0) (hG2 : HasDerivAt G' G'' 0) :
    (∀ t, HasDerivAt (fun s => F s * G s) (F' t * G t + F t * G' t) t) ∧
    HasDerivAt (fun s => F' s * G s + F s * G' s)
      (F'' * G 0 + F' 0 * G' 0 + (F' 0 * G' 0 + F 0 * G'')) 0 := by
  refine ⟨fun t => (hF t).mul (hG t), ?_⟩
  exact (hF2.mul (hG 0)).add ((hF 0).mul hG2)

/-- Exact first and second derivative of `t ↦ 1 - (1/N) Re Tr(exp(t Y₁) exp(t Y₂) exp(t Y₃) exp(t Y₄) Up)`. -/
lemma hasSecondDeriv_plaquetteDensity {N : ℕ} (Y1 Y2 Y3 Y4 Up : Matrix (Fin N) (Fin N) ℂ) :
    ∃ g' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (NormedSpace.exp (s • Y1) * NormedSpace.exp (s • Y2) *
            NormedSpace.exp (s • Y3) * NormedSpace.exp (s • Y4) * Up)).re)
        (g' t) t) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace ((Y1 * Y1 + Y2 * Y2 + Y3 * Y3 + Y4 * Y4 +
            (2 : ℂ) • (Y1 * Y2 + Y1 * Y3 + Y1 * Y4 + Y2 * Y3 + Y2 * Y4 + Y3 * Y4)) * Up)).re) 0 := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  let E1 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Y1)
  let E2 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Y2)
  let E3 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Y3)
  let E4 : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => NormedSpace.exp (s • Y4)
  have hE1 : ∀ t, HasDerivAt E1 (E1 t * Y1) t := fun t => hasDerivAt_exp_smul_const (𝕂 := ℝ) Y1 t
  have hE2 : ∀ t, HasDerivAt E2 (E2 t * Y2) t := fun t => hasDerivAt_exp_smul_const (𝕂 := ℝ) Y2 t
  have hE3 : ∀ t, HasDerivAt E3 (E3 t * Y3) t := fun t => hasDerivAt_exp_smul_const (𝕂 := ℝ) Y3 t
  have hE4 : ∀ t, HasDerivAt E4 (E4 t * Y4) t := fun t => hasDerivAt_exp_smul_const (𝕂 := ℝ) Y4 t
  have hE1_2 : HasDerivAt (fun s => E1 s * Y1) (E1 0 * Y1 * Y1) 0 := (hE1 0).mul_const Y1
  have hE2_2 : HasDerivAt (fun s => E2 s * Y2) (E2 0 * Y2 * Y2) 0 := (hE2 0).mul_const Y2
  have hE3_2 : HasDerivAt (fun s => E3 s * Y3) (E3 0 * Y3 * Y3) 0 := (hE3 0).mul_const Y3
  have hE4_2 : HasDerivAt (fun s => E4 s * Y4) (E4 0 * Y4 * Y4) 0 := (hE4 0).mul_const Y4
  obtain ⟨h12, h12_2⟩ := hasDerivAt_mul_second hE1 hE2 hE1_2 hE2_2
  obtain ⟨h34, h34_2⟩ := hasDerivAt_mul_second hE3 hE4 hE3_2 hE4_2
  obtain ⟨h1234, h1234_2⟩ := hasDerivAt_mul_second h12 h34 h12_2 h34_2
  let P' : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s =>
    ((E1 s * Y1 * E2 s + E1 s * (E2 s * Y2)) * (E3 s * E4 s) +
      E1 s * E2 s * (E3 s * Y3 * E4 s + E3 s * (E4 s * Y4))) * Up
  have hP1 : ∀ t, HasDerivAt (fun s => (E1 s * E2 s) * (E3 s * E4 s) * Up) (P' t) t :=
    fun t => (h1234 t).mul_const Up
  have hP2 : HasDerivAt P'
      (((E1 0 * Y1 * Y1 * E2 0 + E1 0 * Y1 * (E2 0 * Y2) +
          (E1 0 * Y1 * (E2 0 * Y2) + E1 0 * (E2 0 * Y2 * Y2))) * (E3 0 * E4 0) +
        (E1 0 * Y1 * E2 0 + E1 0 * (E2 0 * Y2)) * (E3 0 * Y3 * E4 0 + E3 0 * (E4 0 * Y4)) +
        ((E1 0 * Y1 * E2 0 + E1 0 * (E2 0 * Y2)) * (E3 0 * Y3 * E4 0 + E3 0 * (E4 0 * Y4)) +
          E1 0 * E2 0 * (E3 0 * Y3 * Y3 * E4 0 + E3 0 * Y3 * (E4 0 * Y4) +
            (E3 0 * Y3 * (E4 0 * Y4) + E3 0 * (E4 0 * Y4 * Y4))))) * Up) 0 :=
    h1234_2.mul_const Up
  have hker :
      (E1 0 * Y1 * Y1 * E2 0 + E1 0 * Y1 * (E2 0 * Y2) +
          (E1 0 * Y1 * (E2 0 * Y2) + E1 0 * (E2 0 * Y2 * Y2))) * (E3 0 * E4 0) +
        (E1 0 * Y1 * E2 0 + E1 0 * (E2 0 * Y2)) * (E3 0 * Y3 * E4 0 + E3 0 * (E4 0 * Y4)) +
        ((E1 0 * Y1 * E2 0 + E1 0 * (E2 0 * Y2)) * (E3 0 * Y3 * E4 0 + E3 0 * (E4 0 * Y4)) +
          E1 0 * E2 0 * (E3 0 * Y3 * Y3 * E4 0 + E3 0 * Y3 * (E4 0 * Y4) +
            (E3 0 * Y3 * (E4 0 * Y4) + E3 0 * (E4 0 * Y4 * Y4)))) =
      Y1 * Y1 + Y2 * Y2 + Y3 * Y3 + Y4 * Y4 +
        (2 : ℂ) • (Y1 * Y2 + Y1 * Y3 + Y1 * Y4 + Y2 * Y3 + Y2 * Y4 + Y3 * Y4) := by
    simp only [E1, E2, E3, E4, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
    rw [two_smul]
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  rw [hker] at hP2
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => -((1 : ℝ) / (N : ℝ)) * (Matrix.trace M).re
        map_add' := fun A B => by rw [Matrix.trace_add, Complex.add_re]; ring
        map_smul' := fun c A => by
          simp only [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, RingHom.id_apply,
            smul_eq_mul]
          ring }
  refine ⟨fun s => L (P' s), fun t => ?_, L.hasFDerivAt.comp_hasDerivAt 0 hP2⟩
  have hstep : HasDerivAt (fun s : ℝ => (1 : ℝ) + L ((E1 s * E2 s) * (E3 s * E4 s) * Up))
      (0 + L (P' t)) t :=
    (hasDerivAt_const t (1 : ℝ)).add (L.hasFDerivAt.comp_hasDerivAt t (hP1 t))
  have hfun : (fun s : ℝ => (1 : ℝ) + L ((E1 s * E2 s) * (E3 s * E4 s) * Up)) =
      (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (NormedSpace.exp (s • Y1) * NormedSpace.exp (s • Y2) *
          NormedSpace.exp (s • Y3) * NormedSpace.exp (s • Y4) * Up)).re) := by
    funext s
    change 1 + (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace ((E1 s * E2 s) * (E3 s * E4 s) * Up)).re) = _
    simp only [E1, E2, E3, E4, Matrix.mul_assoc]
    ring
  rw [hfun, zero_add] at hstep
  exact hstep

/-- **Exact parallel-transported formula for the 4D Wilson action Hessian**:
    `Hess S_W(β, Λ; U)[X, X] = β ∑_{p ∈ Λ} (-(1/N) Re Tr(plaqHessKernel(U, X, p) U_p))`. -/
theorem wilsonActionHessian_eq_sum_plaq {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) :
    wilsonActionHessian β Λ U X =
      β * ∑ p ∈ Λ.boxPlaquettes,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaqHessKernel U X p *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re) := by
  have hplaq : ∀ p : Plaquette, ∃ g' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteCurveMat U X p s)).re)
        (g' t) t) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaqHessKernel U X p *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re) 0 := by
    intro p
    obtain ⟨g', hg1, hg2⟩ := hasSecondDeriv_plaquetteDensity (N := N)
      (plaqPT1 U X p) (plaqPT2 U X p) (plaqPT3 U X p) (plaqPT4 U X p)
      (plaquetteHolonomy (extendBoxConfig U) p).1
    refine ⟨g', fun t => ?_, hg2⟩
    have heq : (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (plaquetteCurveMat U X p s)).re) =
        (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (NormedSpace.exp (s • plaqPT1 U X p) * NormedSpace.exp (s • plaqPT2 U X p) *
            NormedSpace.exp (s • plaqPT3 U X p) * NormedSpace.exp (s • plaqPT4 U X p) *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re) :=
      funext fun s => by rw [plaquetteCurveMat_eq_exp_pt U X p s]
    rw [heq]
    exact hg1 t
  choose g' hg1 hg2 using hplaq
  have h1 : ∀ t : ℝ, HasDerivAt (wilsonActionAlongGeodesic β Λ U X)
      (β * ∑ p ∈ Λ.boxPlaquettes, g' p t) t := fun t =>
    (HasDerivAt.fun_sum fun p _ => hg1 p t).const_mul β
  have hderiv1 : deriv (wilsonActionAlongGeodesic β Λ U X) =
      fun t => β * ∑ p ∈ Λ.boxPlaquettes, g' p t :=
    funext fun t => (h1 t).deriv
  have h2 : HasDerivAt (fun t => β * ∑ p ∈ Λ.boxPlaquettes, g' p t)
      (β * ∑ p ∈ Λ.boxPlaquettes,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaqHessKernel U X p *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re)) 0 :=
    (HasDerivAt.fun_sum fun p _ => hg2 p).const_mul β
  unfold wilsonActionHessian
  rw [hderiv1]
  exact h2.deriv

/-- **Sharp single-plaquette Wilson Hessian bound**:
    `|Hess s_p(U)[X, X]| ≤ (2 / N) ∑_{k=1}^4 g₁(X_{l_k})`. -/
theorem abs_single_plaquette_hessian_le {N : ℕ} (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (p : Plaquette) :
    |-((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (plaqHessKernel U X p *
          (plaquetteHolonomy (extendBoxConfig U) p).1)).re| ≤
      (2 / (N : ℝ)) *
        (g1NormSq (extendBoxVec X ⟨p.site, p.dir1⟩) +
         g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩) +
         g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩) +
         g1NormSq (extendBoxVec X ⟨p.site, p.dir2⟩)) := by
  let Y1 := plaqPT1 U X p
  let Y2 := plaqPT2 U X p
  let Y3 := plaqPT3 U X p
  let Y4 := plaqPT4 U X p
  let Up := plaquetteHolonomy (extendBoxConfig U) p
  have hY1 := plaqPT1_isInsuN U hX p
  have hY2 := plaqPT2_isInsuN U hX p
  have hY3 := plaqPT3_isInsuN U hX p
  have hY4 := plaqPT4_isInsuN U hX p
  let n1 := Real.sqrt (g1NormSq Y1)
  let n2 := Real.sqrt (g1NormSq Y2)
  let n3 := Real.sqrt (g1NormSq Y3)
  let n4 := Real.sqrt (g1NormSq Y4)
  have htr :
      (Matrix.trace (plaqHessKernel U X p * Up.1)).re =
      (Matrix.trace (Y1 * Y1 * Up.1)).re + (Matrix.trace (Y2 * Y2 * Up.1)).re +
      (Matrix.trace (Y3 * Y3 * Up.1)).re + (Matrix.trace (Y4 * Y4 * Up.1)).re +
      2 * ((Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re +
           (Matrix.trace (Y1 * Y4 * Up.1)).re + (Matrix.trace (Y2 * Y3 * Up.1)).re +
           (Matrix.trace (Y2 * Y4 * Up.1)).re + (Matrix.trace (Y3 * Y4 * Up.1)).re) := by
    unfold plaqHessKernel
    simp only [Y1, Y2, Y3, Y4, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, smul_eq_mul]
    have h2re : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z => by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, Complex.re_ofReal_mul]
    rw [h2re]
    simp only [Complex.add_re]
  have h11 := abs_re_trace_mul_mul_sun_le hY1 hY1 Up
  have h22 := abs_re_trace_mul_mul_sun_le hY2 hY2 Up
  have h33 := abs_re_trace_mul_mul_sun_le hY3 hY3 Up
  have h44 := abs_re_trace_mul_mul_sun_le hY4 hY4 Up
  have h12 := abs_re_trace_mul_mul_sun_le hY1 hY2 Up
  have h13 := abs_re_trace_mul_mul_sun_le hY1 hY3 Up
  have h14 := abs_re_trace_mul_mul_sun_le hY1 hY4 Up
  have h23 := abs_re_trace_mul_mul_sun_le hY2 hY3 Up
  have h24 := abs_re_trace_mul_mul_sun_le hY2 hY4 Up
  have h34 := abs_re_trace_mul_mul_sun_le hY3 hY4 Up
  have habs_tr :
      |(Matrix.trace (plaqHessKernel U X p * Up.1)).re| ≤
        (1 / 2 : ℝ) * (n1 + n2 + n3 + n4) ^ 2 := by
    rw [htr]
    have htri :
        |(Matrix.trace (Y1 * Y1 * Up.1)).re + (Matrix.trace (Y2 * Y2 * Up.1)).re +
          (Matrix.trace (Y3 * Y3 * Up.1)).re + (Matrix.trace (Y4 * Y4 * Up.1)).re +
          2 * ((Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re +
               (Matrix.trace (Y1 * Y4 * Up.1)).re + (Matrix.trace (Y2 * Y3 * Up.1)).re +
               (Matrix.trace (Y2 * Y4 * Up.1)).re + (Matrix.trace (Y3 * Y4 * Up.1)).re)| ≤
        |(Matrix.trace (Y1 * Y1 * Up.1)).re| + |(Matrix.trace (Y2 * Y2 * Up.1)).re| +
          |(Matrix.trace (Y3 * Y3 * Up.1)).re| + |(Matrix.trace (Y4 * Y4 * Up.1)).re| +
          2 * (|(Matrix.trace (Y1 * Y2 * Up.1)).re| + |(Matrix.trace (Y1 * Y3 * Up.1)).re| +
               |(Matrix.trace (Y1 * Y4 * Up.1)).re| + |(Matrix.trace (Y2 * Y3 * Up.1)).re| +
               |(Matrix.trace (Y2 * Y4 * Up.1)).re| + |(Matrix.trace (Y3 * Y4 * Up.1)).re|) := by
      have ht1 := abs_add_le
        ((Matrix.trace (Y1 * Y1 * Up.1)).re + (Matrix.trace (Y2 * Y2 * Up.1)).re +
          (Matrix.trace (Y3 * Y3 * Up.1)).re + (Matrix.trace (Y4 * Y4 * Up.1)).re)
        (2 * ((Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re +
              (Matrix.trace (Y1 * Y4 * Up.1)).re + (Matrix.trace (Y2 * Y3 * Up.1)).re +
              (Matrix.trace (Y2 * Y4 * Up.1)).re + (Matrix.trace (Y3 * Y4 * Up.1)).re))
      have ht2 : |(Matrix.trace (Y1 * Y1 * Up.1)).re + (Matrix.trace (Y2 * Y2 * Up.1)).re +
          (Matrix.trace (Y3 * Y3 * Up.1)).re + (Matrix.trace (Y4 * Y4 * Up.1)).re| ≤
          |(Matrix.trace (Y1 * Y1 * Up.1)).re| + |(Matrix.trace (Y2 * Y2 * Up.1)).re| +
          |(Matrix.trace (Y3 * Y3 * Up.1)).re| + |(Matrix.trace (Y4 * Y4 * Up.1)).re| := by
        linarith [abs_add_le ((Matrix.trace (Y1 * Y1 * Up.1)).re + (Matrix.trace (Y2 * Y2 * Up.1)).re +
            (Matrix.trace (Y3 * Y3 * Up.1)).re) (Matrix.trace (Y4 * Y4 * Up.1)).re,
          abs_add_le ((Matrix.trace (Y1 * Y1 * Up.1)).re + (Matrix.trace (Y2 * Y2 * Up.1)).re)
            (Matrix.trace (Y3 * Y3 * Up.1)).re,
          abs_add_le (Matrix.trace (Y1 * Y1 * Up.1)).re (Matrix.trace (Y2 * Y2 * Up.1)).re]
      have ht3 : |2 * ((Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re +
              (Matrix.trace (Y1 * Y4 * Up.1)).re + (Matrix.trace (Y2 * Y3 * Up.1)).re +
              (Matrix.trace (Y2 * Y4 * Up.1)).re + (Matrix.trace (Y3 * Y4 * Up.1)).re)| ≤
          2 * (|(Matrix.trace (Y1 * Y2 * Up.1)).re| + |(Matrix.trace (Y1 * Y3 * Up.1)).re| +
               |(Matrix.trace (Y1 * Y4 * Up.1)).re| + |(Matrix.trace (Y2 * Y3 * Up.1)).re| +
               |(Matrix.trace (Y2 * Y4 * Up.1)).re| + |(Matrix.trace (Y3 * Y4 * Up.1)).re|) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h6 : |(Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re +
              (Matrix.trace (Y1 * Y4 * Up.1)).re + (Matrix.trace (Y2 * Y3 * Up.1)).re +
              (Matrix.trace (Y2 * Y4 * Up.1)).re + (Matrix.trace (Y3 * Y4 * Up.1)).re| ≤
            |(Matrix.trace (Y1 * Y2 * Up.1)).re| + |(Matrix.trace (Y1 * Y3 * Up.1)).re| +
              |(Matrix.trace (Y1 * Y4 * Up.1)).re| + |(Matrix.trace (Y2 * Y3 * Up.1)).re| +
              |(Matrix.trace (Y2 * Y4 * Up.1)).re| + |(Matrix.trace (Y3 * Y4 * Up.1)).re| := by
          linarith [abs_add_le ((Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re +
                (Matrix.trace (Y1 * Y4 * Up.1)).re + (Matrix.trace (Y2 * Y3 * Up.1)).re +
                (Matrix.trace (Y2 * Y4 * Up.1)).re) (Matrix.trace (Y3 * Y4 * Up.1)).re,
            abs_add_le ((Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re +
                (Matrix.trace (Y1 * Y4 * Up.1)).re + (Matrix.trace (Y2 * Y3 * Up.1)).re)
                (Matrix.trace (Y2 * Y4 * Up.1)).re,
            abs_add_le ((Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re +
                (Matrix.trace (Y1 * Y4 * Up.1)).re) (Matrix.trace (Y2 * Y3 * Up.1)).re,
            abs_add_le ((Matrix.trace (Y1 * Y2 * Up.1)).re + (Matrix.trace (Y1 * Y3 * Up.1)).re)
                (Matrix.trace (Y1 * Y4 * Up.1)).re,
            abs_add_le (Matrix.trace (Y1 * Y2 * Up.1)).re (Matrix.trace (Y1 * Y3 * Up.1)).re]
        linarith
      linarith
    have hpoly :
        (1 / 2 : ℝ) * n1 * n1 + (1 / 2 : ℝ) * n2 * n2 + (1 / 2 : ℝ) * n3 * n3 + (1 / 2 : ℝ) * n4 * n4 +
        2 * ((1 / 2 : ℝ) * n1 * n2 + (1 / 2 : ℝ) * n1 * n3 + (1 / 2 : ℝ) * n1 * n4 +
             (1 / 2 : ℝ) * n2 * n3 + (1 / 2 : ℝ) * n2 * n4 + (1 / 2 : ℝ) * n3 * n4) =
        (1 / 2 : ℝ) * (n1 + n2 + n3 + n4) ^ 2 := by ring
    linarith
  have hcs4 : (n1 + n2 + n3 + n4) ^ 2 ≤ 4 * (n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2) := by
    nlinarith [sq_nonneg (n1 - n2), sq_nonneg (n1 - n3), sq_nonneg (n1 - n4),
      sq_nonneg (n2 - n3), sq_nonneg (n2 - n4), sq_nonneg (n3 - n4)]
  have hsq1 : n1 ^ 2 = g1NormSq (extendBoxVec X ⟨p.site, p.dir1⟩) := by
    rw [Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY1), g1NormSq_plaqPT1 U hX p]
  have hsq2 : n2 ^ 2 = g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩) := by
    rw [Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY2), g1NormSq_plaqPT2 U hX p]
  have hsq3 : n3 ^ 2 = g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩) := by
    rw [Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY3), g1NormSq_plaqPT3 U hX p]
  have hsq4 : n4 ^ 2 = g1NormSq (extendBoxVec X ⟨p.site, p.dir2⟩) := by
    rw [Real.sq_sqrt (g1NormSq_nonneg_of_isInsuN hY4), g1NormSq_plaqPT4 U hX p]
  have htr_le : |(Matrix.trace (plaqHessKernel U X p * Up.1)).re| ≤
      2 * (g1NormSq (extendBoxVec X ⟨p.site, p.dir1⟩) +
           g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩) +
           g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩) +
           g1NormSq (extendBoxVec X ⟨p.site, p.dir2⟩)) := by
    rw [← hsq1, ← hsq2, ← hsq3, ← hsq4]
    linarith
  have hN_nn : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
  rw [abs_mul, abs_neg, abs_of_nonneg hN_nn]
  have hmul := mul_le_mul_of_nonneg_left htr_le hN_nn
  calc ((1 : ℝ) / (N : ℝ)) * |(Matrix.trace (plaqHessKernel U X p * Up.1)).re|
      ≤ ((1 : ℝ) / (N : ℝ)) *
          (2 * (g1NormSq (extendBoxVec X ⟨p.site, p.dir1⟩) +
                g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩) +
                g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩) +
                g1NormSq (extendBoxVec X ⟨p.site, p.dir2⟩))) := hmul
    _ = _ := by ring

/-- Exact link-incidence sum for a plaquette `p ∈ Λ.boxPlaquettes`:
    the sum of `g₁(X_l)` over `l : Λ.boxLinks` touching `p` equals the sum over the 4 boundary links. -/
lemma sum_touching_g1NormSq {N : ℕ} (Λ : SymmetricBox)
    (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette) (hp : p ∈ Λ.boxPlaquettes) :
    g1NormSq (extendBoxVec X ⟨p.site, p.dir1⟩) +
      g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir1, p.dir2⟩) +
      g1NormSq (extendBoxVec X ⟨shiftSite p.site p.dir2, p.dir1⟩) +
      g1NormSq (extendBoxVec X ⟨p.site, p.dir2⟩) =
    ∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (X l) else 0 := by
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hp
  have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct p
  let k1 : Λ.boxLinks := ⟨⟨p.site, p.dir1⟩, hl1⟩
  let k2 : Λ.boxLinks := ⟨⟨shiftSite p.site p.dir1, p.dir2⟩, hl2⟩
  let k3 : Λ.boxLinks := ⟨⟨shiftSite p.site p.dir2, p.dir1⟩, hl3⟩
  let k4 : Λ.boxLinks := ⟨⟨p.site, p.dir2⟩, hl4⟩
  have hk12 : k1 ≠ k2 := fun h => h12 (congrArg Subtype.val h)
  have hk13 : k1 ≠ k3 := fun h => h13 (congrArg Subtype.val h)
  have hk14 : k1 ≠ k4 := fun h => h14 (congrArg Subtype.val h)
  have hk23 : k2 ≠ k3 := fun h => h23 (congrArg Subtype.val h)
  have hk24 : k2 ≠ k4 := fun h => h24 (congrArg Subtype.val h)
  have hk34 : k3 ≠ k4 := fun h => h34 (congrArg Subtype.val h)
  have hfilt : (Finset.univ.filter fun l : Λ.boxLinks => plaquetteTouchesLink p l.1) =
      {k1, k2, k3, k4} := by
    ext l
    rw [Finset.mem_filter]
    simp [plaquetteTouchesLink, Subtype.ext_iff, k1, k2, k3, k4]
  rw [← Finset.sum_filter, hfilt]
  rw [Finset.sum_insert (by simp [hk12, hk13, hk14]),
    Finset.sum_insert (by simp [hk23, hk24]),
    Finset.sum_insert (by simp [hk34]),
    Finset.sum_singleton]
  simp only [extendBoxVec, hl1, hl2, hl3, hl4, ↓reduceDIte, k1, k2, k3, k4]
  ring

/-- **Sharp Global 4D Wilson Hessian Bound** (uniform in box volume `Λ : SymmetricBox`):
    `|Hess S_W(β, Λ; U)[X, X]| ≤ (12 β / N) ∑_{l ∈ E_Λ} g₁(X_l)`. -/
theorem abs_wilsonActionHessian_le {N : ℕ} (Λ : SymmetricBox) (β : ℝ) (hβ : 0 ≤ β)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) :
    |wilsonActionHessian β Λ U X| ≤
      (12 * β / (N : ℝ)) * ∑ l : Λ.boxLinks, g1NormSq (X l) := by
  rw [wilsonActionHessian_eq_sum_plaq, abs_mul, abs_of_nonneg hβ]
  have hsum_abs :
      |∑ p ∈ Λ.boxPlaquettes,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (plaqHessKernel U X p *
            (plaquetteHolonomy (extendBoxConfig U) p).1)).re)| ≤
      ∑ p ∈ Λ.boxPlaquettes,
        (2 / (N : ℝ)) *
          (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (X l) else 0) := by
    calc |∑ p ∈ Λ.boxPlaquettes,
            (-((1 : ℝ) / (N : ℝ)) *
              (Matrix.trace (plaqHessKernel U X p *
                (plaquetteHolonomy (extendBoxConfig U) p).1)).re)|
        ≤ ∑ p ∈ Λ.boxPlaquettes,
            |-((1 : ℝ) / (N : ℝ)) *
              (Matrix.trace (plaqHessKernel U X p *
                (plaquetteHolonomy (extendBoxConfig U) p).1)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Λ.boxPlaquettes,
            (2 / (N : ℝ)) *
              (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (X l) else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [← sum_touching_g1NormSq Λ X p hp]
          exact abs_single_plaquette_hessian_le Λ U X hX p
  have hswap :
      ∑ p ∈ Λ.boxPlaquettes,
        (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (X l) else 0) ≤
      6 * ∑ l : Λ.boxLinks, g1NormSq (X l) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hcount :
        (∑ p ∈ Λ.boxPlaquettes, if plaquetteTouchesLink p l.1 then g1NormSq (X l) else 0) =
        ((touchingPlaquettes Λ l.1).card : ℝ) * g1NormSq (X l) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hcount]
    have hcard : ((touchingPlaquettes Λ l.1).card : ℝ) ≤ 6 := by
      exact_mod_cast card_touchingPlaquettes_le_six Λ l.1
    exact mul_le_mul_of_nonneg_right hcard (g1NormSq_nonneg_of_isInsuN (hX l))
  have h2N_nn : (0 : ℝ) ≤ 2 / (N : ℝ) := by positivity
  calc β * |∑ p ∈ Λ.boxPlaquettes,
          (-((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (plaqHessKernel U X p *
              (plaquetteHolonomy (extendBoxConfig U) p).1)).re)|
      ≤ β * ((2 / (N : ℝ)) * (6 * ∑ l : Λ.boxLinks, g1NormSq (X l))) := by
        refine mul_le_mul_of_nonneg_left ?_ hβ
        calc _ ≤ ∑ p ∈ Λ.boxPlaquettes,
                (2 / (N : ℝ)) *
                  (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (X l) else 0) :=
              hsum_abs
          _ = (2 / (N : ℝ)) * ∑ p ∈ Λ.boxPlaquettes,
                (∑ l : Λ.boxLinks, if plaquetteTouchesLink p l.1 then g1NormSq (X l) else 0) := by
              rw [Finset.mul_sum]
          _ ≤ (2 / (N : ℝ)) * (6 * ∑ l : Λ.boxLinks, g1NormSq (X l)) :=
              mul_le_mul_of_nonneg_left hswap h2N_nn
    _ = (12 * β / (N : ℝ)) * ∑ l : Λ.boxLinks, g1NormSq (X l) := by ring

/-! ## 3. Multi-Link Ambient Differential Calculus & Product Bochner `Γ₂` -/

/-- Ambient Euclidean matrix space `ι → M_N(ℂ)` (parameterized by abstract finite index `ι`). -/
abbrev BoxMatSpace (ι : Type*) (N : ℕ) := ι → (Fin N → Fin N → ℂ)

/-- Continuous `ℝ`-linear embedding of a single matrix into coordinate `l` of `BoxMatSpace ι N`. -/
def singleLinkEmbedCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (l : ι) :
    (Fin N → Fin N → ℂ) →L[ℝ] BoxMatSpace ι N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W k => if k = l then W else 0
      map_add' := fun W₁ W₂ => by
        funext k; by_cases hk : k = l <;> simp [hk]
      map_smul' := fun c W => by
        funext k; by_cases hk : k = l <;> simp [hk] }

@[simp] lemma singleLinkEmbedCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (W : Fin N → Fin N → ℂ) (k : ι) :
    singleLinkEmbedCLM l W k = if k = l then W else 0 := rfl

/-- Single-link slice embedding `W ↦ Function.update V l W`. -/
def embedLink {ι : Type*} [DecidableEq ι] {N : ℕ} (V : BoxMatSpace ι N) (l : ι)
    (W : Fin N → Fin N → ℂ) : BoxMatSpace ι N :=
  Function.update V l W

lemma embedLink_eq_affine {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : BoxMatSpace ι N) (l : ι) :
    embedLink V l = fun W => Function.update V l 0 + singleLinkEmbedCLM l W := by
  funext W k
  by_cases hk : k = l
  · subst hk; simp [embedLink]
  · simp [embedLink, hk]

lemma contDiff_embedLink {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : BoxMatSpace ι N) (l : ι) (n : WithTop ℕ∞) :
    ContDiff ℝ n (embedLink V l) := by
  rw [embedLink_eq_affine]
  exact contDiff_const.add (singleLinkEmbedCLM l).contDiff

lemma hasFDerivAt_embedLink {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : BoxMatSpace ι N) (l : ι) (W : Fin N → Fin N → ℂ) :
    HasFDerivAt (embedLink V l) (singleLinkEmbedCLM l) W := by
  rw [embedLink_eq_affine]
  simpa using (hasFDerivAt_const (Function.update V l 0) W).add (singleLinkEmbedCLM l).hasFDerivAt

/-- Continuous `ℝ`-linear map acting by `X * ·` on coordinate `l` and `0` on all other coordinates. -/
def singleLinkLeftMulCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) :
    BoxMatSpace ι N →L[ℝ] BoxMatSpace ι N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V k => if k = l then leftMulCLM X (V l) else 0
      map_add' := fun V W => by
        funext k; by_cases hk : k = l <;> simp [hk, map_add]
      map_smul' := fun c V => by
        funext k; by_cases hk : k = l <;> simp [hk, map_smul] }

@[simp] lemma singleLinkLeftMulCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) (V : BoxMatSpace ι N) (k : ι) :
    singleLinkLeftMulCLM l X V k = if k = l then leftMulCLM X (V l) else 0 := rfl

lemma singleLinkEmbedCLM_leftMul {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (V : BoxMatSpace ι N) (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) (W : Fin N → Fin N → ℂ) :
    singleLinkEmbedCLM l (leftMulCLM X W) = singleLinkLeftMulCLM l X (embedLink V l W) := by
  funext k
  by_cases hk : k = l
  · subst hk; simp [embedLink]
  · simp [hk]

lemma singleLinkLeftMulCLM_comp_same {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X Y : Matrix (Fin N) (Fin N) ℂ) (V : BoxMatSpace ι N) :
    singleLinkLeftMulCLM l Y (singleLinkLeftMulCLM l X V) =
      singleLinkLeftMulCLM l (Y * X) V := by
  funext k
  by_cases hk : k = l
  · subst hk; simp [leftMulCLM_comp_apply]
  · simp [hk]

lemma singleLinkLeftMulCLM_comp_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {l k : ι} (hlk : l ≠ k) (X Y : Matrix (Fin N) (Fin N) ℂ) (V : BoxMatSpace ι N) :
    singleLinkLeftMulCLM k Y (singleLinkLeftMulCLM l X V) = 0 := by
  funext m
  by_cases hm : m = k
  · subst hm; simp [hlk.symm]
  · simp [hm]

lemma singleLinkLeftMulCLM_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X Y : Matrix (Fin N) (Fin N) ℂ) (V : BoxMatSpace ι N) :
    singleLinkLeftMulCLM l (X - Y) V =
      singleLinkLeftMulCLM l X V - singleLinkLeftMulCLM l Y V := by
  funext k
  by_cases hk : k = l
  · subst hk; simp [leftMulCLM_sub_apply]
  · simp [hk]

lemma singleLinkLeftMulCLM_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (r : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) (V : BoxMatSpace ι N) :
    singleLinkLeftMulCLM l (r • X) V = r • singleLinkLeftMulCLM l X V := by
  funext k
  by_cases hk : k = l
  · subst hk; simp [leftMulCLM_smul_apply]
  · simp [hk]

lemma singleLinkLeftMulCLM_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (s : Finset κ) (X : κ → Matrix (Fin N) (Fin N) ℂ) (V : BoxMatSpace ι N) :
    singleLinkLeftMulCLM l (∑ i ∈ s, X i) V = ∑ i ∈ s, singleLinkLeftMulCLM l (X i) V := by
  funext k
  by_cases hk : k = l
  · subst hk
    simp only [singleLinkLeftMulCLM_apply, ↓reduceIte, Finset.sum_apply, leftMulCLM_sum_apply]
  · simp [hk]

/-- Ambient left-invariant directional derivative at link `l` along matrix `X`. -/
def boxLeftDerivMatAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ)
    (F : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) : ℝ :=
  fderiv ℝ F V (singleLinkLeftMulCLM l X V)

/-- Ambient left-invariant Gell-Mann derivative at link `l` along generator `a`. -/
def boxLeftDerivAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (a : GellMannIndex N)
    (F : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) : ℝ :=
  boxLeftDerivMatAmb l (gellMann N a) F V

/-- Ambient bilinear carré du champ on `BoxMatSpace ι N`. -/
def boxGammaBilinAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F G : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) : ℝ :=
  ∑ l : ι, ∑ a : GellMannIndex N, boxLeftDerivAmb l a F V * boxLeftDerivAmb l a G V

/-- Ambient carré du champ `Γ(F, F)` on `BoxMatSpace ι N`. -/
def boxGammaAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) : ℝ :=
  boxGammaBilinAmb F F V

/-- Ambient single-link Casimir Laplacian `Δ_l F = ∑_a D_{l,a}² F`. -/
def boxSingleLinkLapAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (F : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) : ℝ :=
  ∑ a : GellMannIndex N, boxLeftDerivAmb l a (boxLeftDerivAmb l a F) V

/-- Ambient product Casimir Laplacian `Δ F = ∑_l ∑_a D_{l,a}² F`. -/
def boxLaplacianAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) : ℝ :=
  ∑ l : ι, boxSingleLinkLapAmb l F V

/-- Ambient product iterated carré du champ `Γ₂(F, F) = (1/2) Δ(Γ(F)) - Γ(F, Δ F)`. -/
def boxGamma2Amb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) : ℝ :=
  (1 / 2 : ℝ) * boxLaplacianAmb (boxGammaAmb F) V -
    boxGammaBilinAmb F (boxLaplacianAmb F) V

/-- Ambient Langevin operator `L_S F = Δ F - Γ(S, F)`. -/
def langevinAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (S F : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) : ℝ :=
  boxLaplacianAmb F V - boxGammaBilinAmb S F V

/-- Ambient Bakry–Émery `Γ₂^S(F) = (1/2) L_S(Γ(F)) - Γ(F, L_S F)`. -/
def gamma2DriftAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (S F : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) : ℝ :=
  (1 / 2 : ℝ) * langevinAmb S (boxGammaAmb F) V -
    boxGammaBilinAmb F (langevinAmb S F) V

/-! ### Ambient Smoothness, Linearity, Product, and Slicing Rules -/

lemma contDiff_boxLeftDerivMatAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {m n : WithTop ℕ∞} (l : ι) (X : Matrix (Fin N) (Fin N) ℂ)
    {F : BoxMatSpace ι N → ℝ} (hF : ContDiff ℝ n F) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (boxLeftDerivMatAmb l X F) :=
  (hF.fderiv_right hmn).clm_apply (singleLinkLeftMulCLM l X).contDiff

lemma contDiff_boxLeftDerivAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {m n : WithTop ℕ∞} (l : ι) (a : GellMannIndex N)
    {F : BoxMatSpace ι N → ℝ} (hF : ContDiff ℝ n F) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (boxLeftDerivAmb l a F) :=
  contDiff_boxLeftDerivMatAmb l (gellMann N a) hF hmn

lemma contDiff_boxGammaBilinAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {m n : WithTop ℕ∞} {F G : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (boxGammaBilinAmb F G) := by
  unfold boxGammaBilinAmb
  refine ContDiff.sum fun l _ => ContDiff.sum fun a _ => ?_
  exact (contDiff_boxLeftDerivAmb l a hF hmn).mul (contDiff_boxLeftDerivAmb l a hG hmn)

lemma contDiff_boxGammaAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {m n : WithTop ℕ∞} {F : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ n F) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (boxGammaAmb F) :=
  contDiff_boxGammaBilinAmb hF hF hmn

lemma contDiff_boxSingleLinkLapAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {m n : WithTop ℕ∞} (l : ι) {F : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ n F) (hmn : m + 2 ≤ n) :
    ContDiff ℝ m (boxSingleLinkLapAmb l F) := by
  unfold boxSingleLinkLapAmb
  refine ContDiff.sum fun a _ => ?_
  have h1 : ContDiff ℝ (m + 1) (boxLeftDerivAmb l a F) := by
    refine contDiff_boxLeftDerivAmb l a hF ?_
    have hassoc : m + 1 + 1 = m + 2 := by rw [add_assoc]; rfl
    rw [hassoc]; exact hmn
  exact contDiff_boxLeftDerivAmb l a h1 le_rfl

lemma contDiff_boxLaplacianAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {m n : WithTop ℕ∞} {F : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ n F) (hmn : m + 2 ≤ n) :
    ContDiff ℝ m (boxLaplacianAmb F) :=
  ContDiff.sum fun l _ => contDiff_boxSingleLinkLapAmb l hF hmn

lemma contDiff_langevinAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {m n : WithTop ℕ∞} {S F : BoxMatSpace ι N → ℝ}
    (hS : ContDiff ℝ n S) (hF : ContDiff ℝ n F) (hmn : m + 2 ≤ n) :
    ContDiff ℝ m (langevinAmb S F) := by
  have hmn1 : m + 1 ≤ n := le_trans (add_le_add_right (by norm_num) m) hmn
  exact (contDiff_boxLaplacianAmb hF hmn).sub (contDiff_boxGammaBilinAmb hS hF hmn1)

lemma boxLeftDerivMatAmb_add {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) {F G : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (V : BoxMatSpace ι N) :
    boxLeftDerivMatAmb l X (fun W => F W + G W) V =
      boxLeftDerivMatAmb l X F V + boxLeftDerivMatAmb l X G V := by
  unfold boxLeftDerivMatAmb
  have hd := ((hF.differentiable one_ne_zero V).hasFDerivAt.add
    (hG.differentiable one_ne_zero V).hasFDerivAt).fderiv
  change fderiv ℝ (F + G) V (singleLinkLeftMulCLM l X V) = _
  rw [hd]; rfl

lemma boxLeftDerivMatAmb_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) {F G : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (V : BoxMatSpace ι N) :
    boxLeftDerivMatAmb l X (fun W => F W - G W) V =
      boxLeftDerivMatAmb l X F V - boxLeftDerivMatAmb l X G V := by
  unfold boxLeftDerivMatAmb
  have hd := ((hF.differentiable one_ne_zero V).hasFDerivAt.sub
    (hG.differentiable one_ne_zero V).hasFDerivAt).fderiv
  change fderiv ℝ (F - G) V (singleLinkLeftMulCLM l X V) = _
  rw [hd]; rfl

lemma boxLeftDerivMatAmb_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) (c : ℝ) {F : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 1 F) (V : BoxMatSpace ι N) :
    boxLeftDerivMatAmb l X (fun W => c * F W) V = c * boxLeftDerivMatAmb l X F V := by
  unfold boxLeftDerivMatAmb
  have hd := ((hF.differentiable one_ne_zero V).hasFDerivAt.const_mul c).fderiv
  rw [hd]; rfl

lemma boxLeftDerivMatAmb_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (s : Finset κ) (l : ι) (X : Matrix (Fin N) (Fin N) ℂ)
    (F : κ → BoxMatSpace ι N → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i))
    (V : BoxMatSpace ι N) :
    boxLeftDerivMatAmb l X (fun W => ∑ i ∈ s, F i W) V =
      ∑ i ∈ s, boxLeftDerivMatAmb l X (F i) V := by
  unfold boxLeftDerivMatAmb
  have hdiff : HasFDerivAt (∑ i ∈ s, F i) (∑ i ∈ s, fderiv ℝ (F i) V) V :=
    HasFDerivAt.sum fun i hi => ((hF i hi).differentiable one_ne_zero V).hasFDerivAt
  have hfun : (fun W => ∑ i ∈ s, F i W) = ∑ i ∈ s, F i := funext fun W => by simp [Finset.sum_apply]
  rw [hfun, hdiff.fderiv, sum_apply]

lemma boxLeftDerivMatAmb_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) {F G : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (V : BoxMatSpace ι N) :
    boxLeftDerivMatAmb l X (fun W => F W * G W) V =
      boxLeftDerivMatAmb l X F V * G V + F V * boxLeftDerivMatAmb l X G V := by
  unfold boxLeftDerivMatAmb
  have hd := ((hF.differentiable one_ne_zero V).hasFDerivAt.mul
    (hG.differentiable one_ne_zero V).hasFDerivAt).fderiv
  change fderiv ℝ (F * G) V (singleLinkLeftMulCLM l X V) = _
  rw [hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma boxLeftDerivMatAmb_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) {G : BoxMatSpace ι N → ℝ}
    (hG : ContDiff ℝ 1 G) (V : BoxMatSpace ι N) :
    boxLeftDerivMatAmb l X (fun W => (G W) ^ 2) V =
      2 * G V * boxLeftDerivMatAmb l X G V := by
  have heq : (fun W => (G W) ^ 2) = fun W => G W * G W := funext fun W => sq (G W)
  rw [heq, boxLeftDerivMatAmb_mul l X hG hG V]; ring

lemma boxLeftDerivMatAmb_sq_twice {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) {G : BoxMatSpace ι N → ℝ}
    (hG : ContDiff ℝ 2 G) (V : BoxMatSpace ι N) :
    boxLeftDerivMatAmb l X (boxLeftDerivMatAmb l X (fun W => (G W) ^ 2)) V =
      2 * (boxLeftDerivMatAmb l X G V) ^ 2 +
        2 * G V * boxLeftDerivMatAmb l X (boxLeftDerivMatAmb l X G) V := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hDG1 : ContDiff ℝ 1 (boxLeftDerivMatAmb l X G) := contDiff_boxLeftDerivMatAmb l X hG (by norm_num)
  have heq : boxLeftDerivMatAmb l X (fun W => (G W) ^ 2) =
      fun W => 2 * (G W * boxLeftDerivMatAmb l X G W) := by
    funext W; rw [boxLeftDerivMatAmb_sq l X hG1 W]; ring
  rw [heq, boxLeftDerivMatAmb_const_mul l X 2 (hG1.mul hDG1) V,
    boxLeftDerivMatAmb_mul l X hG1 hDG1 V]
  ring

lemma boxLeftDerivMatAmb_smul_mat {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (r : ℝ) (X : Matrix (Fin N) (Fin N) ℂ)
    (F : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) :
    boxLeftDerivMatAmb l (r • X) F V = r * boxLeftDerivMatAmb l X F V := by
  unfold boxLeftDerivMatAmb
  rw [singleLinkLeftMulCLM_smul, map_smul, smul_eq_mul]

lemma boxLeftDerivMatAmb_sum_mat {ι κ : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (s : Finset κ) (X : κ → Matrix (Fin N) (Fin N) ℂ)
    (F : BoxMatSpace ι N → ℝ) (V : BoxMatSpace ι N) :
    boxLeftDerivMatAmb l (∑ i ∈ s, X i) F V =
      ∑ i ∈ s, boxLeftDerivMatAmb l (X i) F V := by
  unfold boxLeftDerivMatAmb
  rw [singleLinkLeftMulCLM_sum, map_sum]

/-- Slicing identity: `leftDerivMat X (F ∘ embedLink V l) W = boxLeftDerivMatAmb l X F (embedLink V l W)`. -/
lemma leftDerivMat_comp_embedLink {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (X : Matrix (Fin N) (Fin N) ℂ) {F : BoxMatSpace ι N → ℝ} (hF : ContDiff ℝ 1 F)
    (V : BoxMatSpace ι N) (W : Fin N → Fin N → ℂ) :
    leftDerivMat X (fun Z => F (embedLink V l Z)) W =
      boxLeftDerivMatAmb l X F (embedLink V l W) := by
  unfold leftDerivMat boxLeftDerivMatAmb
  have hcomp : HasFDerivAt (fun Z => F (embedLink V l Z))
      ((fderiv ℝ F (embedLink V l W)).comp (singleLinkEmbedCLM l)) W :=
    (hF.differentiable one_ne_zero (embedLink V l W)).hasFDerivAt.comp W
      (hasFDerivAt_embedLink V l W)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, singleLinkEmbedCLM_leftMul]

lemma leftDerivSUN_comp_embedLink {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (a : GellMannIndex N) {F : BoxMatSpace ι N → ℝ} (hF : ContDiff ℝ 1 F)
    (V : BoxMatSpace ι N) :
    leftDerivSUN N a (fun Z => F (embedLink V l Z)) =
      fun Z => boxLeftDerivAmb l a F (embedLink V l Z) :=
  funext fun Z => leftDerivMat_comp_embedLink l (gellMann N a) hF V Z

lemma laplacianAmbient_comp_embedLink {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) {F : BoxMatSpace ι N → ℝ} (hF : ContDiff ℝ 2 F)
    (V : BoxMatSpace ι N) :
    laplacianAmbient N (fun Z => F (embedLink V l Z)) =
      fun Z => boxSingleLinkLapAmb l F (embedLink V l Z) := by
  funext Z
  unfold laplacianAmbient boxSingleLinkLapAmb
  refine Finset.sum_congr rfl fun a _ => ?_
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hDa1 : ContDiff ℝ 1 (boxLeftDerivAmb l a F) := contDiff_boxLeftDerivAmb l a hF (by norm_num)
  rw [leftDerivSUN_comp_embedLink l a hF1 V]
  exact leftDerivMat_comp_embedLink l (gellMann N a) hDa1 V Z

/-- Second-order expansion on `BoxMatSpace ι N`. -/
lemma boxLeftDerivMatAmb_comp {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l k : ι) (X Y : Matrix (Fin N) (Fin N) ℂ) {F : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 2 F) (V : BoxMatSpace ι N) :
    boxLeftDerivMatAmb l X (boxLeftDerivMatAmb k Y F) V =
      fderiv ℝ (fderiv ℝ F) V (singleLinkLeftMulCLM l X V) (singleLinkLeftMulCLM k Y V) +
        fderiv ℝ F V (singleLinkLeftMulCLM k Y (singleLinkLeftMulCLM l X V)) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hderiv : HasFDerivAt (boxLeftDerivMatAmb k Y F)
      ((fderiv ℝ F V).comp (singleLinkLeftMulCLM k Y) +
        (fderiv ℝ (fderiv ℝ F) V).flip (singleLinkLeftMulCLM k Y V)) V :=
    (hf1.differentiable one_ne_zero V).hasFDerivAt.clm_apply (singleLinkLeftMulCLM k Y).hasFDerivAt
  change fderiv ℝ (boxLeftDerivMatAmb k Y F) V (singleLinkLeftMulCLM l X V) = _
  rw [hderiv.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

/-- Derivatives on distinct links commute by Schwarz symmetry. -/
theorem boxLeftDerivAmb_comm_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {l k : ι} (hlk : l ≠ k) (a b : GellMannIndex N)
    {F : BoxMatSpace ι N → ℝ} (hF : ContDiff ℝ 2 F) (V : BoxMatSpace ι N) :
    boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V =
      boxLeftDerivAmb k b (boxLeftDerivAmb l a F) V := by
  unfold boxLeftDerivAmb
  rw [boxLeftDerivMatAmb_comp l k _ _ hF V, boxLeftDerivMatAmb_comp k l _ _ hF V,
    singleLinkLeftMulCLM_comp_ne hlk, singleLinkLeftMulCLM_comp_ne hlk.symm, map_zero, add_zero,
    add_zero]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- Same-link Gell-Mann commutator `[D_{l,a}, D_{l,b}] F = -∑_c f_{abc} D_{l,c} F`. -/
theorem boxLeftDerivAmb_comm_same {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (l : ι) (a b : GellMannIndex N) {F : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 2 F) (V : BoxMatSpace ι N) :
    boxLeftDerivAmb l a (boxLeftDerivAmb l b F) V -
      boxLeftDerivAmb l b (boxLeftDerivAmb l a F) V =
    -∑ c : GellMannIndex N, structureConst N a b c * boxLeftDerivAmb l c F V := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hslice2 : ContDiff ℝ 2 (fun Z => F (embedLink V l Z)) :=
    hF.comp (contDiff_embedLink V l 2)
  have hcomm := leftDerivSUN_comm a b hslice2 (V l)
  have h1 : leftDerivSUN N a (leftDerivSUN N b (fun Z => F (embedLink V l Z))) (V l) =
      boxLeftDerivAmb l a (boxLeftDerivAmb l b F) V := by
    rw [leftDerivSUN_comp_embedLink l b hF1 V]
    have hDb1 : ContDiff ℝ 1 (boxLeftDerivAmb l b F) := contDiff_boxLeftDerivAmb l b hF (by norm_num)
    simpa [embedLink, leftDerivSUN, boxLeftDerivAmb] using
      leftDerivMat_comp_embedLink l (gellMann N a) hDb1 V (V l)
  have h2 : leftDerivSUN N b (leftDerivSUN N a (fun Z => F (embedLink V l Z))) (V l) =
      boxLeftDerivAmb l b (boxLeftDerivAmb l a F) V := by
    rw [leftDerivSUN_comp_embedLink l a hF1 V]
    have hDa1 : ContDiff ℝ 1 (boxLeftDerivAmb l a F) := contDiff_boxLeftDerivAmb l a hF (by norm_num)
    simpa [embedLink, leftDerivSUN, boxLeftDerivAmb] using
      leftDerivMat_comp_embedLink l (gellMann N b) hDa1 V (V l)
  have h3 : ∀ c : GellMannIndex N,
      leftDerivSUN N c (fun Z => F (embedLink V l Z)) (V l) = boxLeftDerivAmb l c F V := by
    intro c
    simpa [embedLink, leftDerivSUN, boxLeftDerivAmb] using
      leftDerivMat_comp_embedLink l (gellMann N c) hF1 V (V l)
  rw [← h1, ← h2, hcomm]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by rw [h3 c]

/-- The product Casimir Laplacian commutes with every single-link derivative:
    `Δ (D_{k, b} F) = D_{k, b} (Δ F)`. -/
theorem boxLaplacianAmb_comm_boxLeftDerivAmb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (k : ι) (b : GellMannIndex N) {F : BoxMatSpace ι N → ℝ}
    (hF : ContDiff ℝ 3 F) (V : BoxMatSpace ι N) :
    boxLaplacianAmb (boxLeftDerivAmb k b F) V =
      boxLeftDerivAmb k b (boxLaplacianAmb F) V := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hLap1 : ∀ l : ι, ContDiff ℝ 1 (boxSingleLinkLapAmb l F) := fun l =>
    contDiff_boxSingleLinkLapAmb l hF (by norm_num)
  unfold boxLaplacianAmb
  rw [boxLeftDerivAmb, boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
    (fun l => boxSingleLinkLapAmb l F) (fun l _ => hLap1 l) V]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hlk : l = k
  · subst hlk
    have hslice3 : ContDiff ℝ 3 (fun Z => F (embedLink V l Z)) :=
      hF.comp (contDiff_embedLink V l 3)
    have hcomm := laplacianAmbient_comm_leftDerivSUN b hslice3 (V l)
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
    have hDb2 : ContDiff ℝ 2 (boxLeftDerivAmb l b F) := contDiff_boxLeftDerivAmb l b hF (by norm_num)
    have hlhs : laplacianAmbient N (leftDerivSUN N b (fun Z => F (embedLink V l Z))) (V l) =
        boxSingleLinkLapAmb l (boxLeftDerivAmb l b F) V := by
      rw [leftDerivSUN_comp_embedLink l b hF1 V, laplacianAmbient_comp_embedLink l hDb2 V]
      simp [embedLink]
    have hrhs : leftDerivSUN N b (laplacianAmbient N (fun Z => F (embedLink V l Z))) (V l) =
        boxLeftDerivAmb l b (boxSingleLinkLapAmb l F) V := by
      rw [laplacianAmbient_comp_embedLink l hF2 V]
      simpa [embedLink, leftDerivSUN, boxLeftDerivAmb] using
        leftDerivMat_comp_embedLink l (gellMann N b) (hLap1 l) V (V l)
    change boxSingleLinkLapAmb l (boxLeftDerivAmb l b F) V =
      boxLeftDerivAmb l b (boxSingleLinkLapAmb l F) V
    rw [← hlhs, ← hrhs]
    exact hcomm
  · unfold boxSingleLinkLapAmb
    have hDaa1 : ∀ a : GellMannIndex N, ContDiff ℝ 1 (boxLeftDerivAmb l a (boxLeftDerivAmb l a F)) :=
      fun a => contDiff_boxLeftDerivAmb l a (contDiff_boxLeftDerivAmb (m := 2) l a hF (by norm_num)) (by norm_num)
    rw [boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
      (fun a => boxLeftDerivAmb l a (boxLeftDerivAmb l a F)) (fun a _ => hDaa1 a) V]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hDa2 : ContDiff ℝ 2 (boxLeftDerivAmb l a F) := contDiff_boxLeftDerivAmb l a hF (by norm_num)
    have hstep1 : boxLeftDerivAmb l a (boxLeftDerivAmb k b F) =
        boxLeftDerivAmb k b (boxLeftDerivAmb l a F) :=
      funext fun W => boxLeftDerivAmb_comm_ne hlk a b hF2 W
    rw [hstep1]
    exact boxLeftDerivAmb_comm_ne hlk a b hDa2 V

/-- Intermediate product Bochner identity: `Γ₂(F, F) = ∑_{l,a,k,b} (D_{l,a} D_{k,b} F)²`. -/
lemma boxGamma2Amb_eq_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {F : BoxMatSpace ι N → ℝ} (hF : ContDiff ℝ 3 F) (V : BoxMatSpace ι N) :
    boxGamma2Amb F V =
      ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        (boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) ^ 2 := by
  have hDkb2 : ∀ (k : ι) (b : GellMannIndex N), ContDiff ℝ 2 (boxLeftDerivAmb k b F) := fun k b =>
    contDiff_boxLeftDerivAmb k b hF (by norm_num)
  have hsq2 : ∀ (k : ι) (b : GellMannIndex N),
      ContDiff ℝ 2 (fun W => (boxLeftDerivAmb k b F W) ^ 2) := fun k b => (hDkb2 k b).pow 2
  have hsq1 : ∀ (k : ι) (b : GellMannIndex N),
      ContDiff ℝ 1 (fun W => (boxLeftDerivAmb k b F W) ^ 2) := fun k b =>
    (hsq2 k b).of_le (by norm_num)
  have hinner2 : ∀ (k : ι),
      ContDiff ℝ 2 (fun W => ∑ b : GellMannIndex N, (boxLeftDerivAmb k b F W) ^ 2) := fun k =>
    ContDiff.sum fun b _ => hsq2 k b
  have hinner1 : ∀ (k : ι),
      ContDiff ℝ 1 (fun W => ∑ b : GellMannIndex N, (boxLeftDerivAmb k b F W) ^ 2) := fun k =>
    (hinner2 k).of_le (by norm_num)
  have hgamma_eq : boxGammaAmb F =
      fun W => ∑ k : ι, ∑ b : GellMannIndex N, (boxLeftDerivAmb k b F W) ^ 2 := by
    funext W
    unfold boxGammaAmb boxGammaBilinAmb
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => (sq _).symm
  have hlap : boxLaplacianAmb (boxGammaAmb F) V =
      2 * (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
            (boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) ^ 2) +
        2 * boxGammaBilinAmb F (boxLaplacianAmb F) V := by
    rw [hgamma_eq]
    unfold boxLaplacianAmb boxSingleLinkLapAmb
    have hstep : ∀ (l : ι) (a : GellMannIndex N),
        boxLeftDerivAmb l a (boxLeftDerivAmb l a
          (fun W => ∑ k : ι, ∑ b : GellMannIndex N, (boxLeftDerivAmb k b F W) ^ 2)) V =
        ∑ k : ι, ∑ b : GellMannIndex N,
          (2 * (boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) ^ 2 +
            2 * boxLeftDerivAmb k b F V *
              boxLeftDerivAmb l a (boxLeftDerivAmb l a (boxLeftDerivAmb k b F)) V) := by
      intro l a
      have hfirst : boxLeftDerivAmb l a
          (fun W => ∑ k : ι, ∑ b : GellMannIndex N, (boxLeftDerivAmb k b F W) ^ 2) =
          fun W => ∑ k : ι, ∑ b : GellMannIndex N,
            boxLeftDerivAmb l a (fun Z => (boxLeftDerivAmb k b F Z) ^ 2) W := by
        funext W
        rw [boxLeftDerivAmb, boxLeftDerivMatAmb_sum Finset.univ l (gellMann N a)
          (fun k Z => ∑ b : GellMannIndex N, (boxLeftDerivAmb k b F Z) ^ 2)
          (fun k _ => hinner1 k) W]
        refine Finset.sum_congr rfl fun k _ =>
          boxLeftDerivMatAmb_sum Finset.univ l (gellMann N a)
            (fun b Z => (boxLeftDerivAmb k b F Z) ^ 2) (fun b _ => hsq1 k b) W
      rw [hfirst]
      have hDsq1 : ∀ (k : ι) (b : GellMannIndex N),
          ContDiff ℝ 1 (boxLeftDerivAmb l a (fun Z => (boxLeftDerivAmb k b F Z) ^ 2)) :=
        fun k b => contDiff_boxLeftDerivAmb l a (hsq2 k b) (by norm_num)
      rw [boxLeftDerivAmb, boxLeftDerivMatAmb_sum Finset.univ l (gellMann N a)
        (fun k Z => ∑ b : GellMannIndex N,
          boxLeftDerivAmb l a (fun W => (boxLeftDerivAmb k b F W) ^ 2) Z)
        (fun k _ => ContDiff.sum fun b _ => hDsq1 k b) V]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [boxLeftDerivMatAmb_sum Finset.univ l (gellMann N a)
        (fun b => boxLeftDerivAmb l a (fun W => (boxLeftDerivAmb k b F W) ^ 2))
        (fun b _ => hDsq1 k b) V]
      refine Finset.sum_congr rfl fun b _ =>
        boxLeftDerivMatAmb_sq_twice l (gellMann N a) (hDkb2 k b) V
    simp_rw [hstep, Finset.sum_add_distrib]
    have h1 :
        ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          2 * (boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) ^ 2 =
        2 * ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          (boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) ^ 2 := by
      simp_rw [← Finset.mul_sum]
    have h2 :
        ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          2 * boxLeftDerivAmb k b F V *
            boxLeftDerivAmb l a (boxLeftDerivAmb l a (boxLeftDerivAmb k b F)) V =
        2 * boxGammaBilinAmb F (boxLaplacianAmb F) V := by
      calc ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
              2 * boxLeftDerivAmb k b F V *
                boxLeftDerivAmb l a (boxLeftDerivAmb l a (boxLeftDerivAmb k b F)) V
          = ∑ l : ι, ∑ k : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              2 * boxLeftDerivAmb k b F V *
                boxLeftDerivAmb l a (boxLeftDerivAmb l a (boxLeftDerivAmb k b F)) V := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ k : ι, ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              2 * boxLeftDerivAmb k b F V *
                boxLeftDerivAmb l a (boxLeftDerivAmb l a (boxLeftDerivAmb k b F)) V :=
            Finset.sum_comm
        _ = ∑ k : ι, ∑ l : ι, ∑ b : GellMannIndex N, ∑ a : GellMannIndex N,
              2 * boxLeftDerivAmb k b F V *
                boxLeftDerivAmb l a (boxLeftDerivAmb l a (boxLeftDerivAmb k b F)) V := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N,
              2 * boxLeftDerivAmb k b F V *
                boxLeftDerivAmb l a (boxLeftDerivAmb l a (boxLeftDerivAmb k b F)) V := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = 2 * boxGammaBilinAmb F (boxLaplacianAmb F) V := by
            unfold boxGammaBilinAmb
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp_rw [← Finset.mul_sum, mul_assoc]
            congr 2
            exact boxLaplacianAmb_comm_boxLeftDerivAmb k b hF V
    rw [h1, h2]
    rfl
  unfold boxGamma2Amb
  rw [hlap]
  ring

/-- **Product `SU(N)^{|E|}` Ricci Curvature Lower Bound**:
    `Γ₂^{Haar}(F, F) ≥ (N / 4) Γ(F, F)` for every `N ≥ 1` and ambient `C³` function `F`,
    derived directly from `BakryEmerySUN.gamma2Ambient_bochner` on each link slice. -/
theorem boxGamma2Amb_ge_ricci {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 1 ≤ N)
    {F : BoxMatSpace ι N → ℝ} (hF : ContDiff ℝ 3 F) (V : BoxMatSpace ι N) :
    ((N : ℝ) / 4) * boxGammaAmb F V ≤ boxGamma2Amb F V := by
  rw [boxGamma2Amb_eq_sum_sq hF V]
  have hdiag : ∀ l : ι,
      ((N : ℝ) / 4) * ∑ a : GellMannIndex N, (boxLeftDerivAmb l a F V) ^ 2 ≤
      ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        (boxLeftDerivAmb l a (boxLeftDerivAmb l b F) V) ^ 2 := by
    intro l
    have hslice3 : ContDiff ℝ 3 (fun Z => F (embedLink V l Z)) :=
      hF.comp (contDiff_embedLink V l 3)
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
    have hboch := gamma2Ambient_bochner hN hslice3 (V l)
    have hsq := gamma2Ambient_eq_sum_sq hslice3 (V l)
    have hhess_nn : 0 ≤ hessFrobSqAmbient N (fun Z => F (embedLink V l Z)) (V l) := by
      unfold hessFrobSqAmbient
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hgam_eq : gammaAmbient N (fun Z => F (embedLink V l Z))
        (fun Z => F (embedLink V l Z)) (V l) =
        ∑ a : GellMannIndex N, (boxLeftDerivAmb l a F V) ^ 2 := by
      unfold gammaAmbient
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha : leftDerivSUN N a (fun Z => F (embedLink V l Z)) (V l) = boxLeftDerivAmb l a F V := by
        simpa [embedLink, leftDerivSUN, boxLeftDerivAmb] using
          leftDerivMat_comp_embedLink l (gellMann N a) hF1 V (V l)
      rw [ha, sq]
    have hsum_eq :
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          (leftDerivSUN N a (leftDerivSUN N b (fun Z => F (embedLink V l Z))) (V l)) ^ 2 =
        ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
          (boxLeftDerivAmb l a (boxLeftDerivAmb l b F) V) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [leftDerivSUN_comp_embedLink l b hF1 V]
      have hDb1 : ContDiff ℝ 1 (boxLeftDerivAmb l b F) := contDiff_boxLeftDerivAmb l b hF (by norm_num)
      have hab := leftDerivMat_comp_embedLink l (gellMann N a) hDb1 V (V l)
      simpa [embedLink, leftDerivSUN, boxLeftDerivAmb] using congrArg (· ^ 2) hab
    rw [hsq, hsum_eq, hgam_eq] at hboch
    linarith
  have hdrop :
      ∑ l : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
        (boxLeftDerivAmb l a (boxLeftDerivAmb l b F) V) ^ 2 ≤
      ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        (boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) ^ 2 := by
    refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => ?_
    exact Finset.single_le_sum (f := fun k => ∑ b : GellMannIndex N,
      (boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) ^ 2)
      (fun k _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ l)
  have hgam : boxGammaAmb F V =
      ∑ l : ι, ∑ a : GellMannIndex N, (boxLeftDerivAmb l a F V) ^ 2 := by
    unfold boxGammaAmb boxGammaBilinAmb
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => (sq _).symm
  rw [hgam, Finset.mul_sum]
  exact (Finset.sum_le_sum fun l _ => hdiag l).trans hdrop

/-- **Exact Bakry–Émery Drift Decomposition on `SU(N)^{|E|}`**:
    for any ambient `C³` potential `S` and `C³` function `F`, the commutator-drift cross terms
    cancel identically by total antisymmetry of `structureConst`, leaving
    `Γ₂^S(F) = Γ₂^{Haar}(F) + ∑_{l,a,k,b} (D_{l,a} F)(D_{k,b} F)(D_{l,a} D_{k,b} S)`. -/
theorem gamma2DriftAmb_eq_add_hessian {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {S F : BoxMatSpace ι N → ℝ} (hS : ContDiff ℝ 3 S) (hF : ContDiff ℝ 3 F)
    (V : BoxMatSpace ι N) :
    gamma2DriftAmb S F V =
      boxGamma2Amb F V +
        ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          boxLeftDerivAmb l a F V * boxLeftDerivAmb k b F V *
            boxLeftDerivAmb l a (boxLeftDerivAmb k b S) V := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hS2 : ContDiff ℝ 2 S := hS.of_le (by norm_num)
  have hLapF1 : ContDiff ℝ 1 (boxLaplacianAmb F) := contDiff_boxLaplacianAmb hF (by norm_num)
  have hGamSF1 : ContDiff ℝ 1 (boxGammaBilinAmb S F) :=
    contDiff_boxGammaBilinAmb hS hF (by norm_num)
  have hDaF1 : ∀ (l : ι) (a : GellMannIndex N), ContDiff ℝ 1 (boxLeftDerivAmb l a F) :=
    fun l a => contDiff_boxLeftDerivAmb l a hF2 (by norm_num)
  have hDaS1 : ∀ (l : ι) (a : GellMannIndex N), ContDiff ℝ 1 (boxLeftDerivAmb l a S) :=
    fun l a => contDiff_boxLeftDerivAmb l a hS2 (by norm_num)
  -- Expand `(1/2) Γ(S, Γ(F))`
  have hterm1 : (1 / 2 : ℝ) * boxGammaBilinAmb S (boxGammaAmb F) V =
      ∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N,
        boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a F) V := by
    unfold boxGammaBilinAmb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hDg : boxLeftDerivAmb k b (boxGammaAmb F) V =
        ∑ l : ι, ∑ a : GellMannIndex N,
          2 * boxLeftDerivAmb l a F V * boxLeftDerivAmb k b (boxLeftDerivAmb l a F) V := by
      have hgeq : boxGammaAmb F =
          fun W => ∑ l : ι, ∑ a : GellMannIndex N, (boxLeftDerivAmb l a F W) ^ 2 := by
        funext W; unfold boxGammaAmb boxGammaBilinAmb
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => (sq _).symm
      rw [hgeq, boxLeftDerivAmb, boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
        (fun l W => ∑ a : GellMannIndex N, (boxLeftDerivAmb l a F W) ^ 2)
        (fun l _ => ContDiff.sum fun a _ => (hDaF1 l a).pow 2) V]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [boxLeftDerivMatAmb_sum Finset.univ k (gellMann N b)
        (fun a W => (boxLeftDerivAmb l a F W) ^ 2) (fun a _ => (hDaF1 l a).pow 2) V]
      exact Finset.sum_congr rfl fun a _ => boxLeftDerivMatAmb_sq k (gellMann N b) (hDaF1 l a) V
    rw [hDg, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  -- Expand `Γ(F, Γ(S, F))`
  have hterm2 : boxGammaBilinAmb F (boxGammaBilinAmb S F) V =
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        boxLeftDerivAmb l a F V * boxLeftDerivAmb k b F V *
          boxLeftDerivAmb l a (boxLeftDerivAmb k b S) V) +
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
          boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) := by
    have hexp : ∀ (l : ι) (a : GellMannIndex N),
        boxLeftDerivAmb l a F V * boxLeftDerivAmb l a (boxGammaBilinAmb S F) V =
        (∑ k : ι, ∑ b : GellMannIndex N,
          boxLeftDerivAmb l a F V * boxLeftDerivAmb k b F V *
            boxLeftDerivAmb l a (boxLeftDerivAmb k b S) V) +
        (∑ k : ι, ∑ b : GellMannIndex N,
          boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
            boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) := by
      intro l a
      have hD : boxLeftDerivAmb l a (boxGammaBilinAmb S F) V =
          ∑ k : ι, ∑ b : GellMannIndex N,
            (boxLeftDerivAmb l a (boxLeftDerivAmb k b S) V * boxLeftDerivAmb k b F V +
              boxLeftDerivAmb k b S V * boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) := by
        unfold boxGammaBilinAmb
        rw [boxLeftDerivAmb, boxLeftDerivMatAmb_sum Finset.univ l (gellMann N a)
          (fun k W => ∑ b : GellMannIndex N, boxLeftDerivAmb k b S W * boxLeftDerivAmb k b F W)
          (fun k _ => ContDiff.sum fun b _ => (hDaS1 k b).mul (hDaF1 k b)) V]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [boxLeftDerivMatAmb_sum Finset.univ l (gellMann N a)
          (fun b W => boxLeftDerivAmb k b S W * boxLeftDerivAmb k b F W)
          (fun b _ => (hDaS1 k b).mul (hDaF1 k b)) V]
        exact Finset.sum_congr rfl fun b _ =>
          boxLeftDerivMatAmb_mul l (gellMann N a) (hDaS1 k b) (hDaF1 k b) V
      rw [hD, Finset.mul_sum]
      simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;>
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
    change ∑ l : ι, ∑ a : GellMannIndex N,
        boxLeftDerivAmb l a F V * boxLeftDerivAmb l a (boxGammaBilinAmb S F) V = _
    simp_rw [hexp, Finset.sum_add_distrib]
  -- Expand `Γ(F, L_S F) = Γ(F, Δ F) - Γ(F, Γ(S, F))`
  have hgam_lang : boxGammaBilinAmb F (langevinAmb S F) V =
      boxGammaBilinAmb F (boxLaplacianAmb F) V - boxGammaBilinAmb F (boxGammaBilinAmb S F) V := by
    have hpt : ∀ (l : ι) (a : GellMannIndex N),
        boxLeftDerivAmb l a F V *
          boxLeftDerivAmb l a (langevinAmb S F) V =
        boxLeftDerivAmb l a F V * boxLeftDerivAmb l a (boxLaplacianAmb F) V -
          boxLeftDerivAmb l a F V * boxLeftDerivAmb l a (boxGammaBilinAmb S F) V := by
      intro l a
      have hsub := boxLeftDerivMatAmb_sub l (gellMann N a) hLapF1 hGamSF1 V
      change boxLeftDerivAmb l a F V *
          boxLeftDerivMatAmb l (gellMann N a) (fun W => boxLaplacianAmb F W - boxGammaBilinAmb S F W) V = _
      rw [hsub]
      change boxLeftDerivAmb l a F V *
          (boxLeftDerivAmb l a (boxLaplacianAmb F) V - boxLeftDerivAmb l a (boxGammaBilinAmb S F) V) = _
      ring
    change ∑ l : ι, ∑ a : GellMannIndex N,
        boxLeftDerivAmb l a F V * boxLeftDerivAmb l a (langevinAmb S F) V =
      (∑ l : ι, ∑ a : GellMannIndex N, boxLeftDerivAmb l a F V * boxLeftDerivAmb l a (boxLaplacianAmb F) V) -
        (∑ l : ι, ∑ a : GellMannIndex N, boxLeftDerivAmb l a F V * boxLeftDerivAmb l a (boxGammaBilinAmb S F) V)
    simp_rw [hpt, Finset.sum_sub_distrib]
  -- Commutator-drift cancellation: `∑ (D_{k,b} S)(D_{l,a} F) [D_{l,a}, D_{k,b}] F = 0`
  have hcomm_zero :
      (∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
        boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
          boxLeftDerivAmb l a (boxLeftDerivAmb k b F) V) -
      (∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N,
        boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
          boxLeftDerivAmb k b (boxLeftDerivAmb l a F) V) = 0 := by
    have hreord :
        (∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N,
          boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
            boxLeftDerivAmb k b (boxLeftDerivAmb l a F) V) =
        ∑ l : ι, ∑ a : GellMannIndex N, ∑ k : ι, ∑ b : GellMannIndex N,
          boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
            boxLeftDerivAmb k b (boxLeftDerivAmb l a F) V := by
      calc ∑ k : ι, ∑ b : GellMannIndex N, ∑ l : ι, ∑ a : GellMannIndex N,
              boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
                boxLeftDerivAmb k b (boxLeftDerivAmb l a F) V
          = ∑ k : ι, ∑ l : ι, ∑ b : GellMannIndex N, ∑ a : GellMannIndex N,
              boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
                boxLeftDerivAmb k b (boxLeftDerivAmb l a F) V :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ l : ι, ∑ k : ι, ∑ b : GellMannIndex N, ∑ a : GellMannIndex N,
              boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
                boxLeftDerivAmb k b (boxLeftDerivAmb l a F) V := Finset.sum_comm
        _ = ∑ l : ι, ∑ k : ι, ∑ a : GellMannIndex N, ∑ b : GellMannIndex N,
              boxLeftDerivAmb k b S V * boxLeftDerivAmb l a F V *
                boxLeftDerivAmb k b (boxLeftDerivAmb l a F) V :=
            Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_comm
    rw [hreord]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_eq_zero fun l _ => ?_
    -- Swap `a` and `k`, collapse `k ≠ l` terms to `0`, then cancel `a ↔ c` by antisymmetry
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hlk : l = k
    · subst hlk
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hsub : ∀ a : GellMannIndex N,
          boxLeftDerivAmb l b S V * boxLeftDerivAmb l a F V *
            (boxLeftDerivAmb l a (boxLeftDerivAmb l b F) V -
              boxLeftDerivAmb l b (boxLeftDerivAmb l a F) V) =
          -boxLeftDerivAmb l b S V * ∑ c : GellMannIndex N,
            structureConst N a b c * (boxLeftDerivAmb l a F V * boxLeftDerivAmb l c F V) := by
        intro a
        rw [boxLeftDerivAmb_comm_same l a b hF2 V, mul_neg, Finset.mul_sum,
          ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hsub, ← Finset.mul_sum]
      set C : ℝ := ∑ a : GellMannIndex N, ∑ c : GellMannIndex N,
          structureConst N a b c * (boxLeftDerivAmb l a F V * boxLeftDerivAmb l c F V)
      have hC : C = -C := by
        calc C = ∑ c : GellMannIndex N, ∑ a : GellMannIndex N,
                structureConst N a b c * (boxLeftDerivAmb l a F V * boxLeftDerivAmb l c F V) :=
              Finset.sum_comm
          _ = ∑ a : GellMannIndex N, ∑ c : GellMannIndex N,
                structureConst N c b a * (boxLeftDerivAmb l c F V * boxLeftDerivAmb l a F V) := rfl
          _ = ∑ a : GellMannIndex N, ∑ c : GellMannIndex N,
                -(structureConst N a b c * (boxLeftDerivAmb l a F V * boxLeftDerivAmb l c F V)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
              rw [structureConst_swap_outer]; ring
          _ = -C := by simp only [Finset.sum_neg_distrib, C]
      have hC0 : C = 0 := by linarith
      rw [hC0, mul_zero]
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rw [boxLeftDerivAmb_comm_ne hlk a b hF2 V, sub_self, mul_zero]
  unfold gamma2DriftAmb boxGamma2Amb
  rw [hgam_lang]
  unfold langevinAmb
  linarith [hterm1, hterm2, hcomm_zero]

/-! ## 4. Ambient 4D Wilson Action & Exact Coupling to `wilsonActionHessian` -/

/-- Ambient matrix extraction at any link `l : Link`, returning `1` outside `Λ.boxLinks`. -/
def extendBoxMat {N : ℕ} {Λ : SymmetricBox} (V : BoxMatSpace Λ.boxLinks N) (l : Link) :
    Fin N → Fin N → ℂ :=
  if hl : l ∈ Λ.boxLinks then V ⟨l, hl⟩ else (1 : Matrix (Fin N) (Fin N) ℂ)

/-- Ambient matrix multiplication on `Fin N → Fin N → ℂ`. -/
def matMulAmb {N : ℕ} (A B : Fin N → Fin N → ℂ) : Fin N → Fin N → ℂ :=
  fun i j => ∑ k : Fin N, A i k * B k j

/-- Ambient conjugate transpose on `Fin N → Fin N → ℂ`. -/
def matStarAmb {N : ℕ} (A : Fin N → Fin N → ℂ) : Fin N → Fin N → ℂ :=
  fun i j => star (A j i)

lemma contDiff_extendBoxMat {N : ℕ} {Λ : SymmetricBox} (l : Link) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun V : BoxMatSpace Λ.boxLinks N => extendBoxMat V l) := by
  by_cases hl : l ∈ Λ.boxLinks
  · have hfun : (fun V : BoxMatSpace Λ.boxLinks N => extendBoxMat V l) =
        fun V => V ⟨l, hl⟩ := funext fun V => by simp [extendBoxMat, hl]
    rw [hfun]
    exact contDiff_apply ℝ (fun _ : Λ.boxLinks => Fin N → Fin N → ℂ) ⟨l, hl⟩
  · have hfun : (fun V : BoxMatSpace Λ.boxLinks N => extendBoxMat V l) =
        fun _ => (1 : Matrix (Fin N) (Fin N) ℂ) := funext fun V => by
      simp only [extendBoxMat, hl, ↓reduceDIte]; rfl
    rw [hfun]
    exact contDiff_const

lemma contDiff_matMulAmb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {n : WithTop ℕ∞} {f g : E → Fin N → Fin N → ℂ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => matMulAmb (f x) (g x)) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  refine ContDiff.sum fun k _ => ?_
  have h1 : ContDiff ℝ n (fun x => f x i k) :=
    (contDiff_apply ℝ _ k).comp ((contDiff_apply ℝ _ i).comp hf)
  have h2 : ContDiff ℝ n (fun x => g x k j) :=
    (contDiff_apply ℝ _ j).comp ((contDiff_apply ℝ _ k).comp hg)
  exact h1.mul h2

lemma contDiff_matStarAmb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {n : WithTop ℕ∞} {f : E → Fin N → Fin N → ℂ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => matStarAmb (f x)) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have h1 : ContDiff ℝ n (fun x => f x j i) :=
    (contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ j).comp hf)
  exact Complex.conjCLE.contDiff.comp h1

/-- Smooth ambient extension of the 4D Wilson action `S_W(β, Λ; ·)` to `BoxMatSpace Λ.boxLinks N`. -/
def wilsonActionAmb {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (V : BoxMatSpace Λ.boxLinks N) : ℝ :=
  β * ∑ p ∈ Λ.boxPlaquettes,
    (1 - ((1 : ℝ) / (N : ℝ)) *
      (∑ i : Fin N,
        matMulAmb
          (matMulAmb
            (matMulAmb (extendBoxMat V ⟨p.site, p.dir1⟩)
              (extendBoxMat V ⟨shiftSite p.site p.dir1, p.dir2⟩))
            (matStarAmb (extendBoxMat V ⟨shiftSite p.site p.dir2, p.dir1⟩)))
          (matStarAmb (extendBoxMat V ⟨p.site, p.dir2⟩)) i i).re)

lemma contDiff_wilsonActionAmb {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (n : WithTop ℕ∞) :
    ContDiff ℝ n (wilsonActionAmb (N := N) β Λ) := by
  unfold wilsonActionAmb
  refine contDiff_const.mul (ContDiff.sum fun p _ => ?_)
  refine contDiff_const.sub (contDiff_const.mul ?_)
  refine Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => ?_)
  have h1 := contDiff_extendBoxMat (N := N) (Λ := Λ) ⟨p.site, p.dir1⟩ n
  have h2 := contDiff_extendBoxMat (N := N) (Λ := Λ) ⟨shiftSite p.site p.dir1, p.dir2⟩ n
  have h3 := contDiff_matStarAmb (contDiff_extendBoxMat (N := N) (Λ := Λ) ⟨shiftSite p.site p.dir2, p.dir1⟩ n)
  have h4 := contDiff_matStarAmb (contDiff_extendBoxMat (N := N) (Λ := Λ) ⟨p.site, p.dir2⟩ n)
  have hm := contDiff_matMulAmb (contDiff_matMulAmb (contDiff_matMulAmb h1 h2) h3) h4
  exact (contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ i).comp hm)

/-- Matrix exponential commutes with its generator: `exp(t X) * X = X * exp(t X)`. -/
lemma exp_smul_mul_comm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    NormedSpace.exp (t • X) * X = X * NormedSpace.exp (t • X) := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  have heq : (fun s : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (s • X)) =
      (fun s : ℝ => NormedSpace.exp (s • X) * NormedSpace.exp (t • X)) := by
    funext s
    rw [← Matrix.exp_add_of_commute (t • X) (s • X) (((Commute.refl X).smul_left t).smul_right s),
      ← Matrix.exp_add_of_commute (s • X) (t • X) (((Commute.refl X).smul_left s).smul_right t),
      add_comm]
  have hd1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (s • X))
      (NormedSpace.exp (t • X) * (NormedSpace.exp ((0 : ℝ) • X) * X)) 0 :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).const_mul (NormedSpace.exp (t • X))
  have hd2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * NormedSpace.exp (t • X))
      ((NormedSpace.exp ((0 : ℝ) • X) * X) * NormedSpace.exp (t • X)) 0 :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul_const (NormedSpace.exp (t • X))
  rw [heq] at hd1
  have h := hd1.unique hd2
  simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using h

/-- Ambient matrix representation of a `FiniteBoxConfig N Λ`. -/
def boxMatrixVal {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ) :
    BoxMatSpace Λ.boxLinks N :=
  fun l => (U l).1

/-- Restrict a global `GaugeConfig N` to `FiniteBoxConfig N Λ`. -/
def restrictBox {N : ℕ} {Λ : SymmetricBox} (V : GaugeConfig N) : FiniteBoxConfig N Λ :=
  fun l => V l.1

@[simp] lemma restrictBox_extendBoxConfig {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ) :
    restrictBox (extendBoxConfig U) = U := by
  funext l
  simp [restrictBox, extendBoxConfig, l.2]

/-- The ambient Wilson action agrees identically with `wilsonActionAlongGeodesic` along any
    simultaneous `su(N)` geodesic `γ(t)_l = exp(t X_l) U_l`. -/
lemma wilsonActionAmb_along_geodesic {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (t : ℝ) :
    wilsonActionAmb β Λ (fun l => NormedSpace.exp (t • X l) * (U l).1) =
      wilsonActionAlongGeodesic β Λ U X t := by
  unfold wilsonActionAmb wilsonActionAlongGeodesic
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hp
  refine congrArg (fun z : ℂ => 1 - ((1 : ℝ) / (N : ℝ)) * z.re) ?_
  have hstar : ∀ l : Λ.boxLinks,
      matStarAmb (NormedSpace.exp (t • X l) * (U l).1) =
        ((U l)⁻¹).1 * NormedSpace.exp ((-t) • X l) := by
    intro l
    have hs : matStarAmb (NormedSpace.exp (t • X l) * (U l).1) =
        star (NormedSpace.exp (t • X l) * (U l).1) := rfl
    rw [hs, star_mul, exp_neg_smul_eq_star_exp_smul (hX l) t]
    rfl
  unfold plaquetteCurveMat extendBoxMat extendBoxConfig extendBoxVec
  simp only [hl1, hl2, hl3, hl4, ↓reduceDIte, hstar]
  rfl

lemma wilsonActionAmb_boxMatrixVal {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) :
    wilsonActionAmb β Λ (boxMatrixVal U) =
      wilsonAction β Λ.boxPlaquettes (extendBoxConfig U) := by
  have h0 := wilsonActionAmb_along_geodesic β Λ U (fun _ => 0) (fun _ => isInsuN_zero) 0
  have h1 := wilsonActionAlongGeodesic_eq_wilsonAction β Λ U (fun _ => 0) (fun _ => isInsuN_zero) 0
  have hU : (fun l : Λ.boxLinks => NormedSpace.exp ((0 : ℝ) • (0 : Matrix (Fin N) (Fin N) ℂ)) * (U l).1) =
      boxMatrixVal U := by
    funext l
    simp [boxMatrixVal, NormedSpace.exp_zero]
  have hU2 : (fun l : Λ.boxLinks =>
      LatticeSchwingerDyson.expSU (0 : Matrix (Fin N) (Fin N) ℂ) isInsuN_zero 0 * U l) = U := by
    funext l
    simp [MultiLinkLoopEq.expSU_zero]
  rw [hU] at h0
  rw [hU2] at h1
  exact h0.trans h1

/-- First derivative of an ambient `C¹` function along a simultaneous geodesic `γ(t)_l = exp(t X_l) U_l`. -/
lemma hasDerivAt_comp_boxGeodesic {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (U : ι → Matrix (Fin N) (Fin N) ℂ) (X : ι → Matrix (Fin N) (Fin N) ℂ)
    {G : BoxMatSpace ι N → ℝ} (hG : ContDiff ℝ 1 G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => G (fun l => NormedSpace.exp (s • X l) * U l))
      (∑ l : ι, boxLeftDerivMatAmb l (X l) G (fun k => NormedSpace.exp (t • X k) * U k)) t := by
  let γ : ℝ → BoxMatSpace ι N := fun s l => NormedSpace.exp (s • X l) * U l
  have hγ : HasDerivAt γ (fun l => leftMulCLM (X l) (γ t l)) t := by
    refine hasDerivAt_pi.mpr fun l => ?_
    have hd := LatticeSchwingerDyson.hasDerivAt_expMat_mul (X l) (U l) t
    have hcomm : NormedSpace.exp (t • X l) * X l * U l = leftMulCLM (X l) (γ t l) := by
      rw [exp_smul_mul_comm (X l) t, Matrix.mul_assoc, leftMulCLM_eq_matrix_mul]
    rw [hcomm] at hd
    exact hd
  have hsum_vec : (fun l => leftMulCLM (X l) (γ t l)) =
      ∑ l : ι, singleLinkLeftMulCLM l (X l) (γ t) := by
    funext k
    simp [Finset.sum_apply]
  have hcomp := (hG.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  rw [hsum_vec, map_sum] at hcomp
  exact hcomp

/-- **Exact identification of `wilsonActionHessian` with the ambient Gell-Mann bilinear Hessian**:
    for `X l = ∑_a c l a • T_a`, `wilsonActionHessian β Λ U X` equals
    `∑_{k,b,l,a} c k b * c l a * D_{k,b} D_{l,a} S_W(U)`. -/
theorem wilsonActionHessian_eq_amb_bilinear {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (c : Λ.boxLinks → GellMannIndex N → ℝ) :
    wilsonActionHessian β Λ U (fun l => ∑ a : GellMannIndex N, c l a • gellMann N a) =
      ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex N,
        c l a * c k b *
          boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U) := by
  let X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun l =>
    ∑ a : GellMannIndex N, c l a • gellMann N a
  have hX : ∀ l, LoopEquations.IsInsuN (X l) := fun l =>
    isInsuN_sum_real_smul Finset.univ (c l) (gellMann N) (fun a _ => gellMann_isInsuN N a)
  have hS3 : ContDiff ℝ 3 (wilsonActionAmb (N := N) β Λ) :=
    contDiff_wilsonActionAmb β Λ 3
  have hS1 : ContDiff ℝ 1 (wilsonActionAmb (N := N) β Λ) := hS3.of_le (by norm_num)
  have hgeod : wilsonActionAlongGeodesic β Λ U X =
      fun t => wilsonActionAmb β Λ (fun l => NormedSpace.exp (t • X l) * (U l).1) :=
    funext fun t => (wilsonActionAmb_along_geodesic β Λ U X hX t).symm
  have hd1 : ∀ t : ℝ, HasDerivAt (wilsonActionAlongGeodesic β Λ U X)
      (∑ k : Λ.boxLinks, boxLeftDerivMatAmb k (X k) (wilsonActionAmb β Λ)
        (fun m => NormedSpace.exp (t • X m) * (U m).1)) t := by
    intro t
    rw [hgeod]
    exact hasDerivAt_comp_boxGeodesic (boxMatrixVal U) X hS1 t
  have hderiv1 : deriv (wilsonActionAlongGeodesic β Λ U X) =
      fun t => ∑ k : Λ.boxLinks, boxLeftDerivMatAmb k (X k) (wilsonActionAmb β Λ)
        (fun m => NormedSpace.exp (t • X m) * (U m).1) :=
    funext fun t => (hd1 t).deriv
  have hG1 : ContDiff ℝ 1 (fun V : BoxMatSpace Λ.boxLinks N =>
      ∑ k : Λ.boxLinks, boxLeftDerivMatAmb k (X k) (wilsonActionAmb β Λ) V) :=
    ContDiff.sum fun k _ => contDiff_boxLeftDerivMatAmb k (X k) hS3 (by norm_num)
  have hd2 := hasDerivAt_comp_boxGeodesic (fun l => (U l).1) X hG1 0
  have h0 : (fun m : Λ.boxLinks => NormedSpace.exp ((0 : ℝ) • X m) * (U m).1) = boxMatrixVal U := by
    funext m; simp [boxMatrixVal, NormedSpace.exp_zero]
  rw [h0] at hd2
  have hhess : wilsonActionHessian β Λ U X =
      ∑ l : Λ.boxLinks, boxLeftDerivMatAmb l (X l)
        (fun V => ∑ k : Λ.boxLinks, boxLeftDerivMatAmb k (X k) (wilsonActionAmb β Λ) V)
        (boxMatrixVal U) := by
    unfold wilsonActionHessian
    rw [hderiv1]
    exact hd2.deriv
  rw [hhess]
  have hDk1 : ∀ k : Λ.boxLinks,
      ContDiff ℝ 1 (boxLeftDerivMatAmb k (X k) (wilsonActionAmb β Λ)) := fun k =>
    contDiff_boxLeftDerivMatAmb k (X k) hS3 (by norm_num)
  have hDkb1 : ∀ (k : Λ.boxLinks) (b : GellMannIndex N),
      ContDiff ℝ 1 (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) := fun k b =>
    contDiff_boxLeftDerivAmb k b hS3 (by norm_num)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [boxLeftDerivMatAmb_sum_mat l Finset.univ (fun a => c l a • gellMann N a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [boxLeftDerivMatAmb_smul_mat, boxLeftDerivMatAmb_sum Finset.univ l (gellMann N a)
    (fun k => boxLeftDerivMatAmb k (X k) (wilsonActionAmb β Λ)) (fun k _ => hDk1 k),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner_eq : boxLeftDerivMatAmb k (X k) (wilsonActionAmb β Λ) =
      fun V => ∑ b : GellMannIndex N, c k b * boxLeftDerivAmb k b (wilsonActionAmb β Λ) V := by
    funext V
    rw [boxLeftDerivMatAmb_sum_mat k Finset.univ (fun b => c k b • gellMann N b)]
    exact Finset.sum_congr rfl fun b _ => boxLeftDerivMatAmb_smul_mat k (c k b) (gellMann N b) _ V
  rw [hinner_eq, boxLeftDerivMatAmb_sum Finset.univ l (gellMann N a)
    (fun b V => c k b * boxLeftDerivAmb k b (wilsonActionAmb β Λ) V)
    (fun b _ => contDiff_const.mul (hDkb1 k b)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [boxLeftDerivMatAmb_const_mul l (gellMann N a) (c k b) (hDkb1 k b)]
  change c l a * (c k b * boxLeftDerivAmb l a (boxLeftDerivAmb k b (wilsonActionAmb β Λ)) (boxMatrixVal U)) = _
  ring

/-! ## 5. Intrinsic Box Operators, Bakry–Émery Positivity (`0 ≤ β < N² / 48`) & Gibbs Lichnerowicz -/

/-- Smoothness class `IsBoxC3 N Λ F`: `F : FiniteBoxConfig N Λ → ℝ` is the restriction of a `C³`
    function on the ambient matrix configuration space `Λ.boxLinks → M_N(ℂ)`. -/
def IsBoxC3 (N : ℕ) (Λ : SymmetricBox) (F : FiniteBoxConfig N Λ → ℝ) : Prop :=
  ∃ F_amb : BoxMatSpace Λ.boxLinks N → ℝ,
    ContDiff ℝ 3 F_amb ∧ ∀ U : FiniteBoxConfig N Λ, F U = F_amb (boxMatrixVal U)

/-- Intrinsic single-link left-invariant Gell-Mann derivative on `FiniteBoxConfig N Λ`:
    `D_{l, a} F(U) = d/dt|_{t=0} F(perturbLink U l (exp(t T_a)))`. -/
def boxDeriv {N : ℕ} (Λ : SymmetricBox) (l : Λ.boxLinks) (a : GellMannIndex N)
    (F : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  deriv (fun t : ℝ => F (perturbLink U l
    (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))) 0

/-- Intrinsic bilinear carré du champ on `FiniteBoxConfig N Λ`. -/
def boxGammaBilin (N : ℕ) (Λ : SymmetricBox) (F G : FiniteBoxConfig N Λ → ℝ)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, boxDeriv Λ l a F U * boxDeriv Λ l a G U

/-- Intrinsic carré du champ `boxGamma N Λ F U = ∑_{l,a} (D_{l,a} F(U))²`. -/
def boxGamma (N : ℕ) (Λ : SymmetricBox) (F : FiniteBoxConfig N Λ → ℝ)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  boxGammaBilin N Λ F F U

/-- Intrinsic product Casimir Laplacian `Δ F = ∑_{l,a} D_{l,a}² F`. -/
def boxLaplacian (N : ℕ) (Λ : SymmetricBox) (F : FiniteBoxConfig N Λ → ℝ)
    (U : FiniteBoxConfig N Λ) : ℝ :=
  ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N, boxDeriv Λ l a (boxDeriv Λ l a F) U

/-- Finite-box Wilson action `S_W(β, Λ; U)` viewed as a function on `FiniteBoxConfig N Λ`. -/
def wilsonActionBox {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) : ℝ :=
  wilsonAction β Λ.boxPlaquettes (extendBoxConfig U)

/-- Symmetric 4D Wilson Langevin diffusion generator `L_{Λ,β} F = Δ F - Γ(S_W, F)`. -/
def wilsonLangevinOp {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  boxLaplacian N Λ F U - boxGammaBilin N Λ (wilsonActionBox β Λ) F U

/-- Bakry–Émery iterated carré du champ for the 4D Wilson Gibbs measure:
    `Γ₂^{Λ,β}(F) = (1/2) L_{Λ,β}(Γ(F)) - Γ(F, L_{Λ,β} F)`. -/
def wilsonGamma2 {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : FiniteBoxConfig N Λ → ℝ) (U : FiniteBoxConfig N Λ) : ℝ :=
  (1 / 2 : ℝ) * wilsonLangevinOp β Λ (boxGamma N Λ F) U -
    boxGammaBilin N Λ F (wilsonLangevinOp β Λ F) U

/-- Bridge: any function with a `C¹` ambient extension has exact directional derivative equal to
    `boxLeftDerivAmb` along every single-link Gell-Mann geodesic. -/
lemma hasDerivAt_perturbLink_of_amb {N : ℕ} {Λ : SymmetricBox}
    (l : Λ.boxLinks) (a : GellMannIndex N) {F : FiniteBoxConfig N Λ → ℝ}
    {F_amb : BoxMatSpace Λ.boxLinks N → ℝ} (hF : ContDiff ℝ 1 F_amb)
    (hExt : ∀ U : FiniteBoxConfig N Λ, F U = F_amb (boxMatrixVal U))
    (U : FiniteBoxConfig N Λ) :
    HasDerivAt
      (fun t : ℝ => F (perturbLink U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
      (boxLeftDerivAmb l a F_amb (boxMatrixVal U)) 0 := by
  let γl : ℝ → (Fin N → Fin N → ℂ) := fun t =>
    (NormedSpace.exp (t • gellMann N a) * (U l).1 : Matrix (Fin N) (Fin N) ℂ)
  have hpath : (fun t : ℝ => boxMatrixVal (perturbLink U l
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))) =
      fun t : ℝ => embedLink (boxMatrixVal U) l (γl t) := by
    funext t k
    by_cases hk : k = l
    · subst hk
      change (perturbLink U k
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t) k).1 =
        Function.update (boxMatrixVal U) k (γl t) k
      rw [perturbLink_self, Function.update_self]
      rfl
    · change (perturbLink U l
        (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t) k).1 =
        Function.update (boxMatrixVal U) l (γl t) k
      rw [perturbLink_ne U l k hk, Function.update_of_ne hk]
      rfl
  have hfun : (fun t : ℝ => F (perturbLink U l
      (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t))) =
      fun t : ℝ => F_amb (embedLink (boxMatrixVal U) l (γl t)) := by
    funext t; rw [hExt]; exact congrArg F_amb (congrFun hpath t)
  rw [hfun]
  have hmat : HasDerivAt γl
      ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (U l).1 : Matrix (Fin N) (Fin N) ℂ) :
        Fin N → Fin N → ℂ) 0 :=
    LatticeSchwingerDyson.hasDerivAt_expMat_mul (gellMann N a) (U l).1 0
  have hemb : HasDerivAt (fun t : ℝ => embedLink (boxMatrixVal U) l (γl t))
      (singleLinkEmbedCLM l
        ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (U l).1 : Matrix (Fin N) (Fin N) ℂ) :
          Fin N → Fin N → ℂ)) 0 :=
    (hasFDerivAt_embedLink (boxMatrixVal U) l (γl 0)).comp_hasDerivAt 0 hmat
  have h0 : γl 0 = boxMatrixVal U l := by
    change (NormedSpace.exp ((0 : ℝ) • gellMann N a) * (U l).1 : Matrix (Fin N) (Fin N) ℂ) = (U l).1
    simp [NormedSpace.exp_zero]
  have h0emb : embedLink (boxMatrixVal U) l (γl 0) = boxMatrixVal U := by
    rw [h0]
    exact Function.update_eq_self l (boxMatrixVal U)
  have hdir : singleLinkEmbedCLM l
      ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (U l).1 : Matrix (Fin N) (Fin N) ℂ) :
        Fin N → Fin N → ℂ) =
      singleLinkLeftMulCLM l (gellMann N a) (boxMatrixVal U) := by
    have hmul : ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (U l).1 :
        Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℂ) =
        leftMulCLM (gellMann N a) (boxMatrixVal U l) := by
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
      rfl
    rw [hmul]
    have hs := singleLinkEmbedCLM_leftMul (boxMatrixVal U) l (gellMann N a) (boxMatrixVal U l)
    have hupd : embedLink (boxMatrixVal U) l (boxMatrixVal U l) = boxMatrixVal U :=
      Function.update_eq_self l (boxMatrixVal U)
    rw [hupd] at hs
    exact hs
  have hcomp : HasDerivAt (fun t : ℝ => F_amb (embedLink (boxMatrixVal U) l (γl t)))
      (fderiv ℝ F_amb (embedLink (boxMatrixVal U) l (γl 0))
        (singleLinkEmbedCLM l
          ((NormedSpace.exp ((0 : ℝ) • gellMann N a) * gellMann N a * (U l).1 :
            Matrix (Fin N) (Fin N) ℂ) : Fin N → Fin N → ℂ))) 0 :=
    (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hemb
  rw [h0emb, hdir] at hcomp
  exact hcomp

lemma boxDeriv_eq_amb {N : ℕ} {Λ : SymmetricBox}
    (l : Λ.boxLinks) (a : GellMannIndex N) {F : FiniteBoxConfig N Λ → ℝ}
    {F_amb : BoxMatSpace Λ.boxLinks N → ℝ} (hF : ContDiff ℝ 1 F_amb)
    (hExt : ∀ U : FiniteBoxConfig N Λ, F U = F_amb (boxMatrixVal U))
    (U : FiniteBoxConfig N Λ) :
    boxDeriv Λ l a F U = boxLeftDerivAmb l a F_amb (boxMatrixVal U) :=
  (hasDerivAt_perturbLink_of_amb l a hF hExt U).deriv

lemma boxGammaBilin_eq_amb {N : ℕ} {Λ : SymmetricBox}
    {F G : FiniteBoxConfig N Λ → ℝ} {F_amb G_amb : BoxMatSpace Λ.boxLinks N → ℝ}
    (hF : ContDiff ℝ 1 F_amb) (hG : ContDiff ℝ 1 G_amb)
    (hExtF : ∀ U, F U = F_amb (boxMatrixVal U)) (hExtG : ∀ U, G U = G_amb (boxMatrixVal U))
    (U : FiniteBoxConfig N Λ) :
    boxGammaBilin N Λ F G U = boxGammaBilinAmb F_amb G_amb (boxMatrixVal U) := by
  unfold boxGammaBilin boxGammaBilinAmb
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  rw [boxDeriv_eq_amb l a hF hExtF U, boxDeriv_eq_amb l a hG hExtG U]

lemma boxGamma_eq_amb {N : ℕ} {Λ : SymmetricBox}
    {F : FiniteBoxConfig N Λ → ℝ} {F_amb : BoxMatSpace Λ.boxLinks N → ℝ}
    (hF : ContDiff ℝ 1 F_amb) (hExtF : ∀ U, F U = F_amb (boxMatrixVal U))
    (U : FiniteBoxConfig N Λ) :
    boxGamma N Λ F U = boxGammaAmb F_amb (boxMatrixVal U) :=
  boxGammaBilin_eq_amb hF hF hExtF hExtF U

lemma boxLaplacian_eq_amb {N : ℕ} {Λ : SymmetricBox}
    {F : FiniteBoxConfig N Λ → ℝ} {F_amb : BoxMatSpace Λ.boxLinks N → ℝ}
    (hF : ContDiff ℝ 2 F_amb) (hExtF : ∀ U, F U = F_amb (boxMatrixVal U))
    (U : FiniteBoxConfig N Λ) :
    boxLaplacian N Λ F U = boxLaplacianAmb F_amb (boxMatrixVal U) := by
  unfold boxLaplacian boxLaplacianAmb boxSingleLinkLapAmb
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  have hF1 : ContDiff ℝ 1 F_amb := hF.of_le (by norm_num)
  have hDa1 : ContDiff ℝ 1 (boxLeftDerivAmb l a F_amb) := contDiff_boxLeftDerivAmb l a hF (by norm_num)
  exact boxDeriv_eq_amb l a hDa1 (fun V => boxDeriv_eq_amb l a hF1 hExtF V) U

lemma wilsonLangevinOp_eq_amb {N : ℕ} (β : ℝ) {Λ : SymmetricBox}
    {F : FiniteBoxConfig N Λ → ℝ} {F_amb : BoxMatSpace Λ.boxLinks N → ℝ}
    (hF : ContDiff ℝ 2 F_amb) (hExtF : ∀ U, F U = F_amb (boxMatrixVal U))
    (U : FiniteBoxConfig N Λ) :
    wilsonLangevinOp β Λ F U = langevinAmb (wilsonActionAmb β Λ) F_amb (boxMatrixVal U) := by
  unfold wilsonLangevinOp langevinAmb
  have hS1 : ContDiff ℝ 1 (wilsonActionAmb (N := N) β Λ) :=
    contDiff_wilsonActionAmb β Λ 1
  rw [boxLaplacian_eq_amb hF hExtF U,
    boxGammaBilin_eq_amb (F := wilsonActionBox β Λ) hS1 (hF.of_le (by norm_num))
      (fun V => (wilsonActionAmb_boxMatrixVal β Λ V).symm) hExtF U]

lemma wilsonGamma2_eq_amb {N : ℕ} (β : ℝ) {Λ : SymmetricBox}
    {F : FiniteBoxConfig N Λ → ℝ} {F_amb : BoxMatSpace Λ.boxLinks N → ℝ}
    (hF : ContDiff ℝ 3 F_amb) (hExtF : ∀ U, F U = F_amb (boxMatrixVal U))
    (U : FiniteBoxConfig N Λ) :
    wilsonGamma2 β Λ F U = gamma2DriftAmb (wilsonActionAmb β Λ) F_amb (boxMatrixVal U) := by
  unfold wilsonGamma2 gamma2DriftAmb
  have hS3 : ContDiff ℝ 3 (wilsonActionAmb (N := N) β Λ) :=
    contDiff_wilsonActionAmb β Λ 3
  have hGam2 : ContDiff ℝ 2 (boxGammaAmb F_amb) := contDiff_boxGammaAmb hF (by norm_num)
  have hLang1 : ContDiff ℝ 1 (langevinAmb (wilsonActionAmb β Λ) F_amb) :=
    contDiff_langevinAmb hS3 hF (by norm_num)
  rw [wilsonLangevinOp_eq_amb β hGam2 (fun V => boxGamma_eq_amb (hF.of_le (by norm_num)) hExtF V) U,
    boxGammaBilin_eq_amb (hF.of_le (by norm_num)) hLang1 hExtF
      (fun V => wilsonLangevinOp_eq_amb β (hF.of_le (by norm_num)) hExtF V) U]

/-- **Volume-Uniform Pointwise Bakry–Émery Curvature Positivity** for 4D `SU(N)` Wilson lattice
    gauge theory: for every `N ≥ 2`, `Λ : SymmetricBox`, `β ≥ 0`, and `F ∈ IsBoxC3`:
    `(N / 4 - 12 β / N) * boxGamma N Λ F U ≤ wilsonGamma2 β Λ F U` (strictly positive on `0 ≤ β < N² / 48`). -/
theorem wilsonGamma2_ge_bakry_emery {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ) (hβ : 0 ≤ β)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : IsBoxC3 N Λ F) (U : FiniteBoxConfig N Λ) :
    ((N : ℝ) / 4 - 12 * β / (N : ℝ)) * boxGamma N Λ F U ≤ wilsonGamma2 β Λ F U := by
  rcases hF with ⟨F_amb, hF3, hExtF⟩
  have hS3 : ContDiff ℝ 3 (wilsonActionAmb (N := N) β Λ) :=
    contDiff_wilsonActionAmb β Λ 3
  rw [wilsonGamma2_eq_amb β hF3 hExtF U,
    boxGamma_eq_amb (hF3.of_le (by norm_num)) hExtF U,
    gamma2DriftAmb_eq_add_hessian hS3 hF3 (boxMatrixVal U)]
  have hricci := boxGamma2Amb_ge_ricci (by omega) hF3 (boxMatrixVal U)
  let c : Λ.boxLinks → GellMannIndex N → ℝ := fun l a =>
    boxLeftDerivAmb l a F_amb (boxMatrixVal U)
  let X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ := fun l =>
    ∑ a : GellMannIndex N, c l a • gellMann N a
  have hX : ∀ l, LoopEquations.IsInsuN (X l) := fun l =>
    isInsuN_sum_real_smul Finset.univ (c l) (gellMann N) (fun a _ => gellMann_isInsuN N a)
  have hbilin := wilsonActionHessian_eq_amb_bilinear β Λ U c
  have hhess_bound := abs_wilsonActionHessian_le Λ β hβ U X hX
  have hnorm : ∑ l : Λ.boxLinks, g1NormSq (X l) = boxGammaAmb F_amb (boxMatrixVal U) := by
    unfold boxGammaAmb boxGammaBilinAmb
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [g1NormSq_sum_gellMann (c l)]
    exact Finset.sum_congr rfl fun a _ => sq _
  rw [hnorm] at hhess_bound
  have hneg : -((12 * β / (N : ℝ)) * boxGammaAmb F_amb (boxMatrixVal U)) ≤
      wilsonActionHessian β Λ U X := (abs_le.mp hhess_bound).1
  rw [hbilin] at hneg
  linarith

/-! ### Gibbs Integration by Parts & Lichnerowicz Bound via `box_haar_integration_by_parts` -/

lemma continuous_boxMatrixVal {N : ℕ} {Λ : SymmetricBox} :
    Continuous (boxMatrixVal (N := N) (Λ := Λ)) := by
  refine continuous_pi fun l => ?_
  have h1 : Continuous (fun U : FiniteBoxConfig N Λ => U l) := continuous_apply l
  have h2 : Continuous (fun g : SUN N => (g.1 : Fin N → Fin N → ℂ)) := continuous_subtype_val
  exact h2.comp h1

/-- Continuity of a box function possessing an ambient `C⁰` extension. -/
lemma continuous_of_amb {N : ℕ} {Λ : SymmetricBox}
    {F : FiniteBoxConfig N Λ → ℝ} {F_amb : BoxMatSpace Λ.boxLinks N → ℝ}
    (hcont : Continuous F_amb) (hExt : ∀ U, F U = F_amb (boxMatrixVal U)) :
    Continuous F := by
  have heq : F = fun U => F_amb (boxMatrixVal U) := funext hExt
  rw [heq]
  exact hcont.comp continuous_boxMatrixVal

/-- Real-valued Haar integrability of any continuous function on `FiniteBoxConfig N Λ`. -/
lemma integrable_real_of_continuous_box {N : ℕ} {E : Finset Link}
    {f : SUNHaar.FiniteGaugeConfig N E → ℝ} (hf : Continuous f) :
    Integrable f (SUNHaar.finiteLatticeHaarMeasure N E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Real-valued single-link Gibbs integration by parts on `FiniteBoxConfig N Λ`,
    derived directly from `MultiLinkLoopEq.box_haar_integration_by_parts`. -/
theorem integral_boxWilsonWeight_mul_boxDeriv_mul {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (l : Λ.boxLinks) (a : GellMannIndex N)
    {G H : FiniteBoxConfig N Λ → ℝ}
    {G_amb H_amb : BoxMatSpace Λ.boxLinks N → ℝ}
    (hG : ContDiff ℝ 1 G_amb) (hH : ContDiff ℝ 1 H_amb)
    (hExtG : ∀ U, G U = G_amb (boxMatrixVal U))
    (hExtH : ∀ U, H U = H_amb (boxMatrixVal U)) :
    ∫ U : FiniteBoxConfig N Λ,
      boxWilsonWeight β Λ U * (boxDeriv Λ l a G U * H U)
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
    -∫ U : FiniteBoxConfig N Λ,
      boxWilsonWeight β Λ U *
        (G U * (boxDeriv Λ l a H U - boxDeriv Λ l a (wilsonActionBox β Λ) U * H U))
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
  have hS1 : ContDiff ℝ 1 (wilsonActionAmb (N := N) β Λ) :=
    contDiff_wilsonActionAmb β Λ 1
  have hSext : ∀ U : FiniteBoxConfig N Λ,
      wilsonActionBox β Λ U = wilsonActionAmb β Λ (boxMatrixVal U) := fun U =>
    (wilsonActionAmb_boxMatrixVal β Λ U).symm
  let Φ : FiniteBoxConfig N Λ → ℂ := fun U =>
    ((boxWilsonWeight β Λ U * (G U * H U) : ℝ) : ℂ)
  let DΦ_real : FiniteBoxConfig N Λ → ℝ := fun U =>
    boxWilsonWeight β Λ U * (boxDeriv Λ l a G U * H U) +
    boxWilsonWeight β Λ U *
      (G U * (boxDeriv Λ l a H U - boxDeriv Λ l a (wilsonActionBox β Λ) U * H U))
  let DΦ : FiniteBoxConfig N Λ → ℂ := fun U => (DΦ_real U : ℂ)
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) := continuous_boxWilsonWeight β Λ
  have hG_cont : Continuous G := continuous_of_amb hG.continuous hExtG
  have hH_cont : Continuous H := continuous_of_amb hH.continuous hExtH
  have hDG_cont : Continuous (boxDeriv Λ l a G) :=
    continuous_of_amb (contDiff_boxLeftDerivAmb l a hG (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxDeriv_eq_amb l a hG hExtG U)
  have hDH_cont : Continuous (boxDeriv Λ l a H) :=
    continuous_of_amb (contDiff_boxLeftDerivAmb l a hH (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxDeriv_eq_amb l a hH hExtH U)
  have hDS_cont : Continuous (boxDeriv Λ l a (wilsonActionBox β Λ)) :=
    continuous_of_amb (contDiff_boxLeftDerivAmb l a hS1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxDeriv_eq_amb l a hS1 hSext U)
  have hΦ_cont : Continuous Φ :=
    Complex.continuous_ofReal.comp (hw_cont.mul (hG_cont.mul hH_cont))
  have hDΦ_real_cont : Continuous DΦ_real :=
    (hw_cont.mul (hDG_cont.mul hH_cont)).add
      (hw_cont.mul (hG_cont.mul (hDH_cont.sub (hDS_cont.mul hH_cont))))
  have hDΦ_cont : Continuous DΦ := Complex.continuous_ofReal.comp hDΦ_real_cont
  have hzero : ∫ U : FiniteBoxConfig N Λ, DΦ U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0 := by
    refine box_haar_integration_by_parts l (gellMann N a) (gellMann_isInsuN N a) Φ DΦ
      hΦ_cont hDΦ_cont fun U => ?_
    have hdG : HasDerivAt
        (fun t : ℝ => G (perturbLink U l
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (boxDeriv Λ l a G U) 0 := by
      rw [boxDeriv_eq_amb l a hG hExtG U]
      exact hasDerivAt_perturbLink_of_amb l a hG hExtG U
    have hdH : HasDerivAt
        (fun t : ℝ => H (perturbLink U l
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (boxDeriv Λ l a H U) 0 := by
      rw [boxDeriv_eq_amb l a hH hExtH U]
      exact hasDerivAt_perturbLink_of_amb l a hH hExtH U
    have hdS : HasDerivAt
        (fun t : ℝ => wilsonActionBox β Λ (perturbLink U l
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (boxDeriv Λ l a (wilsonActionBox β Λ) U) 0 := by
      rw [boxDeriv_eq_amb l a hS1 hSext U]
      exact hasDerivAt_perturbLink_of_amb l a hS1 hSext U
    have hdW : HasDerivAt
        (fun t : ℝ => boxWilsonWeight β Λ (perturbLink U l
          (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) t)))
        (-(boxDeriv Λ l a (wilsonActionBox β Λ) U) * boxWilsonWeight β Λ U) 0 := by
      have h := hdS.fun_neg.exp
      have hval : Real.exp (-wilsonActionBox β Λ
          (perturbLink U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0))) *
          -(boxDeriv Λ l a (wilsonActionBox β Λ) U) =
          -(boxDeriv Λ l a (wilsonActionBox β Λ) U) * boxWilsonWeight β Λ U := by
        simp only [MultiLinkLoopEq.expSU_zero, perturbLink_one, boxWilsonWeight, wilsonActionBox]
        ring
      rw [hval] at h
      exact h
    have hdR := hdW.fun_mul (hdG.fun_mul hdH)
    have hRval :
        -(boxDeriv Λ l a (wilsonActionBox β Λ) U) * boxWilsonWeight β Λ U *
          (G (perturbLink U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
           H (perturbLink U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0))) +
        boxWilsonWeight β Λ (perturbLink U l
            (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
          (boxDeriv Λ l a G U *
             H (perturbLink U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) +
           G (perturbLink U l (LatticeSchwingerDyson.expSU (gellMann N a) (gellMann_isInsuN N a) 0)) *
             boxDeriv Λ l a H U) = DΦ_real U := by
      simp only [MultiLinkLoopEq.expSU_zero, perturbLink_one, DΦ_real]
      ring
    rw [hRval] at hdR
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hdR
  have hint_DΦ : Integrable DΦ (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_of_continuous_finiteLinks (E := Λ.boxLinks) hDΦ_cont
  have hre : ∫ U : FiniteBoxConfig N Λ, DΦ_real U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0 := by
    have h := integral_re hint_DΦ
    change ∫ U : FiniteBoxConfig N Λ, DΦ_real U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
      (∫ U : FiniteBoxConfig N Λ, DΦ U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))).re at h
    rw [h, hzero, Complex.zero_re]
  have hint1 : Integrable (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U * (boxDeriv Λ l a G U * H U))
      (Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks) (hw_cont.mul (hDG_cont.mul hH_cont))
  have hint2 : Integrable (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U *
        (G U * (boxDeriv Λ l a H U - boxDeriv Λ l a (wilsonActionBox β Λ) U * H U)))
      (Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks)
      (hw_cont.mul (hG_cont.mul (hDH_cont.sub (hDS_cont.mul hH_cont))))
  change ∫ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U * (boxDeriv Λ l a G U * H U) +
    boxWilsonWeight β Λ U *
      (G U * (boxDeriv Λ l a H U - boxDeriv Λ l a (wilsonActionBox β Λ) U * H U)))
    ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0 at hre
  rw [integral_add hint1 hint2] at hre
  linarith

/-- Symmetric Gibbs integration-by-parts identity for the 4D Wilson Langevin generator:
    `∫ w · Γ(H, G) dμ_Haar = - ∫ w · H · (L_{Λ,β} G) dμ_Haar`. -/
theorem integral_boxWilsonWeight_mul_boxGammaBilin {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {H G : FiniteBoxConfig N Λ → ℝ}
    {H_amb G_amb : BoxMatSpace Λ.boxLinks N → ℝ}
    (hH : ContDiff ℝ 1 H_amb) (hG : ContDiff ℝ 2 G_amb)
    (hExtH : ∀ U, H U = H_amb (boxMatrixVal U))
    (hExtG : ∀ U, G U = G_amb (boxMatrixVal U)) :
    ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGammaBilin N Λ H G U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
    -∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * (H U * wilsonLangevinOp β Λ G U)
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
  have hS1 : ContDiff ℝ 1 (wilsonActionAmb (N := N) β Λ) :=
    contDiff_wilsonActionAmb β Λ 1
  have hSext : ∀ U : FiniteBoxConfig N Λ,
      wilsonActionBox β Λ U = wilsonActionAmb β Λ (boxMatrixVal U) := fun U =>
    (wilsonActionAmb_boxMatrixVal β Λ U).symm
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) := continuous_boxWilsonWeight β Λ
  have hH_cont : Continuous H := continuous_of_amb hH.continuous hExtH
  have hG1 : ContDiff ℝ 1 G_amb := hG.of_le (by norm_num)
  have hDGa1 : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
      ContDiff ℝ 1 (boxLeftDerivAmb l a G_amb) := fun l a =>
    contDiff_boxLeftDerivAmb l a hG (by norm_num)
  have hterm_ibp : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
      ∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U * (boxDeriv Λ l a H U * boxDeriv Λ l a G U)
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
      -∫ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U *
          (H U * (boxDeriv Λ l a (boxDeriv Λ l a G) U -
            boxDeriv Λ l a (wilsonActionBox β Λ) U * boxDeriv Λ l a G U))
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := fun l a =>
    integral_boxWilsonWeight_mul_boxDeriv_mul β Λ l a hH (hDGa1 l a) hExtH
      (fun U => boxDeriv_eq_amb l a hG1 hExtG U)
  have hint_lhs : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
      Integrable (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U * (boxDeriv Λ l a H U * boxDeriv Λ l a G U))
        (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) := by
    intro l a
    have h1 := continuous_of_amb
      (contDiff_boxLeftDerivAmb l a hH (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxDeriv_eq_amb l a hH hExtH U)
    have h2 := continuous_of_amb (hDGa1 l a).continuous (fun U => boxDeriv_eq_amb l a hG1 hExtG U)
    exact integrable_real_of_continuous_box (E := Λ.boxLinks) (hw_cont.mul (h1.mul h2))
  have hint_rhs : ∀ (l : Λ.boxLinks) (a : GellMannIndex N),
      Integrable (fun U : FiniteBoxConfig N Λ =>
        boxWilsonWeight β Λ U *
          (H U * (boxDeriv Λ l a (boxDeriv Λ l a G) U -
            boxDeriv Λ l a (wilsonActionBox β Λ) U * boxDeriv Λ l a G U)))
        (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) := by
    intro l a
    have h1 := continuous_of_amb
      (contDiff_boxLeftDerivAmb l a (hDGa1 l a) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxDeriv_eq_amb l a (hDGa1 l a) (fun V => boxDeriv_eq_amb l a hG1 hExtG V) U)
    have h2 := continuous_of_amb
      (contDiff_boxLeftDerivAmb l a hS1 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxDeriv_eq_amb l a hS1 hSext U)
    have h3 := continuous_of_amb (hDGa1 l a).continuous (fun U => boxDeriv_eq_amb l a hG1 hExtG U)
    exact integrable_real_of_continuous_box (E := Λ.boxLinks)
      (hw_cont.mul (hH_cont.mul (h1.sub (h2.mul h3))))
  have hlhs_eq :
      (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * boxGammaBilin N Λ H G U) =
      fun U => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        boxWilsonWeight β Λ U * (boxDeriv Λ l a H U * boxDeriv Λ l a G U) := by
    funext U
    unfold boxGammaBilin
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
  have hrhs_eq :
      (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * (H U * wilsonLangevinOp β Λ G U)) =
      fun U => ∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        boxWilsonWeight β Λ U *
          (H U * (boxDeriv Λ l a (boxDeriv Λ l a G) U -
            boxDeriv Λ l a (wilsonActionBox β Λ) U * boxDeriv Λ l a G U)) := by
    funext U
    unfold wilsonLangevinOp boxLaplacian boxGammaBilin
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hlhs_eq, hrhs_eq]
  change ∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        boxWilsonWeight β Λ U * (boxDeriv Λ l a H U * boxDeriv Λ l a G U))
      ∂(SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) =
    -∫ U, (∑ l : Λ.boxLinks, ∑ a : GellMannIndex N,
        boxWilsonWeight β Λ U *
          (H U * (boxDeriv Λ l a (boxDeriv Λ l a G) U -
            boxDeriv Λ l a (wilsonActionBox β Λ) U * boxDeriv Λ l a G U)))
      ∂(SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks)
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_lhs l a]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => hint_rhs l a]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun a _ => hint_lhs l a,
    integral_finsetSum _ fun a _ => hint_rhs l a,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => hterm_ibp l a

/-- **Gibbs-Integrated Bochner Identity**:
    `∫ w · Γ₂^{Λ,β}(F) dμ_Haar = ∫ w · (L_{Λ,β} F)² dμ_Haar` for every `F ∈ IsBoxC3`. -/
theorem integral_boxWilsonWeight_mul_wilsonGamma2_eq {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : IsBoxC3 N Λ F) :
    ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * wilsonGamma2 β Λ F U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
    ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * (wilsonLangevinOp β Λ F U) ^ 2
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
  rcases hF with ⟨F_amb, hF3, hExtF⟩
  have hS3 : ContDiff ℝ 3 (wilsonActionAmb (N := N) β Λ) :=
    contDiff_wilsonActionAmb β Λ 3
  have hGam2 : ContDiff ℝ 2 (boxGammaAmb F_amb) := contDiff_boxGammaAmb hF3 (by norm_num)
  have hLang1 : ContDiff ℝ 1 (langevinAmb (wilsonActionAmb β Λ) F_amb) :=
    contDiff_langevinAmb hS3 hF3 (by norm_num)
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) := continuous_boxWilsonWeight β Λ
  have hPart1 : ∫ U : FiniteBoxConfig N Λ,
      boxWilsonWeight β Λ U * wilsonLangevinOp β Λ (boxGamma N Λ F) U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = 0 := by
    have h1 := integral_boxWilsonWeight_mul_boxGammaBilin β Λ (H := fun _ => (1 : ℝ))
      (G := boxGamma N Λ F) (H_amb := fun _ => (1 : ℝ)) (G_amb := boxGammaAmb F_amb)
      contDiff_const hGam2 (fun _ => rfl)
      (fun U => boxGamma_eq_amb (hF3.of_le (by norm_num)) hExtF U)
    have hzero_gam : ∀ U : FiniteBoxConfig N Λ, boxGammaBilin N Λ (fun _ => (1 : ℝ)) (boxGamma N Λ F) U = 0 := by
      intro U
      unfold boxGammaBilin
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun a _ => ?_
      have hd0 : boxDeriv Λ l a (fun _ => (1 : ℝ)) U = 0 := by
        unfold boxDeriv; simp
      rw [hd0, zero_mul]
    simp_rw [hzero_gam, mul_zero, integral_zero, one_mul] at h1
    linarith
  have hPart2 : ∫ U : FiniteBoxConfig N Λ,
      boxWilsonWeight β Λ U * boxGammaBilin N Λ F (wilsonLangevinOp β Λ F) U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) =
    -∫ U : FiniteBoxConfig N Λ,
      boxWilsonWeight β Λ U * (wilsonLangevinOp β Λ F U) ^ 2
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
    have hcomm : ∀ U : FiniteBoxConfig N Λ,
        boxGammaBilin N Λ F (wilsonLangevinOp β Λ F) U =
          boxGammaBilin N Λ (wilsonLangevinOp β Λ F) F U := by
      intro U; unfold boxGammaBilin
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    simp_rw [hcomm]
    have h2 := integral_boxWilsonWeight_mul_boxGammaBilin β Λ
      (H := wilsonLangevinOp β Λ F) (G := F)
      (H_amb := langevinAmb (wilsonActionAmb β Λ) F_amb) (G_amb := F_amb)
      hLang1 (hF3.of_le (by norm_num))
      (fun U => wilsonLangevinOp_eq_amb β (hF3.of_le (by norm_num)) hExtF U) hExtF
    have hsq : ∀ U : FiniteBoxConfig N Λ,
        boxWilsonWeight β Λ U * (wilsonLangevinOp β Λ F U * wilsonLangevinOp β Λ F U) =
        boxWilsonWeight β Λ U * (wilsonLangevinOp β Λ F U) ^ 2 := fun U => by rw [sq]
    simpa only [hsq] using h2
  have hint1 : Integrable (fun U : FiniteBoxConfig N Λ =>
      (1 / 2 : ℝ) * (boxWilsonWeight β Λ U * wilsonLangevinOp β Λ (boxGamma N Λ F) U))
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) := by
    have hc := continuous_of_amb
      (contDiff_langevinAmb (hS3.of_le (by norm_num)) hGam2 (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
      (fun U => wilsonLangevinOp_eq_amb β hGam2
        (fun V => boxGamma_eq_amb (hF3.of_le (by norm_num)) hExtF V) U)
    exact integrable_real_of_continuous_box (E := Λ.boxLinks) (continuous_const.mul (hw_cont.mul hc))
  have hint2 : Integrable (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U * boxGammaBilin N Λ F (wilsonLangevinOp β Λ F) U)
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) := by
    have hc := continuous_of_amb
      (contDiff_boxGammaBilinAmb (hF3.of_le (by norm_num)) hLang1
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      (fun U => boxGammaBilin_eq_amb (hF3.of_le (by norm_num)) hLang1 hExtF
        (fun V => wilsonLangevinOp_eq_amb β (hF3.of_le (by norm_num)) hExtF V) U)
    exact integrable_real_of_continuous_box (E := Λ.boxLinks) (hw_cont.mul hc)
  have hsplit : (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * wilsonGamma2 β Λ F U) =
      fun U => (1 / 2 : ℝ) * (boxWilsonWeight β Λ U * wilsonLangevinOp β Λ (boxGamma N Λ F) U) -
        boxWilsonWeight β Λ U * boxGammaBilin N Λ F (wilsonLangevinOp β Λ F) U := by
    funext U; unfold wilsonGamma2; ring
  rw [hsplit]
  change ∫ U, ((1 / 2 : ℝ) * (boxWilsonWeight β Λ U * wilsonLangevinOp β Λ (boxGamma N Λ F) U) -
        boxWilsonWeight β Λ U * boxGammaBilin N Λ F (wilsonLangevinOp β Λ F) U)
      ∂(SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) = _
  rw [integral_sub hint1 hint2, integral_const_mul]
  change (1 / 2 : ℝ) * ∫ U, boxWilsonWeight β Λ U * wilsonLangevinOp β Λ (boxGamma N Λ F) U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) -
    ∫ U, boxWilsonWeight β Λ U * boxGammaBilin N Λ F (wilsonLangevinOp β Λ F) U
      ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) = _
  rw [hPart1, hPart2]
  ring

/-- Real part of `boxWilsonExpectation` for a real-valued box observable lifted via `restrictBox`. -/
lemma re_boxWilsonExpectation_ofReal {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (g : FiniteBoxConfig N Λ → ℝ) :
    (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => (g (restrictBox V) : ℂ))).re =
    (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
      ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * g U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
  unfold boxWilsonExpectation
  have hint :
      (∫ U : FiniteBoxConfig N Λ,
        ((boxWilsonWeight β Λ U : ℂ) * (g (restrictBox (extendBoxConfig U)) : ℂ))
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) =
      ((∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * g U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) : ℝ) : ℂ) := by
    simp_rw [restrictBox_extendBoxConfig, ← Complex.ofReal_mul]
    exact integral_ofReal
  rw [hint, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Gibbs-Integrated Lichnerowicz Inequality** for the 4D `SU(N)` Wilson measure:
    `((N / 4) - 12 β / N) * E_{Λ,β}[Γ(F)] ≤ E_{Λ,β}[(L_{Λ,β} F)²]`. -/
theorem gibbs_lichnerowicz_ineq {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ) (hβ : 0 ≤ β)
    {F : FiniteBoxConfig N Λ → ℝ} (hF : IsBoxC3 N Λ F) :
    ((N : ℝ) / 4 - 12 * β / (N : ℝ)) *
      (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun V => (boxGamma N Λ F (restrictBox V) : ℂ))).re ≤
    (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
      (fun V => ((wilsonLangevinOp β Λ F (restrictBox V)) ^ 2 : ℂ))).re := by
  simp_rw [← Complex.ofReal_pow]
  rw [re_boxWilsonExpectation_ofReal β Λ (boxGamma N Λ F),
    re_boxWilsonExpectation_ofReal β Λ (fun U => (wilsonLangevinOp β Λ F U) ^ 2)]
  have hZpos : 0 < boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ :=
    SUNHaar.wilsonPartitionFunction_pos (N := N) (Λ := Λ.boxLinks) β Λ.boxPlaquettes
  have hZinv_nn : 0 ≤ (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ :=
    inv_nonneg.mpr hZpos.le
  rcases hF with ⟨F_amb, hF3, hExtF⟩
  have hS3 : ContDiff ℝ 3 (wilsonActionAmb (N := N) β Λ) :=
    contDiff_wilsonActionAmb β Λ 3
  have hw_cont : Continuous (boxWilsonWeight (N := N) β Λ) := continuous_boxWilsonWeight β Λ
  have hGam_cont : Continuous (boxGamma N Λ F) :=
    continuous_of_amb (contDiff_boxGammaAmb hF3 (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 3)).continuous
      (fun U => boxGamma_eq_amb (hF3.of_le (by norm_num)) hExtF U)
  have hGam2_cont : Continuous (wilsonGamma2 β Λ F) := by
    have hGam2 : ContDiff ℝ 2 (boxGammaAmb F_amb) := contDiff_boxGammaAmb hF3 (by norm_num)
    have hLang1 : ContDiff ℝ 1 (langevinAmb (wilsonActionAmb β Λ) F_amb) :=
      contDiff_langevinAmb hS3 hF3 (by norm_num)
    have hc1 := (contDiff_langevinAmb (hS3.of_le (by norm_num)) hGam2
      (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
    have hc2 := (contDiff_boxGammaBilinAmb (hF3.of_le (by norm_num)) hLang1
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    exact continuous_of_amb ((continuous_const.mul hc1).sub hc2)
      (fun U => wilsonGamma2_eq_amb β hF3 hExtF U)
  have hint_gam : Integrable (fun U : FiniteBoxConfig N Λ =>
      ((N : ℝ) / 4 - 12 * β / (N : ℝ)) * (boxWilsonWeight β Λ U * boxGamma N Λ F U))
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks)
      (continuous_const.mul (hw_cont.mul hGam_cont))
  have hint_gam2 : Integrable (fun U : FiniteBoxConfig N Λ =>
      boxWilsonWeight β Λ U * wilsonGamma2 β Λ F U)
      (SUNHaar.finiteLatticeHaarMeasure N Λ.boxLinks) :=
    integrable_real_of_continuous_box (E := Λ.boxLinks) (hw_cont.mul hGam2_cont)
  have hmono :
      ((N : ℝ) / 4 - 12 * β / (N : ℝ)) *
        ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGamma N Λ F U
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) ≤
      ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * wilsonGamma2 β Λ F U
        ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) := by
    rw [← integral_const_mul]
    refine integral_mono hint_gam hint_gam2 fun U => ?_
    have hpt := wilsonGamma2_ge_bakry_emery hN Λ β hβ ⟨F_amb, hF3, hExtF⟩ U
    have hw_nn : 0 ≤ boxWilsonWeight β Λ U := (Real.exp_pos _).le
    calc ((N : ℝ) / 4 - 12 * β / (N : ℝ)) * (boxWilsonWeight β Λ U * boxGamma N Λ F U)
        = boxWilsonWeight β Λ U * (((N : ℝ) / 4 - 12 * β / (N : ℝ)) * boxGamma N Λ F U) := by ring
      _ ≤ boxWilsonWeight β Λ U * wilsonGamma2 β Λ F U := mul_le_mul_of_nonneg_left hpt hw_nn
  rw [integral_boxWilsonWeight_mul_wilsonGamma2_eq β Λ ⟨F_amb, hF3, hExtF⟩] at hmono
  calc ((N : ℝ) / 4 - 12 * β / (N : ℝ)) *
        ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
          ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGamma N Λ F U
            ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)))
      = (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        (((N : ℝ) / 4 - 12 * β / (N : ℝ)) *
          ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * boxGamma N Λ F U
            ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))) := by ring
    _ ≤ (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ)⁻¹ *
        ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * (wilsonLangevinOp β Λ F U) ^ 2
          ∂(Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)) :=
      mul_le_mul_of_nonneg_left hmono hZinv_nn

/-! ## 6. Exact Explicit `π`-Flux Failure Witness (`β > N² / 12`) -/

/-- Explicit diagonal `π`-flux matrix `Z_N = diag(-1, -1, 1, ..., 1) ∈ SU(N)`. -/
def piFluxMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i : Fin N => if i.val < 2 then (-1 : ℂ) else 1)

lemma piFluxMat_star (N : ℕ) : star (piFluxMat N) = piFluxMat N := by
  ext i j
  simp only [piFluxMat, Matrix.star_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

lemma piFluxMat_mul_self (N : ℕ) : piFluxMat N * piFluxMat N = 1 := by
  unfold piFluxMat
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp
  · simp [hij]

lemma piFluxMat_det {N : ℕ} (hN : 2 ≤ N) : (piFluxMat N).det = 1 := by
  unfold piFluxMat
  rw [Matrix.det_diagonal]
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  rw [Fintype.prod_eq_mul i0 i1 h01]
  · simp [i0, i1]
  · intro i hi
    have hge : ¬ (i.val < 2) := by
      intro hlt
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h0 | h1
      · exact hi.1 (Fin.ext h0)
      · exact hi.2 (Fin.ext h1)
    simp [hge]

lemma piFluxMat_mem_specialUnitaryGroup {N : ℕ} (hN : 2 ≤ N) :
    piFluxMat N ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, piFluxMat_det hN⟩
  rw [Matrix.mem_unitaryGroup_iff, piFluxMat_star, piFluxMat_mul_self]

/-- The `π`-flux matrix `Z_N = diag(-1, -1, 1, ..., 1)` as an element of `SU(N)`. -/
def piFluxSUN {N : ℕ} (hN : 2 ≤ N) : SUN N :=
  ⟨piFluxMat N, piFluxMat_mem_specialUnitaryGroup hN⟩

lemma piFluxSUN_mul_self {N : ℕ} (hN : 2 ≤ N) : piFluxSUN hN * piFluxSUN hN = 1 :=
  Subtype.ext (piFluxMat_mul_self N)

lemma piFluxSUN_inv {N : ℕ} (hN : 2 ≤ N) : (piFluxSUN hN)⁻¹ = piFluxSUN hN :=
  Subtype.ext (piFluxMat_star N)

/-- Integer phase `∑_{ν < l.dir} l.site ν` generating the uniform `π`-flux background. -/
def linkPhase (l : Link) : ℤ :=
  ∑ ν : Fin 4, if ν < l.dir then l.site ν else 0

/-- Group homomorphism `(ℤ, +) → {1, Z_N} ⊆ SU(N)` sending `k` to `Z_N^k`. -/
def powPiFlux {N : ℕ} (hN : 2 ≤ N) (k : ℤ) : SUN N :=
  if Even k then 1 else piFluxSUN hN

lemma powPiFlux_add {N : ℕ} (hN : 2 ≤ N) (a b : ℤ) :
    powPiFlux hN (a + b) = powPiFlux hN a * powPiFlux hN b := by
  unfold powPiFlux
  by_cases ha : Even a <;> by_cases hb : Even b
  · have hab : Even (a + b) := ha.add hb
    simp [ha, hb, hab]
  · have hab : ¬ Even (a + b) := by
      rw [Int.even_add]; simp [ha, hb]
    simp [ha, hb, hab]
  · have hab : ¬ Even (a + b) := by
      rw [Int.even_add]; simp [ha, hb]
    simp [ha, hb, hab]
  · have hab : Even (a + b) := by
      rw [Int.even_add]; simp [ha, hb]
    simp [ha, hb, hab, piFluxSUN_mul_self hN]

lemma powPiFlux_inv {N : ℕ} (hN : 2 ≤ N) (a : ℤ) :
    (powPiFlux hN a)⁻¹ = powPiFlux hN (-a) := by
  unfold powPiFlux
  by_cases ha : Even a
  · simp [ha]
  · simp [ha, piFluxSUN_inv hN]

/-- Explicit uniform `π`-flux configuration `U^{π-flux}_{(x, μ)} = Z_N^{∑_{ν < μ} x_ν}` on `Λ`. -/
def piFluxConfig {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) : FiniteBoxConfig N Λ :=
  fun l => powPiFlux hN (linkPhase l.1)

/-- Every elementary plaquette `p ∈ Λ.boxPlaquettes` has exact holonomy `Z_N` under `piFluxConfig`. -/
theorem plaquetteHolonomy_piFluxConfig {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (p : Plaquette) (hp : p ∈ Λ.boxPlaquettes) :
    plaquetteHolonomy (extendBoxConfig (piFluxConfig hN Λ)) p = piFluxSUN hN := by
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hp
  have hlt : p.dir1 < p.dir2 := dir1_lt_dir2_of_mem_boxPlaquettes hp
  unfold plaquetteHolonomy extendBoxConfig
  simp only [hl1, hl2, hl3, hl4, ↓reduceDIte, piFluxConfig]
  rw [powPiFlux_inv, powPiFlux_inv, ← powPiFlux_add, ← powPiFlux_add, ← powPiFlux_add]
  have hph3 : linkPhase ⟨shiftSite p.site p.dir2, p.dir1⟩ = linkPhase ⟨p.site, p.dir1⟩ := by
    unfold linkPhase
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with hν
    · have hne : ν ≠ p.dir2 := ne_of_lt (lt_trans hν hlt)
      simp [shiftSite, unitStep, hne]
    · rfl
  have hph24 : linkPhase ⟨shiftSite p.site p.dir1, p.dir2⟩ - linkPhase ⟨p.site, p.dir2⟩ = 1 := by
    unfold linkPhase
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ ν : Fin 4,
        (if ν < p.dir2 then shiftSite p.site p.dir1 ν else 0) -
          (if ν < p.dir2 then p.site ν else 0) =
        if ν = p.dir1 then 1 else 0 := by
      intro ν
      by_cases hν : ν = p.dir1
      · subst hν; simp [hlt, shiftSite, unitStep]
      · split_ifs <;> simp [shiftSite, unitStep, hν]
    simp_rw [hpt]
    simp
  have hsum : linkPhase ⟨p.site, p.dir1⟩ + linkPhase ⟨shiftSite p.site p.dir1, p.dir2⟩ +
      -linkPhase ⟨shiftSite p.site p.dir2, p.dir1⟩ + -linkPhase ⟨p.site, p.dir2⟩ = 1 := by
    rw [hph3]; linarith
  rw [hsum]
  unfold powPiFlux
  have hodd : ¬ Even (1 : ℤ) := by decide
  simp [hodd]

/-- The origin temporal link `l₀ = ((0, 0, 0, 0), 0)`. -/
def originLink : Link := ⟨fun _ => 0, 0⟩

lemma zero_site_mem_boxSites (Λ : SymmetricBox) : (fun _ : Fin 4 => (0 : ℤ)) ∈ Λ.boxSites := by
  unfold SymmetricBox.boxSites
  rw [Fintype.mem_piFinset]
  intro μ
  split_ifs <;> simp only [Finset.mem_Icc] <;> constructor <;> omega

lemma unitStep_mem_boxSites (Λ : SymmetricBox) (μ : Fin 4) : unitStep μ ∈ Λ.boxSites := by
  unfold SymmetricBox.boxSites
  rw [Fintype.mem_piFinset]
  intro ν
  have hLs := Λ.hLs
  have hLt := Λ.hLt
  unfold unitStep
  split_ifs <;> simp only [Finset.mem_Icc] <;> constructor <;> omega

lemma neg_unitStep_mem_boxSites (Λ : SymmetricBox) (μ : Fin 4) :
    (fun ν => -unitStep μ ν) ∈ Λ.boxSites := by
  unfold SymmetricBox.boxSites
  rw [Fintype.mem_piFinset]
  intro ν
  have hLs := Λ.hLs
  have hLt := Λ.hLt
  unfold unitStep
  split_ifs <;> simp only [Finset.mem_Icc] <;> constructor <;> omega

lemma originLink_mem_boxLinks (Λ : SymmetricBox) : originLink ∈ Λ.boxLinks := by
  rw [mem_boxLinks_iff]
  refine ⟨zero_site_mem_boxSites Λ, ?_⟩
  have hsh : shiftSite (fun _ : Fin 4 => (0 : ℤ)) 0 = unitStep 0 := by
    funext ν; simp [shiftSite]
  dsimp only [originLink]
  rw [hsh]
  exact unitStep_mem_boxSites Λ 0

/-- On every `SymmetricBox` (even minimal `Ls = Lt = 1`), the origin link `l₀ = (0, 0)` touches
    all `6` surrounding 4D plaquettes inside `Λ.boxPlaquettes`. -/
theorem card_touchingPlaquettes_originLink (Λ : SymmetricBox) :
    (touchingPlaquettes Λ originLink).card = 6 := by
  have hle := card_touchingPlaquettes_le_six Λ originLink
  let originPlaq : {ν : Fin 4 // ν ≠ 0} × Bool → Plaquette := fun q =>
    if q.2 then
      ⟨fun _ => 0, 0, q.1.1, q.1.2.symm⟩
    else
      ⟨fun ρ => -unitStep q.1.1 ρ, 0, q.1.1, q.1.2.symm⟩
  have hinj : Function.Injective originPlaq := by
    intro q1 q2 heq
    have hdir2 : q1.1.1 = q2.1.1 := by
      have h := congrArg Plaquette.dir2 heq
      dsimp only [originPlaq] at h
      split_ifs at h <;> exact h
    have hν : q1.1 = q2.1 := Subtype.ext hdir2
    have hb : q1.2 = q2.2 := by
      have hs := congrFun (congrArg Plaquette.site heq) q1.1.1
      dsimp only [originPlaq] at hs
      cases hb1 : q1.2 <;> cases hb2 : q2.2
      · rfl
      · simp [hb1, hb2, unitStep] at hs
      · simp [hb1, hb2, hdir2, unitStep] at hs
      · rfl
    exact Prod.ext hν hb
  have hsub : Finset.univ.image originPlaq ⊆ touchingPlaquettes Λ originLink := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨⟨ν, hν⟩, b⟩, _, rfl⟩
    have hlt : (0 : Fin 4) < ν := Fin.pos_of_ne_zero hν
    have hLs := Λ.hLs
    have hLt := Λ.hLt
    rw [touchingPlaquettes, Finset.mem_filter]
    cases b
    · -- Negative plaquette `(-e_ν, 0, ν)`
      refine ⟨?_, ?_⟩
      · unfold SymmetricBox.boxPlaquettes
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨(fun ρ => -unitStep ν ρ, ⟨(0, ν), hlt⟩),
            Finset.mem_product.mpr ⟨neg_unitStep_mem_boxSites Λ ν, Finset.mem_univ _⟩, rfl⟩,
          ?_, ?_, ?_⟩
        · unfold SymmetricBox.boxSites
          rw [Fintype.mem_piFinset]
          intro ρ
          dsimp only [originPlaq, shiftSite, unitStep]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hρ0 : ρ = 0
          · subst hρ0
            have h0ν : (0 : Fin 4) ≠ ν := hν.symm
            simp only [h0ν, ↓reduceIte, Finset.mem_Icc]
            omega
          · by_cases hρν : ρ = ν
            · subst hρν
              simp only [hρ0, ↓reduceIte, Finset.mem_Icc]
              omega
            · simp only [hρ0, hρν, ↓reduceIte, Finset.mem_Icc]
              omega
        · have hs : shiftSite (fun ρ => -unitStep ν ρ) ν = fun _ => 0 := by
            funext ρ; simp [shiftSite]
          simpa [originPlaq, hs] using zero_site_mem_boxSites Λ
        · have hs : shiftSite (shiftSite (fun ρ => -unitStep ν ρ) 0) ν = unitStep 0 := by
            funext ρ; simp [shiftSite]
          simpa [originPlaq, hs] using unitStep_mem_boxSites Λ 0
      · unfold plaquetteTouchesLink originLink
        right; right; left
        have hs : shiftSite (fun ρ => -unitStep ν ρ) ν = fun _ => 0 := by
          funext ρ; simp [shiftSite]
        simp [originPlaq, hs]
    · -- Positive plaquette `(0, 0, ν)`
      refine ⟨?_, ?_⟩
      · unfold SymmetricBox.boxPlaquettes
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨(fun _ => 0, ⟨(0, ν), hlt⟩),
            Finset.mem_product.mpr ⟨zero_site_mem_boxSites Λ, Finset.mem_univ _⟩, rfl⟩,
          ?_, ?_, ?_⟩
        · have hs : shiftSite (fun _ : Fin 4 => (0 : ℤ)) 0 = unitStep 0 := by
            funext ρ; simp [shiftSite]
          simpa [originPlaq, hs] using unitStep_mem_boxSites Λ 0
        · have hs : shiftSite (fun _ : Fin 4 => (0 : ℤ)) ν = unitStep ν := by
            funext ρ; simp [shiftSite]
          simpa [originPlaq, hs] using unitStep_mem_boxSites Λ ν
        · unfold SymmetricBox.boxSites
          rw [Fintype.mem_piFinset]
          intro ρ
          dsimp only [originPlaq, shiftSite, unitStep]
          by_cases hρ0 : ρ = 0
          · subst hρ0
            have h0ν : (0 : Fin 4) ≠ ν := hν.symm
            simp only [h0ν, ↓reduceIte, Finset.mem_Icc]
            omega
          · by_cases hρν : ρ = ν
            · subst hρν
              simp only [hρ0, ↓reduceIte, Finset.mem_Icc]
              omega
            · simp only [hρ0, hρν, ↓reduceIte, Finset.mem_Icc]
              omega
      · unfold plaquetteTouchesLink originLink
        left
        simp [originPlaq]
  have hcard_img : (Finset.univ.image originPlaq).card = 6 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    decide
  have hge : 6 ≤ (touchingPlaquettes Λ originLink).card := by
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  omega

/-- The `(0, 1)` off-diagonal Gell-Mann generator `T_{(0,1)} = (i/2)(E_{01} + E_{10}) ∈ su(N)`. -/
def piFluxGen {N : ℕ} (hN : 2 ≤ N) : Matrix (Fin N) (Fin N) ℂ :=
  gellMann N (Sum.inl ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩)

lemma piFluxGen_isInsuN {N : ℕ} (hN : 2 ≤ N) : LoopEquations.IsInsuN (piFluxGen hN) :=
  gellMann_isInsuN N _

lemma piFluxMat_mul_piFluxGen {N : ℕ} (hN : 2 ≤ N) :
    piFluxMat N * piFluxGen hN = -piFluxGen hN := by
  have hlt : (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have hsym := gellMann_sym hlt
  change piFluxGen hN = _ at hsym
  rw [hsym]
  ext a b
  simp only [piFluxMat, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
  by_cases ha0 : a = ⟨0, by omega⟩
  · subst ha0; simp; split_ifs <;> simp
  · by_cases ha1 : a = ⟨1, by omega⟩
    · subst ha1; simp; split_ifs <;> simp
    · have h0 : ¬ (⟨0, by omega⟩ = a ∧ ⟨1, by omega⟩ = b) := fun h => ha0 h.1.symm
      have h1 : ¬ (⟨1, by omega⟩ = a ∧ ⟨0, by omega⟩ = b) := fun h => ha1 h.1.symm
      simp [h0, h1]

lemma piFluxGen_mul_piFluxMat {N : ℕ} (hN : 2 ≤ N) :
    piFluxGen hN * piFluxMat N = -piFluxGen hN := by
  have hlt : (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have hsym := gellMann_sym hlt
  change piFluxGen hN = _ at hsym
  rw [hsym]
  ext a b
  simp only [piFluxMat, Matrix.mul_diagonal, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hb0 : b = ⟨0, by omega⟩
  · subst hb0; simp
  · by_cases hb1 : b = ⟨1, by omega⟩
    · subst hb1; simp
    · have h0 : ¬ (⟨0, by omega⟩ = a ∧ ⟨1, by omega⟩ = b) := fun h => hb1 h.2.symm
      have h1 : ¬ (⟨1, by omega⟩ = a ∧ ⟨0, by omega⟩ = b) := fun h => hb0 h.2.symm
      simp [h0, h1]

lemma conj_powPiFlux_piFluxGen {N : ℕ} (hN : 2 ≤ N) (k : ℤ) :
    (powPiFlux hN k).1 * piFluxGen hN * ((powPiFlux hN k)⁻¹).1 = piFluxGen hN := by
  unfold powPiFlux
  split_ifs with hk
  · simp
  · change piFluxMat N * piFluxGen hN * ((piFluxSUN hN)⁻¹).1 = piFluxGen hN
    rw [piFluxSUN_inv hN]
    change piFluxMat N * piFluxGen hN * piFluxMat N = piFluxGen hN
    rw [piFluxMat_mul_piFluxGen hN, Matrix.neg_mul, piFluxGen_mul_piFluxMat hN, neg_neg]

lemma trace_piFluxGen_sq_mul_piFluxMat {N : ℕ} (hN : 2 ≤ N) :
    (Matrix.trace (piFluxGen hN * piFluxGen hN * piFluxMat N)).re = (1 / 2 : ℝ) := by
  rw [Matrix.mul_assoc, piFluxGen_mul_piFluxMat hN, Matrix.mul_neg, Matrix.trace_neg]
  unfold piFluxGen
  rw [trace_gellMann]
  simp
  norm_num

/-- Single-link tangent witness `X₀` supported on the origin link `l₀ = (0, 0)` along `T_{(0,1)}`. -/
def piFluxTangent {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) :
    Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ :=
  fun l => if l.1 = originLink then piFluxGen hN else 0

lemma piFluxTangent_isInsuN {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (l : Λ.boxLinks) :
    LoopEquations.IsInsuN (piFluxTangent hN Λ l) := by
  unfold piFluxTangent
  split_ifs
  · exact piFluxGen_isInsuN hN
  · exact isInsuN_zero

lemma sum_g1NormSq_piFluxTangent {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) :
    ∑ l : Λ.boxLinks, g1NormSq (piFluxTangent hN Λ l) = 1 := by
  let l₀ : Λ.boxLinks := ⟨originLink, originLink_mem_boxLinks Λ⟩
  rw [Finset.sum_eq_single l₀]
  · unfold piFluxTangent piFluxGen
    simp [l₀, g1NormSq_gellMann]
  · intro l _ hne
    have hval : l.1 ≠ originLink := fun h => hne (Subtype.ext h)
    simp [piFluxTangent, hval, g1NormSq_zero]
  · intro h; exact absurd (Finset.mem_univ l₀) h

/-- Every link value of `extendBoxConfig (piFluxConfig hN Λ)` is a `powPiFlux` element. -/
lemma extendBoxConfig_piFluxConfig_eq_pow {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (l : Link) :
    ∃ k : ℤ, extendBoxConfig (piFluxConfig hN Λ) l = powPiFlux hN k := by
  unfold extendBoxConfig
  split_ifs with hl
  · exact ⟨linkPhase l, rfl⟩
  · refine ⟨0, ?_⟩
    unfold powPiFlux; simp

/-- **Exact `π`-Flux Negative Hessian Evaluation**:
    `wilsonActionHessian β Λ (piFluxConfig hN Λ) (piFluxTangent hN Λ) = -(3 β / N)`
    on every `SymmetricBox` and for every `N ≥ 2`. -/
theorem wilsonActionHessian_piFlux {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ) :
    wilsonActionHessian β Λ (piFluxConfig hN Λ) (piFluxTangent hN Λ) = -(3 * β / (N : ℝ)) := by
  rw [wilsonActionHessian_eq_sum_plaq]
  have hvec : ∀ l : Link,
      extendBoxVec (piFluxTangent hN Λ) l = if l = originLink then piFluxGen hN else 0 := by
    intro l
    unfold extendBoxVec piFluxTangent
    by_cases heq : l = originLink
    · subst heq; simp [originLink_mem_boxLinks Λ]
    · split_ifs <;> simp
  have hconj : ∀ (U : SUN N), (∃ k : ℤ, U = powPiFlux hN k) →
      U.1 * piFluxGen hN * (U⁻¹).1 = piFluxGen hN := by
    rintro U ⟨k, rfl⟩
    exact conj_powPiFlux_piFluxGen hN k
  have hprod_pow : ∀ (p : Plaquette),
      ∃ k : ℤ, extendBoxConfig (piFluxConfig hN Λ) ⟨p.site, p.dir1⟩ *
        extendBoxConfig (piFluxConfig hN Λ) ⟨shiftSite p.site p.dir1, p.dir2⟩ *
        (extendBoxConfig (piFluxConfig hN Λ) ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹ =
        powPiFlux hN k := by
    intro p
    obtain ⟨k1, hk1⟩ := extendBoxConfig_piFluxConfig_eq_pow hN Λ ⟨p.site, p.dir1⟩
    obtain ⟨k2, hk2⟩ := extendBoxConfig_piFluxConfig_eq_pow hN Λ ⟨shiftSite p.site p.dir1, p.dir2⟩
    obtain ⟨k3, hk3⟩ := extendBoxConfig_piFluxConfig_eq_pow hN Λ ⟨shiftSite p.site p.dir2, p.dir1⟩
    refine ⟨k1 + k2 + -k3, ?_⟩
    rw [hk1, hk2, hk3, powPiFlux_inv, ← powPiFlux_add, ← powPiFlux_add]
  have hterm : ∀ p ∈ Λ.boxPlaquettes,
      (-((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (plaqHessKernel (piFluxConfig hN Λ) (piFluxTangent hN Λ) p *
          (plaquetteHolonomy (extendBoxConfig (piFluxConfig hN Λ)) p).1)).re) =
      if plaquetteTouchesLink p originLink then -(1 / (2 * (N : ℝ))) else 0 := by
    intro p hp
    have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct p
    have hUp := plaquetteHolonomy_piFluxConfig hN Λ p hp
    have hY1 : plaqPT1 (piFluxConfig hN Λ) (piFluxTangent hN Λ) p =
        if (⟨p.site, p.dir1⟩ : Link) = originLink then piFluxGen hN else 0 := hvec _
    have hY2 : plaqPT2 (piFluxConfig hN Λ) (piFluxTangent hN Λ) p =
        if (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) = originLink then piFluxGen hN else 0 := by
      unfold plaqPT2
      rw [hvec]
      split_ifs
      · exact hconj _ (extendBoxConfig_piFluxConfig_eq_pow hN Λ _)
      · simp
    have hY3 : plaqPT3 (piFluxConfig hN Λ) (piFluxTangent hN Λ) p =
        if (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) = originLink then -piFluxGen hN else 0 := by
      unfold plaqPT3
      dsimp only
      rw [hvec]
      split_ifs
      · rw [hconj _ (hprod_pow p)]
      · simp
    have hY4 : plaqPT4 (piFluxConfig hN Λ) (piFluxTangent hN Λ) p =
        if (⟨p.site, p.dir2⟩ : Link) = originLink then -piFluxGen hN else 0 := by
      unfold plaqPT4
      dsimp only
      rw [hvec, hUp]
      split_ifs
      · have hpi1 : piFluxSUN hN = powPiFlux hN 1 := by
          unfold powPiFlux
          have h1 : ¬ Even (1 : ℤ) := by decide
          simp [h1]
        rw [hconj (piFluxSUN hN) ⟨1, hpi1⟩]
      · simp
    by_cases ht : plaquetteTouchesLink p originLink
    · simp only [ht, ↓reduceIte]
      have hker : plaqHessKernel (piFluxConfig hN Λ) (piFluxTangent hN Λ) p =
          piFluxGen hN * piFluxGen hN := by
        unfold plaqHessKernel
        rw [hY1, hY2, hY3, hY4]
        rcases ht with hl1 | hl2 | hl3 | hl4
        · have e1 : (⟨p.site, p.dir1⟩ : Link) = originLink := hl1.symm
          have e2 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ≠ originLink := by
            rw [← e1]; exact h12.symm
          have e3 : (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ≠ originLink := by
            rw [← e1]; exact h13.symm
          have e4 : (⟨p.site, p.dir2⟩ : Link) ≠ originLink := by rw [← e1]; exact h14.symm
          simp [e1, e2, e3, e4]
        · have e2 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) = originLink := hl2.symm
          have e1 : (⟨p.site, p.dir1⟩ : Link) ≠ originLink := by rw [← e2]; exact h12
          have e3 : (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ≠ originLink := by
            rw [← e2]; exact h23.symm
          have e4 : (⟨p.site, p.dir2⟩ : Link) ≠ originLink := by rw [← e2]; exact h24.symm
          simp [e1, e2, e3, e4]
        · have e3 : (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) = originLink := hl3.symm
          have e1 : (⟨p.site, p.dir1⟩ : Link) ≠ originLink := by rw [← e3]; exact h13
          have e2 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ≠ originLink := by
            rw [← e3]; exact h23
          have e4 : (⟨p.site, p.dir2⟩ : Link) ≠ originLink := by rw [← e3]; exact h34.symm
          simp [e1, e2, e3, e4]
        · have e4 : (⟨p.site, p.dir2⟩ : Link) = originLink := hl4.symm
          have e1 : (⟨p.site, p.dir1⟩ : Link) ≠ originLink := by rw [← e4]; exact h14
          have e2 : (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ≠ originLink := by
            rw [← e4]; exact h24
          have e3 : (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ≠ originLink := by
            rw [← e4]; exact h34
          simp [e1, e2, e3, e4]
      rw [hker, hUp]
      change -((1 : ℝ) / (N : ℝ)) * (Matrix.trace (piFluxGen hN * piFluxGen hN * piFluxMat N)).re = _
      rw [trace_piFluxGen_sq_mul_piFluxMat hN]
      ring
    · simp only [ht, ↓reduceIte]
      unfold plaquetteTouchesLink at ht
      push Not at ht
      rcases ht with ⟨h1, h2, h3, h4⟩
      have hker : plaqHessKernel (piFluxConfig hN Λ) (piFluxTangent hN Λ) p = 0 := by
        unfold plaqHessKernel
        rw [hY1, hY2, hY3, hY4]
        simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]
      rw [hker, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  change β * ∑ _p ∈ touchingPlaquettes Λ originLink, (-(1 / (2 * (N : ℝ)))) = _
  rw [Finset.sum_const, card_touchingPlaquettes_originLink Λ, nsmul_eq_mul]
  push_cast
  ring

/-! ## 7. Canonical Gap Statement and Proof (`YM-W516`) -/

/-- **Gap YM-W516**: Sharp 4D Wilson Hessian bound `|Hess S_W| ≤ (12 β / N) ∑_l g₁(X_l)`,
    volume-uniform Bakry–Émery curvature positivity & Gibbs Lichnerowicz bound on `0 ≤ β < N² / 48`
    (with exact 't Hooft `N²` scaling, 1000×–2250× beyond `YM-S02`), and explicit `π`-flux
    breakdown witness showing `Ric + Hess S_W < 0` for all `β > N² / 12` on every `SymmetricBox`. -/
def Stmt_WilsonHessianAndBakryEmeryThreshold : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (Λ : SymmetricBox) (β : ℝ), 0 ≤ β →
    (∀ (U : FiniteBoxConfig N Λ) (X : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ),
      (∀ l, LoopEquations.IsInsuN (X l)) →
      |wilsonActionHessian β Λ U X| ≤
        (12 * β / (N : ℝ)) * ∑ l : Λ.boxLinks, g1NormSq (X l)) ∧
    (β < (N : ℝ) ^ 2 / 48 →
      ∀ (F : FiniteBoxConfig N Λ → ℝ), IsBoxC3 N Λ F →
        (∀ U : FiniteBoxConfig N Λ,
          ((N : ℝ) / 4 - 12 * β / (N : ℝ)) * boxGamma N Λ F U ≤
            wilsonGamma2 β Λ F U) ∧
        ((N : ℝ) / 4 - 12 * β / (N : ℝ)) *
          (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => (boxGamma N Λ F (restrictBox V) : ℂ))).re ≤
          (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun V => ((wilsonLangevinOp β Λ F (restrictBox V)) ^ 2 : ℂ))).re) ∧
    (∃ (U_pi : FiniteBoxConfig N Λ) (X₀ : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ),
      (∀ l, LoopEquations.IsInsuN (X₀ l)) ∧
      (∑ l : Λ.boxLinks, g1NormSq (X₀ l)) = 1 ∧
      wilsonActionHessian β Λ U_pi X₀ = -(3 * β / (N : ℝ)) ∧
      ((N : ℝ) ^ 2 / 12 < β →
        ((N : ℝ) / 4) * (∑ l : Λ.boxLinks, g1NormSq (X₀ l)) +
          wilsonActionHessian β Λ U_pi X₀ < 0))

theorem wilson_hessian_and_bakry_emery_threshold : Stmt_WilsonHessianAndBakryEmeryThreshold := by
  intro N hN Λ β hβ
  refine ⟨fun U X hX => abs_wilsonActionHessian_le Λ β hβ U X hX,
    fun _ F hF => ⟨fun U => wilsonGamma2_ge_bakry_emery hN Λ β hβ hF U,
      gibbs_lichnerowicz_ineq hN Λ β hβ hF⟩,
    ⟨piFluxConfig hN Λ, piFluxTangent hN Λ, piFluxTangent_isInsuN hN Λ,
      sum_g1NormSq_piFluxTangent hN Λ, wilsonActionHessian_piFlux hN Λ β, ?_⟩⟩
  intro hbig
  rw [sum_g1NormSq_piFluxTangent hN Λ, wilsonActionHessian_piFlux hN Λ β]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmul : (N : ℝ) ^ 2 < 12 * β := by linarith
  have hdiv : (N : ℝ) / 4 < 3 * β / (N : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hNpos]
    nlinarith
  linarith

end YangMillsMassGap.Research.WilsonHessianBakryEmery
