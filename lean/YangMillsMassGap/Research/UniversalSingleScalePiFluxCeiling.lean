import YangMillsMassGap.Defs
import YangMillsMassGap.V3Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.LatticeSchwingerDyson
import YangMillsMassGap.Research.MultiLinkLoopEq
import YangMillsMassGap.Research.ChatterjeeRecursion
import YangMillsMassGap.Research.BakryEmerySUN
import YangMillsMassGap.Research.WilsonHessianBakryEmery
import YangMillsMassGap.Research.BalabanLaplacian
import YangMillsMassGap.Research.CenterVortices
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Universal Hard Single-Scale Bakry–Émery Ceiling (`β = N² / 32`) & O'Neill Quotient No-Go (`YM-W820`)

Formalizes Blueprint 3 of Wave 7 `T10` establishing the irreducible single-scale Bakry–Émery
ceiling for 4D `SU(N)` (`N ≥ 2`) Wilson lattice gauge theory across both `SymmetricBox` and
`V3.PerTorusV3`:

1. **Maximal-Tree Axial Gauge Persistence & `Box(1, 1)` Failure at `β > N² / 18`**:
   - `WilsonHessianBakryEmery.piFluxConfig` already lies in complete maximal-tree axial gauge
     (`U_l = 1` on `boxAxialSpanningTree Λ := Λ.boxLinks.filter BalabanLaplacian.isAxialTreeLink`).
   - An explicit purely spatial checkerboard tangent mode `cbTangent` (vanishing on all of
     `boxAxialSpanningTree Λ` and all temporal links `dir = 0`, supported on `1 ≤ x₀ ≤ Lt`,
     `μ ∈ {1, 2}`) has exact `g₁`-norm squared `4 Lt Ls (2 Ls + 1)²` and exact closed-form
     4D Wilson Hessian
     `-(β / (2 N)) (16 - 3 / Lt - 12 / (2 Ls + 1)) ∑ g₁(X_cb)`.
   - On every `SymmetricBox` (already on minimal `Box(1, 1)`, where the factor is `-9 β / (2 N)`),
     `Ric + Hess S_W < 0` for all `β > N² / 18`, and for every `β > N² / 32` there exists a box
     `Λ : SymmetricBox` where `Ric + Hess S_W < 0` while respecting complete maximal-tree axial gauge.
2. **Exact Zero-Boundary-Loss `-8 β / N` Witness on `V3.PerTorusV3 Λ` (`β > N² / 32`)**:
   - On every anisotropic even periodic torus `V3.PerTorusV3 Λ`, the periodic `π`-flux background
     `perPiFluxConfig` and spatial checkerboard mode `perCbTangent` lie simultaneously in temporal
     axial gauge (`U_{x,0} = 1`, `X_{x,0} = 0`) and exact horizontal Coulomb/Landau gauge
     (`perCovDiv U X x = 0`), attaining exact Wilson Hessian `-8 β / N` times `∑ g₁(X)` and
     breaking `Ric + Hess S_W < 0` for every `β > N² / 32`.
3. **Genuine `ℤ_N` Center-Vortex Witness in Complete Maximal-Tree Axial Gauge**:
   - Using `CenterVortices.centerElement N _ (N / 2)`, the center-vortex background lies in
     complete maximal-tree axial gauge and yields the exact factor `cos(2π ⌊N/2⌋ / N)`
     (`-1` for even `N`, `-cos(π / N)` for odd `N`).
4. **Explicit Local Gauge-Invariant `SU(2)` `IsBoxC3` Observable Beating O'Neill Quotienting**:
   - At the single-link defect `U_{l*} = diag(e^{2πi/3}, e^{-2πi/3})` (`U_l = 1` elsewhere),
     the local 100% gauge-invariant `IsBoxC3` observable `F_loc = ∑_{p ∋ l*} s_p` satisfies
     exact `boxGamma2Amb F_loc = 567 / 32` and `Hess S_W[∇F_loc, ∇F_loc] ≤ -(603 / 64) β`,
     yielding `wilsonGamma2 β Λ F_loc U < 0` for every `β > 126 / 67` on every `SymmetricBox`
     (hence in particular for all `2 ≤ Λ.Ls`, `2 ≤ Λ.Lt`).
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap
open YangMillsMassGap.Research.ChatterjeeRecursion
open YangMillsMassGap.Research.BakryEmerySUN
open YangMillsMassGap.Research.MultiLinkLoopEq
open YangMillsMassGap.Research.WilsonHessianBakryEmery

namespace YangMillsMassGap.Research.UniversalSingleScalePiFluxCeiling

/-! ## 1. Maximal Axial Spanning Tree & Shared Scalar-Along-Generator Hessian Formula -/

/-- Maximal axial spanning tree inside `Λ.boxLinks`, matching `BalabanLaplacian.isAxialTreeLink`. -/
def boxAxialSpanningTree (Λ : SymmetricBox) : Finset Link :=
  Λ.boxLinks.filter BalabanLaplacian.isAxialTreeLink

/-- `piFluxConfig` already satisfies complete maximal-tree axial gauge (`U_l = 1` on `T_Λ`). -/
theorem piFluxConfig_eq_one_on_tree {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (l : Λ.boxLinks) (hl : l.1 ∈ boxAxialSpanningTree Λ) :
    piFluxConfig hN Λ l = 1 := by
  have htree : BalabanLaplacian.isAxialTreeLink l.1 := (Finset.mem_filter.mp hl).2
  have hphase : linkPhase l.1 = 0 := by
    unfold linkPhase
    refine Finset.sum_eq_zero fun ν _ => ?_
    split_ifs with hlt
    · exact htree ν hlt
    · rfl
  unfold piFluxConfig
  rw [hphase]
  unfold powPiFlux
  simp

lemma isInsuN_real_smul {N : ℕ} (r : ℝ) {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : LoopEquations.IsInsuN X) :
    LoopEquations.IsInsuN (r • X) := by
  constructor
  · rw [real_smul_eq_ofReal_smul, star_smul, Complex.star_def, Complex.conj_ofReal, hX.1,
      smul_neg, ← real_smul_eq_ofReal_smul]
  · rw [Matrix.trace_smul, hX.2, smul_zero]

lemma g1NormSq_real_smul {N : ℕ} (r : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) :
    g1NormSq (r • X) = r ^ 2 * g1NormSq X := by
  unfold g1NormSq
  rw [real_smul_eq_ofReal_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul]
  have hmul : (-2 : ℂ) * (((r : ℂ) * (r : ℂ)) * Matrix.trace (X * X)) =
      ((r ^ 2 : ℝ) : ℂ) * ((-2 : ℂ) * Matrix.trace (X * X)) := by
    push_cast
    ring
  rw [hmul, Complex.re_ofReal_mul]

/-- Discrete exterior derivative `(d₁ c)_p = c(l₁) + c(l₂) - c(l₃) - c(l₄)` on a plaquette `p`. -/
def plaqDiff (c : Link → ℝ) (p : Plaquette) : ℝ :=
  c ⟨p.site, p.dir1⟩ +
  c ⟨shiftSite p.site p.dir1, p.dir2⟩ -
  c ⟨shiftSite p.site p.dir2, p.dir1⟩ -
  c ⟨p.site, p.dir2⟩

lemma plaqHessKernel_scalar_commuting {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) (X₀ : Matrix (Fin N) (Fin N) ℂ) (c : Link → ℝ)
    (hcomm : ∀ l : Link,
      (extendBoxConfig U l).1 * X₀ * ((extendBoxConfig U l)⁻¹).1 = X₀)
    (p : Plaquette) (hp : p ∈ Λ.boxPlaquettes) :
    plaqHessKernel U (fun l => c l.1 • X₀) p =
      ((plaqDiff c p) ^ 2 : ℝ) • (X₀ * X₀) := by
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hp
  have hconj_mul : ∀ (A B : SUN N),
      (A.1 * X₀ * (A⁻¹).1 = X₀) → (B.1 * X₀ * (B⁻¹).1 = X₀) →
      (A * B).1 * X₀ * ((A * B)⁻¹).1 = X₀ := by
    intro A B hA hB
    calc (A * B).1 * X₀ * ((A * B)⁻¹).1
        = A.1 * (B.1 * X₀ * (B⁻¹).1) * (A⁻¹).1 := by
            rw [mul_inv_rev]; simp only [Submonoid.coe_mul, Matrix.mul_assoc]
      _ = A.1 * X₀ * (A⁻¹).1 := by rw [hB]
      _ = X₀ := hA
  have hconj_inv : ∀ (A : SUN N),
      (A.1 * X₀ * (A⁻¹).1 = X₀) →
      (A⁻¹).1 * X₀ * ((A⁻¹)⁻¹).1 = X₀ := by
    intro A hA
    rw [inv_inv]
    have hmul : (A⁻¹).1 * A.1 = 1 := by
      change (A⁻¹ * A).1 = 1; rw [inv_mul_cancel]; rfl
    calc (A⁻¹).1 * X₀ * A.1
        = (A⁻¹).1 * (A.1 * X₀ * (A⁻¹).1) * A.1 := by rw [hA]
      _ = ((A⁻¹).1 * A.1) * X₀ * ((A⁻¹).1 * A.1) := by simp only [Matrix.mul_assoc]
      _ = X₀ := by rw [hmul, Matrix.one_mul, Matrix.mul_one]
  have hconj_smul : ∀ (W : SUN N) (r : ℝ),
      (W.1 * X₀ * (W⁻¹).1 = X₀) →
      W.1 * (r • X₀) * (W⁻¹).1 = r • X₀ := by
    intro W r hW
    simp only [Matrix.mul_smul, Matrix.smul_mul, hW]
  have hW1 := hcomm ⟨p.site, p.dir1⟩
  have hW2 := hcomm ⟨shiftSite p.site p.dir1, p.dir2⟩
  have hW3 := hcomm ⟨shiftSite p.site p.dir2, p.dir1⟩
  have hW4 := hcomm ⟨p.site, p.dir2⟩
  have hW123 :
      (extendBoxConfig U ⟨p.site, p.dir1⟩ *
        extendBoxConfig U ⟨shiftSite p.site p.dir1, p.dir2⟩ *
        (extendBoxConfig U ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹).1 * X₀ *
      ((extendBoxConfig U ⟨p.site, p.dir1⟩ *
        extendBoxConfig U ⟨shiftSite p.site p.dir1, p.dir2⟩ *
        (extendBoxConfig U ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹)⁻¹).1 = X₀ :=
    hconj_mul _ _ (hconj_mul _ _ hW1 hW2) (hconj_inv _ hW3)
  have hW1234 :
      (plaquetteHolonomy (extendBoxConfig U) p).1 * X₀ *
      ((plaquetteHolonomy (extendBoxConfig U) p)⁻¹).1 = X₀ :=
    hconj_mul _ _ hW123 (hconj_inv _ hW4)
  have hY1 : plaqPT1 U (fun l => c l.1 • X₀) p = c ⟨p.site, p.dir1⟩ • X₀ := by
    unfold plaqPT1 extendBoxVec; simp [hl1]
  have hY2 : plaqPT2 U (fun l => c l.1 • X₀) p =
      c ⟨shiftSite p.site p.dir1, p.dir2⟩ • X₀ := by
    unfold plaqPT2 extendBoxVec
    simp only [hl2, ↓reduceDIte]
    exact hconj_smul _ _ hW1
  have hY3 : plaqPT3 U (fun l => c l.1 • X₀) p =
      (-c ⟨shiftSite p.site p.dir2, p.dir1⟩) • X₀ := by
    unfold plaqPT3 extendBoxVec
    simp only [hl3, ↓reduceDIte]
    rw [hconj_smul _ _ hW123, neg_smul]
  have hY4 : plaqPT4 U (fun l => c l.1 • X₀) p =
      (-c ⟨p.site, p.dir2⟩) • X₀ := by
    unfold plaqPT4 extendBoxVec
    simp only [hl4, ↓reduceDIte]
    rw [hconj_smul _ _ hW1234, neg_smul]
  unfold plaqHessKernel
  rw [hY1, hY2, hY3, hY4]
  set r1 := c ⟨p.site, p.dir1⟩
  set r2 := c ⟨shiftSite p.site p.dir1, p.dir2⟩
  set r3 := c ⟨shiftSite p.site p.dir2, p.dir1⟩
  set r4 := c ⟨p.site, p.dir2⟩
  have hsmul_mul : ∀ (a b : ℝ), (a • X₀) * (b • X₀) = (a * b) • (X₀ * X₀) := by
    intro a b
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2smul : ∀ (M : Matrix (Fin N) (Fin N) ℂ), (2 : ℂ) • M = (2 : ℝ) • M := by
    intro M
    rw [real_smul_eq_ofReal_smul]
    norm_num
  simp only [hsmul_mul, h2smul]
  simp only [← add_smul, smul_smul]
  congr 1
  unfold plaqDiff
  ring

/-- Shared exact 4D Wilson Hessian formula when every link commutes with generator `X₀`
    and every box plaquette has a common holonomy `W` (or general per-plaquette holonomy). -/
theorem wilsonActionHessian_scalar_commuting {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (X₀ : Matrix (Fin N) (Fin N) ℂ) (c : Link → ℝ)
    (hcomm : ∀ l : Link,
      (extendBoxConfig U l).1 * X₀ * ((extendBoxConfig U l)⁻¹).1 = X₀) :
    wilsonActionHessian β Λ U (fun l => c l.1 • X₀) =
      β * ∑ p ∈ Λ.boxPlaquettes,
        (plaqDiff c p) ^ 2 *
          (-((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (X₀ * X₀ * (plaquetteHolonomy (extendBoxConfig U) p).1)).re) := by
  rw [wilsonActionHessian_eq_sum_plaq]
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
  rw [plaqHessKernel_scalar_commuting U X₀ c hcomm p hp,
    real_smul_eq_ofReal_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  ring

theorem wilsonActionHessian_scalar_const_holonomy {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) (W : SUN N) (X₀ : Matrix (Fin N) (Fin N) ℂ) (c : Link → ℝ)
    (hcomm : ∀ l : Link,
      (extendBoxConfig U l).1 * X₀ * ((extendBoxConfig U l)⁻¹).1 = X₀)
    (hhol : ∀ p ∈ Λ.boxPlaquettes, plaquetteHolonomy (extendBoxConfig U) p = W) :
    wilsonActionHessian β Λ U (fun l => c l.1 • X₀) =
      β * (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (X₀ * X₀ * W.1)).re) *
        ∑ p ∈ Λ.boxPlaquettes, (plaqDiff c p) ^ 2 := by
  rw [wilsonActionHessian_scalar_commuting β Λ U X₀ c hcomm]
  have hsum :
      ∑ p ∈ Λ.boxPlaquettes,
        (plaqDiff c p) ^ 2 *
          (-((1 : ℝ) / (N : ℝ)) *
            (Matrix.trace (X₀ * X₀ * (plaquetteHolonomy (extendBoxConfig U) p).1)).re) =
      (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (X₀ * X₀ * W.1)).re) *
        ∑ p ∈ Λ.boxPlaquettes, (plaqDiff c p) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hhol p hp]
    ring
  rw [hsum]
  ring

/-! ## 2. Spatial Checkerboard Mode on `SymmetricBox` (`Box(1, 1)` at `β > N²/18` & Ceiling `N²/32`) -/

/-- Checkerboard site parity sign `(-1)^{x₀ + x₁ + x₂ + x₃}` on `ℤ⁴`. -/
def siteParitySign (x : Site) : ℝ :=
  if Even (∑ μ : Fin 4, x μ) then 1 else -1

lemma siteParitySign_sq (x : Site) : (siteParitySign x) ^ 2 = 1 := by
  unfold siteParitySign
  split_ifs <;> norm_num

lemma siteParitySign_shiftSite (x : Site) (μ : Fin 4) :
    siteParitySign (shiftSite x μ) = -siteParitySign x := by
  have hsum : ∑ ν : Fin 4, shiftSite x μ ν = (∑ ν : Fin 4, x ν) + 1 := by
    unfold shiftSite unitStep
    rw [Finset.sum_add_distrib]
    simp
  unfold siteParitySign
  rw [hsum]
  have hodd : ¬ Even (1 : ℤ) := by decide
  by_cases h : Even (∑ ν : Fin 4, x ν)
  · have h1 : ¬ Even ((∑ ν : Fin 4, x ν) + 1) := by
      rw [Int.even_add]; simp [h, hodd]
    simp [h, h1]
  · have h1 : Even ((∑ ν : Fin 4, x ν) + 1) := by
      rw [Int.even_add]; simp [h, hodd]
    simp [h, h1]

/-- Purely spatial checkerboard direction weight `(0, 1, -1, 0)`. -/
def cbDirSign (μ : Fin 4) : ℝ :=
  if μ = 1 then 1 else if μ = 2 then -1 else 0

/-- Scalar spatial checkerboard field vanishing on `x₀ ≤ 0` and on directions `μ ∈ {0, 3}`. -/
def cbCoeffRaw (l : Link) : ℝ :=
  if 1 ≤ l.site 0 then siteParitySign l.site * cbDirSign l.dir else 0

/-- Explicit purely spatial checkerboard tangent field surviving complete maximal-tree axial gauge. -/
def cbTangent {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) :
    Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ :=
  fun l => cbCoeffRaw l.1 • piFluxGen hN

lemma cbTangent_isInsuN {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (l : Λ.boxLinks) :
    LoopEquations.IsInsuN (cbTangent hN Λ l) :=
  isInsuN_real_smul _ (piFluxGen_isInsuN hN)

lemma cbTangent_eq_zero_temporal {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (l : Λ.boxLinks) (h0 : l.1.dir = 0) :
    cbTangent hN Λ l = 0 := by
  unfold cbTangent cbCoeffRaw cbDirSign
  simp [h0]

lemma cbTangent_eq_zero_on_tree {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (l : Λ.boxLinks) (hl : l.1 ∈ boxAxialSpanningTree Λ) :
    cbTangent hN Λ l = 0 := by
  have htree : BalabanLaplacian.isAxialTreeLink l.1 := (Finset.mem_filter.mp hl).2
  by_cases h0 : l.1.dir = 0
  · exact cbTangent_eq_zero_temporal hN Λ l h0
  · have hlt : (0 : Fin 4) < l.1.dir := Fin.pos_of_ne_zero h0
    have hx0 : l.1.site 0 = 0 := htree 0 hlt
    unfold cbTangent cbCoeffRaw
    simp [hx0]

private lemma card_piFinset_site (I : Fin 4 → Finset ℤ) :
    ((Fintype.piFinset I).card : ℝ) =
      ((I 0).card : ℝ) * ((I 1).card : ℝ) * ((I 2).card : ℝ) * ((I 3).card : ℝ) := by
  rw [Fintype.card_piFinset, Fin.prod_univ_four]
  push_cast
  ring

private lemma card_Icc_int_real (a b : ℤ) (hab : a ≤ b) :
    ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
  rw [Int.card_Icc]
  have hnn : 0 ≤ b + 1 - a := by omega
  have hcast : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg hnn
  have hreal : (((b + 1 - a).toNat : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by rw [hcast]
  push_cast at hreal ⊢
  linarith

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ μ : Fin 4, P μ) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ μ; fin_cases μ <;> assumption

private lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a <;> simp

private lemma mem_boxSites_iff' {Λ : SymmetricBox} {x : Site} :
    x ∈ Λ.boxSites ↔
      (-(Λ.Lt : ℤ) ≤ x 0 ∧ x 0 ≤ (Λ.Lt : ℤ)) ∧
      (-(Λ.Ls : ℤ) ≤ x 1 ∧ x 1 ≤ (Λ.Ls : ℤ)) ∧
      (-(Λ.Ls : ℤ) ≤ x 2 ∧ x 2 ≤ (Λ.Ls : ℤ)) ∧
      (-(Λ.Ls : ℤ) ≤ x 3 ∧ x 3 ≤ (Λ.Ls : ℤ)) := by
  unfold SymmetricBox.boxSites
  rw [Fintype.mem_piFinset, forall_fin_four]
  simp [Finset.mem_Icc]

private lemma mem_boxLinks_dir_iff {Λ : SymmetricBox} {x : Site} {μ : Fin 4} :
    Link.mk x μ ∈ Λ.boxLinks ↔
      x ∈ Λ.boxSites ∧ shiftSite x μ ∈ Λ.boxSites :=
  mem_boxLinks_iff

private lemma mem_boxPlaquettes_iff' {Λ : SymmetricBox} {p : Plaquette} :
    p ∈ Λ.boxPlaquettes ↔
      p.dir1 < p.dir2 ∧
      p.site ∈ Λ.boxSites ∧
      shiftSite p.site p.dir1 ∈ Λ.boxSites ∧
      shiftSite p.site p.dir2 ∈ Λ.boxSites ∧
      shiftSite (shiftSite p.site p.dir1) p.dir2 ∈ Λ.boxSites := by
  unfold SymmetricBox.boxPlaquettes
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩, hmem, hmk⟩, h1, h2, h12⟩
    rw [Finset.mem_product] at hmem
    cases hmk
    exact ⟨hlt, hmem.1, h1, h2, h12⟩
  · rintro ⟨hlt, hs, h1, h2, h12⟩
    refine ⟨⟨(p.site, ⟨(p.dir1, p.dir2), hlt⟩),
      Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, ?_⟩, h1, h2, h12⟩
    cases p
    rfl

private def boxLinkSlice (Λ : SymmetricBox) (μ : Fin 4) (lo0 hi0 : ℤ) : Finset Site :=
  Fintype.piFinset fun ρ : Fin 4 =>
    if ρ = 0 then Finset.Icc lo0 hi0
    else if ρ = μ then Finset.Icc (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1)
    else Finset.Icc (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ)

/-- Exact `g₁`-norm squared of `cbTangent hN Λ` on every `SymmetricBox`. -/
theorem sum_g1NormSq_cbTangent {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) :
    (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) =
      4 * (Λ.Lt : ℝ) * (Λ.Ls : ℝ) * (2 * (Λ.Ls : ℝ) + 1) ^ 2 := by
  have hLs := Λ.hLs
  have hLt := Λ.hLt
  have hterm : ∀ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l) = (cbCoeffRaw l.1) ^ 2 := by
    intro l
    unfold cbTangent
    rw [g1NormSq_real_smul, show g1NormSq (piFluxGen hN) = 1 from g1NormSq_gellMann N _, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_coe_sort Λ.boxLinks (fun l => (cbCoeffRaw l) ^ 2)]
  have hsplit : ∀ l : Link, (cbCoeffRaw l) ^ 2 =
      (if l.dir = 1 ∧ 1 ≤ l.site 0 then (1 : ℝ) else 0) +
      (if l.dir = 2 ∧ 1 ≤ l.site 0 then (1 : ℝ) else 0) := by
    intro l
    unfold cbCoeffRaw cbDirSign
    by_cases h1 : 1 ≤ l.site 0
    · by_cases hd1 : l.dir = 1
      · simp [h1, hd1, siteParitySign_sq]
      · by_cases hd2 : l.dir = 2
        · simp [h1, hd2, siteParitySign_sq]
        · simp [h1, hd1, hd2]
    · simp [h1]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hcard1 :
      ((Λ.boxLinks.filter fun l => l.dir = 1 ∧ 1 ≤ l.site 0).card : ℝ) =
      (Λ.Lt : ℝ) * (2 * (Λ.Ls : ℝ)) * (2 * (Λ.Ls : ℝ) + 1) ^ 2 := by
    have heq : Λ.boxLinks.filter (fun l => l.dir = 1 ∧ 1 ≤ l.site 0) =
        (boxLinkSlice Λ 1 1 (Λ.Lt : ℤ)).image (fun x => Link.mk x 1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_image, mem_boxLinks_iff, mem_boxSites_iff',
        boxLinkSlice, Fintype.mem_piFinset, forall_fin_four]
      constructor
      · rintro ⟨⟨hx, hsh⟩, hd, h0⟩
        refine ⟨l.site, ?_, by cases l; simp at hd; subst hd; rfl⟩
        rw [hd] at hsh
        simp only [shiftSite, unitStep, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero] at hsh
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Finset.mem_Icc]
        exact ⟨⟨h0, hx.1.2⟩, ⟨hx.2.1.1, by omega⟩, hx.2.2.1, hx.2.2.2⟩
      · rintro ⟨x, hx, rfl⟩
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Finset.mem_Icc] at hx
        simp only [shiftSite, unitStep, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero]
        exact ⟨⟨⟨⟨by omega, hx.1.2⟩, ⟨hx.2.1.1, by omega⟩, hx.2.2.1, hx.2.2.2⟩,
          ⟨⟨by omega, hx.1.2⟩, ⟨by omega, by omega⟩, hx.2.2.1, hx.2.2.2⟩⟩, trivial, hx.1.1⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h => congrArg Link.site h)]
    unfold boxLinkSlice
    rw [card_piFinset_site]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [card_Icc_int_real 1 (Λ.Lt : ℤ) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ) (by omega)]
    push_cast
    ring
  have hcard2 :
      ((Λ.boxLinks.filter fun l => l.dir = 2 ∧ 1 ≤ l.site 0).card : ℝ) =
      (Λ.Lt : ℝ) * (2 * (Λ.Ls : ℝ)) * (2 * (Λ.Ls : ℝ) + 1) ^ 2 := by
    have heq : Λ.boxLinks.filter (fun l => l.dir = 2 ∧ 1 ≤ l.site 0) =
        (boxLinkSlice Λ 2 1 (Λ.Lt : ℤ)).image (fun x => Link.mk x 2) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_image, mem_boxLinks_iff, mem_boxSites_iff',
        boxLinkSlice, Fintype.mem_piFinset, forall_fin_four]
      constructor
      · rintro ⟨⟨hx, hsh⟩, hd, h0⟩
        refine ⟨l.site, ?_, by cases l; simp at hd; subst hd; rfl⟩
        rw [hd] at hsh
        simp only [shiftSite, unitStep, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero] at hsh
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Finset.mem_Icc]
        exact ⟨⟨h0, hx.1.2⟩, hx.2.1, ⟨hx.2.2.1.1, by omega⟩, hx.2.2.2⟩
      · rintro ⟨x, hx, rfl⟩
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Finset.mem_Icc] at hx
        simp only [shiftSite, unitStep, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero]
        exact ⟨⟨⟨⟨by omega, hx.1.2⟩, hx.2.1, ⟨hx.2.2.1.1, by omega⟩, hx.2.2.2⟩,
          ⟨⟨by omega, hx.1.2⟩, hx.2.1, ⟨by omega, by omega⟩, hx.2.2.2⟩⟩, trivial, hx.1.1⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h => congrArg Link.site h)]
    unfold boxLinkSlice
    rw [card_piFinset_site]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [card_Icc_int_real 1 (Λ.Lt : ℤ) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ) (by omega)]
    push_cast
    ring
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard1, hcard2]
  ring

private def boxPlaqSlice (Λ : SymmetricBox) (μ ν : Fin 4) (lo0 hi0 : ℤ) : Finset Site :=
  Fintype.piFinset fun ρ : Fin 4 =>
    if ρ = 0 then Finset.Icc lo0 hi0
    else if ρ = μ ∨ ρ = ν then Finset.Icc (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1)
    else Finset.Icc (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ)

private lemma filter_boxPlaquettes_plane_eq_image (Λ : SymmetricBox) (μ ν : Fin 4) (hμν : μ < ν)
    (lo0 hi0 : ℤ) (hlo : -(Λ.Lt : ℤ) ≤ lo0)
    (hhi : hi0 ≤ if μ = 0 then (Λ.Lt : ℤ) - 1 else (Λ.Lt : ℤ)) :
    (Λ.boxPlaquettes.filter fun p => p.dir1 = μ ∧ p.dir2 = ν ∧ lo0 ≤ p.site 0 ∧ p.site 0 ≤ hi0) =
      (boxPlaqSlice Λ μ ν lo0 hi0).image (fun x => Plaquette.mk x μ ν (ne_of_lt hμν)) := by
  have hLs := Λ.hLs
  have hLt := Λ.hLt
  have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hμν)
  ext p
  simp only [Finset.mem_filter, Finset.mem_image, mem_boxPlaquettes_iff']
  constructor
  · rintro ⟨⟨_, hx, h1, h2, h12⟩, hd1, hd2, h0lo, h0hi⟩
    refine ⟨p.site, ?_, by cases p; simp at hd1 hd2; subst hd1; subst hd2; rfl⟩
    unfold boxPlaqSlice
    rw [Fintype.mem_piFinset]
    intro ρ
    have hxρ := (Fintype.mem_piFinset.mp hx) ρ
    have h1ρ := (Fintype.mem_piFinset.mp h1) ρ
    have h2ρ := (Fintype.mem_piFinset.mp h2) ρ
    rw [hd1] at h1ρ
    rw [hd2] at h2ρ
    by_cases hρ0 : ρ = 0
    · subst hρ0; simp [Finset.mem_Icc, h0lo, h0hi]
    · simp only [hρ0, ↓reduceIte]
      by_cases hρμ : ρ = μ
      · subst hρμ
        simp only [true_or, ↓reduceIte, Finset.mem_Icc]
        simp only [hρ0, ↓reduceIte, Finset.mem_Icc, shiftSite, unitStep] at hxρ h1ρ
        omega
      · by_cases hρν : ρ = ν
        · subst hρν
          simp only [or_true, ↓reduceIte, Finset.mem_Icc]
          simp only [hρ0, ↓reduceIte, Finset.mem_Icc, shiftSite, unitStep] at hxρ h2ρ
          omega
        · simp only [hρμ, hρν, or_self, ↓reduceIte, Finset.mem_Icc]
          simp only [hρ0, ↓reduceIte, Finset.mem_Icc] at hxρ
          exact hxρ
  · rintro ⟨x, hx, rfl⟩
    have hxI := Fintype.mem_piFinset.mp hx
    have hx0 := hxI 0
    simp only [↓reduceIte, Finset.mem_Icc] at hx0
    have hsite_in : ∀ (d : Fin 4 → ℤ),
        (d 0 = 0 ∨ (μ = 0 ∧ d 0 = 1)) →
        (∀ ρ : Fin 4, ρ ≠ 0 → d ρ = 0 ∨ ((ρ = μ ∨ ρ = ν) ∧ d ρ = 1)) →
        (fun ρ => x ρ + d ρ) ∈ Λ.boxSites := by
      intro d hd0 hds
      unfold SymmetricBox.boxSites
      rw [Fintype.mem_piFinset]
      intro ρ
      have hρ := hxI ρ
      by_cases hρ0 : ρ = 0
      · subst hρ0
        simp only [↓reduceIte, Finset.mem_Icc] at hρ ⊢
        rcases hd0 with h0 | ⟨hμ0, h1⟩
        · split_ifs at hhi <;> omega
        · simp only [hμ0, ↓reduceIte] at hhi; omega
      · simp only [hρ0, ↓reduceIte, Finset.mem_Icc] at hρ ⊢
        rcases hds ρ hρ0 with h0 | ⟨hμν', h1⟩
        · split_ifs at hρ <;> simp only [Finset.mem_Icc] at hρ <;> omega
        · simp only [hμν', ↓reduceIte, Finset.mem_Icc] at hρ; omega
    refine ⟨⟨hμν, ?_, ?_, ?_, ?_⟩, rfl, rfl, hx0.1, hx0.2⟩
    · simpa using hsite_in (fun _ => 0) (Or.inl rfl) (fun _ _ => Or.inl rfl)
    · exact hsite_in (unitStep μ)
        (by unfold unitStep; by_cases h : (0 : Fin 4) = μ <;> simp [h, eq_comm])
        (fun ρ _ => by unfold unitStep; by_cases h : ρ = μ <;> simp [h])
    · exact hsite_in (unitStep ν)
        (by unfold unitStep; simp [hν0.symm])
        (fun ρ _ => by unfold unitStep; by_cases h : ρ = ν <;> simp [h])
    · have hsh12 : shiftSite (shiftSite x μ) ν = fun ρ => x ρ + (unitStep μ ρ + unitStep ν ρ) := by
        funext ρ; simp [shiftSite]; ring
      rw [hsh12]
      exact hsite_in (fun ρ => unitStep μ ρ + unitStep ν ρ)
        (by
          unfold unitStep
          by_cases h : (0 : Fin 4) = μ
          · right; exact ⟨h.symm, by subst h; simp [hν0.symm]⟩
          · left; simp [h, hν0.symm])
        (fun ρ _ => by
          unfold unitStep
          have hne : μ ≠ ν := ne_of_lt hμν
          by_cases h1 : ρ = μ
          · subst h1; simp [hne]
          · by_cases h2 : ρ = ν
            · subst h2; simp [h1]
            · simp [h1, h2])

/-- Exact sum of `(d₁ cbCoeffRaw)_p²` across all 6 plaquette planes of `Λ.boxPlaquettes`. -/
theorem sum_plaqDiff_sq_cbCoeffRaw (Λ : SymmetricBox) :
    (∑ p ∈ Λ.boxPlaquettes, (plaqDiff cbCoeffRaw p) ^ 2) =
      (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1)) *
        (4 * (Λ.Lt : ℝ) * (Λ.Ls : ℝ) * (2 * (Λ.Ls : ℝ) + 1) ^ 2) := by
  have hLs := Λ.hLs
  have hLt := Λ.hLt
  have hLt_pos : (0 : ℝ) < (Λ.Lt : ℝ) := by exact_mod_cast (show 0 < Λ.Lt by omega)
  have hLs_pos : (0 : ℝ) < 2 * (Λ.Ls : ℝ) + 1 := by positivity
  -- Evaluate `(plaqDiff cbCoeffRaw p)^2` explicitly per plane `(dir1, dir2)`
  have hpt : ∀ p ∈ Λ.boxPlaquettes,
      (plaqDiff cbCoeffRaw p) ^ 2 =
        (if p.dir1 = 0 ∧ p.dir2 = 1 ∧ 0 ≤ p.site 0 ∧ p.site 0 ≤ 0 then (1 : ℝ) else 0) +
        (if p.dir1 = 0 ∧ p.dir2 = 1 ∧ 1 ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ) - 1 then (4 : ℝ) else 0) +
        (if p.dir1 = 0 ∧ p.dir2 = 2 ∧ 0 ≤ p.site 0 ∧ p.site 0 ≤ 0 then (1 : ℝ) else 0) +
        (if p.dir1 = 0 ∧ p.dir2 = 2 ∧ 1 ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ) - 1 then (4 : ℝ) else 0) +
        (if p.dir1 = 1 ∧ p.dir2 = 3 ∧ 1 ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ) then (4 : ℝ) else 0) +
        (if p.dir1 = 2 ∧ p.dir2 = 3 ∧ 1 ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ) then (4 : ℝ) else 0) +
        (if p.dir1 = 1 ∧ p.dir2 = 2 ∧ 1 ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ) then (16 : ℝ) else 0) := by
    intro p hp
    have ⟨hlt, hx, h1, _, _⟩ := mem_boxPlaquettes_iff'.mp hp
    have hx0_le : p.site 0 ≤ (Λ.Lt : ℤ) := (mem_boxSites_iff'.mp hx).1.2
    have hshift0_le : p.dir1 = 0 → p.site 0 ≤ (Λ.Lt : ℤ) - 1 := by
      intro hd1
      have h10 := (mem_boxSites_iff'.mp h1).1.2
      rw [hd1] at h10
      simp only [shiftSite, unitStep, ↓reduceIte] at h10
      omega
    have hsh_time : ∀ (x : Site) (μ : Fin 4), shiftSite x μ 0 = x 0 + if μ = 0 then 1 else 0 := by
      intro x μ; simp [shiftSite, unitStep, eq_comm]
    rcases p with ⟨x, d1, d2, hne⟩
    simp only at hlt hx0_le hshift0_le ⊢
    rcases fin4_cases d1 with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d2 with rfl | rfl | rfl | rfl <;> (try exact absurd hlt (by decide))
    · -- (0, 1)
      have hxle : x 0 ≤ (Λ.Lt : ℤ) - 1 := hshift0_le rfl
      have hdiff : plaqDiff cbCoeffRaw ⟨x, 0, 1, hne⟩ =
          cbCoeffRaw ⟨shiftSite x 0, 1⟩ - cbCoeffRaw ⟨x, 1⟩ := by
        unfold plaqDiff cbCoeffRaw cbDirSign; simp
      rw [hdiff]
      by_cases h0 : x 0 = 0
      · simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
          h0, le_refl, zero_add, add_zero, show ¬(1 : ℤ) ≤ 0 by omega]
        unfold cbCoeffRaw cbDirSign
        simp only [hsh_time]
        simp [h0, siteParitySign_sq]
      · by_cases hpos : 1 ≤ x 0
        · have hnot0 : ¬(0 ≤ x 0 ∧ x 0 ≤ 0) := by omega
          simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
            hnot0, hpos, hxle, zero_add, add_zero]
          unfold cbCoeffRaw cbDirSign
          simp only [hsh_time]
          simp only [↓reduceIte, show (1 : ℤ) ≤ x 0 + 1 by omega, hpos, Fin.reduceEq, mul_one,
            siteParitySign_shiftSite]
          have hsq : (-siteParitySign x - siteParitySign x) ^ 2 = 4 * (siteParitySign x) ^ 2 := by ring
          rw [hsq, siteParitySign_sq]; norm_num
        · have hneg : x 0 ≤ -1 := by omega
          have hnot0 : ¬(0 ≤ x 0 ∧ x 0 ≤ 0) := by omega
          simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
            hnot0, hpos, zero_add, add_zero]
          unfold cbCoeffRaw
          simp only [hsh_time]
          simp [show ¬(1 : ℤ) ≤ x 0 + 1 by omega, hpos]
    · -- (0, 2)
      have hxle : x 0 ≤ (Λ.Lt : ℤ) - 1 := hshift0_le rfl
      have hdiff : plaqDiff cbCoeffRaw ⟨x, 0, 2, hne⟩ =
          cbCoeffRaw ⟨shiftSite x 0, 2⟩ - cbCoeffRaw ⟨x, 2⟩ := by
        unfold plaqDiff cbCoeffRaw cbDirSign; simp
      rw [hdiff]
      by_cases h0 : x 0 = 0
      · simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
          h0, le_refl, zero_add, add_zero, show ¬(1 : ℤ) ≤ 0 by omega]
        unfold cbCoeffRaw cbDirSign
        simp only [hsh_time]
        simp [h0, siteParitySign_sq]
      · by_cases hpos : 1 ≤ x 0
        · have hnot0 : ¬(0 ≤ x 0 ∧ x 0 ≤ 0) := by omega
          simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
            hnot0, hpos, hxle, zero_add, add_zero]
          unfold cbCoeffRaw cbDirSign
          simp only [hsh_time]
          simp only [↓reduceIte, show (1 : ℤ) ≤ x 0 + 1 by omega, hpos, Fin.reduceEq,
            siteParitySign_shiftSite]
          have hsq : (-siteParitySign x * -1 - siteParitySign x * -1) ^ 2 =
              4 * (siteParitySign x) ^ 2 := by ring
          rw [hsq, siteParitySign_sq]; norm_num
        · have hneg : x 0 ≤ -1 := by omega
          have hnot0 : ¬(0 ≤ x 0 ∧ x 0 ≤ 0) := by omega
          simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
            hnot0, hpos, zero_add, add_zero]
          unfold cbCoeffRaw
          simp only [hsh_time]
          simp [show ¬(1 : ℤ) ≤ x 0 + 1 by omega, hpos]
    · -- (0, 3)
      have hdiff : plaqDiff cbCoeffRaw ⟨x, 0, 3, hne⟩ = 0 := by
        unfold plaqDiff cbCoeffRaw cbDirSign; simp
      rw [hdiff]
      simp
    · -- (1, 2)
      by_cases hpos : 1 ≤ x 0
      · simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
          hpos, hx0_le, zero_add, add_zero]
        unfold plaqDiff cbCoeffRaw cbDirSign
        simp only [hsh_time, Fin.reduceEq, ↓reduceIte, add_zero, hpos, siteParitySign_shiftSite]
        have hsq : (siteParitySign x * 1 + -siteParitySign x * -1 - -siteParitySign x * 1 -
            siteParitySign x * -1) ^ 2 = 16 * (siteParitySign x) ^ 2 := by ring
        rw [hsq, siteParitySign_sq]; norm_num
      · simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
          hpos, zero_add, add_zero]
        unfold plaqDiff cbCoeffRaw
        simp only [hsh_time]
        simp [hpos]
    · -- (1, 3)
      by_cases hpos : 1 ≤ x 0
      · simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
          hpos, hx0_le, zero_add, add_zero]
        unfold plaqDiff cbCoeffRaw cbDirSign
        simp only [hsh_time, Fin.reduceEq, ↓reduceIte, add_zero, hpos, siteParitySign_shiftSite, mul_zero]
        have hsq : (siteParitySign x * 1 - -siteParitySign x * 1 - 0) ^ 2 =
            4 * (siteParitySign x) ^ 2 := by ring
        rw [hsq, siteParitySign_sq]; norm_num
      · simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
          hpos, zero_add, add_zero]
        unfold plaqDiff cbCoeffRaw cbDirSign
        simp only [hsh_time]
        simp [hpos]
    · -- (2, 3)
      by_cases hpos : 1 ≤ x 0
      · simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
          hpos, hx0_le, zero_add, add_zero]
        unfold plaqDiff cbCoeffRaw cbDirSign
        simp only [hsh_time, Fin.reduceEq, ↓reduceIte, add_zero, hpos, siteParitySign_shiftSite, mul_zero]
        have hsq : (siteParitySign x * -1 - -siteParitySign x * -1 - 0) ^ 2 =
            4 * (siteParitySign x) ^ 2 := by ring
        rw [hsq, siteParitySign_sq]; norm_num
      · simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
          hpos, zero_add, add_zero]
        unfold plaqDiff cbCoeffRaw cbDirSign
        simp only [hsh_time]
        simp [hpos]
  rw [Finset.sum_congr rfl hpt]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- Evaluate the 7 slice cardinalities cleanly via `filter_boxPlaquettes_plane_eq_image`
  have hcard_01_0 :
      ((Λ.boxPlaquettes.filter fun p => p.dir1 = 0 ∧ p.dir2 = 1 ∧ 0 ≤ p.site 0 ∧ p.site 0 ≤ 0).card : ℝ) =
      (2 * (Λ.Ls : ℝ)) * (2 * (Λ.Ls : ℝ) + 1) ^ 2 := by
    rw [filter_boxPlaquettes_plane_eq_image Λ 0 1 (by decide) 0 0 (by omega) (by simp; omega),
      Finset.card_image_of_injective _ (fun x y h => congrArg Plaquette.site h)]
    unfold boxPlaqSlice
    rw [card_piFinset_site]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, true_or, or_true, or_self]
    rw [card_Icc_int_real 0 0 le_rfl,
      card_Icc_int_real (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ) (by omega)]
    push_cast; ring
  have hcard_01_pos :
      ((Λ.boxPlaquettes.filter fun p => p.dir1 = 0 ∧ p.dir2 = 1 ∧ 1 ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ) - 1).card : ℝ) =
      ((Λ.Lt : ℝ) - 1) * (2 * (Λ.Ls : ℝ)) * (2 * (Λ.Ls : ℝ) + 1) ^ 2 := by
    rw [filter_boxPlaquettes_plane_eq_image Λ 0 1 (by decide) 1 ((Λ.Lt : ℤ) - 1) (by omega) (by simp),
      Finset.card_image_of_injective _ (fun x y h => congrArg Plaquette.site h)]
    unfold boxPlaqSlice
    rw [card_piFinset_site]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, true_or, or_true, or_self]
    by_cases hLt1 : Λ.Lt = 1
    · rw [hLt1]
      have hemp : Finset.Icc (1 : ℤ) ((1 : ℕ) - 1 : ℤ) = ∅ := by decide
      rw [hemp]; simp
    · rw [card_Icc_int_real 1 ((Λ.Lt : ℤ) - 1) (by omega),
        card_Icc_int_real (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1) (by omega),
        card_Icc_int_real (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ) (by omega)]
      push_cast; ring
  have hcard_02_0 :
      ((Λ.boxPlaquettes.filter fun p => p.dir1 = 0 ∧ p.dir2 = 2 ∧ 0 ≤ p.site 0 ∧ p.site 0 ≤ 0).card : ℝ) =
      (2 * (Λ.Ls : ℝ)) * (2 * (Λ.Ls : ℝ) + 1) ^ 2 := by
    rw [filter_boxPlaquettes_plane_eq_image Λ 0 2 (by decide) 0 0 (by omega) (by simp; omega),
      Finset.card_image_of_injective _ (fun x y h => congrArg Plaquette.site h)]
    unfold boxPlaqSlice
    rw [card_piFinset_site]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, true_or, or_true, or_self]
    rw [card_Icc_int_real 0 0 le_rfl,
      card_Icc_int_real (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ) (by omega)]
    push_cast; ring
  have hcard_02_pos :
      ((Λ.boxPlaquettes.filter fun p => p.dir1 = 0 ∧ p.dir2 = 2 ∧ 1 ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ) - 1).card : ℝ) =
      ((Λ.Lt : ℝ) - 1) * (2 * (Λ.Ls : ℝ)) * (2 * (Λ.Ls : ℝ) + 1) ^ 2 := by
    rw [filter_boxPlaquettes_plane_eq_image Λ 0 2 (by decide) 1 ((Λ.Lt : ℤ) - 1) (by omega) (by simp),
      Finset.card_image_of_injective _ (fun x y h => congrArg Plaquette.site h)]
    unfold boxPlaqSlice
    rw [card_piFinset_site]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, true_or, or_true, or_self]
    by_cases hLt1 : Λ.Lt = 1
    · rw [hLt1]
      have hemp : Finset.Icc (1 : ℤ) ((1 : ℕ) - 1 : ℤ) = ∅ := by decide
      rw [hemp]; simp
    · rw [card_Icc_int_real 1 ((Λ.Lt : ℤ) - 1) (by omega),
        card_Icc_int_real (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1) (by omega),
        card_Icc_int_real (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ) (by omega)]
      push_cast; ring
  have hcard_13 :
      ((Λ.boxPlaquettes.filter fun p => p.dir1 = 1 ∧ p.dir2 = 3 ∧ 1 ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ)).card : ℝ) =
      (Λ.Lt : ℝ) * (2 * (Λ.Ls : ℝ)) ^ 2 * (2 * (Λ.Ls : ℝ) + 1) := by
    rw [filter_boxPlaquettes_plane_eq_image Λ 1 3 (by decide) 1 (Λ.Lt : ℤ) (by omega) (by simp),
      Finset.card_image_of_injective _ (fun x y h => congrArg Plaquette.site h)]
    unfold boxPlaqSlice
    rw [card_piFinset_site]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, true_or, or_true, or_self]
    rw [card_Icc_int_real 1 (Λ.Lt : ℤ) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ) (by omega)]
    push_cast; ring
  have hcard_23 :
      ((Λ.boxPlaquettes.filter fun p => p.dir1 = 2 ∧ p.dir2 = 3 ∧ 1 ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ)).card : ℝ) =
      (Λ.Lt : ℝ) * (2 * (Λ.Ls : ℝ)) ^ 2 * (2 * (Λ.Ls : ℝ) + 1) := by
    rw [filter_boxPlaquettes_plane_eq_image Λ 2 3 (by decide) 1 (Λ.Lt : ℤ) (by omega) (by simp),
      Finset.card_image_of_injective _ (fun x y h => congrArg Plaquette.site h)]
    unfold boxPlaqSlice
    rw [card_piFinset_site]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, true_or, or_true, or_self]
    rw [card_Icc_int_real 1 (Λ.Lt : ℤ) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ) (by omega)]
    push_cast; ring
  have hcard_12 :
      ((Λ.boxPlaquettes.filter fun p => p.dir1 = 1 ∧ p.dir2 = 2 ∧ 1 ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ)).card : ℝ) =
      (Λ.Lt : ℝ) * (2 * (Λ.Ls : ℝ)) ^ 2 * (2 * (Λ.Ls : ℝ) + 1) := by
    rw [filter_boxPlaquettes_plane_eq_image Λ 1 2 (by decide) 1 (Λ.Lt : ℤ) (by omega) (by simp),
      Finset.card_image_of_injective _ (fun x y h => congrArg Plaquette.site h)]
    unfold boxPlaqSlice
    rw [card_piFinset_site]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, true_or, or_true, or_self]
    rw [card_Icc_int_real 1 (Λ.Lt : ℤ) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) ((Λ.Ls : ℤ) - 1) (by omega),
      card_Icc_int_real (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ) (by omega)]
    push_cast; ring
  rw [hcard_01_0, hcard_01_pos, hcard_02_0, hcard_02_pos, hcard_13, hcard_23, hcard_12]
  field_simp [ne_of_gt hLt_pos, ne_of_gt hLs_pos]
  ring

/-- Exact closed-form 4D Wilson Hessian of the maximal-tree spatial checkerboard mode on `SymmetricBox`. -/
theorem wilsonActionHessian_piFlux_cbTangent {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ) :
    wilsonActionHessian β Λ (piFluxConfig hN Λ) (cbTangent hN Λ) =
      -(β / (2 * (N : ℝ))) *
        (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1)) *
        (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) := by
  have hcomm : ∀ l : Link,
      (extendBoxConfig (piFluxConfig hN Λ) l).1 * piFluxGen hN *
        ((extendBoxConfig (piFluxConfig hN Λ) l)⁻¹).1 = piFluxGen hN := by
    intro l
    obtain ⟨k, hk⟩ := extendBoxConfig_piFluxConfig_eq_pow hN Λ l
    rw [hk]
    exact conj_powPiFlux_piFluxGen hN k
  have h := wilsonActionHessian_scalar_const_holonomy β Λ (piFluxConfig hN Λ) (piFluxSUN hN)
    (piFluxGen hN) cbCoeffRaw hcomm (fun p hp => plaquetteHolonomy_piFluxConfig hN Λ p hp)
  change wilsonActionHessian β Λ (piFluxConfig hN Λ) (cbTangent hN Λ) = _ at h
  rw [h, sum_plaqDiff_sq_cbCoeffRaw Λ, sum_g1NormSq_cbTangent hN Λ]
  change β * (-((1 : ℝ) / (N : ℝ)) * (Matrix.trace (piFluxGen hN * piFluxGen hN * piFluxMat N)).re) * _ = _
  rw [trace_piFluxGen_sq_mul_piFluxMat hN]
  ring

/-- Already on minimal `Box(1, 1)` (and on every `SymmetricBox`), the spatial checkerboard mode
    breaks Bakry–Émery curvature positivity for all `β > N² / 18` while surviving complete
    maximal-tree axial gauge. -/
theorem piFlux_cbTangent_breaks_above_N2_div_18 {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ)
    (hβ : (N : ℝ) ^ 2 / 18 < β) :
    ((N : ℝ) / 4) * (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) +
      wilsonActionHessian β Λ (piFluxConfig hN Λ) (cbTangent hN Λ) < 0 := by
  have hLs := Λ.hLs
  have hLt := Λ.hLt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hβpos : 0 < β := lt_trans (by positivity) hβ
  have hnorm_pos : 0 < ∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l) := by
    rw [sum_g1NormSq_cbTangent hN Λ]
    have hLs_pos : (0 : ℝ) < (Λ.Ls : ℝ) := by exact_mod_cast (show 0 < Λ.Ls by omega)
    have hLt_pos : (0 : ℝ) < (Λ.Lt : ℝ) := by exact_mod_cast (show 0 < Λ.Lt by omega)
    positivity
  have hLt_ge : (1 : ℝ) ≤ (Λ.Lt : ℝ) := by exact_mod_cast hLt
  have hLs_ge : (3 : ℝ) ≤ 2 * (Λ.Ls : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (Λ.Ls : ℝ) := by exact_mod_cast hLs
    linarith
  have hdiv1 : 3 / (Λ.Lt : ℝ) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hdiv2 : 12 / (2 * (Λ.Ls : ℝ) + 1) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hcoef : (9 : ℝ) ≤ 16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1) := by linarith
  rw [wilsonActionHessian_piFlux_cbTangent hN Λ β]
  have hcoeff_neg : (N : ℝ) / 4 + -(β / (2 * (N : ℝ))) *
      (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1)) < 0 := by
    have h1 : (9 : ℝ) * (β / (2 * (N : ℝ))) ≤
        (β / (2 * (N : ℝ))) * (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1)) := by
      have hbn : 0 ≤ β / (2 * (N : ℝ)) := by positivity
      nlinarith
    have h2 : (N : ℝ) / 4 < 9 * (β / (2 * (N : ℝ))) := by
      have h18 : (N : ℝ) ^ 2 < 18 * β := by linarith
      rw [show 9 * (β / (2 * (N : ℝ))) = (9 * β) / (2 * (N : ℝ)) by ring]
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
      nlinarith
    linarith
  have hfac : ((N : ℝ) / 4) * (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) +
      -(β / (2 * (N : ℝ))) * (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1)) *
        (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) =
      ((N : ℝ) / 4 + -(β / (2 * (N : ℝ))) *
        (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1))) *
        (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) := by ring
  rw [hfac]
  exact mul_neg_of_neg_of_pos hcoeff_neg hnorm_pos

/-- Even on `SymmetricBox` under complete maximal-tree axial gauge, every `β > N² / 32`
    violates Bakry–Émery curvature positivity for sufficiently large boxes `Λ`. -/
theorem piFlux_cbTangent_breaks_above_N2_div_32_largeBox {N : ℕ} (hN : 2 ≤ N) (β : ℝ)
    (hβ : (N : ℝ) ^ 2 / 32 < β) :
    ∃ Λ : SymmetricBox,
      ((N : ℝ) / 4) * (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) +
        wilsonActionHessian β Λ (piFluxConfig hN Λ) (cbTangent hN Λ) < 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hβpos : 0 < β := lt_trans (by positivity) hβ
  have hgap : 0 < 16 - (N : ℝ) ^ 2 / (2 * β) := by
    have h32 : (N : ℝ) ^ 2 < 32 * β := by linarith
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (15 / (16 - (N : ℝ) ^ 2 / (2 * β)))
  let L : ℕ := max 1 M
  let Λ : SymmetricBox := ⟨L, L, le_max_left 1 M, le_max_left 1 M⟩
  refine ⟨Λ, ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hLM : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_max_right 1 M)
  have hbound : 15 / (L : ℝ) < 16 - (N : ℝ) ^ 2 / (2 * β) := by
    rw [div_lt_iff₀ hLpos]
    have h15 : 15 < (M : ℝ) * (16 - (N : ℝ) ^ 2 / (2 * β)) := by
      rw [div_lt_iff₀ hgap] at hM; linarith
    nlinarith
  have h2L : 12 / (2 * (L : ℝ) + 1) ≤ 12 / (L : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num) hLpos (by linarith)
  have hfactor : (N : ℝ) ^ 2 / (2 * β) < 16 - 3 / (L : ℝ) - 12 / (2 * (L : ℝ) + 1) := by
    have : 3 / (L : ℝ) + 12 / (L : ℝ) = 15 / (L : ℝ) := by ring
    linarith
  have hnorm_pos : 0 < ∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l) := by
    rw [sum_g1NormSq_cbTangent hN Λ]
    positivity
  rw [wilsonActionHessian_piFlux_cbTangent hN Λ β]
  have hcoeff_neg : (N : ℝ) / 4 + -(β / (2 * (N : ℝ))) *
      (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1)) < 0 := by
    have hLt_eq : (Λ.Lt : ℝ) = (L : ℝ) := rfl
    have hLs_eq : (Λ.Ls : ℝ) = (L : ℝ) := rfl
    rw [hLt_eq, hLs_eq]
    have hbn : 0 < β / (2 * (N : ℝ)) := by positivity
    have hmul : (β / (2 * (N : ℝ))) * ((N : ℝ) ^ 2 / (2 * β)) <
        (β / (2 * (N : ℝ))) * (16 - 3 / (L : ℝ) - 12 / (2 * (L : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hfactor hbn
    have hsimp : (β / (2 * (N : ℝ))) * ((N : ℝ) ^ 2 / (2 * β)) = (N : ℝ) / 4 := by
      field_simp [ne_of_gt hNpos, ne_of_gt hβpos]
      ring
    linarith
  have hfac : ((N : ℝ) / 4) * (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) +
      -(β / (2 * (N : ℝ))) * (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1)) *
        (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) =
      ((N : ℝ) / 4 + -(β / (2 * (N : ℝ))) *
        (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1))) *
        (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) := by ring
  rw [hfac]
  exact mul_neg_of_neg_of_pos hcoeff_neg hnorm_pos

/-! ## 3. Exact Zero-Boundary-Loss `-8 β / N` Witness on `V3.PerTorusV3 Λ` (`β > N² / 32`) -/

/-- Backward unit step in direction `μ : Fin 4` on `V3.PerTorusV3 Λ`. -/
def perUnshiftV3 {Λ : SymmetricBox} (x : V3.PerTorusV3 Λ) (μ : Fin 4) : V3.PerTorusV3 Λ :=
  Fin.cases (x.1 - 1, x.2) (fun i => (x.1, fun j => x.2 j - if j = i then 1 else 0)) μ

/-- Discrete covariant divergence `(D_U^* X)(x)` on `V3.PerTorusV3 Λ`, whose vanishing
    characterizes exact horizontal (Coulomb/Landau gauge) tangent vectors. -/
def perCovDiv {N : ℕ} {Λ : SymmetricBox}
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
    (x : V3.PerTorusV3 Λ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ μ : Fin 4,
    (X (x, μ) -
      ((U (perUnshiftV3 x μ, μ))⁻¹).1 * X (perUnshiftV3 x μ, μ) * (U (perUnshiftV3 x μ, μ)).1)

/-- Periodic plaquette holonomy curve along `t ↦ exp(t X_l) U_l` on `V3.PerTorusV3 Λ`. -/
def perPlaquetteCurveMat {N : ℕ} {Λ : SymmetricBox}
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
    (p : V3.PerPlaquetteV3 Λ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  let l1 : V3.PerLinkV3 Λ := (p.1, p.2.1.1)
  let l2 : V3.PerLinkV3 Λ := (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2)
  let l3 : V3.PerLinkV3 Λ := (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1)
  let l4 : V3.PerLinkV3 Λ := (p.1, p.2.1.2)
  (NormedSpace.exp (t • X l1) * (U l1).1) *
  (NormedSpace.exp (t • X l2) * (U l2).1) *
  (((U l3)⁻¹).1 * NormedSpace.exp ((-t) • X l3)) *
  (((U l4)⁻¹).1 * NormedSpace.exp ((-t) • X l4))

/-- Periodic 4D Wilson action evaluated along the simultaneous `SU(N)` geodesic `t ↦ exp(t X_l) U_l`. -/
def perWilsonActionAlongGeodesic {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : ℝ :=
  β * ∑ p : V3.PerPlaquetteV3 Λ,
    (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (perPlaquetteCurveMat U X p t)).re)

/-- Exact Riemannian Hessian quadratic form of `V3.perWilsonActionV3` on `SU(N)^{|E(PerTorusV3 Λ)|}`. -/
def perWilsonActionHessian {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  deriv (deriv (perWilsonActionAlongGeodesic β Λ U X)) 0

/-- Direct tether: along any `su(N)` tangent field `X`, `perWilsonActionAlongGeodesic` equals
    canonical `V3.perWilsonActionV3` along `t ↦ expSU (X l) t * U l`. -/
theorem perWilsonActionAlongGeodesic_eq_perWilsonActionV3 {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ l, LoopEquations.IsInsuN (X l)) (t : ℝ) :
    perWilsonActionAlongGeodesic β Λ U X t =
      V3.perWilsonActionV3 β Λ (fun l => LatticeSchwingerDyson.expSU (X l) (hX l) t * U l) := by
  unfold perWilsonActionAlongGeodesic V3.perWilsonActionV3 V3.perPlaquetteDensityV3
  refine congrArg (β * ·) (Finset.sum_congr rfl fun p _ => ?_)
  refine congrArg (fun z : ℂ => 1 - ((1 : ℝ) / (N : ℝ)) * z.re) (congrArg Matrix.trace ?_)
  have hinv : ∀ l : V3.PerLinkV3 Λ,
      ((LatticeSchwingerDyson.expSU (X l) (hX l) t * U l)⁻¹).1 =
        ((U l)⁻¹).1 * NormedSpace.exp ((-t) • X l) := by
    intro l
    have hst : ((LatticeSchwingerDyson.expSU (X l) (hX l) t * U l)⁻¹).1 =
        star (NormedSpace.exp (t • X l) * (U l).1) := rfl
    rw [hst, star_mul, exp_neg_smul_eq_star_exp_smul (hX l) t]
    rfl
  unfold perPlaquetteCurveMat V3.perPlaquetteHolonomyV3
  change _ = ((LatticeSchwingerDyson.expSU _ _ t * U _).1 *
    (LatticeSchwingerDyson.expSU _ _ t * U _).1 *
    ((LatticeSchwingerDyson.expSU _ _ t * U _)⁻¹).1 *
    ((LatticeSchwingerDyson.expSU _ _ t * U _)⁻¹).1)
  rw [hinv, hinv]
  rfl

private def perPlaqPT1 {N : ℕ} {Λ : SymmetricBox}
    (_U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
    (p : V3.PerPlaquetteV3 Λ) : Matrix (Fin N) (Fin N) ℂ :=
  X (p.1, p.2.1.1)

private def perPlaqPT2 {N : ℕ} {Λ : SymmetricBox}
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
    (p : V3.PerPlaquetteV3 Λ) : Matrix (Fin N) (Fin N) ℂ :=
  (U (p.1, p.2.1.1)).1 * X (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2) * ((U (p.1, p.2.1.1))⁻¹).1

private def perPlaqPT3 {N : ℕ} {Λ : SymmetricBox}
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
    (p : V3.PerPlaquetteV3 Λ) : Matrix (Fin N) (Fin N) ℂ :=
  let W := U (p.1, p.2.1.1) * U (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2) *
    (U (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1))⁻¹;
  -(W.1 * X (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1) * (W⁻¹).1)

private def perPlaqPT4 {N : ℕ} {Λ : SymmetricBox}
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
    (p : V3.PerPlaquetteV3 Λ) : Matrix (Fin N) (Fin N) ℂ :=
  let W := V3.perPlaquetteHolonomyV3 U p;
  -(W.1 * X (p.1, p.2.1.2) * (W⁻¹).1)

private def perPlaqHessKernel {N : ℕ} {Λ : SymmetricBox}
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
    (p : V3.PerPlaquetteV3 Λ) : Matrix (Fin N) (Fin N) ℂ :=
  let Y1 := perPlaqPT1 U X p
  let Y2 := perPlaqPT2 U X p
  let Y3 := perPlaqPT3 U X p
  let Y4 := perPlaqPT4 U X p
  Y1 * Y1 + Y2 * Y2 + Y3 * Y3 + Y4 * Y4 +
    (2 : ℂ) • (Y1 * Y2 + Y1 * Y3 + Y1 * Y4 + Y2 * Y3 + Y2 * Y4 + Y3 * Y4)

private lemma perPlaquetteCurveMat_eq_exp_pt {N : ℕ} {Λ : SymmetricBox}
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ)
    (p : V3.PerPlaquetteV3 Λ) (t : ℝ) :
    perPlaquetteCurveMat U X p t =
      NormedSpace.exp (t • perPlaqPT1 U X p) *
      NormedSpace.exp (t • perPlaqPT2 U X p) *
      NormedSpace.exp (t • perPlaqPT3 U X p) *
      NormedSpace.exp (t • perPlaqPT4 U X p) *
      (V3.perPlaquetteHolonomyV3 U p).1 := by
  let g1 : SUN N := U (p.1, p.2.1.1)
  let g2 : SUN N := U (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2)
  let g3 : SUN N := U (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1)
  let g4 : SUN N := U (p.1, p.2.1.2)
  let W3 : SUN N := g1 * g2 * g3⁻¹
  let W4 : SUN N := V3.perPlaquetteHolonomyV3 U p
  have h2 : NormedSpace.exp (t • perPlaqPT2 U X p) =
      g1.1 * NormedSpace.exp (t • X (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2)) * (g1⁻¹).1 := by
    rw [exp_conj_sun g1]; congr 1
    change t • (g1.1 * X (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2) * (g1⁻¹).1) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  have h3 : NormedSpace.exp (t • perPlaqPT3 U X p) =
      W3.1 * NormedSpace.exp ((-t) • X (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1)) * (W3⁻¹).1 := by
    rw [exp_conj_sun W3]; congr 1
    change t • -(W3.1 * X (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1) * (W3⁻¹).1) = _
    simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have h4 : NormedSpace.exp (t • perPlaqPT4 U X p) =
      W4.1 * NormedSpace.exp ((-t) • X (p.1, p.2.1.2)) * (W4⁻¹).1 := by
    rw [exp_conj_sun W4]; congr 1
    change t • -(W4.1 * X (p.1, p.2.1.2) * (W4⁻¹).1) = _
    simp only [smul_neg, neg_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  have hW4invW4 : (W4⁻¹).1 * W4.1 = 1 := by
    change (W4⁻¹ * W4).1 = 1; rw [inv_mul_cancel]; rfl
  have hW3invW4 : (W3⁻¹).1 * W4.1 = (g4⁻¹).1 := by
    change (W3⁻¹ * (W3 * g4⁻¹)).1 = (g4⁻¹).1
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hg1invW3 : (g1⁻¹).1 * W3.1 = (g2 * g3⁻¹).1 := by
    change (g1⁻¹ * (g1 * g2 * g3⁻¹)).1 = (g2 * g3⁻¹).1
    rw [mul_assoc g1 g2 g3⁻¹, ← mul_assoc g1⁻¹ g1, inv_mul_cancel, one_mul]
  rw [h2, h3, h4]
  change _ = NormedSpace.exp (t • X (p.1, p.2.1.1)) *
    (g1.1 * NormedSpace.exp (t • X (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2)) * (g1⁻¹).1) *
    (W3.1 * NormedSpace.exp ((-t) • X (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1)) * (W3⁻¹).1) *
    (W4.1 * NormedSpace.exp ((-t) • X (p.1, p.2.1.2)) * (W4⁻¹).1) * W4.1
  calc perPlaquetteCurveMat U X p t
      = (NormedSpace.exp (t • X (p.1, p.2.1.1)) * g1.1) *
        (NormedSpace.exp (t • X (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2)) * (g2 * g3⁻¹).1) *
        (NormedSpace.exp ((-t) • X (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1)) * (g4⁻¹).1) *
        NormedSpace.exp ((-t) • X (p.1, p.2.1.2)) := by
          unfold perPlaquetteCurveMat
          dsimp only [g1, g2, g3, g4]
          simp only [Submonoid.coe_mul, Matrix.mul_assoc]
    _ = NormedSpace.exp (t • X (p.1, p.2.1.1)) *
        (g1.1 * NormedSpace.exp (t • X (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2)) * ((g1⁻¹).1 * W3.1)) *
        (NormedSpace.exp ((-t) • X (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1)) * ((W3⁻¹).1 * W4.1)) *
        (NormedSpace.exp ((-t) • X (p.1, p.2.1.2)) * ((W4⁻¹).1 * W4.1)) := by
          rw [hg1invW3, hW3invW4, hW4invW4, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma perWilsonActionHessian_eq_sum_plaq {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (U : V3.PerConfigV3 N Λ) (X : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ) :
    perWilsonActionHessian β Λ U X =
      β * ∑ p : V3.PerPlaquetteV3 Λ,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (perPlaqHessKernel U X p *
            (V3.perPlaquetteHolonomyV3 U p).1)).re) := by
  have hplaq : ∀ p : V3.PerPlaquetteV3 Λ, ∃ g' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt
        (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (perPlaquetteCurveMat U X p s)).re)
        (g' t) t) ∧
      HasDerivAt g'
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (perPlaqHessKernel U X p *
            (V3.perPlaquetteHolonomyV3 U p).1)).re) 0 := by
    intro p
    obtain ⟨g', hg1, hg2⟩ := hasSecondDeriv_plaquetteDensity (N := N)
      (perPlaqPT1 U X p) (perPlaqPT2 U X p) (perPlaqPT3 U X p) (perPlaqPT4 U X p)
      (V3.perPlaquetteHolonomyV3 U p).1
    refine ⟨g', fun t => ?_, hg2⟩
    have heq : (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (perPlaquetteCurveMat U X p s)).re) =
        (fun s : ℝ => 1 - ((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (NormedSpace.exp (s • perPlaqPT1 U X p) * NormedSpace.exp (s • perPlaqPT2 U X p) *
            NormedSpace.exp (s • perPlaqPT3 U X p) * NormedSpace.exp (s • perPlaqPT4 U X p) *
            (V3.perPlaquetteHolonomyV3 U p).1)).re) :=
      funext fun s => by rw [perPlaquetteCurveMat_eq_exp_pt U X p s]
    rw [heq]
    exact hg1 t
  choose g' hg1 hg2 using hplaq
  have h1 : ∀ t : ℝ, HasDerivAt (perWilsonActionAlongGeodesic β Λ U X)
      (β * ∑ p : V3.PerPlaquetteV3 Λ, g' p t) t := fun t =>
    (HasDerivAt.fun_sum fun p _ => hg1 p t).const_mul β
  have hderiv1 : deriv (perWilsonActionAlongGeodesic β Λ U X) =
      fun t => β * ∑ p : V3.PerPlaquetteV3 Λ, g' p t :=
    funext fun t => (h1 t).deriv
  have h2 : HasDerivAt (fun t => β * ∑ p : V3.PerPlaquetteV3 Λ, g' p t)
      (β * ∑ p : V3.PerPlaquetteV3 Λ,
        (-((1 : ℝ) / (N : ℝ)) *
          (Matrix.trace (perPlaqHessKernel U X p *
            (V3.perPlaquetteHolonomyV3 U p).1)).re)) 0 :=
    (HasDerivAt.fun_sum fun p _ => hg2 p).const_mul β
  unfold perWilsonActionHessian
  rw [hderiv1]
  exact h2.deriv

/-- Well-defined `ℤ/2ℤ` coordinate parity on the even periodic torus `V3.PerTorusV3 Λ`. -/
def perCoordZ2 {Λ : SymmetricBox} (x : V3.PerTorusV3 Λ) (μ : Fin 4) : ZMod 2 :=
  Fin.cases
    (ZMod.castHom (dvd_mul_right 2 Λ.Lt) (ZMod 2) x.1)
    (fun i => ZMod.castHom (dvd_mul_right 2 Λ.Ls) (ZMod 2) (x.2 i))
    μ

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma perCoordZ2_perShiftV3 {Λ : SymmetricBox} (x : V3.PerTorusV3 Λ) (μ ν : Fin 4) :
    perCoordZ2 (V3.perShiftV3 x μ) ν = perCoordZ2 x ν + if ν = μ then 1 else 0 := by
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp [perCoordZ2, V3.perShiftV3, map_add]
  · simp [perCoordZ2, V3.perShiftV3]
  · simp [perCoordZ2, V3.perShiftV3, Ne.symm (Fin.succ_ne_zero i)]
  · by_cases hji : j = i
    · subst hji; simp [perCoordZ2, V3.perShiftV3, map_add]
    · simp [perCoordZ2, V3.perShiftV3, hji]

lemma perCoordZ2_perUnshiftV3 {Λ : SymmetricBox} (x : V3.PerTorusV3 Λ) (μ ν : Fin 4) :
    perCoordZ2 (perUnshiftV3 x μ) ν = perCoordZ2 x ν - if ν = μ then 1 else 0 := by
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp [perCoordZ2, perUnshiftV3, map_sub]
  · simp [perCoordZ2, perUnshiftV3]
  · simp [perCoordZ2, perUnshiftV3, Ne.symm (Fin.succ_ne_zero i)]
  · by_cases hji : j = i
    · subst hji; simp [perCoordZ2, perUnshiftV3, map_sub]
    · simp [perCoordZ2, perUnshiftV3, hji]

/-- `ℤ/2ℤ` link phase `∑_{ν < μ} x_ν (mod 2)` on `V3.PerTorusV3 Λ`. -/
def perLinkPhaseZ2 {Λ : SymmetricBox} (l : V3.PerLinkV3 Λ) : ZMod 2 :=
  ∑ ν : Fin 4, if ν < l.2 then perCoordZ2 l.1 ν else 0

/-- Group homomorphism `(ZMod 2, +) → {1, Z_N} ⊆ SU(N)`. -/
def powPiFluxZ2 {N : ℕ} (hN : 2 ≤ N) (b : ZMod 2) : SUN N :=
  if b = 0 then 1 else piFluxSUN hN

lemma powPiFluxZ2_add {N : ℕ} (hN : 2 ≤ N) (a b : ZMod 2) :
    powPiFluxZ2 hN (a + b) = powPiFluxZ2 hN a * powPiFluxZ2 hN b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [powPiFluxZ2, piFluxSUN_mul_self hN, show (1 : ZMod 2) + 1 = 0 by decide]

lemma powPiFluxZ2_inv {N : ℕ} (hN : 2 ≤ N) (a : ZMod 2) :
    (powPiFluxZ2 hN a)⁻¹ = powPiFluxZ2 hN (-a) := by
  rcases zmod2_cases a with rfl | rfl <;>
    simp [powPiFluxZ2, piFluxSUN_inv hN, show -(1 : ZMod 2) = 1 by decide]

lemma conj_powPiFluxZ2_piFluxGen {N : ℕ} (hN : 2 ≤ N) (a : ZMod 2) :
    (powPiFluxZ2 hN a).1 * piFluxGen hN * ((powPiFluxZ2 hN a)⁻¹).1 = piFluxGen hN := by
  rcases zmod2_cases a with rfl | rfl
  · simp [powPiFluxZ2]
  · change (if (1 : ZMod 2) = 0 then (1 : SUN N) else piFluxSUN hN).1 * piFluxGen hN *
      ((if (1 : ZMod 2) = 0 then (1 : SUN N) else piFluxSUN hN)⁻¹).1 = piFluxGen hN
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    rw [piFluxSUN_inv hN]
    change piFluxMat N * piFluxGen hN * piFluxMat N = piFluxGen hN
    rw [piFluxMat_mul_piFluxGen hN, Matrix.neg_mul, piFluxGen_mul_piFluxMat hN, neg_neg]

/-- Exact periodic `π`-flux background on `V3.PerTorusV3 Λ` (automatically in temporal axial gauge). -/
def perPiFluxConfig {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) : V3.PerConfigV3 N Λ :=
  fun l => powPiFluxZ2 hN (perLinkPhaseZ2 l)

lemma perPiFluxConfig_temporal_eq_one {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (x : V3.PerTorusV3 Λ) :
    perPiFluxConfig hN Λ (x, 0) = 1 := by
  unfold perPiFluxConfig perLinkPhaseZ2 powPiFluxZ2
  simp

/-- Every periodic plaquette on `V3.PerTorusV3 Λ` has exact holonomy `Z_N` under `perPiFluxConfig`. -/
theorem perPlaquetteHolonomyV3_perPiFluxConfig {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (p : V3.PerPlaquetteV3 Λ) :
    V3.perPlaquetteHolonomyV3 (perPiFluxConfig hN Λ) p = piFluxSUN hN := by
  unfold V3.perPlaquetteHolonomyV3 perPiFluxConfig
  rw [powPiFluxZ2_inv, powPiFluxZ2_inv, ← powPiFluxZ2_add, ← powPiFluxZ2_add, ← powPiFluxZ2_add]
  have hlt : p.2.1.1 < p.2.1.2 := p.2.2
  have hph3 : perLinkPhaseZ2 (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1) =
      perLinkPhaseZ2 (p.1, p.2.1.1) := by
    unfold perLinkPhaseZ2
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with hν
    · have hne : ν ≠ p.2.1.2 := ne_of_lt (lt_trans hν hlt)
      simp [perCoordZ2_perShiftV3, hne]
    · rfl
  have hph24 : perLinkPhaseZ2 (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2) -
      perLinkPhaseZ2 (p.1, p.2.1.2) = 1 := by
    unfold perLinkPhaseZ2
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ ν : Fin 4,
        (if ν < p.2.1.2 then perCoordZ2 (V3.perShiftV3 p.1 p.2.1.1) ν else 0) -
          (if ν < p.2.1.2 then perCoordZ2 p.1 ν else 0) =
        if ν = p.2.1.1 then 1 else 0 := by
      intro ν
      rw [perCoordZ2_perShiftV3]
      by_cases hν : ν = p.2.1.1
      · subst hν; simp [hlt]
      · split_ifs <;> simp [hν]
    simp_rw [hpt]
    simp
  have hsum : perLinkPhaseZ2 (p.1, p.2.1.1) +
      perLinkPhaseZ2 (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2) +
      -perLinkPhaseZ2 (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1) +
      -perLinkPhaseZ2 (p.1, p.2.1.2) = 1 := by
    rw [hph3]
    calc perLinkPhaseZ2 (p.1, p.2.1.1) +
          perLinkPhaseZ2 (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2) +
          -perLinkPhaseZ2 (p.1, p.2.1.1) +
          -perLinkPhaseZ2 (p.1, p.2.1.2)
        = perLinkPhaseZ2 (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2) -
          perLinkPhaseZ2 (p.1, p.2.1.2) := by ring
      _ = 1 := hph24
  rw [hsum]
  unfold powPiFluxZ2
  simp

/-- Periodic checkerboard site parity sign on `V3.PerTorusV3 Λ`. -/
def perSiteSign {Λ : SymmetricBox} (x : V3.PerTorusV3 Λ) : ℝ :=
  if (∑ μ : Fin 4, perCoordZ2 x μ) = 0 then 1 else -1

lemma perSiteSign_sq {Λ : SymmetricBox} (x : V3.PerTorusV3 Λ) :
    (perSiteSign x) ^ 2 = 1 := by
  unfold perSiteSign; split_ifs <;> norm_num

lemma perSiteSign_perShiftV3 {Λ : SymmetricBox} (x : V3.PerTorusV3 Λ) (μ : Fin 4) :
    perSiteSign (V3.perShiftV3 x μ) = -perSiteSign x := by
  have hsum : ∑ ν : Fin 4, perCoordZ2 (V3.perShiftV3 x μ) ν =
      (∑ ν : Fin 4, perCoordZ2 x ν) + 1 := by
    simp_rw [perCoordZ2_perShiftV3, Finset.sum_add_distrib]
    simp
  unfold perSiteSign
  rw [hsum]
  rcases zmod2_cases (∑ ν : Fin 4, perCoordZ2 x ν) with h | h <;>
    simp [h, show (1 : ZMod 2) + 1 = 0 by decide]

lemma perSiteSign_perUnshiftV3 {Λ : SymmetricBox} (x : V3.PerTorusV3 Λ) (μ : Fin 4) :
    perSiteSign (perUnshiftV3 x μ) = -perSiteSign x := by
  have hsum : ∑ ν : Fin 4, perCoordZ2 (perUnshiftV3 x μ) ν =
      (∑ ν : Fin 4, perCoordZ2 x ν) - 1 := by
    simp_rw [perCoordZ2_perUnshiftV3, Finset.sum_sub_distrib]
    simp
  unfold perSiteSign
  rw [hsum]
  rcases zmod2_cases (∑ ν : Fin 4, perCoordZ2 x ν) with h | h <;>
    simp [h, show (0 : ZMod 2) - 1 = 1 by decide]

/-- Periodic spatial checkerboard tangent mode `X_per(x, μ) = (-1)^{∑ x} s_μ T_{(0,1)}` on `PerTorusV3 Λ`. -/
def perCbTangent {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) :
    V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ :=
  fun l => (perSiteSign l.1 * cbDirSign l.2) • piFluxGen hN

lemma perCbTangent_isInsuN {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (l : V3.PerLinkV3 Λ) :
    LoopEquations.IsInsuN (perCbTangent hN Λ l) :=
  isInsuN_real_smul _ (piFluxGen_isInsuN hN)

lemma perCbTangent_temporal_eq_zero {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (x : V3.PerTorusV3 Λ) :
    perCbTangent hN Λ (x, 0) = 0 := by
  unfold perCbTangent cbDirSign; simp

/-- `perCbTangent` satisfies exact horizontal Coulomb/Landau gauge `D_U^* X = 0` at every site. -/
theorem perCovDiv_perPiFlux_perCbTangent {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (x : V3.PerTorusV3 Λ) :
    perCovDiv (perPiFluxConfig hN Λ) (perCbTangent hN Λ) x = 0 := by
  unfold perCovDiv
  have hterm : ∀ μ : Fin 4,
      perCbTangent hN Λ (x, μ) -
        ((perPiFluxConfig hN Λ (perUnshiftV3 x μ, μ))⁻¹).1 *
          perCbTangent hN Λ (perUnshiftV3 x μ, μ) *
          (perPiFluxConfig hN Λ (perUnshiftV3 x μ, μ)).1 =
      (2 * perSiteSign x * cbDirSign μ) • piFluxGen hN := by
    intro μ
    unfold perCbTangent perPiFluxConfig
    have hinv : ((powPiFluxZ2 hN (perLinkPhaseZ2 (perUnshiftV3 x μ, μ)))⁻¹).1 *
        ((perSiteSign (perUnshiftV3 x μ) * cbDirSign μ) • piFluxGen hN) *
        (powPiFluxZ2 hN (perLinkPhaseZ2 (perUnshiftV3 x μ, μ))).1 =
        (perSiteSign (perUnshiftV3 x μ) * cbDirSign μ) • piFluxGen hN := by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have h1 := conj_powPiFluxZ2_piFluxGen hN (-(perLinkPhaseZ2 (perUnshiftV3 x μ, μ)))
      rw [← powPiFluxZ2_inv hN, inv_inv] at h1
      exact h1
    rw [hinv, perSiteSign_perUnshiftV3, ← sub_smul]
    congr 1
    ring
  simp_rw [hterm, ← Finset.sum_smul]
  have hzero : ∑ μ : Fin 4, 2 * perSiteSign x * cbDirSign μ = 0 := by
    rw [Fin.sum_univ_four]
    unfold cbDirSign
    norm_num
  rw [hzero, zero_smul]

/-- Exact strictly positive `g₁`-norm squared of `perCbTangent` on `V3.PerTorusV3 Λ`. -/
theorem sum_g1NormSq_perCbTangent {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) :
    (∑ l : V3.PerLinkV3 Λ, g1NormSq (perCbTangent hN Λ l)) =
      2 * (Fintype.card (V3.PerTorusV3 Λ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hsite : ∀ x : V3.PerTorusV3 Λ,
      ∑ μ : Fin 4, g1NormSq (perCbTangent hN Λ (x, μ)) = 2 := by
    intro x
    rw [Fin.sum_univ_four]
    unfold perCbTangent cbDirSign
    simp only [g1NormSq_real_smul, show g1NormSq (piFluxGen hN) = 1 from g1NormSq_gellMann N _,
      mul_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_pow two_ne_zero,
      mul_neg, mul_one, neg_sq, perSiteSign_sq]
    norm_num
  simp_rw [hsite, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma sum_g1NormSq_perCbTangent_pos {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) :
    0 < ∑ l : V3.PerLinkV3 Λ, g1NormSq (perCbTangent hN Λ l) := by
  rw [sum_g1NormSq_perCbTangent hN Λ]
  have hcard : 0 < Fintype.card (V3.PerTorusV3 Λ) := Fintype.card_pos
  have hreal : (0 : ℝ) < (Fintype.card (V3.PerTorusV3 Λ) : ℝ) := by exact_mod_cast hcard
  linarith

/-- **Universal Hard Single-Scale Ceiling on `V3.PerTorusV3 Λ`**:
    `perWilsonActionHessian β Λ U_per X_per = -(8 β / N) ∑ g₁(X_per)` identically on every
    anisotropic even periodic torus `PerTorusV3 Λ` (zero finite-size loss, even on `Ls = Lt = 1`). -/
theorem perWilsonActionHessian_perPiFlux_perCbTangent {N : ℕ} (hN : 2 ≤ N)
    (Λ : SymmetricBox) (β : ℝ) :
    perWilsonActionHessian β Λ (perPiFluxConfig hN Λ) (perCbTangent hN Λ) =
      -(8 * β / (N : ℝ)) *
        (∑ l : V3.PerLinkV3 Λ, g1NormSq (perCbTangent hN Λ l)) := by
  rw [perWilsonActionHessian_eq_sum_plaq]
  have hconj_mul : ∀ (A B : SUN N),
      (A.1 * piFluxGen hN * (A⁻¹).1 = piFluxGen hN) →
      (B.1 * piFluxGen hN * (B⁻¹).1 = piFluxGen hN) →
      (A * B).1 * piFluxGen hN * ((A * B)⁻¹).1 = piFluxGen hN := by
    intro A B hA hB
    calc (A * B).1 * piFluxGen hN * ((A * B)⁻¹).1
        = A.1 * (B.1 * piFluxGen hN * (B⁻¹).1) * (A⁻¹).1 := by
            rw [mul_inv_rev]; simp only [Submonoid.coe_mul, Matrix.mul_assoc]
      _ = A.1 * piFluxGen hN * (A⁻¹).1 := by rw [hB]
      _ = piFluxGen hN := hA
  have hconj_inv : ∀ (A : SUN N),
      (A.1 * piFluxGen hN * (A⁻¹).1 = piFluxGen hN) →
      (A⁻¹).1 * piFluxGen hN * ((A⁻¹)⁻¹).1 = piFluxGen hN := by
    intro A hA
    rw [inv_inv]
    have hmul : (A⁻¹).1 * A.1 = 1 := by
      change (A⁻¹ * A).1 = 1; rw [inv_mul_cancel]; rfl
    calc (A⁻¹).1 * piFluxGen hN * A.1
        = (A⁻¹).1 * (A.1 * piFluxGen hN * (A⁻¹).1) * A.1 := by rw [hA]
      _ = ((A⁻¹).1 * A.1) * piFluxGen hN * ((A⁻¹).1 * A.1) := by simp only [Matrix.mul_assoc]
      _ = piFluxGen hN := by rw [hmul, Matrix.one_mul, Matrix.mul_one]
  have hconj_link : ∀ l : V3.PerLinkV3 Λ,
      (perPiFluxConfig hN Λ l).1 * piFluxGen hN * ((perPiFluxConfig hN Λ l)⁻¹).1 =
        piFluxGen hN := fun l => conj_powPiFluxZ2_piFluxGen hN _
  have hconj_smul : ∀ (W : SUN N) (r : ℝ),
      (W.1 * piFluxGen hN * (W⁻¹).1 = piFluxGen hN) →
      W.1 * (r • piFluxGen hN) * (W⁻¹).1 = r • piFluxGen hN := by
    intro W r hW; simp only [Matrix.mul_smul, Matrix.smul_mul, hW]
  let d1 : V3.PerPlaquetteV3 Λ → ℝ := fun p =>
    perSiteSign p.1 * cbDirSign p.2.1.1 +
    perSiteSign (V3.perShiftV3 p.1 p.2.1.1) * cbDirSign p.2.1.2 -
    perSiteSign (V3.perShiftV3 p.1 p.2.1.2) * cbDirSign p.2.1.1 -
    perSiteSign p.1 * cbDirSign p.2.1.2
  have hplaq_term : ∀ p : V3.PerPlaquetteV3 Λ,
      (-((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (perPlaqHessKernel (perPiFluxConfig hN Λ) (perCbTangent hN Λ) p *
          (V3.perPlaquetteHolonomyV3 (perPiFluxConfig hN Λ) p).1)).re) =
      -(1 / (2 * (N : ℝ))) * (d1 p) ^ 2 := by
    intro p
    have hW1 := hconj_link (p.1, p.2.1.1)
    have hW2 := hconj_link (V3.perShiftV3 p.1 p.2.1.1, p.2.1.2)
    have hW3 := hconj_link (V3.perShiftV3 p.1 p.2.1.2, p.2.1.1)
    have hW4 := hconj_link (p.1, p.2.1.2)
    have hW123 := hconj_mul _ _ (hconj_mul _ _ hW1 hW2) (hconj_inv _ hW3)
    have hW1234 := hconj_mul _ _ hW123 (hconj_inv _ hW4)
    have hY1 : perPlaqPT1 (perPiFluxConfig hN Λ) (perCbTangent hN Λ) p =
        (perSiteSign p.1 * cbDirSign p.2.1.1) • piFluxGen hN := rfl
    have hY2 : perPlaqPT2 (perPiFluxConfig hN Λ) (perCbTangent hN Λ) p =
        (perSiteSign (V3.perShiftV3 p.1 p.2.1.1) * cbDirSign p.2.1.2) • piFluxGen hN :=
      hconj_smul _ _ hW1
    have hY3 : perPlaqPT3 (perPiFluxConfig hN Λ) (perCbTangent hN Λ) p =
        (-(perSiteSign (V3.perShiftV3 p.1 p.2.1.2) * cbDirSign p.2.1.1)) • piFluxGen hN := by
      unfold perPlaqPT3 perCbTangent
      dsimp only
      rw [hconj_smul _ _ hW123, neg_smul]
    have hY4 : perPlaqPT4 (perPiFluxConfig hN Λ) (perCbTangent hN Λ) p =
        (-(perSiteSign p.1 * cbDirSign p.2.1.2)) • piFluxGen hN := by
      unfold perPlaqPT4 perCbTangent V3.perPlaquetteHolonomyV3
      dsimp only
      rw [hconj_smul _ _ hW1234, neg_smul]
    have hker : perPlaqHessKernel (perPiFluxConfig hN Λ) (perCbTangent hN Λ) p =
        ((d1 p) ^ 2 : ℝ) • (piFluxGen hN * piFluxGen hN) := by
      unfold perPlaqHessKernel
      rw [hY1, hY2, hY3, hY4]
      have hsmul_mul : ∀ (a b : ℝ),
          (a • piFluxGen hN) * (b • piFluxGen hN) = (a * b) • (piFluxGen hN * piFluxGen hN) := by
        intro a b; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h2smul : ∀ (M : Matrix (Fin N) (Fin N) ℂ), (2 : ℂ) • M = (2 : ℝ) • M := by
        intro M; rw [real_smul_eq_ofReal_smul]; norm_num
      simp only [hsmul_mul, h2smul, ← add_smul, smul_smul]
      congr 1
      dsimp only [d1]
      ring
    rw [hker, perPlaquetteHolonomyV3_perPiFluxConfig hN Λ p,
      real_smul_eq_ofReal_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    change -((1 : ℝ) / (N : ℝ)) * ((d1 p) ^ 2 *
      (Matrix.trace (piFluxGen hN * piFluxGen hN * piFluxMat N)).re) = _
    rw [trace_piFluxGen_sq_mul_piFluxMat hN]
    ring
  simp_rw [hplaq_term, ← Finset.mul_sum]
  have hd1_sum : ∑ p : V3.PerPlaquetteV3 Λ, (d1 p) ^ 2 =
      32 * (Fintype.card (V3.PerTorusV3 Λ) : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hsite : ∀ x : V3.PerTorusV3 Λ,
        ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 }, (d1 (x, q)) ^ 2 = 32 := by
      intro x
      have hq : ∀ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
          (d1 (x, q)) ^ 2 = 4 * (cbDirSign q.1.1 - cbDirSign q.1.2) ^ 2 := by
        intro q
        dsimp only [d1]
        rw [perSiteSign_perShiftV3, perSiteSign_perShiftV3]
        have hsq : (perSiteSign x * cbDirSign q.1.1 +
            -perSiteSign x * cbDirSign q.1.2 -
            -perSiteSign x * cbDirSign q.1.1 -
            perSiteSign x * cbDirSign q.1.2) ^ 2 =
            4 * (perSiteSign x) ^ 2 * (cbDirSign q.1.1 - cbDirSign q.1.2) ^ 2 := by ring
        rw [hsq, perSiteSign_sq, mul_one]
      simp_rw [hq]
      -- Direct evaluation over all 6 ordered pairs in Fin 4
      let f : Fin 4 × Fin 4 → ℝ := fun p =>
        if p.1 < p.2 then 4 * (cbDirSign p.1 - cbDirSign p.2) ^ 2 else 0
      have hsub : (∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
          4 * (cbDirSign q.1.1 - cbDirSign q.1.2) ^ 2) =
          ∑ p : Fin 4 × Fin 4, f p := by
        have h := Fintype.sum_subtype_add_sum_subtype (fun p : Fin 4 × Fin 4 => p.1 < p.2) f
        have h1 : (∑ q : { p : Fin 4 × Fin 4 // p.1 < p.2 }, f q.1) =
            ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
              4 * (cbDirSign q.1.1 - cbDirSign q.1.2) ^ 2 :=
          Finset.sum_congr rfl fun q _ => by simp [f, q.2]
        have h2 : (∑ q : { p : Fin 4 × Fin 4 // ¬ p.1 < p.2 }, f q.1) = 0 :=
          Finset.sum_eq_zero fun q _ => by simp [f, q.2]
        linarith
      rw [hsub, Fintype.sum_prod_type]
      simp only [f, Fin.sum_univ_four, cbDirSign]
      norm_num
    simp_rw [hsite, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hd1_sum, sum_g1NormSq_perCbTangent hN Λ]
  ring

theorem perPiFlux_breaks_above_N2_div_32 {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ)
    (hβ : (N : ℝ) ^ 2 / 32 < β) :
    ((N : ℝ) / 4) * (∑ l : V3.PerLinkV3 Λ, g1NormSq (perCbTangent hN Λ l)) +
      perWilsonActionHessian β Λ (perPiFluxConfig hN Λ) (perCbTangent hN Λ) < 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnorm_pos := sum_g1NormSq_perCbTangent_pos hN Λ
  rw [perWilsonActionHessian_perPiFlux_perCbTangent hN Λ β]
  have hcoeff : (N : ℝ) / 4 + -(8 * β / (N : ℝ)) < 0 := by
    have h32 : (N : ℝ) ^ 2 < 32 * β := by linarith
    have hlt : (N : ℝ) / 4 < 8 * β / (N : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hNpos]
      nlinarith
    linarith
  have hfac : ((N : ℝ) / 4) * (∑ l : V3.PerLinkV3 Λ, g1NormSq (perCbTangent hN Λ l)) +
      -(8 * β / (N : ℝ)) * (∑ l : V3.PerLinkV3 Λ, g1NormSq (perCbTangent hN Λ l)) =
      ((N : ℝ) / 4 + -(8 * β / (N : ℝ))) *
        (∑ l : V3.PerLinkV3 Λ, g1NormSq (perCbTangent hN Λ l)) := by ring
  rw [hfac]
  exact mul_neg_of_neg_of_pos hcoeff hnorm_pos

/-! ## 4. Genuine `ℤ_N` Center-Vortex Witness in Complete Maximal-Tree Axial Gauge -/

/-- Genuine `ℤ_N` center-vortex configuration `U^{cv}_{(x,μ)} = z_{⌊N/2⌋}^{∑_{ν < μ} x_ν}`
    in complete maximal-tree axial gauge. -/
def centerVortexConfig {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox) : FiniteBoxConfig N Λ :=
  fun l => CenterVortices.centerElement N (by omega) (((N / 2 : ℕ) : ℤ) * linkPhase l.1)

theorem centerVortexConfig_eq_one_on_tree {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (l : Λ.boxLinks) (hl : l.1 ∈ boxAxialSpanningTree Λ) :
    centerVortexConfig hN Λ l = 1 := by
  have htree : BalabanLaplacian.isAxialTreeLink l.1 := (Finset.mem_filter.mp hl).2
  have hphase : linkPhase l.1 = 0 := by
    unfold linkPhase
    refine Finset.sum_eq_zero fun ν _ => ?_
    split_ifs with hlt
    · exact htree ν hlt
    · rfl
  unfold centerVortexConfig
  rw [hphase, mul_zero, CenterVortices.centerElement_zero]

theorem plaquetteHolonomy_centerVortexConfig {N : ℕ} (hN : 2 ≤ N) (Λ : SymmetricBox)
    (p : Plaquette) (hp : p ∈ Λ.boxPlaquettes) :
    plaquetteHolonomy (extendBoxConfig (centerVortexConfig hN Λ)) p =
      CenterVortices.centerElement N (by omega) ((N / 2 : ℕ) : ℤ) := by
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hp
  have hlt : p.dir1 < p.dir2 := dir1_lt_dir2_of_mem_boxPlaquettes hp
  unfold plaquetteHolonomy extendBoxConfig
  simp only [hl1, hl2, hl3, hl4, ↓reduceDIte, centerVortexConfig]
  rw [← CenterVortices.centerElement_neg, ← CenterVortices.centerElement_neg,
    ← CenterVortices.centerElement_add, ← CenterVortices.centerElement_add,
    ← CenterVortices.centerElement_add]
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
  congr 1
  have hph2 : linkPhase ⟨shiftSite p.site p.dir1, p.dir2⟩ = linkPhase ⟨p.site, p.dir2⟩ + 1 := by
    linarith
  rw [hph3, hph2]
  ring

/-- Exact trace pairing `Re Tr(T_{(0,1)}² z_k) = -(1/2) cos(2π k / N)`. -/
lemma trace_piFluxGen_sq_mul_centerElement {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    (Matrix.trace (piFluxGen hN * piFluxGen hN *
      (CenterVortices.centerElement N (by omega) (k : ℤ)).1)).re =
    -(1 / 2 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  rw [CenterVortices.centerElement_val, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul]
  unfold piFluxGen
  rw [trace_gellMann]
  simp only [↓reduceIte]
  rw [CenterVortices.centerPhase_eq_exp_ofReal_mul_I]
  have hmul : Complex.exp (((2 * Real.pi * ((k : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
      (-1 / 2 : ℂ) =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Exact 4D Wilson Hessian of the genuine `ℤ_N` center-vortex configuration in complete
    maximal-tree axial gauge (giving `-1` for even `N` and `-cos(π/N)` for odd `N`). -/
theorem wilsonActionHessian_centerVortex_cbTangent {N : ℕ} (hN : 2 ≤ N)
    (Λ : SymmetricBox) (β : ℝ) :
    wilsonActionHessian β Λ (centerVortexConfig hN Λ) (cbTangent hN Λ) =
      (Real.cos (2 * Real.pi * ((N / 2 : ℕ) : ℝ) / (N : ℝ)) * β / (2 * (N : ℝ))) *
        (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1)) *
        (∑ l : Λ.boxLinks, g1NormSq (cbTangent hN Λ l)) := by
  have hcomm : ∀ l : Link,
      (extendBoxConfig (centerVortexConfig hN Λ) l).1 * piFluxGen hN *
        ((extendBoxConfig (centerVortexConfig hN Λ) l)⁻¹).1 = piFluxGen hN := by
    intro l
    unfold extendBoxConfig
    split_ifs with hl
    · unfold centerVortexConfig
      rw [← CenterVortices.centerElement_neg, CenterVortices.centerElement_val,
        CenterVortices.centerElement_val, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, smul_smul,
        ← CenterVortices.centerPhase_add, neg_add_cancel, CenterVortices.centerPhase_zero, one_smul]
    · simp
  have h := wilsonActionHessian_scalar_const_holonomy β Λ (centerVortexConfig hN Λ)
    (CenterVortices.centerElement N (by omega) ((N / 2 : ℕ) : ℤ))
    (piFluxGen hN) cbCoeffRaw hcomm
    (fun p hp => plaquetteHolonomy_centerVortexConfig hN Λ p hp)
  change wilsonActionHessian β Λ (centerVortexConfig hN Λ) (cbTangent hN Λ) = _ at h
  rw [h, trace_piFluxGen_sq_mul_centerElement hN (N / 2),
    sum_plaqDiff_sq_cbCoeffRaw Λ, sum_g1NormSq_cbTangent hN Λ]
  ring

/-! ## 5. Explicit Local 100% Gauge-Invariant `SU(2)` Observable Beating O'Neill Quotienting (`β > 126 / 67`) -/

/-- General ambient 4-link plaquette trace linear in each of the four link matrices. -/
def quadTraceAmb {N : ℕ} (Λ : SymmetricBox) (p : Plaquette)
    (A1 A2 A3 A4 : Matrix (Fin N) (Fin N) ℂ) (V : BoxMatSpace Λ.boxLinks N) : ℝ :=
  -((1 : ℝ) / (N : ℝ)) *
    (∑ i : Fin N,
      matMulAmb
        (matMulAmb
          (matMulAmb
            (matMulAmb A1 (extendBoxMat V ⟨p.site, p.dir1⟩))
            (matMulAmb A2 (extendBoxMat V ⟨shiftSite p.site p.dir1, p.dir2⟩)))
          (matMulAmb (matStarAmb (extendBoxMat V ⟨shiftSite p.site p.dir2, p.dir1⟩)) A3))
        (matMulAmb (matStarAmb (extendBoxMat V ⟨p.site, p.dir2⟩)) A4) i i).re

lemma contDiff_quadTraceAmb {N : ℕ} (Λ : SymmetricBox) (p : Plaquette)
    (A1 A2 A3 A4 : Matrix (Fin N) (Fin N) ℂ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (quadTraceAmb Λ p A1 A2 A3 A4) := by
  unfold quadTraceAmb
  refine contDiff_const.mul (Complex.reCLM.contDiff.comp (ContDiff.sum fun i _ => ?_))
  let fA1 : Fin N → Fin N → ℂ := fun a b => A1 a b
  let fA2 : Fin N → Fin N → ℂ := fun a b => A2 a b
  let fA3 : Fin N → Fin N → ℂ := fun a b => A3 a b
  let fA4 : Fin N → Fin N → ℂ := fun a b => A4 a b
  have h1 := contDiff_matMulAmb (contDiff_const (c := fA1))
    (contDiff_extendBoxMat (N := N) (Λ := Λ) ⟨p.site, p.dir1⟩ n)
  have h2 := contDiff_matMulAmb (contDiff_const (c := fA2))
    (contDiff_extendBoxMat (N := N) (Λ := Λ) ⟨shiftSite p.site p.dir1, p.dir2⟩ n)
  have h3 := contDiff_matMulAmb
    (contDiff_matStarAmb (contDiff_extendBoxMat (N := N) (Λ := Λ) ⟨shiftSite p.site p.dir2, p.dir1⟩ n))
    (contDiff_const (c := fA3))
  have h4 := contDiff_matMulAmb
    (contDiff_matStarAmb (contDiff_extendBoxMat (N := N) (Λ := Λ) ⟨p.site, p.dir2⟩ n))
    (contDiff_const (c := fA4))
  have hm := contDiff_matMulAmb (contDiff_matMulAmb (contDiff_matMulAmb h1 h2) h3) h4
  exact (contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ i).comp hm)

lemma quadTraceAmb_eq_trace {N : ℕ} (Λ : SymmetricBox) (p : Plaquette)
    (A1 A2 A3 A4 : Matrix (Fin N) (Fin N) ℂ) (V : BoxMatSpace Λ.boxLinks N) :
    quadTraceAmb Λ p A1 A2 A3 A4 V =
      -((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace
          ((A1 * Matrix.of (extendBoxMat V ⟨p.site, p.dir1⟩)) *
           (A2 * Matrix.of (extendBoxMat V ⟨shiftSite p.site p.dir1, p.dir2⟩)) *
           (star (Matrix.of (extendBoxMat V ⟨shiftSite p.site p.dir2, p.dir1⟩)) * A3) *
           (star (Matrix.of (extendBoxMat V ⟨p.site, p.dir2⟩)) * A4))).re := by
  rfl

/-- Exact single-step ambient left derivative of `quadTraceAmb` (handles both 1st and 2nd derivatives). -/
lemma boxLeftDerivMatAmb_quadTraceAmb {N : ℕ} {Λ : SymmetricBox} {p : Plaquette}
    (hp : p ∈ Λ.boxPlaquettes) (l : Λ.boxLinks)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : LoopEquations.IsInsuN X)
    (A1 A2 A3 A4 : Matrix (Fin N) (Fin N) ℂ) (V : BoxMatSpace Λ.boxLinks N) :
    boxLeftDerivMatAmb l X (quadTraceAmb Λ p A1 A2 A3 A4) V =
      if l.1 = ⟨p.site, p.dir1⟩ then quadTraceAmb Λ p (A1 * X) A2 A3 A4 V
      else if l.1 = ⟨shiftSite p.site p.dir1, p.dir2⟩ then quadTraceAmb Λ p A1 (A2 * X) A3 A4 V
      else if l.1 = ⟨shiftSite p.site p.dir2, p.dir1⟩ then quadTraceAmb Λ p A1 A2 (-X * A3) A4 V
      else if l.1 = ⟨p.site, p.dir2⟩ then quadTraceAmb Λ p A1 A2 A3 (-X * A4) V
      else 0 := by
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hp
  have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct p
  -- Use directional derivative `d/dt|_{t=0} quadTraceAmb(V + t • singleLinkLeftMulCLM l X V)`
  have hd_line : HasDerivAt
      (fun t : ℝ => quadTraceAmb Λ p A1 A2 A3 A4 (V + t • singleLinkLeftMulCLM l X V))
      (boxLeftDerivMatAmb l X (quadTraceAmb Λ p A1 A2 A3 A4) V) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => V + t • singleLinkLeftMulCLM l X V)
        (singleLinkLeftMulCLM l X V) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) V).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (singleLinkLeftMulCLM l X V))
    have hf := ((contDiff_quadTraceAmb Λ p A1 A2 A3 A4 1).differentiable one_ne_zero V).hasFDerivAt
    have hf' : HasFDerivAt (quadTraceAmb Λ p A1 A2 A3 A4)
        (fderiv ℝ (quadTraceAmb Λ p A1 A2 A3 A4) V) (V + (0 : ℝ) • singleLinkLeftMulCLM l X V) := by
      simpa only [zero_smul, add_zero] using hf
    exact hf'.comp_hasDerivAt 0 hpath
  have hline_eval : ∀ (k : Link) (hk : k ∈ Λ.boxLinks) (t : ℝ),
      Matrix.of (extendBoxMat (V + t • singleLinkLeftMulCLM l X V) k) =
      Matrix.of (extendBoxMat V k) +
        if l.1 = k then t • (X * Matrix.of (extendBoxMat V k)) else 0 := by
    intro k hk t
    unfold extendBoxMat
    simp only [hk, ↓reduceDIte]
    ext i j
    by_cases hlk : l.1 = k
    · have hsub : (⟨k, hk⟩ : Λ.boxLinks) = l := Subtype.ext hlk.symm
      subst hsub
      simp only [Pi.add_apply, Pi.smul_apply, singleLinkLeftMulCLM_apply, ↓reduceIte,
        Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
      rfl
    · have hne : (⟨k, hk⟩ : Λ.boxLinks) ≠ l := fun h => hlk (congrArg Subtype.val h).symm
      simp [hlk, hne]
  have hstar_lin : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (t : ℝ),
      star (M + t • (X * M)) = star M + t • (star M * (-X)) := by
    intro M t
    rw [star_add, real_smul_eq_ofReal_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
      star_mul, hX.1, ← real_smul_eq_ofReal_smul]
  have haff : ∀ (a b : ℝ),
      (∀ t : ℝ, quadTraceAmb Λ p A1 A2 A3 A4 (V + t • singleLinkLeftMulCLM l X V) = a + t * b) →
      boxLeftDerivMatAmb l X (quadTraceAmb Λ p A1 A2 A3 A4) V = b := by
    intro a b hfun
    have hd2 : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const b)
    rw [show (fun t : ℝ => quadTraceAmb Λ p A1 A2 A3 A4 (V + t • singleLinkLeftMulCLM l X V)) =
      fun t : ℝ => a + t * b from funext hfun] at hd_line
    exact hd_line.unique hd2
  by_cases e1 : l.1 = ⟨p.site, p.dir1⟩
  · rw [if_pos e1]
    have e2 : l.1 ≠ ⟨shiftSite p.site p.dir1, p.dir2⟩ := by rw [e1]; exact h12
    have e3 : l.1 ≠ ⟨shiftSite p.site p.dir2, p.dir1⟩ := by rw [e1]; exact h13
    have e4 : l.1 ≠ ⟨p.site, p.dir2⟩ := by rw [e1]; exact h14
    refine haff (quadTraceAmb Λ p A1 A2 A3 A4 V) (quadTraceAmb Λ p (A1 * X) A2 A3 A4 V) fun t => ?_
    rw [quadTraceAmb_eq_trace, quadTraceAmb_eq_trace, quadTraceAmb_eq_trace,
      hline_eval _ hl1, hline_eval _ hl2, hline_eval _ hl3, hline_eval _ hl4,
      if_pos e1, if_neg e2, if_neg e3, if_neg e4, add_zero, add_zero, add_zero]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    ring
  · by_cases e2 : l.1 = ⟨shiftSite p.site p.dir1, p.dir2⟩
    · rw [if_neg e1, if_pos e2]
      have e3 : l.1 ≠ ⟨shiftSite p.site p.dir2, p.dir1⟩ := by rw [e2]; exact h23
      have e4 : l.1 ≠ ⟨p.site, p.dir2⟩ := by rw [e2]; exact h24
      refine haff (quadTraceAmb Λ p A1 A2 A3 A4 V) (quadTraceAmb Λ p A1 (A2 * X) A3 A4 V) fun t => ?_
      rw [quadTraceAmb_eq_trace, quadTraceAmb_eq_trace, quadTraceAmb_eq_trace,
        hline_eval _ hl1, hline_eval _ hl2, hline_eval _ hl3, hline_eval _ hl4,
        if_neg e1, if_pos e2, if_neg e3, if_neg e4, add_zero, add_zero, add_zero]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul]
      ring
    · by_cases e3 : l.1 = ⟨shiftSite p.site p.dir2, p.dir1⟩
      · rw [if_neg e1, if_neg e2, if_pos e3]
        have e4 : l.1 ≠ ⟨p.site, p.dir2⟩ := by rw [e3]; exact h34
        refine haff (quadTraceAmb Λ p A1 A2 A3 A4 V) (quadTraceAmb Λ p A1 A2 (-X * A3) A4 V) fun t => ?_
        rw [quadTraceAmb_eq_trace, quadTraceAmb_eq_trace, quadTraceAmb_eq_trace,
          hline_eval _ hl1, hline_eval _ hl2, hline_eval _ hl3, hline_eval _ hl4,
          if_neg e1, if_neg e2, if_pos e3, if_neg e4, add_zero, add_zero, add_zero, hstar_lin]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
          Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
          Complex.re_ofReal_mul]
        ring
      · by_cases e4 : l.1 = ⟨p.site, p.dir2⟩
        · rw [if_neg e1, if_neg e2, if_neg e3, if_pos e4]
          refine haff (quadTraceAmb Λ p A1 A2 A3 A4 V) (quadTraceAmb Λ p A1 A2 A3 (-X * A4) V) fun t => ?_
          rw [quadTraceAmb_eq_trace, quadTraceAmb_eq_trace, quadTraceAmb_eq_trace,
            hline_eval _ hl1, hline_eval _ hl2, hline_eval _ hl3, hline_eval _ hl4,
            if_neg e1, if_neg e2, if_neg e3, if_pos e4, add_zero, add_zero, add_zero, hstar_lin]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
            Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
            Complex.re_ofReal_mul]
          ring
        · rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4]
          refine haff (quadTraceAmb Λ p A1 A2 A3 A4 V) 0 fun t => ?_
          rw [quadTraceAmb_eq_trace, quadTraceAmb_eq_trace,
            hline_eval _ hl1, hline_eval _ hl2, hline_eval _ hl3, hline_eval _ hl4,
            if_neg e1, if_neg e2, if_neg e3, if_neg e4,
            add_zero, add_zero, add_zero, add_zero, mul_zero, add_zero]

/-- Smooth ambient extension of the local 6-plaquette gauge-invariant observable
    `F_loc(U) = ∑_{p ∈ touchingPlaquettes Λ originLink} s_p(U)` for `SU(2)`. -/
def localSixPlaqAmb (Λ : SymmetricBox) (V : BoxMatSpace Λ.boxLinks 2) : ℝ :=
  ∑ p ∈ touchingPlaquettes Λ originLink, (1 + quadTraceAmb Λ p 1 1 1 1 V)

/-- Local 100% gauge-invariant 6-plaquette observable `F_loc` for `SU(2)`. -/
def localSixPlaqObs (Λ : SymmetricBox) (U : FiniteBoxConfig 2 Λ) : ℝ :=
  ∑ p ∈ touchingPlaquettes Λ originLink, wilsonPlaquetteDensity (extendBoxConfig U) p

lemma contDiff_localSixPlaqAmb (Λ : SymmetricBox) (n : WithTop ℕ∞) :
    ContDiff ℝ n (localSixPlaqAmb Λ) := by
  unfold localSixPlaqAmb
  exact ContDiff.sum fun p _ => contDiff_const.add (contDiff_quadTraceAmb Λ p 1 1 1 1 n)

lemma localSixPlaqObs_eq_amb (Λ : SymmetricBox) (U : FiniteBoxConfig 2 Λ) :
    localSixPlaqObs Λ U = localSixPlaqAmb Λ (boxMatrixVal U) := by
  unfold localSixPlaqObs localSixPlaqAmb wilsonPlaquetteDensity
  refine Finset.sum_congr rfl fun p hp => ?_
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks (Finset.mem_filter.mp hp).1
  rw [quadTraceAmb_eq_trace]
  have h1 : Matrix.of (extendBoxMat (boxMatrixVal U) ⟨p.site, p.dir1⟩) =
      (extendBoxConfig U ⟨p.site, p.dir1⟩).1 := by
    simp only [extendBoxMat, boxMatrixVal, extendBoxConfig, hl1, ↓reduceDIte]; rfl
  have h2 : Matrix.of (extendBoxMat (boxMatrixVal U) ⟨shiftSite p.site p.dir1, p.dir2⟩) =
      (extendBoxConfig U ⟨shiftSite p.site p.dir1, p.dir2⟩).1 := by
    simp only [extendBoxMat, boxMatrixVal, extendBoxConfig, hl2, ↓reduceDIte]; rfl
  have h3 : star (Matrix.of (extendBoxMat (boxMatrixVal U) ⟨shiftSite p.site p.dir2, p.dir1⟩)) =
      ((extendBoxConfig U ⟨shiftSite p.site p.dir2, p.dir1⟩)⁻¹).1 := by
    simp only [extendBoxMat, boxMatrixVal, extendBoxConfig, hl3, ↓reduceDIte]; rfl
  have h4 : star (Matrix.of (extendBoxMat (boxMatrixVal U) ⟨p.site, p.dir2⟩)) =
      ((extendBoxConfig U ⟨p.site, p.dir2⟩)⁻¹).1 := by
    simp only [extendBoxMat, boxMatrixVal, extendBoxConfig, hl4, ↓reduceDIte]; rfl
  rw [h1, h2, h3, h4]
  simp only [Matrix.one_mul, Matrix.mul_one]
  unfold plaquetteHolonomy
  simp only [Submonoid.coe_mul]
  change 1 - ((1 : ℝ) / (2 : ℝ)) * _ = 1 + -((1 : ℝ) / (2 : ℝ)) * _
  ring

lemma localSixPlaqObs_isBoxC3 (Λ : SymmetricBox) :
    IsBoxC3 2 Λ (localSixPlaqObs Λ) :=
  ⟨localSixPlaqAmb Λ, contDiff_localSixPlaqAmb Λ 3, localSixPlaqObs_eq_amb Λ⟩

/-- Exact local `SU(2)` gauge invariance of `localSixPlaqObs`. -/
theorem localSixPlaqObs_gaugeInv (Λ : SymmetricBox) (g : GaugeTransform 2)
    (U : FiniteBoxConfig 2 Λ) :
    localSixPlaqObs Λ (SUNHaar.finiteGaugeAct g U) = localSixPlaqObs Λ U := by
  unfold localSixPlaqObs wilsonPlaquetteDensity
  refine Finset.sum_congr rfl fun p hp => ?_
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks (Finset.mem_filter.mp hp).1
  refine congrArg (fun z : ℂ => 1 - ((1 : ℝ) / ((2 : ℕ) : ℝ)) * z.re) ?_
  have hhol : plaquetteHolonomy (extendBoxConfig (SUNHaar.finiteGaugeAct g U)) p =
      g p.site * plaquetteHolonomy (extendBoxConfig U) p * (g p.site)⁻¹ := by
    have hext : ∀ (l : Link) (hl : l ∈ Λ.boxLinks),
        extendBoxConfig (SUNHaar.finiteGaugeAct g U) l =
          g l.site * extendBoxConfig U l * (g (shiftSite l.site l.dir))⁻¹ := by
      intro l hl
      simp only [extendBoxConfig, hl, ↓reduceDIte, SUNHaar.finiteGaugeAct]
    unfold plaquetteHolonomy
    rw [hext _ hl1, hext _ hl2, hext _ hl3, hext _ hl4, shiftSite_comm p.site p.dir2 p.dir1]
    group
  rw [hhol]
  have hginv : ((g p.site)⁻¹).1 * (g p.site).1 = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
  calc Matrix.trace (g p.site * plaquetteHolonomy (extendBoxConfig U) p * (g p.site)⁻¹).1
      = Matrix.trace ((g p.site).1 * (plaquetteHolonomy (extendBoxConfig U) p).1 * ((g p.site)⁻¹).1) := by
          simp only [Submonoid.coe_mul]
    _ = Matrix.trace (((g p.site)⁻¹).1 * ((g p.site).1 * (plaquetteHolonomy (extendBoxConfig U) p).1)) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((((g p.site)⁻¹).1 * (g p.site).1) * (plaquetteHolonomy (extendBoxConfig U) p).1) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (plaquetteHolonomy (extendBoxConfig U) p).1 := by
          rw [hginv, Matrix.one_mul]

/-- Algebraic primitive cube root of unity `ω = -1/2 + (√3/2) i = e^{2π i / 3}`. -/
def omega120 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma omega120_mul_star : omega120 * (starRingEnd ℂ) omega120 = 1 := by
  apply Complex.ext
  · simp only [omega120, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [omega120, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_im]
    ring

lemma star_omega120_mul : (starRingEnd ℂ) omega120 * omega120 = 1 := by
  rw [mul_comm, omega120_mul_star]

/-- Single-link `SU(2)` defect matrix `diag(e^{2πi/3}, e^{-2πi/3})`. -/
def defectMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i : Fin 2 => if i = 0 then omega120 else star omega120)

lemma defectMat_mem_SUN : defectMat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [defectMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
        Complex.star_def, omega120_mul_star, star_omega120_mul]
  · unfold defectMat
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp [Complex.star_def, omega120_mul_star]

def defectSUN : SUN 2 := ⟨defectMat, defectMat_mem_SUN⟩

/-- Single-link `SU(2)` defect configuration: `defectSUN` at `originLink`, `1` everywhere else. -/
def defectConfig (Λ : SymmetricBox) : FiniteBoxConfig 2 Λ :=
  fun l => if l.1 = originLink then defectSUN else 1

private def su2Gm01 : GellMannIndex 2 := Sum.inl ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩
private def su2Gm10 : GellMannIndex 2 := Sum.inl ⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩
private def su2GmH : GellMannIndex 2 := Sum.inr ⟨0, by decide⟩

private lemma su2_gellMann_cases (a : GellMannIndex 2) :
    a = su2Gm01 ∨ a = su2Gm10 ∨ a = su2GmH := by
  rcases a with ⟨⟨i, j⟩, hij⟩ | ⟨c, hc⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · left; rfl
    · right; left; rfl
    · exact absurd rfl hij
  · have : c = 0 := by omega
    subst this
    right; right; rfl

private lemma su2_sum_gellMann (f : GellMannIndex 2 → ℝ) :
    ∑ a : GellMannIndex 2, f a = f su2Gm01 + f su2Gm10 + f su2GmH := by
  have h1 : su2Gm01 ≠ su2Gm10 := by decide
  have h2 : su2Gm01 ≠ su2GmH := by decide
  have h3 : su2Gm10 ≠ su2GmH := by decide
  have huniv : (Finset.univ : Finset (GellMannIndex 2)) = {su2Gm01, su2Gm10, su2GmH} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact su2_gellMann_cases a
  rw [huniv, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
    Finset.sum_singleton]
  ring

private lemma gellMann2_gm01_apply (i j : Fin 2) :
    gellMann 2 su2Gm01 i j =
      (Complex.I / 2) * ((if i = 0 ∧ j = 1 then 1 else 0) + (if i = 1 ∧ j = 0 then 1 else 0)) := by
  simp [su2Gm01, gellMann, offEntry]

private lemma gellMann2_gm10_apply (i j : Fin 2) :
    gellMann 2 su2Gm10 i j =
      (1 / 2) * ((if i = 0 ∧ j = 1 then 1 else 0) - (if i = 1 ∧ j = 0 then 1 else 0)) := by
  simp [su2Gm10, gellMann, offEntry]

private lemma gellMann2_gmH_apply (i j : Fin 2) :
    gellMann 2 su2GmH i j =
      if i = j then (Complex.I / 2) * (if i = 0 then 1 else -1) else 0 := by
  unfold su2GmH gellMann cartanCoeff cartanVec
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma re_trace_gellMann2_defectMat (a : GellMannIndex 2) :
    (Matrix.trace (gellMann 2 a * defectMat)).re =
      if a = su2GmH then -(Real.sqrt 3 / 2) else 0 := by
  rcases su2_gellMann_cases a with rfl | rfl | rfl
  · simp only [show su2Gm01 ≠ su2GmH by decide, ↓reduceIte]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      gellMann2_gm01_apply, defectMat]
  · simp only [show su2Gm10 ≠ su2GmH by decide, ↓reduceIte]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      gellMann2_gm10_apply, defectMat]
  · simp only [↓reduceIte, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      gellMann2_gmH_apply, defectMat, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq]
    simp only [omega120, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      mul_one, mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im]
    norm_num
    ring

private lemma re_trace_gellMann2_star_defectMat (a : GellMannIndex 2) :
    (Matrix.trace (gellMann 2 a * star defectMat)).re =
      if a = su2GmH then Real.sqrt 3 / 2 else 0 := by
  have hst : (Matrix.trace (gellMann 2 a * star defectMat)).re =
      -(Matrix.trace (gellMann 2 a * defectMat)).re := by
    have h1 : star (Matrix.trace (gellMann 2 a * defectMat)) =
        -Matrix.trace (gellMann 2 a * star defectMat) := by
      calc star (Matrix.trace (gellMann 2 a * defectMat))
          = Matrix.trace (star (gellMann 2 a * defectMat)) := (Matrix.trace_conjTranspose _).symm
        _ = Matrix.trace (star defectMat * (-gellMann 2 a)) := by
              rw [star_mul, (gellMann_isInsuN 2 a).1]
        _ = -Matrix.trace (star defectMat * gellMann 2 a) := by
              rw [Matrix.mul_neg, Matrix.trace_neg]
        _ = -Matrix.trace (gellMann 2 a * star defectMat) := by
              rw [Matrix.trace_mul_comm]
    have hre := congrArg Complex.re h1
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  rw [hst, re_trace_gellMann2_defectMat a]
  split_ifs <;> ring

private lemma re_trace_gellMann2_mul_defectMat_sq_sum :
    ∑ a : GellMannIndex 2, ∑ b : GellMannIndex 2,
      (-((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 a * gellMann 2 b * defectMat)).re) ^ 2 =
      9 / 64 := by
  have hval : ∀ a b : GellMannIndex 2,
      (-((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 a * gellMann 2 b * defectMat)).re) ^ 2 =
      if a = b then 1 / 64
      else if (a = su2Gm01 ∧ b = su2Gm10) ∨ (a = su2Gm10 ∧ b = su2Gm01) then 3 / 64
      else 0 := by
    intro a b
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h01_10 : su2Gm01 ≠ su2Gm10 := by decide
    have h10_01 : su2Gm10 ≠ su2Gm01 := by decide
    have h01_H : su2Gm01 ≠ su2GmH := by decide
    have hH_01 : su2GmH ≠ su2Gm01 := by decide
    have h10_H : su2Gm10 ≠ su2GmH := by decide
    have hH_10 : su2GmH ≠ su2Gm10 := by decide
    rcases su2_gellMann_cases a with rfl | rfl | rfl <;>
    rcases su2_gellMann_cases b with rfl | rfl | rfl
    · -- (01, 01)
      simp only [↓reduceIte, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        gellMann2_gm01_apply, defectMat, Matrix.diagonal_apply, omega120, Complex.star_def]
      simp [Complex.mul_re, Complex.mul_im]; norm_num
    · -- (01, 10)
      simp only [h01_10, ↓reduceIte, true_and, true_or,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        gellMann2_gm01_apply, gellMann2_gm10_apply, defectMat, Matrix.diagonal_apply,
        omega120, Complex.star_def]
      simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
        zero_add, add_zero, mul_one, mul_zero, zero_mul, sub_zero, zero_sub, mul_neg, neg_mul,
        Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
      nlinarith
    · -- (01, H)
      simp only [h01_H, hH_10, hH_01, h01_10, h10_H, ↓reduceIte, and_false, false_and, or_self,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        gellMann2_gm01_apply, gellMann2_gmH_apply, defectMat, Matrix.diagonal_apply]
      simp
    · -- (10, 01)
      simp only [h10_01, ↓reduceIte, true_and, or_true,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        gellMann2_gm10_apply, gellMann2_gm01_apply, defectMat, Matrix.diagonal_apply,
        omega120, Complex.star_def]
      simp only [Fin.isValue, Fin.reduceEq, and_true, true_and, and_false, false_and, ↓reduceIte,
        zero_add, add_zero, mul_one, mul_zero, zero_mul, sub_zero, zero_sub, mul_neg, neg_mul,
        Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
      nlinarith
    · -- (10, 10)
      simp only [↓reduceIte, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        gellMann2_gm10_apply, defectMat, Matrix.diagonal_apply, omega120, Complex.star_def]
      simp [Complex.mul_re, Complex.mul_im]; norm_num
    · -- (10, H)
      simp only [h10_H, h01_H, hH_01, hH_10, h10_01, ↓reduceIte, and_false, false_and, or_self,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        gellMann2_gm10_apply, gellMann2_gmH_apply, defectMat, Matrix.diagonal_apply]
      simp
    · -- (H, 01)
      simp only [hH_01, hH_10, ↓reduceIte, false_and, or_self,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        gellMann2_gmH_apply, gellMann2_gm01_apply, defectMat, Matrix.diagonal_apply]
      simp
    · -- (H, 10)
      simp only [hH_10, hH_01, ↓reduceIte, false_and, or_self,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        gellMann2_gmH_apply, gellMann2_gm10_apply, defectMat, Matrix.diagonal_apply]
      simp
    · -- (H, H)
      simp only [↓reduceIte, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        gellMann2_gmH_apply, defectMat, Matrix.diagonal_apply, omega120, Complex.star_def]
      simp [Complex.mul_re, Complex.mul_im]; norm_num
  simp_rw [hval, su2_sum_gellMann]
  simp only [show su2Gm01 ≠ su2Gm10 by decide, show su2Gm10 ≠ su2Gm01 by decide,
    show su2Gm01 ≠ su2GmH by decide, show su2GmH ≠ su2Gm01 by decide,
    show su2Gm10 ≠ su2GmH by decide, show su2GmH ≠ su2Gm10 by decide,
    ↓reduceIte, true_and, and_true, and_false, true_or, or_true, or_self]
  norm_num

private lemma re_trace_gellMann2_mul_star_defectMat (a b : GellMannIndex 2) :
    (Matrix.trace (gellMann 2 a * gellMann 2 b * star defectMat)).re =
      (Matrix.trace (gellMann 2 b * gellMann 2 a * defectMat)).re := by
  have h1 : star (Matrix.trace (gellMann 2 a * gellMann 2 b * star defectMat)) =
      Matrix.trace (gellMann 2 b * gellMann 2 a * defectMat) := by
    calc star (Matrix.trace (gellMann 2 a * gellMann 2 b * star defectMat))
        = Matrix.trace (star (gellMann 2 a * gellMann 2 b * star defectMat)) :=
            (Matrix.trace_conjTranspose _).symm
      _ = Matrix.trace (defectMat * (gellMann 2 b * gellMann 2 a)) := by
            rw [star_mul, star_mul, star_star, (gellMann_isInsuN 2 a).1, (gellMann_isInsuN 2 b).1,
              Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      _ = Matrix.trace (gellMann 2 b * gellMann 2 a * defectMat) :=
            Matrix.trace_mul_comm _ _
  have hre := congrArg Complex.re h1
  simp only [Complex.star_def, Complex.conj_re] at hre
  exact hre

/-- Exact explicit enumeration of the 6 touching plaquettes around `originLink`:
    `p+(ν) = (0, 0, ν)` and `p-(ν) = (-e_ν, 0, ν)` for `ν ∈ {1, 2, 3}`. -/
private def touchPlaqPos (ν : {ν : Fin 4 // ν ≠ 0}) : Plaquette :=
  ⟨fun _ => 0, 0, ν.1, ν.2.symm⟩

private def touchPlaqNeg (ν : {ν : Fin 4 // ν ≠ 0}) : Plaquette :=
  ⟨fun ρ => -unitStep ν.1 ρ, 0, ν.1, ν.2.symm⟩

private lemma touchingPlaquettes_originLink_cases {Λ : SymmetricBox} {p : Plaquette}
    (hp : p ∈ touchingPlaquettes Λ originLink) :
    ∃ ν : {ν : Fin 4 // ν ≠ 0}, p = touchPlaqPos ν ∨ p = touchPlaqNeg ν := by
  rw [touchingPlaquettes, Finset.mem_filter] at hp
  have hlt := dir1_lt_dir2_of_mem_boxPlaquettes hp.1
  rcases hp.2 with h1 | h2 | h3 | h4
  · -- originLink = (p.site, p.dir1) => p.site = 0, p.dir1 = 0
    have hs : p.site = fun _ => 0 := (congrArg Link.site h1).symm
    have hd1 : p.dir1 = 0 := (congrArg Link.dir h1).symm
    have hν : p.dir2 ≠ 0 := by rw [hd1] at hlt; exact ne_of_gt hlt
    refine ⟨⟨p.dir2, hν⟩, Or.inl ?_⟩
    cases p; simp at hs hd1; subst hs; subst hd1; rfl
  · -- originLink = (shiftSite p.site p.dir1, p.dir2) => p.dir2 = 0, impossible since dir1 < dir2
    have hd2 : p.dir2 = 0 := (congrArg Link.dir h2).symm
    rw [hd2] at hlt
    exact absurd hlt (Fin.not_lt_zero _)
  · -- originLink = (shiftSite p.site p.dir2, p.dir1) => p.dir1 = 0, p.site = -unitStep p.dir2
    have hd1 : p.dir1 = 0 := (congrArg Link.dir h3).symm
    have hs0 : shiftSite p.site p.dir2 = fun _ => 0 := (congrArg Link.site h3).symm
    have hs : p.site = fun ρ => -unitStep p.dir2 ρ := by
      funext ρ
      have hρ := congrFun hs0 ρ
      simp only [shiftSite] at hρ
      linarith
    have hν : p.dir2 ≠ 0 := by rw [hd1] at hlt; exact ne_of_gt hlt
    refine ⟨⟨p.dir2, hν⟩, Or.inr ?_⟩
    cases p; simp at hs hd1; subst hs; subst hd1; rfl
  · -- originLink = (p.site, p.dir2) => p.dir2 = 0, impossible
    have hd2 : p.dir2 = 0 := (congrArg Link.dir h4).symm
    rw [hd2] at hlt
    exact absurd hlt (Fin.not_lt_zero _)

private lemma touchPlaqNeg_link3_eq_origin (ν : {ν : Fin 4 // ν ≠ 0}) :
    (⟨shiftSite (touchPlaqNeg ν).site (touchPlaqNeg ν).dir2, (touchPlaqNeg ν).dir1⟩ : Link) =
      originLink := by
  unfold touchPlaqNeg originLink
  congr 1
  funext ρ
  simp [shiftSite]

private lemma touchPlaqPos_mem (Λ : SymmetricBox) (ν : {ν : Fin 4 // ν ≠ 0}) :
    touchPlaqPos ν ∈ touchingPlaquettes Λ originLink := by
  have hLs := Λ.hLs
  have hLt := Λ.hLt
  have hlt : (0 : Fin 4) < ν.1 := Fin.pos_of_ne_zero ν.2
  rw [touchingPlaquettes, Finset.mem_filter]
  refine ⟨mem_boxPlaquettes_iff'.mpr ⟨hlt, zero_site_mem_boxSites Λ, ?_, ?_, ?_⟩,
    Or.inl rfl⟩
  · have : shiftSite (fun _ : Fin 4 => (0 : ℤ)) 0 = unitStep 0 := by funext ρ; simp [shiftSite]
    simpa [touchPlaqPos, this] using unitStep_mem_boxSites Λ 0
  · have : shiftSite (fun _ : Fin 4 => (0 : ℤ)) ν.1 = unitStep ν.1 := by funext ρ; simp [shiftSite]
    simpa [touchPlaqPos, this] using unitStep_mem_boxSites Λ ν.1
  · rw [mem_boxSites_iff']
    rcases ν with ⟨ν, hν⟩
    rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> (try exact absurd rfl hν) <;>
      (simp only [touchPlaqPos, shiftSite, unitStep, Fin.isValue, Fin.reduceEq, ↓reduceIte]; omega)

private lemma touchPlaqNeg_mem (Λ : SymmetricBox) (ν : {ν : Fin 4 // ν ≠ 0}) :
    touchPlaqNeg ν ∈ touchingPlaquettes Λ originLink := by
  have hLs := Λ.hLs
  have hLt := Λ.hLt
  have hlt : (0 : Fin 4) < ν.1 := Fin.pos_of_ne_zero ν.2
  rw [touchingPlaquettes, Finset.mem_filter]
  refine ⟨mem_boxPlaquettes_iff'.mpr ⟨hlt, neg_unitStep_mem_boxSites Λ ν.1, ?_, ?_, ?_⟩,
    Or.inr (Or.inr (Or.inl (touchPlaqNeg_link3_eq_origin ν).symm))⟩
  · rw [mem_boxSites_iff']
    rcases ν with ⟨ν, hν⟩
    rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> (try exact absurd rfl hν) <;>
      (simp only [touchPlaqNeg, shiftSite, unitStep, Fin.isValue, Fin.reduceEq, ↓reduceIte]; omega)
  · have : shiftSite (fun ρ => -unitStep ν.1 ρ) ν.1 = fun _ => 0 := by funext ρ; simp [shiftSite]
    simpa [touchPlaqNeg, this] using zero_site_mem_boxSites Λ
  · have : shiftSite (shiftSite (fun ρ => -unitStep ν.1 ρ) 0) ν.1 = unitStep 0 := by
      funext ρ; simp [shiftSite]
    simpa [touchPlaqNeg, this] using unitStep_mem_boxSites Λ 0

/-- Integer multiplicity `m(l)` of `∇F_loc(U_defect)` along the Cartan generator `su2GmH`,
    so that `D_{l, a} F_loc(U_defect) = if a = su2GmH then (m l) * (√3 / 4) else 0`. -/
private def defectGradInt (l : Link) : ℤ :=
  if l = originLink then 6
  else if l.dir = 0 ∧ (∃ ν : Fin 4, ν ≠ 0 ∧ (l.site = unitStep ν ∨ l.site = fun ρ => -unitStep ν ρ)) then -1
  else if l.dir ≠ 0 ∧ l.site = unitStep 0 then 1
  else if l.dir ≠ 0 ∧ l.site = fun _ => 0 then -1
  else if l.dir ≠ 0 ∧ l.site = fun ρ => unitStep 0 ρ - unitStep l.dir ρ then -1
  else if l.dir ≠ 0 ∧ l.site = fun ρ => -unitStep l.dir ρ then 1
  else 0

/-- Disjointness of non-`originLink` boundary links across the 6 touching plaquettes:
    a link `l ≠ originLink` touches at most ONE plaquette in `touchingPlaquettes Λ originLink`. -/
private lemma touching_originLink_unique_plaq {Λ : SymmetricBox} {l : Link}
    (hl : l ≠ originLink) {p q : Plaquette}
    (hp : p ∈ touchingPlaquettes Λ originLink) (hq : q ∈ touchingPlaquettes Λ originLink)
    (htp : plaquetteTouchesLink p l) (htq : plaquetteTouchesLink q l) :
    p = q := by
  obtain ⟨ν1, rfl | rfl⟩ := touchingPlaquettes_originLink_cases hp <;>
  obtain ⟨ν2, rfl | rfl⟩ := touchingPlaquettes_originLink_cases hq
  · -- both pos
    have hdir : ν1 = ν2 := by
      rcases htp with h1 | h1 | h1 | h1
      · exact absurd h1 hl
      · have hd : l.dir = ν1.1 := congrArg Link.dir h1
        have hs : l.site = unitStep 0 := by
          rw [h1]; funext ρ; simp [touchPlaqPos, shiftSite]
        rcases htq with h2 | h2 | h2 | h2
        · exact absurd h2 hl
        · exact Subtype.ext (hd.symm.trans (congrArg Link.dir h2))
        · have : l.dir = 0 := congrArg Link.dir h2
          exact absurd (hd.symm.trans this) ν1.2
        · have hs2 : l.site = fun _ => 0 := congrArg Link.site h2
          have h0 := congrFun (hs.symm.trans hs2) 0
          simp [unitStep] at h0
      · have hs : l.site = unitStep ν1.1 := by
          rw [h1]; funext ρ; simp [touchPlaqPos, shiftSite]
        have hd : l.dir = 0 := congrArg Link.dir h1
        rcases htq with h2 | h2 | h2 | h2
        · exact absurd h2 hl
        · exact absurd (hd.symm.trans (congrArg Link.dir h2)).symm ν2.2
        · have hs2 : l.site = unitStep ν2.1 := by
            rw [h2]; funext ρ; simp [touchPlaqPos, shiftSite]
          have hν : unitStep ν1.1 ν1.1 = unitStep ν2.1 ν1.1 := congrFun (hs.symm.trans hs2) ν1.1
          simp only [unitStep, ↓reduceIte] at hν
          by_contra hne
          have : ν1.1 ≠ ν2.1 := fun h => hne (Subtype.ext h)
          simp [this] at hν
        · exact absurd (hd.symm.trans (congrArg Link.dir h2)).symm ν2.2
      · have hd : l.dir = ν1.1 := congrArg Link.dir h1
        have hs : l.site = fun _ => 0 := congrArg Link.site h1
        rcases htq with h2 | h2 | h2 | h2
        · exact absurd h2 hl
        · have hs2 : l.site = unitStep 0 := by
            rw [h2]; funext ρ; simp [touchPlaqPos, shiftSite]
          have h0 := congrFun (hs.symm.trans hs2) 0
          simp [unitStep] at h0
        · exact absurd (hd.symm.trans (congrArg Link.dir h2)) ν1.2
        · exact Subtype.ext (hd.symm.trans (congrArg Link.dir h2))
    subst hdir; rfl
  · -- pos vs neg: impossible since signs of coordinates differ
    exfalso
    rcases htp with h1 | h1 | h1 | h1
    · exact hl h1
    · have hd1 : l.dir = ν1.1 := congrArg Link.dir h1
      have hs1 : l.site = unitStep 0 := by rw [h1]; funext ρ; simp [touchPlaqPos, shiftSite]
      rcases htq with h2 | h2 | h2 | h2
      · exact ν1.2 (hd1.symm.trans (congrArg Link.dir h2))
      · have hs2 : l.site = fun ρ => unitStep 0 ρ - unitStep ν2.1 ρ := by
          rw [h2]; funext ρ; simp [touchPlaqNeg, shiftSite]; ring
        have hν := congrFun (hs1.symm.trans hs2) ν2.1
        simp [unitStep, ν2.2] at hν
      · exact hl (h2.trans (touchPlaqNeg_link3_eq_origin ν2))
      · have hs2 : l.site = fun ρ => -unitStep ν2.1 ρ := congrArg Link.site h2
        have h0 := congrFun (hs1.symm.trans hs2) 0
        simp [unitStep, ν2.2.symm] at h0
    · have hd1 : l.dir = 0 := congrArg Link.dir h1
      have hs1 : l.site = unitStep ν1.1 := by rw [h1]; funext ρ; simp [touchPlaqPos, shiftSite]
      rcases htq with h2 | h2 | h2 | h2
      · have hs2 : l.site = fun ρ => -unitStep ν2.1 ρ := congrArg Link.site h2
        have hν := congrFun (hs1.symm.trans hs2) ν1.1
        unfold unitStep at hν
        split_ifs at hν <;> omega
      · exact ν2.2 (hd1.symm.trans (congrArg Link.dir h2)).symm
      · exact hl (h2.trans (touchPlaqNeg_link3_eq_origin ν2))
      · exact ν2.2 (hd1.symm.trans (congrArg Link.dir h2)).symm
    · have hd1 : l.dir = ν1.1 := congrArg Link.dir h1
      have hs1 : l.site = fun _ => 0 := congrArg Link.site h1
      rcases htq with h2 | h2 | h2 | h2
      · exact ν1.2 (hd1.symm.trans (congrArg Link.dir h2))
      · have hs2 : l.site = fun ρ => unitStep 0 ρ - unitStep ν2.1 ρ := by
          rw [h2]; funext ρ; simp [touchPlaqNeg, shiftSite]; ring
        have h0 := congrFun (hs1.symm.trans hs2) 0
        simp [unitStep, ν2.2.symm] at h0
      · exact hl (h2.trans (touchPlaqNeg_link3_eq_origin ν2))
      · have hs2 : l.site = fun ρ => -unitStep ν2.1 ρ := congrArg Link.site h2
        have hν := congrFun (hs1.symm.trans hs2) ν2.1
        simp [unitStep] at hν
  · -- neg vs pos: symmetric impossible
    exfalso
    rcases htq with h1 | h1 | h1 | h1
    · exact hl h1
    · have hd1 : l.dir = ν2.1 := congrArg Link.dir h1
      have hs1 : l.site = unitStep 0 := by rw [h1]; funext ρ; simp [touchPlaqPos, shiftSite]
      rcases htp with h2 | h2 | h2 | h2
      · exact ν2.2 (hd1.symm.trans (congrArg Link.dir h2))
      · have hs2 : l.site = fun ρ => unitStep 0 ρ - unitStep ν1.1 ρ := by
          rw [h2]; funext ρ; simp [touchPlaqNeg, shiftSite]; ring
        have hν := congrFun (hs1.symm.trans hs2) ν1.1
        simp [unitStep, ν1.2] at hν
      · exact hl (h2.trans (touchPlaqNeg_link3_eq_origin ν1))
      · have hs2 : l.site = fun ρ => -unitStep ν1.1 ρ := congrArg Link.site h2
        have h0 := congrFun (hs1.symm.trans hs2) 0
        simp [unitStep, ν1.2.symm] at h0
    · have hd1 : l.dir = 0 := congrArg Link.dir h1
      have hs1 : l.site = unitStep ν2.1 := by rw [h1]; funext ρ; simp [touchPlaqPos, shiftSite]
      rcases htp with h2 | h2 | h2 | h2
      · have hs2 : l.site = fun ρ => -unitStep ν1.1 ρ := congrArg Link.site h2
        have hν := congrFun (hs1.symm.trans hs2) ν2.1
        unfold unitStep at hν
        split_ifs at hν <;> omega
      · exact ν1.2 (hd1.symm.trans (congrArg Link.dir h2)).symm
      · exact hl (h2.trans (touchPlaqNeg_link3_eq_origin ν1))
      · exact ν1.2 (hd1.symm.trans (congrArg Link.dir h2)).symm
    · have hd1 : l.dir = ν2.1 := congrArg Link.dir h1
      have hs1 : l.site = fun _ => 0 := congrArg Link.site h1
      rcases htp with h2 | h2 | h2 | h2
      · exact ν2.2 (hd1.symm.trans (congrArg Link.dir h2))
      · have hs2 : l.site = fun ρ => unitStep 0 ρ - unitStep ν1.1 ρ := by
          rw [h2]; funext ρ; simp [touchPlaqNeg, shiftSite]; ring
        have h0 := congrFun (hs1.symm.trans hs2) 0
        simp [unitStep, ν1.2.symm] at h0
      · exact hl (h2.trans (touchPlaqNeg_link3_eq_origin ν1))
      · have hs2 : l.site = fun ρ => -unitStep ν1.1 ρ := congrArg Link.site h2
        have hν := congrFun (hs1.symm.trans hs2) ν1.1
        simp [unitStep] at hν
  · -- both neg
    have hdir : ν1 = ν2 := by
      rcases htp with h1 | h1 | h1 | h1
      · have hd : l.dir = 0 := congrArg Link.dir h1
        have hs : l.site = fun ρ => -unitStep ν1.1 ρ := congrArg Link.site h1
        rcases htq with h2 | h2 | h2 | h2
        · have hs2 : l.site = fun ρ => -unitStep ν2.1 ρ := congrArg Link.site h2
          have hν := congrFun (hs.symm.trans hs2) ν1.1
          simp only [unitStep, ↓reduceIte] at hν
          by_contra hne
          have : ν1.1 ≠ ν2.1 := fun h => hne (Subtype.ext h)
          simp [this] at hν
        · exact absurd (hd.symm.trans (congrArg Link.dir h2)).symm ν2.2
        · exact absurd (h2.trans (touchPlaqNeg_link3_eq_origin ν2)) hl
        · exact absurd (hd.symm.trans (congrArg Link.dir h2)).symm ν2.2
      · have hd : l.dir = ν1.1 := congrArg Link.dir h1
        have hs : l.site = fun ρ => unitStep 0 ρ - unitStep ν1.1 ρ := by
          rw [h1]; funext ρ; simp [touchPlaqNeg, shiftSite]; ring
        rcases htq with h2 | h2 | h2 | h2
        · exact absurd (hd.symm.trans (congrArg Link.dir h2)) ν1.2
        · exact Subtype.ext (hd.symm.trans (congrArg Link.dir h2))
        · exact absurd (h2.trans (touchPlaqNeg_link3_eq_origin ν2)) hl
        · have hs2 : l.site = fun ρ => -unitStep ν2.1 ρ := congrArg Link.site h2
          have h0 := congrFun (hs.symm.trans hs2) 0
          simp [unitStep, ν1.2.symm, ν2.2.symm] at h0
      · exact absurd (h1.trans (touchPlaqNeg_link3_eq_origin ν1)) hl
      · have hd : l.dir = ν1.1 := congrArg Link.dir h1
        have hs : l.site = fun ρ => -unitStep ν1.1 ρ := congrArg Link.site h1
        rcases htq with h2 | h2 | h2 | h2
        · exact absurd (hd.symm.trans (congrArg Link.dir h2)) ν1.2
        · have hs2 : l.site = fun ρ => unitStep 0 ρ - unitStep ν2.1 ρ := by
            rw [h2]; funext ρ; simp [touchPlaqNeg, shiftSite]; ring
          have h0 := congrFun (hs.symm.trans hs2) 0
          simp [unitStep, ν1.2.symm, ν2.2.symm] at h0
        · exact absurd (h2.trans (touchPlaqNeg_link3_eq_origin ν2)) hl
        · exact Subtype.ext (hd.symm.trans (congrArg Link.dir h2))
    subst hdir; rfl

private lemma matrixOf_extendBoxMat_defectConfig (Λ : SymmetricBox) {l : Link}
    (hl : l ∈ Λ.boxLinks) :
    Matrix.of (extendBoxMat (boxMatrixVal (defectConfig Λ)) l) =
      if l = originLink then defectMat else (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold extendBoxMat boxMatrixVal defectConfig
  simp only [hl, ↓reduceDIte]
  split_ifs with h
  · rfl
  · ext i j; simp only [OneMemClass.coe_one]; rfl

/-- Exact evaluation of `quadTraceAmb` at `defectConfig Λ` for a touching plaquette `p+` or `p-`. -/
private lemma quadTraceAmb_defectConfig_pos (Λ : SymmetricBox) (ν : {ν : Fin 4 // ν ≠ 0})
    (A1 A2 A3 A4 : Matrix (Fin 2) (Fin 2) ℂ) :
    quadTraceAmb Λ (touchPlaqPos ν) A1 A2 A3 A4 (boxMatrixVal (defectConfig Λ)) =
      -((1 : ℝ) / 2) * (Matrix.trace (A1 * defectMat * A2 * A3 * A4)).re := by
  have hp := (Finset.mem_filter.mp (touchPlaqPos_mem Λ ν)).1
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hp
  have ⟨h12, h13, h14, _, _, _⟩ := plaquette_links_distinct (touchPlaqPos ν)
  have e1 : (⟨(touchPlaqPos ν).site, (touchPlaqPos ν).dir1⟩ : Link) = originLink := rfl
  have e2 : (⟨shiftSite (touchPlaqPos ν).site (touchPlaqPos ν).dir1, (touchPlaqPos ν).dir2⟩ : Link) ≠ originLink := by
    rw [← e1]; exact h12.symm
  have e3 : (⟨shiftSite (touchPlaqPos ν).site (touchPlaqPos ν).dir2, (touchPlaqPos ν).dir1⟩ : Link) ≠ originLink := by
    rw [← e1]; exact h13.symm
  have e4 : (⟨(touchPlaqPos ν).site, (touchPlaqPos ν).dir2⟩ : Link) ≠ originLink := by
    rw [← e1]; exact h14.symm
  rw [quadTraceAmb_eq_trace,
    matrixOf_extendBoxMat_defectConfig Λ hl1,
    matrixOf_extendBoxMat_defectConfig Λ hl2,
    matrixOf_extendBoxMat_defectConfig Λ hl3,
    matrixOf_extendBoxMat_defectConfig Λ hl4]
  simp only [e1, e2, e3, e4, ↓reduceIte, star_one, Matrix.mul_one, Matrix.one_mul]
  norm_num

private lemma quadTraceAmb_defectConfig_neg (Λ : SymmetricBox) (ν : {ν : Fin 4 // ν ≠ 0})
    (A1 A2 A3 A4 : Matrix (Fin 2) (Fin 2) ℂ) :
    quadTraceAmb Λ (touchPlaqNeg ν) A1 A2 A3 A4 (boxMatrixVal (defectConfig Λ)) =
      -((1 : ℝ) / 2) * (Matrix.trace (A1 * A2 * star defectMat * A3 * A4)).re := by
  have hp := (Finset.mem_filter.mp (touchPlaqNeg_mem Λ ν)).1
  have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hp
  have ⟨_, h13, _, h23, _, h34⟩ := plaquette_links_distinct (touchPlaqNeg ν)
  have e3 : (⟨shiftSite (touchPlaqNeg ν).site (touchPlaqNeg ν).dir2, (touchPlaqNeg ν).dir1⟩ : Link) = originLink :=
    touchPlaqNeg_link3_eq_origin ν
  have e1 : (⟨(touchPlaqNeg ν).site, (touchPlaqNeg ν).dir1⟩ : Link) ≠ originLink := by
    rw [← e3]; exact h13
  have e2 : (⟨shiftSite (touchPlaqNeg ν).site (touchPlaqNeg ν).dir1, (touchPlaqNeg ν).dir2⟩ : Link) ≠ originLink := by
    rw [← e3]; exact h23
  have e4 : (⟨(touchPlaqNeg ν).site, (touchPlaqNeg ν).dir2⟩ : Link) ≠ originLink := by
    rw [← e3]; exact h34.symm
  rw [quadTraceAmb_eq_trace,
    matrixOf_extendBoxMat_defectConfig Λ hl1,
    matrixOf_extendBoxMat_defectConfig Λ hl2,
    matrixOf_extendBoxMat_defectConfig Λ hl3,
    matrixOf_extendBoxMat_defectConfig Λ hl4,
    if_neg e1, if_neg e2, if_pos e3, if_neg e4,
    star_one, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc (A1 * A2)]
  norm_num

/-- Exact single-plaquette second-derivative Frobenius norm squared `= 9 / 64` for every pair of
    links `(l, k)` touching `p ∈ touchingPlaquettes Λ originLink` at `defectConfig Λ`. -/
private lemma sum_sq_d2_single_touching_plaq (Λ : SymmetricBox)
    {p : Plaquette} (hp : p ∈ touchingPlaquettes Λ originLink)
    (l k : Λ.boxLinks) (htl : plaquetteTouchesLink p l.1) (htk : plaquetteTouchesLink p k.1) :
    ∑ a : GellMannIndex 2, ∑ b : GellMannIndex 2,
      (boxLeftDerivAmb l a (boxLeftDerivAmb k b (quadTraceAmb Λ p 1 1 1 1))
        (boxMatrixVal (defectConfig Λ))) ^ 2 = 9 / 64 := by
  have hpb : p ∈ Λ.boxPlaquettes := (Finset.mem_filter.mp hp).1
  have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct p
  -- First compute `boxLeftDerivAmb k b (quadTraceAmb Λ p 1 1 1 1)` as a function of `V`,
  -- then apply `boxLeftDerivAmb l a` via `boxLeftDerivMatAmb_quadTraceAmb`!
  have hd2_formula : ∀ (a b : GellMannIndex 2),
      boxLeftDerivAmb l a (boxLeftDerivAmb k b (quadTraceAmb Λ p 1 1 1 1))
        (boxMatrixVal (defectConfig Λ)) =
      let Ta := gellMann 2 a
      let Tb := gellMann 2 b
      if k.1 = ⟨p.site, p.dir1⟩ then
        if l.1 = ⟨p.site, p.dir1⟩ then quadTraceAmb Λ p (Tb * Ta) 1 1 1 (boxMatrixVal (defectConfig Λ))
        else if l.1 = ⟨shiftSite p.site p.dir1, p.dir2⟩ then quadTraceAmb Λ p Tb Ta 1 1 (boxMatrixVal (defectConfig Λ))
        else if l.1 = ⟨shiftSite p.site p.dir2, p.dir1⟩ then quadTraceAmb Λ p Tb 1 (-Ta) 1 (boxMatrixVal (defectConfig Λ))
        else quadTraceAmb Λ p Tb 1 1 (-Ta) (boxMatrixVal (defectConfig Λ))
      else if k.1 = ⟨shiftSite p.site p.dir1, p.dir2⟩ then
        if l.1 = ⟨p.site, p.dir1⟩ then quadTraceAmb Λ p Ta Tb 1 1 (boxMatrixVal (defectConfig Λ))
        else if l.1 = ⟨shiftSite p.site p.dir1, p.dir2⟩ then quadTraceAmb Λ p 1 (Tb * Ta) 1 1 (boxMatrixVal (defectConfig Λ))
        else if l.1 = ⟨shiftSite p.site p.dir2, p.dir1⟩ then quadTraceAmb Λ p 1 Tb (-Ta) 1 (boxMatrixVal (defectConfig Λ))
        else quadTraceAmb Λ p 1 Tb 1 (-Ta) (boxMatrixVal (defectConfig Λ))
      else if k.1 = ⟨shiftSite p.site p.dir2, p.dir1⟩ then
        if l.1 = ⟨p.site, p.dir1⟩ then quadTraceAmb Λ p Ta 1 (-Tb) 1 (boxMatrixVal (defectConfig Λ))
        else if l.1 = ⟨shiftSite p.site p.dir1, p.dir2⟩ then quadTraceAmb Λ p 1 Ta (-Tb) 1 (boxMatrixVal (defectConfig Λ))
        else if l.1 = ⟨shiftSite p.site p.dir2, p.dir1⟩ then quadTraceAmb Λ p 1 1 (Ta * Tb) 1 (boxMatrixVal (defectConfig Λ))
        else quadTraceAmb Λ p 1 1 (-Tb) (-Ta) (boxMatrixVal (defectConfig Λ))
      else
        if l.1 = ⟨p.site, p.dir1⟩ then quadTraceAmb Λ p Ta 1 1 (-Tb) (boxMatrixVal (defectConfig Λ))
        else if l.1 = ⟨shiftSite p.site p.dir1, p.dir2⟩ then quadTraceAmb Λ p 1 Ta 1 (-Tb) (boxMatrixVal (defectConfig Λ))
        else if l.1 = ⟨shiftSite p.site p.dir2, p.dir1⟩ then quadTraceAmb Λ p 1 1 (-Ta) (-Tb) (boxMatrixVal (defectConfig Λ))
        else quadTraceAmb Λ p 1 1 1 (Ta * Tb) (boxMatrixVal (defectConfig Λ)) := by
    intro a b
    unfold boxLeftDerivAmb
    have hfirst : boxLeftDerivMatAmb k (gellMann 2 b) (quadTraceAmb Λ p 1 1 1 1) =
        fun V =>
          if k.1 = ⟨p.site, p.dir1⟩ then quadTraceAmb Λ p (gellMann 2 b) 1 1 1 V
          else if k.1 = ⟨shiftSite p.site p.dir1, p.dir2⟩ then quadTraceAmb Λ p 1 (gellMann 2 b) 1 1 V
          else if k.1 = ⟨shiftSite p.site p.dir2, p.dir1⟩ then quadTraceAmb Λ p 1 1 (-gellMann 2 b) 1 V
          else quadTraceAmb Λ p 1 1 1 (-gellMann 2 b) V := by
      funext V
      rw [boxLeftDerivMatAmb_quadTraceAmb hpb k (gellMann_isInsuN 2 b)]
      simp only [Matrix.one_mul, Matrix.mul_one]
      rcases htk with hk | hk | hk | hk <;> simp [hk, h12, h13, h14, h23, h24, h34,
        Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]
    rw [hfirst]
    rcases htk with hk1 | hk2 | hk3 | hk4
    · simp only [hk1, ↓reduceIte]
      rw [boxLeftDerivMatAmb_quadTraceAmb hpb l (gellMann_isInsuN 2 a)]
      rcases htl with hl | hl | hl | hl <;>
        simp [hl, h12, h13, h14, h23, h24, h34,
          Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]
    · simp only [hk2, h12.symm, ↓reduceIte]
      rw [boxLeftDerivMatAmb_quadTraceAmb hpb l (gellMann_isInsuN 2 a)]
      rcases htl with hl | hl | hl | hl <;>
        simp [hl, h12, h13, h14, h23, h24, h34,
          Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]
    · simp only [hk3, h13.symm, h23.symm, ↓reduceIte]
      rw [boxLeftDerivMatAmb_quadTraceAmb hpb l (gellMann_isInsuN 2 a)]
      rcases htl with hl | hl | hl | hl <;>
        simp [hl, h12, h13, h14, h23, h24, h34,
          Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34,
          Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    · simp only [hk4, h14.symm, h24.symm, h34.symm, ↓reduceIte]
      rw [boxLeftDerivMatAmb_quadTraceAmb hpb l (gellMann_isInsuN 2 a)]
      rcases htl with hl | hl | hl | hl <;>
        simp [hl, h12, h13, h14, h23, h24, h34,
          Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34,
          Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hsum_ab := re_trace_gellMann2_mul_defectMat_sq_sum
  have hsum_ba : ∑ a : GellMannIndex 2, ∑ b : GellMannIndex 2,
      (-((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 b * gellMann 2 a * defectMat)).re) ^ 2 =
      9 / 64 := by
    rw [Finset.sum_comm]; exact hsum_ab
  have hsum_star_ab : ∑ a : GellMannIndex 2, ∑ b : GellMannIndex 2,
      (-((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 a * gellMann 2 b * star defectMat)).re) ^ 2 =
      9 / 64 := by
    simp_rw [re_trace_gellMann2_mul_star_defectMat]; exact hsum_ba
  have hsum_star_ba : ∑ a : GellMannIndex 2, ∑ b : GellMannIndex 2,
      (-((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 b * gellMann 2 a * star defectMat)).re) ^ 2 =
      9 / 64 := by
    rw [Finset.sum_comm]; exact hsum_star_ab
  have htr_cycl : ∀ (X Y D : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.trace (X * D * Y) = Matrix.trace (Y * X * D) := by
    intro X Y D
    rw [Matrix.trace_mul_comm (X * D) Y, Matrix.mul_assoc]
  have htr_d1 : ∀ (X Y D : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.trace (D * (X * Y)) = Matrix.trace (X * Y * D) := by
    intro X Y D
    rw [Matrix.trace_mul_comm]
  have htr_d2 : ∀ (X Y D : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.trace (D * X * Y) = Matrix.trace (X * Y * D) := by
    intro X Y D
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  -- Reduce every one of the 16 `(k, l)` cases on `p+` and `p-` directly to one of the 4 sums above!
  have htr_cycl_pos : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (X * defectMat * Y) = Matrix.trace (Y * X * defectMat) :=
    fun X Y => htr_cycl X Y defectMat
  have htr_d1_pos : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (defectMat * (X * Y)) = Matrix.trace (X * Y * defectMat) :=
    fun X Y => htr_d1 X Y defectMat
  have htr_d2_pos : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (defectMat * X * Y) = Matrix.trace (X * Y * defectMat) :=
    fun X Y => htr_d2 X Y defectMat
  have htr_cycl_neg : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (X * star defectMat * Y) = Matrix.trace (Y * X * star defectMat) :=
    fun X Y => htr_cycl X Y (star defectMat)
  have htr_d1_neg : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (star defectMat * (X * Y)) = Matrix.trace (X * Y * star defectMat) :=
    fun X Y => htr_d1 X Y (star defectMat)
  have htr_d2_neg : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (star defectMat * X * Y) = Matrix.trace (X * Y * star defectMat) :=
    fun X Y => htr_d2 X Y (star defectMat)
  obtain ⟨ν, rfl | rfl⟩ := touchingPlaquettes_originLink_cases hp
  · simp_rw [hd2_formula]
    rcases htk with hk | hk | hk | hk <;> rcases htl with hl | hl | hl | hl <;>
      simp only [hk, hl, h12, h13, h14, h23, h24, h34,
        Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34, ↓reduceIte,
        quadTraceAmb_defectConfig_pos, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Complex.neg_re,
        mul_neg, neg_sq, htr_cycl_pos, htr_d1_pos, htr_d2_pos] <;>
      first
      | with_reducible exact hsum_ab
      | with_reducible exact hsum_ba
  · simp_rw [hd2_formula]
    rcases htk with hk | hk | hk | hk <;> rcases htl with hl | hl | hl | hl <;>
      simp only [hk, hl, h12, h13, h14, h23, h24, h34,
        Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34, ↓reduceIte,
        quadTraceAmb_defectConfig_neg, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.trace_neg, Complex.neg_re,
        mul_neg, neg_sq, htr_cycl_neg, htr_d1_neg, htr_d2_neg] <;>
      first
      | with_reducible exact hsum_star_ab
      | with_reducible exact hsum_star_ba

/-- At `(originLink, originLink)`, all 6 touching plaquettes produce the EXACT same second derivative! -/
private lemma d2_single_touching_plaq_origin (Λ : SymmetricBox)
    {p : Plaquette} (hp : p ∈ touchingPlaquettes Λ originLink)
    (a b : GellMannIndex 2) :
    boxLeftDerivAmb ⟨originLink, originLink_mem_boxLinks Λ⟩ a
      (boxLeftDerivAmb ⟨originLink, originLink_mem_boxLinks Λ⟩ b (quadTraceAmb Λ p 1 1 1 1))
      (boxMatrixVal (defectConfig Λ)) =
    -((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 b * gellMann 2 a * defectMat)).re := by
  have hpb : p ∈ Λ.boxPlaquettes := (Finset.mem_filter.mp hp).1
  have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct p
  let l₀ : Λ.boxLinks := ⟨originLink, originLink_mem_boxLinks Λ⟩
  have hfirst : boxLeftDerivAmb l₀ b (quadTraceAmb Λ p 1 1 1 1) =
      fun V =>
        if originLink = ⟨p.site, p.dir1⟩ then quadTraceAmb Λ p (gellMann 2 b) 1 1 1 V
        else if originLink = ⟨shiftSite p.site p.dir1, p.dir2⟩ then quadTraceAmb Λ p 1 (gellMann 2 b) 1 1 V
        else if originLink = ⟨shiftSite p.site p.dir2, p.dir1⟩ then quadTraceAmb Λ p 1 1 (-gellMann 2 b) 1 V
        else if originLink = ⟨p.site, p.dir2⟩ then quadTraceAmb Λ p 1 1 1 (-gellMann 2 b) V
        else 0 := by
    funext V
    unfold boxLeftDerivAmb
    rw [boxLeftDerivMatAmb_quadTraceAmb hpb l₀ (gellMann_isInsuN 2 b)]
    simp only [Matrix.one_mul, Matrix.mul_one, l₀]
  obtain ⟨ν, rfl | rfl⟩ := touchingPlaquettes_originLink_cases hp
  · have e1 : originLink = ⟨(touchPlaqPos ν).site, (touchPlaqPos ν).dir1⟩ := rfl
    have hfirst' : boxLeftDerivAmb l₀ b (quadTraceAmb Λ (touchPlaqPos ν) 1 1 1 1) =
        quadTraceAmb Λ (touchPlaqPos ν) (gellMann 2 b) 1 1 1 := by
      rw [hfirst]; funext V; simp [e1]
    rw [hfirst']
    unfold boxLeftDerivAmb
    rw [boxLeftDerivMatAmb_quadTraceAmb hpb l₀ (gellMann_isInsuN 2 a)]
    simp only [l₀, e1, ↓reduceIte, quadTraceAmb_defectConfig_pos, Matrix.mul_one]
  · have e3 : originLink = ⟨shiftSite (touchPlaqNeg ν).site (touchPlaqNeg ν).dir2, (touchPlaqNeg ν).dir1⟩ :=
      (touchPlaqNeg_link3_eq_origin ν).symm
    have hfirst' : boxLeftDerivAmb l₀ b (quadTraceAmb Λ (touchPlaqNeg ν) 1 1 1 1) =
        quadTraceAmb Λ (touchPlaqNeg ν) 1 1 (-gellMann 2 b) 1 := by
      rw [hfirst]; funext V; simp only [e3, h13.symm, h23.symm, ↓reduceIte]
    rw [hfirst']
    unfold boxLeftDerivAmb
    rw [boxLeftDerivMatAmb_quadTraceAmb hpb l₀ (gellMann_isInsuN 2 a)]
    simp only [l₀, e3, h13.symm, h23.symm, ↓reduceIte, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      quadTraceAmb_defectConfig_neg, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.trace_mul_comm (star defectMat),
      re_trace_gellMann2_mul_star_defectMat]

/-- Exact value `boxGamma2Amb (localSixPlaqAmb Λ) (boxMatrixVal (defectConfig Λ)) = 567 / 32`. -/
theorem boxGamma2Amb_localSixPlaq_defectConfig (Λ : SymmetricBox) :
    boxGamma2Amb (localSixPlaqAmb Λ) (boxMatrixVal (defectConfig Λ)) = 567 / 32 := by
  rw [boxGamma2Amb_eq_sum_sq (contDiff_localSixPlaqAmb Λ 3)]
  let l₀ : Λ.boxLinks := ⟨originLink, originLink_mem_boxLinks Λ⟩
  -- Pull `boxLeftDerivAmb` inside the sum over `touchingPlaquettes Λ originLink`
  have hd2_sum : ∀ (l k : Λ.boxLinks) (a b : GellMannIndex 2),
      boxLeftDerivAmb l a (boxLeftDerivAmb k b (localSixPlaqAmb Λ)) (boxMatrixVal (defectConfig Λ)) =
      ∑ p ∈ touchingPlaquettes Λ originLink,
        boxLeftDerivAmb l a (boxLeftDerivAmb k b (quadTraceAmb Λ p 1 1 1 1))
          (boxMatrixVal (defectConfig Λ)) := by
    intro l k a b
    have h1 : boxLeftDerivAmb k b (localSixPlaqAmb Λ) =
        fun V => ∑ p ∈ touchingPlaquettes Λ originLink,
          boxLeftDerivAmb k b (quadTraceAmb Λ p 1 1 1 1) V := by
      funext V
      unfold localSixPlaqAmb boxLeftDerivAmb
      rw [boxLeftDerivMatAmb_sum (touchingPlaquettes Λ originLink) k (gellMann 2 b) _
        (fun p _ => contDiff_const.add (contDiff_quadTraceAmb Λ p 1 1 1 1 1))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [boxLeftDerivMatAmb_add k (gellMann 2 b) contDiff_const (contDiff_quadTraceAmb Λ p 1 1 1 1 1)]
      have hc : boxLeftDerivMatAmb k (gellMann 2 b) (fun _ => (1 : ℝ)) V = 0 := by
        unfold boxLeftDerivMatAmb; simp
      rw [hc, zero_add]
    rw [h1]
    unfold boxLeftDerivAmb
    exact boxLeftDerivMatAmb_sum (touchingPlaquettes Λ originLink) l (gellMann 2 a) _
      (fun p _ => contDiff_boxLeftDerivAmb k b (contDiff_quadTraceAmb Λ p 1 1 1 1 2) (by norm_num)) _
  -- For any `p` not touching `l` or not touching `k`, the second derivative vanishes
  have hd2_zero_of_not_touch : ∀ (p : Plaquette), p ∈ Λ.boxPlaquettes →
      ∀ (l k : Λ.boxLinks) (a b : GellMannIndex 2),
      (¬ plaquetteTouchesLink p l.1 ∨ ¬ plaquetteTouchesLink p k.1) →
      boxLeftDerivAmb l a (boxLeftDerivAmb k b (quadTraceAmb Λ p 1 1 1 1))
        (boxMatrixVal (defectConfig Λ)) = 0 := by
    intro p hpb l k a b hnot
    rcases hnot with hnl | hnk
    · have h1 : boxLeftDerivAmb k b (quadTraceAmb Λ p 1 1 1 1) =
          fun V =>
            if k.1 = ⟨p.site, p.dir1⟩ then quadTraceAmb Λ p (gellMann 2 b) 1 1 1 V
            else if k.1 = ⟨shiftSite p.site p.dir1, p.dir2⟩ then quadTraceAmb Λ p 1 (gellMann 2 b) 1 1 V
            else if k.1 = ⟨shiftSite p.site p.dir2, p.dir1⟩ then quadTraceAmb Λ p 1 1 (-gellMann 2 b) 1 V
            else if k.1 = ⟨p.site, p.dir2⟩ then quadTraceAmb Λ p 1 1 1 (-gellMann 2 b) V
            else 0 := by
        funext V; unfold boxLeftDerivAmb
        rw [boxLeftDerivMatAmb_quadTraceAmb hpb k (gellMann_isInsuN 2 b)]
        simp only [Matrix.one_mul, Matrix.mul_one]
      rw [h1]
      unfold plaquetteTouchesLink at hnl; push Not at hnl
      rcases hnl with ⟨e1, e2, e3, e4⟩
      unfold boxLeftDerivAmb
      split_ifs
      · rw [boxLeftDerivMatAmb_quadTraceAmb hpb l (gellMann_isInsuN 2 a)]; simp [e1, e2, e3, e4]
      · rw [boxLeftDerivMatAmb_quadTraceAmb hpb l (gellMann_isInsuN 2 a)]; simp [e1, e2, e3, e4]
      · rw [boxLeftDerivMatAmb_quadTraceAmb hpb l (gellMann_isInsuN 2 a)]; simp [e1, e2, e3, e4]
      · rw [boxLeftDerivMatAmb_quadTraceAmb hpb l (gellMann_isInsuN 2 a)]; simp [e1, e2, e3, e4]
      · unfold boxLeftDerivMatAmb; simp
    · have h1 : boxLeftDerivAmb k b (quadTraceAmb Λ p 1 1 1 1) = fun _ => 0 := by
        funext V; unfold boxLeftDerivAmb
        rw [boxLeftDerivMatAmb_quadTraceAmb hpb k (gellMann_isInsuN 2 b)]
        unfold plaquetteTouchesLink at hnk; push Not at hnk
        rcases hnk with ⟨e1, e2, e3, e4⟩
        simp [e1, e2, e3, e4]
      rw [h1]; unfold boxLeftDerivAmb boxLeftDerivMatAmb; simp
  -- Reorder sum to `∑ l, ∑ k, ∑ a, ∑ b`
  have hreord :
      (∑ l : Λ.boxLinks, ∑ a : GellMannIndex 2, ∑ k : Λ.boxLinks, ∑ b : GellMannIndex 2,
        (boxLeftDerivAmb l a (boxLeftDerivAmb k b (localSixPlaqAmb Λ))
          (boxMatrixVal (defectConfig Λ))) ^ 2) =
      ∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks, ∑ a : GellMannIndex 2, ∑ b : GellMannIndex 2,
        (boxLeftDerivAmb l a (boxLeftDerivAmb k b (localSixPlaqAmb Λ))
          (boxMatrixVal (defectConfig Λ))) ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
  rw [hreord]
  -- Split `(l, k) = (l₀, l₀)` vs `(l, k) ≠ (l₀, l₀)`
  have hpair : ∀ (l k : Λ.boxLinks),
      (∑ a : GellMannIndex 2, ∑ b : GellMannIndex 2,
        (boxLeftDerivAmb l a (boxLeftDerivAmb k b (localSixPlaqAmb Λ))
          (boxMatrixVal (defectConfig Λ))) ^ 2) =
      (if l = l₀ ∧ k = l₀ then (36 : ℝ) * (9 / 64) else 0) +
      ∑ p ∈ touchingPlaquettes Λ originLink,
        if ¬(l = l₀ ∧ k = l₀) ∧ plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1
        then (9 / 64 : ℝ) else 0 := by
    intro l k
    by_cases hlk0 : l = l₀ ∧ k = l₀
    · rcases hlk0 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, not_true_eq_false, false_and, Finset.sum_const_zero, add_zero]
      have hterm : ∀ a b : GellMannIndex 2,
          (boxLeftDerivAmb l₀ a (boxLeftDerivAmb l₀ b (localSixPlaqAmb Λ))
            (boxMatrixVal (defectConfig Λ))) ^ 2 =
          36 * (-((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 b * gellMann 2 a * defectMat)).re) ^ 2 := by
        intro a b
        rw [hd2_sum]
        have hcongr : ∑ p ∈ touchingPlaquettes Λ originLink,
            boxLeftDerivAmb l₀ a (boxLeftDerivAmb l₀ b (quadTraceAmb Λ p 1 1 1 1))
              (boxMatrixVal (defectConfig Λ)) =
            ∑ _p ∈ touchingPlaquettes Λ originLink,
              (-((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 b * gellMann 2 a * defectMat)).re) :=
          Finset.sum_congr rfl fun p hp => d2_single_touching_plaq_origin Λ hp a b
        rw [hcongr, Finset.sum_const, card_touchingPlaquettes_originLink Λ, nsmul_eq_mul]
        push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum_ba : ∑ a : GellMannIndex 2, ∑ b : GellMannIndex 2,
          (-((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 b * gellMann 2 a * defectMat)).re) ^ 2 =
          9 / 64 := by
        rw [Finset.sum_comm]; exact re_trace_gellMann2_mul_defectMat_sq_sum
      rw [hsum_ba]
    · simp only [hlk0, ↓reduceIte, zero_add, not_false_eq_true, true_and]
      have hne0 : l.1 ≠ originLink ∨ k.1 ≠ originLink := by
        by_contra hc
        push Not at hc
        exact hlk0 ⟨Subtype.ext hc.1, Subtype.ext hc.2⟩
      by_cases hex : ∃ p ∈ touchingPlaquettes Λ originLink,
          plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1
      · rcases hex with ⟨p₀, hp₀, htl, htk⟩
        have huniq : ∀ q ∈ touchingPlaquettes Λ originLink,
            plaquetteTouchesLink q l.1 → plaquetteTouchesLink q k.1 → q = p₀ := by
          intro q hq hql hqk
          rcases hne0 with hne | hne
          · exact touching_originLink_unique_plaq hne hq hp₀ hql htl
          · exact touching_originLink_unique_plaq hne hq hp₀ hqk htk
        have hrhs : (∑ p ∈ touchingPlaquettes Λ originLink,
            if plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1 then (9 / 64 : ℝ) else 0) =
            9 / 64 := by
          rw [Finset.sum_eq_single p₀]
          · simp [htl, htk]
          · intro q hq hqne
            by_cases hboth : plaquetteTouchesLink q l.1 ∧ plaquetteTouchesLink q k.1
            · exact absurd (huniq q hq hboth.1 hboth.2) hqne
            · simp [hboth]
          · intro h; exact absurd hp₀ h
        rw [hrhs]
        have hterm : ∀ a b : GellMannIndex 2,
            boxLeftDerivAmb l a (boxLeftDerivAmb k b (localSixPlaqAmb Λ))
              (boxMatrixVal (defectConfig Λ)) =
            boxLeftDerivAmb l a (boxLeftDerivAmb k b (quadTraceAmb Λ p₀ 1 1 1 1))
              (boxMatrixVal (defectConfig Λ)) := by
          intro a b
          rw [hd2_sum]
          refine Finset.sum_eq_single p₀ (fun q hq hqne => ?_) (fun h => absurd hp₀ h)
          have hnot : ¬ plaquetteTouchesLink q l.1 ∨ ¬ plaquetteTouchesLink q k.1 := by
            by_contra hc; push Not at hc
            exact hqne (huniq q hq hc.1 hc.2)
          exact hd2_zero_of_not_touch q (Finset.mem_filter.mp hq).1 l k a b hnot
        simp_rw [hterm]
        exact sum_sq_d2_single_touching_plaq Λ hp₀ l k htl htk
      · push Not at hex
        have hrhs : (∑ p ∈ touchingPlaquettes Λ originLink,
            if plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1 then (9 / 64 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          have hnot := hex p hp
          by_cases htl : plaquetteTouchesLink p l.1
          · simp [htl, hnot htl]
          · simp [htl]
        rw [hrhs]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [hd2_sum]
        have hz : ∑ p ∈ touchingPlaquettes Λ originLink,
            boxLeftDerivAmb l a (boxLeftDerivAmb k b (quadTraceAmb Λ p 1 1 1 1))
              (boxMatrixVal (defectConfig Λ)) = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          have hnot : ¬ plaquetteTouchesLink p l.1 ∨ ¬ plaquetteTouchesLink p k.1 := by
            by_cases htl : plaquetteTouchesLink p l.1
            · exact Or.inr (hex p hp htl)
            · exact Or.inl htl
          exact hd2_zero_of_not_touch p (Finset.mem_filter.mp hp).1 l k a b hnot
        rw [hz]; norm_num
  simp_rw [hpair, Finset.sum_add_distrib]
  -- First double sum: only `(l₀, l₀)` survives, giving `36 * (9 / 64)`
  have hS1 : (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
      if l = l₀ ∧ k = l₀ then (36 : ℝ) * (9 / 64) else 0) = 36 * (9 / 64) := by
    rw [Finset.sum_eq_single l₀]
    · simp
    · intro l _ hne; refine Finset.sum_eq_zero fun k _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ l₀) h
  -- Second triple sum: swap `p` outermost; each of the 6 plaquettes has `4 * 4 - 1 = 15` pairs
  have hS2 : (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks, ∑ p ∈ touchingPlaquettes Λ originLink,
      if ¬(l = l₀ ∧ k = l₀) ∧ plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1
      then (9 / 64 : ℝ) else 0) = 6 * 15 * (9 / 64) := by
    rw [Finset.sum_comm]
    have hswap : (∑ k : Λ.boxLinks, ∑ l : Λ.boxLinks, ∑ p ∈ touchingPlaquettes Λ originLink,
        if ¬(l = l₀ ∧ k = l₀) ∧ plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1
        then (9 / 64 : ℝ) else 0) =
      ∑ p ∈ touchingPlaquettes Λ originLink, ∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
        if ¬(l = l₀ ∧ k = l₀) ∧ plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1
        then (9 / 64 : ℝ) else 0 := by
      calc _ = ∑ k : Λ.boxLinks, ∑ p ∈ touchingPlaquettes Λ originLink, ∑ l : Λ.boxLinks,
              if ¬(l = l₀ ∧ k = l₀) ∧ plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1
              then (9 / 64 : ℝ) else 0 := Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ p ∈ touchingPlaquettes Λ originLink, ∑ k : Λ.boxLinks, ∑ l : Λ.boxLinks,
              if ¬(l = l₀ ∧ k = l₀) ∧ plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1
              then (9 / 64 : ℝ) else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hswap]
    have hper_p : ∀ p ∈ touchingPlaquettes Λ originLink,
        (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
          if ¬(l = l₀ ∧ k = l₀) ∧ plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1
          then (9 / 64 : ℝ) else 0) = 15 * (9 / 64) := by
      intro p hp
      have hpb : p ∈ Λ.boxPlaquettes := (Finset.mem_filter.mp hp).1
      have htl0 : plaquetteTouchesLink p l₀.1 := (Finset.mem_filter.mp hp).2
      have ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquettes_links_mem_boxLinks hpb
      have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct p
      let k1 : Λ.boxLinks := ⟨⟨p.site, p.dir1⟩, hl1⟩
      let k2 : Λ.boxLinks := ⟨⟨shiftSite p.site p.dir1, p.dir2⟩, hl2⟩
      let k3 : Λ.boxLinks := ⟨⟨shiftSite p.site p.dir2, p.dir1⟩, hl3⟩
      let k4 : Λ.boxLinks := ⟨⟨p.site, p.dir2⟩, hl4⟩
      have hfilt : (Finset.univ.filter fun l : Λ.boxLinks => plaquetteTouchesLink p l.1) =
          {k1, k2, k3, k4} := by
        ext l; rw [Finset.mem_filter]
        simp [plaquetteTouchesLink, Subtype.ext_iff, k1, k2, k3, k4]
      have hcard4 : (Finset.univ.filter fun l : Λ.boxLinks => plaquetteTouchesLink p l.1).card = 4 := by
        rw [hfilt, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Subtype.ext_iff, k3, k4, h34]
        · simp [Subtype.ext_iff, k2, k3, k4, h23, h24]
        · simp [Subtype.ext_iff, k1, k2, k3, k4, h12, h13, h14]
      have htotal : (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
          if plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1 then (9 / 64 : ℝ) else 0) =
          16 * (9 / 64) := by
        have hsep : ∀ l k : Λ.boxLinks,
            (if plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1 then (9 / 64 : ℝ) else 0) =
            (if plaquetteTouchesLink p l.1 then (1 : ℝ) else 0) *
              (if plaquetteTouchesLink p k.1 then (9 / 64 : ℝ) else 0) := by
          intro l k
          by_cases hl : plaquetteTouchesLink p l.1 <;> by_cases hk : plaquetteTouchesLink p k.1 <;>
            simp only [hl, hk, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul, mul_zero]
        simp_rw [hsep, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, hcard4]
        norm_num
      have hdiff : (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
          if plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1 then (9 / 64 : ℝ) else 0) =
        (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
          if ¬(l = l₀ ∧ k = l₀) ∧ plaquetteTouchesLink p l.1 ∧ plaquetteTouchesLink p k.1
          then (9 / 64 : ℝ) else 0) +
        (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
          if l = l₀ ∧ k = l₀ then (9 / 64 : ℝ) else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases h0 : l = l₀ ∧ k = l₀
        · rcases h0 with ⟨rfl, rfl⟩; simp [htl0]
        · simp [h0]
      have hsingle : (∑ l : Λ.boxLinks, ∑ k : Λ.boxLinks,
          if l = l₀ ∧ k = l₀ then (9 / 64 : ℝ) else 0) = 9 / 64 := by
        rw [Finset.sum_eq_single l₀]
        · simp
        · intro l _ hne; refine Finset.sum_eq_zero fun k _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ l₀) h
      linarith
    rw [Finset.sum_congr rfl hper_p, Finset.sum_const, card_touchingPlaquettes_originLink Λ,
      nsmul_eq_mul]
    push_cast; ring
  rw [hS1, hS2]
  norm_num

/-- Exact first derivatives of `localSixPlaqAmb` at `defectConfig Λ`: purely along Cartan `su2GmH`. -/
private lemma boxLeftDerivAmb_localSixPlaq_defectConfig (Λ : SymmetricBox)
    (l : Λ.boxLinks) (a : GellMannIndex 2) :
    boxLeftDerivAmb l a (localSixPlaqAmb Λ) (boxMatrixVal (defectConfig Λ)) =
      if a = su2GmH then ((defectGradInt l.1 : ℝ) * (Real.sqrt 3 / 4)) else 0 := by
  have hsum : boxLeftDerivAmb l a (localSixPlaqAmb Λ) (boxMatrixVal (defectConfig Λ)) =
      ∑ p ∈ touchingPlaquettes Λ originLink,
        boxLeftDerivAmb l a (quadTraceAmb Λ p 1 1 1 1) (boxMatrixVal (defectConfig Λ)) := by
    unfold localSixPlaqAmb boxLeftDerivAmb
    rw [boxLeftDerivMatAmb_sum (touchingPlaquettes Λ originLink) l (gellMann 2 a) _
      (fun p _ => contDiff_const.add (contDiff_quadTraceAmb Λ p 1 1 1 1 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [boxLeftDerivMatAmb_add l (gellMann 2 a) contDiff_const (contDiff_quadTraceAmb Λ p 1 1 1 1 1)]
    have hc : boxLeftDerivMatAmb l (gellMann 2 a) (fun _ => (1 : ℝ)) (boxMatrixVal (defectConfig Λ)) = 0 := by
      unfold boxLeftDerivMatAmb; simp
    rw [hc, zero_add]
  rw [hsum]
  -- Evaluate each single touching plaquette `p`
  have hsingle_pos : ∀ ν : {ν : Fin 4 // ν ≠ 0},
      boxLeftDerivAmb l a (quadTraceAmb Λ (touchPlaqPos ν) 1 1 1 1) (boxMatrixVal (defectConfig Λ)) =
      if a = su2GmH then
        (((if l.1 = ⟨fun _ => 0, 0⟩ then (1 : ℤ) else 0) +
          (if l.1 = ⟨unitStep 0, ν.1⟩ then 1 else 0) -
          (if l.1 = ⟨unitStep ν.1, 0⟩ then 1 else 0) -
          (if l.1 = ⟨fun _ => 0, ν.1⟩ then 1 else 0) : ℤ) : ℝ) * (Real.sqrt 3 / 4)
      else 0 := by
    intro ν
    have hpb := (Finset.mem_filter.mp (touchPlaqPos_mem Λ ν)).1
    have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct (touchPlaqPos ν)
    have h0 : shiftSite (fun _ : Fin 4 => (0 : ℤ)) 0 = unitStep 0 := by funext ρ; simp [shiftSite]
    have hν : shiftSite (fun _ : Fin 4 => (0 : ℤ)) ν.1 = unitStep ν.1 := by funext ρ; simp [shiftSite]
    unfold boxLeftDerivAmb
    rw [boxLeftDerivMatAmb_quadTraceAmb hpb l (gellMann_isInsuN 2 a)]
    simp only [Matrix.one_mul, Matrix.mul_one, quadTraceAmb_defectConfig_pos,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
    simp only [touchPlaqPos, h0, hν] at h12 h13 h14 h23 h24 h34 ⊢
    by_cases e1 : l.1 = ⟨fun _ => 0, 0⟩
    · simp only [e1, h12, h13, h14, ↓reduceIte, re_trace_gellMann2_defectMat]
      split_ifs <;> push_cast <;> ring
    · by_cases e2 : l.1 = ⟨unitStep 0, ν.1⟩
      · simp only [e2, h12.symm, h23, h24, ↓reduceIte, Matrix.trace_mul_comm defectMat,
          re_trace_gellMann2_defectMat]
        split_ifs <;> push_cast <;> ring
      · by_cases e3 : l.1 = ⟨unitStep ν.1, 0⟩
        · simp only [e3, h13.symm, h23.symm, h34, ↓reduceIte, Matrix.trace_mul_comm defectMat,
            re_trace_gellMann2_defectMat]
          split_ifs <;> push_cast <;> ring
        · by_cases e4 : l.1 = ⟨fun _ => 0, ν.1⟩
          · simp only [e4, h14.symm, h24.symm, h34.symm, ↓reduceIte, Matrix.trace_mul_comm defectMat,
              re_trace_gellMann2_defectMat]
            split_ifs <;> push_cast <;> ring
          · simp [e1, e2, e3, e4]
  have hsingle_neg : ∀ ν : {ν : Fin 4 // ν ≠ 0},
      boxLeftDerivAmb l a (quadTraceAmb Λ (touchPlaqNeg ν) 1 1 1 1) (boxMatrixVal (defectConfig Λ)) =
      if a = su2GmH then
        ((-(if l.1 = ⟨fun ρ => -unitStep ν.1 ρ, 0⟩ then (1 : ℤ) else 0) -
          (if l.1 = ⟨fun ρ => unitStep 0 ρ - unitStep ν.1 ρ, ν.1⟩ then 1 else 0) +
          (if l.1 = ⟨fun _ => 0, 0⟩ then 1 else 0) +
          (if l.1 = ⟨fun ρ => -unitStep ν.1 ρ, ν.1⟩ then 1 else 0) : ℤ) : ℝ) * (Real.sqrt 3 / 4)
      else 0 := by
    intro ν
    have hpb := (Finset.mem_filter.mp (touchPlaqNeg_mem Λ ν)).1
    have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct (touchPlaqNeg ν)
    have h0 : shiftSite (fun ρ => -unitStep ν.1 ρ) 0 = fun ρ => unitStep 0 ρ - unitStep ν.1 ρ := by
      funext ρ; simp [shiftSite]; ring
    have hν : shiftSite (fun ρ => -unitStep ν.1 ρ) ν.1 = fun _ => 0 := by
      funext ρ; simp [shiftSite]
    unfold boxLeftDerivAmb
    rw [boxLeftDerivMatAmb_quadTraceAmb hpb l (gellMann_isInsuN 2 a)]
    simp only [Matrix.one_mul, Matrix.mul_one, quadTraceAmb_defectConfig_neg,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
    simp only [touchPlaqNeg, h0, hν] at h12 h13 h14 h23 h24 h34 ⊢
    by_cases e1 : l.1 = ⟨fun ρ => -unitStep ν.1 ρ, 0⟩
    · simp only [e1, h12, h13, h14, ↓reduceIte, re_trace_gellMann2_star_defectMat]
      split_ifs <;> push_cast <;> ring
    · by_cases e2 : l.1 = ⟨fun ρ => unitStep 0 ρ - unitStep ν.1 ρ, ν.1⟩
      · simp only [e2, h12.symm, h23, h24, ↓reduceIte, re_trace_gellMann2_star_defectMat]
        split_ifs <;> push_cast <;> ring
      · by_cases e3 : l.1 = ⟨fun _ => 0, 0⟩
        · simp only [e3, h13.symm, h23.symm, h34, ↓reduceIte, Matrix.trace_mul_comm (star defectMat),
            re_trace_gellMann2_star_defectMat]
          split_ifs <;> push_cast <;> ring
        · by_cases e4 : l.1 = ⟨fun ρ => -unitStep ν.1 ρ, ν.1⟩
          · simp only [e4, h14.symm, h24.symm, h34.symm, ↓reduceIte, Matrix.trace_mul_comm (star defectMat),
              re_trace_gellMann2_star_defectMat]
            split_ifs <;> push_cast <;> ring
          · simp [e1, e2, e3, e4]
  -- Biject `touchingPlaquettes Λ originLink` with `{ν : Fin 4 // ν ≠ 0} × Bool`
  let φ : {ν : Fin 4 // ν ≠ 0} × Bool → Plaquette := fun q =>
    if q.2 then touchPlaqPos q.1 else touchPlaqNeg q.1
  have hinj : Function.Injective φ := by
    intro q1 q2 heq
    have hdir2 : q1.1.1 = q2.1.1 := by
      have h := congrArg Plaquette.dir2 heq
      dsimp only [φ] at h
      split_ifs at h <;> exact h
    have hν : q1.1 = q2.1 := Subtype.ext hdir2
    have hb : q1.2 = q2.2 := by
      have hs := congrFun (congrArg Plaquette.site heq) q1.1.1
      dsimp only [φ] at hs
      cases hb1 : q1.2 <;> cases hb2 : q2.2
      · rfl
      · simp [hb1, hb2, touchPlaqPos, touchPlaqNeg, unitStep] at hs
      · simp [hb1, hb2, hdir2, touchPlaqPos, touchPlaqNeg, unitStep] at hs
      · rfl
    exact Prod.ext hν hb
  have hset : touchingPlaquettes Λ originLink = Finset.univ.image φ := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hp
      obtain ⟨ν, rfl | rfl⟩ := touchingPlaquettes_originLink_cases hp
      · exact ⟨(ν, true), rfl⟩
      · exact ⟨(ν, false), rfl⟩
    · rintro ⟨⟨ν, b⟩, rfl⟩
      cases b
      · exact touchPlaqNeg_mem Λ ν
      · exact touchPlaqPos_mem Λ ν
  rw [hset, Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_prod_type]
  simp only [φ, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hsingle_pos, hsingle_neg]
  by_cases ha : a = su2GmH
  · simp only [ha, ↓reduceIte, ← add_mul, ← Finset.sum_mul]
    congr 1
    simp_rw [← Int.cast_add]
    rw [← Int.cast_sum]
    congr 1
    -- Sum of integer indicators over `ν ∈ {1, 2, 3}` equals `defectGradInt l.1`
    have hsum_int :
        (∑ ν : {ν : Fin 4 // ν ≠ 0},
          (((if l.1 = ⟨fun _ => 0, 0⟩ then (1 : ℤ) else 0) +
            (if l.1 = ⟨unitStep 0, ν.1⟩ then 1 else 0) -
            (if l.1 = ⟨unitStep ν.1, 0⟩ then 1 else 0) -
            (if l.1 = ⟨fun _ => 0, ν.1⟩ then 1 else 0)) +
           (-(if l.1 = ⟨fun ρ => -unitStep ν.1 ρ, 0⟩ then (1 : ℤ) else 0) -
            (if l.1 = ⟨fun ρ => unitStep 0 ρ - unitStep ν.1 ρ, ν.1⟩ then 1 else 0) +
            (if l.1 = ⟨fun _ => 0, 0⟩ then 1 else 0) +
            (if l.1 = ⟨fun ρ => -unitStep ν.1 ρ, ν.1⟩ then 1 else 0)))) =
        defectGradInt l.1 := by
      let ν1 : {ν : Fin 4 // ν ≠ 0} := ⟨1, by decide⟩
      let ν2 : {ν : Fin 4 // ν ≠ 0} := ⟨2, by decide⟩
      let ν3 : {ν : Fin 4 // ν ≠ 0} := ⟨3, by decide⟩
      have huniv3 : (Finset.univ : Finset {ν : Fin 4 // ν ≠ 0}) = {ν1, ν2, ν3} := by
        ext ⟨μ, hμ⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff,
          ν1, ν2, ν3]
        rcases fin4_cases μ with rfl | rfl | rfl | rfl <;> simp at hμ ⊢
      rw [huniv3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      unfold defectGradInt originLink
      rcases l with ⟨⟨x, μ⟩, _⟩
      simp only
      -- Check the 4 directions `μ = 0, 1, 2, 3` directly!
      rcases fin4_cases μ with rfl | rfl | rfl | rfl
      · -- `μ = 0`: only `(0,0)`, `(e_j, 0)`, `(-e_j, 0)` can match
        simp only [Link.mk.injEq, Fin.reduceEq, and_false, and_true, ↓reduceIte,
          ne_eq, not_true_eq_false, false_and, ν1, ν2, ν3]
        by_cases h0 : x = fun _ => 0
        · subst h0
          have hne : ∀ (j : Fin 4), j ≠ 0 →
              (fun _ : Fin 4 => (0 : ℤ)) ≠ unitStep j ∧
              (fun _ : Fin 4 => (0 : ℤ)) ≠ (fun ρ => -unitStep j ρ) := by
            intro j _
            constructor <;> (intro h; have := congrFun h j; simp [unitStep] at this)
          simp [(hne 1 (by decide)).1, (hne 1 (by decide)).2,
            (hne 2 (by decide)).1, (hne 2 (by decide)).2,
            (hne 3 (by decide)).1, (hne 3 (by decide)).2]
        · have hdisj : ∀ (j k : Fin 4), j ≠ k →
              unitStep j ≠ unitStep k ∧
              (fun ρ => -unitStep j ρ) ≠ (fun ρ => -unitStep k ρ) ∧
              unitStep j ≠ (fun ρ => -unitStep k ρ) := by
            intro j k hjk
            refine ⟨?_, ?_, ?_⟩
            · intro h; have := congrFun h j; simp [unitStep, hjk] at this
            · intro h; have := congrFun h j; simp [unitStep, hjk] at this
            · intro h; have := congrFun h j; simp [unitStep, hjk] at this
          have hns : ∀ (j : Fin 4), unitStep j ≠ (fun ρ => -unitStep j ρ) := by
            intro j h; have := congrFun h j; simp [unitStep] at this
          by_cases e1 : x = unitStep 1
          · subst e1
            have hex : ∃ ν : Fin 4, ν ≠ 0 ∧ (unitStep 1 = unitStep ν ∨ unitStep 1 = fun ρ => -unitStep ν ρ) :=
              ⟨1, by decide, Or.inl rfl⟩
            simp [h0, hex, hns 1, (hdisj 1 2 (by decide)).1, (hdisj 1 3 (by decide)).1,
              (hdisj 1 2 (by decide)).2.2, (hdisj 1 3 (by decide)).2.2]
          · by_cases em1 : x = fun ρ => -unitStep 1 ρ
            · subst em1
              have hex : ∃ ν : Fin 4, ν ≠ 0 ∧ ((fun ρ => -unitStep 1 ρ) = unitStep ν ∨ (fun ρ => -unitStep 1 ρ) = fun ρ => -unitStep ν ρ) :=
                ⟨1, by decide, Or.inr rfl⟩
              simp [h0, hex, (hns 1).symm, (hdisj 2 1 (by decide)).2.2.symm, (hdisj 3 1 (by decide)).2.2.symm,
                (hdisj 1 2 (by decide)).2.1, (hdisj 1 3 (by decide)).2.1]
            · by_cases e2 : x = unitStep 2
              · subst e2
                have hex : ∃ ν : Fin 4, ν ≠ 0 ∧ (unitStep 2 = unitStep ν ∨ unitStep 2 = fun ρ => -unitStep ν ρ) :=
                  ⟨2, by decide, Or.inl rfl⟩
                simp [h0, hex, e1, em1, hns 2, (hdisj 2 3 (by decide)).1, (hdisj 2 3 (by decide)).2.2]
              · by_cases em2 : x = fun ρ => -unitStep 2 ρ
                · subst em2
                  have hex : ∃ ν : Fin 4, ν ≠ 0 ∧ ((fun ρ => -unitStep 2 ρ) = unitStep ν ∨ (fun ρ => -unitStep 2 ρ) = fun ρ => -unitStep ν ρ) :=
                    ⟨2, by decide, Or.inr rfl⟩
                  simp [h0, hex, e1, em1, e2, (hdisj 3 2 (by decide)).2.2.symm, (hdisj 2 3 (by decide)).2.1]
                · by_cases e3 : x = unitStep 3
                  · subst e3
                    have hex : ∃ ν : Fin 4, ν ≠ 0 ∧ (unitStep 3 = unitStep ν ∨ unitStep 3 = fun ρ => -unitStep ν ρ) :=
                      ⟨3, by decide, Or.inl rfl⟩
                    simp [h0, hex, e1, em1, e2, em2, hns 3]
                  · by_cases em3 : x = fun ρ => -unitStep 3 ρ
                    · subst em3
                      have hex : ∃ ν : Fin 4, ν ≠ 0 ∧ ((fun ρ => -unitStep 3 ρ) = unitStep ν ∨ (fun ρ => -unitStep 3 ρ) = fun ρ => -unitStep ν ρ) :=
                        ⟨3, by decide, Or.inr rfl⟩
                      simp [h0, hex, e1, em1, e2, em2, e3]
                    · have hno : ¬ ∃ ν : Fin 4, ν ≠ 0 ∧ (x = unitStep ν ∨ x = fun ρ => -unitStep ν ρ) := by
                        rintro ⟨ν, hν, hx⟩
                        rcases fin4_cases ν with rfl | rfl | rfl | rfl
                        · exact hν rfl
                        · rcases hx with h | h <;> [exact e1 h; exact em1 h]
                        · rcases hx with h | h <;> [exact e2 h; exact em2 h]
                        · rcases hx with h | h <;> [exact e3 h; exact em3 h]
                      simp [h0, hno, e1, em1, e2, em2, e3, em3]
      · -- `μ = 1`
        simp only [Link.mk.injEq, Fin.reduceEq, and_false, and_true, ↓reduceIte,
          ne_eq, not_false_eq_true, true_and, false_and, ν1, ν2, ν3]
        have h1 : unitStep (0 : Fin 4) ≠ (fun _ => 0) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        have h2 : unitStep (0 : Fin 4) ≠ (fun ρ => unitStep 0 ρ - unitStep 1 ρ) := by
          intro h; have := congrFun h 1; simp [unitStep] at this
        have h3 : unitStep (0 : Fin 4) ≠ (fun ρ => -unitStep 1 ρ) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        have h4 : (fun _ : Fin 4 => (0 : ℤ)) ≠ (fun ρ => unitStep 0 ρ - unitStep 1 ρ) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        have h5 : (fun _ : Fin 4 => (0 : ℤ)) ≠ (fun ρ => -unitStep 1 ρ) := by
          intro h; have := congrFun h 1; simp [unitStep] at this
        have h6 : (fun ρ : Fin 4 => unitStep 0 ρ - unitStep 1 ρ) ≠ (fun ρ => -unitStep 1 ρ) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        by_cases c1 : x = unitStep 0
        · subst c1; simp [h1, h2, h3]
        · by_cases c2 : x = fun _ => 0
          · subst c2; simp [c1, h4, h5]
          · by_cases c3 : x = fun ρ => unitStep 0 ρ - unitStep 1 ρ
            · subst c3; simp [c1, c2, h6]
            · by_cases c4 : x = fun ρ => -unitStep 1 ρ
              · subst c4; simp [c1, c2, c3]
              · simp [c1, c2, c3, c4]
      · -- `μ = 2`
        simp only [Link.mk.injEq, Fin.reduceEq, and_false, and_true, ↓reduceIte,
          ne_eq, not_false_eq_true, true_and, false_and, ν1, ν2, ν3]
        have h1 : unitStep (0 : Fin 4) ≠ (fun _ => 0) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        have h2 : unitStep (0 : Fin 4) ≠ (fun ρ => unitStep 0 ρ - unitStep 2 ρ) := by
          intro h; have := congrFun h 2; simp [unitStep] at this
        have h3 : unitStep (0 : Fin 4) ≠ (fun ρ => -unitStep 2 ρ) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        have h4 : (fun _ : Fin 4 => (0 : ℤ)) ≠ (fun ρ => unitStep 0 ρ - unitStep 2 ρ) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        have h5 : (fun _ : Fin 4 => (0 : ℤ)) ≠ (fun ρ => -unitStep 2 ρ) := by
          intro h; have := congrFun h 2; simp [unitStep] at this
        have h6 : (fun ρ : Fin 4 => unitStep 0 ρ - unitStep 2 ρ) ≠ (fun ρ => -unitStep 2 ρ) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        by_cases c1 : x = unitStep 0
        · subst c1; simp [h1, h2, h3]
        · by_cases c2 : x = fun _ => 0
          · subst c2; simp [c1, h4, h5]
          · by_cases c3 : x = fun ρ => unitStep 0 ρ - unitStep 2 ρ
            · subst c3; simp [c1, c2, h6]
            · by_cases c4 : x = fun ρ => -unitStep 2 ρ
              · subst c4; simp [c1, c2, c3]
              · simp [c1, c2, c3, c4]
      · -- `μ = 3`
        simp only [Link.mk.injEq, Fin.reduceEq, and_false, and_true, ↓reduceIte,
          ne_eq, not_false_eq_true, true_and, false_and, ν1, ν2, ν3]
        have h1 : unitStep (0 : Fin 4) ≠ (fun _ => 0) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        have h2 : unitStep (0 : Fin 4) ≠ (fun ρ => unitStep 0 ρ - unitStep 3 ρ) := by
          intro h; have := congrFun h 3; simp [unitStep] at this
        have h3 : unitStep (0 : Fin 4) ≠ (fun ρ => -unitStep 3 ρ) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        have h4 : (fun _ : Fin 4 => (0 : ℤ)) ≠ (fun ρ => unitStep 0 ρ - unitStep 3 ρ) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        have h5 : (fun _ : Fin 4 => (0 : ℤ)) ≠ (fun ρ => -unitStep 3 ρ) := by
          intro h; have := congrFun h 3; simp [unitStep] at this
        have h6 : (fun ρ : Fin 4 => unitStep 0 ρ - unitStep 3 ρ) ≠ (fun ρ => -unitStep 3 ρ) := by
          intro h; have := congrFun h 0; simp [unitStep] at this
        by_cases c1 : x = unitStep 0
        · subst c1; simp [h1, h2, h3]
        · by_cases c2 : x = fun _ => 0
          · subst c2; simp [c1, h4, h5]
          · by_cases c3 : x = fun ρ => unitStep 0 ρ - unitStep 3 ρ
            · subst c3; simp [c1, c2, h6]
            · by_cases c4 : x = fun ρ => -unitStep 3 ρ
              · subst c4; simp [c1, c2, c3]
              · simp [c1, c2, c3, c4]
    exact hsum_int
  · simp [ha]

/-- Gauge potential `φ` whose discrete gradient `d₀ φ` cancels every spatial component of `defectGradInt`. -/
private def defectGaugePot (x : Site) : ℤ :=
  if x = unitStep 0 then 1 else if x = fun _ => 0 then -1 else 0

/-- Purely temporal shifted field `m'(x, 0) = a(x)` satisfying `m' = defectGradInt + d₀ φ`. -/
private def defectTemporalPot (x : Site) : ℤ :=
  if x = fun _ => 0 then 8
  else if x = unitStep 0 ∨ x = (fun ρ => -unitStep 0 ρ) ∨
    (∃ ν : Fin 4, ν ≠ 0 ∧ (x = unitStep ν ∨ x = fun ρ => -unitStep ν ρ)) then -1
  else 0

private lemma defectGradInt_add_grad_eq_temporal (l : Link) :
    defectGradInt l + (defectGaugePot (shiftSite l.site l.dir) - defectGaugePot l.site) =
      if l.dir = 0 then defectTemporalPot l.site else 0 := by
  rcases l with ⟨x, μ⟩
  have hshift_eq : ∀ (y : Site) (d : Fin 4),
      shiftSite x d = y ↔ x = fun ρ => y ρ - unitStep d ρ := by
    intro y d
    constructor
    · intro h; funext ρ; have := congrFun h ρ; simp only [shiftSite] at this; linarith
    · intro h; funext ρ; rw [h]; simp [shiftSite]
  have hne01 : unitStep (0 : Fin 4) ≠ (fun _ => 0) := by
    intro h; have := congrFun h 0; simp [unitStep] at this
  have hne0m : unitStep (0 : Fin 4) ≠ (fun ρ => -unitStep 0 ρ) := by
    intro h; have := congrFun h 0; simp [unitStep] at this
  have hnem0 : (fun ρ : Fin 4 => -unitStep 0 ρ) ≠ (fun _ => 0) := by
    intro h; have := congrFun h 0; simp [unitStep] at this
  by_cases hμ0 : μ = 0
  · subst hμ0
    simp only [↓reduceIte]
    unfold defectGradInt defectGaugePot defectTemporalPot originLink
    simp only [Link.mk.injEq, and_true, hshift_eq]
    have hsub0 : (fun ρ : Fin 4 => unitStep 0 ρ - unitStep 0 ρ) = fun _ => 0 := by
      funext ρ; ring
    have hsubm : (fun ρ : Fin 4 => (0 : ℤ) - unitStep 0 ρ) = fun ρ => -unitStep 0 ρ := by
      funext ρ; ring
    rw [hsub0, hsubm]
    by_cases hx0 : x = fun _ => 0
    · subst hx0
      have hno : ¬ ∃ ν : Fin 4, ν ≠ 0 ∧ ((fun _ : Fin 4 => (0 : ℤ)) = unitStep ν ∨ (fun _ : Fin 4 => (0 : ℤ)) = fun ρ => -unitStep ν ρ) := by
        rintro ⟨ν, _, h | h⟩ <;> (have := congrFun h ν; simp [unitStep] at this)
      simp [hne01.symm, hnem0.symm, hno]
    · by_cases hxe0 : x = unitStep 0
      · subst hxe0
        have hno : ¬ ∃ ν : Fin 4, ν ≠ 0 ∧ (unitStep 0 = unitStep ν ∨ unitStep 0 = fun ρ => -unitStep ν ρ) := by
          rintro ⟨ν, hν, h | h⟩ <;> (have := congrFun h 0; simp [unitStep, hν.symm] at this)
        simp [hx0, hne0m, hno]
      · by_cases hxm0 : x = fun ρ => -unitStep 0 ρ
        · subst hxm0
          have hno : ¬ ∃ ν : Fin 4, ν ≠ 0 ∧ ((fun ρ => -unitStep 0 ρ) = unitStep ν ∨ (fun ρ => -unitStep 0 ρ) = fun ρ => -unitStep ν ρ) := by
            rintro ⟨ν, hν, h | h⟩ <;> (have := congrFun h 0; simp [unitStep, hν.symm] at this)
          simp [hx0, hne0m.symm, hno]
        · by_cases hsp : ∃ ν : Fin 4, ν ≠ 0 ∧ (x = unitStep ν ∨ x = fun ρ => -unitStep ν ρ)
          · simp [hx0, hxe0, hxm0, hsp]
          · simp [hx0, hxe0, hxm0, hsp]
  · simp only [hμ0, ↓reduceIte]
    unfold defectGradInt defectGaugePot originLink
    simp only [Link.mk.injEq, hμ0, and_false, false_and, ↓reduceIte, ne_eq, not_false_eq_true,
      true_and, hshift_eq]
    have hsubm : (fun ρ : Fin 4 => (0 : ℤ) - unitStep μ ρ) = fun ρ => -unitStep μ ρ := by
      funext ρ; ring
    rw [hsubm]
    have h1 : unitStep (0 : Fin 4) ≠ (fun _ => 0) := hne01
    have h2 : unitStep (0 : Fin 4) ≠ (fun ρ => unitStep 0 ρ - unitStep μ ρ) := by
      intro h; have := congrFun h μ; simp [unitStep, hμ0] at this
    have h3 : unitStep (0 : Fin 4) ≠ (fun ρ => -unitStep μ ρ) := by
      intro h; have := congrFun h 0; simp [unitStep, Ne.symm hμ0] at this
    have h4 : (fun _ : Fin 4 => (0 : ℤ)) ≠ (fun ρ => unitStep 0 ρ - unitStep μ ρ) := by
      intro h; have := congrFun h 0; simp [unitStep, Ne.symm hμ0] at this
    have h5 : (fun _ : Fin 4 => (0 : ℤ)) ≠ (fun ρ => -unitStep μ ρ) := by
      intro h; have := congrFun h μ; simp [unitStep] at this
    have h6 : (fun ρ : Fin 4 => unitStep 0 ρ - unitStep μ ρ) ≠ (fun ρ => -unitStep μ ρ) := by
      intro h; have := congrFun h 0; simp [unitStep, Ne.symm hμ0] at this
    by_cases c1 : x = unitStep 0
    · subst c1; simp [h1, h2, h3]
    · by_cases c2 : x = fun _ => 0
      · subst c2; simp [c1, h4, h5]
      · by_cases c3 : x = fun ρ => unitStep 0 ρ - unitStep μ ρ
        · subst c3; simp [c1, c2, h6]
        · by_cases c4 : x = fun ρ => -unitStep μ ρ
          · subst c4; simp [c1, c2, c3]
          · simp [c1, c2, c3, c4]

/-- Exact coboundary reduction of `(d₁ defectGradInt)_p` on EVERY plaquette `p` with `p.dir1 < p.dir2`. -/
private lemma plaqDiff_defectGradInt_eq (p : Plaquette) (hlt : p.dir1 < p.dir2) :
    plaqDiff (fun l => (defectGradInt l : ℝ)) p =
      if p.dir1 = 0 then
        ((defectTemporalPot p.site : ℝ) - (defectTemporalPot (shiftSite p.site p.dir2) : ℝ))
      else 0 := by
  have h1 := defectGradInt_add_grad_eq_temporal ⟨p.site, p.dir1⟩
  have h2 := defectGradInt_add_grad_eq_temporal ⟨shiftSite p.site p.dir1, p.dir2⟩
  have h3 := defectGradInt_add_grad_eq_temporal ⟨shiftSite p.site p.dir2, p.dir1⟩
  have h4 := defectGradInt_add_grad_eq_temporal ⟨p.site, p.dir2⟩
  have hd2 : p.dir2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le p.dir1) hlt)
  simp only [hd2, ↓reduceIte] at h2 h4
  have hint : defectGradInt ⟨p.site, p.dir1⟩ +
      defectGradInt ⟨shiftSite p.site p.dir1, p.dir2⟩ -
      defectGradInt ⟨shiftSite p.site p.dir2, p.dir1⟩ -
      defectGradInt ⟨p.site, p.dir2⟩ =
      if p.dir1 = 0 then defectTemporalPot p.site - defectTemporalPot (shiftSite p.site p.dir2)
      else 0 := by
    rw [shiftSite_comm p.site p.dir2 p.dir1] at h3
    split_ifs at h1 h3 ⊢ <;> linarith
  have hcast : ((defectGradInt ⟨p.site, p.dir1⟩ +
      defectGradInt ⟨shiftSite p.site p.dir1, p.dir2⟩ -
      defectGradInt ⟨shiftSite p.site p.dir2, p.dir1⟩ -
      defectGradInt ⟨p.site, p.dir2⟩ : ℤ) : ℝ) =
      ((if p.dir1 = 0 then defectTemporalPot p.site - defectTemporalPot (shiftSite p.site p.dir2)
        else 0 : ℤ) : ℝ) := congrArg Int.cast hint
  unfold plaqDiff
  push_cast at hcast
  rw [hcast]

/-- Universal flat-plaquette sum upper bound `∑_{flat p} (d₁ m)_p² ≤ 42` on EVERY `SymmetricBox`. -/
private lemma sum_flat_plaqDiff_sq_le_42 (Λ : SymmetricBox) :
    (∑ p ∈ Λ.boxPlaquettes.filter (fun p => ¬ plaquetteTouchesLink p originLink),
      (plaqDiff (fun l => (defectGradInt l : ℝ)) p) ^ 2) ≤ 42 := by
  let S8 : Finset Site :=
    { unitStep 0, fun ρ => -unitStep 0 ρ,
      unitStep 1, fun ρ => -unitStep 1 ρ,
      unitStep 2, fun ρ => -unitStep 2 ρ,
      unitStep 3, fun ρ => -unitStep 3 ρ }
  have hmemS8 : ∀ x : Site, x ∈ S8 ↔
      x = unitStep 0 ∨ x = (fun ρ => -unitStep 0 ρ) ∨
      (∃ ν : Fin 4, ν ≠ 0 ∧ (x = unitStep ν ∨ x = fun ρ => -unitStep ν ρ)) := by
    intro x
    simp only [S8, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨1, by decide, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨1, by decide, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨2, by decide, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨2, by decide, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨3, by decide, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨3, by decide, Or.inr rfl⟩)
    · rintro (rfl | rfl | ⟨ν, hν, rfl | rfl⟩)
      · left; rfl
      · right; left; rfl
      · rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp at hν ⊢
      · rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> simp at hν ⊢
  -- For any flat plaquette `p` with `p.dir1 = 0`, neither `p.site` nor `shiftSite p.site p.dir2` is `0`
  have hpt : ∀ p ∈ Λ.boxPlaquettes.filter (fun p => ¬ plaquetteTouchesLink p originLink),
      (plaqDiff (fun l => (defectGradInt l : ℝ)) p) ^ 2 ≤
      (if p.dir1 = 0 ∧ p.site ∈ S8 then (1 : ℝ) else 0) +
      (if p.dir1 = 0 ∧ shiftSite p.site p.dir2 ∈ S8 then (1 : ℝ) else 0) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hlt := dir1_lt_dir2_of_mem_boxPlaquettes hp.1
    rw [plaqDiff_defectGradInt_eq p hlt]
    by_cases hd1 : p.dir1 = 0
    · simp only [hd1, true_and, ↓reduceIte]
      have hx_ne0 : p.site ≠ fun _ => 0 := by
        intro h0
        apply hp.2
        left
        cases p; simp at hd1 h0; subst hd1; subst h0; rfl
      have hsh_ne0 : shiftSite p.site p.dir2 ≠ fun _ => 0 := by
        intro h0
        apply hp.2
        right; right; left
        cases p; simp at hd1; subst hd1; simp [originLink, h0]
      have ha : defectTemporalPot p.site = if p.site ∈ S8 then -1 else 0 := by
        unfold defectTemporalPot; simp [hx_ne0, hmemS8]
      have hb : defectTemporalPot (shiftSite p.site p.dir2) =
          if shiftSite p.site p.dir2 ∈ S8 then -1 else 0 := by
        unfold defectTemporalPot; simp [hsh_ne0, hmemS8]
      rw [ha, hb]
      by_cases h1 : p.site ∈ S8 <;> by_cases h2 : shiftSite p.site p.dir2 ∈ S8 <;>
        simp [h1, h2] <;> norm_num
    · simp [hd1]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  -- Bound each of the two indicator sums by counting plaquettes incident to each `y ∈ S8`
  let F := Λ.boxPlaquettes.filter (fun p => ¬ plaquetteTouchesLink p originLink)
  have hsum_left : (∑ p ∈ F, if p.dir1 = 0 ∧ p.site ∈ S8 then (1 : ℝ) else 0) ≤ 21 := by
    have hrew : (∑ p ∈ F, if p.dir1 = 0 ∧ p.site ∈ S8 then (1 : ℝ) else 0) =
        ∑ y ∈ S8, ((F.filter fun p => p.dir1 = 0 ∧ p.site = y).card : ℝ) := by
      have h1 : ∀ p ∈ F, (if p.dir1 = 0 ∧ p.site ∈ S8 then (1 : ℝ) else 0) =
          ∑ y ∈ S8, if p.dir1 = 0 ∧ p.site = y then (1 : ℝ) else 0 := by
        intro p _
        by_cases h0 : p.dir1 = 0
        · simp only [h0, true_and, Finset.sum_ite_eq]
        · simp [h0]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrew]
    -- For every `y ∈ S8`, the map `p ↦ p.dir2` injects into `{1, 2, 3}` (and avoids `j` when `y = -e_j`!)
    have hcard_le3 : ∀ y : Site,
        ((F.filter fun p => p.dir1 = 0 ∧ p.site = y).card : ℝ) ≤ 3 := by
      intro y
      have hle : (F.filter fun p => p.dir1 = 0 ∧ p.site = y).card ≤
          ((Finset.univ : Finset (Fin 4)).erase 0).card := by
        refine Finset.card_le_card_of_injOn Plaquette.dir2 (fun p hp => ?_) (fun p hp q hq heq => ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hp
          have hlt := dir1_lt_dir2_of_mem_boxPlaquettes (Finset.mem_filter.mp hp.1).1
          rw [hp.2.1] at hlt
          exact Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩
        · rw [Finset.mem_coe, Finset.mem_filter] at hp hq
          cases p; cases q
          simp at hp hq heq
          subst heq
          rcases hp.2 with ⟨rfl, rfl⟩
          rcases hq.2 with ⟨rfl, rfl⟩
          rfl
      have h3 : ((Finset.univ : Finset (Fin 4)).erase 0).card = 3 := by decide
      rw [h3] at hle
      exact_mod_cast hle
    have hcard_le2_neg : ∀ (j : Fin 4), j ≠ 0 →
        ((F.filter fun p => p.dir1 = 0 ∧ p.site = fun ρ => -unitStep j ρ).card : ℝ) ≤ 2 := by
      intro j hj
      have hle : (F.filter fun p => p.dir1 = 0 ∧ p.site = fun ρ => -unitStep j ρ).card ≤
          (((Finset.univ : Finset (Fin 4)).erase 0).erase j).card := by
        refine Finset.card_le_card_of_injOn Plaquette.dir2 (fun p hp => ?_) (fun p hp q hq heq => ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hp
          have hnt := (Finset.mem_filter.mp hp.1).2
          have hlt := dir1_lt_dir2_of_mem_boxPlaquettes (Finset.mem_filter.mp hp.1).1
          rw [hp.2.1] at hlt
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩⟩
          intro hdj
          apply hnt
          right; right; left
          unfold originLink
          rw [hp.2.1, hp.2.2, hdj]
          congr 1; funext ρ; simp [shiftSite]
        · rw [Finset.mem_coe, Finset.mem_filter] at hp hq
          rcases p with ⟨p_site, p_d1, p_d2, _⟩
          rcases q with ⟨q_site, q_d1, q_d2, _⟩
          simp at hp hq heq
          subst heq
          rcases hp.2 with ⟨rfl, rfl⟩
          rcases hq.2 with ⟨rfl, rfl⟩
          rfl
      have h2 : (((Finset.univ : Finset (Fin 4)).erase 0).erase j).card = 2 := by
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp at hj ⊢ <;> decide
      rw [h2] at hle
      exact_mod_cast hle
    have hle_sum : ∑ y ∈ S8, ((F.filter fun p => p.dir1 = 0 ∧ p.site = y).card : ℝ) ≤
        ∑ y ∈ S8, (if ∃ j : Fin 4, j ≠ 0 ∧ y = fun ρ => -unitStep j ρ then (2 : ℝ) else 3) := by
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h
      · rcases h with ⟨j, hj, rfl⟩; exact hcard_le2_neg j hj
      · exact hcard_le3 y
    refine hle_sum.trans ?_
    -- Evaluate sum over the 8 distinct elements of S8: five 3s and three 2s = 15 + 6 = 21
    have hd_all : ∀ (a b : Fin 4), a ≠ b →
        unitStep a ≠ unitStep b ∧
        (fun ρ => -unitStep a ρ) ≠ (fun ρ => -unitStep b ρ) ∧
        unitStep a ≠ (fun ρ => -unitStep b ρ) := by
      intro a b hab
      refine ⟨?_, ?_, ?_⟩
      · intro h; have := congrFun h a; simp [unitStep, hab] at this
      · intro h; have := congrFun h a; simp [unitStep, hab] at this
      · intro h; have := congrFun h a; simp [unitStep, hab] at this
    have hns : ∀ a : Fin 4, unitStep a ≠ (fun ρ => -unitStep a ρ) := by
      intro a h; have := congrFun h a; simp [unitStep] at this
    have hnot_neg : ∀ (a : Fin 4), ¬ ∃ j : Fin 4, j ≠ 0 ∧ unitStep a = fun ρ => -unitStep j ρ := by
      rintro a ⟨j, _, h⟩
      by_cases haj : a = j
      · subst haj; exact hns a h
      · exact (hd_all a j haj).2.2 h
    have hnot_neg0 : ¬ ∃ j : Fin 4, j ≠ 0 ∧ (fun ρ => -unitStep 0 ρ) = fun ρ => -unitStep j ρ := by
      rintro ⟨j, hj, h⟩; exact (hd_all 0 j hj.symm).2.1 h
    unfold S8
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [hnot_neg, hnot_neg0, ↓reduceIte,
        show ∃ j : Fin 4, j ≠ 0 ∧ (fun ρ => -unitStep 1 ρ) = fun ρ => -unitStep j ρ from ⟨1, by decide, rfl⟩,
        show ∃ j : Fin 4, j ≠ 0 ∧ (fun ρ => -unitStep 2 ρ) = fun ρ => -unitStep j ρ from ⟨2, by decide, rfl⟩,
        show ∃ j : Fin 4, j ≠ 0 ∧ (fun ρ => -unitStep 3 ρ) = fun ρ => -unitStep j ρ from ⟨3, by decide, rfl⟩]
      norm_num
    · simp [hns 3]
    · simp [hns 2, (hd_all 2 3 (by decide)).1, (hd_all 2 3 (by decide)).2.1,
        (hd_all 2 3 (by decide)).2.2, (hd_all 3 2 (by decide)).2.2.symm]
    · simp [hns 2, (hd_all 2 3 (by decide)).1, (hd_all 2 3 (by decide)).2.2]
    · simp [(hd_all 1 2 (by decide)).2.1, (hd_all 1 3 (by decide)).2.1,
        (hd_all 2 1 (by decide)).2.2.symm, (hd_all 3 1 (by decide)).2.2.symm]
    · simp [hns 1, (hd_all 1 2 (by decide)).1, (hd_all 1 3 (by decide)).1,
        (hd_all 1 2 (by decide)).2.2, (hd_all 1 3 (by decide)).2.2]
    · simp [(hd_all 0 1 (by decide)).2.1, (hd_all 0 2 (by decide)).2.1, (hd_all 0 3 (by decide)).2.1,
        (hd_all 1 0 (by decide)).2.2.symm, (hd_all 2 0 (by decide)).2.2.symm,
        (hd_all 3 0 (by decide)).2.2.symm]
    · simp [hns 0, (hd_all 0 1 (by decide)).1, (hd_all 0 2 (by decide)).1, (hd_all 0 3 (by decide)).1,
        (hd_all 0 1 (by decide)).2.2, (hd_all 0 2 (by decide)).2.2, (hd_all 0 3 (by decide)).2.2]
  have hsum_right : (∑ p ∈ F, if p.dir1 = 0 ∧ shiftSite p.site p.dir2 ∈ S8 then (1 : ℝ) else 0) ≤ 21 := by
    have hrew : (∑ p ∈ F, if p.dir1 = 0 ∧ shiftSite p.site p.dir2 ∈ S8 then (1 : ℝ) else 0) =
        ∑ y ∈ S8, ((F.filter fun p => p.dir1 = 0 ∧ shiftSite p.site p.dir2 = y).card : ℝ) := by
      have h1 : ∀ p ∈ F, (if p.dir1 = 0 ∧ shiftSite p.site p.dir2 ∈ S8 then (1 : ℝ) else 0) =
          ∑ y ∈ S8, if p.dir1 = 0 ∧ shiftSite p.site p.dir2 = y then (1 : ℝ) else 0 := by
        intro p _
        by_cases h0 : p.dir1 = 0
        · simp only [h0, true_and, Finset.sum_ite_eq]
        · simp [h0]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hrew]
    have hcard_le3 : ∀ y : Site,
        ((F.filter fun p => p.dir1 = 0 ∧ shiftSite p.site p.dir2 = y).card : ℝ) ≤ 3 := by
      intro y
      have hle : (F.filter fun p => p.dir1 = 0 ∧ shiftSite p.site p.dir2 = y).card ≤
          ((Finset.univ : Finset (Fin 4)).erase 0).card := by
        refine Finset.card_le_card_of_injOn Plaquette.dir2 (fun p hp => ?_) (fun p hp q hq heq => ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hp
          have hlt := dir1_lt_dir2_of_mem_boxPlaquettes (Finset.mem_filter.mp hp.1).1
          rw [hp.2.1] at hlt
          exact Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩
        · rw [Finset.mem_coe, Finset.mem_filter] at hp hq
          rcases p with ⟨p_site, p_d1, p_d2, _⟩
          rcases q with ⟨q_site, q_d1, q_d2, _⟩
          simp at hp hq heq
          subst heq
          rcases hp.2 with ⟨rfl, hsp⟩
          rcases hq.2 with ⟨rfl, hsq⟩
          have hsite : ∀ ρ, p_site ρ = q_site ρ := by
            intro ρ
            have h1 := congrFun hsp ρ
            have h2 := congrFun hsq ρ
            simp only [shiftSite] at h1 h2
            linarith
          have hseq : p_site = q_site := funext hsite
          subst hseq; rfl
      have h3 : ((Finset.univ : Finset (Fin 4)).erase 0).card = 3 := by decide
      rw [h3] at hle
      exact_mod_cast hle
    have hcard_le2_pos : ∀ (j : Fin 4), j ≠ 0 →
        ((F.filter fun p => p.dir1 = 0 ∧ shiftSite p.site p.dir2 = unitStep j).card : ℝ) ≤ 2 := by
      intro j hj
      have hle : (F.filter fun p => p.dir1 = 0 ∧ shiftSite p.site p.dir2 = unitStep j).card ≤
          (((Finset.univ : Finset (Fin 4)).erase 0).erase j).card := by
        refine Finset.card_le_card_of_injOn Plaquette.dir2 (fun p hp => ?_) (fun p hp q hq heq => ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hp
          have hnt := (Finset.mem_filter.mp hp.1).2
          have hlt := dir1_lt_dir2_of_mem_boxPlaquettes (Finset.mem_filter.mp hp.1).1
          rw [hp.2.1] at hlt
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩⟩
          intro hdj
          apply hnt
          left
          have hs0 : p.site = fun _ => 0 := by
            funext ρ
            have := congrFun hp.2.2 ρ
            rw [hdj] at this
            simp only [shiftSite] at this
            linarith
          unfold originLink
          rw [hp.2.1, hs0]
        · rw [Finset.mem_coe, Finset.mem_filter] at hp hq
          rcases p with ⟨p_site, p_d1, p_d2, _⟩
          rcases q with ⟨q_site, q_d1, q_d2, _⟩
          simp at hp hq heq
          subst heq
          rcases hp.2 with ⟨rfl, hsp⟩
          rcases hq.2 with ⟨rfl, hsq⟩
          have hsite : ∀ ρ, p_site ρ = q_site ρ := by
            intro ρ
            have h1 := congrFun hsp ρ
            have h2 := congrFun hsq ρ
            simp only [shiftSite] at h1 h2
            linarith
          have hseq : p_site = q_site := funext hsite
          subst hseq; rfl
      have h2 : (((Finset.univ : Finset (Fin 4)).erase 0).erase j).card = 2 := by
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp at hj ⊢ <;> decide
      rw [h2] at hle
      exact_mod_cast hle
    have hle_sum : ∑ y ∈ S8, ((F.filter fun p => p.dir1 = 0 ∧ shiftSite p.site p.dir2 = y).card : ℝ) ≤
        ∑ y ∈ S8, (if ∃ j : Fin 4, j ≠ 0 ∧ y = unitStep j then (2 : ℝ) else 3) := by
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h
      · rcases h with ⟨j, hj, rfl⟩; exact hcard_le2_pos j hj
      · exact hcard_le3 y
    refine hle_sum.trans ?_
    have hd_all : ∀ (a b : Fin 4), a ≠ b →
        unitStep a ≠ unitStep b ∧
        (fun ρ => -unitStep a ρ) ≠ (fun ρ => -unitStep b ρ) ∧
        unitStep a ≠ (fun ρ => -unitStep b ρ) := by
      intro a b hab
      refine ⟨?_, ?_, ?_⟩
      · intro h; have := congrFun h a; simp [unitStep, hab] at this
      · intro h; have := congrFun h a; simp [unitStep, hab] at this
      · intro h; have := congrFun h a; simp [unitStep, hab] at this
    have hns : ∀ a : Fin 4, unitStep a ≠ (fun ρ => -unitStep a ρ) := by
      intro a h; have := congrFun h a; simp [unitStep] at this
    have hnot_pos : ∀ (a : Fin 4), ¬ ∃ j : Fin 4, j ≠ 0 ∧ (fun ρ => -unitStep a ρ) = unitStep j := by
      rintro a ⟨j, _, h⟩
      by_cases haj : a = j
      · subst haj; exact (hns a).symm h
      · exact (hd_all j a (Ne.symm haj)).2.2.symm h
    have hnot_pos0 : ¬ ∃ j : Fin 4, j ≠ 0 ∧ unitStep 0 = unitStep j := by
      rintro ⟨j, hj, h⟩; exact (hd_all 0 j hj.symm).1 h
    unfold S8
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [hnot_pos, hnot_pos0, ↓reduceIte,
        show ∃ j : Fin 4, j ≠ 0 ∧ unitStep 1 = unitStep j from ⟨1, by decide, rfl⟩,
        show ∃ j : Fin 4, j ≠ 0 ∧ unitStep 2 = unitStep j from ⟨2, by decide, rfl⟩,
        show ∃ j : Fin 4, j ≠ 0 ∧ unitStep 3 = unitStep j from ⟨3, by decide, rfl⟩]
      norm_num
    · simp [hns 3]
    · simp [hns 2, (hd_all 2 3 (by decide)).1, (hd_all 2 3 (by decide)).2.1,
        (hd_all 2 3 (by decide)).2.2, (hd_all 3 2 (by decide)).2.2.symm]
    · simp [hns 2, (hd_all 2 3 (by decide)).1, (hd_all 2 3 (by decide)).2.2]
    · simp [(hd_all 1 2 (by decide)).2.1, (hd_all 1 3 (by decide)).2.1,
        (hd_all 2 1 (by decide)).2.2.symm, (hd_all 3 1 (by decide)).2.2.symm]
    · simp [hns 1, (hd_all 1 2 (by decide)).1, (hd_all 1 3 (by decide)).1,
        (hd_all 1 2 (by decide)).2.2, (hd_all 1 3 (by decide)).2.2]
    · simp [(hd_all 0 1 (by decide)).2.1, (hd_all 0 2 (by decide)).2.1, (hd_all 0 3 (by decide)).2.1,
        (hd_all 1 0 (by decide)).2.2.symm, (hd_all 2 0 (by decide)).2.2.symm,
        (hd_all 3 0 (by decide)).2.2.symm]
    · simp [hns 0, (hd_all 0 1 (by decide)).1, (hd_all 0 2 (by decide)).1, (hd_all 0 3 (by decide)).1,
        (hd_all 0 1 (by decide)).2.2, (hd_all 0 2 (by decide)).2.2, (hd_all 0 3 (by decide)).2.2]
  linarith

/-- **O'Neill Quotient No-Go Theorem for `SU(2)`**:
    On every `SymmetricBox` (in particular every box with `2 ≤ Λ.Ls`, `2 ≤ Λ.Lt`) and every
    `β > 126 / 67`, the explicit local 100% gauge-invariant `IsBoxC3` observable
    `localSixPlaqObs` evaluated at `defectConfig Λ` satisfies `wilsonGamma2 β Λ F U < 0`. -/
theorem wilsonGamma2_localSixPlaq_neg (Λ : SymmetricBox) (β : ℝ) (hβ : (126 : ℝ) / 67 < β) :
    wilsonGamma2 β Λ (localSixPlaqObs Λ) (defectConfig Λ) < 0 := by
  have hβpos : 0 < β := lt_trans (by norm_num) hβ
  have hS3 : ContDiff ℝ 3 (wilsonActionAmb (N := 2) β Λ) := contDiff_wilsonActionAmb β Λ 3
  have hF3 : ContDiff ℝ 3 (localSixPlaqAmb Λ) := contDiff_localSixPlaqAmb Λ 3
  rw [wilsonGamma2_eq_amb β hF3 (localSixPlaqObs_eq_amb Λ) (defectConfig Λ),
    gamma2DriftAmb_eq_add_hessian hS3 hF3 (boxMatrixVal (defectConfig Λ)),
    boxGamma2Amb_localSixPlaq_defectConfig Λ]
  let c : Λ.boxLinks → GellMannIndex 2 → ℝ := fun l a =>
    boxLeftDerivAmb l a (localSixPlaqAmb Λ) (boxMatrixVal (defectConfig Λ))
  have hbilin := wilsonActionHessian_eq_amb_bilinear β Λ (defectConfig Λ) c
  rw [← hbilin]
  -- Simplify `X l = ∑ a, c l a • gellMann 2 a = (defectGradInt l.1 * √3 / 4) • gellMann 2 su2GmH`
  have hXeq : (fun l : Λ.boxLinks => ∑ a : GellMannIndex 2, c l a • gellMann 2 a) =
      fun l : Λ.boxLinks => ((defectGradInt l.1 : ℝ) * (Real.sqrt 3 / 4)) • gellMann 2 su2GmH := by
    funext l
    have hc : ∀ a : GellMannIndex 2, c l a =
        if a = su2GmH then ((defectGradInt l.1 : ℝ) * (Real.sqrt 3 / 4)) else 0 :=
      boxLeftDerivAmb_localSixPlaq_defectConfig Λ l
    simp_rw [hc]
    rw [Finset.sum_eq_single su2GmH]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ su2GmH) h
  rw [hXeq]
  -- `gellMann 2 su2GmH` is diagonal, so it commutes with `defectMat` and `1`
  have hcomm : ∀ l : Link,
      (extendBoxConfig (defectConfig Λ) l).1 * gellMann 2 su2GmH *
        ((extendBoxConfig (defectConfig Λ) l)⁻¹).1 = gellMann 2 su2GmH := by
    intro l
    unfold extendBoxConfig
    split_ifs with hl
    · unfold defectConfig
      split_ifs with h0
      · ext i j
        have hinv : (defectSUN⁻¹).1 = star defectMat := rfl
        rw [hinv]
        fin_cases i <;> fin_cases j <;>
          simp [defectSUN, defectMat, gellMann2_gmH_apply, Matrix.mul_apply, Matrix.star_apply,
            Fin.sum_univ_two]
        · linear_combination Complex.I * (1 / 2) * omega120_mul_star
        · linear_combination Complex.I * (1 / 2) * star_omega120_mul
      · simp
    · simp
  rw [wilsonActionHessian_scalar_commuting β Λ (defectConfig Λ) (gellMann 2 su2GmH)
    (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) hcomm]
  -- Compute `-(1/2) Re Tr((su2GmH)^2 * U_p)` on touching (`-1/8`) vs flat (`+1/4`) plaquettes
  have htr_gmH_sq : gellMann 2 su2GmH * gellMann 2 su2GmH = -(1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gellMann2_gmH_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq] <;> norm_num
  have htr_one : -((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH * (1 : Matrix (Fin 2) (Fin 2) ℂ))).re =
      1 / 4 := by
    rw [htr_gmH_sq, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have htr_def : -((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH * defectMat)).re =
      -(1 / 8 : ℝ) := by
    rw [htr_gmH_sq, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have htd : Matrix.trace defectMat = -1 := by
      simp only [Matrix.trace, Matrix.diag, defectMat, Fin.sum_univ_two, Matrix.diagonal_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      apply Complex.ext <;> simp [omega120] <;> norm_num
    rw [htd]; norm_num
  have htr_sdef : -((1 : ℝ) / 2) * (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH * star defectMat)).re =
      -(1 / 8 : ℝ) := by
    rw [htr_gmH_sq, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have htd : Matrix.trace (star defectMat) = -1 := by
      simp only [Matrix.trace, Matrix.diag, defectMat, Matrix.star_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      apply Complex.ext <;> simp [omega120] <;> norm_num
    rw [htd]; norm_num
  -- Split `Λ.boxPlaquettes` into `touchingPlaquettes Λ originLink` vs flat plaquettes
  have hsplit : ∑ p ∈ Λ.boxPlaquettes,
        (plaqDiff (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) p) ^ 2 *
          (-((1 : ℝ) / (2 : ℝ)) *
            (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH *
              (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) p).1)).re) =
      (∑ p ∈ touchingPlaquettes Λ originLink,
        (plaqDiff (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) p) ^ 2 *
          (-((1 : ℝ) / (2 : ℝ)) *
            (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH *
              (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) p).1)).re)) +
      (∑ p ∈ Λ.boxPlaquettes.filter (fun p => ¬ plaquetteTouchesLink p originLink),
        (plaqDiff (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) p) ^ 2 *
          (-((1 : ℝ) / (2 : ℝ)) *
            (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH *
              (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) p).1)).re)) :=
    (Finset.sum_filter_add_sum_filter_not Λ.boxPlaquettes
      (fun p => plaquetteTouchesLink p originLink) _).symm
  simp only [Nat.cast_ofNat]
  rw [hsplit]
  have hscale_diff : ∀ p : Plaquette,
      (plaqDiff (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) p) ^ 2 =
      (3 / 16 : ℝ) * (plaqDiff (fun l => (defectGradInt l : ℝ)) p) ^ 2 := by
    intro p
    unfold plaqDiff
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : ((defectGradInt ⟨p.site, p.dir1⟩ : ℝ) * (Real.sqrt 3 / 4) +
        (defectGradInt ⟨shiftSite p.site p.dir1, p.dir2⟩ : ℝ) * (Real.sqrt 3 / 4) -
        (defectGradInt ⟨shiftSite p.site p.dir2, p.dir1⟩ : ℝ) * (Real.sqrt 3 / 4) -
        (defectGradInt ⟨p.site, p.dir2⟩ : ℝ) * (Real.sqrt 3 / 4)) ^ 2 =
      ((Real.sqrt 3) ^ 2 / 16) *
        ((defectGradInt ⟨p.site, p.dir1⟩ : ℝ) +
          (defectGradInt ⟨shiftSite p.site p.dir1, p.dir2⟩ : ℝ) -
          (defectGradInt ⟨shiftSite p.site p.dir2, p.dir1⟩ : ℝ) -
          (defectGradInt ⟨p.site, p.dir2⟩ : ℝ)) ^ 2 := by ring
    rw [h1, hsq3]
  have hext_def : ∀ l : Link,
      extendBoxConfig (defectConfig Λ) l = if l = originLink then defectSUN else 1 := by
    intro l
    unfold extendBoxConfig
    by_cases hl : l ∈ Λ.boxLinks
    · simp only [hl, ↓reduceDIte]; rfl
    · have hne : l ≠ originLink := fun h => hl (h ▸ originLink_mem_boxLinks Λ)
      simp [hl, hne]
  -- Evaluate the touching-plaquette sum: exact `-729 / 64`
  have htouch :
      (∑ p ∈ touchingPlaquettes Λ originLink,
        (plaqDiff (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) p) ^ 2 *
          (-((1 : ℝ) / (2 : ℝ)) *
            (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH *
              (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) p).1)).re)) =
      -(729 / 64 : ℝ) := by
    have hper : ∀ p ∈ touchingPlaquettes Λ originLink,
        (plaqDiff (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) p) ^ 2 *
          (-((1 : ℝ) / (2 : ℝ)) *
            (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH *
              (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) p).1)).re) =
        -(243 / 128 : ℝ) := by
      intro p hp
      have hpb : p ∈ Λ.boxPlaquettes := (Finset.mem_filter.mp hp).1
      have ⟨h12, h13, h14, h23, h24, h34⟩ := plaquette_links_distinct p
      have hlt := dir1_lt_dir2_of_mem_boxPlaquettes hpb
      rw [hscale_diff p, plaqDiff_defectGradInt_eq p hlt]
      obtain ⟨ν, rfl | rfl⟩ := touchingPlaquettes_originLink_cases hp
      · have e1 : (⟨(touchPlaqPos ν).site, (touchPlaqPos ν).dir1⟩ : Link) = originLink := rfl
        have e2 : (⟨shiftSite (touchPlaqPos ν).site (touchPlaqPos ν).dir1, (touchPlaqPos ν).dir2⟩ : Link) ≠ originLink := by
          rw [← e1]; exact h12.symm
        have e3 : (⟨shiftSite (touchPlaqPos ν).site (touchPlaqPos ν).dir2, (touchPlaqPos ν).dir1⟩ : Link) ≠ originLink := by
          rw [← e1]; exact h13.symm
        have e4 : (⟨(touchPlaqPos ν).site, (touchPlaqPos ν).dir2⟩ : Link) ≠ originLink := by
          rw [← e1]; exact h14.symm
        have hhol : (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) (touchPlaqPos ν)).1 = defectMat := by
          unfold plaquetteHolonomy
          rw [hext_def, hext_def, hext_def, hext_def, if_pos e1, if_neg e2, if_neg e3, if_neg e4,
            inv_one, mul_one, mul_one, mul_one]; rfl
        have hsh : shiftSite (touchPlaqPos ν).site (touchPlaqPos ν).dir2 = unitStep ν.1 := by
          funext ρ; simp [touchPlaqPos, shiftSite]
        have ha : defectTemporalPot (touchPlaqPos ν).site = 8 := by
          unfold defectTemporalPot touchPlaqPos; simp
        have hb : defectTemporalPot (unitStep ν.1) = -1 := by
          have hne : unitStep ν.1 ≠ fun _ => 0 := by
            intro h; have := congrFun h ν.1; simp [unitStep] at this
          unfold defectTemporalPot
          simp only [hne, ↓reduceIte]
          have hex : ∃ μ : Fin 4, μ ≠ 0 ∧ (unitStep ν.1 = unitStep μ ∨ unitStep ν.1 = fun ρ => -unitStep μ ρ) :=
            ⟨ν.1, ν.2, Or.inl rfl⟩
          simp [hex]
        rw [hhol, htr_def, hsh, ha, hb]
        simp only [touchPlaqPos, ↓reduceIte]
        norm_num
      · have e3 : (⟨shiftSite (touchPlaqNeg ν).site (touchPlaqNeg ν).dir2, (touchPlaqNeg ν).dir1⟩ : Link) = originLink :=
          touchPlaqNeg_link3_eq_origin ν
        have e1 : (⟨(touchPlaqNeg ν).site, (touchPlaqNeg ν).dir1⟩ : Link) ≠ originLink := by
          rw [← e3]; exact h13
        have e2 : (⟨shiftSite (touchPlaqNeg ν).site (touchPlaqNeg ν).dir1, (touchPlaqNeg ν).dir2⟩ : Link) ≠ originLink := by
          rw [← e3]; exact h23
        have e4 : (⟨(touchPlaqNeg ν).site, (touchPlaqNeg ν).dir2⟩ : Link) ≠ originLink := by
          rw [← e3]; exact h34.symm
        have hhol : (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) (touchPlaqNeg ν)).1 = star defectMat := by
          unfold plaquetteHolonomy
          rw [hext_def, hext_def, hext_def, hext_def]
          simp only [e1, e2, e3, e4, ↓reduceIte, inv_one, one_mul, mul_one]; rfl
        have hsh : shiftSite (touchPlaqNeg ν).site (touchPlaqNeg ν).dir2 = fun _ => 0 := by
          funext ρ; simp [touchPlaqNeg, shiftSite]
        have ha : defectTemporalPot (touchPlaqNeg ν).site = -1 := by
          have hne : (fun ρ => -unitStep ν.1 ρ) ≠ fun _ => 0 := by
            intro h; have := congrFun h ν.1; simp [unitStep] at this
          unfold defectTemporalPot touchPlaqNeg
          simp only [hne, ↓reduceIte]
          have hex : ∃ μ : Fin 4, μ ≠ 0 ∧ ((fun ρ => -unitStep ν.1 ρ) = unitStep μ ∨ (fun ρ => -unitStep ν.1 ρ) = fun ρ => -unitStep μ ρ) :=
            ⟨ν.1, ν.2, Or.inr rfl⟩
          simp [hex]
        have hb : defectTemporalPot (fun _ => 0) = 8 := by
          unfold defectTemporalPot; simp
        rw [hhol, htr_sdef, hsh, ha, hb]
        simp only [touchPlaqNeg, ↓reduceIte]
        norm_num
    rw [Finset.sum_congr rfl hper, Finset.sum_const, card_touchingPlaquettes_originLink Λ, nsmul_eq_mul]
    norm_num
  -- Bound the flat-plaquette sum: `≤ (3 / 64) * 42 = 126 / 64`
  have hflat :
      (∑ p ∈ Λ.boxPlaquettes.filter (fun p => ¬ plaquetteTouchesLink p originLink),
        (plaqDiff (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) p) ^ 2 *
          (-((1 : ℝ) / (2 : ℝ)) *
            (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH *
              (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) p).1)).re)) ≤
      126 / 64 := by
    have hper : ∀ p ∈ Λ.boxPlaquettes.filter (fun p => ¬ plaquetteTouchesLink p originLink),
        (plaqDiff (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) p) ^ 2 *
          (-((1 : ℝ) / (2 : ℝ)) *
            (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH *
              (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) p).1)).re) =
        (3 / 64 : ℝ) * (plaqDiff (fun l => (defectGradInt l : ℝ)) p) ^ 2 := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hnt := hp.2
      unfold plaquetteTouchesLink at hnt; push Not at hnt
      rcases hnt with ⟨h1, h2, h3, h4⟩
      have hhol : (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) p).1 = 1 := by
        unfold plaquetteHolonomy
        rw [hext_def, hext_def, hext_def, hext_def,
          if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg (Ne.symm h3), if_neg (Ne.symm h4),
          inv_one, mul_one, mul_one, mul_one, OneMemClass.coe_one]
      rw [hscale_diff p, hhol, htr_one]
      ring
    rw [Finset.sum_congr rfl hper, ← Finset.mul_sum]
    have h42 := sum_flat_plaqDiff_sq_le_42 Λ
    linarith
  have htotal_le : -(729 / 64 : ℝ) +
      (∑ p ∈ Λ.boxPlaquettes.filter (fun p => ¬ plaquetteTouchesLink p originLink),
        (plaqDiff (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) p) ^ 2 *
          (-((1 : ℝ) / (2 : ℝ)) *
            (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH *
              (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) p).1)).re)) ≤
      -(603 / 64 : ℝ) := by linarith
  rw [htouch]
  have hmul_le : β * (-(729 / 64 : ℝ) +
      (∑ p ∈ Λ.boxPlaquettes.filter (fun p => ¬ plaquetteTouchesLink p originLink),
        (plaqDiff (fun l => (defectGradInt l : ℝ) * (Real.sqrt 3 / 4)) p) ^ 2 *
          (-((1 : ℝ) / (2 : ℝ)) *
            (Matrix.trace (gellMann 2 su2GmH * gellMann 2 su2GmH *
              (plaquetteHolonomy (extendBoxConfig (defectConfig Λ)) p).1)).re))) ≤
      β * (-(603 / 64 : ℝ)) :=
    mul_le_mul_of_nonneg_left htotal_le hβpos.le
  linarith

/-! ## 6. Canonical Wave 8 Target Statement (`YM-W820`) & Master Proof -/

/-- **Gap YM-W820 (`UniversalSingleScalePiFluxCeiling`)**:
    Universal hard single-scale Bakry–Émery ceiling at `β = N² / 32` surviving complete
    maximal-tree axial gauge and O'Neill quotienting across `SymmetricBox` and `V3.PerTorusV3`:
    1. On every `SymmetricBox` (`N ≥ 2`), `piFluxConfig` lies in complete maximal-tree axial gauge,
       and the purely spatial checkerboard mode `X_cb` vanishing on all of `boxAxialSpanningTree Λ`
       and all temporal links achieves exact Hessian `-(β/(2N)) (16 - 3/Lt - 12/(2Ls + 1)) ∑ g₁`,
       breaking `Ric + Hess < 0` already on `Box(1, 1)` for all `β > N² / 18`, and breaking for
       every `β > N² / 32` on sufficiently large boxes.
    2. On every anisotropic even periodic torus `V3.PerTorusV3 Λ`, the periodic `π`-flux background
       and spatial checkerboard mode lie simultaneously in temporal axial gauge (`U_{x,0} = 1`,
       `X_{x,0} = 0`) and exact horizontal Coulomb/Landau gauge (`perCovDiv U X x = 0`), attaining
       exact Wilson Hessian eigenvalue `-8 β / N` and breaking `Ric + Hess < 0` for every
       `β > N² / 32`.
    3. Genuine `ℤ_N` center-vortex witness (`CenterVortices.centerElement N _ (N / 2)`) in complete
       maximal-tree axial gauge attains exact factor `cos(2π ⌊N/2⌋ / N)` (`-1` for even `N`,
       `-cos(π/N)` for odd `N`).
    4. Explicit local 100% gauge-invariant `SU(2)` `IsBoxC3` observable `F_loc` violates
       `wilsonGamma2 β Λ F_loc U < 0` for all `β > 126 / 67` on every `SymmetricBox` with
       `2 ≤ Λ.Ls`, `2 ≤ Λ.Lt` (even with the full O'Neill horizontal-vertical Hessian boost). -/
def Stmt_UniversalSingleScalePiFluxCeilingN2Div32 : Prop :=
  -- (1) Complete maximal-tree axial gauge persistence on `SymmetricBox`, `Box(1, 1)` failure
  --     at `β > N² / 18`, and asymptotic maximal-tree breakdown for every `β > N² / 32`.
  (∀ (N : ℕ) (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ),
    (∀ l : Λ.boxLinks, l.1 ∈ boxAxialSpanningTree Λ →
      piFluxConfig hN Λ l = 1) ∧
    ∃ (X_cb : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ),
      (∀ l, LoopEquations.IsInsuN (X_cb l)) ∧
      (∀ l : Λ.boxLinks, l.1 ∈ boxAxialSpanningTree Λ → X_cb l = 0) ∧
      (∀ l : Λ.boxLinks, l.1.dir = 0 → X_cb l = 0) ∧
      (∑ l : Λ.boxLinks, g1NormSq (X_cb l)) =
        4 * (Λ.Lt : ℝ) * (Λ.Ls : ℝ) * (2 * (Λ.Ls : ℝ) + 1) ^ 2 ∧
      wilsonActionHessian β Λ (piFluxConfig hN Λ) X_cb =
        -(β / (2 * (N : ℝ))) *
          (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1)) *
          (∑ l : Λ.boxLinks, g1NormSq (X_cb l)) ∧
      ((N : ℝ) ^ 2 / 18 < β →
        ((N : ℝ) / 4) * (∑ l : Λ.boxLinks, g1NormSq (X_cb l)) +
          wilsonActionHessian β Λ (piFluxConfig hN Λ) X_cb < 0)) ∧
  (∀ (N : ℕ) (hN : 2 ≤ N) (β : ℝ), (N : ℝ) ^ 2 / 32 < β →
    ∃ (Λ : SymmetricBox) (X_cb : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ),
      (∀ l, LoopEquations.IsInsuN (X_cb l)) ∧
      (∀ l : Λ.boxLinks, l.1 ∈ boxAxialSpanningTree Λ →
        piFluxConfig hN Λ l = 1 ∧ X_cb l = 0) ∧
      ((N : ℝ) / 4) * (∑ l : Λ.boxLinks, g1NormSq (X_cb l)) +
        wilsonActionHessian β Λ (piFluxConfig hN Λ) X_cb < 0) ∧
  -- (2) Exact zero-boundary-loss `-8 β / N` (`β > N² / 32`) on every even periodic torus
  --     `V3.PerTorusV3 Λ`, simultaneously in temporal-axial and horizontal Coulomb/Landau gauge.
  (∀ (N : ℕ) (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ),
    ∃ (U_per : V3.PerConfigV3 N Λ) (X_per : V3.PerLinkV3 Λ → Matrix (Fin N) (Fin N) ℂ),
      (∀ x, U_per (x, 0) = 1) ∧
      (∀ l, LoopEquations.IsInsuN (X_per l)) ∧
      (∀ x, X_per (x, 0) = 0) ∧
      (∀ x, perCovDiv U_per X_per x = 0) ∧
      0 < (∑ l : V3.PerLinkV3 Λ, g1NormSq (X_per l)) ∧
      perWilsonActionHessian β Λ U_per X_per =
        -(8 * β / (N : ℝ)) * (∑ l : V3.PerLinkV3 Λ, g1NormSq (X_per l)) ∧
      ((N : ℝ) ^ 2 / 32 < β →
        ((N : ℝ) / 4) * (∑ l : V3.PerLinkV3 Λ, g1NormSq (X_per l)) +
          perWilsonActionHessian β Λ U_per X_per < 0)) ∧
  -- (3) Genuine `ℤ_N` center-vortex witness in complete maximal-tree axial gauge.
  (∀ (N : ℕ) (hN : 2 ≤ N) (Λ : SymmetricBox) (β : ℝ),
    ∃ (U_cv : FiniteBoxConfig N Λ) (X_cb : Λ.boxLinks → Matrix (Fin N) (Fin N) ℂ),
      (∀ l : Λ.boxLinks, l.1 ∈ boxAxialSpanningTree Λ → U_cv l = 1 ∧ X_cb l = 0) ∧
      (∀ l, LoopEquations.IsInsuN (X_cb l)) ∧
      wilsonActionHessian β Λ U_cv X_cb =
        (Real.cos (2 * Real.pi * ((N / 2 : ℕ) : ℝ) / (N : ℝ)) * β / (2 * (N : ℝ))) *
          (16 - 3 / (Λ.Lt : ℝ) - 12 / (2 * (Λ.Ls : ℝ) + 1)) *
          (∑ l : Λ.boxLinks, g1NormSq (X_cb l))) ∧
  -- (4) Explicit local 100% gauge-invariant `SU(2)` `IsBoxC3` observable beating O'Neill quotienting
  --     for every `β > 126 / 67` on every `SymmetricBox` with `2 ≤ Λ.Ls`, `2 ≤ Λ.Lt`.
  (∀ (Λ : SymmetricBox), 2 ≤ Λ.Ls → 2 ≤ Λ.Lt → ∀ (β : ℝ), (126 : ℝ) / 67 < β →
    ∃ (F : FiniteBoxConfig 2 Λ → ℝ) (U : FiniteBoxConfig 2 Λ),
      IsBoxC3 2 Λ F ∧
      (∀ g : GaugeTransform 2, ∀ V, F (SUNHaar.finiteGaugeAct g V) = F V) ∧
      wilsonGamma2 β Λ F U < 0)

theorem universal_single_scale_pi_flux_ceiling :
    Stmt_UniversalSingleScalePiFluxCeilingN2Div32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hN Λ β
    refine ⟨fun l hl => piFluxConfig_eq_one_on_tree hN Λ l hl, cbTangent hN Λ,
      cbTangent_isInsuN hN Λ,
      fun l hl => cbTangent_eq_zero_on_tree hN Λ l hl,
      fun l h0 => cbTangent_eq_zero_temporal hN Λ l h0,
      sum_g1NormSq_cbTangent hN Λ,
      wilsonActionHessian_piFlux_cbTangent hN Λ β,
      fun hβ => piFlux_cbTangent_breaks_above_N2_div_18 hN Λ β hβ⟩
  · intro N hN β hβ
    obtain ⟨Λ, hneg⟩ := piFlux_cbTangent_breaks_above_N2_div_32_largeBox hN β hβ
    exact ⟨Λ, cbTangent hN Λ, cbTangent_isInsuN hN Λ,
      fun l hl => ⟨piFluxConfig_eq_one_on_tree hN Λ l hl, cbTangent_eq_zero_on_tree hN Λ l hl⟩,
      hneg⟩
  · intro N hN Λ β
    exact ⟨perPiFluxConfig hN Λ, perCbTangent hN Λ,
      perPiFluxConfig_temporal_eq_one hN Λ,
      perCbTangent_isInsuN hN Λ,
      perCbTangent_temporal_eq_zero hN Λ,
      perCovDiv_perPiFlux_perCbTangent hN Λ,
      sum_g1NormSq_perCbTangent_pos hN Λ,
      perWilsonActionHessian_perPiFlux_perCbTangent hN Λ β,
      fun hβ => perPiFlux_breaks_above_N2_div_32 hN Λ β hβ⟩
  · intro N hN Λ β
    exact ⟨centerVortexConfig hN Λ, cbTangent hN Λ,
      fun l hl => ⟨centerVortexConfig_eq_one_on_tree hN Λ l hl,
        cbTangent_eq_zero_on_tree hN Λ l hl⟩,
      cbTangent_isInsuN hN Λ,
      wilsonActionHessian_centerVortex_cbTangent hN Λ β⟩
  · intro Λ _ _ β hβ
    exact ⟨localSixPlaqObs Λ, defectConfig Λ,
      localSixPlaqObs_isBoxC3 Λ,
      localSixPlaqObs_gaugeInv Λ,
      wilsonGamma2_localSixPlaq_neg Λ β hβ⟩

end YangMillsMassGap.Research.UniversalSingleScalePiFluxCeiling
