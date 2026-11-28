import YangMillsMassGap.Defs
import YangMillsMassGap.Research.BalabanSmallField
import YangMillsMassGap.Research.LatticeSchwingerDyson
import YangMillsMassGap.Research.LoopEquations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Sqrt

/-!
# Balaban Block-Spin Gauge Averaging & Small-Field BCH Plaquette Curvature Expansion (`YM-RG05`, `YM-RG06`)

This module develops two quantitative core ingredients of Balaban's weak-coupling renormalization
group for 4D `SU(N)` Wilson lattice gauge theory:

1. **Exact Balaban `L`-Step Block-Spin Coarse-Graining & Semigroup Iteration (`YM-RG05`)**:
   - Site scaling `scaleSite L x = L • x`, block-spin parallel-transport link averaging
     `blockSpinConfig L U`, and coarse gauge transformation `blockSpinGauge L g`.
   - Exact gauge covariance `blockSpinConfig L (gaugeAct g U) = gaugeAct (blockSpinGauge L g) (blockSpinConfig L U)`
     and explicit `L = 2` two-link parallel-transport formula.
   - Exact coarse-to-fine plaquette / `L × L` rectangular Wilson loop identity.
   - Exact semigroup composition `blockSpinConfig L₁ (blockSpinConfig L₂ U) = blockSpinConfig (L₁ * L₂) U`
     and identity `blockSpinConfig 1 U = U`.
   - Preservation of complete temporal axial gauge (`U_{x,0} = 1`) under block-spin coarse-graining.

2. **Quantitative Small-Field Baker–Campbell–Hausdorff Plaquette Curvature Expansion (`YM-RG06`)**:
   - Frobenius norm `frobNorm X = √(frobNormSq X)` submultiplicativity, triangle inequality,
     adjoint isometry, power submultiplicativity, and trace bounds.
   - Quantitative matrix exponential Taylor remainder bounds in Frobenius norm for `‖X‖_F ≤ 1`.
   - Quantitative 1st-order and 2nd-order Baker–Campbell–Hausdorff remainder bounds displaying the
     explicit non-abelian Yang–Mills Lie commutator `(1/2)[X, Y]`.
   - Exact small-field `SU(N)` plaquette linearization (`O(δ²)`) and `N`-independent quadratic
     Wilson action density approximation (`O(δ³)`) around the linearized curvature
     `F_lin = X₁ + X₂ - X₃ - X₄`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap Filter Topology

namespace YangMillsMassGap.Research.BalabanBlockSpin

/-! ## Part 1: Exact Balaban Block-Spin Coarse-Graining & Semigroup Iteration (`YM-RG05`) -/

/-- Scale a 4D lattice site `x ∈ ℤ⁴` by block factor `L : ℕ`. -/
def scaleSite (L : ℕ) (x : Site) : Site :=
  fun ν => (L : ℤ) * x ν

/-- Shift a 4D lattice site `x` by `k : ℕ` steps in direction `μ`. -/
def shiftSiteN (x : Site) (μ : Fin 4) (k : ℕ) : Site :=
  fun ν => x ν + (k : ℤ) * unitStep μ ν

/-- Balaban `L`-step block-spin parallel-transport link operator mapping a fine gauge
    configuration `U` to a coarse gauge configuration on the `L ℤ⁴` sublattice. -/
def blockSpinConfig {N : ℕ} (L : ℕ) (U : GaugeConfig N) : GaugeConfig N :=
  fun l => walkPositive U (scaleSite L l.site) l.dir L

/-- Restriction of a fine gauge transformation `g` to the coarse `L ℤ⁴` sublattice. -/
def blockSpinGauge {N : ℕ} (L : ℕ) (g : GaugeTransform N) : GaugeTransform N :=
  fun y => g (scaleSite L y)

lemma shiftSiteN_zero (x : Site) (μ : Fin 4) : shiftSiteN x μ 0 = x := by
  funext ν
  simp [shiftSiteN]

lemma shiftSiteN_one (x : Site) (μ : Fin 4) : shiftSiteN x μ 1 = shiftSite x μ := by
  funext ν
  simp [shiftSiteN, shiftSite]

lemma shiftSite_shiftSiteN (x : Site) (μ : Fin 4) (k : ℕ) :
    shiftSite (shiftSiteN x μ k) μ = shiftSiteN x μ (k + 1) := by
  funext ν
  simp only [shiftSite, shiftSiteN, Nat.cast_add, Nat.cast_one]
  ring

lemma shiftSiteN_add (x : Site) (μ : Fin 4) (a b : ℕ) :
    shiftSiteN (shiftSiteN x μ a) μ b = shiftSiteN x μ (a + b) := by
  funext ν
  simp only [shiftSiteN, Nat.cast_add]
  ring

lemma scaleSite_shiftSite (L : ℕ) (x : Site) (μ : Fin 4) :
    scaleSite L (shiftSite x μ) = shiftSiteN (scaleSite L x) μ L := by
  funext ν
  simp only [scaleSite, shiftSite, shiftSiteN]
  ring

lemma scaleSite_shiftSiteN (L : ℕ) (x : Site) (μ : Fin 4) (k : ℕ) :
    scaleSite L (shiftSiteN x μ k) = shiftSiteN (scaleSite L x) μ (k * L) := by
  funext ν
  simp only [scaleSite, shiftSiteN, Nat.cast_mul]
  ring

lemma scaleSite_scaleSite (L₁ L₂ : ℕ) (x : Site) :
    scaleSite L₂ (scaleSite L₁ x) = scaleSite (L₁ * L₂) x := by
  funext ν
  simp only [scaleSite, Nat.cast_mul]
  ring

lemma scaleSite_one (x : Site) : scaleSite 1 x = x := by
  funext ν
  simp [scaleSite]

/-- Exact gauge covariance of the `k`-step positive parallel transport `walkPositive`. -/
lemma walkPositive_gaugeAct {N : ℕ} (g : GaugeTransform N) (U : GaugeConfig N)
    (x : Site) (μ : Fin 4) :
    ∀ k : ℕ, walkPositive (gaugeAct g U) x μ k =
      g x * walkPositive U x μ k * (g (shiftSiteN x μ k))⁻¹
  | 0 => by
    simp [walkPositive, shiftSiteN_zero]
  | k + 1 => by
    simp only [walkPositive]
    rw [walkPositive_gaugeAct g U x μ k]
    unfold gaugeAct
    change (g x * walkPositive U x μ k * (g (shiftSiteN x μ k))⁻¹) *
        (g (shiftSiteN x μ k) * U ⟨shiftSiteN x μ k, μ⟩ *
          (g (shiftSite (shiftSiteN x μ k) μ))⁻¹) =
      g x * (walkPositive U x μ k * U ⟨shiftSiteN x μ k, μ⟩) *
        (g (shiftSiteN x μ (k + 1)))⁻¹
    rw [shiftSite_shiftSiteN]
    group

/-- **Part (a1)**: Exact gauge covariance of the Balaban `L`-step block-spin operator. -/
theorem blockSpinConfig_gaugeAct {N : ℕ} (L : ℕ) (g : GaugeTransform N) (U : GaugeConfig N) :
    blockSpinConfig L (gaugeAct g U) = gaugeAct (blockSpinGauge L g) (blockSpinConfig L U) := by
  funext l
  change walkPositive (gaugeAct g U) (scaleSite L l.site) l.dir L =
    g (scaleSite L l.site) * walkPositive U (scaleSite L l.site) l.dir L *
      (g (scaleSite L (shiftSite l.site l.dir)))⁻¹
  rw [walkPositive_gaugeAct, ← scaleSite_shiftSite]

/-- **Part (a2)**: Explicit `L = 2` two-link parallel-transport formula. -/
theorem blockSpinConfig_two {N : ℕ} (U : GaugeConfig N) (l : Link) :
    blockSpinConfig 2 U l =
      U ⟨scaleSite 2 l.site, l.dir⟩ * U ⟨shiftSite (scaleSite 2 l.site) l.dir, l.dir⟩ := by
  unfold blockSpinConfig
  simp only [walkPositive, one_mul]
  have h0 : (fun ν => scaleSite 2 l.site ν + ((0 : ℕ) : ℤ) * unitStep l.dir ν) =
      scaleSite 2 l.site := shiftSiteN_zero (scaleSite 2 l.site) l.dir
  have h1 : (fun ν => scaleSite 2 l.site ν + ((1 : ℕ) : ℤ) * unitStep l.dir ν) =
      shiftSite (scaleSite 2 l.site) l.dir := shiftSiteN_one (scaleSite 2 l.site) l.dir
  rw [h0, h1]

/-- **Part (b)**: Exact coarse-to-fine plaquette / `L × L` rectangular Wilson loop identity. -/
theorem trace_plaquetteHolonomy_blockSpinConfig {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (x : Site) (μ : Fin 4) (hne : μ ≠ 0) :
    Matrix.trace (plaquetteHolonomy (blockSpinConfig L U) ⟨x, μ, 0, hne⟩).1 =
      rectangularWilsonLoop U (scaleSite L x) μ L L := by
  unfold plaquetteHolonomy rectangularWilsonLoop blockSpinConfig
  dsimp only
  have hR : scaleSite L (shiftSite x μ) =
      fun ν => scaleSite L x ν + (L : ℤ) * unitStep μ ν := scaleSite_shiftSite L x μ
  have hT : scaleSite L (shiftSite x 0) =
      fun ν => scaleSite L x ν + (L : ℤ) * unitStep 0 ν := scaleSite_shiftSite L x 0
  rw [hR, hT]

/-- Splitting identity for `walkPositive` along consecutive segments of lengths `a` and `b`. -/
lemma walkPositive_add {N : ℕ} (U : GaugeConfig N) (x : Site) (μ : Fin 4) (a : ℕ) :
    ∀ b : ℕ, walkPositive U x μ (a + b) =
      walkPositive U x μ a * walkPositive U (shiftSiteN x μ a) μ b
  | 0 => by simp [walkPositive]
  | b + 1 => by
    rw [← Nat.add_assoc]
    simp only [walkPositive]
    rw [walkPositive_add U x μ a b, mul_assoc]
    have hsite : (fun ν => x ν + ((a + b : ℕ) : ℤ) * unitStep μ ν) =
        (fun ν => shiftSiteN x μ a ν + (b : ℤ) * unitStep μ ν) :=
      (shiftSiteN_add x μ a b).symm
    rw [hsite]

/-- `k`-step parallel transport on `blockSpinConfig L₂ U` equals `(k * L₂)`-step fine transport. -/
lemma walkPositive_blockSpinConfig {N : ℕ} (L₂ : ℕ) (U : GaugeConfig N)
    (y : Site) (μ : Fin 4) :
    ∀ k : ℕ, walkPositive (blockSpinConfig L₂ U) y μ k =
      walkPositive U (scaleSite L₂ y) μ (k * L₂)
  | 0 => by simp [walkPositive]
  | k + 1 => by
    simp only [walkPositive]
    rw [walkPositive_blockSpinConfig L₂ U y μ k]
    unfold blockSpinConfig
    change walkPositive U (scaleSite L₂ y) μ (k * L₂) *
        walkPositive U (scaleSite L₂ (shiftSiteN y μ k)) μ L₂ =
      walkPositive U (scaleSite L₂ y) μ ((k + 1) * L₂)
    rw [scaleSite_shiftSiteN, ← walkPositive_add, Nat.add_mul, Nat.one_mul]

/-- **Part (c1)**: Exact semigroup composition law for Balaban block-spin coarse-graining. -/
theorem blockSpinConfig_comp {N : ℕ} (L₁ L₂ : ℕ) (U : GaugeConfig N) :
    blockSpinConfig L₁ (blockSpinConfig L₂ U) = blockSpinConfig (L₁ * L₂) U := by
  funext l
  change walkPositive (blockSpinConfig L₂ U) (scaleSite L₁ l.site) l.dir L₁ =
    walkPositive U (scaleSite (L₁ * L₂) l.site) l.dir (L₁ * L₂)
  rw [walkPositive_blockSpinConfig, scaleSite_scaleSite]

/-- **Part (c2)**: Unit block-spin step is the identity on gauge configurations. -/
theorem blockSpinConfig_one {N : ℕ} (U : GaugeConfig N) :
    blockSpinConfig 1 U = U := by
  funext l
  cases l with
  | mk x μ =>
    unfold blockSpinConfig
    simp only [walkPositive, one_mul, scaleSite_one]
    have h0 : (fun ν => x ν + ((0 : ℕ) : ℤ) * unitStep μ ν) = x := shiftSiteN_zero x μ
    rw [h0]

lemma walkPositive_eq_one_of_links_eq_one {N : ℕ} (U : GaugeConfig N) (μ : Fin 4)
    (hU : ∀ x : Site, U ⟨x, μ⟩ = 1) (x : Site) :
    ∀ k : ℕ, walkPositive U x μ k = 1
  | 0 => rfl
  | k + 1 => by
    simp only [walkPositive, walkPositive_eq_one_of_links_eq_one U μ hU x k, hU, one_mul]

/-- **Part (d)**: Block-spin coarse-graining preserves complete temporal axial gauge. -/
theorem blockSpinConfig_preserves_temporal_axial_gauge {N : ℕ} (L : ℕ) (U : GaugeConfig N)
    (hax : ∀ x : Site, U ⟨x, 0⟩ = 1) :
    ∀ y : Site, blockSpinConfig L U ⟨y, 0⟩ = 1 := by
  intro y
  exact walkPositive_eq_one_of_links_eq_one U 0 hax (scaleSite L y) L

/-- **Gap YM-RG05 (Exact Balaban Block-Spin Gauge Covariance, Wilson Loop Identity,
    Semigroup Composition & Axial Gauge Preservation)**:
    For every `N, L : ℕ`, `g : GaugeTransform N`, and `U : GaugeConfig N`:
    (a) Exact gauge covariance of `blockSpinConfig L` and explicit `L = 2` two-link formula;
    (b) Exact identification of coarse plaquette holonomy trace with the fine `L × L` Wilson loop;
    (c) Exact semigroup composition `blockSpinConfig L₁ (blockSpinConfig L₂ U) = blockSpinConfig (L₁ * L₂) U`
        and identity `blockSpinConfig 1 U = U`;
    (d) Exact preservation of temporal axial gauge under `blockSpinConfig L`. -/
def Stmt_BalabanBlockSpinCovariance : Prop :=
  ∀ (N : ℕ) (L : ℕ) (g : GaugeTransform N) (U : GaugeConfig N),
    (blockSpinConfig L (gaugeAct g U) = gaugeAct (blockSpinGauge L g) (blockSpinConfig L U) ∧
      ∀ l : Link, blockSpinConfig 2 U l =
        U ⟨scaleSite 2 l.site, l.dir⟩ * U ⟨shiftSite (scaleSite 2 l.site) l.dir, l.dir⟩) ∧
    (∀ (x : Site) (μ : Fin 4) (hne : μ ≠ 0),
      Matrix.trace (plaquetteHolonomy (blockSpinConfig L U) ⟨x, μ, 0, hne⟩).1 =
        rectangularWilsonLoop U (scaleSite L x) μ L L) ∧
    ((∀ L₁ L₂ : ℕ, blockSpinConfig L₁ (blockSpinConfig L₂ U) = blockSpinConfig (L₁ * L₂) U) ∧
      blockSpinConfig 1 U = U) ∧
    ((∀ x : Site, U ⟨x, 0⟩ = 1) → ∀ y : Site, blockSpinConfig L U ⟨y, 0⟩ = 1)

theorem balaban_block_spin_covariance : Stmt_BalabanBlockSpinCovariance := by
  intro N L g U
  exact ⟨⟨blockSpinConfig_gaugeAct L g U, blockSpinConfig_two U⟩,
    fun x μ hne => trace_plaquetteHolonomy_blockSpinConfig L U x μ hne,
    ⟨fun L₁ L₂ => blockSpinConfig_comp L₁ L₂ U, blockSpinConfig_one U⟩,
    fun hax => blockSpinConfig_preserves_temporal_axial_gauge L U hax⟩

/-! ## Part 2: Quantitative Small-Field BCH Plaquette Curvature Expansion (`YM-RG06`) -/

/-- Hilbert–Schmidt / Frobenius norm `‖X‖_F = √(∑_{i,j} ‖X_{ij}‖²)` on `M_N(ℂ)`. -/
def frobNorm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Real.sqrt (BalabanSmallField.frobNormSq X)

lemma frobNorm_nonneg {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm X ^ 2 = BalabanSmallField.frobNormSq X :=
  Real.sq_sqrt (BalabanSmallField.frobNormSq_nonneg X)

lemma frobNorm_zero {N : ℕ} : frobNorm (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  simp [frobNorm, BalabanSmallField.frobNormSq]

lemma frobNorm_neg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (-A) = frobNorm A := by
  unfold frobNorm BalabanSmallField.frobNormSq
  simp

lemma frobNorm_smul {N : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  unfold frobNorm BalabanSmallField.frobNormSq
  have hsq : ∑ i : Fin N, ∑ j : Fin N, ‖(c • A) i j‖ ^ 2 =
      ‖c‖ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma entry_norm_le_frobNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖ ≤ frobNorm A := by
  have h1 : ‖A i j‖ ^ 2 ≤ BalabanSmallField.frobNormSq A := by
    unfold BalabanSmallField.frobNormSq
    have hrow : ‖A i j‖ ^ 2 ≤ ∑ j' : Fin N, ‖A i j'‖ ^ 2 :=
      Finset.single_le_sum (f := fun j' : Fin N => ‖A i j'‖ ^ 2)
        (fun j' _ => sq_nonneg ‖A i j'‖) (Finset.mem_univ j)
    have htot : (∑ j' : Fin N, ‖A i j'‖ ^ 2) ≤ ∑ i' : Fin N, ∑ j' : Fin N, ‖A i' j'‖ ^ 2 :=
      Finset.single_le_sum (f := fun i' : Fin N => ∑ j' : Fin N, ‖A i' j'‖ ^ 2)
        (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg ‖A i' j'‖) (Finset.mem_univ i)
    exact le_trans hrow htot
  have h2 : ‖A i j‖ ^ 2 ≤ frobNorm A ^ 2 := by rwa [frobNorm_sq]
  nlinarith [norm_nonneg (A i j), frobNorm_nonneg A]

/-- **Frobenius Triangle Inequality**: `‖A + B‖_F ≤ ‖A‖_F + ‖B‖_F`. -/
theorem frobNorm_add_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hcs_sq : (∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤
      (∑ p : Fin N × Fin N, ‖A p.1 p.2‖ ^ 2) * (∑ p : Fin N × Fin N, ‖B p.1 p.2‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin N × Fin N)))
      (f := fun p : Fin N × Fin N => ‖A p.1 p.2‖)
      (g := fun p : Fin N × Fin N => ‖B p.1 p.2‖)
  have hA : (∑ p : Fin N × Fin N, ‖A p.1 p.2‖ ^ 2) = BalabanSmallField.frobNormSq A := by
    unfold BalabanSmallField.frobNormSq
    exact Fintype.sum_prod_type (fun p : Fin N × Fin N => ‖A p.1 p.2‖ ^ 2)
  have hB : (∑ p : Fin N × Fin N, ‖B p.1 p.2‖ ^ 2) = BalabanSmallField.frobNormSq B := by
    unfold BalabanSmallField.frobNormSq
    exact Fintype.sum_prod_type (fun p : Fin N × Fin N => ‖B p.1 p.2‖ ^ 2)
  rw [hA, hB, ← frobNorm_sq A, ← frobNorm_sq B, ← mul_pow] at hcs_sq
  have hcs : ∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ ≤ frobNorm A * frobNorm B := by
    have hnn1 : 0 ≤ ∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ :=
      Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg (A p.1 p.2)) (norm_nonneg (B p.1 p.2))
    have hnn2 : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
    nlinarith
  have hsq : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq]
    have h1 : BalabanSmallField.frobNormSq (A + B) ≤
        ∑ i : Fin N, ∑ j : Fin N, (‖A i j‖ + ‖B i j‖) ^ 2 := by
      unfold BalabanSmallField.frobNormSq
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A i j) (B i j)) 2
    have h2 : ∑ i : Fin N, ∑ j : Fin N, (‖A i j‖ + ‖B i j‖) ^ 2 =
        BalabanSmallField.frobNormSq A +
        2 * (∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) +
        BalabanSmallField.frobNormSq B := by
      have hprod : ∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ =
          ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖ :=
        Fintype.sum_prod_type (fun p : Fin N × Fin N => ‖A p.1 p.2‖ * ‖B p.1 p.2‖)
      rw [hprod]
      unfold BalabanSmallField.frobNormSq
      have hexp : ∀ i : Fin N, ∑ j : Fin N, (‖A i j‖ + ‖B i j‖) ^ 2 =
          (∑ j : Fin N, ‖A i j‖ ^ 2) + 2 * (∑ j : Fin N, ‖A i j‖ * ‖B i j‖) +
          (∑ j : Fin N, ‖B i j‖ ^ 2) := by
        intro i
        simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
        have hmul : ∀ j : Fin N, 2 * ‖A i j‖ * ‖B i j‖ = 2 * (‖A i j‖ * ‖B i j‖) := fun _ => by ring
        simp only [hmul]
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← frobNorm_sq A, ← frobNorm_sq B] at h2
    linarith
  nlinarith [frobNorm_nonneg (A + B), frobNorm_nonneg A, frobNorm_nonneg B]

lemma frobNorm_sub_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg, ← frobNorm_neg B]
  exact frobNorm_add_le A (-B)

lemma frobNorm_add3_le {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (A + B + C) ≤ frobNorm A + frobNorm B + frobNorm C := by
  linarith [frobNorm_add_le (A + B) C, frobNorm_add_le A B]

lemma frobNorm_add6_le {N : ℕ} (A₁ A₂ A₃ A₄ A₅ A₆ : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (A₁ + A₂ + A₃ + A₄ + A₅ + A₆) ≤
      frobNorm A₁ + frobNorm A₂ + frobNorm A₃ + frobNorm A₄ + frobNorm A₅ + frobNorm A₆ := by
  linarith [frobNorm_add_le (A₁ + A₂ + A₃ + A₄ + A₅) A₆,
    frobNorm_add_le (A₁ + A₂ + A₃ + A₄) A₅,
    frobNorm_add_le (A₁ + A₂ + A₃) A₄,
    frobNorm_add_le (A₁ + A₂) A₃,
    frobNorm_add_le A₁ A₂]

lemma frobNorm_add8_le {N : ℕ} (A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (A₁ + A₂ + A₃ + A₄ + A₅ + A₆ + A₇ + A₈) ≤
      frobNorm A₁ + frobNorm A₂ + frobNorm A₃ + frobNorm A₄ +
      frobNorm A₅ + frobNorm A₆ + frobNorm A₇ + frobNorm A₈ := by
  linarith [frobNorm_add_le (A₁ + A₂ + A₃ + A₄ + A₅ + A₆ + A₇) A₈,
    frobNorm_add_le (A₁ + A₂ + A₃ + A₄ + A₅ + A₆) A₇,
    frobNorm_add6_le A₁ A₂ A₃ A₄ A₅ A₆]

lemma frobNorm_sum_le {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [frobNorm_add_le (f a) (∑ i ∈ s, f i)]

/-- **Frobenius Submultiplicativity**: `‖A B‖_F ≤ ‖A‖_F ‖B‖_F`. -/
theorem frobNorm_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : BalabanSmallField.frobNormSq (A * B) ≤
      BalabanSmallField.frobNormSq A * BalabanSmallField.frobNormSq B := by
    unfold BalabanSmallField.frobNormSq
    have hentry : ∀ i j : Fin N,
        ‖(A * B) i j‖ ^ 2 ≤
          (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) := by
      intro i j
      have htri : ‖(A * B) i j‖ ≤ ∑ k : Fin N, ‖A i k‖ * ‖B k j‖ := by
        rw [Matrix.mul_apply]
        calc ‖∑ k : Fin N, A i k * B k j‖
            ≤ ∑ k : Fin N, ‖A i k * B k j‖ := norm_sum_le _ _
          _ = ∑ k : Fin N, ‖A i k‖ * ‖B k j‖ := by simp
      calc ‖(A * B) i j‖ ^ 2
          ≤ (∑ k : Fin N, ‖A i k‖ * ‖B k j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin N)))
              (f := fun k : Fin N => ‖A i k‖) (g := fun k : Fin N => ‖B k j‖)
    calc ∑ i : Fin N, ∑ j : Fin N, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) *
            (∑ j : Fin N, ∑ k : Fin N, ‖B k j‖ ^ 2) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) *
            (∑ k : Fin N, ∑ j : Fin N, ‖B k j‖ ^ 2) := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k => ‖B k j‖ ^ 2)]
  rw [← frobNorm_sq (A * B), ← frobNorm_sq A, ← frobNorm_sq B, ← mul_pow] at hsq
  nlinarith [frobNorm_nonneg (A * B), mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

/-- **Frobenius Adjoint Isometry**: `‖A†‖_F = ‖A‖_F`. -/
theorem frobNorm_star {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNorm (star A) = frobNorm A := by
  unfold frobNorm BalabanSmallField.frobNormSq
  congr 1
  simp only [Matrix.star_apply, norm_star]
  exact Finset.sum_comm

/-- **Frobenius Power Submultiplicativity**: `‖A^k‖_F ≤ ‖A‖_F^k` for all `k ≥ 1`. -/
theorem frobNorm_pow_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ∀ k : ℕ, 1 ≤ k → frobNorm (A ^ k) ≤ frobNorm A ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ, pow_succ]
    calc frobNorm (A ^ (k + 1) * A)
        ≤ frobNorm (A ^ (k + 1)) * frobNorm A := frobNorm_mul_le _ _
      _ ≤ frobNorm A ^ (k + 1) * frobNorm A :=
          mul_le_mul_of_nonneg_right (frobNorm_pow_le A (k + 1) (Nat.succ_pos k)) (frobNorm_nonneg A)

/-- **Cauchy–Schwarz Trace Bound**: `‖Tr(A)‖ ≤ √N ‖A‖_F`. -/
theorem norm_trace_le_sqrt_mul_frobNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖Matrix.trace A‖ ≤ Real.sqrt (N : ℝ) * frobNorm A := by
  have h1 : ‖Matrix.trace A‖ ≤ ∑ i : Fin N, 1 * ‖A i i‖ := by
    rw [Matrix.trace]
    calc ‖∑ i : Fin N, A i i‖
        ≤ ∑ i : Fin N, ‖A i i‖ := norm_sum_le _ _
      _ = ∑ i : Fin N, 1 * ‖A i i‖ := by simp
  have hcs : (∑ i : Fin N, (1 : ℝ) * ‖A i i‖) ^ 2 ≤
      (∑ _i : Fin N, (1 : ℝ) ^ 2) * (∑ i : Fin N, ‖A i i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun _ : Fin N => (1 : ℝ)) (g := fun i : Fin N => ‖A i i‖)
  have hdiag : ∑ i : Fin N, ‖A i i‖ ^ 2 ≤ BalabanSmallField.frobNormSq A := by
    unfold BalabanSmallField.frobNormSq
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (f := fun j : Fin N => ‖A i j‖ ^ 2)
      (fun j _ => sq_nonneg ‖A i j‖) (Finset.mem_univ i)
  have hN : (∑ _i : Fin N, (1 : ℝ) ^ 2) = (N : ℝ) := by simp
  rw [hN] at hcs
  have hsq : ‖Matrix.trace A‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * frobNorm A) ^ 2 := by
    calc ‖Matrix.trace A‖ ^ 2
        ≤ (∑ i : Fin N, (1 : ℝ) * ‖A i i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (N : ℝ) * ∑ i : Fin N, ‖A i i‖ ^ 2 := hcs
      _ ≤ (N : ℝ) * BalabanSmallField.frobNormSq A :=
          mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg N)
      _ = Real.sqrt (N : ℝ) ^ 2 * frobNorm A ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg N), frobNorm_sq]
      _ = (Real.sqrt (N : ℝ) * frobNorm A) ^ 2 := by ring
  nlinarith [norm_nonneg (Matrix.trace A),
    mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (frobNorm_nonneg A)]

/-- **Hilbert–Schmidt Trace Product Bound**: `‖Tr(A B)‖ ≤ ‖A‖_F ‖B‖_F`. -/
theorem norm_trace_mul_le_frobNorm_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    ‖Matrix.trace (A * B)‖ ≤ frobNorm A * frobNorm B := by
  have h1 : ‖Matrix.trace (A * B)‖ ≤ ∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    calc ‖∑ i : Fin N, (A * B) i i‖
        ≤ ∑ i : Fin N, ‖(A * B) i i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ * ‖B k i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Matrix.mul_apply]
          calc ‖∑ k : Fin N, A i k * B k i‖
              ≤ ∑ k : Fin N, ‖A i k * B k i‖ := norm_sum_le _ _
            _ = ∑ k : Fin N, ‖A i k‖ * ‖B k i‖ := by simp
  have hcs : (∑ p : Fin N × Fin N, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 ≤
      (∑ p : Fin N × Fin N, ‖A p.1 p.2‖ ^ 2) * (∑ p : Fin N × Fin N, ‖B p.2 p.1‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin N × Fin N)))
      (f := fun p : Fin N × Fin N => ‖A p.1 p.2‖)
      (g := fun p : Fin N × Fin N => ‖B p.2 p.1‖)
  have hA : (∑ p : Fin N × Fin N, ‖A p.1 p.2‖ ^ 2) = frobNorm A ^ 2 := by
    rw [frobNorm_sq]
    unfold BalabanSmallField.frobNormSq
    exact Fintype.sum_prod_type (fun p : Fin N × Fin N => ‖A p.1 p.2‖ ^ 2)
  have hB : (∑ p : Fin N × Fin N, ‖B p.2 p.1‖ ^ 2) = frobNorm B ^ 2 := by
    rw [frobNorm_sq]
    unfold BalabanSmallField.frobNormSq
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hA, hB, ← mul_pow] at hcs
  have hsq : ‖Matrix.trace (A * B)‖ ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) hcs
  nlinarith [norm_nonneg (Matrix.trace (A * B)), mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

/-! ### Part 2B: Quantitative Matrix Exponential Taylor Remainder Bounds in Frobenius Norm -/

lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : α => (0 : ℝ)))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_frobNorm {N : ℕ} :
    Continuous (frobNorm (N := N)) := by
  unfold frobNorm BalabanSmallField.frobNormSq
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finset_sum_real Finset.univ _ fun i _ =>
    continuous_finset_sum_real Finset.univ _ fun j _ => ?_
  have hentry : Continuous (fun X : Matrix (Fin N) (Fin N) ℂ => X i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hentry.norm).pow 2

lemma summable_expSeries_matrix {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) := by
  refine (Pi.summable (f := fun n : ℕ => fun i j : Fin N =>
    ((((n.factorial : ℂ)⁻¹) • X ^ n) : Matrix (Fin N) (Fin N) ℂ) i j)).mpr fun i => ?_
  refine (Pi.summable (f := fun n : ℕ => fun j : Fin N =>
    ((((n.factorial : ℂ)⁻¹) • X ^ n) : Matrix (Fin N) (Fin N) ℂ) i j)).mpr fun j => ?_
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded (g := fun k : ℕ => frobNorm X ^ (k + 1) / ((k + 1).factorial : ℝ))
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (frobNorm X))) ?_
  intro k
  calc ‖((((k + 1).factorial : ℂ)⁻¹ • X ^ (k + 1)) : Matrix (Fin N) (Fin N) ℂ) i j‖
      ≤ frobNorm (((((k + 1).factorial : ℂ)⁻¹) • X ^ (k + 1)) : Matrix (Fin N) (Fin N) ℂ) :=
        entry_norm_le_frobNorm _ i j
    _ = ‖(((k + 1).factorial : ℂ)⁻¹)‖ * frobNorm (X ^ (k + 1)) := frobNorm_smul _ _
    _ ≤ ((k + 1).factorial : ℝ)⁻¹ * frobNorm X ^ (k + 1) := by
        have hnorm : ‖(((k + 1).factorial : ℂ)⁻¹)‖ = ((k + 1).factorial : ℝ)⁻¹ := by
          simp
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left (frobNorm_pow_le X (k + 1) (Nat.succ_pos k))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = frobNorm X ^ (k + 1) / ((k + 1).factorial : ℝ) := by rw [div_eq_inv_mul]

lemma tendsto_partialSum_exp {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, ((n.factorial : ℂ)⁻¹) • X ^ n)
      atTop (nhds (NormedSpace.exp X)) := by
  have hexp : NormedSpace.exp X = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • X ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) X
  rw [hexp]
  exact (summable_expSeries_matrix X).hasSum.tendsto_sum_nat

lemma factorial_add_two_ge (k : ℕ) : 2 * 2 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 3).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
    have h2 : 2 ≤ k + 3 := by omega
    calc 2 * 2 ^ (k + 1) = 2 * (2 * 2 ^ k) := by ring
      _ ≤ (k + 3) * (k + 2).factorial := Nat.mul_le_mul h2 ih
      _ = (k + 3).factorial := hstep.symm

lemma factorial_add_three_ge (k : ℕ) : 6 * 2 ^ k ≤ (k + 3).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 4).factorial = (k + 4) * (k + 3).factorial := Nat.factorial_succ (k + 3)
    have h2 : 2 ≤ k + 4 := by omega
    calc 6 * 2 ^ (k + 1) = 2 * (6 * 2 ^ k) := by ring
      _ ≤ (k + 4) * (k + 3).factorial := Nat.mul_le_mul h2 ih
      _ = (k + 4).factorial := hstep.symm

lemma geom_half_sum_le (m : ℕ) : ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have hrew : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m := by ring
  linarith

/-- Sharp 2nd-order matrix exponential Taylor remainder bound: for `‖X‖_F ≤ 1`,
    `‖exp(X) - 1 - X‖_F ≤ ‖X‖_F²`. -/
theorem frobNorm_exp_sub_one_sub_le_sq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : frobNorm X ≤ 1) :
    frobNorm (NormedSpace.exp X - 1 - X) ≤ frobNorm X ^ 2 := by
  set S : ℕ → Matrix (Fin N) (Fin N) ℂ :=
    fun M => ∑ n ∈ Finset.range M, ((n.factorial : ℂ)⁻¹) • X ^ n
  have htend : Tendsto (fun M => frobNorm (S M - 1 - X)) atTop
      (nhds (frobNorm (NormedSpace.exp X - 1 - X))) := by
    have hsub : Tendsto (fun M => S M - 1 - X) atTop (nhds (NormedSpace.exp X - 1 - X)) :=
      ((tendsto_partialSum_exp X).sub tendsto_const_nhds).sub tendsto_const_nhds
    exact continuous_frobNorm.continuousAt.tendsto.comp hsub
  refine le_of_tendsto htend (eventually_atTop.mpr ⟨2, fun M hM => ?_⟩)
  have hsplit : S M = (1 + X) + ∑ n ∈ Finset.Ico 2 M, ((n.factorial : ℂ)⁻¹) • X ^ n := by
    have hdecomp := Finset.sum_range_add_sum_Ico (f := fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) hM
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hdecomp
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      Nat.factorial_one, pow_one] at hdecomp
    exact hdecomp.symm
  have hdiff : S M - 1 - X = ∑ n ∈ Finset.Ico 2 M, ((n.factorial : ℂ)⁻¹) • X ^ n := by
    rw [hsplit]; abel
  rw [hdiff]
  have h1 : frobNorm (∑ n ∈ Finset.Ico 2 M, ((n.factorial : ℂ)⁻¹) • X ^ n) ≤
      ∑ n ∈ Finset.Ico 2 M, ((n.factorial : ℝ)⁻¹) * frobNorm X ^ n := by
    refine le_trans (frobNorm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ico.mp hn).1
      omega
    rw [frobNorm_smul]
    have hnorm : ‖((n.factorial : ℂ)⁻¹)‖ = (n.factorial : ℝ)⁻¹ := by simp
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (frobNorm_pow_le X n hn1) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h2 : ∑ n ∈ Finset.Ico 2 M, ((n.factorial : ℝ)⁻¹) * frobNorm X ^ n =
      ∑ k ∈ Finset.range (M - 2), (((k + 2).factorial : ℝ)⁻¹) * frobNorm X ^ (k + 2) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
  have h3 : ∑ k ∈ Finset.range (M - 2), (((k + 2).factorial : ℝ)⁻¹) * frobNorm X ^ (k + 2) ≤
      frobNorm X ^ 2 * ((1 / 2 : ℝ) * ∑ k ∈ Finset.range (M - 2), (1 / 2 : ℝ) ^ k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpow : frobNorm X ^ (k + 2) ≤ frobNorm X ^ 2 := by
      rw [pow_add]
      have hk : frobNorm X ^ k ≤ 1 := pow_le_one₀ (frobNorm_nonneg X) hX
      nlinarith [sq_nonneg (frobNorm X)]
    have hfac : (2 * 2 ^ k : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast factorial_add_two_ge k
    have hpos : (0 : ℝ) < 2 * 2 ^ k := by positivity
    have hinv : (((k + 2).factorial : ℝ)⁻¹) ≤ (2 * 2 ^ k : ℝ)⁻¹ :=
      inv_anti₀ hpos hfac
    have hinv' : (2 * 2 ^ k : ℝ)⁻¹ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [mul_inv, one_div_pow, one_div, one_div]
    calc (((k + 2).factorial : ℝ)⁻¹) * frobNorm X ^ (k + 2)
        ≤ (((k + 2).factorial : ℝ)⁻¹) * frobNorm X ^ 2 :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (2 * 2 ^ k : ℝ)⁻¹ * frobNorm X ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      _ = frobNorm X ^ 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by rw [hinv']; ring
  have h4 := geom_half_sum_le (M - 2)
  have hsq_nn : 0 ≤ frobNorm X ^ 2 := sq_nonneg _
  nlinarith

/-- **Part (b1)**: 2nd-order matrix exponential remainder bound `‖exp(X) - 1 - X‖_F ≤ 2 ‖X‖_F²`. -/
theorem frobNorm_exp_sub_one_sub_le {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : frobNorm X ≤ 1) :
    frobNorm (NormedSpace.exp X - 1 - X) ≤ 2 * frobNorm X ^ 2 := by
  have h := frobNorm_exp_sub_one_sub_le_sq X hX
  nlinarith [sq_nonneg (frobNorm X)]

/-- **Part (b2)**: 3rd-order matrix exponential remainder bound
    `‖exp(X) - (1 + X + (1/2) X²)‖_F ≤ ‖X‖_F³` for `‖X‖_F ≤ 1`. -/
theorem frobNorm_exp_sub_quad_le {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : frobNorm X ≤ 1) :
    frobNorm (NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • (X * X))) ≤ frobNorm X ^ 3 := by
  set P : Matrix (Fin N) (Fin N) ℂ := 1 + X + (1 / 2 : ℂ) • (X * X)
  set S : ℕ → Matrix (Fin N) (Fin N) ℂ :=
    fun M => ∑ n ∈ Finset.range M, ((n.factorial : ℂ)⁻¹) • X ^ n
  have htend : Tendsto (fun M => frobNorm (S M - P)) atTop
      (nhds (frobNorm (NormedSpace.exp X - P))) := by
    have hsub : Tendsto (fun M => S M - P) atTop (nhds (NormedSpace.exp X - P)) :=
      (tendsto_partialSum_exp X).sub tendsto_const_nhds
    exact continuous_frobNorm.continuousAt.tendsto.comp hsub
  refine le_of_tendsto htend (eventually_atTop.mpr ⟨3, fun M hM => ?_⟩)
  have hsplit : S M = P + ∑ n ∈ Finset.Ico 3 M, ((n.factorial : ℂ)⁻¹) • X ^ n := by
    have hdecomp := Finset.sum_range_add_sum_Ico (f := fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) hM
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hdecomp
    have h2fac : ((Nat.factorial 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by norm_num
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      Nat.factorial_one, pow_one, h2fac, pow_two] at hdecomp
    exact hdecomp.symm
  have hdiff : S M - P = ∑ n ∈ Finset.Ico 3 M, ((n.factorial : ℂ)⁻¹) • X ^ n := by
    rw [hsplit]; abel
  rw [hdiff]
  have h1 : frobNorm (∑ n ∈ Finset.Ico 3 M, ((n.factorial : ℂ)⁻¹) • X ^ n) ≤
      ∑ n ∈ Finset.Ico 3 M, ((n.factorial : ℝ)⁻¹) * frobNorm X ^ n := by
    refine le_trans (frobNorm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ico.mp hn).1
      omega
    rw [frobNorm_smul]
    have hnorm : ‖((n.factorial : ℂ)⁻¹)‖ = (n.factorial : ℝ)⁻¹ := by simp
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (frobNorm_pow_le X n hn1) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h2 : ∑ n ∈ Finset.Ico 3 M, ((n.factorial : ℝ)⁻¹) * frobNorm X ^ n =
      ∑ k ∈ Finset.range (M - 3), (((k + 3).factorial : ℝ)⁻¹) * frobNorm X ^ (k + 3) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
  have h3 : ∑ k ∈ Finset.range (M - 3), (((k + 3).factorial : ℝ)⁻¹) * frobNorm X ^ (k + 3) ≤
      frobNorm X ^ 3 * ((1 / 6 : ℝ) * ∑ k ∈ Finset.range (M - 3), (1 / 2 : ℝ) ^ k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpow : frobNorm X ^ (k + 3) ≤ frobNorm X ^ 3 := by
      rw [pow_add]
      have hk : frobNorm X ^ k ≤ 1 := pow_le_one₀ (frobNorm_nonneg X) hX
      have h3nn : 0 ≤ frobNorm X ^ 3 := pow_nonneg (frobNorm_nonneg X) 3
      nlinarith
    have hfac : (6 * 2 ^ k : ℝ) ≤ ((k + 3).factorial : ℝ) := by
      exact_mod_cast factorial_add_three_ge k
    have hpos : (0 : ℝ) < 6 * 2 ^ k := by positivity
    have hinv : (((k + 3).factorial : ℝ)⁻¹) ≤ (6 * 2 ^ k : ℝ)⁻¹ :=
      inv_anti₀ hpos hfac
    have hinv' : (6 * 2 ^ k : ℝ)⁻¹ = (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [mul_inv, one_div_pow, one_div, one_div]
    calc (((k + 3).factorial : ℝ)⁻¹) * frobNorm X ^ (k + 3)
        ≤ (((k + 3).factorial : ℝ)⁻¹) * frobNorm X ^ 3 :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (6 * 2 ^ k : ℝ)⁻¹ * frobNorm X ^ 3 :=
          mul_le_mul_of_nonneg_right hinv (pow_nonneg (frobNorm_nonneg X) 3)
      _ = frobNorm X ^ 3 * ((1 / 6 : ℝ) * (1 / 2 : ℝ) ^ k) := by rw [hinv']; ring
  have h4 := geom_half_sum_le (M - 3)
  have hcube_nn : 0 ≤ frobNorm X ^ 3 := pow_nonneg (frobNorm_nonneg X) 3
  nlinarith

/-! ### Part 2C: Quantitative 1st-Order & 2nd-Order Baker–Campbell–Hausdorff Remainder Bounds -/

/-- Exact algebraic identity: `(1/2)(X + Y)² + (1/2)[X, Y] = (1/2) X² + X Y + (1/2) Y²`. -/
lemma bch_quad_identity {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    (1 / 2 : ℂ) • ((X + Y) * (X + Y)) + (1 / 2 : ℂ) • (X * Y - Y * X) =
      (1 / 2 : ℂ) • (X * X) + X * Y + (1 / 2 : ℂ) • (Y * Y) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul]
  ring

/-- Sharp 2nd-order BCH remainder bound with constant `8` (used internally for `YM-RG06` (d)). -/
lemma frobNorm_bch_second_order_le_eight {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : frobNorm X ≤ 1 / 4) (hY : frobNorm Y ≤ 1 / 4) :
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y -
      (1 + (X + Y) + (1 / 2 : ℂ) • ((X + Y) * (X + Y)) + (1 / 2 : ℂ) • (X * Y - Y * X))) ≤
      8 * (frobNorm X + frobNorm Y) ^ 3 := by
  set P_X : Matrix (Fin N) (Fin N) ℂ := X + (1 / 2 : ℂ) • (X * X)
  set P_Y : Matrix (Fin N) (Fin N) ℂ := Y + (1 / 2 : ℂ) • (Y * Y)
  set R_X : Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp X - (1 + P_X)
  set R_Y : Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp Y - (1 + P_Y)
  have hX1 : frobNorm X ≤ 1 := by linarith
  have hY1 : frobNorm Y ≤ 1 := by linarith
  have hRX : frobNorm R_X ≤ frobNorm X ^ 3 := by
    have h : R_X = NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • (X * X)) := by
      simp only [R_X, P_X, add_assoc]
    rw [h]
    exact frobNorm_exp_sub_quad_le X hX1
  have hRY : frobNorm R_Y ≤ frobNorm Y ^ 3 := by
    have h : R_Y = NormedSpace.exp Y - (1 + Y + (1 / 2 : ℂ) • (Y * Y)) := by
      simp only [R_Y, P_Y, add_assoc]
    rw [h]
    exact frobNorm_exp_sub_quad_le Y hY1
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hnorm_quarter : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
  have hPX : frobNorm P_X ≤ 1 := by
    have h1 := frobNorm_add_le X ((1 / 2 : ℂ) • (X * X))
    rw [frobNorm_smul, hnorm_half] at h1
    have h2 := frobNorm_mul_le X X
    have hx0 := frobNorm_nonneg X
    nlinarith
  have hPY : frobNorm P_Y ≤ 1 := by
    have h1 := frobNorm_add_le Y ((1 / 2 : ℂ) • (Y * Y))
    rw [frobNorm_smul, hnorm_half] at h1
    have h2 := frobNorm_mul_le Y Y
    have hy0 := frobNorm_nonneg Y
    nlinarith
  have hdecomp :
      NormedSpace.exp X * NormedSpace.exp Y -
        (1 + (X + Y) + (1 / 2 : ℂ) • ((X + Y) * (X + Y)) + (1 / 2 : ℂ) • (X * Y - Y * X)) =
      (1 / 2 : ℂ) • (X * (Y * Y)) + (1 / 2 : ℂ) • ((X * X) * Y) +
        (1 / 4 : ℂ) • ((X * X) * (Y * Y)) +
        R_X + R_X * P_Y + R_Y + P_X * R_Y + R_X * R_Y := by
    have heX : NormedSpace.exp X = 1 + P_X + R_X := by simp [R_X]
    have heY : NormedSpace.exp Y = 1 + P_Y + R_Y := by simp [R_Y]
    have hquad := bch_quad_identity X Y
    rw [add_assoc (1 + (X + Y)), hquad, heX, heY]
    have hPXP : P_X * P_Y = X * Y + (1 / 2 : ℂ) • (X * (Y * Y)) +
        (1 / 2 : ℂ) • ((X * X) * Y) + (1 / 4 : ℂ) • ((X * X) * (Y * Y)) := by
      simp only [P_X, P_Y, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      norm_num
      abel
    have hexp : (1 + P_X + R_X) * (1 + P_Y + R_Y) =
        1 + P_X + P_Y + P_X * P_Y + R_X + R_X * P_Y + R_Y + P_X * R_Y + R_X * R_Y := by
      simp only [mul_add, add_mul, one_mul, mul_one]
      abel
    rw [hexp, hPXP]
    simp only [P_X, P_Y]
    abel
  rw [hdecomp]
  set x := frobNorm X
  set y := frobNorm Y
  set s := x + y
  have hx0 : 0 ≤ x := frobNorm_nonneg X
  have hy0 : 0 ≤ y := frobNorm_nonneg Y
  have hs0 : 0 ≤ s := add_nonneg hx0 hy0
  have hxs : x ≤ s := by linarith
  have hys : y ≤ s := by linarith
  have hs_le1 : s ≤ 1 := by linarith
  have ht1 : frobNorm ((1 / 2 : ℂ) • (X * (Y * Y))) ≤ (1 / 2 : ℝ) * s ^ 3 := by
    rw [frobNorm_smul, hnorm_half]
    have h1 : frobNorm (X * (Y * Y)) ≤ x * (y * y) :=
      le_trans (frobNorm_mul_le X (Y * Y))
        (mul_le_mul_of_nonneg_left (frobNorm_mul_le Y Y) hx0)
    have h2 : x * (y * y) ≤ s ^ 3 := by
      calc x * (y * y)
          ≤ s * (s * s) := mul_le_mul hxs (mul_le_mul hys hys hy0 hs0) (mul_nonneg hy0 hy0) hs0
        _ = s ^ 3 := by ring
    linarith
  have ht2 : frobNorm ((1 / 2 : ℂ) • ((X * X) * Y)) ≤ (1 / 2 : ℝ) * s ^ 3 := by
    rw [frobNorm_smul, hnorm_half]
    have h1 : frobNorm ((X * X) * Y) ≤ (x * x) * y :=
      le_trans (frobNorm_mul_le (X * X) Y)
        (mul_le_mul_of_nonneg_right (frobNorm_mul_le X X) hy0)
    have h2 : (x * x) * y ≤ s ^ 3 := by
      calc (x * x) * y
          ≤ (s * s) * s := mul_le_mul (mul_le_mul hxs hxs hx0 hs0) hys hy0 (mul_nonneg hs0 hs0)
        _ = s ^ 3 := by ring
    linarith
  have ht3 : frobNorm ((1 / 4 : ℂ) • ((X * X) * (Y * Y))) ≤ (1 / 4 : ℝ) * s ^ 3 := by
    rw [frobNorm_smul, hnorm_quarter]
    have h1 : frobNorm ((X * X) * (Y * Y)) ≤ (x * x) * (y * y) :=
      le_trans (frobNorm_mul_le (X * X) (Y * Y))
        (mul_le_mul (frobNorm_mul_le X X) (frobNorm_mul_le Y Y)
          (frobNorm_nonneg _) (mul_nonneg hx0 hx0))
    have h2 : (x * x) * (y * y) ≤ s ^ 3 := by
      calc (x * x) * (y * y)
          ≤ (s * s) * (s * s) :=
            mul_le_mul (mul_le_mul hxs hxs hx0 hs0) (mul_le_mul hys hys hy0 hs0)
              (mul_nonneg hy0 hy0) (mul_nonneg hs0 hs0)
        _ = s ^ 3 * s := by ring
        _ ≤ s ^ 3 * 1 := mul_le_mul_of_nonneg_left hs_le1 (pow_nonneg hs0 3)
        _ = s ^ 3 := mul_one _
    linarith
  have ht4 : frobNorm R_X ≤ s ^ 3 := le_trans hRX (pow_le_pow_left₀ hx0 hxs 3)
  have ht5 : frobNorm (R_X * P_Y) ≤ s ^ 3 := by
    calc frobNorm (R_X * P_Y)
        ≤ frobNorm R_X * frobNorm P_Y := frobNorm_mul_le _ _
      _ ≤ s ^ 3 * 1 := mul_le_mul ht4 hPY (frobNorm_nonneg _) (pow_nonneg hs0 3)
      _ = s ^ 3 := mul_one _
  have ht6 : frobNorm R_Y ≤ s ^ 3 := le_trans hRY (pow_le_pow_left₀ hy0 hys 3)
  have ht7 : frobNorm (P_X * R_Y) ≤ s ^ 3 := by
    calc frobNorm (P_X * R_Y)
        ≤ frobNorm P_X * frobNorm R_Y := frobNorm_mul_le _ _
      _ ≤ 1 * s ^ 3 := mul_le_mul hPX ht6 (frobNorm_nonneg _) zero_le_one
      _ = s ^ 3 := one_mul _
  have ht8 : frobNorm (R_X * R_Y) ≤ s ^ 3 := by
    have hRY1 : frobNorm R_Y ≤ 1 := by
      have : y ^ 3 ≤ 1 := pow_le_one₀ hy0 hY1
      linarith
    calc frobNorm (R_X * R_Y)
        ≤ frobNorm R_X * frobNorm R_Y := frobNorm_mul_le _ _
      _ ≤ s ^ 3 * 1 := mul_le_mul ht4 hRY1 (frobNorm_nonneg _) (pow_nonneg hs0 3)
      _ = s ^ 3 := mul_one _
  have hsum := frobNorm_add8_le
    ((1 / 2 : ℂ) • (X * (Y * Y))) ((1 / 2 : ℂ) • ((X * X) * Y))
    ((1 / 4 : ℂ) • ((X * X) * (Y * Y))) R_X (R_X * P_Y) R_Y (P_X * R_Y) (R_X * R_Y)
  linarith [pow_nonneg hs0 3]

/-- **Part (c2)**: Quantitative 2nd-order Baker–Campbell–Hausdorff remainder bound with explicit
    non-abelian Lie commutator `(1/2)[X, Y]`. -/
theorem frobNorm_bch_second_order {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : frobNorm X ≤ 1 / 4) (hY : frobNorm Y ≤ 1 / 4) :
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y -
      (1 + (X + Y) + (1 / 2 : ℂ) • ((X + Y) * (X + Y)) + (1 / 2 : ℂ) • (X * Y - Y * X))) ≤
      16 * (frobNorm X + frobNorm Y) ^ 3 := by
  have h := frobNorm_bch_second_order_le_eight X Y hX hY
  have hs0 : 0 ≤ frobNorm X + frobNorm Y := add_nonneg (frobNorm_nonneg X) (frobNorm_nonneg Y)
  nlinarith [pow_nonneg hs0 3]

/-- **Part (c1)**: Quantitative 1st-order Baker–Campbell–Hausdorff remainder bound. -/
theorem frobNorm_bch_first_order {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : frobNorm X ≤ 1 / 4) (hY : frobNorm Y ≤ 1 / 4) :
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y - (1 + (X + Y))) ≤
      4 * (frobNorm X + frobNorm Y) ^ 2 := by
  set E_X : Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp X - 1 - X
  set E_Y : Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp Y - 1 - Y
  have hEX : frobNorm E_X ≤ frobNorm X ^ 2 :=
    frobNorm_exp_sub_one_sub_le_sq X (by linarith)
  have hEY : frobNorm E_Y ≤ frobNorm Y ^ 2 :=
    frobNorm_exp_sub_one_sub_le_sq Y (by linarith)
  have hdecomp : NormedSpace.exp X * NormedSpace.exp Y - (1 + (X + Y)) =
      X * Y + E_X + E_X * Y + E_Y + X * E_Y + E_X * E_Y := by
    have heX : NormedSpace.exp X = 1 + X + E_X := by simp [E_X]
    have heY : NormedSpace.exp Y = 1 + Y + E_Y := by simp [E_Y]
    rw [heX, heY]
    simp only [mul_add, add_mul, one_mul, mul_one]
    abel
  rw [hdecomp]
  set x := frobNorm X
  set y := frobNorm Y
  have hx0 : 0 ≤ x := frobNorm_nonneg X
  have hy0 : 0 ≤ y := frobNorm_nonneg Y
  have h1 : frobNorm (X * Y) ≤ x * y := frobNorm_mul_le X Y
  have h2 : frobNorm (E_X * Y) ≤ x ^ 2 * y :=
    le_trans (frobNorm_mul_le E_X Y) (mul_le_mul_of_nonneg_right hEX hy0)
  have h3 : frobNorm (X * E_Y) ≤ x * y ^ 2 :=
    le_trans (frobNorm_mul_le X E_Y) (mul_le_mul_of_nonneg_left hEY hx0)
  have h4 : frobNorm (E_X * E_Y) ≤ x ^ 2 * y ^ 2 :=
    le_trans (frobNorm_mul_le E_X E_Y)
      (mul_le_mul hEX hEY (frobNorm_nonneg _) (sq_nonneg x))
  have hsum := frobNorm_add6_le (X * Y) E_X (E_X * Y) E_Y (X * E_Y) (E_X * E_Y)
  have hx2y : x ^ 2 * y ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  have hxy2 : x * y ^ 2 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
  have hx2y2 : x ^ 2 * y ^ 2 ≤ x ^ 2 := by
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg x]
  nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx0 hy0]

/-! ### Part 2D: Small-Field Plaquette Linearization & Quadratic Wilson Density Expansion -/

lemma expSU_inv_val {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : LoopEquations.IsInsuN X) :
    ((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1 = NormedSpace.exp (-X) := by
  have hmul : ((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1 *
      (LatticeSchwingerDyson.expSU X hX 1).1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel (LatticeSchwingerDyson.expSU X hX 1))
  rw [LatticeSchwingerDyson.expSU_val, one_smul] at hmul
  calc ((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1
      = ((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1 * 1 := (Matrix.mul_one _).symm
    _ = ((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1 *
          (NormedSpace.exp X * NormedSpace.exp (-X)) := by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel,
          NormedSpace.exp_zero]
    _ = (((LatticeSchwingerDyson.expSU X hX 1)⁻¹).1 * NormedSpace.exp X) *
          NormedSpace.exp (-X) := (Matrix.mul_assoc _ _ _).symm
    _ = NormedSpace.exp (-X) := by rw [hmul, Matrix.one_mul]

/-- Exact 4-exponential small-field plaquette expansion displaying the linearized curvature
    `F = A + B + C + D`, the quadratic curvature `(1/2) F²`, three exact zero-trace commutators,
    and an explicit `O(δ³)` Frobenius remainder. -/
lemma four_exp_plaquette_expansion {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (A B C D : Matrix (Fin N) (Fin N) ℂ)
    (hA : frobNorm A ≤ δ) (hB : frobNorm B ≤ δ)
    (hC : frobNorm C ≤ δ) (hD : frobNorm D ≤ δ) :
    let F : Matrix (Fin N) (Fin N) ℂ := A + B + C + D
    let S₁ : Matrix (Fin N) (Fin N) ℂ := A + B
    let S₂ : Matrix (Fin N) (Fin N) ℂ := C + D
    let Comm : Matrix (Fin N) (Fin N) ℂ :=
      (1 / 2 : ℂ) • (A * B - B * A) +
      (1 / 2 : ℂ) • (C * D - D * C) +
      (1 / 2 : ℂ) • (S₁ * S₂ - S₂ * S₁)
    let R : Matrix (Fin N) (Fin N) ℂ :=
      NormedSpace.exp A * NormedSpace.exp B * NormedSpace.exp C * NormedSpace.exp D -
        (1 + F + (1 / 2 : ℂ) • (F * F) + Comm)
    frobNorm R ≤ 256 * δ ^ 3 ∧
      frobNorm (NormedSpace.exp A * NormedSpace.exp B * NormedSpace.exp C * NormedSpace.exp D -
        (1 + F)) ≤ 64 * δ ^ 2 := by
  intro F S₁ S₂ Comm R
  set Q₁ : Matrix (Fin N) (Fin N) ℂ :=
    (1 / 2 : ℂ) • (S₁ * S₁) + (1 / 2 : ℂ) • (A * B - B * A)
  set Q₂ : Matrix (Fin N) (Fin N) ℂ :=
    (1 / 2 : ℂ) • (S₂ * S₂) + (1 / 2 : ℂ) • (C * D - D * C)
  set E₁ : Matrix (Fin N) (Fin N) ℂ :=
    NormedSpace.exp A * NormedSpace.exp B - (1 + S₁ + Q₁)
  set E₂ : Matrix (Fin N) (Fin N) ℂ :=
    NormedSpace.exp C * NormedSpace.exp D - (1 + S₂ + Q₂)
  have hQ₁_eq : Q₁ = (1 / 2 : ℂ) • (A * A) + A * B + (1 / 2 : ℂ) • (B * B) :=
    bch_quad_identity A B
  have hQ₂_eq : Q₂ = (1 / 2 : ℂ) • (C * C) + C * D + (1 / 2 : ℂ) • (D * D) :=
    bch_quad_identity C D
  have hE₁ : frobNorm E₁ ≤ 64 * δ ^ 3 := by
    have h1 := frobNorm_bch_second_order_le_eight A B (by linarith) (by linarith)
    have hE₁eq : E₁ = NormedSpace.exp A * NormedSpace.exp B -
        (1 + (A + B) + (1 / 2 : ℂ) • ((A + B) * (A + B)) + (1 / 2 : ℂ) • (A * B - B * A)) := by
      simp only [E₁, Q₁, S₁, add_assoc]
    rw [hE₁eq]
    have hab : frobNorm A + frobNorm B ≤ 2 * δ := by linarith
    have hab0 : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
    have hpow : (frobNorm A + frobNorm B) ^ 3 ≤ (2 * δ) ^ 3 := pow_le_pow_left₀ hab0 hab 3
    linarith
  have hE₂ : frobNorm E₂ ≤ 64 * δ ^ 3 := by
    have h1 := frobNorm_bch_second_order_le_eight C D (by linarith) (by linarith)
    have hE₂eq : E₂ = NormedSpace.exp C * NormedSpace.exp D -
        (1 + (C + D) + (1 / 2 : ℂ) • ((C + D) * (C + D)) + (1 / 2 : ℂ) • (C * D - D * C)) := by
      simp only [E₂, Q₂, S₂, add_assoc]
    rw [hE₂eq]
    have hcd : frobNorm C + frobNorm D ≤ 2 * δ := by linarith
    have hcd0 : 0 ≤ frobNorm C + frobNorm D := add_nonneg (frobNorm_nonneg C) (frobNorm_nonneg D)
    have hpow : (frobNorm C + frobNorm D) ^ 3 ≤ (2 * δ) ^ 3 := pow_le_pow_left₀ hcd0 hcd 3
    linarith
  have hS₁ : frobNorm S₁ ≤ 2 * δ := le_trans (frobNorm_add_le A B) (by linarith)
  have hS₂ : frobNorm S₂ ≤ 2 * δ := le_trans (frobNorm_add_le C D) (by linarith)
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hQ₁ : frobNorm Q₁ ≤ 2 * δ ^ 2 := by
    rw [hQ₁_eq]
    have h1 := frobNorm_add3_le ((1 / 2 : ℂ) • (A * A)) (A * B) ((1 / 2 : ℂ) • (B * B))
    rw [frobNorm_smul, frobNorm_smul, hnorm_half] at h1
    have haa : frobNorm (A * A) ≤ δ ^ 2 :=
      le_trans (frobNorm_mul_le A A) (by nlinarith [frobNorm_nonneg A])
    have hab : frobNorm (A * B) ≤ δ ^ 2 :=
      le_trans (frobNorm_mul_le A B) (by nlinarith [frobNorm_nonneg A, frobNorm_nonneg B])
    have hbb : frobNorm (B * B) ≤ δ ^ 2 :=
      le_trans (frobNorm_mul_le B B) (by nlinarith [frobNorm_nonneg B])
    linarith
  have hQ₂ : frobNorm Q₂ ≤ 2 * δ ^ 2 := by
    rw [hQ₂_eq]
    have h1 := frobNorm_add3_le ((1 / 2 : ℂ) • (C * C)) (C * D) ((1 / 2 : ℂ) • (D * D))
    rw [frobNorm_smul, frobNorm_smul, hnorm_half] at h1
    have hcc : frobNorm (C * C) ≤ δ ^ 2 :=
      le_trans (frobNorm_mul_le C C) (by nlinarith [frobNorm_nonneg C])
    have hcd : frobNorm (C * D) ≤ δ ^ 2 :=
      le_trans (frobNorm_mul_le C D) (by nlinarith [frobNorm_nonneg C, frobNorm_nonneg D])
    have hdd : frobNorm (D * D) ≤ δ ^ 2 :=
      le_trans (frobNorm_mul_le D D) (by nlinarith [frobNorm_nonneg D])
    linarith
  have hQ_comb : Q₁ + S₁ * S₂ + Q₂ = (1 / 2 : ℂ) • (F * F) + Comm := by
    have hF : F = S₁ + S₂ := by simp only [F, S₁, S₂, add_assoc]
    rw [hF]
    have hmid := bch_quad_identity S₁ S₂
    simp only [Q₁, Q₂, Comm]
    have h1 : (1 / 2 : ℂ) • (S₁ * S₁) + S₁ * S₂ + (1 / 2 : ℂ) • (S₂ * S₂) =
        (1 / 2 : ℂ) • ((S₁ + S₂) * (S₁ + S₂)) + (1 / 2 : ℂ) • (S₁ * S₂ - S₂ * S₁) := hmid.symm
    calc (1 / 2 : ℂ) • (S₁ * S₁) + (1 / 2 : ℂ) • (A * B - B * A) + S₁ * S₂ +
            ((1 / 2 : ℂ) • (S₂ * S₂) + (1 / 2 : ℂ) • (C * D - D * C))
        = ((1 / 2 : ℂ) • (S₁ * S₁) + S₁ * S₂ + (1 / 2 : ℂ) • (S₂ * S₂)) +
            (1 / 2 : ℂ) • (A * B - B * A) + (1 / 2 : ℂ) • (C * D - D * C) := by abel
      _ = ((1 / 2 : ℂ) • ((S₁ + S₂) * (S₁ + S₂)) + (1 / 2 : ℂ) • (S₁ * S₂ - S₂ * S₁)) +
            (1 / 2 : ℂ) • (A * B - B * A) + (1 / 2 : ℂ) • (C * D - D * C) := by rw [h1]
      _ = (1 / 2 : ℂ) • ((S₁ + S₂) * (S₁ + S₂)) +
            ((1 / 2 : ℂ) • (A * B - B * A) + (1 / 2 : ℂ) • (C * D - D * C) +
              (1 / 2 : ℂ) • (S₁ * S₂ - S₂ * S₁)) := by abel
  have hR_eq : R = S₁ * Q₂ + Q₁ * S₂ + Q₁ * Q₂ + E₁ + E₁ * (S₂ + Q₂) +
      E₂ + (S₁ + Q₁) * E₂ + E₁ * E₂ := by
    have h12 : NormedSpace.exp A * NormedSpace.exp B = 1 + S₁ + Q₁ + E₁ := by simp [E₁]
    have h34 : NormedSpace.exp C * NormedSpace.exp D = 1 + S₂ + Q₂ + E₂ := by simp [E₂]
    have hF : F = S₁ + S₂ := by simp only [F, S₁, S₂, add_assoc]
    dsimp only [R]
    rw [Matrix.mul_assoc (NormedSpace.exp A * NormedSpace.exp B), h12, h34,
      add_assoc (1 + F), ← hQ_comb, hF]
    simp only [mul_add, add_mul, one_mul, mul_one]
    abel
  have hR_bound : frobNorm R ≤ 256 * δ ^ 3 := by
    rw [hR_eq]
    have hSQ₁ : frobNorm (S₁ + Q₁) ≤ 1 / 2 := by
      have := frobNorm_add_le S₁ Q₁
      nlinarith
    have hSQ₂ : frobNorm (S₂ + Q₂) ≤ 1 / 2 := by
      have := frobNorm_add_le S₂ Q₂
      nlinarith
    have hE₂_small : frobNorm E₂ ≤ 1 / 8 := by nlinarith [sq_nonneg δ]
    have ht1 : frobNorm (S₁ * Q₂) ≤ 4 * δ ^ 3 := by
      have h1 : frobNorm (S₁ * Q₂) ≤ (2 * δ) * (2 * δ ^ 2) :=
        le_trans (frobNorm_mul_le S₁ Q₂)
          (mul_le_mul hS₁ hQ₂ (frobNorm_nonneg Q₂) (by positivity))
      linarith
    have ht2 : frobNorm (Q₁ * S₂) ≤ 4 * δ ^ 3 := by
      have h1 : frobNorm (Q₁ * S₂) ≤ (2 * δ ^ 2) * (2 * δ) :=
        le_trans (frobNorm_mul_le Q₁ S₂)
          (mul_le_mul hQ₁ hS₂ (frobNorm_nonneg S₂) (by positivity))
      linarith
    have ht3 : frobNorm (Q₁ * Q₂) ≤ (1 / 2 : ℝ) * δ ^ 3 := by
      have h1 : frobNorm (Q₁ * Q₂) ≤ (2 * δ ^ 2) * (2 * δ ^ 2) :=
        le_trans (frobNorm_mul_le Q₁ Q₂)
          (mul_le_mul hQ₁ hQ₂ (frobNorm_nonneg Q₂) (by positivity))
      have h2 : (2 * δ ^ 2) * (2 * δ ^ 2) = 4 * δ * δ ^ 3 := by ring
      have h3 : 4 * δ * δ ^ 3 ≤ (1 / 2 : ℝ) * δ ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hδ0 3)
      linarith
    have ht4 : frobNorm (E₁ * (S₂ + Q₂)) ≤ 32 * δ ^ 3 :=
      le_trans (frobNorm_mul_le E₁ (S₂ + Q₂))
        (by nlinarith [frobNorm_nonneg E₁, frobNorm_nonneg (S₂ + Q₂)])
    have ht5 : frobNorm ((S₁ + Q₁) * E₂) ≤ 32 * δ ^ 3 :=
      le_trans (frobNorm_mul_le (S₁ + Q₁) E₂)
        (by nlinarith [frobNorm_nonneg (S₁ + Q₁), frobNorm_nonneg E₂])
    have ht6 : frobNorm (E₁ * E₂) ≤ 8 * δ ^ 3 :=
      le_trans (frobNorm_mul_le E₁ E₂) (by nlinarith [frobNorm_nonneg E₁, frobNorm_nonneg E₂])
    have hsum := frobNorm_add8_le
      (S₁ * Q₂) (Q₁ * S₂) (Q₁ * Q₂) E₁ (E₁ * (S₂ + Q₂)) E₂ ((S₁ + Q₁) * E₂) (E₁ * E₂)
    linarith [pow_nonneg hδ0 3]
  refine ⟨hR_bound, ?_⟩
  have hlin_eq :
      NormedSpace.exp A * NormedSpace.exp B * NormedSpace.exp C * NormedSpace.exp D - (1 + F) =
      (Q₁ + S₁ * S₂ + Q₂) + R := by
    rw [hQ_comb]
    dsimp only [R]
    abel
  rw [hlin_eq]
  have hQ_tot : frobNorm (Q₁ + S₁ * S₂ + Q₂) ≤ 8 * δ ^ 2 := by
    have h1 := frobNorm_add3_le Q₁ (S₁ * S₂) Q₂
    have hS₁S₂ : frobNorm (S₁ * S₂) ≤ 4 * δ ^ 2 :=
      le_trans (frobNorm_mul_le S₁ S₂) (by nlinarith [frobNorm_nonneg S₁, frobNorm_nonneg S₂])
    linarith
  have hlin := frobNorm_add_le (Q₁ + S₁ * S₂ + Q₂) R
  nlinarith [sq_nonneg δ]

/-- **Part (d)**: Exact small-field `SU(N)` plaquette linearization and `N`-independent quadratic
    Wilson plaquette density approximation around `F_lin = X₁ + X₂ - X₃ - X₄`. -/
theorem small_field_plaquette_expansion {N : ℕ} (hN : 2 ≤ N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ)
    (hX₁ : LoopEquations.IsInsuN X₁) (hX₂ : LoopEquations.IsInsuN X₂)
    (hX₃ : LoopEquations.IsInsuN X₃) (hX₄ : LoopEquations.IsInsuN X₄)
    (hb₁ : frobNorm X₁ ≤ δ) (hb₂ : frobNorm X₂ ≤ δ)
    (hb₃ : frobNorm X₃ ≤ δ) (hb₄ : frobNorm X₄ ≤ δ) :
    let U_p : SUN N :=
      LatticeSchwingerDyson.expSU X₁ hX₁ 1 *
      LatticeSchwingerDyson.expSU X₂ hX₂ 1 *
      (LatticeSchwingerDyson.expSU X₃ hX₃ 1)⁻¹ *
      (LatticeSchwingerDyson.expSU X₄ hX₄ 1)⁻¹
    let F_lin : Matrix (Fin N) (Fin N) ℂ := X₁ + X₂ - X₃ - X₄
    frobNorm (U_p.1 - (1 + F_lin)) ≤ 64 * δ ^ 2 ∧
    |((1 : ℝ) - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U_p.1).re) -
        ((1 : ℝ) / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq F_lin| ≤ 256 * δ ^ 3 := by
  intro U_p F_lin
  have hUp_val : U_p.1 =
      NormedSpace.exp X₁ * NormedSpace.exp X₂ * NormedSpace.exp (-X₃) * NormedSpace.exp (-X₄) := by
    change (LatticeSchwingerDyson.expSU X₁ hX₁ 1).1 *
        (LatticeSchwingerDyson.expSU X₂ hX₂ 1).1 *
        ((LatticeSchwingerDyson.expSU X₃ hX₃ 1)⁻¹).1 *
        ((LatticeSchwingerDyson.expSU X₄ hX₄ 1)⁻¹).1 = _
    rw [LatticeSchwingerDyson.expSU_val, LatticeSchwingerDyson.expSU_val, one_smul, one_smul,
      expSU_inv_val X₃ hX₃, expSU_inv_val X₄ hX₄]
  have hF_eq : X₁ + X₂ + (-X₃) + (-X₄) = F_lin := by
    dsimp only [F_lin]; abel
  have hFour := four_exp_plaquette_expansion hδ0 hδ X₁ X₂ (-X₃) (-X₄)
    hb₁ hb₂ (by rwa [frobNorm_neg]) (by rwa [frobNorm_neg])
  dsimp only at hFour
  rw [hF_eq, ← hUp_val] at hFour
  refine ⟨hFour.2, ?_⟩
  set S₁ : Matrix (Fin N) (Fin N) ℂ := X₁ + X₂
  set S₂ : Matrix (Fin N) (Fin N) ℂ := -X₃ + -X₄
  set Comm : Matrix (Fin N) (Fin N) ℂ :=
    (1 / 2 : ℂ) • (X₁ * X₂ - X₂ * X₁) +
    (1 / 2 : ℂ) • ((-X₃) * (-X₄) - (-X₄) * (-X₃)) +
    (1 / 2 : ℂ) • (S₁ * S₂ - S₂ * S₁)
  set R : Matrix (Fin N) (Fin N) ℂ :=
    U_p.1 - (1 + F_lin + (1 / 2 : ℂ) • (F_lin * F_lin) + Comm)
  have hR_norm : frobNorm R ≤ 256 * δ ^ 3 := hFour.1
  have htr_comm : Matrix.trace Comm = 0 := by
    have hcomm0 : ∀ P Q : Matrix (Fin N) (Fin N) ℂ, Matrix.trace (P * Q - Q * P) = 0 := by
      intro P Q
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    simp only [Comm, Matrix.trace_add, Matrix.trace_smul, hcomm0, smul_zero, add_zero]
  have htr_F : Matrix.trace F_lin = 0 := by
    simp only [F_lin, Matrix.trace_sub, Matrix.trace_add, hX₁.2, hX₂.2, hX₃.2, hX₄.2]
    ring
  have hstar_F : star F_lin = -F_lin := by
    have hs1 : star X₁ = -X₁ := hX₁.1
    have hs2 : star X₂ = -X₂ := hX₂.1
    have hs3 : star X₃ = -X₃ := hX₃.1
    have hs4 : star X₄ = -X₄ := hX₄.1
    simp only [F_lin, star_sub, star_add, hs1, hs2, hs3, hs4]
    abel
  have htr_F2_re : (Matrix.trace (F_lin * F_lin)).re = -BalabanSmallField.frobNormSq F_lin := by
    rw [BalabanSmallField.frobNormSq_eq_re_trace_mul_star, hstar_F, Matrix.mul_neg,
      Matrix.trace_neg, Complex.neg_re, neg_neg]
  have hUp_split : U_p.1 = 1 + F_lin + (1 / 2 : ℂ) • (F_lin * F_lin) + Comm + R := by
    simp only [R]; abel
  have htr_Up_re : (Matrix.trace U_p.1).re =
      (N : ℝ) - (1 / 2 : ℝ) * BalabanSmallField.frobNormSq F_lin + (Matrix.trace R).re := by
    rw [hUp_split, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_one, htr_F, Matrix.trace_smul, htr_comm]
    simp only [Fintype.card_fin, add_zero, Complex.add_re, Complex.natCast_re, smul_eq_mul]
    have hhalf_re : (((1 / 2 : ℂ) * Matrix.trace (F_lin * F_lin)).re) =
        (1 / 2 : ℝ) * (Matrix.trace (F_lin * F_lin)).re := by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.re_ofReal_mul]
    rw [hhalf_re, htr_F2_re]
    ring
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hdiff_eq :
      ((1 : ℝ) - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U_p.1).re) -
        ((1 : ℝ) / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq F_lin =
      -((1 : ℝ) / (N : ℝ)) * (Matrix.trace R).re := by
    rw [htr_Up_re]
    field_simp [hNne]
    ring
  rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ) / (N : ℝ))]
  have hre_le : |(Matrix.trace R).re| ≤ Real.sqrt (N : ℝ) * frobNorm R :=
    le_trans (Complex.abs_re_le_norm _) (norm_trace_le_sqrt_mul_frobNorm R)
  have hsqrt_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num) hN
    have hsq : Real.sqrt (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hNpos)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  calc ((1 : ℝ) / (N : ℝ)) * |(Matrix.trace R).re|
      ≤ ((1 : ℝ) / (N : ℝ)) * (Real.sqrt (N : ℝ) * frobNorm R) :=
        mul_le_mul_of_nonneg_left hre_le (by positivity)
    _ = (Real.sqrt (N : ℝ) / (N : ℝ)) * frobNorm R := by ring
    _ ≤ 1 * frobNorm R := by
        have hratio : Real.sqrt (N : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hsqrt_le_N
        exact mul_le_mul_of_nonneg_right hratio (frobNorm_nonneg R)
    _ = frobNorm R := one_mul _
    _ ≤ 256 * δ ^ 3 := hR_norm

/-- **Gap YM-RG06 (Quantitative Small-Field Baker–Campbell–Hausdorff Plaquette Curvature &
    Quadratic Wilson Action Expansion on `SU(N)`)**:
    (a) Frobenius norm triangle inequality, submultiplicativity, adjoint isometry, power
        submultiplicativity (`k ≥ 1`), and Cauchy–Schwarz / Hilbert–Schmidt trace bounds;
    (b) Quantitative 2nd-order and 3rd-order matrix exponential Taylor remainder bounds in
        Frobenius norm for `‖X‖_F ≤ 1`;
    (c) Quantitative 1st-order and 2nd-order Baker–Campbell–Hausdorff remainder bounds displaying
        the explicit non-abelian commutator `(1/2)[X, Y]` for `‖X‖_F, ‖Y‖_F ≤ 1/4`;
    (d) For every `N ≥ 2`, `0 ≤ δ ≤ 1/8`, and `X₁, X₂, X₃, X₄ ∈ su(N)` with `‖X_i‖_F ≤ δ`,
        exact plaquette linearization `‖U_p - (1 + F_lin)‖_F ≤ 64 δ²` and `N`-independent
        quadratic Wilson plaquette density approximation
        `|(1 - (1/N) Re Tr(U_p)) - (1/(2N)) ‖F_lin‖_F²| ≤ 256 δ³`. -/
def Stmt_SmallFieldBCHCurvatureExpansion : Prop :=
  (∀ (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ),
    frobNorm (A + B) ≤ frobNorm A + frobNorm B ∧
    frobNorm (A * B) ≤ frobNorm A * frobNorm B ∧
    frobNorm (star A) = frobNorm A ∧
    (∀ k : ℕ, 1 ≤ k → frobNorm (A ^ k) ≤ frobNorm A ^ k) ∧
    ‖Matrix.trace A‖ ≤ Real.sqrt (N : ℝ) * frobNorm A ∧
    ‖Matrix.trace (A * B)‖ ≤ frobNorm A * frobNorm B) ∧
  (∀ (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ), frobNorm X ≤ 1 →
    frobNorm (NormedSpace.exp X - 1 - X) ≤ 2 * frobNorm X ^ 2 ∧
    frobNorm (NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • (X * X))) ≤ frobNorm X ^ 3) ∧
  (∀ (N : ℕ) (X Y : Matrix (Fin N) (Fin N) ℂ),
    frobNorm X ≤ 1 / 4 → frobNorm Y ≤ 1 / 4 →
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y - (1 + (X + Y))) ≤
      4 * (frobNorm X + frobNorm Y) ^ 2 ∧
    frobNorm (NormedSpace.exp X * NormedSpace.exp Y -
      (1 + (X + Y) + (1 / 2 : ℂ) • ((X + Y) * (X + Y)) + (1 / 2 : ℂ) • (X * Y - Y * X))) ≤
      16 * (frobNorm X + frobNorm Y) ^ 3) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 8 →
    ∀ (X₁ X₂ X₃ X₄ : Matrix (Fin N) (Fin N) ℂ)
      (hX₁ : LoopEquations.IsInsuN X₁) (hX₂ : LoopEquations.IsInsuN X₂)
      (hX₃ : LoopEquations.IsInsuN X₃) (hX₄ : LoopEquations.IsInsuN X₄),
      frobNorm X₁ ≤ δ → frobNorm X₂ ≤ δ → frobNorm X₃ ≤ δ → frobNorm X₄ ≤ δ →
      let U_p : SUN N :=
        LatticeSchwingerDyson.expSU X₁ hX₁ 1 *
        LatticeSchwingerDyson.expSU X₂ hX₂ 1 *
        (LatticeSchwingerDyson.expSU X₃ hX₃ 1)⁻¹ *
        (LatticeSchwingerDyson.expSU X₄ hX₄ 1)⁻¹
      let F_lin : Matrix (Fin N) (Fin N) ℂ := X₁ + X₂ - X₃ - X₄
      frobNorm (U_p.1 - (1 + F_lin)) ≤ 64 * δ ^ 2 ∧
      |((1 : ℝ) - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace U_p.1).re) -
          ((1 : ℝ) / (2 * (N : ℝ))) * BalabanSmallField.frobNormSq F_lin| ≤ 256 * δ ^ 3)

theorem small_field_bch_curvature_expansion : Stmt_SmallFieldBCHCurvatureExpansion := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N A B
    exact ⟨frobNorm_add_le A B, frobNorm_mul_le A B, frobNorm_star A,
      frobNorm_pow_le A, norm_trace_le_sqrt_mul_frobNorm A, norm_trace_mul_le_frobNorm_mul A B⟩
  · intro N X hX
    exact ⟨frobNorm_exp_sub_one_sub_le X hX, frobNorm_exp_sub_quad_le X hX⟩
  · intro N X Y hX hY
    exact ⟨frobNorm_bch_first_order X Y hX hY, frobNorm_bch_second_order X Y hX hY⟩
  · intro N hN δ hδ0 hδ X₁ X₂ X₃ X₄ hX₁ hX₂ hX₃ hX₄ hb₁ hb₂ hb₃ hb₄
    exact small_field_plaquette_expansion hN hδ0 hδ X₁ X₂ X₃ X₄ hX₁ hX₂ hX₃ hX₄ hb₁ hb₂ hb₃ hb₄

end YangMillsMassGap.Research.BalabanBlockSpin
