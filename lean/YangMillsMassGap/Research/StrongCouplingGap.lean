import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import YangMillsMassGap.Defs
import YangMillsMassGap.Programs.StrongCoupling
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LatticeAnimals
import YangMillsMassGap.Research.CharacterExpansion
import YangMillsMassGap.Research.PolymerCluster
import YangMillsMassGap.Research.MinimalSurface

/-!
# Osterwalder–Seiler Strong-Coupling Mass Gap (`YM-S02`)

This module proves the canonical V2 non-vacuous strong-coupling exponential decay theorem
`YangMillsMassGap.Programs.StrongCoupling.Stmt_OsterwalderSeilerGap` (`YM-S02`) for 4D
`SU(N)` Wilson lattice gauge theory (`N ≥ 2`) on arbitrary finite symmetric boxes `Λ` and
bi-invariant Borel Haar probability measures `μHaar`:

1. **Duplicate-Copy Mayer Cluster Expansion**:
   Expanding `Z_{Λ, β}² · Cov_{Λ, β}(Tr U_p, Tr U_q)` into pairs `(S₁, S₂)` of ordered
   plaquette subsets in `boxOrderedPlaquettes Λ` and grouping by the augmented connected
   component `C(S₁, S₂) = connComp (insert p₀ (insert q₀ (S₁ ∪ S₂))) p₀`:
   - Every disconnected fiber (`q₀ ∉ C(S₁, S₂)`) factorizes by multi-link Haar independence
     and cancels identically to `0`.
   - Every connected fiber (`q₀ ∈ C(S₁, S₂)`) factorizes into an inner cluster covariance
     integral times `(polymerZ ... (polymerLinks C))²`.
2. **Uniform Exponential Clustering & Mass Gap**:
   Dividing by `Z_{Λ, β}²`, applying the uniform 4D Kotecký–Preiss ratio bound (`YM-KP02`),
   the connected-cluster time-diameter lower bound `n + 1 ≤ |C|` (`YM-MS02`), and the
   Klarner–Ruelle rooted lattice-animal count `≤ 80 ^ k` (`YM-A02`) yields uniform decay
   `‖Cov_{Λ, β}(Tr U_p, Tr(τ_n U)_p)‖ ≤ C · exp(-m · n)` with `m = log(β₀ / β) ≥ (1/2) log(β₀ / β)`
   for all `0 < β < β₀ = 1 / 12000`.
-/

noncomputable section

open scoped BigOperators
open YangMillsMassGap MeasureTheory
  YangMillsMassGap.Research.SUNHaar
  YangMillsMassGap.Research.LatticeAnimals
  YangMillsMassGap.Research.CharacterExpansion
  YangMillsMassGap.Research.PolymerCluster

namespace YangMillsMassGap.Research.StrongCouplingGap

/-! ## 1. Time-Shift Commutation, Continuity & Trivial Covariance Bounds -/

/-- Forward Euclidean time shift commutes with every elementary lattice step `shiftSite`. -/
lemma timeShiftSite_shiftSite (n : ℕ) (x : Site) (μ : Fin 4) :
    timeShiftSite n (shiftSite x μ) = shiftSite (timeShiftSite n x) μ := by
  funext ν
  by_cases h0 : ν = 0
  · subst h0
    simp [timeShiftSite, shiftSite]
    ring
  · simp [timeShiftSite, shiftSite, h0]

/-- Pullback by `timeShiftConfig n` shifts a plaquette holonomy to `timeShiftPlaquette n p`. -/
lemma plaquetteHolonomy_timeShiftConfig {N : ℕ} (n : ℕ) (U : GaugeConfig N) (p : Plaquette) :
    plaquetteHolonomy (timeShiftConfig n U) p = plaquetteHolonomy U (timeShiftPlaquette n p) := by
  unfold plaquetteHolonomy timeShiftConfig timeShiftPlaquette
  simp only [timeShiftSite_shiftSite]

/-- Plaquette holonomy on an extended box configuration depends only on `plaquetteBoundaryLinks p`. -/
lemma plaquetteHolonomy_depends_on_boundaryLinks {N : ℕ} (Λ : SymmetricBox) (p : Plaquette)
    (U V : FiniteBoxConfig N Λ)
    (hUV : ∀ l : Λ.boxLinks, l.1 ∈ plaquetteBoundaryLinks p → U l = V l) :
    plaquetteHolonomy (extendBoxConfig U) p = plaquetteHolonomy (extendBoxConfig V) p := by
  have hlink : ∀ l ∈ plaquetteBoundaryLinks p, extendBoxConfig U l = extendBoxConfig V l :=
    fun l hl => extendBoxConfig_eq_of_agree hUV hl
  unfold plaquetteHolonomy
  have h1 := hlink ⟨p.site, p.dir1⟩ (by simp [plaquetteBoundaryLinks])
  have h2 := hlink ⟨shiftSite p.site p.dir1, p.dir2⟩ (by simp [plaquetteBoundaryLinks])
  have h3 := hlink ⟨shiftSite p.site p.dir2, p.dir1⟩ (by simp [plaquetteBoundaryLinks])
  have h4 := hlink ⟨p.site, p.dir2⟩ (by simp [plaquetteBoundaryLinks])
  rw [h1, h2, h3, h4]

/-- Continuity of `U ↦ plaquetteHolonomy (extendBoxConfig U) p` on `FiniteBoxConfig N Λ`. -/
lemma continuous_plaquetteHolonomy_box {N : ℕ} (Λ : SymmetricBox) (p : Plaquette) :
    Continuous (fun U : FiniteBoxConfig N Λ => plaquetteHolonomy (extendBoxConfig U) p) := by
  unfold plaquetteHolonomy
  exact (((continuous_extendBoxConfig_apply Λ _).mul (continuous_extendBoxConfig_apply Λ _)).mul
    (continuous_extendBoxConfig_apply Λ _).inv).mul (continuous_extendBoxConfig_apply Λ _).inv

/-- Fundamental plaquette trace observable on `FiniteBoxConfig N Λ`. -/
def boxPlaquetteTrace {N : ℕ} (Λ : SymmetricBox) (p : Plaquette)
    (U : FiniteBoxConfig N Λ) : ℂ :=
  Matrix.trace (plaquetteHolonomy (extendBoxConfig U) p).1

lemma boxPlaquetteTrace_depends_on_boundaryLinks {N : ℕ} (Λ : SymmetricBox) (p : Plaquette)
    (U V : FiniteBoxConfig N Λ)
    (hUV : ∀ l : Λ.boxLinks, l.1 ∈ plaquetteBoundaryLinks p → U l = V l) :
    boxPlaquetteTrace Λ p U = boxPlaquetteTrace Λ p V := by
  unfold boxPlaquetteTrace
  rw [plaquetteHolonomy_depends_on_boundaryLinks Λ p U V hUV]

lemma continuous_boxPlaquetteTrace {N : ℕ} (Λ : SymmetricBox) (p : Plaquette) :
    Continuous (boxPlaquetteTrace (N := N) Λ p) :=
  (continuous_trace_sun N).comp (continuous_plaquetteHolonomy_box Λ p)

lemma norm_boxPlaquetteTrace_le {N : ℕ} (Λ : SymmetricBox) (p : Plaquette)
    (U : FiniteBoxConfig N Λ) :
    ‖boxPlaquetteTrace Λ p U‖ ≤ (N : ℝ) :=
  norm_trace_le_dim (plaquetteHolonomy (extendBoxConfig U) p)

/-- Continuity of the finite-volume Wilson Boltzmann weight `boxWilsonWeight β Λ`. -/
lemma continuous_boxWilsonWeight {N : ℕ} (Λ : SymmetricBox) (β : ℝ) :
    Continuous (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U) := by
  unfold boxWilsonWeight wilsonAction wilsonPlaquetteDensity
  refine Real.continuous_exp.comp (Continuous.neg (continuous_const.mul ?_))
  refine continuous_finsetSum Λ.boxPlaquettes fun p _ => ?_
  exact continuous_const.sub
    (continuous_const.mul (Complex.continuous_re.comp (continuous_boxPlaquetteTrace Λ p)))

/-- Strict positivity of the finite-volume Wilson partition function for any Borel probability
    measure `μHaar` on `SU(N)` (`1 ≤ N`, `0 ≤ β`). -/
theorem boxWilsonPartitionFn_pos {N : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) :
    0 < boxWilsonPartitionFn μHaar β Λ := by
  unfold boxWilsonPartitionFn
  have hlow : ∀ U : FiniteBoxConfig N Λ,
      Real.exp (-(2 * β * (Λ.boxPlaquettes.card : ℝ))) ≤ boxWilsonWeight β Λ U := by
    intro U
    unfold boxWilsonWeight wilsonAction
    refine Real.exp_le_exp.mpr ?_
    have hsum :
        ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p ≤
          2 * (Λ.boxPlaquettes.card : ℝ) := by
      calc ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (extendBoxConfig U) p
          ≤ ∑ _p ∈ Λ.boxPlaquettes, (2 : ℝ) :=
            Finset.sum_le_sum fun p _ =>
              (singlePlaquetteDensity_bounds hN (plaquetteHolonomy (extendBoxConfig U) p)).2
        _ = 2 * (Λ.boxPlaquettes.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    nlinarith
  have hint_w : Integrable (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U)
      (Measure.pi (fun _ : Λ.boxLinks => μHaar)) :=
    (continuous_boxWilsonWeight Λ β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle :
      ∫ _U : FiniteBoxConfig N Λ, Real.exp (-(2 * β * (Λ.boxPlaquettes.card : ℝ)))
        ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) ≤
      ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U
        ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) :=
    integral_mono (integrable_const _) hint_w hlow
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Any bounded continuous observable `F` with `‖F (extendBoxConfig U)‖ ≤ M` has finite-volume
    Wilson Gibbs expectation bounded by `M`. -/
lemma norm_boxWilsonExpectation_le {N : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ) (M : ℝ)
    (hF_cont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hF_bdd : ∀ U : FiniteBoxConfig N Λ, ‖F (extendBoxConfig U)‖ ≤ M) :
    ‖boxWilsonExpectation μHaar β Λ F‖ ≤ M := by
  have hZpos : 0 < boxWilsonPartitionFn μHaar β Λ :=
    boxWilsonPartitionFn_pos hN μHaar hβ Λ
  unfold boxWilsonExpectation
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos]
  have hint_norm : Integrable
      (fun U : FiniteBoxConfig N Λ =>
        ‖(boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)‖)
      (Measure.pi (fun _ : Λ.boxLinks => μHaar)) :=
    (((Complex.continuous_ofReal.comp (continuous_boxWilsonWeight Λ β)).mul hF_cont).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable
      (fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U * M)
      (Measure.pi (fun _ : Λ.boxLinks => μHaar)) :=
    ((continuous_boxWilsonWeight Λ β).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnum :
      ‖∫ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar))‖ ≤
        boxWilsonPartitionFn μHaar β Λ * M := by
    calc ‖∫ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)
            ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar))‖
        ≤ ∫ U : FiniteBoxConfig N Λ, ‖(boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)‖
            ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) := norm_integral_le_integral_norm _
      _ ≤ ∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U * M
            ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) := by
          refine integral_mono hint_norm hint_rhs fun U => ?_
          have hwpos : 0 < boxWilsonWeight β Λ U := Real.exp_pos _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos]
          exact mul_le_mul_of_nonneg_left (hF_bdd U) hwpos.le
      _ = boxWilsonPartitionFn μHaar β Λ * M := by
          rw [integral_mul_const]
          rfl
  calc (boxWilsonPartitionFn μHaar β Λ)⁻¹ *
        ‖∫ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar))‖
      ≤ (boxWilsonPartitionFn μHaar β Λ)⁻¹ * (boxWilsonPartitionFn μHaar β Λ * M) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZpos.le)
    _ = M := by field_simp [hZpos.ne']

/-- Unconditional bound `‖Cov_{Λ, β}(Tr U_p, Tr U_q)‖ ≤ 2 N²` (handles `n = 0`). -/
theorem norm_boxWilsonCovariance_plaquette_le {N : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) (p q : Plaquette) :
    ‖boxWilsonCovariance μHaar β Λ
        (fun U => Matrix.trace (plaquetteHolonomy U p).1)
        (fun U => Matrix.trace (plaquetteHolonomy U q).1)‖ ≤
      2 * (N : ℝ) ^ 2 := by
  unfold boxWilsonCovariance
  have h1 :
      ‖boxWilsonExpectation μHaar β Λ
          (fun U => star (Matrix.trace (plaquetteHolonomy U p).1) *
            Matrix.trace (plaquetteHolonomy U q).1)‖ ≤ (N : ℝ) ^ 2 := by
    refine norm_boxWilsonExpectation_le hN μHaar hβ Λ _ ((N : ℝ) ^ 2) ?_ ?_
    · exact ((continuous_boxPlaquetteTrace Λ p).star).mul (continuous_boxPlaquetteTrace Λ q)
    · intro U
      change ‖star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U‖ ≤ (N : ℝ) ^ 2
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul (norm_boxPlaquetteTrace_le Λ p U) (norm_boxPlaquetteTrace_le Λ q U)
        (norm_nonneg _) (Nat.cast_nonneg N)
  have h2 :
      ‖boxWilsonExpectation μHaar β Λ (fun U => Matrix.trace (plaquetteHolonomy U p).1)‖ ≤
        (N : ℝ) :=
    norm_boxWilsonExpectation_le hN μHaar hβ Λ _ (N : ℝ)
      (continuous_boxPlaquetteTrace Λ p) (norm_boxPlaquetteTrace_le Λ p)
  have h3 :
      ‖boxWilsonExpectation μHaar β Λ (fun U => Matrix.trace (plaquetteHolonomy U q).1)‖ ≤
        (N : ℝ) :=
    norm_boxWilsonExpectation_le hN μHaar hβ Λ _ (N : ℝ)
      (continuous_boxPlaquetteTrace Λ q) (norm_boxPlaquetteTrace_le Λ q)
  have h23 :
      ‖star (boxWilsonExpectation μHaar β Λ (fun U => Matrix.trace (plaquetteHolonomy U p).1)) *
        boxWilsonExpectation μHaar β Λ (fun U => Matrix.trace (plaquetteHolonomy U q).1)‖ ≤
        (N : ℝ) ^ 2 := by
    rw [norm_mul, norm_star, sq]
    exact mul_le_mul h2 h3 (norm_nonneg _) (Nat.cast_nonneg N)
  calc ‖boxWilsonExpectation μHaar β Λ
          (fun U => star (Matrix.trace (plaquetteHolonomy U p).1) *
            Matrix.trace (plaquetteHolonomy U q).1) -
        star (boxWilsonExpectation μHaar β Λ (fun U => Matrix.trace (plaquetteHolonomy U p).1)) *
          boxWilsonExpectation μHaar β Λ (fun U => Matrix.trace (plaquetteHolonomy U q).1)‖
      ≤ ‖boxWilsonExpectation μHaar β Λ
          (fun U => star (Matrix.trace (plaquetteHolonomy U p).1) *
            Matrix.trace (plaquetteHolonomy U q).1)‖ +
        ‖star (boxWilsonExpectation μHaar β Λ (fun U => Matrix.trace (plaquetteHolonomy U p).1)) *
          boxWilsonExpectation μHaar β Λ (fun U => Matrix.trace (plaquetteHolonomy U q).1)‖ :=
        norm_sub_le _ _
    _ ≤ (N : ℝ) ^ 2 + (N : ℝ) ^ 2 := add_le_add h1 h23
    _ = 2 * (N : ℝ) ^ 2 := by ring


/-! ## 2. Duplicate-Copy Mayer Double-Sum Representation -/

/-- Product of Mayer plaquette activities over a finite set `S` of ordered plaquettes. -/
def mayerProd {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (S : Finset OrderedPlaquette)
    (U : FiniteBoxConfig N Λ) : ℂ :=
  ∏ r ∈ S, (mayerActivity β r.1 (extendBoxConfig U) : ℂ)

lemma continuous_mayerProd {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (S : Finset OrderedPlaquette) :
    Continuous (mayerProd (N := N) β Λ S) :=
  continuous_finsetProd S fun r _ =>
    Complex.continuous_ofReal.comp (continuous_mayerActivity_box Λ β r.1)

lemma mayerProd_depends_on_polymerLinks {N : ℕ} (Λ : SymmetricBox) (β : ℝ)
    (S : Finset OrderedPlaquette) (U V : FiniteBoxConfig N Λ)
    (hUV : ∀ l : Λ.boxLinks, l.1 ∈ polymerLinks S → U l = V l) :
    mayerProd β Λ S U = mayerProd β Λ S V :=
  prod_mayerActivity_depends_on_polymerLinks Λ β S U V hUV

lemma norm_mayerProd_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox)
    (S : Finset OrderedPlaquette) (U : FiniteBoxConfig N Λ) :
    ‖mayerProd β Λ S U‖ ≤ (2 * β) ^ S.card := by
  unfold mayerProd
  rw [norm_prod]
  have hle : ∀ s : Finset OrderedPlaquette,
      ∏ r ∈ s, ‖(mayerActivity β r.1 (extendBoxConfig U) : ℂ)‖ ≤ ∏ _r ∈ s, (2 * β) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s' hr ih =>
      rw [Finset.prod_insert hr, Finset.prod_insert hr]
      refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_mayerActivity_le hN hβ r.1 (extendBoxConfig U)
  calc ∏ r ∈ S, ‖(mayerActivity β r.1 (extendBoxConfig U) : ℂ)‖
      ≤ ∏ _r ∈ S, (2 * β) := hle S
    _ = (2 * β) ^ S.card := by rw [Finset.prod_const]

/-- Reindexed finite-volume Mayer expansion over `(boxOrderedPlaquettes Λ).powerset`. -/
lemma boxWilsonWeight_eq_sum_mayerProd {N : ℕ} (Λ : SymmetricBox) (β : ℝ)
    (U : FiniteBoxConfig N Λ) :
    (boxWilsonWeight β Λ U : ℂ) =
      ∑ S ∈ (boxOrderedPlaquettes Λ).powerset, mayerProd β Λ S U := by
  rw [boxWilsonWeight_eq_mayer_expansion Λ β U]
  push_cast
  symm
  refine Finset.sum_nbij (fun T => T.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨q, hqT, rfl⟩
    exact (mem_boxOrderedPlaquettes Λ q).mp (hT hqT)
  · intro T₁ _ T₂ _ heq
    dsimp only at heq
    ext q
    have hmem : q.1 ∈ T₁.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
        q.1 ∈ T₂.map ⟨Subtype.val, Subtype.val_injective⟩ := by rw [heq]
    simpa [Finset.mem_map] using hmem
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powerset] at hS
    let T : Finset OrderedPlaquette :=
      S.attach.map
        ⟨fun ⟨p, hp⟩ => ⟨p, isOrderedPlaquette_of_mem_boxPlaquettes Λ (hS hp)⟩,
         fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
    refine ⟨T, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powerset]
      intro q hq
      rcases Finset.mem_map.mp hq with ⟨⟨p, hp⟩, _, rfl⟩
      exact (mem_boxOrderedPlaquettes Λ _).mpr (hS hp)
    · ext p
      simp only [T, Finset.mem_map, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
        exact hq
      · intro hp
        exact ⟨⟨p, isOrderedPlaquette_of_mem_boxPlaquettes Λ (hS hp)⟩, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
  · intro T _
    unfold mayerProd
    rw [Finset.prod_map]
    rfl

/-- Elementary Mayer integrals `I₁`, `I_F`, `I_G`, `I_FG` over `FiniteBoxConfig N Λ`. -/
def intI1 {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    (β : ℝ) (Λ : SymmetricBox) (S : Finset OrderedPlaquette) : ℂ :=
  ∫ U : FiniteBoxConfig N Λ, mayerProd β Λ S U
    ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar))

def intIF {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    (β : ℝ) (Λ : SymmetricBox) (p : Plaquette) (S : Finset OrderedPlaquette) : ℂ :=
  ∫ U : FiniteBoxConfig N Λ, mayerProd β Λ S U * star (boxPlaquetteTrace Λ p U)
    ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar))

def intIG {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    (β : ℝ) (Λ : SymmetricBox) (q : Plaquette) (S : Finset OrderedPlaquette) : ℂ :=
  ∫ U : FiniteBoxConfig N Λ, mayerProd β Λ S U * boxPlaquetteTrace Λ q U
    ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar))

def intIFG {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    (β : ℝ) (Λ : SymmetricBox) (p q : Plaquette) (S : Finset OrderedPlaquette) : ℂ :=
  ∫ U : FiniteBoxConfig N Λ,
    mayerProd β Λ S U * (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U)
    ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar))

/-- Duplicate-copy covariance summand for a pair `(S₁, S₂)` of ordered plaquette subsets. -/
def covTerm {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    (β : ℝ) (Λ : SymmetricBox) (p q : Plaquette)
    (x : Finset OrderedPlaquette × Finset OrderedPlaquette) : ℂ :=
  intIFG μHaar β Λ p q x.1 * intI1 μHaar β Λ x.2 -
  intIF μHaar β Λ p x.1 * intIG μHaar β Λ q x.2

lemma intI1_eq_boxPolymerActivityOfMeasure {N : ℕ} [MeasurableSpace (SUN N)]
    (μHaar : Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox) (S : Finset OrderedPlaquette) :
    intI1 μHaar β Λ S = boxPolymerActivityOfMeasure μHaar β Λ S := rfl

/-- Exact duplicate-copy Mayer double-sum formula for `Z_{Λ, β}² · Cov_{Λ, β}(Tr U_p, Tr U_q)`. -/
theorem Z_sq_mul_boxWilsonCovariance_eq_double_sum {N : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) (p q : Plaquette) :
    ((boxWilsonPartitionFn μHaar β Λ : ℂ) ^ 2) *
        boxWilsonCovariance μHaar β Λ
          (fun U => Matrix.trace (plaquetteHolonomy U p).1)
          (fun U => Matrix.trace (plaquetteHolonomy U q).1) =
      ∑ x ∈ (boxOrderedPlaquettes Λ).powerset ×ˢ (boxOrderedPlaquettes Λ).powerset,
        covTerm μHaar β Λ p q x := by
  let μ := Measure.pi (fun _ : Λ.boxLinks => μHaar)
  have hZpos : 0 < boxWilsonPartitionFn μHaar β Λ :=
    boxWilsonPartitionFn_pos hN μHaar hβ Λ
  have hZne : (boxWilsonPartitionFn μHaar β Λ : ℂ) ≠ 0 := by
    exact_mod_cast hZpos.ne'
  -- Express each of the four integrals as a Mayer sum over `(boxOrderedPlaquettes Λ).powerset`.
  have hJ1 : (boxWilsonPartitionFn μHaar β Λ : ℂ) =
      ∑ S ∈ (boxOrderedPlaquettes Λ).powerset, intI1 μHaar β Λ S := by
    unfold boxWilsonPartitionFn intI1
    have hofReal :
        ((∫ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ U
            ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) : ℝ) : ℂ) =
          ∫ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U : ℂ)
            ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) :=
      (integral_ofReal (f := fun U : FiniteBoxConfig N Λ => boxWilsonWeight β Λ U)
        (μ := Measure.pi (fun _ : Λ.boxLinks => μHaar))).symm
    rw [hofReal]
    simp_rw [boxWilsonWeight_eq_sum_mayerProd Λ β]
    exact integral_finsetSum (boxOrderedPlaquettes Λ).powerset fun S _ =>
      (continuous_mayerProd β Λ S).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hJF :
      star (∫ U : FiniteBoxConfig N Λ,
          (boxWilsonWeight β Λ U : ℂ) * boxPlaquetteTrace Λ p U ∂μ) =
        ∑ S ∈ (boxOrderedPlaquettes Λ).powerset, intIF μHaar β Λ p S := by
    have hconj :
        star (∫ U : FiniteBoxConfig N Λ,
            (boxWilsonWeight β Λ U : ℂ) * boxPlaquetteTrace Λ p U ∂μ) =
          ∫ U : FiniteBoxConfig N Λ,
            (boxWilsonWeight β Λ U : ℂ) * star (boxPlaquetteTrace Λ p U) ∂μ := by
      have hcomm := (Complex.conjCLE.integral_comp_comm
        (μ := μ)
        (fun U : FiniteBoxConfig N Λ =>
          (boxWilsonWeight β Λ U : ℂ) * boxPlaquetteTrace Λ p U)).symm
      change Complex.conjCLE (∫ U : FiniteBoxConfig N Λ,
          (boxWilsonWeight β Λ U : ℂ) * boxPlaquetteTrace Λ p U ∂μ) = _
      rw [hcomm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      change star ((boxWilsonWeight β Λ U : ℂ) * boxPlaquetteTrace Λ p U) = _
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hconj]
    have hfun : ∀ U : FiniteBoxConfig N Λ,
        (boxWilsonWeight β Λ U : ℂ) * star (boxPlaquetteTrace Λ p U) =
          ∑ S ∈ (boxOrderedPlaquettes Λ).powerset,
            mayerProd β Λ S U * star (boxPlaquetteTrace Λ p U) := by
      intro U
      rw [boxWilsonWeight_eq_sum_mayerProd Λ β U, Finset.sum_mul]
    simp_rw [hfun]
    exact integral_finsetSum (boxOrderedPlaquettes Λ).powerset fun S _ =>
      ((continuous_mayerProd β Λ S).mul (continuous_boxPlaquetteTrace Λ p).star).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hJG :
      (∫ U : FiniteBoxConfig N Λ,
          (boxWilsonWeight β Λ U : ℂ) * boxPlaquetteTrace Λ q U ∂μ) =
        ∑ S ∈ (boxOrderedPlaquettes Λ).powerset, intIG μHaar β Λ q S := by
    have hfun : ∀ U : FiniteBoxConfig N Λ,
        (boxWilsonWeight β Λ U : ℂ) * boxPlaquetteTrace Λ q U =
          ∑ S ∈ (boxOrderedPlaquettes Λ).powerset,
            mayerProd β Λ S U * boxPlaquetteTrace Λ q U := by
      intro U
      rw [boxWilsonWeight_eq_sum_mayerProd Λ β U, Finset.sum_mul]
    simp_rw [hfun]
    exact integral_finsetSum (boxOrderedPlaquettes Λ).powerset fun S _ =>
      ((continuous_mayerProd β Λ S).mul (continuous_boxPlaquetteTrace Λ q)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hJFG :
      (∫ U : FiniteBoxConfig N Λ,
          (boxWilsonWeight β Λ U : ℂ) *
            (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U) ∂μ) =
        ∑ S ∈ (boxOrderedPlaquettes Λ).powerset, intIFG μHaar β Λ p q S := by
    have hfun : ∀ U : FiniteBoxConfig N Λ,
        (boxWilsonWeight β Λ U : ℂ) *
            (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U) =
          ∑ S ∈ (boxOrderedPlaquettes Λ).powerset,
            mayerProd β Λ S U * (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U) := by
      intro U
      rw [boxWilsonWeight_eq_sum_mayerProd Λ β U, Finset.sum_mul]
    simp_rw [hfun]
    exact integral_finsetSum (boxOrderedPlaquettes Λ).powerset fun S _ =>
      ((continuous_mayerProd β Λ S).mul
        ((continuous_boxPlaquetteTrace Λ p).star.mul (continuous_boxPlaquetteTrace Λ q))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hstar_inv :
      star ((boxWilsonPartitionFn μHaar β Λ : ℂ)⁻¹) = (boxWilsonPartitionFn μHaar β Λ : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hdiv_alg : ∀ (z a b c : ℂ), z ≠ 0 →
      z ^ 2 * (z⁻¹ * a - (z⁻¹ * b) * (z⁻¹ * c)) = a * z - b * c := by
    intro z a b c hz
    field_simp [hz]
  have halg :
      ((boxWilsonPartitionFn μHaar β Λ : ℂ) ^ 2) *
          boxWilsonCovariance μHaar β Λ
            (fun U => Matrix.trace (plaquetteHolonomy U p).1)
            (fun U => Matrix.trace (plaquetteHolonomy U q).1) =
        (∑ S ∈ (boxOrderedPlaquettes Λ).powerset, intIFG μHaar β Λ p q S) *
          (∑ S ∈ (boxOrderedPlaquettes Λ).powerset, intI1 μHaar β Λ S) -
        (∑ S ∈ (boxOrderedPlaquettes Λ).powerset, intIF μHaar β Λ p S) *
          (∑ S ∈ (boxOrderedPlaquettes Λ).powerset, intIG μHaar β Λ q S) := by
    unfold boxWilsonCovariance boxWilsonExpectation
    change ((boxWilsonPartitionFn μHaar β Λ : ℂ) ^ 2) *
        (((boxWilsonPartitionFn μHaar β Λ : ℂ)⁻¹ *
            ∫ U : FiniteBoxConfig N Λ,
              (boxWilsonWeight β Λ U : ℂ) *
                (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U) ∂μ) -
          star ((boxWilsonPartitionFn μHaar β Λ : ℂ)⁻¹ *
            ∫ U : FiniteBoxConfig N Λ,
              (boxWilsonWeight β Λ U : ℂ) * boxPlaquetteTrace Λ p U ∂μ) *
          ((boxWilsonPartitionFn μHaar β Λ : ℂ)⁻¹ *
            ∫ U : FiniteBoxConfig N Λ,
              (boxWilsonWeight β Λ U : ℂ) * boxPlaquetteTrace Λ q U ∂μ)) = _
    rw [star_mul', hstar_inv, hJFG, hJF, hJG]
    rw [hdiv_alg _ _ _ _ hZne, hJ1]
  rw [halg, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
    ← Finset.sum_sub_distrib]
  rfl


/-! ## 3. Multi-Link Haar Factorization for Mayer Integrals -/

lemma disjoint_of_disjoint_polymerLinks {A B : Finset OrderedPlaquette}
    (h : Disjoint (polymerLinks A) (polymerLinks B)) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro r hrA hrB
  have hl : (⟨r.1.site, r.1.dir1⟩ : Link) ∈ plaquetteBoundaryLinks r.1 := by
    simp [plaquetteBoundaryLinks]
  exact (Finset.disjoint_left.mp h)
    (Finset.mem_biUnion.mpr ⟨r, hrA, hl⟩)
    (Finset.mem_biUnion.mpr ⟨r, hrB, hl⟩)

lemma mayerProd_union_of_disjoint_polymerLinks {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    {A T : Finset OrderedPlaquette} (h : Disjoint (polymerLinks A) (polymerLinks T))
    (U : FiniteBoxConfig N Λ) :
    mayerProd β Λ (A ∪ T) U = mayerProd β Λ A U * mayerProd β Λ T U := by
  unfold mayerProd
  exact Finset.prod_union (disjoint_of_disjoint_polymerLinks h)

lemma intI1_union {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    [IsProbabilityMeasure μHaar] (β : ℝ) (Λ : SymmetricBox)
    {A T : Finset OrderedPlaquette}
    (hdisj : Disjoint (polymerLinks A) (polymerLinks T)) :
    intI1 μHaar β Λ (A ∪ T) = intI1 μHaar β Λ A * intI1 μHaar β Λ T := by
  unfold intI1
  simp_rw [mayerProd_union_of_disjoint_polymerLinks β Λ hdisj]
  exact integral_mul_of_disjoint_link_support_of_measure μHaar Λ
    (polymerLinks A) (polymerLinks T) hdisj
    (mayerProd β Λ A) (mayerProd β Λ T)
    (prod_mayerActivity_depends_on_polymerLinks Λ β A)
    (prod_mayerActivity_depends_on_polymerLinks Λ β T)

lemma intIF_union {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    [IsProbabilityMeasure μHaar] (β : ℝ) (Λ : SymmetricBox) (p : Plaquette)
    {A T : Finset OrderedPlaquette}
    (hdisj : Disjoint (polymerLinks A ∪ plaquetteBoundaryLinks p) (polymerLinks T)) :
    intIF μHaar β Λ p (A ∪ T) = intIF μHaar β Λ p A * intI1 μHaar β Λ T := by
  have hAT : Disjoint (polymerLinks A) (polymerLinks T) :=
    hdisj.mono_left Finset.subset_union_left
  unfold intIF intI1
  have hfun : ∀ U : FiniteBoxConfig N Λ,
      mayerProd β Λ (A ∪ T) U * star (boxPlaquetteTrace Λ p U) =
        (mayerProd β Λ A U * star (boxPlaquetteTrace Λ p U)) * mayerProd β Λ T U := by
    intro U
    rw [mayerProd_union_of_disjoint_polymerLinks β Λ hAT]
    ring
  simp_rw [hfun]
  refine integral_mul_of_disjoint_link_support_of_measure μHaar Λ
    (polymerLinks A ∪ plaquetteBoundaryLinks p) (polymerLinks T) hdisj
    (fun U => mayerProd β Λ A U * star (boxPlaquetteTrace Λ p U))
    (mayerProd β Λ T) ?_ (prod_mayerActivity_depends_on_polymerLinks Λ β T)
  intro U V hUV
  rw [mayerProd_depends_on_polymerLinks Λ β A U V
        (fun l hl => hUV l (Finset.mem_union_left _ hl)),
      boxPlaquetteTrace_depends_on_boundaryLinks Λ p U V
        (fun l hl => hUV l (Finset.mem_union_right _ hl))]

lemma intIG_union_left {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    [IsProbabilityMeasure μHaar] (β : ℝ) (Λ : SymmetricBox) (q : Plaquette)
    {A T : Finset OrderedPlaquette}
    (hdisj : Disjoint (polymerLinks A ∪ plaquetteBoundaryLinks q) (polymerLinks T)) :
    intIG μHaar β Λ q (A ∪ T) = intIG μHaar β Λ q A * intI1 μHaar β Λ T := by
  have hAT : Disjoint (polymerLinks A) (polymerLinks T) :=
    hdisj.mono_left Finset.subset_union_left
  unfold intIG intI1
  have hfun : ∀ U : FiniteBoxConfig N Λ,
      mayerProd β Λ (A ∪ T) U * boxPlaquetteTrace Λ q U =
        (mayerProd β Λ A U * boxPlaquetteTrace Λ q U) * mayerProd β Λ T U := by
    intro U
    rw [mayerProd_union_of_disjoint_polymerLinks β Λ hAT]
    ring
  simp_rw [hfun]
  refine integral_mul_of_disjoint_link_support_of_measure μHaar Λ
    (polymerLinks A ∪ plaquetteBoundaryLinks q) (polymerLinks T) hdisj
    (fun U => mayerProd β Λ A U * boxPlaquetteTrace Λ q U)
    (mayerProd β Λ T) ?_ (prod_mayerActivity_depends_on_polymerLinks Λ β T)
  intro U V hUV
  rw [mayerProd_depends_on_polymerLinks Λ β A U V
        (fun l hl => hUV l (Finset.mem_union_left _ hl)),
      boxPlaquetteTrace_depends_on_boundaryLinks Λ q U V
        (fun l hl => hUV l (Finset.mem_union_right _ hl))]

lemma intIG_union_right {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    [IsProbabilityMeasure μHaar] (β : ℝ) (Λ : SymmetricBox) (q : Plaquette)
    {A T : Finset OrderedPlaquette}
    (hdisj : Disjoint (polymerLinks A) (polymerLinks T ∪ plaquetteBoundaryLinks q)) :
    intIG μHaar β Λ q (A ∪ T) = intI1 μHaar β Λ A * intIG μHaar β Λ q T := by
  have hAT : Disjoint (polymerLinks A) (polymerLinks T) :=
    hdisj.mono_right Finset.subset_union_left
  unfold intIG intI1
  have hfun : ∀ U : FiniteBoxConfig N Λ,
      mayerProd β Λ (A ∪ T) U * boxPlaquetteTrace Λ q U =
        mayerProd β Λ A U * (mayerProd β Λ T U * boxPlaquetteTrace Λ q U) := by
    intro U
    rw [mayerProd_union_of_disjoint_polymerLinks β Λ hAT]
    ring
  simp_rw [hfun]
  refine integral_mul_of_disjoint_link_support_of_measure μHaar Λ
    (polymerLinks A) (polymerLinks T ∪ plaquetteBoundaryLinks q) hdisj
    (mayerProd β Λ A)
    (fun U => mayerProd β Λ T U * boxPlaquetteTrace Λ q U)
    (prod_mayerActivity_depends_on_polymerLinks Λ β A) ?_
  intro U V hUV
  rw [mayerProd_depends_on_polymerLinks Λ β T U V
        (fun l hl => hUV l (Finset.mem_union_left _ hl)),
      boxPlaquetteTrace_depends_on_boundaryLinks Λ q U V
        (fun l hl => hUV l (Finset.mem_union_right _ hl))]

lemma intIFG_union_same {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    [IsProbabilityMeasure μHaar] (β : ℝ) (Λ : SymmetricBox) (p q : Plaquette)
    {A T : Finset OrderedPlaquette}
    (hdisj : Disjoint
      (polymerLinks A ∪ plaquetteBoundaryLinks p ∪ plaquetteBoundaryLinks q)
      (polymerLinks T)) :
    intIFG μHaar β Λ p q (A ∪ T) = intIFG μHaar β Λ p q A * intI1 μHaar β Λ T := by
  have hAT : Disjoint (polymerLinks A) (polymerLinks T) :=
    hdisj.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)
  unfold intIFG intI1
  have hfun : ∀ U : FiniteBoxConfig N Λ,
      mayerProd β Λ (A ∪ T) U * (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U) =
        (mayerProd β Λ A U * (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U)) *
          mayerProd β Λ T U := by
    intro U
    rw [mayerProd_union_of_disjoint_polymerLinks β Λ hAT]
    ring
  simp_rw [hfun]
  refine integral_mul_of_disjoint_link_support_of_measure μHaar Λ
    (polymerLinks A ∪ plaquetteBoundaryLinks p ∪ plaquetteBoundaryLinks q)
    (polymerLinks T) hdisj
    (fun U => mayerProd β Λ A U * (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U))
    (mayerProd β Λ T) ?_ (prod_mayerActivity_depends_on_polymerLinks Λ β T)
  intro U V hUV
  rw [mayerProd_depends_on_polymerLinks Λ β A U V
        (fun l hl => hUV l (Finset.mem_union_left _ (Finset.mem_union_left _ hl))),
      boxPlaquetteTrace_depends_on_boundaryLinks Λ p U V
        (fun l hl => hUV l (Finset.mem_union_left _ (Finset.mem_union_right _ hl))),
      boxPlaquetteTrace_depends_on_boundaryLinks Λ q U V
        (fun l hl => hUV l (Finset.mem_union_right _ hl))]

lemma intIFG_union_split {N : ℕ} [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N))
    [IsProbabilityMeasure μHaar] (β : ℝ) (Λ : SymmetricBox) (p q : Plaquette)
    {A T : Finset OrderedPlaquette}
    (hdisj : Disjoint
      (polymerLinks A ∪ plaquetteBoundaryLinks p)
      (polymerLinks T ∪ plaquetteBoundaryLinks q)) :
    intIFG μHaar β Λ p q (A ∪ T) = intIF μHaar β Λ p A * intIG μHaar β Λ q T := by
  have hAT : Disjoint (polymerLinks A) (polymerLinks T) :=
    (hdisj.mono_left Finset.subset_union_left).mono_right Finset.subset_union_left
  unfold intIFG intIF intIG
  have hfun : ∀ U : FiniteBoxConfig N Λ,
      mayerProd β Λ (A ∪ T) U * (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U) =
        (mayerProd β Λ A U * star (boxPlaquetteTrace Λ p U)) *
          (mayerProd β Λ T U * boxPlaquetteTrace Λ q U) := by
    intro U
    rw [mayerProd_union_of_disjoint_polymerLinks β Λ hAT]
    ring
  simp_rw [hfun]
  refine integral_mul_of_disjoint_link_support_of_measure μHaar Λ
    (polymerLinks A ∪ plaquetteBoundaryLinks p)
    (polymerLinks T ∪ plaquetteBoundaryLinks q) hdisj
    (fun U => mayerProd β Λ A U * star (boxPlaquetteTrace Λ p U))
    (fun U => mayerProd β Λ T U * boxPlaquetteTrace Λ q U) ?_ ?_
  · intro U V hUV
    rw [mayerProd_depends_on_polymerLinks Λ β A U V
          (fun l hl => hUV l (Finset.mem_union_left _ hl)),
        boxPlaquetteTrace_depends_on_boundaryLinks Λ p U V
          (fun l hl => hUV l (Finset.mem_union_right _ hl))]
  · intro U V hUV
    rw [mayerProd_depends_on_polymerLinks Λ β T U V
          (fun l hl => hUV l (Finset.mem_union_left _ hl)),
        boxPlaquetteTrace_depends_on_boundaryLinks Λ q U V
          (fun l hl => hUV l (Finset.mem_union_right _ hl))]


/-! ## 4. Augmented Connected-Component Splitting & Exact Cancellation -/

/-- The augmented connected component of `p₀` inside `insert p₀ (insert q₀ (x.1 ∪ x.2))`. -/
def pairCluster (p₀ q₀ : OrderedPlaquette)
    (x : Finset OrderedPlaquette × Finset OrderedPlaquette) : Finset OrderedPlaquette :=
  connComp orderedPlaquetteAdj (insert p₀ (insert q₀ (x.1 ∪ x.2))) p₀

/-- Pairs `(A₁, A₂)` of subsets of `C` covering every plaquette of `C` except possibly `p₀, q₀`. -/
def innerPairs (p₀ q₀ : OrderedPlaquette) (C : Finset OrderedPlaquette) :
    Finset (Finset OrderedPlaquette × Finset OrderedPlaquette) :=
  (C.powerset ×ˢ C.powerset).filter (fun A => (C.erase p₀).erase q₀ ⊆ A.1 ∪ A.2)

/-- Any element `r ∈ S` outside `connComp orderedPlaquetteAdj S v` has boundary links disjoint
    from `polymerLinks (connComp orderedPlaquetteAdj S v)`. -/
lemma connComp_disjoint_boundaryLinks {S : Finset OrderedPlaquette} {v r : OrderedPlaquette}
    (hrS : r ∈ S) (hrNot : r ∉ connComp orderedPlaquetteAdj S v) :
    Disjoint (plaquetteBoundaryLinks r.1) (polymerLinks (connComp orderedPlaquetteAdj S v)) := by
  rw [Finset.disjoint_left]
  intro l hlr hlC
  obtain ⟨w, hwC, hlw⟩ := Finset.mem_biUnion.mp hlC
  have hw' := (mem_connComp orderedPlaquetteAdj S v w).mp hwC
  have hrw : r ≠ w := fun h => hrNot (h ▸ hwC)
  have hadj : r ∈ orderedPlaquetteAdj w :=
    (mem_orderedPlaquetteAdj w r).mpr ⟨hrw, ⟨l, Finset.mem_inter.mpr ⟨hlw, hlr⟩⟩⟩
  have hrC : r ∈ connComp orderedPlaquetteAdj S v :=
    (mem_connComp orderedPlaquetteAdj S v r).mpr
      ⟨hrS, Relation.ReflTransGen.tail hw'.2 ⟨hw'.1, hrS, hadj⟩⟩
  exact hrNot hrC

/-- If a connected cluster `C ⊆ S` contains `v` and shares no boundary link with any element
    of `S \ C`, then `connComp orderedPlaquetteAdj S v = C`. -/
lemma connComp_eq_of_subset_and_disjoint {C S : Finset OrderedPlaquette} {v : OrderedPlaquette}
    (hconn : IsConnectedCluster orderedPlaquetteAdj C) (hv : v ∈ C) (hCS : C ⊆ S)
    (hbdry : ∀ r ∈ S, r ∉ C → Disjoint (plaquetteBoundaryLinks r.1) (polymerLinks C)) :
    connComp orderedPlaquetteAdj S v = C := by
  ext w
  rw [mem_connComp]
  constructor
  · rintro ⟨_, hpath⟩
    induction hpath with
    | refl => exact hv
    | @tail b c _ hbc ih =>
      have hbC : b ∈ C := ih hbc.1
      by_contra hcNot
      have hdisj := hbdry c hbc.2.1 hcNot
      obtain ⟨l, hl⟩ := ((mem_orderedPlaquetteAdj b c).mp hbc.2.2).2
      rcases Finset.mem_inter.mp hl with ⟨hlb, hlc⟩
      exact (Finset.disjoint_left.mp hdisj) hlc (Finset.mem_biUnion.mpr ⟨b, hbC, hlb⟩)
  · intro hwC
    refine ⟨hCS hwC, ?_⟩
    have hpath := hconn.2 v hv w hwC
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact Relation.ReflTransGen.tail (ih hbc.1) ⟨hCS hbc.1, hCS hbc.2.1, hbc.2.2⟩

lemma union_inter_sdiff_of_disjoint_polymerLinks {A C T : Finset OrderedPlaquette}
    (hAC : A ⊆ C) (hdisj : Disjoint (polymerLinks T) (polymerLinks C)) :
    (A ∪ T) ∩ C = A ∧ (A ∪ T) \ C = T := by
  have hCT : Disjoint C T := (disjoint_of_disjoint_polymerLinks hdisj).symm
  constructor
  · ext r
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hrA | hrT, hrC⟩
      · exact hrA
      · exact absurd hrT (Finset.disjoint_left.mp hCT hrC)
    · intro hrA
      exact ⟨Or.inl hrA, hAC hrA⟩
  · ext r
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hrA | hrT, hrNotC⟩
      · exact absurd (hAC hrA) hrNotC
      · exact hrT
    · intro hrT
      exact ⟨Or.inr hrT, fun hrC => Finset.disjoint_left.mp hCT hrC hrT⟩

lemma plaquetteBoundaryLinks_subset_polymerLinks {S : Finset OrderedPlaquette}
    {r : OrderedPlaquette} (hr : r ∈ S) :
    plaquetteBoundaryLinks r.1 ⊆ polymerLinks S :=
  Finset.subset_biUnion_of_mem (fun p : OrderedPlaquette => plaquetteBoundaryLinks p.1) hr

lemma polymerLinks_mono {A B : Finset OrderedPlaquette} (h : A ⊆ B) :
    polymerLinks A ⊆ polymerLinks B :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- All subsets of `P` whose boundary links are disjoint from `D`. -/
def disjointSubsets (P : Finset OrderedPlaquette) (D : Finset Link) :
    Finset (Finset OrderedPlaquette) :=
  P.powerset.filter (fun T => Disjoint (polymerLinks T) D)

lemma mem_disjointSubsets {P : Finset OrderedPlaquette} {D : Finset Link}
    {T : Finset OrderedPlaquette} :
    T ∈ disjointSubsets P D ↔ T ⊆ P ∧ Disjoint (polymerLinks T) D := by
  unfold disjointSubsets
  simp only [Finset.mem_filter, Finset.mem_powerset]

private lemma inter_union_sdiff_eq {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∩ t) ∪ (s \ t) = s := by
  rw [Finset.union_comm, Finset.sdiff_union_inter]

private lemma sum_product_mul {α : Type*} (s t : Finset α) (f g : α → ℂ) :
    ∑ x ∈ s ×ˢ t, f x.1 * g x.2 = (∑ a ∈ s, f a) * (∑ b ∈ t, g b) := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

private lemma disconn_fiber_sum_eq
    (P : Finset OrderedPlaquette) (p₀ q₀ : OrderedPlaquette)
    (C A₁ A₂ : Finset OrderedPlaquette)
    (hconnC : IsConnectedCluster orderedPlaquetteAdj C)
    (hCP : C ⊆ P) (hp₀C : p₀ ∈ C) (hq₀Not : q₀ ∉ C)
    (hq₀_disj : Disjoint (plaquetteBoundaryLinks q₀.1) (polymerLinks C))
    (hA₁C : A₁ ⊆ C) (hA₂C : A₂ ⊆ C) (hcover : C.erase p₀ ⊆ A₁ ∪ A₂)
    (f : Finset OrderedPlaquette × Finset OrderedPlaquette → ℂ) :
    ∑ x ∈ ((P.powerset ×ˢ P.powerset).filter (fun x => q₀ ∉ pairCluster p₀ q₀ x)).filter
        (fun x => (pairCluster p₀ q₀ x, x.1 ∩ pairCluster p₀ q₀ x, x.2 ∩ pairCluster p₀ q₀ x) =
          (C, A₁, A₂)), f x =
      ∑ T ∈ disjointSubsets P (polymerLinks C) ×ˢ disjointSubsets P (polymerLinks C),
        f (A₁ ∪ T.1, A₂ ∪ T.2) := by
  symm
  refine Finset.sum_nbij (fun T => (A₁ ∪ T.1, A₂ ∪ T.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T hT
    rcases Finset.mem_product.mp hT with ⟨hT1, hT2⟩
    rcases mem_disjointSubsets.mp hT1 with ⟨hT1P, hT1D⟩
    rcases mem_disjointSubsets.mp hT2 with ⟨hT2P, hT2D⟩
    have hpc : pairCluster p₀ q₀ (A₁ ∪ T.1, A₂ ∪ T.2) = C := by
      refine connComp_eq_of_subset_and_disjoint hconnC hp₀C ?_ ?_
      · intro r hrC
        by_cases hrp : r = p₀
        · subst hrp
          exact Finset.mem_insert_self r _
        · have hrA := hcover (Finset.mem_erase.mpr ⟨hrp, hrC⟩)
          rcases Finset.mem_union.mp hrA with h1 | h2
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_union_left _ h2)))
      · intro r hrU hrNotC
        simp only [Finset.mem_insert, Finset.mem_union] at hrU
        rcases hrU with rfl | rfl | ((hrA1 | hrT1) | (hrA2 | hrT2))
        · exact absurd hp₀C hrNotC
        · exact hq₀_disj
        · exact absurd (hA₁C hrA1) hrNotC
        · exact hT1D.mono_left (plaquetteBoundaryLinks_subset_polymerLinks hrT1)
        · exact absurd (hA₂C hrA2) hrNotC
        · exact hT2D.mono_left (plaquetteBoundaryLinks_subset_polymerLinks hrT2)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset (hA₁C.trans hCP) hT1P),
       Finset.mem_powerset.mpr (Finset.union_subset (hA₂C.trans hCP) hT2P)⟩,
      by rw [hpc]; exact hq₀Not⟩, ?_⟩
    have h1 := (union_inter_sdiff_of_disjoint_polymerLinks hA₁C hT1D).1
    have h2 := (union_inter_sdiff_of_disjoint_polymerLinks hA₂C hT2D).1
    dsimp only
    rw [hpc, h1, h2]
  · intro T hT T' hT' heq
    rw [Finset.mem_coe, Finset.mem_product] at hT hT'
    have hT1D := (mem_disjointSubsets.mp hT.1).2
    have hT2D := (mem_disjointSubsets.mp hT.2).2
    have hT1'D := (mem_disjointSubsets.mp hT'.1).2
    have hT2'D := (mem_disjointSubsets.mp hT'.2).2
    have h1 : A₁ ∪ T.1 = A₁ ∪ T'.1 := congrArg Prod.fst heq
    have h2 : A₂ ∪ T.2 = A₂ ∪ T'.2 := congrArg Prod.snd heq
    have hT1_eq : T.1 = T'.1 := by
      rw [← (union_inter_sdiff_of_disjoint_polymerLinks hA₁C hT1D).2,
          ← (union_inter_sdiff_of_disjoint_polymerLinks hA₁C hT1'D).2, h1]
    have hT2_eq : T.2 = T'.2 := by
      rw [← (union_inter_sdiff_of_disjoint_polymerLinks hA₂C hT2D).2,
          ← (union_inter_sdiff_of_disjoint_polymerLinks hA₂C hT2'D).2, h2]
    exact Prod.ext hT1_eq hT2_eq
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rcases hx with ⟨hxDis, hgx⟩
    have hx' := Finset.mem_filter.mp hxDis
    rcases Finset.mem_product.mp hx'.1 with ⟨hx1, hx2⟩
    rw [Finset.mem_powerset] at hx1 hx2
    have hpc : pairCluster p₀ q₀ x = C := congrArg Prod.fst hgx
    have hA1x : x.1 ∩ C = A₁ := by
      have h := congrArg (fun t => t.2.1) hgx
      simpa [hpc] using h
    have hA2x : x.2 ∩ C = A₂ := by
      have h := congrArg (fun t => t.2.2) hgx
      simpa [hpc] using h
    refine ⟨(x.1 \ C, x.2 \ C), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product]
      constructor
      · refine mem_disjointSubsets.mpr ⟨Finset.sdiff_subset.trans hx1, ?_⟩
        unfold polymerLinks
        rw [Finset.disjoint_biUnion_left]
        intro r hr
        rcases Finset.mem_sdiff.mp hr with ⟨hr1, hrNotC⟩
        rw [← hpc] at hrNotC ⊢
        exact connComp_disjoint_boundaryLinks
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hr1)))
          hrNotC
      · refine mem_disjointSubsets.mpr ⟨Finset.sdiff_subset.trans hx2, ?_⟩
        unfold polymerLinks
        rw [Finset.disjoint_biUnion_left]
        intro r hr
        rcases Finset.mem_sdiff.mp hr with ⟨hr2, hrNotC⟩
        rw [← hpc] at hrNotC ⊢
        exact connComp_disjoint_boundaryLinks
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hr2)))
          hrNotC
    · apply Prod.ext
      · dsimp only
        rw [← hA1x, inter_union_sdiff_eq]
      · dsimp only
        rw [← hA2x, inter_union_sdiff_eq]

private lemma conn_fiber_sum_eq
    (P : Finset OrderedPlaquette) (p₀ q₀ : OrderedPlaquette)
    (C : Finset OrderedPlaquette) (A : Finset OrderedPlaquette × Finset OrderedPlaquette)
    (hconnC : IsConnectedCluster orderedPlaquetteAdj C)
    (hCP : C ⊆ P) (hp₀C : p₀ ∈ C) (hq₀C : q₀ ∈ C)
    (hA1C : A.1 ⊆ C) (hA2C : A.2 ⊆ C) (hAcover : (C.erase p₀).erase q₀ ⊆ A.1 ∪ A.2)
    (f : Finset OrderedPlaquette × Finset OrderedPlaquette → ℂ) :
    ∑ x ∈ ((P.powerset ×ˢ P.powerset).filter (fun x => q₀ ∈ pairCluster p₀ q₀ x)).filter
        (fun x => (⟨pairCluster p₀ q₀ x, (x.1 ∩ pairCluster p₀ q₀ x, x.2 ∩ pairCluster p₀ q₀ x)⟩ :
          Sigma (fun _ : Finset OrderedPlaquette =>
            Finset OrderedPlaquette × Finset OrderedPlaquette)) = ⟨C, A⟩), f x =
      ∑ T ∈ disjointSubsets P (polymerLinks C) ×ˢ disjointSubsets P (polymerLinks C),
        f (A.1 ∪ T.1, A.2 ∪ T.2) := by
  symm
  refine Finset.sum_nbij (fun T => (A.1 ∪ T.1, A.2 ∪ T.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T hT
    rcases Finset.mem_product.mp hT with ⟨hT1, hT2⟩
    rcases mem_disjointSubsets.mp hT1 with ⟨hT1P, hT1D⟩
    rcases mem_disjointSubsets.mp hT2 with ⟨hT2P, hT2D⟩
    have hpc : pairCluster p₀ q₀ (A.1 ∪ T.1, A.2 ∪ T.2) = C := by
      refine connComp_eq_of_subset_and_disjoint hconnC hp₀C ?_ ?_
      · intro r hrC
        by_cases hrp : r = p₀
        · subst hrp
          exact Finset.mem_insert_self r _
        · by_cases hrq : r = q₀
          · subst hrq
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self r _)
          · have hrA := hAcover
              (Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hrp, hrC⟩⟩)
            rcases Finset.mem_union.mp hrA with h1 | h2
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_union_left _ h2)))
      · intro r hrU hrNotC
        simp only [Finset.mem_insert, Finset.mem_union] at hrU
        rcases hrU with rfl | rfl | ((hrA1 | hrT1) | (hrA2 | hrT2))
        · exact absurd hp₀C hrNotC
        · exact absurd hq₀C hrNotC
        · exact absurd (hA1C hrA1) hrNotC
        · exact hT1D.mono_left (plaquetteBoundaryLinks_subset_polymerLinks hrT1)
        · exact absurd (hA2C hrA2) hrNotC
        · exact hT2D.mono_left (plaquetteBoundaryLinks_subset_polymerLinks hrT2)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset (hA1C.trans hCP) hT1P),
       Finset.mem_powerset.mpr (Finset.union_subset (hA2C.trans hCP) hT2P)⟩,
      by rw [hpc]; exact hq₀C⟩, ?_⟩
    have h1 := (union_inter_sdiff_of_disjoint_polymerLinks hA1C hT1D).1
    have h2 := (union_inter_sdiff_of_disjoint_polymerLinks hA2C hT2D).1
    dsimp only
    rw [hpc, h1, h2]
  · intro T hT T' hT' heq
    rw [Finset.mem_coe, Finset.mem_product] at hT hT'
    have hT1D := (mem_disjointSubsets.mp hT.1).2
    have hT2D := (mem_disjointSubsets.mp hT.2).2
    have hT1'D := (mem_disjointSubsets.mp hT'.1).2
    have hT2'D := (mem_disjointSubsets.mp hT'.2).2
    have h1 : A.1 ∪ T.1 = A.1 ∪ T'.1 := congrArg Prod.fst heq
    have h2 : A.2 ∪ T.2 = A.2 ∪ T'.2 := congrArg Prod.snd heq
    have hT1_eq : T.1 = T'.1 := by
      rw [← (union_inter_sdiff_of_disjoint_polymerLinks hA1C hT1D).2,
          ← (union_inter_sdiff_of_disjoint_polymerLinks hA1C hT1'D).2, h1]
    have hT2_eq : T.2 = T'.2 := by
      rw [← (union_inter_sdiff_of_disjoint_polymerLinks hA2C hT2D).2,
          ← (union_inter_sdiff_of_disjoint_polymerLinks hA2C hT2'D).2, h2]
    exact Prod.ext hT1_eq hT2_eq
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rcases hx with ⟨hxConn, hgx⟩
    have hx' := Finset.mem_filter.mp hxConn
    rcases Finset.mem_product.mp hx'.1 with ⟨hx1, hx2⟩
    rw [Finset.mem_powerset] at hx1 hx2
    have hpc : pairCluster p₀ q₀ x = C := congrArg Sigma.fst hgx
    have hA_eq : (x.1 ∩ C, x.2 ∩ C) = A := by
      have h := congrArg Sigma.snd hgx
      have h' : (x.1 ∩ pairCluster p₀ q₀ x, x.2 ∩ pairCluster p₀ q₀ x) = A := by
        simpa [hpc] using h
      simpa [hpc] using h'
    have hA1x : x.1 ∩ C = A.1 := congrArg Prod.fst hA_eq
    have hA2x : x.2 ∩ C = A.2 := congrArg Prod.snd hA_eq
    refine ⟨(x.1 \ C, x.2 \ C), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product]
      constructor
      · refine mem_disjointSubsets.mpr ⟨Finset.sdiff_subset.trans hx1, ?_⟩
        unfold polymerLinks
        rw [Finset.disjoint_biUnion_left]
        intro r hr
        rcases Finset.mem_sdiff.mp hr with ⟨hr1, hrNotC⟩
        rw [← hpc] at hrNotC ⊢
        exact connComp_disjoint_boundaryLinks
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hr1)))
          hrNotC
      · refine mem_disjointSubsets.mpr ⟨Finset.sdiff_subset.trans hx2, ?_⟩
        unfold polymerLinks
        rw [Finset.disjoint_biUnion_left]
        intro r hr
        rcases Finset.mem_sdiff.mp hr with ⟨hr2, hrNotC⟩
        rw [← hpc] at hrNotC ⊢
        exact connComp_disjoint_boundaryLinks
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hr2)))
          hrNotC
    · apply Prod.ext
      · dsimp only
        rw [← hA1x, inter_union_sdiff_eq]
      · dsimp only
        rw [← hA2x, inter_union_sdiff_eq]

/-- **Exact Cancellation of All Disconnected Duplicate-Copy Pairs**:
    the sum of `covTerm` over all `(S₁, S₂)` whose augmented cluster `pairCluster p₀ q₀ (S₁, S₂)`
    does not contain `q₀` vanishes identically. -/
theorem sum_disconnected_covTerm_eq_zero {N : ℕ}
    [MeasurableSpace (SUN N)] (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    (β : ℝ) (Λ : SymmetricBox) (p₀ q₀ : OrderedPlaquette)
    (hp₀ : p₀ ∈ boxOrderedPlaquettes Λ) (hq₀ : q₀ ∈ boxOrderedPlaquettes Λ) :
    ∑ x ∈ ((boxOrderedPlaquettes Λ).powerset ×ˢ (boxOrderedPlaquettes Λ).powerset).filter
        (fun x => q₀ ∉ pairCluster p₀ q₀ x),
      covTerm μHaar β Λ p₀.1 q₀.1 x = 0 := by
  let P := boxOrderedPlaquettes Λ
  let DomDisconn := (P.powerset ×ˢ P.powerset).filter (fun x => q₀ ∉ pairCluster p₀ q₀ x)
  let g : Finset OrderedPlaquette × Finset OrderedPlaquette →
      Finset OrderedPlaquette × Finset OrderedPlaquette × Finset OrderedPlaquette :=
    fun x => (pairCluster p₀ q₀ x, x.1 ∩ pairCluster p₀ q₀ x, x.2 ∩ pairCluster p₀ q₀ x)
  rw [← Finset.sum_fiberwise_of_maps_to (s := DomDisconn) (t := DomDisconn.image g)
    (g := g) (fun x hx => Finset.mem_image_of_mem g hx)]
  refine Finset.sum_eq_zero fun triple htriple => ?_
  rcases triple with ⟨C, A₁, A₂⟩
  rcases Finset.mem_image.mp htriple with ⟨x₀, hx₀, hg₀⟩
  have hC_eq : pairCluster p₀ q₀ x₀ = C := congrArg Prod.fst hg₀
  have hA₁_eq : x₀.1 ∩ C = A₁ := by
    have h := congrArg (fun t => t.2.1) hg₀
    simpa [g, hC_eq] using h
  have hA₂_eq : x₀.2 ∩ C = A₂ := by
    have h := congrArg (fun t => t.2.2) hg₀
    simpa [g, hC_eq] using h
  have hx₀' := Finset.mem_filter.mp hx₀
  rcases Finset.mem_product.mp hx₀'.1 with ⟨hx₀1, hx₀2⟩
  rw [Finset.mem_powerset] at hx₀1 hx₀2
  have hq₀Not : q₀ ∉ C := by rw [← hC_eq]; exact hx₀'.2
  have hp₀C : p₀ ∈ C := by
    rw [← hC_eq]
    exact self_mem_connComp orderedPlaquetteAdj _ (Finset.mem_insert_self p₀ _)
  have hconnC : IsConnectedCluster orderedPlaquetteAdj C := by
    rw [← hC_eq]
    exact isConnectedCluster_connComp orderedPlaquetteAdj_symm _ (Finset.mem_insert_self p₀ _)
  have hCP : C ⊆ P := by
    rw [← hC_eq]
    refine (connComp_subset orderedPlaquetteAdj _ p₀).trans ?_
    exact Finset.insert_subset hp₀ (Finset.insert_subset hq₀ (Finset.union_subset hx₀1 hx₀2))
  have hA₁C : A₁ ⊆ C := by rw [← hA₁_eq]; exact Finset.inter_subset_right
  have hA₂C : A₂ ⊆ C := by rw [← hA₂_eq]; exact Finset.inter_subset_right
  have hq₀_disj : Disjoint (plaquetteBoundaryLinks q₀.1) (polymerLinks C) := by
    rw [← hC_eq]
    exact connComp_disjoint_boundaryLinks
      (Finset.mem_insert_of_mem (Finset.mem_insert_self q₀ _)) hx₀'.2
  have hcover : C.erase p₀ ⊆ A₁ ∪ A₂ := by
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨hrp, hrC⟩
    have hrU : r ∈ insert p₀ (insert q₀ (x₀.1 ∪ x₀.2)) := by
      rw [← hC_eq] at hrC
      exact connComp_subset orderedPlaquetteAdj _ p₀ hrC
    have hrq : r ≠ q₀ := fun h => hq₀Not (h ▸ hrC)
    simp only [Finset.mem_insert, Finset.mem_union] at hrU
    have hr12 : r ∈ x₀.1 ∨ r ∈ x₀.2 := (hrU.resolve_left hrp).resolve_left hrq
    rw [Finset.mem_union, ← hA₁_eq, ← hA₂_eq, Finset.mem_inter, Finset.mem_inter]
    rcases hr12 with h1 | h2
    · exact Or.inl ⟨h1, hrC⟩
    · exact Or.inr ⟨h2, hrC⟩
  rw [disconn_fiber_sum_eq P p₀ q₀ C A₁ A₂ hconnC hCP hp₀C hq₀Not hq₀_disj hA₁C hA₂C hcover
    (covTerm μHaar β Λ p₀.1 q₀.1)]
  have hA1_sub : polymerLinks A₁ ∪ plaquetteBoundaryLinks p₀.1 ⊆ polymerLinks C :=
    Finset.union_subset (polymerLinks_mono hA₁C) (plaquetteBoundaryLinks_subset_polymerLinks hp₀C)
  have hA2_sub : polymerLinks A₂ ⊆ polymerLinks C := polymerLinks_mono hA₂C
  have hterm : ∀ T ∈ disjointSubsets P (polymerLinks C) ×ˢ disjointSubsets P (polymerLinks C),
      covTerm μHaar β Λ p₀.1 q₀.1 (A₁ ∪ T.1, A₂ ∪ T.2) =
        intIF μHaar β Λ p₀.1 A₁ * intI1 μHaar β Λ A₂ *
          (intIG μHaar β Λ q₀.1 T.1 * intI1 μHaar β Λ T.2 -
           intI1 μHaar β Λ T.1 * intIG μHaar β Λ q₀.1 T.2) := by
    intro T hT
    rcases Finset.mem_product.mp hT with ⟨hT1, hT2⟩
    have hT1D : Disjoint (polymerLinks T.1) (polymerLinks C) := (mem_disjointSubsets.mp hT1).2
    have hT2D : Disjoint (polymerLinks T.2) (polymerLinks C) := (mem_disjointSubsets.mp hT2).2
    have h1 : Disjoint (polymerLinks A₁ ∪ plaquetteBoundaryLinks p₀.1)
        (polymerLinks T.1 ∪ plaquetteBoundaryLinks q₀.1) :=
      (Finset.disjoint_union_right.mpr ⟨hT1D.symm, hq₀_disj.symm⟩).mono_left hA1_sub
    have h2 : Disjoint (polymerLinks A₂) (polymerLinks T.2) :=
      hT2D.symm.mono_left hA2_sub
    have h3 : Disjoint (polymerLinks A₁ ∪ plaquetteBoundaryLinks p₀.1) (polymerLinks T.1) :=
      hT1D.symm.mono_left hA1_sub
    have h4 : Disjoint (polymerLinks A₂) (polymerLinks T.2 ∪ plaquetteBoundaryLinks q₀.1) :=
      (Finset.disjoint_union_right.mpr ⟨hT2D.symm, hq₀_disj.symm⟩).mono_left hA2_sub
    unfold covTerm
    dsimp only
    rw [intIFG_union_split μHaar β Λ p₀.1 q₀.1 h1,
        intI1_union μHaar β Λ h2,
        intIF_union μHaar β Λ p₀.1 h3,
        intIG_union_right μHaar β Λ q₀.1 h4]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_product_mul, sum_product_mul]
  ring

/-- **Exact Connected-Polymer Factorization of `Z_{Λ, β}² · Cov_{Λ, β}(Tr U_{p₀}, Tr U_{q₀})`**:
    after exact cancellation of all disconnected pairs, the numerator equals the sum over
    connected polymers `C ∈ boxPolymers Λ` containing both `p₀` and `q₀`, weighted by
    `(polymerZ ... (polymerLinks C))²`. -/
theorem Z_sq_mul_boxWilsonCovariance_eq_connected_sum {N : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) (p₀ q₀ : OrderedPlaquette)
    (hp₀ : p₀ ∈ boxOrderedPlaquettes Λ) (hq₀ : q₀ ∈ boxOrderedPlaquettes Λ) :
    ((boxWilsonPartitionFn μHaar β Λ : ℂ) ^ 2) *
        boxWilsonCovariance μHaar β Λ
          (fun U => Matrix.trace (plaquetteHolonomy U p₀.1).1)
          (fun U => Matrix.trace (plaquetteHolonomy U q₀.1).1) =
      ∑ C ∈ (boxPolymers Λ).filter (fun C => p₀ ∈ C ∧ q₀ ∈ C),
        (∑ A ∈ innerPairs p₀ q₀ C, covTerm μHaar β Λ p₀.1 q₀.1 A) *
          (polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ)
            (polymerLinks C)) ^ 2 := by
  let P := boxOrderedPlaquettes Λ
  let Dom := P.powerset ×ˢ P.powerset
  let DomConn := Dom.filter (fun x => q₀ ∈ pairCluster p₀ q₀ x)
  rw [Z_sq_mul_boxWilsonCovariance_eq_double_sum hN μHaar hβ Λ p₀.1 q₀.1]
  rw [← Finset.sum_filter_add_sum_filter_not Dom (fun x => q₀ ∈ pairCluster p₀ q₀ x),
    sum_disconnected_covTerm_eq_zero μHaar β Λ p₀ q₀ hp₀ hq₀, add_zero]
  let ConnPol := (boxPolymers Λ).filter (fun C => p₀ ∈ C ∧ q₀ ∈ C)
  let Targ := ConnPol.sigma (innerPairs p₀ q₀)
  let gConn : Finset OrderedPlaquette × Finset OrderedPlaquette →
      Sigma (fun _ : Finset OrderedPlaquette =>
        Finset OrderedPlaquette × Finset OrderedPlaquette) :=
    fun x => ⟨pairCluster p₀ q₀ x, (x.1 ∩ pairCluster p₀ q₀ x, x.2 ∩ pairCluster p₀ q₀ x)⟩
  have hmaps : ∀ x ∈ DomConn, gConn x ∈ Targ := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    rcases Finset.mem_product.mp hx'.1 with ⟨hx1, hx2⟩
    rw [Finset.mem_powerset] at hx1 hx2
    set C := pairCluster p₀ q₀ x
    have hp₀C : p₀ ∈ C :=
      self_mem_connComp orderedPlaquetteAdj _ (Finset.mem_insert_self p₀ _)
    have hq₀C : q₀ ∈ C := hx'.2
    have hconnC : IsConnectedCluster orderedPlaquetteAdj C :=
      isConnectedCluster_connComp orderedPlaquetteAdj_symm _ (Finset.mem_insert_self p₀ _)
    have hCP : C ⊆ P :=
      (connComp_subset orderedPlaquetteAdj _ p₀).trans
        (Finset.insert_subset hp₀ (Finset.insert_subset hq₀ (Finset.union_subset hx1 hx2)))
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨(mem_boxPolymers Λ C).mpr ⟨hCP, hconnC⟩, hp₀C, hq₀C⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
       Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨hrq, hr1⟩
    rcases Finset.mem_erase.mp hr1 with ⟨hrp, hrC⟩
    have hrU : r ∈ insert p₀ (insert q₀ (x.1 ∪ x.2)) :=
      connComp_subset orderedPlaquetteAdj _ p₀ hrC
    simp only [Finset.mem_insert, Finset.mem_union] at hrU
    have hr12 : r ∈ x.1 ∨ r ∈ x.2 := (hrU.resolve_left hrp).resolve_left hrq
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
    rcases hr12 with h1 | h2
    · exact Or.inl ⟨h1, hrC⟩
    · exact Or.inr ⟨h2, hrC⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := DomConn) (t := Targ) (g := gConn) hmaps]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun C hC => ?_
  rcases Finset.mem_filter.mp hC with ⟨hCpol, hp₀C, hq₀C⟩
  rcases (mem_boxPolymers Λ C).mp hCpol with ⟨hCP, hconnC⟩
  have hZ_D :
      polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ)
          (polymerLinks C) =
        ∑ T ∈ disjointSubsets P (polymerLinks C), intI1 μHaar β Λ T :=
    polymerZ_eq_sum_powerset_disjoint_of_measure μHaar β Λ (polymerLinks C)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA => ?_
  rcases Finset.mem_filter.mp hA with ⟨hApow, hAcover⟩
  rcases Finset.mem_product.mp hApow with ⟨hA1C, hA2C⟩
  rw [Finset.mem_powerset] at hA1C hA2C
  rw [conn_fiber_sum_eq P p₀ q₀ C A hconnC hCP hp₀C hq₀C hA1C hA2C hAcover
    (covTerm μHaar β Λ p₀.1 q₀.1), hZ_D]
  have hA1_sub :
      polymerLinks A.1 ∪ plaquetteBoundaryLinks p₀.1 ∪ plaquetteBoundaryLinks q₀.1 ⊆
        polymerLinks C :=
    Finset.union_subset
      (Finset.union_subset
        (polymerLinks_mono hA1C)
        (plaquetteBoundaryLinks_subset_polymerLinks hp₀C))
      (plaquetteBoundaryLinks_subset_polymerLinks hq₀C)
  have hA1p_sub : polymerLinks A.1 ∪ plaquetteBoundaryLinks p₀.1 ⊆ polymerLinks C :=
    Finset.subset_union_left.trans hA1_sub
  have hA2q_sub : polymerLinks A.2 ∪ plaquetteBoundaryLinks q₀.1 ⊆ polymerLinks C :=
    Finset.union_subset
      (polymerLinks_mono hA2C)
      (plaquetteBoundaryLinks_subset_polymerLinks hq₀C)
  have hA2_sub : polymerLinks A.2 ⊆ polymerLinks C :=
    Finset.subset_union_left.trans hA2q_sub
  have hterm : ∀ T ∈ disjointSubsets P (polymerLinks C) ×ˢ disjointSubsets P (polymerLinks C),
      covTerm μHaar β Λ p₀.1 q₀.1 (A.1 ∪ T.1, A.2 ∪ T.2) =
        covTerm μHaar β Λ p₀.1 q₀.1 A * (intI1 μHaar β Λ T.1 * intI1 μHaar β Λ T.2) := by
    intro T hT
    rcases Finset.mem_product.mp hT with ⟨hT1, hT2⟩
    have hT1D : Disjoint (polymerLinks T.1) (polymerLinks C) := (mem_disjointSubsets.mp hT1).2
    have hT2D : Disjoint (polymerLinks T.2) (polymerLinks C) := (mem_disjointSubsets.mp hT2).2
    unfold covTerm
    dsimp only
    rw [intIFG_union_same μHaar β Λ p₀.1 q₀.1 (hT1D.symm.mono_left hA1_sub),
        intI1_union μHaar β Λ (hT2D.symm.mono_left hA2_sub),
        intIF_union μHaar β Λ p₀.1 (hT1D.symm.mono_left hA1p_sub),
        intIG_union_left μHaar β Λ q₀.1 (hT2D.symm.mono_left hA2q_sub)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_product_mul, sq]


/-! ## 5. Norm Estimates, Rooted Animal Counting & Osterwalder–Seiler Gap (`YM-S02`) -/

lemma norm_intIF_le {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) (p : Plaquette) (S : Finset OrderedPlaquette) :
    ‖intIF μHaar β Λ p S‖ ≤ (2 * β) ^ S.card * (N : ℝ) := by
  unfold intIF
  have hint : Integrable
      (fun U : FiniteBoxConfig N Λ => ‖mayerProd β Λ S U * star (boxPlaquetteTrace Λ p U)‖)
      (Measure.pi (fun _ : Λ.boxLinks => μHaar)) :=
    ((continuous_mayerProd β Λ S).mul (continuous_boxPlaquetteTrace Λ p).star).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ‖∫ U : FiniteBoxConfig N Λ, mayerProd β Λ S U * star (boxPlaquetteTrace Λ p U)
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar))‖
      ≤ ∫ U : FiniteBoxConfig N Λ, ‖mayerProd β Λ S U * star (boxPlaquetteTrace Λ p U)‖
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U : FiniteBoxConfig N Λ, ((2 * β) ^ S.card * (N : ℝ))
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) := by
        refine integral_mono hint (integrable_const _) fun U => ?_
        rw [norm_mul, norm_star]
        exact mul_le_mul (norm_mayerProd_le hN hβ Λ S U) (norm_boxPlaquetteTrace_le Λ p U)
          (norm_nonneg _) (pow_nonneg (by linarith) _)
    _ = (2 * β) ^ S.card * (N : ℝ) := by simp [integral_const, probReal_univ]

lemma norm_intIG_le {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) (q : Plaquette) (S : Finset OrderedPlaquette) :
    ‖intIG μHaar β Λ q S‖ ≤ (2 * β) ^ S.card * (N : ℝ) := by
  unfold intIG
  have hint : Integrable
      (fun U : FiniteBoxConfig N Λ => ‖mayerProd β Λ S U * boxPlaquetteTrace Λ q U‖)
      (Measure.pi (fun _ : Λ.boxLinks => μHaar)) :=
    ((continuous_mayerProd β Λ S).mul (continuous_boxPlaquetteTrace Λ q)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ‖∫ U : FiniteBoxConfig N Λ, mayerProd β Λ S U * boxPlaquetteTrace Λ q U
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar))‖
      ≤ ∫ U : FiniteBoxConfig N Λ, ‖mayerProd β Λ S U * boxPlaquetteTrace Λ q U‖
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U : FiniteBoxConfig N Λ, ((2 * β) ^ S.card * (N : ℝ))
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) := by
        refine integral_mono hint (integrable_const _) fun U => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_mayerProd_le hN hβ Λ S U) (norm_boxPlaquetteTrace_le Λ q U)
          (norm_nonneg _) (pow_nonneg (by linarith) _)
    _ = (2 * β) ^ S.card * (N : ℝ) := by simp [integral_const, probReal_univ]

lemma norm_intIFG_le {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) (p q : Plaquette) (S : Finset OrderedPlaquette) :
    ‖intIFG μHaar β Λ p q S‖ ≤ (2 * β) ^ S.card * (N : ℝ) ^ 2 := by
  unfold intIFG
  have hint : Integrable
      (fun U : FiniteBoxConfig N Λ =>
        ‖mayerProd β Λ S U * (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U)‖)
      (Measure.pi (fun _ : Λ.boxLinks => μHaar)) :=
    ((continuous_mayerProd β Λ S).mul
      ((continuous_boxPlaquetteTrace Λ p).star.mul (continuous_boxPlaquetteTrace Λ q))).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ‖∫ U : FiniteBoxConfig N Λ,
          mayerProd β Λ S U * (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U)
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar))‖
      ≤ ∫ U : FiniteBoxConfig N Λ,
          ‖mayerProd β Λ S U * (star (boxPlaquetteTrace Λ p U) * boxPlaquetteTrace Λ q U)‖
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U : FiniteBoxConfig N Λ, ((2 * β) ^ S.card * (N : ℝ) ^ 2)
          ∂(Measure.pi (fun _ : Λ.boxLinks => μHaar)) := by
        refine integral_mono hint (integrable_const _) fun U => ?_
        rw [norm_mul, norm_mul, norm_star]
        have htrace : ‖boxPlaquetteTrace Λ p U‖ * ‖boxPlaquetteTrace Λ q U‖ ≤ (N : ℝ) ^ 2 := by
          rw [sq]
          exact mul_le_mul (norm_boxPlaquetteTrace_le Λ p U) (norm_boxPlaquetteTrace_le Λ q U)
            (norm_nonneg _) (Nat.cast_nonneg N)
        exact mul_le_mul (norm_mayerProd_le hN hβ Λ S U) htrace
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg (by linarith) _)
    _ = (2 * β) ^ S.card * (N : ℝ) ^ 2 := by simp [integral_const, probReal_univ]

lemma norm_covTerm_le {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox) (p q : Plaquette)
    (A : Finset OrderedPlaquette × Finset OrderedPlaquette) :
    ‖covTerm μHaar β Λ p q A‖ ≤ 2 * (N : ℝ) ^ 2 * (2 * β) ^ (A.1.card + A.2.card) := by
  unfold covTerm
  have h1 : ‖intIFG μHaar β Λ p q A.1‖ * ‖intI1 μHaar β Λ A.2‖ ≤
      (N : ℝ) ^ 2 * (2 * β) ^ (A.1.card + A.2.card) := by
    have hI1 : ‖intI1 μHaar β Λ A.2‖ ≤ (2 * β) ^ A.2.card :=
      norm_boxPolymerActivityOfMeasure_le hN μHaar hβ Λ A.2
    have hmul := mul_le_mul (norm_intIFG_le hN μHaar hβ Λ p q A.1) hI1
      (norm_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _))
    calc ‖intIFG μHaar β Λ p q A.1‖ * ‖intI1 μHaar β Λ A.2‖
        ≤ ((2 * β) ^ A.1.card * (N : ℝ) ^ 2) * (2 * β) ^ A.2.card := hmul
      _ = (N : ℝ) ^ 2 * (2 * β) ^ (A.1.card + A.2.card) := by rw [pow_add]; ring
  have h2 : ‖intIF μHaar β Λ p A.1‖ * ‖intIG μHaar β Λ q A.2‖ ≤
      (N : ℝ) ^ 2 * (2 * β) ^ (A.1.card + A.2.card) := by
    have hmul := mul_le_mul (norm_intIF_le hN μHaar hβ Λ p A.1)
      (norm_intIG_le hN μHaar hβ Λ q A.2)
      (norm_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg N))
    calc ‖intIF μHaar β Λ p A.1‖ * ‖intIG μHaar β Λ q A.2‖
        ≤ ((2 * β) ^ A.1.card * (N : ℝ)) * ((2 * β) ^ A.2.card * (N : ℝ)) := hmul
      _ = (N : ℝ) ^ 2 * (2 * β) ^ (A.1.card + A.2.card) := by rw [pow_add]; ring
  calc ‖intIFG μHaar β Λ p q A.1 * intI1 μHaar β Λ A.2 -
        intIF μHaar β Λ p A.1 * intIG μHaar β Λ q A.2‖
      ≤ ‖intIFG μHaar β Λ p q A.1 * intI1 μHaar β Λ A.2‖ +
        ‖intIF μHaar β Λ p A.1 * intIG μHaar β Λ q A.2‖ := norm_sub_le _ _
    _ = ‖intIFG μHaar β Λ p q A.1‖ * ‖intI1 μHaar β Λ A.2‖ +
        ‖intIF μHaar β Λ p A.1‖ * ‖intIG μHaar β Λ q A.2‖ := by rw [norm_mul, norm_mul]
    _ ≤ (N : ℝ) ^ 2 * (2 * β) ^ (A.1.card + A.2.card) +
        (N : ℝ) ^ 2 * (2 * β) ^ (A.1.card + A.2.card) := add_le_add h1 h2
    _ = 2 * (N : ℝ) ^ 2 * (2 * β) ^ (A.1.card + A.2.card) := by ring

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s'.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

private lemma sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, r ^ k ≤ r ^ a / (1 - r) := by
  have h1sub : 0 < 1 - r := by linarith
  by_cases hab : b < a
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 a) h1sub.le
  · have hab' : a ≤ b := Nat.le_of_not_lt hab
    have hreindex :
        ∑ k ∈ Finset.Icc a b, r ^ k =
          r ^ a * ∑ j ∈ Finset.range (b + 1 - a), r ^ j := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun j => a + j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h
        dsimp only at h
        omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨k - a, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro j _
        rw [pow_add]
    have hgeom : ∑ j ∈ Finset.range (b + 1 - a), r ^ j ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ h1sub]
      have hmul : ∀ m : ℕ, (∑ j ∈ Finset.range m, r ^ j) * (1 - r) = 1 - r ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, add_mul, ihm, pow_succ]
          ring
      rw [hmul]
      linarith [pow_nonneg hr0 (b + 1 - a)]
    calc ∑ k ∈ Finset.Icc a b, r ^ k
        = r ^ a * ∑ j ∈ Finset.range (b + 1 - a), r ^ j := hreindex
      _ ≤ r ^ a * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr0 a)
      _ = r ^ a / (1 - r) := by ring

/-- Explicit uniform strong-coupling threshold `β₀ = 1 / 12000` for the Osterwalder–Seiler gap. -/
def osBetaThreshold : ℝ := 1 / 12000

lemma osBetaThreshold_pos : 0 < osBetaThreshold := by
  unfold osBetaThreshold
  norm_num

lemma osBetaThreshold_le_kp : osBetaThreshold ≤ kpBetaThreshold := by
  unfold osBetaThreshold kpBetaThreshold
  norm_num

/-- **Osterwalder–Seiler Exponential Decay Bound at Strong Coupling (`n ≥ 1`)**:
    for `N ≥ 2`, `0 < β < osBetaThreshold`, and any spatial plaquette `p` with both `p` and
    `timeShiftPlaquette n p` in `Λ.boxPlaquettes` (`1 ≤ n`),
    `‖Cov_{Λ, β}(Tr U_p, Tr(τ_n U)_p)‖ ≤ (4 N² / (2 β)²) · (β / β₀)^n`. -/
theorem norm_boxWilsonCovariance_timeShift_le {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (SUN N)] [BorelSpace (SUN N)]
    (μHaar : Measure (SUN N)) [IsProbabilityMeasure μHaar]
    {β : ℝ} (hβ : 0 < β) (hβlt : β < osBetaThreshold)
    (Λ : SymmetricBox) (p : Plaquette) (n : ℕ) (hn : 1 ≤ n)
    (hp : p ∈ Λ.boxPlaquettes)
    (hq : timeShiftPlaquette n p ∈ Λ.boxPlaquettes) :
    ‖boxWilsonCovariance μHaar β Λ
        (fun U => Matrix.trace (plaquetteHolonomy U p).1)
        (fun U => Matrix.trace (plaquetteHolonomy U (timeShiftPlaquette n p)).1)‖ ≤
      (4 * (N : ℝ) ^ 2 / (2 * β) ^ 2) * (β / osBetaThreshold) ^ n := by
  let p₀ : OrderedPlaquette := ⟨p, isOrderedPlaquette_of_mem_boxPlaquettes Λ hp⟩
  let q₀ : OrderedPlaquette :=
    ⟨timeShiftPlaquette n p, isOrderedPlaquette_of_mem_boxPlaquettes Λ hq⟩
  have hp₀ : p₀ ∈ boxOrderedPlaquettes Λ := (mem_boxOrderedPlaquettes Λ p₀).mpr hp
  have hq₀ : q₀ ∈ boxOrderedPlaquettes Λ := (mem_boxOrderedPlaquettes Λ q₀).mpr hq
  have hpq_ne : p₀ ≠ q₀ := by
    intro heq
    have hsite0 : p₀.1.site 0 = q₀.1.site 0 := by rw [heq]
    have hshift : q₀.1.site 0 = p₀.1.site 0 + (n : ℤ) := by
      simp [p₀, q₀, timeShiftPlaquette, timeShiftSite]
    omega
  have hZpos : 0 < boxWilsonPartitionFn μHaar β Λ :=
    boxWilsonPartitionFn_pos (by omega) μHaar hβ.le Λ
  have hZne : (boxWilsonPartitionFn μHaar β Λ : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
  have hZ_eq :
      (boxWilsonPartitionFn μHaar β Λ : ℂ) =
        polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ) ∅ :=
    boxWilsonPartitionFn_eq_polymerZ_of_measure μHaar β Λ
  have hβ_kp : β ≤ kpBetaThreshold := le_trans hβlt.le osBetaThreshold_le_kp
  have h2β_le_one : 2 * β ≤ 1 := by
    have : β < 1 / 12000 := hβlt
    linarith
  have h2β_pos : 0 < 2 * β := by linarith
  -- Divide the exact connected-polymer expansion by `Z²`.
  let ConnPol := (boxPolymers Λ).filter (fun C => p₀ ∈ C ∧ q₀ ∈ C)
  have hcov_eq :
      boxWilsonCovariance μHaar β Λ
          (fun U => Matrix.trace (plaquetteHolonomy U p).1)
          (fun U => Matrix.trace (plaquetteHolonomy U (timeShiftPlaquette n p)).1) =
        ∑ C ∈ ConnPol,
          (∑ A ∈ innerPairs p₀ q₀ C, covTerm μHaar β Λ p₀.1 q₀.1 A) *
            (polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ)
              (polymerLinks C) / (boxWilsonPartitionFn μHaar β Λ : ℂ)) ^ 2 := by
    have hnum := Z_sq_mul_boxWilsonCovariance_eq_connected_sum (by omega) μHaar hβ.le Λ p₀ q₀ hp₀ hq₀
    have hZ2 : ((boxWilsonPartitionFn μHaar β Λ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hZne
    apply mul_left_cancel₀ hZ2
    rw [hnum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [div_pow]
    field_simp [hZne]
  -- Bound each connected polymer `C ∈ ConnPol`.
  let K : ℝ := 2 * (N : ℝ) ^ 2 / (2 * β) ^ 2
  have hK_nonneg : 0 ≤ K := by positivity
  have hC_bound : ∀ C ∈ ConnPol,
      ‖(∑ A ∈ innerPairs p₀ q₀ C, covTerm μHaar β Λ p₀.1 q₀.1 A) *
          (polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ)
            (polymerLinks C) / (boxWilsonPartitionFn μHaar β Λ : ℂ)) ^ 2‖ ≤
        K * (8 * β * Real.exp 2) ^ C.card := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCpol, hp₀C, hq₀C⟩
    rcases (mem_boxPolymers Λ C).mp hCpol with ⟨_, hconnC⟩
    have hdiam_int := MinimalSurface.connectedCluster_time_diameter_le_card hconnC hp₀C hq₀C
    have hdiff0 : q₀.1.site 0 - p₀.1.site 0 = (n : ℤ) := by
      simp [p₀, q₀, timeShiftPlaquette, timeShiftSite]
    rw [hdiff0, abs_of_nonneg (Int.natCast_nonneg n)] at hdiam_int
    have hcard_ge : n + 1 ≤ C.card := by exact_mod_cast hdiam_int
    have hcard_ge2 : 2 ≤ C.card := by omega
    -- Bound the inner sum over `A ∈ innerPairs p₀ q₀ C`.
    have hinner_term : ∀ A ∈ innerPairs p₀ q₀ C,
        ‖covTerm μHaar β Λ p₀.1 q₀.1 A‖ ≤ 2 * (N : ℝ) ^ 2 * (2 * β) ^ (C.card - 2) := by
      intro A hA
      have hAcov : (C.erase p₀).erase q₀ ⊆ A.1 ∪ A.2 := (Finset.mem_filter.mp hA).2
      have hq₀_in_erase : q₀ ∈ C.erase p₀ := Finset.mem_erase.mpr ⟨hpq_ne.symm, hq₀C⟩
      have hcard_erase : ((C.erase p₀).erase q₀).card = C.card - 2 := by
        rw [Finset.card_erase_of_mem hq₀_in_erase, Finset.card_erase_of_mem hp₀C]
        omega
      have hcard_sum : C.card - 2 ≤ A.1.card + A.2.card := by
        calc C.card - 2 = ((C.erase p₀).erase q₀).card := hcard_erase.symm
          _ ≤ (A.1 ∪ A.2).card := Finset.card_le_card hAcov
          _ ≤ A.1.card + A.2.card := Finset.card_union_le A.1 A.2
      calc ‖covTerm μHaar β Λ p₀.1 q₀.1 A‖
          ≤ 2 * (N : ℝ) ^ 2 * (2 * β) ^ (A.1.card + A.2.card) :=
            norm_covTerm_le hN μHaar hβ.le Λ p₀.1 q₀.1 A
        _ ≤ 2 * (N : ℝ) ^ 2 * (2 * β) ^ (C.card - 2) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one h2β_pos.le h2β_le_one hcard_sum)
              (by positivity)
    have hinner_card : ((innerPairs p₀ q₀ C).card : ℝ) ≤ (4 : ℝ) ^ C.card := by
      have hnat : (innerPairs p₀ q₀ C).card ≤ 4 ^ C.card := by
        calc (innerPairs p₀ q₀ C).card
            ≤ (C.powerset ×ˢ C.powerset).card := Finset.card_filter_le _ _
          _ = 2 ^ C.card * 2 ^ C.card := by
              rw [Finset.card_product, Finset.card_powerset]
          _ = (2 * 2) ^ C.card := (mul_pow 2 2 C.card).symm
          _ = 4 ^ C.card := by norm_num
      exact_mod_cast hnat
    have hinner_sum :
        ‖∑ A ∈ innerPairs p₀ q₀ C, covTerm μHaar β Λ p₀.1 q₀.1 A‖ ≤
          (4 : ℝ) ^ C.card * (2 * (N : ℝ) ^ 2 * (2 * β) ^ (C.card - 2)) := by
      calc ‖∑ A ∈ innerPairs p₀ q₀ C, covTerm μHaar β Λ p₀.1 q₀.1 A‖
          ≤ ∑ A ∈ innerPairs p₀ q₀ C, ‖covTerm μHaar β Λ p₀.1 q₀.1 A‖ := norm_sum_le _ _
        _ ≤ ∑ _A ∈ innerPairs p₀ q₀ C, (2 * (N : ℝ) ^ 2 * (2 * β) ^ (C.card - 2)) :=
            Finset.sum_le_sum hinner_term
        _ = ((innerPairs p₀ q₀ C).card : ℝ) * (2 * (N : ℝ) ^ 2 * (2 * β) ^ (C.card - 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 : ℝ) ^ C.card * (2 * (N : ℝ) ^ 2 * (2 * β) ^ (C.card - 2)) :=
            mul_le_mul_of_nonneg_right hinner_card (by positivity)
    -- Bound the squared partition-function ratio via `YM-KP02`.
    have hratio1 :
        ‖polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ)
            (polymerLinks C) / (boxWilsonPartitionFn μHaar β Λ : ℂ)‖ ≤
          Real.exp (C.card : ℝ) := by
      have hkp := (polymerZ_ratio_bound_of_measure hN μHaar Λ hβ.le hβ_kp ∅ (polymerLinks C)).2
      rw [Finset.empty_union, ← hZ_eq] at hkp
      have hlinks : ((polymerLinks C).card : ℝ) ≤ 4 * (C.card : ℝ) := by
        exact_mod_cast polymerLinks_card_le C
      refine hkp.trans (Real.exp_le_exp.mpr ?_)
      unfold kpDecayParam
      linarith
    have hratio2 :
        ‖(polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ)
            (polymerLinks C) / (boxWilsonPartitionFn μHaar β Λ : ℂ)) ^ 2‖ ≤
          (Real.exp 2) ^ C.card := by
      rw [norm_pow]
      calc ‖polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ)
              (polymerLinks C) / (boxWilsonPartitionFn μHaar β Λ : ℂ)‖ ^ 2
          ≤ (Real.exp (C.card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hratio1 2
        _ = (Real.exp 2) ^ C.card := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
            congr 1
            ring
    have hpow_shift : (2 * β) ^ (C.card - 2) = (2 * β) ^ C.card / (2 * β) ^ 2 := by
      have hsub : C.card - 2 + 2 = C.card := Nat.sub_add_cancel hcard_ge2
      rw [eq_div_iff (pow_ne_zero 2 h2β_pos.ne'), ← pow_add, hsub]
    rw [norm_mul]
    calc ‖∑ A ∈ innerPairs p₀ q₀ C, covTerm μHaar β Λ p₀.1 q₀.1 A‖ *
          ‖(polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ)
            (polymerLinks C) / (boxWilsonPartitionFn μHaar β Λ : ℂ)) ^ 2‖
        ≤ ((4 : ℝ) ^ C.card * (2 * (N : ℝ) ^ 2 * (2 * β) ^ (C.card - 2))) *
            (Real.exp 2) ^ C.card :=
          mul_le_mul hinner_sum hratio2 (norm_nonneg _) (by positivity)
      _ = K * (8 * β * Real.exp 2) ^ C.card := by
          rw [hpow_shift]
          have hmul_pow : (4 : ℝ) ^ C.card * (2 * β) ^ C.card * (Real.exp 2) ^ C.card =
              (8 * β * Real.exp 2) ^ C.card := by
            rw [← mul_pow, ← mul_pow]
            congr 1
            ring
          dsimp only [K]
          calc ((4 : ℝ) ^ C.card * (2 * (N : ℝ) ^ 2 * ((2 * β) ^ C.card / (2 * β) ^ 2))) *
                (Real.exp 2) ^ C.card
              = (2 * (N : ℝ) ^ 2 / (2 * β) ^ 2) *
                  ((4 : ℝ) ^ C.card * (2 * β) ^ C.card * (Real.exp 2) ^ C.card) := by ring
            _ = (2 * (N : ℝ) ^ 2 / (2 * β) ^ 2) * (8 * β * Real.exp 2) ^ C.card := by
                  rw [hmul_pow]
  -- Cover `ConnPol` by rooted lattice animals of size `k ∈ [n + 1, M]` rooted at `p₀`.
  set M : ℕ := (boxOrderedPlaquettes Λ).card
  have hcover :
      ConnPol ⊆ (Finset.Icc (n + 1) M).biUnion (fun k => rootedAnimals orderedPlaquetteAdj p₀ k) := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCpol, hp₀C, hq₀C⟩
    rcases (mem_boxPolymers Λ C).mp hCpol with ⟨hCP, hconnC⟩
    have hdiam_int := MinimalSurface.connectedCluster_time_diameter_le_card hconnC hp₀C hq₀C
    have hdiff0 : q₀.1.site 0 - p₀.1.site 0 = (n : ℤ) := by
      simp [p₀, q₀, timeShiftPlaquette, timeShiftSite]
    rw [hdiff0, abs_of_nonneg (Int.natCast_nonneg n)] at hdiam_int
    have hcard_ge : n + 1 ≤ C.card := by exact_mod_cast hdiam_int
    have hcard_le : C.card ≤ M := Finset.card_le_card hCP
    refine Finset.mem_biUnion.mpr ⟨C.card, Finset.mem_Icc.mpr ⟨hcard_ge, hcard_le⟩, ?_⟩
    exact (mem_rootedAnimals orderedPlaquetteAdj p₀ C.card C).mpr ⟨hconnC, hp₀C, rfl⟩
  -- Bound each size-`k` rooted animal layer using `YM-A02` (`≤ 80 ^ k`).
  set r : ℝ := 640 * Real.exp 2 * β
  have hr_nonneg : 0 ≤ r := by positivity
  have hexp2_lt : Real.exp 2 < 8 := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [he2]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hr_le_half_ratio : r ≤ (1 / 2 : ℝ) * (β / osBetaThreshold) := by
    have h640 : 640 * Real.exp 2 ≤ 6000 := by linarith
    have hmul : (640 * Real.exp 2) * β ≤ 6000 * β :=
      mul_le_mul_of_nonneg_right h640 hβ.le
    have hrhs : (1 / 2 : ℝ) * (β / osBetaThreshold) = 6000 * β := by
      unfold osBetaThreshold
      ring
    rw [hrhs]
    exact hmul
  have hratio_lt_one : β / osBetaThreshold < 1 := (div_lt_one osBetaThreshold_pos).mpr hβlt
  have hratio_nonneg : 0 ≤ β / osBetaThreshold := div_nonneg hβ.le osBetaThreshold_pos.le
  have hr_le_half : r ≤ 1 / 2 := by linarith [hr_le_half_ratio, hratio_lt_one]
  have hr_lt_one : r < 1 := by linarith [hr_le_half]
  have hr_le_ratio : r ≤ β / osBetaThreshold := by linarith [hr_le_half_ratio, hratio_nonneg]
  have hlayer : ∀ k ∈ Finset.Icc (n + 1) M,
      ∑ C ∈ rootedAnimals orderedPlaquetteAdj p₀ k, (8 * β * Real.exp 2) ^ C.card ≤ r ^ k := by
    intro k _
    have hconst :
        ∑ C ∈ rootedAnimals orderedPlaquetteAdj p₀ k, (8 * β * Real.exp 2) ^ C.card =
          ((rootedAnimals orderedPlaquetteAdj p₀ k).card : ℝ) * (8 * β * Real.exp 2) ^ k := by
      have hcongr :
          ∑ C ∈ rootedAnimals orderedPlaquetteAdj p₀ k, (8 * β * Real.exp 2) ^ C.card =
            ∑ _C ∈ rootedAnimals orderedPlaquetteAdj p₀ k, (8 * β * Real.exp 2) ^ k :=
        Finset.sum_congr rfl fun C hC => by
          rw [((mem_rootedAnimals orderedPlaquetteAdj p₀ k C).mp hC).2.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard_real : ((rootedAnimals orderedPlaquetteAdj p₀ k).card : ℝ) ≤ (80 : ℝ) ^ k := by
      exact_mod_cast (orderedPlaquette_animals_card_le p₀ k).2
    calc ((rootedAnimals orderedPlaquetteAdj p₀ k).card : ℝ) * (8 * β * Real.exp 2) ^ k
        ≤ (80 : ℝ) ^ k * (8 * β * Real.exp 2) ^ k :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = r ^ k := by
          rw [← mul_pow]
          congr 1
          dsimp only [r]
          ring
  -- Sum the geometric series over `k ∈ [n + 1, M]`.
  have hgeom : ∑ k ∈ Finset.Icc (n + 1) M, r ^ k ≤ 2 * (β / osBetaThreshold) ^ n := by
    have h1 := sum_Icc_pow_le hr_nonneg hr_lt_one (n + 1) M
    have hdiv_le : r ^ (n + 1) / (1 - r) ≤ 2 * r ^ (n + 1) := by
      have h1r : 0 < 1 - r := by linarith
      rw [div_le_iff₀ h1r]
      nlinarith [pow_nonneg hr_nonneg (n + 1)]
    have hrpow : r ^ (n + 1) ≤ (β / osBetaThreshold) ^ n := by
      rw [pow_succ]
      calc r ^ n * r
          ≤ (β / osBetaThreshold) ^ n * 1 :=
            mul_le_mul (pow_le_pow_left₀ hr_nonneg hr_le_ratio n) hr_lt_one.le
              hr_nonneg (pow_nonneg hratio_nonneg n)
        _ = (β / osBetaThreshold) ^ n := mul_one _
    linarith
  calc ‖boxWilsonCovariance μHaar β Λ
          (fun U => Matrix.trace (plaquetteHolonomy U p).1)
          (fun U => Matrix.trace (plaquetteHolonomy U (timeShiftPlaquette n p)).1)‖
      = ‖∑ C ∈ ConnPol,
          (∑ A ∈ innerPairs p₀ q₀ C, covTerm μHaar β Λ p₀.1 q₀.1 A) *
            (polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ)
              (polymerLinks C) / (boxWilsonPartitionFn μHaar β Λ : ℂ)) ^ 2‖ := by
        rw [hcov_eq]
    _ ≤ ∑ C ∈ ConnPol,
          ‖(∑ A ∈ innerPairs p₀ q₀ C, covTerm μHaar β Λ p₀.1 q₀.1 A) *
            (polymerZ (boxPolymers Λ) polymerLinks (boxPolymerActivityOfMeasure μHaar β Λ)
              (polymerLinks C) / (boxWilsonPartitionFn μHaar β Λ : ℂ)) ^ 2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ C ∈ ConnPol, K * (8 * β * Real.exp 2) ^ C.card := Finset.sum_le_sum hC_bound
    _ = K * ∑ C ∈ ConnPol, (8 * β * Real.exp 2) ^ C.card := by rw [← Finset.mul_sum]
    _ ≤ K * ∑ C ∈ (Finset.Icc (n + 1) M).biUnion
            (fun k => rootedAnimals orderedPlaquetteAdj p₀ k),
          (8 * β * Real.exp 2) ^ C.card :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)) hK_nonneg
    _ ≤ K * ∑ k ∈ Finset.Icc (n + 1) M,
          ∑ C ∈ rootedAnimals orderedPlaquetteAdj p₀ k, (8 * β * Real.exp 2) ^ C.card :=
        mul_le_mul_of_nonneg_left
          (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)) hK_nonneg
    _ ≤ K * ∑ k ∈ Finset.Icc (n + 1) M, r ^ k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlayer) hK_nonneg
    _ ≤ K * (2 * (β / osBetaThreshold) ^ n) :=
        mul_le_mul_of_nonneg_left hgeom hK_nonneg
    _ = (4 * (N : ℝ) ^ 2 / (2 * β) ^ 2) * (β / osBetaThreshold) ^ n := by
        dsimp only [K]
        ring

/-- **Main Proof of Gap `YM-S02` (`Stmt_OsterwalderSeilerGap`)**:
    For every `N ≥ 2` and every bi-invariant Borel Haar probability measure `μHaar` on `SU(N)`,
    taking `β₀ = 1 / 12000` and `m = log(β₀ / β) ≥ (1 / 2) log(β₀ / β)`, the finite-volume
    Wilson Gibbs connected covariance of spatial plaquette glueball operators decays
    exponentially at rate `m` uniformly over all symmetric 4D boxes `Λ`. -/
theorem osterwalder_seiler_strong_coupling_gap :
    YangMillsMassGap.Programs.StrongCoupling.Stmt_OsterwalderSeilerGap := by
  intro N hN _ _ μHaar _ _ _
  refine ⟨osBetaThreshold, osBetaThreshold_pos, ?_⟩
  intro β hβ hβlt
  let m : ℝ := Real.log (osBetaThreshold / β)
  let C : ℝ := max (2 * (N : ℝ) ^ 2) (4 * (N : ℝ) ^ 2 / (2 * β) ^ 2) + 1
  have hlog_pos : 0 < m :=
    Real.log_pos ((one_lt_div hβ).mpr hβlt)
  have hC_pos : 0 < C := by
    have hle : 0 ≤ max (2 * (N : ℝ) ^ 2) (4 * (N : ℝ) ^ 2 / (2 * β) ^ 2) :=
      le_trans (by positivity) (le_max_left _ _)
    dsimp only [C]
    linarith
  refine ⟨C, m, hC_pos, by linarith, ?_⟩
  intro Λ p n _hd1 _hd2 hp hq
  have hshift_fn :
      (fun U : GaugeConfig N => Matrix.trace (plaquetteHolonomy (timeShiftConfig n U) p).1) =
        (fun U : GaugeConfig N => Matrix.trace (plaquetteHolonomy U (timeShiftPlaquette n p)).1) := by
    funext U
    rw [plaquetteHolonomy_timeShiftConfig]
  rw [hshift_fn]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hbound :=
      norm_boxWilsonCovariance_plaquette_le (by omega) μHaar hβ.le Λ p (timeShiftPlaquette 0 p)
    have hC_ge : 2 * (N : ℝ) ^ 2 ≤ C := by
      have h1 : 2 * (N : ℝ) ^ 2 ≤ max (2 * (N : ℝ) ^ 2) (4 * (N : ℝ) ^ 2 / (2 * β) ^ 2) :=
        le_max_left _ _
      dsimp only [C]
      linarith
    calc ‖boxWilsonCovariance μHaar β Λ
            (fun U => Matrix.trace (plaquetteHolonomy U p).1)
            (fun U => Matrix.trace (plaquetteHolonomy U (timeShiftPlaquette 0 p)).1)‖
        ≤ 2 * (N : ℝ) ^ 2 := hbound
      _ ≤ C := hC_ge
      _ = C * Real.exp (-m * ((0 : ℕ) : ℝ)) := by simp
  · have hbound :=
      norm_boxWilsonCovariance_timeShift_le hN μHaar hβ hβlt Λ p n hn hp hq
    have hexp_eq : Real.exp (-m * (n : ℝ)) = (β / osBetaThreshold) ^ n := by
      have hmul : -m * (n : ℝ) = (n : ℝ) * (-m) := by ring
      rw [hmul, Real.exp_nat_mul, Real.exp_neg]
      dsimp only [m]
      rw [Real.exp_log (div_pos osBetaThreshold_pos hβ), inv_div]
    have hC_ge : 4 * (N : ℝ) ^ 2 / (2 * β) ^ 2 ≤ C := by
      have h1 : 4 * (N : ℝ) ^ 2 / (2 * β) ^ 2 ≤
          max (2 * (N : ℝ) ^ 2) (4 * (N : ℝ) ^ 2 / (2 * β) ^ 2) :=
        le_max_right _ _
      dsimp only [C]
      linarith
    calc ‖boxWilsonCovariance μHaar β Λ
            (fun U => Matrix.trace (plaquetteHolonomy U p).1)
            (fun U => Matrix.trace (plaquetteHolonomy U (timeShiftPlaquette n p)).1)‖
        ≤ (4 * (N : ℝ) ^ 2 / (2 * β) ^ 2) * (β / osBetaThreshold) ^ n := hbound
      _ = (4 * (N : ℝ) ^ 2 / (2 * β) ^ 2) * Real.exp (-m * (n : ℝ)) := by rw [hexp_eq]
      _ ≤ C * Real.exp (-m * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le

end YangMillsMassGap.Research.StrongCouplingGap
