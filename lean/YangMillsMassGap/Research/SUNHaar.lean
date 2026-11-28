import YangMillsMassGap.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Compact Topological Group Structure & Normalized Haar Measure on `SU(N)`

This module establishes the foundational topological and measure-theoretic
infrastructure for 4D `SU(N)` Wilson lattice gauge theory:

1. **Compact Topological Group Structure of `SU(N)` (`YM-H01`)**:
   - `{A : Matrix (Fin N) (Fin N) ℂ | A ∈ Matrix.specialUnitaryGroup (Fin N) ℂ}`
     is closed (defined by continuous matrix equations `A * A† = 1` and `det A = 1`)
     and contained in the compact entrywise closed unit polydisc `∏_{i,j} closedBall 0 1`,
     hence compact in `Matrix (Fin N) (Fin N) ℂ`.
   - Group multiplication and inversion (`A⁻¹ = A†`) on `SUN N` are continuous,
     yielding canonical `CompactSpace (SUN N)`, `SecondCountableTopology (SUN N)`,
     and `IsTopologicalGroup (SUN N)` instances.

2. **Normalized Bi-Invariant Haar Probability Measure on `SU(N)` (`YM-H02`)**:
   - Using Mathlib's `MeasureTheory.Measure.haarMeasure` normalized on `Set.univ`,
     we construct the unique Borel Haar probability measure `sunHaarMeasure N` on `SUN N`
     and prove left-invariance, right-invariance (unimodularity of compact groups),
     and inversion-invariance (`U ↦ U⁻¹`).

3. **Finite 4D Lattice Gauge Configurations & Wilson Partition Function**:
   - On any finite link set `Λ : Finset Link`, the configuration space
     `FiniteGaugeConfig N Λ := (l : Λ) → SUN N` is a compact topological group
     carrying the normalized product Haar probability measure `finiteLatticeHaarMeasure N Λ`.
   - Local 4D gauge transformations `U_{x,μ} ↦ g(x) U_{x,μ} g(x + e_μ)⁻¹` are strictly
     measure-preserving with respect to `finiteLatticeHaarMeasure N Λ`.
   - For any finite plaquette set `P : Finset Plaquette` and coupling `β : ℝ`,
     the Wilson Boltzmann weight `exp(-S_W(U))` is continuous, integrable, and yields
     a strictly positive finite-volume partition function `Z(β, P) > 0`.
-/

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Topology Filter

namespace YangMillsMassGap.Research.SUNHaar

/-! ## 1. Compactness and Topological Group Structure of `SU(N)` -/

/-- For any complex number `z`, `Re(z * star z) = ‖z‖²`. -/
lemma re_mul_star_eq_norm_sq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  have h1 : (z * star z).re = z.re ^ 2 + z.im ^ 2 := by
    simp [star, Complex.mul_re]
    ring
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1, h2]

/-- Every matrix entry of a unitary matrix `A ∈ U(N)` satisfies `‖A i j‖ ≤ 1`. -/
lemma entry_norm_le_one_of_mem_unitaryGroup {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖ ≤ 1 := by
  have hU : A * star A = 1 := (Matrix.mem_unitaryGroup_iff).mp hA
  have hii : (A * star A) i i = 1 := by
    rw [hU]
    simp
  have hsum : (∑ k : Fin N, ‖A i k‖ ^ 2) = 1 := by
    have hre := congrArg Complex.re hii
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum,
      re_mul_star_eq_norm_sq, Complex.one_re] at hre
    exact hre
  have hsq : ‖A i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖A i k‖) (Finset.mem_univ j)
  have hnn : 0 ≤ ‖A i j‖ := norm_nonneg _
  nlinarith

/-- Every matrix entry of `A ∈ SU(N)` satisfies `‖A i j‖ ≤ 1`. -/
lemma entry_norm_le_one_of_mem_specialUnitaryGroup {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖ ≤ 1 :=
  entry_norm_le_one_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff).mp hA).1 i j

/-- `SU(N)` is a closed subset of `Matrix (Fin N) (Fin N) ℂ`. -/
theorem isClosed_specialUnitaryGroup (N : ℕ) :
    IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A ∈ Matrix.specialUnitaryGroup (Fin N) ℂ} := by
  have hset :
      {A : Matrix (Fin N) (Fin N) ℂ | A ∈ Matrix.specialUnitaryGroup (Fin N) ℂ} =
        {A : Matrix (Fin N) (Fin N) ℂ | A * star A = 1} ∩
        {A : Matrix (Fin N) (Fin N) ℂ | A.det = 1} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Matrix.mem_specialUnitaryGroup_iff,
      Matrix.mem_unitaryGroup_iff]
  rw [hset]
  have h1 : IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A * star A = 1} :=
    isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have h2 : IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  exact h1.inter h2

/-- `SU(N)` is a compact subset of `Matrix (Fin N) (Fin N) ℂ` (closed subset of the
    compact entrywise unit polydisc `∏_{i,j} closedBall 0 1`). -/
theorem isCompact_specialUnitaryGroup (N : ℕ) :
    IsCompact {A : Matrix (Fin N) (Fin N) ℂ | A ∈ Matrix.specialUnitaryGroup (Fin N) ℂ} := by
  let box : Set (Matrix (Fin N) (Fin N) ℂ) :=
    Set.univ.pi (fun _ : Fin N => Set.univ.pi (fun _ : Fin N => Metric.closedBall (0 : ℂ) 1))
  have hbox_compact : IsCompact box := by
    refine isCompact_univ_pi fun _ => ?_
    refine isCompact_univ_pi fun _ => ?_
    exact isCompact_closedBall (0 : ℂ) 1
  have hsub :
      {A : Matrix (Fin N) (Fin N) ℂ | A ∈ Matrix.specialUnitaryGroup (Fin N) ℂ} ⊆ box := by
    intro A hA i _ j _
    simpa [Metric.mem_closedBall, dist_zero_right] using
      entry_norm_le_one_of_mem_specialUnitaryGroup hA i j
  exact hbox_compact.of_isClosed_subset (isClosed_specialUnitaryGroup N) hsub

/-- Multiplication on `SUN N` is continuous in the subspace topology from `M_N(ℂ)`. -/
theorem continuous_mul_sun (N : ℕ) :
    Continuous (fun p : SUN N × SUN N => p.1 * p.2) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun p : SUN N × SUN N => p.1.1 * p.2.1)
  exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

/-- Inversion on `SUN N` (`A⁻¹ = A†`) is continuous in the subspace topology from `M_N(ℂ)`. -/
theorem continuous_inv_sun (N : ℕ) :
    Continuous (fun a : SUN N => a⁻¹) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun a : SUN N => star a.1)
  exact continuous_subtype_val.star

/-- Canonical `CompactSpace` instance on `SUN N`. -/
instance instCompactSpaceSUN (N : ℕ) : CompactSpace (SUN N) :=
  isCompact_iff_compactSpace.mp (isCompact_specialUnitaryGroup N)

/-- Canonical `SecondCountableTopology` instance on `SUN N`. -/
instance instSecondCountableTopologySUN (N : ℕ) : SecondCountableTopology (SUN N) := by
  have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  exact TopologicalSpace.secondCountableTopology_induced (SUN N) (Matrix (Fin N) (Fin N) ℂ) Subtype.val

/-- Canonical `IsTopologicalGroup` instance on `SUN N`. -/
instance instIsTopologicalGroupSUN (N : ℕ) : IsTopologicalGroup (SUN N) where
  continuous_mul := continuous_mul_sun N
  continuous_inv := continuous_inv_sun N

/-- Canonical Borel `MeasurableSpace` instance on `SUN N`. -/
instance instMeasurableSpaceSUN (N : ℕ) : MeasurableSpace (SUN N) :=
  borel (SUN N)

/-- `SUN N` is a Borel measurable space. -/
instance instBorelSpaceSUN (N : ℕ) : BorelSpace (SUN N) :=
  ⟨rfl⟩

/-- **Gap YM-H01**: Compact topological group structure of `SU(N)` for every `N : ℕ`:
    the matrix set `SU(N) ⊆ M_N(ℂ)` is compact, and multiplication and inversion on
    `SUN N` are continuous in the subspace topology. -/
def Stmt_SUNCompactGroup : Prop :=
  ∀ N : ℕ,
    IsCompact {A : Matrix (Fin N) (Fin N) ℂ | A ∈ Matrix.specialUnitaryGroup (Fin N) ℂ} ∧
    Continuous (fun p : SUN N × SUN N => p.1 * p.2) ∧
    Continuous (fun a : SUN N => a⁻¹)

/-! ## 2. Normalized Bi-Invariant Haar Probability Measure on `SU(N)` -/

/-- **Gap YM-H02**: For every `N : ℕ`, `SU(N)` admits a normalized Borel Haar probability
    measure that is left-translation invariant, right-translation invariant, and
    inversion invariant. -/
def Stmt_SUNHaarProbability : Prop :=
  ∀ N : ℕ,
    ∃ μ : Measure (SUN N),
      IsProbabilityMeasure μ ∧
      μ.IsHaarMeasure ∧
      μ.IsMulLeftInvariant ∧
      μ.IsMulRightInvariant ∧
      μ.IsInvInvariant

/-- The whole compact space `SUN N` as a `PositiveCompacts` set for Haar normalization. -/
def sunPositiveCompactsUniv (N : ℕ) : TopologicalSpace.PositiveCompacts (SUN N) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- The canonical normalized Haar probability measure on `SU(N)`. -/
def sunHaarMeasure (N : ℕ) : Measure (SUN N) :=
  Measure.haarMeasure (sunPositiveCompactsUniv N)

instance instIsProbabilityMeasure_sunHaarMeasure (N : ℕ) :
    IsProbabilityMeasure (sunHaarMeasure N) where
  measure_univ := by
    change Measure.haarMeasure (sunPositiveCompactsUniv N) (sunPositiveCompactsUniv N : Set (SUN N)) = 1
    exact Measure.haarMeasure_self

instance instIsHaarMeasure_sunHaarMeasure (N : ℕ) :
    (sunHaarMeasure N).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure (sunPositiveCompactsUniv N)

instance instIsMulLeftInvariant_sunHaarMeasure (N : ℕ) :
    (sunHaarMeasure N).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure (sunPositiveCompactsUniv N)

/-- Any left-invariant Borel probability measure on a compact T2 topological group
    equals any given probability Haar measure. -/
theorem eq_of_isProbabilityMeasure_isMulLeftInvariant
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ν μ : Measure G) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    [ν.IsMulLeftInvariant] [μ.IsHaarMeasure] :
    ν = μ := by
  have hsmul : ν = Measure.haarScalarFactor ν μ • μ :=
    Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have huniv : (1 : ℝ≥0∞) = (Measure.haarScalarFactor ν μ : ℝ≥0∞) := by
    have heval := congrArg (fun m : Measure G => m Set.univ) hsmul
    rw [measure_univ, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul,
      measure_univ, mul_one] at heval
    exact heval
  have hc : Measure.haarScalarFactor ν μ = 1 := by
    exact_mod_cast huniv.symm
  rw [hsmul, hc, one_smul]

/-- Unimodularity of compact topological groups: any probability Haar measure on a
    compact T2 topological group is also right-translation invariant. -/
theorem isMulRightInvariant_of_compact_isProbabilityMeasure_isHaarMeasure
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  constructor
  intro g
  have hmeas : Measurable (fun x : G => x * g) := (continuous_mul_const g).measurable
  have : IsProbabilityMeasure (Measure.map (· * g) μ) := by
    constructor
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  exact eq_of_isProbabilityMeasure_isMulLeftInvariant (Measure.map (· * g) μ) μ

/-- Any probability Haar measure on a compact T2 topological group is invariant under
    group inversion `g ↦ g⁻¹`. -/
theorem isInvInvariant_of_compact_isProbabilityMeasure_isHaarMeasure
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    μ.IsInvInvariant := by
  have : μ.IsMulRightInvariant :=
    isMulRightInvariant_of_compact_isProbabilityMeasure_isHaarMeasure μ
  constructor
  have hinv_meas : Measurable (Inv.inv : G → G) := continuous_inv.measurable
  have : IsProbabilityMeasure (Measure.map Inv.inv μ) := by
    constructor
    rw [Measure.map_apply hinv_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have : (Measure.map Inv.inv μ).IsMulLeftInvariant := by
    constructor
    intro g
    rw [Measure.map_map (continuous_const_mul g).measurable hinv_meas]
    have hcomp : (fun x : G => g * x) ∘ Inv.inv = Inv.inv ∘ (fun x : G => x * g⁻¹) := by
      funext x
      simp [Function.comp_apply, mul_inv_rev]
    rw [hcomp, ← Measure.map_map hinv_meas (continuous_mul_const g⁻¹).measurable,
      MeasureTheory.map_mul_right_eq_self μ g⁻¹]
  exact eq_of_isProbabilityMeasure_isMulLeftInvariant (Measure.map Inv.inv μ) μ

instance instIsMulRightInvariant_sunHaarMeasure (N : ℕ) :
    (sunHaarMeasure N).IsMulRightInvariant :=
  isMulRightInvariant_of_compact_isProbabilityMeasure_isHaarMeasure (sunHaarMeasure N)

instance instIsInvInvariant_sunHaarMeasure (N : ℕ) :
    (sunHaarMeasure N).IsInvInvariant :=
  isInvInvariant_of_compact_isProbabilityMeasure_isHaarMeasure (sunHaarMeasure N)

/-- Uniqueness of the normalized Haar measure on `SU(N)`: every left-invariant Borel
    probability measure on `SU(N)` equals `sunHaarMeasure N`. -/
theorem sunHaarMeasure_unique (N : ℕ) (μ : Measure (SUN N))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ = sunHaarMeasure N :=
  eq_of_isProbabilityMeasure_isMulLeftInvariant μ (sunHaarMeasure N)

/-! ## 3. Finite 4D Lattice Gauge Configurations, Product Haar Measure & Local Gauge Invariance -/

/-- Configuration space of `SU(N)` link variables restricted to a finite set `Λ` of 4D lattice links. -/
abbrev FiniteGaugeConfig (N : ℕ) (Λ : Finset Link) := (l : Λ) → SUN N

/-- Normalized product Haar probability measure on finite 4D lattice gauge configurations. -/
def finiteLatticeHaarMeasure (N : ℕ) (Λ : Finset Link) :
    Measure (FiniteGaugeConfig N Λ) :=
  Measure.pi (fun _ : Λ => sunHaarMeasure N)

instance instIsProbabilityMeasure_finiteLatticeHaarMeasure (N : ℕ) (Λ : Finset Link) :
    IsProbabilityMeasure (finiteLatticeHaarMeasure N Λ) := by
  unfold finiteLatticeHaarMeasure
  infer_instance

instance instIsMulLeftInvariant_finiteLatticeHaarMeasure (N : ℕ) (Λ : Finset Link) :
    (finiteLatticeHaarMeasure N Λ).IsMulLeftInvariant := by
  constructor
  intro g
  have hmp :
      MeasurePreserving (fun U : FiniteGaugeConfig N Λ => g * U)
        (finiteLatticeHaarMeasure N Λ) (finiteLatticeHaarMeasure N Λ) := by
    have h := MeasureTheory.measurePreserving_pi
      (fun _ : Λ => sunHaarMeasure N) (fun _ : Λ => sunHaarMeasure N)
      (f := fun l : Λ => fun u : SUN N => g l * u)
      (fun l => MeasureTheory.measurePreserving_mul_left (sunHaarMeasure N) (g l))
    simpa [finiteLatticeHaarMeasure, Pi.mul_def] using h
  exact hmp.map_eq

instance instIsMulRightInvariant_finiteLatticeHaarMeasure (N : ℕ) (Λ : Finset Link) :
    (finiteLatticeHaarMeasure N Λ).IsMulRightInvariant := by
  constructor
  intro g
  have hmp :
      MeasurePreserving (fun U : FiniteGaugeConfig N Λ => U * g)
        (finiteLatticeHaarMeasure N Λ) (finiteLatticeHaarMeasure N Λ) := by
    have h := MeasureTheory.measurePreserving_pi
      (fun _ : Λ => sunHaarMeasure N) (fun _ : Λ => sunHaarMeasure N)
      (f := fun l : Λ => fun u : SUN N => u * g l)
      (fun l => MeasureTheory.measurePreserving_mul_right (sunHaarMeasure N) (g l))
    simpa [finiteLatticeHaarMeasure, Pi.mul_def] using h
  exact hmp.map_eq

/-- Local 4D gauge transformation acting on finite-lattice gauge configurations on `Λ`:
    `(g · U)_{x,μ} = g(x) U_{x,μ} g(x + e_μ)⁻¹`. -/
def finiteGaugeAct {N : ℕ} {Λ : Finset Link} (g : GaugeTransform N)
    (U : FiniteGaugeConfig N Λ) : FiniteGaugeConfig N Λ :=
  fun l => g l.1.site * U l * (g (shiftSite l.1.site l.1.dir))⁻¹

/-- **Exact Local Gauge Invariance of the 4D Lattice Haar Measure**:
    Every local gauge transformation `g : Site → SU(N)` is strictly measure-preserving
    on `(FiniteGaugeConfig N Λ, finiteLatticeHaarMeasure N Λ)`. -/
theorem measurePreserving_finiteGaugeAct (N : ℕ) (Λ : Finset Link) (g : GaugeTransform N) :
    MeasurePreserving (finiteGaugeAct (Λ := Λ) g)
      (finiteLatticeHaarMeasure N Λ) (finiteLatticeHaarMeasure N Λ) := by
  have h := MeasureTheory.measurePreserving_pi
    (fun _ : Λ => sunHaarMeasure N) (fun _ : Λ => sunHaarMeasure N)
    (f := fun l : Λ => fun u : SUN N => g l.1.site * u * (g (shiftSite l.1.site l.1.dir))⁻¹)
    (fun l =>
      (MeasureTheory.measurePreserving_mul_right (sunHaarMeasure N)
        (g (shiftSite l.1.site l.1.dir))⁻¹).comp
      (MeasureTheory.measurePreserving_mul_left (sunHaarMeasure N) (g l.1.site)))
  exact h

/-- Extend a finite-lattice gauge configuration on `Λ` to all of `ℤ⁴` by setting links
    outside `Λ` to the identity matrix `1 ∈ SU(N)`. -/
def extendFiniteGaugeConfig {N : ℕ} {Λ : Finset Link}
    (U : FiniteGaugeConfig N Λ) : GaugeConfig N :=
  fun l => if hl : l ∈ Λ then U ⟨l, hl⟩ else 1

/-- Evaluating the extended configuration on any fixed link is continuous. -/
lemma continuous_extendFiniteGaugeConfig_apply {N : ℕ} {Λ : Finset Link} (l : Link) :
    Continuous (fun U : FiniteGaugeConfig N Λ => extendFiniteGaugeConfig U l) := by
  unfold extendFiniteGaugeConfig
  by_cases hl : l ∈ Λ
  · simp only [hl, ↓reduceDIte]
    exact continuous_apply (⟨l, hl⟩ : Λ)
  · simp only [hl, ↓reduceDIte]
    exact continuous_const

/-- The plaquette holonomy is continuous on `FiniteGaugeConfig N Λ`. -/
lemma continuous_plaquetteHolonomy_finite {N : ℕ} {Λ : Finset Link} (p : Plaquette) :
    Continuous (fun U : FiniteGaugeConfig N Λ =>
      plaquetteHolonomy (extendFiniteGaugeConfig U) p) := by
  unfold plaquetteHolonomy
  have h1 := continuous_extendFiniteGaugeConfig_apply (N := N) (Λ := Λ) ⟨p.site, p.dir1⟩
  have h2 := continuous_extendFiniteGaugeConfig_apply (N := N) (Λ := Λ) ⟨shiftSite p.site p.dir1, p.dir2⟩
  have h3 := continuous_extendFiniteGaugeConfig_apply (N := N) (Λ := Λ) ⟨shiftSite p.site p.dir2, p.dir1⟩
  have h4 := continuous_extendFiniteGaugeConfig_apply (N := N) (Λ := Λ) ⟨p.site, p.dir2⟩
  exact ((h1.mul h2).mul h3.inv).mul h4.inv

/-- The Wilson plaquette action density is continuous on `FiniteGaugeConfig N Λ`. -/
lemma continuous_wilsonPlaquetteDensity_finite {N : ℕ} {Λ : Finset Link} (p : Plaquette) :
    Continuous (fun U : FiniteGaugeConfig N Λ =>
      wilsonPlaquetteDensity (extendFiniteGaugeConfig U) p) := by
  unfold wilsonPlaquetteDensity
  have hhol : Continuous (fun U : FiniteGaugeConfig N Λ =>
      (plaquetteHolonomy (extendFiniteGaugeConfig U) p).1) :=
    continuous_subtype_val.comp (continuous_plaquetteHolonomy_finite p)
  have htr : Continuous (fun U : FiniteGaugeConfig N Λ =>
      Matrix.trace (plaquetteHolonomy (extendFiniteGaugeConfig U) p).1) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hhol)
  exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp htr))

/-- The total finite-volume Wilson action is continuous on `FiniteGaugeConfig N Λ`. -/
theorem continuous_wilsonAction_finite {N : ℕ} {Λ : Finset Link} (β : ℝ) (P : Finset Plaquette) :
    Continuous (fun U : FiniteGaugeConfig N Λ =>
      wilsonAction β P (extendFiniteGaugeConfig U)) := by
  unfold wilsonAction
  exact continuous_const.mul
    (continuous_finsetSum P fun p _ => continuous_wilsonPlaquetteDensity_finite p)

/-- The finite-volume Wilson Boltzmann weight `exp(-S_W(U))` is Haar-integrable on
    `FiniteGaugeConfig N Λ`. -/
theorem integrable_wilsonBoltzmann_finite {N : ℕ} {Λ : Finset Link} (β : ℝ) (P : Finset Plaquette) :
    Integrable (fun U : FiniteGaugeConfig N Λ =>
        Real.exp (-wilsonAction β P (extendFiniteGaugeConfig U)))
      (finiteLatticeHaarMeasure N Λ) := by
  have hcont : Continuous (fun U : FiniteGaugeConfig N Λ =>
      Real.exp (-wilsonAction β P (extendFiniteGaugeConfig U))) :=
    Real.continuous_exp.comp (continuous_wilsonAction_finite β P).neg
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Strict Positivity of the Finite-Volume 4D `SU(N)` Wilson Partition Function**:
    `Z_Λ(β, P) = ∫ exp(-S_W(U)) dμ_Haar(U) > 0`. -/
theorem wilsonPartitionFunction_pos {N : ℕ} {Λ : Finset Link} (β : ℝ) (P : Finset Plaquette) :
    0 < ∫ U : FiniteGaugeConfig N Λ,
      Real.exp (-wilsonAction β P (extendFiniteGaugeConfig U))
      ∂(finiteLatticeHaarMeasure N Λ) := by
  let f : FiniteGaugeConfig N Λ → ℝ :=
    fun U => Real.exp (-wilsonAction β P (extendFiniteGaugeConfig U))
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (continuous_wilsonAction_finite β P).neg
  have hne : (Set.univ : Set (FiniteGaugeConfig N Λ)).Nonempty :=
    ⟨fun _ => 1, Set.mem_univ _⟩
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hf_cont.continuousOn
  have hpos : 0 < f U₀ := Real.exp_pos _
  have hle : ∫ _U : FiniteGaugeConfig N Λ, f U₀ ∂(finiteLatticeHaarMeasure N Λ) ≤
      ∫ U : FiniteGaugeConfig N Λ, f U ∂(finiteLatticeHaarMeasure N Λ) := by
    refine integral_mono (integrable_const (f U₀)) (integrable_wilsonBoltzmann_finite β P) ?_
    intro U
    exact hmin (Set.mem_univ U)
  have hconst : ∫ _U : FiniteGaugeConfig N Λ, f U₀ ∂(finiteLatticeHaarMeasure N Λ) = f U₀ := by
    simp [integral_const]
  linarith

end YangMillsMassGap.Research.SUNHaar
