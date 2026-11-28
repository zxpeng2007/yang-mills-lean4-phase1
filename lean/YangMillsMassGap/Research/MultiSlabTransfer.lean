import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LatticeRP
import YangMillsMassGap.Research.OSCompletion
import YangMillsMassGap.Research.LatticeOSTransfer
import YangMillsMassGap.Research.BalabanSmallField
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Multi-Slab Temporal-Axial-Gauge Markov Factorization & Positivity-Improving Transfer Operator
# (`YM-OSL03` & `YM-OSL04`)

This module closes Red-Team Finding `RT3-2` by proving the exact multi-slab Markov chain
factorization of the finite symmetric-box 4D `SU(N)` Wilson Gibbs measure into iterated powers
of the symmetric single-slab transfer operator, together with strict positivity-improving and
Perron–Frobenius ground-state uniqueness of that transfer operator:

1. **Exact Multi-Slab Temporal-Gauge Factorization (`YM-OSL03`)**:
   - Defines spatial time-slice geometry (`sliceSites`, `sliceLinks`, `slicePlaquettes`),
     single-slice configuration space `SliceConfig N Ls := (l : sliceLinks Ls) → SUN N` with
     normalized product Haar probability measure `sliceHaarMeasure N Ls`, spatial Wilson action
     `sliceSpatialAction`, inter-slice temporal-gauge plaquette action `interSliceTemporalAction`,
     symmetric 1-step transfer kernel `wilsonTransferKernel`, and integral transfer operator
     `transferOp`.
   - **(a) Exact Temporal-Gauge Reduction**: Using `BalabanSmallField.axialGaugeTransform` and
     bi-invariance of `SUNHaar.sunHaarMeasure N`, proves that for every gauge-invariant continuous
     observable supported in `Λ.boxLinks`, the 4D box Wilson integral equals the integral over
     only the `2 * Λ.Lt + 1` spatial slices with all temporal links fixed to `1`.
   - **(b) Exact Markov Chain Partition Function**:
     `(boxWilsonPartitionFn (sunHaarMeasure N) β Λ : ℂ) = ∫ A, bdyWeight A * ((transferOp)^[2 * Λ.Lt] bdyWeight A) dμ`.
   - **(c) Exact Multi-Slab `timeShiftConfig` Two-Point Correlator**:
     Connects `timeShiftConfig n` directly to the `n`-th iterate `(transferOp)^[n]`, proving the
     exact contraction identity for any two continuous slice-gauge-invariant observables at
     `t₀` and `t₀ + n` inside `[-Λ.Lt, Λ.Lt]`.

2. **Positivity-Improving Lattice Transfer Operator & Vacuum Uniqueness (`YM-OSL04`)**:
   - **(a)** Strict positivity `0 < K ≤ 1`, symmetry `K(A, B) = K(B, A)`, and joint continuity of
     `wilsonTransferKernel`.
   - **(b)** Self-adjointness on `C(SliceConfig N Ls, ℂ)` and explicit Hilbert–Schmidt `L²` bound
     with `M² = ∫∫ K(A, B)² dμ(B) dμ(A) > 0`.
   - **(c)** Strict positivity-improving property: any continuous `f ≥ 0` not identically zero
     satisfies `(transferOp f)(A).re > 0` for every `A`.
   - **(d)** Perron–Frobenius / Krein–Rutman strict ground-state uniqueness: if `φ > 0` is a
     continuous eigenfunction with eigenvalue `λ > 0`, every continuous (real or complex)
     eigenfunction with eigenvalue `λ` is a scalar multiple of `φ`.
-/

noncomputable section

open scoped BigOperators ENNReal
open YangMillsMassGap MeasureTheory Topology Filter

namespace YangMillsMassGap.Research.MultiSlabTransfer

/-! ## 1. Spatial Time-Slice Geometry and Embeddings into 4D `SymmetricBox` -/

/-- All 3D spatial sites in `[-Ls, Ls]³`. -/
def sliceSites (Ls : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(Ls : ℤ)) (Ls : ℤ)

/-- Shift a 3D spatial site `y` by `+e_i` in spatial direction `i ∈ {0, 1, 2}`. -/
def shiftSpatialSite (y : Fin 3 → ℤ) (i : Fin 3) : Fin 3 → ℤ :=
  fun j => y j + if j = i then 1 else 0

/-- All oriented nearest-neighbor spatial links inside `[-Ls, Ls]³`. -/
def sliceLinks (Ls : ℕ) : Finset ((Fin 3 → ℤ) × Fin 3) :=
  ((sliceSites Ls) ×ˢ (Finset.univ : Finset (Fin 3))).filter fun l =>
    shiftSpatialSite l.1 l.2 ∈ sliceSites Ls

/-- All positively ordered spatial plaquettes `(y, i, j)` (`i < j`) inside `[-Ls, Ls]³`. -/
def slicePlaquettes (Ls : ℕ) : Finset ((Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) :=
  ((sliceSites Ls) ×ˢ (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 })).filter fun p =>
    shiftSpatialSite p.1 p.2.1.1 ∈ sliceSites Ls ∧
    shiftSpatialSite p.1 p.2.1.2 ∈ sliceSites Ls ∧
    shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 ∈ sliceSites Ls

/-- Embed a 3D spatial site `y` at Euclidean time `t` into a 4D site `(t, y₀, y₁, y₂)`. -/
def embedSite (t : ℤ) (y : Fin 3 → ℤ) : Site :=
  fun μ => Fin.cases (motive := fun _ => ℤ) t y μ

/-- Extract the 3D spatial coordinates `(x₁, x₂, x₃)` of a 4D site `x`. -/
def spatialCoords (x : Site) : Fin 3 → ℤ :=
  fun i => x i.succ

/-- Embed a 3D spatial direction `i ∈ Fin 3` as a 4D spatial direction `i.succ ∈ {1, 2, 3}`. -/
def embedDir (i : Fin 3) : Fin 4 :=
  i.succ

/-- Embed a 3D spatial link `(y, i)` at Euclidean time `t` as a 4D spatial link. -/
def embedLink (t : ℤ) (l : (Fin 3 → ℤ) × Fin 3) : Link :=
  ⟨embedSite t l.1, embedDir l.2⟩

/-- Embed a 3D spatial plaquette `(y, i, j)` at Euclidean time `t` as a 4D spatial plaquette. -/
def embedPlaquette (t : ℤ) (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) : Plaquette :=
  ⟨embedSite t p.1, embedDir p.2.1.1, embedDir p.2.1.2,
    ne_of_lt (Fin.succ_lt_succ_iff.mpr p.2.2)⟩

/-- Embed a temporal plaquette between times `t` and `t + 1` above spatial link `l = (y, i)`. -/
def embedTemporalPlaquette (t : ℤ) (l : (Fin 3 → ℤ) × Fin 3) : Plaquette :=
  ⟨embedSite t l.1, 0, embedDir l.2, (Fin.succ_ne_zero l.2).symm⟩

lemma embedSite_zero (t : ℤ) (y : Fin 3 → ℤ) : embedSite t y 0 = t :=
  rfl

lemma embedSite_succ (t : ℤ) (y : Fin 3 → ℤ) (i : Fin 3) :
    embedSite t y i.succ = y i :=
  rfl

lemma spatialCoords_embedSite (t : ℤ) (y : Fin 3 → ℤ) :
    spatialCoords (embedSite t y) = y :=
  rfl

lemma embedSite_spatialCoords (x : Site) :
    embedSite (x 0) (spatialCoords x) = x := by
  funext μ
  refine Fin.cases ?_ ?_ μ
  · rfl
  · intro i; rfl

lemma embedDir_ne_zero (i : Fin 3) : embedDir i ≠ 0 :=
  Fin.succ_ne_zero i

lemma shiftSite_embedSite_zero (t : ℤ) (y : Fin 3 → ℤ) :
    shiftSite (embedSite t y) 0 = embedSite (t + 1) y := by
  funext μ
  refine Fin.cases ?_ ?_ μ
  · simp [shiftSite, unitStep, embedSite]
  · intro i
    simp [shiftSite, unitStep, embedSite]

lemma shiftSite_embedSite_embedDir (t : ℤ) (y : Fin 3 → ℤ) (i : Fin 3) :
    shiftSite (embedSite t y) (embedDir i) = embedSite t (shiftSpatialSite y i) := by
  funext μ
  refine Fin.cases ?_ ?_ μ
  · simp [shiftSite, unitStep, embedSite, embedDir, (Fin.succ_ne_zero i).symm]
  · intro j
    simp [shiftSite, unitStep, embedSite, embedDir, shiftSpatialSite]

lemma timeShiftSite_embedSite (n : ℕ) (t : ℤ) (y : Fin 3 → ℤ) :
    timeShiftSite n (embedSite t y) = embedSite (t + (n : ℤ)) y := by
  funext μ
  refine Fin.cases ?_ ?_ μ
  · simp [timeShiftSite, embedSite]
  · intro i
    simp [timeShiftSite, embedSite]

lemma mem_sliceSites_iff (Ls : ℕ) (y : Fin 3 → ℤ) :
    y ∈ sliceSites Ls ↔ ∀ i : Fin 3, -(Ls : ℤ) ≤ y i ∧ y i ≤ (Ls : ℤ) := by
  unfold sliceSites
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

lemma mem_sliceLinks_iff (Ls : ℕ) (l : (Fin 3 → ℤ) × Fin 3) :
    l ∈ sliceLinks Ls ↔ l.1 ∈ sliceSites Ls ∧ shiftSpatialSite l.1 l.2 ∈ sliceSites Ls := by
  unfold sliceLinks
  rw [Finset.mem_filter, Finset.mem_product]
  simp

lemma mem_slicePlaquettes_iff (Ls : ℕ)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) :
    p ∈ slicePlaquettes Ls ↔
      p.1 ∈ sliceSites Ls ∧
      shiftSpatialSite p.1 p.2.1.1 ∈ sliceSites Ls ∧
      shiftSpatialSite p.1 p.2.1.2 ∈ sliceSites Ls ∧
      shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 ∈ sliceSites Ls := by
  unfold slicePlaquettes
  rw [Finset.mem_filter, Finset.mem_product]
  simp

lemma embedSite_mem_boxSites_iff (Λ : SymmetricBox) (t : ℤ) (y : Fin 3 → ℤ) :
    embedSite t y ∈ Λ.boxSites ↔
      (-(Λ.Lt : ℤ) ≤ t ∧ t ≤ (Λ.Lt : ℤ)) ∧ y ∈ sliceSites Λ.Ls := by
  rw [LatticeOSTransfer.mem_boxSites_iff, mem_sliceSites_iff]
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have h0 := h 0
      simpa [embedSite_zero, Finset.mem_Icc] using h0
    · have hi := h i.succ
      simpa [embedSite_succ, Fin.succ_ne_zero, Finset.mem_Icc] using hi
  · rintro ⟨ht, hy⟩ μ
    refine Fin.cases ?_ ?_ μ
    · simpa [embedSite_zero, Finset.mem_Icc] using ht
    · intro i
      simpa [embedSite_succ, Fin.succ_ne_zero, Finset.mem_Icc] using hy i

lemma embedLink_mem_boxLinks_iff (Λ : SymmetricBox) (t : ℤ) (l : (Fin 3 → ℤ) × Fin 3) :
    embedLink t l ∈ Λ.boxLinks ↔
      (-(Λ.Lt : ℤ) ≤ t ∧ t ≤ (Λ.Lt : ℤ)) ∧ l ∈ sliceLinks Λ.Ls := by
  rw [LatticeOSTransfer.mem_boxLinks_iff, mem_sliceLinks_iff]
  unfold embedLink
  simp only [shiftSite_embedSite_embedDir, embedSite_mem_boxSites_iff]
  tauto

lemma embedPlaquette_mem_boxPlaquettes_iff (Λ : SymmetricBox) (t : ℤ)
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 }) :
    embedPlaquette t p ∈ Λ.boxPlaquettes ↔
      (-(Λ.Lt : ℤ) ≤ t ∧ t ≤ (Λ.Lt : ℤ)) ∧ p ∈ slicePlaquettes Λ.Ls := by
  rw [LatticeOSTransfer.mem_boxPlaquettes_iff, mem_slicePlaquettes_iff]
  unfold embedPlaquette
  simp only [shiftSite_embedSite_embedDir, embedSite_mem_boxSites_iff]
  have hlt : embedDir p.2.1.1 < embedDir p.2.1.2 := Fin.succ_lt_succ_iff.mpr p.2.2
  simp only [hlt, true_and]
  tauto

lemma embedTemporalPlaquette_mem_boxPlaquettes_iff (Λ : SymmetricBox) (t : ℤ)
    (l : (Fin 3 → ℤ) × Fin 3) :
    embedTemporalPlaquette t l ∈ Λ.boxPlaquettes ↔
      (-(Λ.Lt : ℤ) ≤ t ∧ t + 1 ≤ (Λ.Lt : ℤ)) ∧ l ∈ sliceLinks Λ.Ls := by
  rw [LatticeOSTransfer.mem_boxPlaquettes_iff, mem_sliceLinks_iff]
  unfold embedTemporalPlaquette
  simp only [shiftSite_embedSite_zero, shiftSite_embedSite_embedDir, embedSite_mem_boxSites_iff]
  have hlt : (0 : Fin 4) < embedDir l.2 := Fin.succ_pos l.2
  simp only [hlt, true_and]
  constructor
  · rintro ⟨⟨⟨ht1, _⟩, hy1⟩, ⟨⟨_, ht2⟩, _⟩, ⟨_, hy2⟩, _⟩
    exact ⟨⟨ht1, ht2⟩, hy1, hy2⟩
  · rintro ⟨⟨ht1, ht2⟩, hy1, hy2⟩
    exact ⟨⟨⟨ht1, by omega⟩, hy1⟩, ⟨⟨by omega, ht2⟩, hy1⟩,
      ⟨⟨ht1, by omega⟩, hy2⟩, ⟨⟨by omega, ht2⟩, hy2⟩⟩

/-- Time coordinate of the `k`-th slice (`k ∈ Fin (2 * Λ.Lt + 1)`): `-Λ.Lt + k`. -/
def sliceTime (Λ : SymmetricBox) (k : Fin (2 * Λ.Lt + 1)) : ℤ :=
  -(Λ.Lt : ℤ) + (k : ℤ)

lemma sliceTime_bounds (Λ : SymmetricBox) (k : Fin (2 * Λ.Lt + 1)) :
    -(Λ.Lt : ℤ) ≤ sliceTime Λ k ∧ sliceTime Λ k ≤ (Λ.Lt : ℤ) := by
  unfold sliceTime
  omega

lemma sliceTime_succ (Λ : SymmetricBox) (k : Fin (2 * Λ.Lt)) :
    sliceTime Λ k.succ = sliceTime Λ k.castSucc + 1 := by
  unfold sliceTime
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

lemma sliceTime_castSucc_bounds (Λ : SymmetricBox) (k : Fin (2 * Λ.Lt)) :
    -(Λ.Lt : ℤ) ≤ sliceTime Λ k.castSucc ∧ sliceTime Λ k.castSucc + 1 ≤ (Λ.Lt : ℤ) := by
  unfold sliceTime
  simp only [Fin.val_castSucc]
  omega

/-- Index `k : Fin (2 * Λ.Lt + 1)` corresponding to a time coordinate `t ∈ [-Λ.Lt, Λ.Lt]`. -/
def timeToSliceIdx (Λ : SymmetricBox) (t : ℤ) (ht : -(Λ.Lt : ℤ) ≤ t ∧ t ≤ (Λ.Lt : ℤ)) :
    Fin (2 * Λ.Lt + 1) :=
  ⟨(t + (Λ.Lt : ℤ)).toNat, by omega⟩

lemma sliceTime_timeToSliceIdx (Λ : SymmetricBox) (t : ℤ)
    (ht : -(Λ.Lt : ℤ) ≤ t ∧ t ≤ (Λ.Lt : ℤ)) :
    sliceTime Λ (timeToSliceIdx Λ t ht) = t := by
  unfold sliceTime timeToSliceIdx
  simp only
  omega

lemma timeToSliceIdx_sliceTime (Λ : SymmetricBox) (k : Fin (2 * Λ.Lt + 1)) :
    timeToSliceIdx Λ (sliceTime Λ k) (sliceTime_bounds Λ k) = k := by
  ext
  unfold sliceTime timeToSliceIdx
  simp only
  omega

/-! ## 2. Slice Configurations, Haar Measure, Wilson Actions & Transfer Operator -/

/-- Single-slice `SU(N)` gauge field configuration space on `sliceLinks Ls`. -/
abbrev SliceConfig (N : ℕ) (Ls : ℕ) := (l : sliceLinks Ls) → SUN N

/-- Normalized product Haar probability measure on a single time slice. -/
def sliceHaarMeasure (N : ℕ) (Ls : ℕ) : Measure (SliceConfig N Ls) :=
  Measure.pi (fun _ : sliceLinks Ls => SUNHaar.sunHaarMeasure N)

instance instIsProbabilityMeasure_sliceHaarMeasure (N : ℕ) (Ls : ℕ) :
    IsProbabilityMeasure (sliceHaarMeasure N Ls) := by
  unfold sliceHaarMeasure
  infer_instance

instance instIsOpenPosMeasure_sliceHaarMeasure (N : ℕ) (Ls : ℕ) :
    (sliceHaarMeasure N Ls).IsOpenPosMeasure := by
  unfold sliceHaarMeasure
  infer_instance

/-- Extract the spatial slice configuration at Euclidean time `t` from a 4D configuration `U`. -/
def extractSlice {N : ℕ} {Ls : ℕ} (t : ℤ) (U : GaugeConfig N) : SliceConfig N Ls :=
  fun l => U (embedLink t l.1)

/-- Exact intertwining of `timeShiftConfig` with `extractSlice`:
    extracting slice `t₀` after shifting by `n` equals extracting slice `t₀ + n`. -/
theorem extractSlice_timeShiftConfig {N : ℕ} {Ls : ℕ} (t₀ : ℤ) (n : ℕ) (U : GaugeConfig N) :
    extractSlice (Ls := Ls) t₀ (timeShiftConfig n U) = extractSlice (t₀ + (n : ℤ)) U := by
  funext l
  simp only [extractSlice, timeShiftConfig, embedLink, timeShiftSite_embedSite]

/-- 3D spatial gauge transformation acting on a single time-slice configuration. -/
def sliceGaugeAct {N : ℕ} {Ls : ℕ} (h : (Fin 3 → ℤ) → SUN N) (A : SliceConfig N Ls) :
    SliceConfig N Ls :=
  fun l => h l.1.1 * A l * (h (shiftSpatialSite l.1.1 l.1.2))⁻¹

/-- A 4D gauge transformation restricts on slice `t` to a 3D spatial gauge transformation. -/
theorem extractSlice_gaugeAct {N : ℕ} {Ls : ℕ} (t : ℤ) (g : GaugeTransform N) (U : GaugeConfig N) :
    extractSlice (Ls := Ls) t (gaugeAct g U) =
      sliceGaugeAct (fun y => g (embedSite t y)) (extractSlice t U) := by
  funext l
  simp only [extractSlice, gaugeAct, sliceGaugeAct, embedLink, shiftSite_embedSite_embedDir]

/-- Extend a single-slice configuration `A` statically across all times (with temporal links `1`). -/
def extendSlice {N : ℕ} {Ls : ℕ} (A : SliceConfig N Ls) : GaugeConfig N :=
  fun l =>
    match l.dir with
    | ⟨0, _⟩ => 1
    | ⟨i + 1, hi⟩ =>
      let sl : (Fin 3 → ℤ) × Fin 3 := (spatialCoords l.site, ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
      if h : sl ∈ sliceLinks Ls then A ⟨sl, h⟩ else 1

lemma extendSlice_embedLink {N : ℕ} {Ls : ℕ} (A : SliceConfig N Ls) (t : ℤ)
    (l : sliceLinks Ls) :
    extendSlice A (embedLink t l.1) = A l := by
  rcases l with ⟨⟨y, i⟩, hl⟩
  simp only [extendSlice, embedLink, embedDir, Fin.succ, spatialCoords_embedSite, Fin.eta,
    hl, ↓reduceDIte]

/-- Single-slice spatial Wilson action `S_sp(β, Ls; A) = β ∑_{p ∈ slicePlaquettes Ls} s_p(A)`. -/
def sliceSpatialAction {N : ℕ} (β : ℝ) (Ls : ℕ) (A : SliceConfig N Ls) : ℝ :=
  β * ∑ p ∈ slicePlaquettes Ls, wilsonPlaquetteDensity (extendSlice A) (embedPlaquette 0 p)

/-- Inter-slice temporal-gauge plaquette action between consecutive slices `A` and `B`:
    `S_temp(β, Ls; A, B) = β ∑_{l ∈ sliceLinks Ls} (1 - (1 / N) Re Tr(A_l B_l⁻¹))`. -/
def interSliceTemporalAction {N : ℕ} (β : ℝ) (Ls : ℕ) (A B : SliceConfig N Ls) : ℝ :=
  β * ∑ l : sliceLinks Ls,
    (1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (A l * (B l)⁻¹).1).re)

/-- Exact symmetric 1-step Wilson transfer kernel on `SliceConfig N Ls`:
    `K(A, B) = exp(-(1/2) S_sp(A) - S_temp(A, B) - (1/2) S_sp(B))`. -/
def wilsonTransferKernel (N : ℕ) (β : ℝ) (Ls : ℕ) (A B : SliceConfig N Ls) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls A
    - interSliceTemporalAction β Ls A B
    - (1 / 2 : ℝ) * sliceSpatialAction β Ls B)

/-- 1-step lattice Wilson transfer operator `(T f)(A) = ∫ K(A, B) f(B) dμ(B)`. -/
def transferOp (N : ℕ) (β : ℝ) (Ls : ℕ) (f : SliceConfig N Ls → ℂ)
    (A : SliceConfig N Ls) : ℂ :=
  ∫ B : SliceConfig N Ls, (wilsonTransferKernel N β Ls A B : ℂ) * f B
    ∂(sliceHaarMeasure N Ls)

/-- Half-slice boundary weight `w_bdy(A) = exp(-(1/2) S_sp(A))` for free temporal boundaries. -/
def bdyWeight (N : ℕ) (β : ℝ) (Ls : ℕ) (A : SliceConfig N Ls) : ℂ :=
  (Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls A) : ℂ)

lemma interSliceTemporalAction_symm {N : ℕ} (β : ℝ) (Ls : ℕ) (A B : SliceConfig N Ls) :
    interSliceTemporalAction β Ls A B = interSliceTemporalAction β Ls B A := by
  unfold interSliceTemporalAction
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hinv : (A l * (B l)⁻¹)⁻¹ = B l * (A l)⁻¹ := by
    rw [mul_inv_rev, inv_inv]
  have htr : (Matrix.trace (A l * (B l)⁻¹).1).re = (Matrix.trace (B l * (A l)⁻¹).1).re := by
    rw [← hinv, LatticeOSTransfer.re_trace_inv]
  rw [htr]

theorem wilsonTransferKernel_symm (N : ℕ) (β : ℝ) (Ls : ℕ) (A B : SliceConfig N Ls) :
    wilsonTransferKernel N β Ls A B = wilsonTransferKernel N β Ls B A := by
  unfold wilsonTransferKernel
  rw [interSliceTemporalAction_symm]
  ring_nf

theorem wilsonTransferKernel_pos (N : ℕ) (β : ℝ) (Ls : ℕ) (A B : SliceConfig N Ls) :
    0 < wilsonTransferKernel N β Ls A B :=
  Real.exp_pos _

lemma continuous_extendSlice_apply {N : ℕ} {Ls : ℕ} (l : Link) :
    Continuous (fun A : SliceConfig N Ls => extendSlice A l) := by
  unfold extendSlice
  cases hd : l.dir with
  | mk d hd' =>
    cases d with
    | zero => exact continuous_const
    | succ i =>
      dsimp only
      split_ifs with h
      · exact continuous_apply
          (⟨(spatialCoords l.site, ⟨i, Nat.lt_of_succ_lt_succ hd'⟩), h⟩ : sliceLinks Ls)
      · exact continuous_const

lemma continuous_sliceSpatialAction (N : ℕ) (β : ℝ) (Ls : ℕ) :
    Continuous (sliceSpatialAction (N := N) β Ls) := by
  unfold sliceSpatialAction
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  unfold wilsonPlaquetteDensity plaquetteHolonomy
  have h1 := continuous_extendSlice_apply (N := N) (Ls := Ls)
    ⟨(embedPlaquette 0 p).site, (embedPlaquette 0 p).dir1⟩
  have h2 := continuous_extendSlice_apply (N := N) (Ls := Ls)
    ⟨shiftSite (embedPlaquette 0 p).site (embedPlaquette 0 p).dir1, (embedPlaquette 0 p).dir2⟩
  have h3 := continuous_extendSlice_apply (N := N) (Ls := Ls)
    ⟨shiftSite (embedPlaquette 0 p).site (embedPlaquette 0 p).dir2, (embedPlaquette 0 p).dir1⟩
  have h4 := continuous_extendSlice_apply (N := N) (Ls := Ls)
    ⟨(embedPlaquette 0 p).site, (embedPlaquette 0 p).dir2⟩
  have hhol : Continuous (fun A : SliceConfig N Ls =>
      (plaquetteHolonomy (extendSlice A) (embedPlaquette 0 p)).1) :=
    continuous_subtype_val.comp (((h1.mul h2).mul h3.inv).mul h4.inv)
  have htr : Continuous (fun A : SliceConfig N Ls =>
      Matrix.trace (plaquetteHolonomy (extendSlice A) (embedPlaquette 0 p)).1) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hhol)
  exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp htr))

lemma continuous_interSliceTemporalAction (N : ℕ) (β : ℝ) (Ls : ℕ) :
    Continuous (Function.uncurry (interSliceTemporalAction (N := N) β Ls)) := by
  unfold Function.uncurry interSliceTemporalAction
  refine continuous_const.mul (continuous_finsetSum _ fun l _ => ?_)
  have hmul : Continuous (fun q : SliceConfig N Ls × SliceConfig N Ls =>
      (q.1 l * (q.2 l)⁻¹).1) :=
    continuous_subtype_val.comp
      (((continuous_apply l).comp continuous_fst).mul
        ((continuous_apply l).comp continuous_snd).inv)
  have htr : Continuous (fun q : SliceConfig N Ls × SliceConfig N Ls =>
      Matrix.trace (q.1 l * (q.2 l)⁻¹).1) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hmul)
  exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp htr))

lemma continuous_wilsonTransferKernel_pair (N : ℕ) (β : ℝ) (Ls : ℕ) :
    Continuous (fun q : SliceConfig N Ls × SliceConfig N Ls =>
      wilsonTransferKernel N β Ls q.1 q.2) := by
  unfold wilsonTransferKernel
  exact Real.continuous_exp.comp
    ((((continuous_const.mul ((continuous_sliceSpatialAction N β Ls).comp continuous_fst)).sub
      (continuous_interSliceTemporalAction N β Ls)).sub
      (continuous_const.mul ((continuous_sliceSpatialAction N β Ls).comp continuous_snd))))

theorem continuous_wilsonTransferKernel (N : ℕ) (β : ℝ) (Ls : ℕ) :
    Continuous (Function.uncurry (wilsonTransferKernel N β Ls)) :=
  continuous_wilsonTransferKernel_pair N β Ls

lemma continuous_pair_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {K : X → X → Z}
    (hK : Continuous (fun q : X × X => K q.1 q.2))
    {f g : Y → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => K (f y) (g y)) :=
  hK.comp (hf.prodMk hg)

lemma continuous_wilsonTransferKernel_right (N : ℕ) (β : ℝ) (Ls : ℕ) (A : SliceConfig N Ls) :
    Continuous (fun B : SliceConfig N Ls => wilsonTransferKernel N β Ls A B) :=
  continuous_pair_comp (continuous_wilsonTransferKernel_pair N β Ls) continuous_const continuous_id

lemma continuous_bdyWeight (N : ℕ) (β : ℝ) (Ls : ℕ) :
    Continuous (bdyWeight N β Ls) :=
  Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_sliceSpatialAction N β Ls)))

lemma continuous_transferOp (N : ℕ) (β : ℝ) (Ls : ℕ) {f : SliceConfig N Ls → ℂ}
    (hf : Continuous f) :
    Continuous (transferOp N β Ls f) := by
  have h := continuous_parametric_integral_of_continuous (μ := sliceHaarMeasure N Ls)
    (f := fun A B => (wilsonTransferKernel N β Ls A B : ℂ) * f B)
    ((Complex.continuous_ofReal.comp (continuous_wilsonTransferKernel N β Ls)).mul
      (hf.comp continuous_snd)) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

lemma continuous_transferOp_iterate (N : ℕ) (β : ℝ) (Ls : ℕ) (m : ℕ)
    {f : SliceConfig N Ls → ℂ} (hf : Continuous f) :
    Continuous ((transferOp N β Ls)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact continuous_transferOp N β Ls ih

lemma integrable_continuous_compact {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ## 3. Exact Temporal-Gauge Reduction on `SymmetricBox` (`YM-OSL03` Part (a)) -/

/-- Multi-slice configuration space `Fin (2 * Λ.Lt + 1) → SliceConfig N Λ.Ls`. -/
abbrev MultiSliceConfig (N : ℕ) (Λ : SymmetricBox) :=
  Fin (2 * Λ.Lt + 1) → SliceConfig N Λ.Ls

/-- Normalized product Haar probability measure on multi-slice configurations. -/
def multiSliceHaarMeasure (N : ℕ) (Λ : SymmetricBox) : Measure (MultiSliceConfig N Λ) :=
  Measure.pi (fun _ : Fin (2 * Λ.Lt + 1) => sliceHaarMeasure N Λ.Ls)

instance instIsProbabilityMeasure_multiSliceHaarMeasure (N : ℕ) (Λ : SymmetricBox) :
    IsProbabilityMeasure (multiSliceHaarMeasure N Λ) := by
  unfold multiSliceHaarMeasure
  infer_instance

/-- Predicate selecting temporal links (`l.dir = 0`) among box links. -/
def isTemporalBoxLink {Λ : SymmetricBox} (l : Λ.boxLinks) : Prop :=
  l.1.dir = 0

instance {Λ : SymmetricBox} (l : Λ.boxLinks) : Decidable (isTemporalBoxLink l) := by
  unfold isTemporalBoxLink; infer_instance

/-- Bijection between `Fin (2 * Λ.Lt + 1) × sliceLinks Λ.Ls` and the spatial box links
    `{ l : Λ.boxLinks // ¬ isTemporalBoxLink l }`. -/
def spatialBoxLinkEquiv (Λ : SymmetricBox) :
    Fin (2 * Λ.Lt + 1) × sliceLinks Λ.Ls ≃ { l : Λ.boxLinks // ¬ isTemporalBoxLink l } where
  toFun p :=
    ⟨⟨embedLink (sliceTime Λ p.1) p.2.1,
      (embedLink_mem_boxLinks_iff Λ (sliceTime Λ p.1) p.2.1).mpr
        ⟨sliceTime_bounds Λ p.1, p.2.2⟩⟩,
      embedDir_ne_zero p.2.1.2⟩
  invFun l :=
    let ht : -(Λ.Lt : ℤ) ≤ l.1.1.site 0 ∧ l.1.1.site 0 ≤ (Λ.Lt : ℤ) := by
      have hsite := ((LatticeOSTransfer.mem_boxLinks_iff Λ l.1.1).mp l.1.2).1
      have h0 := (LatticeOSTransfer.mem_boxSites_iff Λ l.1.1.site).mp hsite 0
      simpa [Finset.mem_Icc] using h0
    let i : Fin 3 := l.1.1.dir.pred l.2
    let sl : (Fin 3 → ℤ) × Fin 3 := (spatialCoords l.1.1.site, i)
    have hsl : sl ∈ sliceLinks Λ.Ls := by
      have hbl : embedLink (l.1.1.site 0) sl ∈ Λ.boxLinks := by
        have heq : embedLink (l.1.1.site 0) sl = l.1.1 := by
          rcases l with ⟨⟨⟨x, d⟩, hbl⟩, hne⟩
          have hpred : (d.pred hne).succ = d := Fin.succ_pred d hne
          change Link.mk (embedSite (x 0) (spatialCoords x)) (d.pred hne).succ = Link.mk x d
          rw [embedSite_spatialCoords, hpred]
        rw [heq]
        exact l.1.2
      exact ((embedLink_mem_boxLinks_iff Λ (l.1.1.site 0) sl).mp hbl).2
    (timeToSliceIdx Λ (l.1.1.site 0) ht, ⟨sl, hsl⟩)
  left_inv p := by
    rcases p with ⟨k, ⟨⟨y, i⟩, hl⟩⟩
    ext1
    · simp only [embedLink, embedSite_zero, timeToSliceIdx_sliceTime]
    · apply Subtype.ext
      simp only [embedLink, embedDir, spatialCoords_embedSite, Fin.pred_succ]
  right_inv l := by
    rcases l with ⟨⟨⟨x, d⟩, hbl⟩, hne⟩
    apply Subtype.ext
    apply Subtype.ext
    have hpred : (d.pred hne).succ = d := Fin.succ_pred d hne
    dsimp only [embedLink, embedDir]
    rw [sliceTime_timeToSliceIdx, embedSite_spatialCoords, hpred]

/-- Build a finite-box configuration in temporal gauge (`U_{x, 0} = 1`) from a multi-slice
    spatial configuration `S : MultiSliceConfig N Λ`. -/
def temporalGaugeBoxConfig {N : ℕ} (Λ : SymmetricBox) (S : MultiSliceConfig N Λ) :
    FiniteBoxConfig N Λ :=
  fun l =>
    if h : isTemporalBoxLink l then 1
    else
      let p := (spatialBoxLinkEquiv Λ).symm ⟨l, h⟩
      S p.1 p.2

lemma temporalGaugeBoxConfig_temporal {N : ℕ} (Λ : SymmetricBox) (S : MultiSliceConfig N Λ)
    (l : Link) (hdir : l.dir = 0) :
    extendBoxConfig (temporalGaugeBoxConfig Λ S) l = 1 := by
  unfold extendBoxConfig
  split_ifs with hl
  · simp only [temporalGaugeBoxConfig, isTemporalBoxLink, hdir, ↓reduceDIte]
  · rfl

lemma extractSlice_temporalGaugeBoxConfig {N : ℕ} (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) (k : Fin (2 * Λ.Lt + 1)) :
    extractSlice (sliceTime Λ k) (extendBoxConfig (temporalGaugeBoxConfig Λ S)) = S k := by
  funext sl
  have hmem : embedLink (sliceTime Λ k) sl.1 ∈ Λ.boxLinks :=
    (embedLink_mem_boxLinks_iff Λ (sliceTime Λ k) sl.1).mpr ⟨sliceTime_bounds Λ k, sl.2⟩
  have hne : ¬ isTemporalBoxLink ⟨embedLink (sliceTime Λ k) sl.1, hmem⟩ :=
    embedDir_ne_zero sl.1.2
  simp only [extractSlice, extendBoxConfig, hmem, ↓reduceDIte, temporalGaugeBoxConfig, hne]
  have hinv : (spatialBoxLinkEquiv Λ).symm ⟨⟨embedLink (sliceTime Λ k) sl.1, hmem⟩, hne⟩ = (k, sl) :=
    (spatialBoxLinkEquiv Λ).symm_apply_apply (k, sl)
  rw [hinv]

/-- Currying equivalence `(α × β → X) ≃ᵐ (α → β → X)` preserving product measures. -/
def piProdCurryEquiv (α β X : Type*) [MeasurableSpace X] :
    (α × β → X) ≃ᵐ (α → β → X) where
  toFun f a b := f (a, b)
  invFun g p := g p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro a
    rw [measurable_pi_iff]
    intro b
    exact measurable_pi_apply (a, b)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro p
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

lemma measurePreserving_piProdCurryEquiv {α β X : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (piProdCurryEquiv α β X)
      (Measure.pi fun _ : α × β => μ)
      (Measure.pi fun _ : α => Measure.pi fun _ : β => μ) := by
  have hsymm : MeasurePreserving (piProdCurryEquiv α β X).symm
      (Measure.pi fun _ : α => Measure.pi fun _ : β => μ)
      (Measure.pi fun _ : α × β => μ) := by
    refine ⟨(piProdCurryEquiv α β X).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (piProdCurryEquiv α β X).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (piProdCurryEquiv α β X).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun a => Set.univ.pi (fun b => s (a, b))) := by
      ext g
      simp [piProdCurryEquiv]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : α × β => μ (s p))).symm
  exact hsymm.symm

/-- Measurable equivalence identifying spatial box configurations with `MultiSliceConfig N Λ`. -/
def spatialToMultiSliceEquiv (N : ℕ) (Λ : SymmetricBox) :
    ({ l : Λ.boxLinks // ¬ isTemporalBoxLink l } → SUN N) ≃ᵐ MultiSliceConfig N Λ :=
  (MeasurableEquiv.piCongrLeft (fun _ => SUN N) (spatialBoxLinkEquiv Λ)).symm.trans
    (piProdCurryEquiv (Fin (2 * Λ.Lt + 1)) (sliceLinks Λ.Ls) (SUN N))

lemma measurePreserving_spatialToMultiSliceEquiv (N : ℕ) (Λ : SymmetricBox) :
    MeasurePreserving (spatialToMultiSliceEquiv N Λ)
      (Measure.pi fun _ : { l : Λ.boxLinks // ¬ isTemporalBoxLink l } => SUNHaar.sunHaarMeasure N)
      (multiSliceHaarMeasure N Λ) := by
  unfold spatialToMultiSliceEquiv multiSliceHaarMeasure sliceHaarMeasure
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : { l : Λ.boxLinks // ¬ isTemporalBoxLink l } => SUN N)
        (spatialBoxLinkEquiv Λ)).symm
      (Measure.pi fun _ : { l : Λ.boxLinks // ¬ isTemporalBoxLink l } => SUNHaar.sunHaarMeasure N)
      (Measure.pi fun _ : Fin (2 * Λ.Lt + 1) × sliceLinks Λ.Ls => SUNHaar.sunHaarMeasure N) :=
    (measurePreserving_piCongrLeft
      (fun _ : { l : Λ.boxLinks // ¬ isTemporalBoxLink l } => SUNHaar.sunHaarMeasure N)
      (spatialBoxLinkEquiv Λ)).symm
  have h2 := measurePreserving_piProdCurryEquiv
    (α := Fin (2 * Λ.Lt + 1)) (β := sliceLinks Λ.Ls) (SUNHaar.sunHaarMeasure N)
  exact h2.comp h1

/-- Combine temporal box links `T` and multi-slice spatial links `S` into a `FiniteBoxConfig N Λ`. -/
def combineTempMultiSlice {N : ℕ} (Λ : SymmetricBox)
    (T : { l : Λ.boxLinks // isTemporalBoxLink l } → SUN N)
    (S : MultiSliceConfig N Λ) : FiniteBoxConfig N Λ :=
  fun l =>
    if h : isTemporalBoxLink l then T ⟨l, h⟩
    else
      let p := (spatialBoxLinkEquiv Λ).symm ⟨l, h⟩
      S p.1 p.2

lemma continuous_combineTempMultiSlice (N : ℕ) (Λ : SymmetricBox) :
    Continuous (fun q : ({ l : Λ.boxLinks // isTemporalBoxLink l } → SUN N) × MultiSliceConfig N Λ =>
      combineTempMultiSlice Λ q.1 q.2) := by
  refine continuous_pi fun l => ?_
  unfold combineTempMultiSlice
  split_ifs with h
  · exact (continuous_apply (⟨l, h⟩ : { l : Λ.boxLinks // isTemporalBoxLink l })).comp
      continuous_fst
  · set p := (spatialBoxLinkEquiv Λ).symm ⟨l, h⟩
    exact (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_snd)

/-- Measurable equivalence splitting `FiniteBoxConfig N Λ` into temporal links and multi-slice
    spatial configurations. -/
def boxToTempMultiSliceEquiv (N : ℕ) (Λ : SymmetricBox) :
    FiniteBoxConfig N Λ ≃ᵐ
      ({ l : Λ.boxLinks // isTemporalBoxLink l } → SUN N) × MultiSliceConfig N Λ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Λ.boxLinks => SUN N) isTemporalBoxLink).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (spatialToMultiSliceEquiv N Λ))

lemma boxToTempMultiSliceEquiv_symm_apply {N : ℕ} (Λ : SymmetricBox)
    (q : ({ l : Λ.boxLinks // isTemporalBoxLink l } → SUN N) × MultiSliceConfig N Λ) :
    (boxToTempMultiSliceEquiv N Λ).symm q = combineTempMultiSlice Λ q.1 q.2 := by
  apply (boxToTempMultiSliceEquiv N Λ).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext lt
    symm
    change combineTempMultiSlice Λ q.1 q.2 lt.1 = q.1 lt
    simp only [combineTempMultiSlice, lt.2, ↓reduceDIte]
  · funext k sl
    symm
    change combineTempMultiSlice Λ q.1 q.2 (spatialBoxLinkEquiv Λ (k, sl)).1 = q.2 k sl
    simp only [combineTempMultiSlice, (spatialBoxLinkEquiv Λ (k, sl)).2, ↓reduceDIte]
    have hinv : (spatialBoxLinkEquiv Λ).symm (spatialBoxLinkEquiv Λ (k, sl)) = (k, sl) :=
      (spatialBoxLinkEquiv Λ).symm_apply_apply (k, sl)
    rw [hinv]

lemma measurePreserving_boxToTempMultiSliceEquiv (N : ℕ) (Λ : SymmetricBox) :
    MeasurePreserving (boxToTempMultiSliceEquiv N Λ)
      (Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
      ((Measure.pi fun _ : { l : Λ.boxLinks // isTemporalBoxLink l } => SUNHaar.sunHaarMeasure N).prod
        (multiSliceHaarMeasure N Λ)) := by
  unfold boxToTempMultiSliceEquiv
  have h1 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) isTemporalBoxLink
  have h2 := (MeasurePreserving.id
      (Measure.pi fun _ : { l : Λ.boxLinks // isTemporalBoxLink l } =>
        SUNHaar.sunHaarMeasure N)).prod
    (measurePreserving_spatialToMultiSliceEquiv N Λ)
  exact h2.comp h1

/-- `axialGaugePos` depends only on temporal links (`dir = 0`). -/
lemma axialGaugePos_congr_temporal {N : ℕ} {U V : GaugeConfig N}
    (h : ∀ l : Link, l.dir = 0 → U l = V l) (x : Site) :
    ∀ n : ℕ, BalabanSmallField.axialGaugePos U x n = BalabanSmallField.axialGaugePos V x n
  | 0 => rfl
  | n + 1 => by
    simp only [BalabanSmallField.axialGaugePos]
    rw [axialGaugePos_congr_temporal h x n,
      h ⟨BalabanSmallField.setTime x (n : ℤ), 0⟩ rfl]

/-- `axialGaugeNeg` depends only on temporal links (`dir = 0`). -/
lemma axialGaugeNeg_congr_temporal {N : ℕ} {U V : GaugeConfig N}
    (h : ∀ l : Link, l.dir = 0 → U l = V l) (x : Site) :
    ∀ n : ℕ, BalabanSmallField.axialGaugeNeg U x n = BalabanSmallField.axialGaugeNeg V x n
  | 0 => rfl
  | n + 1 => by
    simp only [BalabanSmallField.axialGaugeNeg]
    rw [axialGaugeNeg_congr_temporal h x n,
      h ⟨BalabanSmallField.setTime x (-((n + 1 : ℕ) : ℤ)), 0⟩ rfl]

/-- `BalabanSmallField.axialGaugeTransform` depends only on temporal links (`dir = 0`). -/
lemma axialGaugeTransform_congr_temporal {N : ℕ} {U V : GaugeConfig N}
    (h : ∀ l : Link, l.dir = 0 → U l = V l) :
    BalabanSmallField.axialGaugeTransform U = BalabanSmallField.axialGaugeTransform V := by
  funext x
  unfold BalabanSmallField.axialGaugeTransform
  cases x 0 with
  | ofNat n => exact axialGaugePos_congr_temporal h x n
  | negSucc n => exact axialGaugeNeg_congr_temporal h x (n + 1)

/-- Action of a 4D gauge transformation `g` on multi-slice spatial configurations. -/
def multiSliceGaugeAct {N : ℕ} {Λ : SymmetricBox} (g : GaugeTransform N)
    (S : MultiSliceConfig N Λ) : MultiSliceConfig N Λ :=
  fun k => sliceGaugeAct (fun y => g (embedSite (sliceTime Λ k) y)) (S k)

/-- `multiSliceGaugeAct g` is a measurable equivalence of `MultiSliceConfig N Λ`. -/
def multiSliceGaugeActEquiv {N : ℕ} (Λ : SymmetricBox) (g : GaugeTransform N) :
    MultiSliceConfig N Λ ≃ᵐ MultiSliceConfig N Λ where
  toFun := multiSliceGaugeAct g
  invFun := multiSliceGaugeAct (fun x => (g x)⁻¹)
  left_inv S := by
    funext k sl
    simp [multiSliceGaugeAct, sliceGaugeAct, mul_assoc]
  right_inv S := by
    funext k sl
    simp [multiSliceGaugeAct, sliceGaugeAct, mul_assoc]
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro k
    rw [measurable_pi_iff]
    intro sl
    have hcont : Continuous (fun S : MultiSliceConfig N Λ => S k sl) :=
      (continuous_apply sl : Continuous fun A : SliceConfig N Λ.Ls => A sl).comp
        (continuous_apply k)
    exact ((continuous_const.mul hcont).mul continuous_const).measurable
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro k
    rw [measurable_pi_iff]
    intro sl
    have hcont : Continuous (fun S : MultiSliceConfig N Λ => S k sl) :=
      (continuous_apply sl : Continuous fun A : SliceConfig N Λ.Ls => A sl).comp
        (continuous_apply k)
    exact ((continuous_const.mul hcont).mul continuous_const).measurable

/-- Any fixed 4D gauge transformation preserves `multiSliceHaarMeasure N Λ`. -/
lemma measurePreserving_multiSliceGaugeAct (N : ℕ) (Λ : SymmetricBox) (g : GaugeTransform N) :
    MeasurePreserving (multiSliceGaugeAct (Λ := Λ) g)
      (multiSliceHaarMeasure N Λ) (multiSliceHaarMeasure N Λ) := by
  have hslice : ∀ k : Fin (2 * Λ.Lt + 1),
      MeasurePreserving (sliceGaugeAct (Ls := Λ.Ls) (fun y => g (embedSite (sliceTime Λ k) y)))
        (sliceHaarMeasure N Λ.Ls) (sliceHaarMeasure N Λ.Ls) := fun k => by
    unfold sliceGaugeAct sliceHaarMeasure
    refine MeasureTheory.measurePreserving_pi
      (fun _ : sliceLinks Λ.Ls => SUNHaar.sunHaarMeasure N)
      (fun _ : sliceLinks Λ.Ls => SUNHaar.sunHaarMeasure N)
      (f := fun sl u =>
        g (embedSite (sliceTime Λ k) sl.1.1) * u *
          (g (embedSite (sliceTime Λ k) (shiftSpatialSite sl.1.1 sl.1.2)))⁻¹) ?_
    intro sl
    exact (MeasureTheory.measurePreserving_mul_right (SUNHaar.sunHaarMeasure N) _).comp
      (MeasureTheory.measurePreserving_mul_left (SUNHaar.sunHaarMeasure N) _)
  unfold multiSliceGaugeAct multiSliceHaarMeasure
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin (2 * Λ.Lt + 1) => sliceHaarMeasure N Λ.Ls)
    (fun _ : Fin (2 * Λ.Lt + 1) => sliceHaarMeasure N Λ.Ls)
    (f := fun k => sliceGaugeAct (fun y => g (embedSite (sliceTime Λ k) y)))
    hslice

/-- Every plaquette in `Λ.boxPlaquettes` has all four of its links inside `Λ.boxLinks`. -/
lemma boxPlaquette_links_mem (Λ : SymmetricBox) {p : Plaquette} (hp : p ∈ Λ.boxPlaquettes) :
    (⟨p.site, p.dir1⟩ : Link) ∈ Λ.boxLinks ∧
    (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ∈ Λ.boxLinks ∧
    (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ∈ Λ.boxLinks ∧
    (⟨p.site, p.dir2⟩ : Link) ∈ Λ.boxLinks := by
  obtain ⟨_, h0, h1, h2, h12⟩ := (LatticeOSTransfer.mem_boxPlaquettes_iff Λ p).mp hp
  refine ⟨(LatticeOSTransfer.mem_boxLinks_iff Λ _).mpr ⟨h0, h1⟩,
    (LatticeOSTransfer.mem_boxLinks_iff Λ _).mpr ⟨h1, h12⟩,
    (LatticeOSTransfer.mem_boxLinks_iff Λ _).mpr ⟨h2, ?_⟩,
    (LatticeOSTransfer.mem_boxLinks_iff Λ _).mpr ⟨h0, h2⟩⟩
  rwa [LatticeOSTransfer.shiftSite_comm]

/-- `boxWilsonWeight` is invariant under local finite-box gauge transformations. -/
lemma boxWilsonWeight_finiteGaugeAct {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (g : GaugeTransform N) (U : FiniteBoxConfig N Λ) :
    boxWilsonWeight β Λ (SUNHaar.finiteGaugeAct g U) = boxWilsonWeight β Λ U := by
  unfold boxWilsonWeight
  refine congrArg (fun x => Real.exp (-x)) ?_
  rw [← BalabanSmallField.wilsonAction_gaugeAct β Λ.boxPlaquettes g (extendBoxConfig U)]
  unfold wilsonAction
  refine congrArg (β * ·) ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hl1, hl2, hl3, hl4⟩ := boxPlaquette_links_mem Λ hp
  unfold wilsonPlaquetteDensity plaquetteHolonomy
  have hEq : ∀ l : Link, l ∈ Λ.boxLinks →
      extendBoxConfig (SUNHaar.finiteGaugeAct g U) l = gaugeAct g (extendBoxConfig U) l := by
    intro l hl
    simp only [extendBoxConfig, hl, ↓reduceDIte, SUNHaar.finiteGaugeAct, gaugeAct]
  rw [hEq _ hl1, hEq _ hl2, hEq _ hl3, hEq _ hl4]

/-- Axial gauge fixing turns `combineTempMultiSlice Λ T S` into a pure temporal-gauge
    configuration `temporalGaugeBoxConfig Λ (multiSliceGaugeAct g_T S)`. -/
lemma finiteGaugeAct_axial_combineTempMultiSlice {N : ℕ} (Λ : SymmetricBox)
    (T : { l : Λ.boxLinks // isTemporalBoxLink l } → SUN N)
    (S : MultiSliceConfig N Λ) :
    let gT : GaugeTransform N :=
      BalabanSmallField.axialGaugeTransform
        (extendBoxConfig (combineTempMultiSlice Λ T (fun _ _ => 1)))
    SUNHaar.finiteGaugeAct gT (combineTempMultiSlice Λ T S) =
      temporalGaugeBoxConfig Λ (multiSliceGaugeAct gT S) := by
  intro gT
  have hTempEq : ∀ l : Link, l.dir = 0 →
      extendBoxConfig (combineTempMultiSlice Λ T S) l =
        extendBoxConfig (combineTempMultiSlice Λ T (fun _ _ => 1)) l := by
    intro l hdir
    unfold extendBoxConfig
    split_ifs with hl
    · simp only [combineTempMultiSlice, isTemporalBoxLink, hdir, ↓reduceDIte]
    · rfl
  have hgT : gT = BalabanSmallField.axialGaugeTransform
      (extendBoxConfig (combineTempMultiSlice Λ T S)) :=
    (axialGaugeTransform_congr_temporal hTempEq).symm
  funext l
  by_cases ht : isTemporalBoxLink l
  · have h1 := BalabanSmallField.gaugeAct_axialGaugeTransform_temporal
      (extendBoxConfig (combineTempMultiSlice Λ T S)) l.1 ht
    rw [← hgT] at h1
    simp only [temporalGaugeBoxConfig, ht, ↓reduceDIte]
    have h2 : SUNHaar.finiteGaugeAct gT (combineTempMultiSlice Λ T S) l =
        gaugeAct gT (extendBoxConfig (combineTempMultiSlice Λ T S)) l.1 := by
      simp only [SUNHaar.finiteGaugeAct, gaugeAct, extendBoxConfig, l.2, ↓reduceDIte]
    rw [h2, h1]
  · simp only [SUNHaar.finiteGaugeAct, combineTempMultiSlice, temporalGaugeBoxConfig,
      ht, ↓reduceDIte, multiSliceGaugeAct, sliceGaugeAct]
    set p := (spatialBoxLinkEquiv Λ).symm ⟨l, ht⟩ with hp
    have hfp : spatialBoxLinkEquiv Λ p = ⟨l, ht⟩ := (spatialBoxLinkEquiv Λ).apply_symm_apply _
    have hlink : l.1 = embedLink (sliceTime Λ p.1) p.2.1 := by
      have := congrArg (fun x => x.1.1) hfp
      exact this.symm
    have hsite : l.1.site = embedSite (sliceTime Λ p.1) p.2.1.1 := by
      rw [hlink]; rfl
    have hshift : shiftSite l.1.site l.1.dir =
        embedSite (sliceTime Λ p.1) (shiftSpatialSite p.2.1.1 p.2.1.2) := by
      rw [hlink]
      exact shiftSite_embedSite_embedDir (sliceTime Λ p.1) p.2.1.1 p.2.1.2
    rw [hshift, hsite]

/-- **Part (a) of `YM-OSL03`: Exact Temporal-Gauge Reduction of 4D `SymmetricBox` Integrals**:
    For every gauge-invariant observable `F` supported in `Λ.boxLinks` and continuous on
    `FiniteBoxConfig N Λ`, the 4D Wilson box integral reduces identically to the integral over
    the `2 * Λ.Lt + 1` spatial slices with all temporal links set to `1`. -/
theorem temporal_gauge_reduction_integral (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ)
    (hGauge : ∀ g : GaugeTransform N, ∀ U : GaugeConfig N, F (gaugeAct g U) = F U)
    (hLoc : ∀ U V : GaugeConfig N, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V)
    (hCont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    ∫ U : FiniteBoxConfig N Λ,
        (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)
        ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) =
      ∫ S : MultiSliceConfig N Λ,
        (boxWilsonWeight β Λ (temporalGaugeBoxConfig Λ S) : ℂ) *
          F (extendBoxConfig (temporalGaugeBoxConfig Λ S))
        ∂(multiSliceHaarMeasure N Λ) := by
  let H : FiniteBoxConfig N Λ → ℂ := fun U =>
    (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)
  have hH_cont : Continuous H :=
    (Complex.continuous_ofReal.comp (LatticeOSTransfer.continuous_boxWilsonWeight β Λ)).mul hCont
  have hH_gauge : ∀ (g : GaugeTransform N) (U : FiniteBoxConfig N Λ),
      H (SUNHaar.finiteGaugeAct g U) = H U := by
    intro g U
    simp only [H, boxWilsonWeight_finiteGaugeAct]
    congr 1
    rw [hLoc (extendBoxConfig (SUNHaar.finiteGaugeAct g U)) (gaugeAct g (extendBoxConfig U))]
    · exact hGauge g (extendBoxConfig U)
    · intro l hl
      simp only [extendBoxConfig, hl, ↓reduceDIte, SUNHaar.finiteGaugeAct, gaugeAct]
  let μT : Measure ({ l : Λ.boxLinks // isTemporalBoxLink l } → SUN N) :=
    Measure.pi fun _ => SUNHaar.sunHaarMeasure N
  have _ : IsProbabilityMeasure μT := by
    dsimp only [μT]; infer_instance
  have hmp := measurePreserving_boxToTempMultiSliceEquiv N Λ
  have hsplit : ∫ U : FiniteBoxConfig N Λ, H U
      ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) =
      ∫ q, H (combineTempMultiSlice Λ q.1 q.2) ∂(μT.prod (multiSliceHaarMeasure N Λ)) := by
    have h1 := hmp.symm.integral_comp (boxToTempMultiSliceEquiv N Λ).symm.measurableEmbedding H
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [boxToTempMultiSliceEquiv_symm_apply]
  change ∫ U : FiniteBoxConfig N Λ, H U
      ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) =
    ∫ S : MultiSliceConfig N Λ, H (temporalGaugeBoxConfig Λ S) ∂(multiSliceHaarMeasure N Λ)
  rw [hsplit]
  have hint : Integrable (fun q : ({ l : Λ.boxLinks // isTemporalBoxLink l } → SUN N) ×
      MultiSliceConfig N Λ => H (combineTempMultiSlice Λ q.1 q.2))
      (μT.prod (multiSliceHaarMeasure N Λ)) :=
    integrable_continuous_compact _ (hH_cont.comp (continuous_combineTempMultiSlice N Λ))
  rw [integral_prod _ hint]
  have hinner : ∀ T : { l : Λ.boxLinks // isTemporalBoxLink l } → SUN N,
      (∫ S : MultiSliceConfig N Λ, H (combineTempMultiSlice Λ T S) ∂(multiSliceHaarMeasure N Λ)) =
        ∫ S : MultiSliceConfig N Λ, H (temporalGaugeBoxConfig Λ S) ∂(multiSliceHaarMeasure N Λ) := by
    intro T
    let gT : GaugeTransform N :=
      BalabanSmallField.axialGaugeTransform
        (extendBoxConfig (combineTempMultiSlice Λ T (fun _ _ => 1)))
    have hpt : ∀ S : MultiSliceConfig N Λ,
        H (combineTempMultiSlice Λ T S) =
          H (temporalGaugeBoxConfig Λ (multiSliceGaugeAct gT S)) := by
      intro S
      rw [← hH_gauge gT (combineTempMultiSlice Λ T S),
        finiteGaugeAct_axial_combineTempMultiSlice Λ T S]
    simp_rw [hpt]
    exact (measurePreserving_multiSliceGaugeAct N Λ gT).integral_comp
      (multiSliceGaugeActEquiv Λ gT).measurableEmbedding
      (fun S => H (temporalGaugeBoxConfig Λ S))
  simp_rw [hinner]
  simp [integral_const]

/-! ## 4. Exact Multi-Slab Factorization of `boxWilsonWeight` -/

/-- Exact telescoping chain Boltzmann weight for `M + 1` consecutive time slices. -/
def chainWeight {N : ℕ} (β : ℝ) (Ls : ℕ) (M : ℕ)
    (S : Fin (M + 1) → SliceConfig N Ls) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S 0)) *
    (∏ k : Fin M, wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ)) *
    Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (Fin.last M)))

/-- Exact algebraic telescoping identity for `chainWeight`. -/
lemma chainWeight_eq_exp {N : ℕ} (β : ℝ) (Ls : ℕ) :
    ∀ (M : ℕ) (S : Fin (M + 1) → SliceConfig N Ls),
      chainWeight β Ls M S =
        Real.exp (-(∑ k : Fin (M + 1), sliceSpatialAction β Ls (S k) +
          ∑ k : Fin M, interSliceTemporalAction β Ls (S k.castSucc) (S k.succ)))
  | 0, S => by
    unfold chainWeight
    have hsum0 : (∑ k : Fin 1, sliceSpatialAction β Ls (S k)) = sliceSpatialAction β Ls (S 0) :=
      Fin.sum_univ_one _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.sum_empty, add_zero,
      Fin.last_zero, ← Real.exp_add]
    rw [hsum0]
    congr 1
    ring
  | M + 1, S => by
    have ih := chainWeight_eq_exp β Ls M (fun k => S k.castSucc)
    unfold chainWeight at ih ⊢
    rw [Fin.prod_univ_castSucc]
    have hsum_sp :
        ∑ k : Fin (M + 2), sliceSpatialAction β Ls (S k) =
          (∑ k : Fin (M + 1), sliceSpatialAction β Ls (S k.castSucc)) +
            sliceSpatialAction β Ls (S (Fin.last (M + 1))) :=
      Fin.sum_univ_castSucc _
    have hsum_tm :
        ∑ k : Fin (M + 1), interSliceTemporalAction β Ls (S k.castSucc) (S k.succ) =
          (∑ k : Fin M, interSliceTemporalAction β Ls (S k.castSucc.castSucc) (S k.succ.castSucc)) +
            interSliceTemporalAction β Ls (S (Fin.last M).castSucc) (S (Fin.last (M + 1))) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (Fin.last M).succ = Fin.last (M + 1) := by ext; simp
      rw [hlast]
      rfl
    have h0 : (0 : Fin (M + 2)) = (0 : Fin (M + 1)).castSucc := rfl
    have hlast_succ : (Fin.last M).succ = Fin.last (M + 1) := by ext; simp
    have hK : wilsonTransferKernel N β Ls (S (Fin.last M).castSucc) (S (Fin.last M).succ) =
        Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (Fin.last M).castSucc)) *
        Real.exp (-interSliceTemporalAction β Ls (S (Fin.last M).castSucc) (S (Fin.last M).succ)) *
        Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (Fin.last M).succ)) := by
      unfold wilsonTransferKernel
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hprod_eq :
        (∏ i : Fin M, wilsonTransferKernel N β Ls (S i.castSucc.castSucc) (S i.castSucc.succ)) =
          ∏ i : Fin M, wilsonTransferKernel N β Ls (S i.castSucc.castSucc) (S i.succ.castSucc) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsucc : i.castSucc.succ = i.succ.castSucc := rfl
      rw [hsucc]
    rw [h0, hK, hprod_eq]
    have hrearr :
        Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (0 : Fin (M + 1)).castSucc)) *
          ((∏ i : Fin M, wilsonTransferKernel N β Ls (S i.castSucc.castSucc) (S i.succ.castSucc)) *
            (Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (Fin.last M).castSucc)) *
              Real.exp (-interSliceTemporalAction β Ls (S (Fin.last M).castSucc) (S (Fin.last M).succ)) *
              Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (Fin.last M).succ)))) *
          Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (Fin.last (M + 1)))) =
        (Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (0 : Fin (M + 1)).castSucc)) *
          (∏ i : Fin M, wilsonTransferKernel N β Ls (S i.castSucc.castSucc) (S i.succ.castSucc)) *
          Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (Fin.last M).castSucc))) *
          (Real.exp (-interSliceTemporalAction β Ls (S (Fin.last M).castSucc) (S (Fin.last M).succ)) *
            Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (Fin.last M).succ)) *
            Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls (S (Fin.last (M + 1))))) := by
      ring
    rw [hrearr, ih, hsum_sp, hsum_tm, hlast_succ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

/-- Spatial plaquette density of `temporalGaugeBoxConfig Λ S` at slice `k` equals that of `S k`. -/
lemma spatial_plaquette_density_temporalGauge {N : ℕ} (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) (k : Fin (2 * Λ.Lt + 1))
    (p : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 })
    (hp : p ∈ slicePlaquettes Λ.Ls) :
    wilsonPlaquetteDensity (extendBoxConfig (temporalGaugeBoxConfig Λ S))
        (embedPlaquette (sliceTime Λ k) p) =
      wilsonPlaquetteDensity (extendSlice (S k)) (embedPlaquette 0 p) := by
  obtain ⟨h0, h1, h2, h12⟩ := (mem_slicePlaquettes_iff Λ.Ls p).mp hp
  have hl1 : (p.1, p.2.1.1) ∈ sliceLinks Λ.Ls := (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h0, h1⟩
  have hl2 : (shiftSpatialSite p.1 p.2.1.1, p.2.1.2) ∈ sliceLinks Λ.Ls :=
    (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h1, h12⟩
  have hl3 : (shiftSpatialSite p.1 p.2.1.2, p.2.1.1) ∈ sliceLinks Λ.Ls := by
    refine (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h2, ?_⟩
    have hcomm : shiftSpatialSite (shiftSpatialSite p.1 p.2.1.2) p.2.1.1 =
        shiftSpatialSite (shiftSpatialSite p.1 p.2.1.1) p.2.1.2 := by
      funext j; simp [shiftSpatialSite]; ring
    rwa [hcomm]
  have hl4 : (p.1, p.2.1.2) ∈ sliceLinks Λ.Ls := (mem_sliceLinks_iff Λ.Ls _).mpr ⟨h0, h2⟩
  have heval : ∀ (sl : (Fin 3 → ℤ) × Fin 3) (hsl : sl ∈ sliceLinks Λ.Ls),
      extendBoxConfig (temporalGaugeBoxConfig Λ S) (embedLink (sliceTime Λ k) sl) =
        extendSlice (S k) (embedLink 0 sl) := by
    intro sl hsl
    have hA := congrFun (extractSlice_temporalGaugeBoxConfig Λ S k) ⟨sl, hsl⟩
    have hB := extendSlice_embedLink (S k) 0 ⟨sl, hsl⟩
    exact hA.trans hB.symm
  unfold wilsonPlaquetteDensity plaquetteHolonomy embedPlaquette
  simp only [shiftSite_embedSite_embedDir]
  change 1 - (1 / (N : ℝ)) * (Matrix.trace
    (extendBoxConfig (temporalGaugeBoxConfig Λ S) (embedLink (sliceTime Λ k) (p.1, p.2.1.1)) *
     extendBoxConfig (temporalGaugeBoxConfig Λ S)
       (embedLink (sliceTime Λ k) (shiftSpatialSite p.1 p.2.1.1, p.2.1.2)) *
     (extendBoxConfig (temporalGaugeBoxConfig Λ S)
       (embedLink (sliceTime Λ k) (shiftSpatialSite p.1 p.2.1.2, p.2.1.1)))⁻¹ *
     (extendBoxConfig (temporalGaugeBoxConfig Λ S)
       (embedLink (sliceTime Λ k) (p.1, p.2.1.2)))⁻¹).1).re =
    1 - (1 / (N : ℝ)) * (Matrix.trace
    (extendSlice (S k) (embedLink 0 (p.1, p.2.1.1)) *
     extendSlice (S k) (embedLink 0 (shiftSpatialSite p.1 p.2.1.1, p.2.1.2)) *
     (extendSlice (S k) (embedLink 0 (shiftSpatialSite p.1 p.2.1.2, p.2.1.1)))⁻¹ *
     (extendSlice (S k) (embedLink 0 (p.1, p.2.1.2)))⁻¹).1).re
  rw [heval _ hl1, heval _ hl2, heval _ hl3, heval _ hl4]

/-- Temporal plaquette density of `temporalGaugeBoxConfig Λ S` on slab `k` above spatial link `sl`
    equals `1 - (1 / N) Re Tr((S k sl) * (S (k+1) sl)⁻¹)`. -/
lemma temporal_plaquette_density_temporalGauge {N : ℕ} (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) (k : Fin (2 * Λ.Lt)) (sl : sliceLinks Λ.Ls) :
    wilsonPlaquetteDensity (extendBoxConfig (temporalGaugeBoxConfig Λ S))
        (embedTemporalPlaquette (sliceTime Λ k.castSucc) sl.1) =
      1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (S k.castSucc sl * (S k.succ sl)⁻¹).1).re := by
  unfold wilsonPlaquetteDensity plaquetteHolonomy embedTemporalPlaquette
  simp only [shiftSite_embedSite_zero, shiftSite_embedSite_embedDir]
  have e1 : extendBoxConfig (temporalGaugeBoxConfig Λ S)
      ⟨embedSite (sliceTime Λ k.castSucc) sl.1.1, 0⟩ = 1 :=
    temporalGaugeBoxConfig_temporal Λ S _ rfl
  have e3 : extendBoxConfig (temporalGaugeBoxConfig Λ S)
      ⟨embedSite (sliceTime Λ k.castSucc) (shiftSpatialSite sl.1.1 sl.1.2), 0⟩ = 1 :=
    temporalGaugeBoxConfig_temporal Λ S _ rfl
  have e2 : extendBoxConfig (temporalGaugeBoxConfig Λ S)
      ⟨embedSite (sliceTime Λ k.castSucc + 1) sl.1.1, embedDir sl.1.2⟩ = S k.succ sl := by
    rw [← sliceTime_succ Λ k]
    exact congrFun (extractSlice_temporalGaugeBoxConfig Λ S k.succ) sl
  have e4 : extendBoxConfig (temporalGaugeBoxConfig Λ S)
      ⟨embedSite (sliceTime Λ k.castSucc) sl.1.1, embedDir sl.1.2⟩ = S k.castSucc sl :=
    congrFun (extractSlice_temporalGaugeBoxConfig Λ S k.castSucc) sl
  rw [e1, e2, e3, e4, one_mul, inv_one, mul_one]
  have hinv : (S k.succ sl * (S k.castSucc sl)⁻¹)⁻¹ = S k.castSucc sl * (S k.succ sl)⁻¹ := by
    rw [mul_inv_rev, inv_inv]
  rw [← hinv, LatticeOSTransfer.re_trace_inv]

/-- Sum of any function over `Λ.boxPlaquettes` splits cleanly into spatial slices and temporal slabs. -/
lemma sum_boxPlaquettes_spatial_temporal (Λ : SymmetricBox) (f : Plaquette → ℝ) :
    ∑ p ∈ Λ.boxPlaquettes, f p =
      (∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
          f (embedPlaquette (sliceTime Λ k) p)) +
      (∑ k : Fin (2 * Λ.Lt), ∑ sl : sliceLinks Λ.Ls,
          f (embedTemporalPlaquette (sliceTime Λ k.castSucc) sl.1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Λ.boxPlaquettes (fun p => p.dir1 ≠ 0)]
  congr 1
  · -- Spatial plaquettes (`p.dir1 ≠ 0`)
    have hattach :
        (∑ k : Fin (2 * Λ.Lt + 1), ∑ p ∈ slicePlaquettes Λ.Ls,
          f (embedPlaquette (sliceTime Λ k) p)) =
        ∑ q : Fin (2 * Λ.Lt + 1) × slicePlaquettes Λ.Ls,
          f (embedPlaquette (sliceTime Λ q.1) q.2.1) := by
      symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_attach (slicePlaquettes Λ.Ls)
        (fun p => f (embedPlaquette (sliceTime Λ k) p))
    rw [hattach]
    symm
    refine Finset.sum_nbij'
      (fun q : Fin (2 * Λ.Lt + 1) × slicePlaquettes Λ.Ls =>
        embedPlaquette (sliceTime Λ q.1) q.2.1)
      (fun p =>
        if hp : p ∈ Λ.boxPlaquettes.filter (fun p => p.dir1 ≠ 0) then
          have hmem := (Finset.mem_filter.mp hp).1
          have hd1 : p.dir1 ≠ 0 := (Finset.mem_filter.mp hp).2
          have hlt : p.dir1 < p.dir2 := ((LatticeOSTransfer.mem_boxPlaquettes_iff Λ p).mp hmem).1
          have hd2 : p.dir2 ≠ 0 := LatticeOSTransfer.dir2_ne_zero_of_mem Λ hmem
          have ht : -(Λ.Lt : ℤ) ≤ p.site 0 ∧ p.site 0 ≤ (Λ.Lt : ℤ) := by
            have hsite := ((LatticeOSTransfer.mem_boxPlaquettes_iff Λ p).mp hmem).2.1
            have h0 := (LatticeOSTransfer.mem_boxSites_iff Λ p.site).mp hsite 0
            simpa [Finset.mem_Icc] using h0
          let i1 : Fin 3 := p.dir1.pred hd1
          let i2 : Fin 3 := p.dir2.pred hd2
          have hi : i1 < i2 := by
            rw [← Fin.succ_lt_succ_iff]
            simpa [i1, i2] using hlt
          let sp : (Fin 3 → ℤ) × { q : Fin 3 × Fin 3 // q.1 < q.2 } :=
            (spatialCoords p.site, ⟨(i1, i2), hi⟩)
          have hsp : sp ∈ slicePlaquettes Λ.Ls := by
            have heq : embedPlaquette (p.site 0) sp = p := by
              cases p with
              | mk x d1 d2 hne =>
                have hp1 : (d1.pred hd1).succ = d1 := Fin.succ_pred d1 hd1
                have hp2 : (d2.pred hd2).succ = d2 := Fin.succ_pred d2 hd2
                simp only [embedPlaquette, sp, i1, i2, embedDir, embedSite_spatialCoords, hp1, hp2]
            exact ((embedPlaquette_mem_boxPlaquettes_iff Λ (p.site 0) sp).mp (heq.symm ▸ hmem)).2
          (timeToSliceIdx Λ (p.site 0) ht, ⟨sp, hsp⟩)
        else
          (⟨0, by omega⟩, ⟨(fun _ => 0, ⟨(0, 1), by decide⟩), by
            have hLs := Λ.hLs
            rw [mem_slicePlaquettes_iff]
            refine ⟨?_, ?_, ?_, ?_⟩ <;>
              (rw [mem_sliceSites_iff]; intro j; fin_cases j <;> simp [shiftSpatialSite] <;> omega)⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro q _
      rw [Finset.mem_filter]
      exact ⟨(embedPlaquette_mem_boxPlaquettes_iff Λ (sliceTime Λ q.1) q.2.1).mpr
        ⟨sliceTime_bounds Λ q.1, q.2.2⟩, embedDir_ne_zero _⟩
    · intro _ _; exact Finset.mem_univ _
    · intro q _
      have hmem : embedPlaquette (sliceTime Λ q.1) q.2.1 ∈
          Λ.boxPlaquettes.filter (fun p => p.dir1 ≠ 0) := by
        rw [Finset.mem_filter]
        exact ⟨(embedPlaquette_mem_boxPlaquettes_iff Λ (sliceTime Λ q.1) q.2.1).mpr
          ⟨sliceTime_bounds Λ q.1, q.2.2⟩, embedDir_ne_zero _⟩
      simp only [hmem, ↓reduceDIte]
      rcases q with ⟨k, ⟨⟨y, ⟨⟨i1, i2⟩, hi⟩⟩, hsp⟩⟩
      ext1
      · simp only [embedPlaquette, embedSite_zero, timeToSliceIdx_sliceTime]
      · apply Subtype.ext
        apply Prod.ext
        · simp [embedPlaquette, spatialCoords_embedSite]
        · apply Subtype.ext
          apply Prod.ext <;> simp [embedPlaquette, embedDir]
    · intro p hp
      simp only [hp, ↓reduceDIte]
      have hd1 : p.dir1 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hd2 : p.dir2 ≠ 0 := LatticeOSTransfer.dir2_ne_zero_of_mem Λ (Finset.mem_filter.mp hp).1
      cases p with
      | mk x d1 d2 hne =>
        have hp1 : (d1.pred hd1).succ = d1 := Fin.succ_pred d1 hd1
        have hp2 : (d2.pred hd2).succ = d2 := Fin.succ_pred d2 hd2
        simp only [embedPlaquette, embedDir, sliceTime_timeToSliceIdx, embedSite_spatialCoords,
          hp1, hp2]
    · intro q _
      rfl
  · -- Temporal plaquettes (`p.dir1 = 0`)
    rw [← Fintype.sum_prod_type' (f := fun (k : Fin (2 * Λ.Lt)) (sl : sliceLinks Λ.Ls) =>
      f (embedTemporalPlaquette (sliceTime Λ k.castSucc) sl.1))]
    symm
    refine Finset.sum_nbij'
      (fun q : Fin (2 * Λ.Lt) × sliceLinks Λ.Ls =>
        embedTemporalPlaquette (sliceTime Λ q.1.castSucc) q.2.1)
      (fun p =>
        if hp : p ∈ Λ.boxPlaquettes.filter (fun p => ¬ p.dir1 ≠ 0) then
          have hmem := (Finset.mem_filter.mp hp).1
          have hd1 : p.dir1 = 0 := not_not.mp (Finset.mem_filter.mp hp).2
          have hd2 : p.dir2 ≠ 0 := LatticeOSTransfer.dir2_ne_zero_of_mem Λ hmem
          have ht : -(Λ.Lt : ℤ) ≤ p.site 0 ∧ p.site 0 + 1 ≤ (Λ.Lt : ℤ) := by
            have h0 := ((LatticeOSTransfer.mem_boxPlaquettes_iff Λ p).mp hmem).2.1
            have h1 := ((LatticeOSTransfer.mem_boxPlaquettes_iff Λ p).mp hmem).2.2.1
            have ht0 := (LatticeOSTransfer.mem_boxSites_iff Λ p.site).mp h0 0
            have ht1 := (LatticeOSTransfer.mem_boxSites_iff Λ (shiftSite p.site p.dir1)).mp h1 0
            simp only [Finset.mem_Icc, ite_true, LatticeOSTransfer.shiftSite_zero_coord,
              hd1] at ht0 ht1
            exact ⟨ht0.1, ht1.2⟩
          let k : Fin (2 * Λ.Lt) := ⟨(p.site 0 + (Λ.Lt : ℤ)).toNat, by omega⟩
          let sl : (Fin 3 → ℤ) × Fin 3 := (spatialCoords p.site, p.dir2.pred hd2)
          have hsl : sl ∈ sliceLinks Λ.Ls := by
            have heq : embedTemporalPlaquette (p.site 0) sl = p := by
              cases p with
              | mk x d1 d2 hne =>
                simp only at hd1
                subst hd1
                have hp2 : (d2.pred hd2).succ = d2 := Fin.succ_pred d2 hd2
                simp only [embedTemporalPlaquette, sl, embedDir, embedSite_spatialCoords, hp2]
            exact ((embedTemporalPlaquette_mem_boxPlaquettes_iff Λ (p.site 0) sl).mp
              (heq.symm ▸ hmem)).2
          (k, ⟨sl, hsl⟩)
        else
          (⟨0, by have := Λ.hLt; omega⟩, ⟨(fun _ => 0, 0), by
            have hLs := Λ.hLs
            rw [mem_sliceLinks_iff]
            refine ⟨?_, ?_⟩
            · rw [mem_sliceSites_iff]; intro j; simp
            · rw [mem_sliceSites_iff]; intro j; fin_cases j <;> simp [shiftSpatialSite]; omega⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro q _
      rw [Finset.mem_filter]
      exact ⟨(embedTemporalPlaquette_mem_boxPlaquettes_iff Λ (sliceTime Λ q.1.castSucc) q.2.1).mpr
        ⟨sliceTime_castSucc_bounds Λ q.1, q.2.2⟩, by simp [embedTemporalPlaquette]⟩
    · intro _ _; exact Finset.mem_univ _
    · intro q _
      have hmem : embedTemporalPlaquette (sliceTime Λ q.1.castSucc) q.2.1 ∈
          Λ.boxPlaquettes.filter (fun p => ¬ p.dir1 ≠ 0) := by
        rw [Finset.mem_filter]
        exact ⟨(embedTemporalPlaquette_mem_boxPlaquettes_iff Λ (sliceTime Λ q.1.castSucc) q.2.1).mpr
          ⟨sliceTime_castSucc_bounds Λ q.1, q.2.2⟩, by simp [embedTemporalPlaquette]⟩
      simp only [hmem, ↓reduceDIte]
      rcases q with ⟨k, ⟨⟨y, i⟩, hsl⟩⟩
      ext1
      · apply Fin.ext
        simp only [embedTemporalPlaquette, embedSite_zero, sliceTime, Fin.val_castSucc]
        omega
      · apply Subtype.ext
        simp only [embedTemporalPlaquette, embedDir, spatialCoords_embedSite, Fin.pred_succ]
    · intro p hp
      simp only [hp, ↓reduceDIte]
      have hd1 : p.dir1 = 0 := not_not.mp (Finset.mem_filter.mp hp).2
      have hmem := (Finset.mem_filter.mp hp).1
      have hd2 : p.dir2 ≠ 0 := LatticeOSTransfer.dir2_ne_zero_of_mem Λ hmem
      have ht : -(Λ.Lt : ℤ) ≤ p.site 0 ∧ p.site 0 + 1 ≤ (Λ.Lt : ℤ) := by
        have h0 := ((LatticeOSTransfer.mem_boxPlaquettes_iff Λ p).mp hmem).2.1
        have h1 := ((LatticeOSTransfer.mem_boxPlaquettes_iff Λ p).mp hmem).2.2.1
        have ht0 := (LatticeOSTransfer.mem_boxSites_iff Λ p.site).mp h0 0
        have ht1 := (LatticeOSTransfer.mem_boxSites_iff Λ (shiftSite p.site p.dir1)).mp h1 0
        simp only [Finset.mem_Icc, ite_true, LatticeOSTransfer.shiftSite_zero_coord, hd1] at ht0 ht1
        exact ⟨ht0.1, ht1.2⟩
      cases p with
      | mk x d1 d2 hne =>
        simp only at hd1 ht
        subst hd1
        have hp2 : (d2.pred hd2).succ = d2 := Fin.succ_pred d2 hd2
        have htime : sliceTime Λ (⟨(x 0 + (Λ.Lt : ℤ)).toNat, by omega⟩ : Fin (2 * Λ.Lt)).castSucc =
            x 0 := by
          unfold sliceTime
          simp only [Fin.val_castSucc]
          omega
        simp only [embedTemporalPlaquette, embedDir, htime, embedSite_spatialCoords, hp2]
    · intro q _
      rfl

/-- Exact multi-slab factorization of the temporal-gauge Wilson Boltzmann weight on `SymmetricBox Λ`. -/
theorem boxWilsonWeight_temporalGaugeBoxConfig {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (S : MultiSliceConfig N Λ) :
    boxWilsonWeight β Λ (temporalGaugeBoxConfig Λ S) = chainWeight β Λ.Ls (2 * Λ.Lt) S := by
  rw [chainWeight_eq_exp]
  unfold boxWilsonWeight wilsonAction
  refine congrArg (fun x => Real.exp (-x)) ?_
  rw [sum_boxPlaquettes_spatial_temporal Λ
    (fun p => wilsonPlaquetteDensity (extendBoxConfig (temporalGaugeBoxConfig Λ S)) p)]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold sliceSpatialAction
    refine congrArg (β * ·) ?_
    refine Finset.sum_congr rfl fun p hp =>
      spatial_plaquette_density_temporalGauge Λ S k p hp
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold interSliceTemporalAction
    refine congrArg (β * ·) ?_
    refine Finset.sum_congr rfl fun sl _ =>
      temporal_plaquette_density_temporalGauge Λ S k sl

/-! ## 5. Multi-Slab Markov Chain Contractions & Proof of `YM-OSL03` -/

/-- Symmetry (self-adjointness without conjugation, since `K` is real) of `transferOp`. -/
lemma integral_mul_transferOp (N : ℕ) (β : ℝ) (Ls : ℕ)
    {u v : SliceConfig N Ls → ℂ} (hu : Continuous u) (hv : Continuous v) :
    ∫ A : SliceConfig N Ls, u A * transferOp N β Ls v A ∂(sliceHaarMeasure N Ls) =
      ∫ B : SliceConfig N Ls, transferOp N β Ls u B * v B ∂(sliceHaarMeasure N Ls) := by
  let μ := sliceHaarMeasure N Ls
  have h1 : Integrable (fun q : SliceConfig N Ls × SliceConfig N Ls =>
      u q.1 * ((wilsonTransferKernel N β Ls q.1 q.2 : ℂ) * v q.2)) (μ.prod μ) :=
    integrable_continuous_compact _
      ((hu.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp (continuous_wilsonTransferKernel N β Ls)).mul
          (hv.comp continuous_snd)))
  calc ∫ A, u A * transferOp N β Ls v A ∂μ
      = ∫ A, ∫ B, u A * ((wilsonTransferKernel N β Ls A B : ℂ) * v B) ∂μ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
          dsimp only [transferOp, μ]
          rw [← integral_const_mul]
    _ = ∫ q, u q.1 * ((wilsonTransferKernel N β Ls q.1 q.2 : ℂ) * v q.2) ∂(μ.prod μ) :=
          (integral_prod _ h1).symm
    _ = ∫ B, ∫ A, u A * ((wilsonTransferKernel N β Ls A B : ℂ) * v B) ∂μ ∂μ :=
          integral_prod_symm _ h1
    _ = ∫ B, transferOp N β Ls u B * v B ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
          dsimp only [transferOp, μ]
          rw [← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
          dsimp only
          rw [wilsonTransferKernel_symm N β Ls A B]
          ring

/-- Iterated symmetry of `(transferOp)^[n]`. -/
lemma integral_mul_transferOp_iterate (N : ℕ) (β : ℝ) (Ls : ℕ) (n : ℕ)
    {u v : SliceConfig N Ls → ℂ} (hu : Continuous u) (hv : Continuous v) :
    ∫ A : SliceConfig N Ls, u A * ((transferOp N β Ls)^[n] v A) ∂(sliceHaarMeasure N Ls) =
      ∫ B : SliceConfig N Ls, ((transferOp N β Ls)^[n] u B) * v B ∂(sliceHaarMeasure N Ls) := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    rw [integral_mul_transferOp N β Ls hu (continuous_transferOp_iterate N β Ls n hv)]
    exact ih (continuous_transferOp N β Ls hu) hv

/-- Prepend a slice `A` onto a chain `S : Fin (M + 1) → SliceConfig N Ls`. -/
def consSlice {N Ls M : ℕ} (A : SliceConfig N Ls) (S : Fin (M + 1) → SliceConfig N Ls) :
    Fin (M + 2) → SliceConfig N Ls :=
  fun i => Fin.cases (motive := fun _ => SliceConfig N Ls) A S i

lemma consSlice_zero {N Ls M : ℕ} (A : SliceConfig N Ls) (S : Fin (M + 1) → SliceConfig N Ls) :
    consSlice A S 0 = A :=
  rfl

lemma consSlice_succ {N Ls M : ℕ} (A : SliceConfig N Ls) (S : Fin (M + 1) → SliceConfig N Ls)
    (j : Fin (M + 1)) :
    consSlice A S j.succ = S j :=
  rfl

lemma consSlice_one {N Ls M : ℕ} (A : SliceConfig N Ls) (S : Fin (M + 1) → SliceConfig N Ls) :
    consSlice A S 1 = S 0 :=
  rfl

lemma consSlice_succ_castSucc {N Ls M : ℕ} (A : SliceConfig N Ls)
    (S : Fin (M + 1) → SliceConfig N Ls) (i : Fin M) :
    consSlice A S i.succ.castSucc = S i.castSucc :=
  rfl

/-- Peeling off slice `0` from `Fin (M + 2) → SliceConfig N Ls` via `piFinSuccAbove 0`. -/
lemma integral_fin_peel_zero (N : ℕ) (Ls : ℕ) (M : ℕ)
    (Φ : (Fin (M + 2) → SliceConfig N Ls) → ℂ) (hΦ : Continuous Φ) :
    ∫ S : Fin (M + 2) → SliceConfig N Ls, Φ S
        ∂(Measure.pi fun _ : Fin (M + 2) => sliceHaarMeasure N Ls) =
      ∫ A : SliceConfig N Ls,
        ∫ S' : Fin (M + 1) → SliceConfig N Ls,
          Φ (consSlice A S')
        ∂(Measure.pi fun _ : Fin (M + 1) => sliceHaarMeasure N Ls)
      ∂(sliceHaarMeasure N Ls) := by
  let μ := sliceHaarMeasure N Ls
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 2) => SliceConfig N Ls) 0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (M + 2) => μ) 0
  have hcons : ∀ q : SliceConfig N Ls × (Fin (M + 1) → SliceConfig N Ls),
      e.symm q = consSlice q.1 q.2 := by
    intro q
    apply e.injective
    rw [MeasurableEquiv.apply_symm_apply]
    exact Prod.ext rfl rfl
  have h1 : ∫ S : Fin (M + 2) → SliceConfig N Ls, Φ S
      ∂(Measure.pi fun _ : Fin (M + 2) => μ) =
      ∫ q : SliceConfig N Ls × (Fin (M + 1) → SliceConfig N Ls),
        Φ (consSlice q.1 q.2) ∂(μ.prod (Measure.pi fun _ : Fin (M + 1) => μ)) := by
    have hcomp := hmp.symm.integral_comp e.symm.measurableEmbedding Φ
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    exact congrArg Φ (hcons q)
  rw [h1]
  have hcont_cons : Continuous (fun q : SliceConfig N Ls × (Fin (M + 1) → SliceConfig N Ls) =>
      consSlice q.1 q.2) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ ?_ i
    · exact continuous_fst
    · intro j
      exact (continuous_apply j).comp continuous_snd
  exact integral_prod _ (integrable_continuous_compact _ (hΦ.comp hcont_cons))

/-- Helper: continuity of the multi-slab transfer kernel product. -/
lemma continuous_kernelProd (N : ℕ) (β : ℝ) (Ls : ℕ) (M : ℕ) :
    Continuous (fun S : Fin (M + 1) → SliceConfig N Ls =>
      ∏ k : Fin M, (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ)) :=
  continuous_finsetProd _ fun k _ =>
    Complex.continuous_ofReal.comp
      (continuous_pair_comp (continuous_wilsonTransferKernel_pair N β Ls)
        (continuous_apply k.castSucc) (continuous_apply k.succ))

/-- **Lemma 1 (Exact `M`-step Markov Chain Contraction)**:
    Integrating `u(S 0) * (∏ K(S_k, S_{k+1})) * v(S_M)` over all `M + 1` slices equals
    `∫ A, u A * ((transferOp)^[M] v A) dμ`. -/
theorem markov_chain_contraction (N : ℕ) (β : ℝ) (Ls : ℕ) :
    ∀ (M : ℕ) (u v : SliceConfig N Ls → ℂ), Continuous u → Continuous v →
      ∫ S : Fin (M + 1) → SliceConfig N Ls,
          u (S 0) * (∏ k : Fin M, (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ)) *
            v (S (Fin.last M))
          ∂(Measure.pi fun _ : Fin (M + 1) => sliceHaarMeasure N Ls) =
        ∫ A : SliceConfig N Ls, u A * ((transferOp N β Ls)^[M] v A)
          ∂(sliceHaarMeasure N Ls)
  | 0, u, v, hu, hv => by
    let μ := sliceHaarMeasure N Ls
    let e : (Fin 1 → SliceConfig N Ls) ≃ᵐ SliceConfig N Ls :=
      MeasurableEquiv.funUnique (Fin 1) (SliceConfig N Ls)
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => μ) μ := by
      refine ⟨e.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e.measurable hs]
      have hpre : e ⁻¹' s = Set.univ.pi (fun _ : Fin 1 => s) := by
        ext S
        simp [e, Fin.forall_fin_one]
      rw [hpre, Measure.pi_pi]
      simp
    have hcomp := hmp.integral_comp e.measurableEmbedding (fun A => u A * v A)
    simpa [e] using hcomp
  | M + 1, u, v, hu, hv => by
    have hΦ : Continuous (fun S : Fin (M + 2) → SliceConfig N Ls =>
        u (S 0) * (∏ k : Fin (M + 1), (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ)) *
          v (S (Fin.last (M + 1)))) :=
      ((hu.comp (continuous_apply 0)).mul (continuous_kernelProd N β Ls (M + 1))).mul
        (hv.comp (continuous_apply (Fin.last (M + 1))))
    rw [integral_fin_peel_zero N Ls M _ hΦ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    dsimp only
    have hprod_split : ∀ S' : Fin (M + 1) → SliceConfig N Ls,
        u (consSlice A S' 0) *
          (∏ k : Fin (M + 1),
            (wilsonTransferKernel N β Ls (consSlice A S' k.castSucc) (consSlice A S' k.succ) : ℂ)) *
          v (consSlice A S' (Fin.last (M + 1))) =
        u A * ((wilsonTransferKernel N β Ls A (S' 0) : ℂ) *
          (∏ k : Fin M, (wilsonTransferKernel N β Ls (S' k.castSucc) (S' k.succ) : ℂ)) *
          v (S' (Fin.last M))) := by
      intro S'
      rw [Fin.prod_univ_succ]
      have hlast : Fin.last (M + 1) = (Fin.last M).succ := by ext; simp
      rw [hlast]
      simp only [consSlice_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        consSlice_one, consSlice_succ, consSlice_succ_castSucc]
      ring
    simp_rw [hprod_split]
    rw [integral_const_mul]
    congr 1
    have hu' : Continuous (fun B : SliceConfig N Ls => (wilsonTransferKernel N β Ls A B : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_wilsonTransferKernel_right N β Ls A)
    rw [markov_chain_contraction N β Ls M _ v hu' hv, Function.iterate_succ_apply']
    rfl

/-- **Lemma 2 (Intermediate-Slice Markov Split at index `a` inside `Fin (b + a + 1)`)**:
    Writing the total length as `b + a` makes both `a = 0` (`b + 0 = b`) and `a + 1`
    (`b + (a + 1) = (b + a) + 1`) definitionally exact with zero re-indexing! -/
lemma markov_chain_split_middle (N : ℕ) (β : ℝ) (Ls : ℕ) (b : ℕ) :
    ∀ (a : ℕ) (u w v : SliceConfig N Ls → ℂ),
      Continuous u → Continuous w → Continuous v →
      ∫ S : Fin (b + a + 1) → SliceConfig N Ls,
          u (S 0) * w (S ⟨a, by omega⟩) * v (S (Fin.last (b + a))) *
            (∏ k : Fin (b + a), (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))
          ∂(Measure.pi fun _ : Fin (b + a + 1) => sliceHaarMeasure N Ls) =
        ∫ A : SliceConfig N Ls,
          ((transferOp N β Ls)^[a] u A) * w A * ((transferOp N β Ls)^[b] v A)
          ∂(sliceHaarMeasure N Ls)
  | 0, u, w, v, hu, hw, hv => by
    simp only [Function.iterate_zero_apply]
    have heq : (fun S : Fin (b + 1) → SliceConfig N Ls =>
        u (S 0) * w (S ⟨0, by omega⟩) * v (S (Fin.last b)) *
          (∏ k : Fin b, (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))) =
        (fun S => (u (S 0) * w (S 0)) *
          (∏ k : Fin b, (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ)) *
          v (S (Fin.last b))) := by
      funext S
      have h0 : (⟨0, by omega⟩ : Fin (b + 1)) = 0 := rfl
      rw [h0]
      ring
    change ∫ S : Fin (b + 1) → SliceConfig N Ls,
        u (S 0) * w (S ⟨0, by omega⟩) * v (S (Fin.last b)) *
          (∏ k : Fin b, (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))
        ∂(Measure.pi fun _ : Fin (b + 1) => sliceHaarMeasure N Ls) = _
    rw [heq]
    have hmc := markov_chain_contraction N β Ls b (fun A => u A * w A) v (hu.mul hw) hv
    simpa [mul_assoc] using hmc
  | a + 1, u, w, v, hu, hw, hv => by
    let μ := sliceHaarMeasure N Ls
    have hΦ : Continuous (fun S : Fin (b + a + 2) → SliceConfig N Ls =>
        u (S 0) * w (S ⟨a + 1, by omega⟩) * v (S (Fin.last (b + a + 1))) *
          (∏ k : Fin (b + a + 1), (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))) :=
      (((hu.comp (continuous_apply 0)).mul
          (hw.comp (continuous_apply (⟨a + 1, by omega⟩ : Fin (b + a + 2))))).mul
        (hv.comp (continuous_apply (Fin.last (b + a + 1))))).mul
        (continuous_kernelProd N β Ls (b + a + 1))
    change ∫ S : Fin (b + a + 2) → SliceConfig N Ls,
        u (S 0) * w (S ⟨a + 1, by omega⟩) * v (S (Fin.last (b + a + 1))) *
          (∏ k : Fin (b + a + 1), (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))
        ∂(Measure.pi fun _ : Fin (b + a + 2) => μ) = _
    rw [integral_fin_peel_zero N Ls (b + a) _ hΦ]
    have hsplit : ∀ (X : SliceConfig N Ls) (S' : Fin (b + a + 1) → SliceConfig N Ls),
        u (consSlice X S' 0) * w (consSlice X S' ⟨a + 1, by omega⟩) *
          v (consSlice X S' (Fin.last (b + a + 1))) *
          (∏ k : Fin (b + a + 1),
            (wilsonTransferKernel N β Ls (consSlice X S' k.castSucc) (consSlice X S' k.succ) : ℂ)) =
        (u X * (wilsonTransferKernel N β Ls X (S' 0) : ℂ)) *
          (w (S' ⟨a, by omega⟩) * v (S' (Fin.last (b + a))) *
            (∏ k : Fin (b + a), (wilsonTransferKernel N β Ls (S' k.castSucc) (S' k.succ) : ℂ))) := by
      intro X S'
      rw [Fin.prod_univ_succ]
      have ha' : (⟨a + 1, by omega⟩ : Fin (b + a + 2)) = (⟨a, by omega⟩ : Fin (b + a + 1)).succ := by
        ext; simp
      have hlast' : Fin.last (b + a + 1) = (Fin.last (b + a)).succ := by ext; simp
      rw [ha', hlast']
      simp only [consSlice_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        consSlice_one, consSlice_succ, consSlice_succ_castSucc]
      ring
    simp_rw [hsplit]
    have hint_swap : Integrable
        (fun q : SliceConfig N Ls × (Fin (b + a + 1) → SliceConfig N Ls) =>
          (u q.1 * (wilsonTransferKernel N β Ls q.1 (q.2 0) : ℂ)) *
            (w (q.2 ⟨a, by omega⟩) * v (q.2 (Fin.last (b + a))) *
              (∏ k : Fin (b + a),
                (wilsonTransferKernel N β Ls (q.2 k.castSucc) (q.2 k.succ) : ℂ))))
        (μ.prod (Measure.pi fun _ : Fin (b + a + 1) => μ)) :=
      integrable_continuous_compact _
        (((hu.comp continuous_fst).mul
            (Complex.continuous_ofReal.comp
              ((continuous_wilsonTransferKernel N β Ls).comp
                (Continuous.prodMk continuous_fst ((continuous_apply 0).comp continuous_snd))))).mul
          (((hw.comp ((continuous_apply (⟨a, by omega⟩ : Fin (b + a + 1))).comp continuous_snd)).mul
              (hv.comp ((continuous_apply (Fin.last (b + a))).comp continuous_snd))).mul
            ((continuous_kernelProd N β Ls (b + a)).comp continuous_snd)))
    rw [← integral_prod _ hint_swap, integral_prod_symm _ hint_swap]
    have hinner : ∀ S' : Fin (b + a + 1) → SliceConfig N Ls,
        (∫ X : SliceConfig N Ls,
          (u X * (wilsonTransferKernel N β Ls X (S' 0) : ℂ)) *
            (w (S' ⟨a, by omega⟩) * v (S' (Fin.last (b + a))) *
              (∏ k : Fin (b + a),
                (wilsonTransferKernel N β Ls (S' k.castSucc) (S' k.succ) : ℂ))) ∂μ) =
        transferOp N β Ls u (S' 0) * w (S' ⟨a, by omega⟩) * v (S' (Fin.last (b + a))) *
          (∏ k : Fin (b + a), (wilsonTransferKernel N β Ls (S' k.castSucc) (S' k.succ) : ℂ)) := by
      intro S'
      rw [integral_mul_const]
      have hT : ∫ X : SliceConfig N Ls, u X * (wilsonTransferKernel N β Ls X (S' 0) : ℂ) ∂μ =
          transferOp N β Ls u (S' 0) := by
        unfold transferOp
        refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
        dsimp only
        rw [wilsonTransferKernel_symm N β Ls X (S' 0), mul_comm]
      rw [hT]
      ring
    simp_rw [hinner]
    rw [markov_chain_split_middle N β Ls b a (transferOp N β Ls u) w v
      (continuous_transferOp N β Ls hu) hw hv]
    simp_rw [← Function.iterate_succ_apply]

/-- **Lemma 3 (General Two-Point Multi-Slab Contraction for `n + k₂ + k₁`)**:
    Writing the total length as `n + k₂ + k₁` makes induction on `k₁` definitionally exact! -/
theorem markov_chain_two_point (N : ℕ) (β : ℝ) (Ls : ℕ) (n k₂ : ℕ) :
    ∀ (k₁ : ℕ) (u F G v : SliceConfig N Ls → ℂ),
      Continuous u → Continuous F → Continuous G → Continuous v →
      ∫ S : Fin (n + k₂ + k₁ + 1) → SliceConfig N Ls,
          u (S 0) * F (S ⟨k₁, by omega⟩) * G (S ⟨k₁ + n, by omega⟩) *
            v (S (Fin.last (n + k₂ + k₁))) *
            (∏ k : Fin (n + k₂ + k₁),
              (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))
          ∂(Measure.pi fun _ : Fin (n + k₂ + k₁ + 1) => sliceHaarMeasure N Ls) =
        ∫ A : SliceConfig N Ls,
          ((transferOp N β Ls)^[k₁] u A) * F A *
            ((transferOp N β Ls)^[n]
              (fun B => G B * ((transferOp N β Ls)^[k₂] v B)) A)
          ∂(sliceHaarMeasure N Ls)
  | 0, u, F, G, v, hu, hF, hG, hv => by
    simp only [Function.iterate_zero_apply]
    let μ := sliceHaarMeasure N Ls
    -- Re-index `Fin (n + k₂ + 1)` to `Fin (k₂ + n + 1)` once for `markov_chain_split_middle`
    let eIdx : Fin (k₂ + n + 1) ≃ Fin (n + k₂ + 1) := finCongr (by omega)
    have hmpIdx := measurePreserving_piCongrLeft (fun _ : Fin (n + k₂ + 1) => μ) eIdx
    have hrew : ∫ S : Fin (n + k₂ + 1) → SliceConfig N Ls,
          u (S 0) * F (S ⟨0, by omega⟩) * G (S ⟨0 + n, by omega⟩) *
            v (S (Fin.last (n + k₂))) *
            (∏ k : Fin (n + k₂),
              (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))
          ∂(Measure.pi fun _ : Fin (n + k₂ + 1) => μ) =
        ∫ S : Fin (k₂ + n + 1) → SliceConfig N Ls,
          (u (S 0) * F (S 0)) * G (S ⟨n, by omega⟩) * v (S (Fin.last (k₂ + n))) *
            (∏ k : Fin (k₂ + n),
              (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))
          ∂(Measure.pi fun _ : Fin (k₂ + n + 1) => μ) := by
      rw [← hmpIdx.integral_comp (MeasurableEquiv.piCongrLeft _ eIdx).measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun S => ?_)
      dsimp only
      have hcast : ∀ i : Fin (n + k₂ + 1),
          MeasurableEquiv.piCongrLeft (fun _ => SliceConfig N Ls) eIdx S i =
            S (eIdx.symm i) := fun i => by
        simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      simp_rw [hcast]
      have h0a : eIdx.symm 0 = 0 := by ext; simp [eIdx]
      have h0b : eIdx.symm ⟨0, by omega⟩ = 0 := by ext; simp [eIdx]
      have hn : eIdx.symm ⟨0 + n, by omega⟩ = ⟨n, by omega⟩ := by ext; simp [eIdx]
      have hlast : eIdx.symm (Fin.last (n + k₂)) = Fin.last (k₂ + n) := by
        ext; simp [eIdx]
      rw [h0a, h0b, hn, hlast]
      congr 1
      refine Finset.prod_equiv (finCongr (by omega) : Fin (n + k₂) ≃ Fin (k₂ + n))
        (by simp) (fun k _ => ?_)
      have hc1 : eIdx.symm k.castSucc =
          ((finCongr (by omega) : Fin (n + k₂) ≃ Fin (k₂ + n)) k).castSucc := by
        ext; simp [eIdx]
      have hc2 : eIdx.symm k.succ =
          ((finCongr (by omega) : Fin (n + k₂) ≃ Fin (k₂ + n)) k).succ := by
        ext; simp [eIdx]
      rw [hc1, hc2]
    change ∫ S : Fin (n + k₂ + 1) → SliceConfig N Ls,
        u (S 0) * F (S ⟨0, by omega⟩) * G (S ⟨0 + n, by omega⟩) *
          v (S (Fin.last (n + k₂))) *
          (∏ k : Fin (n + k₂),
            (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))
        ∂(Measure.pi fun _ : Fin (n + k₂ + 1) => μ) = _
    rw [hrew, markov_chain_split_middle N β Ls k₂ n (fun A => u A * F A) G v (hu.mul hF) hG hv]
    have hsym := integral_mul_transferOp_iterate N β Ls n
      (u := fun A => u A * F A)
      (v := fun B => G B * ((transferOp N β Ls)^[k₂] v B))
      (hu.mul hF) (hG.mul (continuous_transferOp_iterate N β Ls k₂ hv))
    simpa [mul_assoc] using hsym.symm
  | k₁ + 1, u, F, G, v, hu, hF, hG, hv => by
    let μ := sliceHaarMeasure N Ls
    have hΦ : Continuous (fun S : Fin (n + k₂ + k₁ + 2) → SliceConfig N Ls =>
        u (S 0) * F (S ⟨k₁ + 1, by omega⟩) * G (S ⟨k₁ + 1 + n, by omega⟩) *
          v (S (Fin.last (n + k₂ + k₁ + 1))) *
          (∏ k : Fin (n + k₂ + k₁ + 1),
            (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))) :=
      ((((hu.comp (continuous_apply 0)).mul
          (hF.comp (continuous_apply (⟨k₁ + 1, by omega⟩ : Fin (n + k₂ + k₁ + 2))))).mul
        (hG.comp (continuous_apply (⟨k₁ + 1 + n, by omega⟩ : Fin (n + k₂ + k₁ + 2))))).mul
        (hv.comp (continuous_apply (Fin.last (n + k₂ + k₁ + 1))))).mul
        (continuous_kernelProd N β Ls (n + k₂ + k₁ + 1))
    change ∫ S : Fin (n + k₂ + k₁ + 2) → SliceConfig N Ls,
        u (S 0) * F (S ⟨k₁ + 1, by omega⟩) * G (S ⟨k₁ + 1 + n, by omega⟩) *
          v (S (Fin.last (n + k₂ + k₁ + 1))) *
          (∏ k : Fin (n + k₂ + k₁ + 1),
            (wilsonTransferKernel N β Ls (S k.castSucc) (S k.succ) : ℂ))
        ∂(Measure.pi fun _ : Fin (n + k₂ + k₁ + 2) => μ) = _
    rw [integral_fin_peel_zero N Ls (n + k₂ + k₁) _ hΦ]
    have hsplit : ∀ (X : SliceConfig N Ls) (S' : Fin (n + k₂ + k₁ + 1) → SliceConfig N Ls),
        u (consSlice X S' 0) * F (consSlice X S' ⟨k₁ + 1, by omega⟩) *
          G (consSlice X S' ⟨k₁ + 1 + n, by omega⟩) *
          v (consSlice X S' (Fin.last (n + k₂ + k₁ + 1))) *
          (∏ k : Fin (n + k₂ + k₁ + 1),
            (wilsonTransferKernel N β Ls (consSlice X S' k.castSucc) (consSlice X S' k.succ) : ℂ)) =
        (u X * (wilsonTransferKernel N β Ls X (S' 0) : ℂ)) *
          (F (S' ⟨k₁, by omega⟩) * G (S' ⟨k₁ + n, by omega⟩) *
            v (S' (Fin.last (n + k₂ + k₁))) *
            (∏ k : Fin (n + k₂ + k₁),
              (wilsonTransferKernel N β Ls (S' k.castSucc) (S' k.succ) : ℂ))) := by
      intro X S'
      rw [Fin.prod_univ_succ]
      have hk1' : (⟨k₁ + 1, by omega⟩ : Fin (n + k₂ + k₁ + 2)) =
          (⟨k₁, by omega⟩ : Fin (n + k₂ + k₁ + 1)).succ := by ext; simp
      have hkn' : (⟨k₁ + 1 + n, by omega⟩ : Fin (n + k₂ + k₁ + 2)) =
          (⟨k₁ + n, by omega⟩ : Fin (n + k₂ + k₁ + 1)).succ := by ext; simp; omega
      have hlast' : Fin.last (n + k₂ + k₁ + 1) = (Fin.last (n + k₂ + k₁)).succ := by ext; simp
      rw [hk1', hkn', hlast']
      simp only [consSlice_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        consSlice_one, consSlice_succ, consSlice_succ_castSucc]
      ring
    simp_rw [hsplit]
    have hint_swap : Integrable
        (fun q : SliceConfig N Ls × (Fin (n + k₂ + k₁ + 1) → SliceConfig N Ls) =>
          (u q.1 * (wilsonTransferKernel N β Ls q.1 (q.2 0) : ℂ)) *
            (F (q.2 ⟨k₁, by omega⟩) * G (q.2 ⟨k₁ + n, by omega⟩) *
              v (q.2 (Fin.last (n + k₂ + k₁))) *
              (∏ k : Fin (n + k₂ + k₁),
                (wilsonTransferKernel N β Ls (q.2 k.castSucc) (q.2 k.succ) : ℂ))))
        (μ.prod (Measure.pi fun _ : Fin (n + k₂ + k₁ + 1) => μ)) :=
      integrable_continuous_compact _
        (((hu.comp continuous_fst).mul
            (Complex.continuous_ofReal.comp
              ((continuous_wilsonTransferKernel N β Ls).comp
                (Continuous.prodMk continuous_fst ((continuous_apply 0).comp continuous_snd))))).mul
          ((((hF.comp ((continuous_apply (⟨k₁, by omega⟩ : Fin (n + k₂ + k₁ + 1))).comp continuous_snd)).mul
              (hG.comp ((continuous_apply (⟨k₁ + n, by omega⟩ : Fin (n + k₂ + k₁ + 1))).comp continuous_snd))).mul
              (hv.comp ((continuous_apply (Fin.last (n + k₂ + k₁))).comp continuous_snd))).mul
            ((continuous_kernelProd N β Ls (n + k₂ + k₁)).comp continuous_snd)))
    rw [← integral_prod _ hint_swap, integral_prod_symm _ hint_swap]
    have hinner : ∀ S' : Fin (n + k₂ + k₁ + 1) → SliceConfig N Ls,
        (∫ X : SliceConfig N Ls,
          (u X * (wilsonTransferKernel N β Ls X (S' 0) : ℂ)) *
            (F (S' ⟨k₁, by omega⟩) * G (S' ⟨k₁ + n, by omega⟩) *
              v (S' (Fin.last (n + k₂ + k₁))) *
              (∏ k : Fin (n + k₂ + k₁),
                (wilsonTransferKernel N β Ls (S' k.castSucc) (S' k.succ) : ℂ))) ∂μ) =
        transferOp N β Ls u (S' 0) * F (S' ⟨k₁, by omega⟩) * G (S' ⟨k₁ + n, by omega⟩) *
          v (S' (Fin.last (n + k₂ + k₁))) *
          (∏ k : Fin (n + k₂ + k₁),
            (wilsonTransferKernel N β Ls (S' k.castSucc) (S' k.succ) : ℂ)) := by
      intro S'
      rw [integral_mul_const]
      have hT : ∫ X : SliceConfig N Ls, u X * (wilsonTransferKernel N β Ls X (S' 0) : ℂ) ∂μ =
          transferOp N β Ls u (S' 0) := by
        unfold transferOp
        refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
        dsimp only
        rw [wilsonTransferKernel_symm N β Ls X (S' 0), mul_comm]
      rw [hT]
      ring
    simp_rw [hinner]
    rw [markov_chain_two_point N β Ls n k₂ k₁ (transferOp N β Ls u) F G v
      (continuous_transferOp N β Ls hu) hF hG hv]
    simp_rw [← Function.iterate_succ_apply]

/-- **Part (b) of `YM-OSL03`: Exact Markov Chain Factorization of `boxWilsonPartitionFn`**:
    `Z_{Λ, β} = ∫ A, bdyWeight(A) * ((transferOp)^[2 * Λ.Lt] bdyWeight)(A) dμ(A)`. -/
theorem boxWilsonPartitionFn_eq_transferOp_iterate (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ) =
      ∫ A : SliceConfig N Λ.Ls,
        bdyWeight N β Λ.Ls A *
          ((transferOp N β Λ.Ls)^[2 * Λ.Lt] (bdyWeight N β Λ.Ls) A)
        ∂(sliceHaarMeasure N Λ.Ls) := by
  have hcast : (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ) =
      ∫ U : FiniteBoxConfig N Λ,
        (boxWilsonWeight β Λ U : ℂ) * (1 : ℂ)
        ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) := by
    unfold boxWilsonPartitionFn
    simp only [mul_one]
    exact (integral_ofReal (𝕜 := ℂ)).symm
  rw [hcast]
  rw [temporal_gauge_reduction_integral N β Λ (fun _ => (1 : ℂ))
    (fun _ _ => rfl) (fun _ _ _ => rfl) continuous_const]
  simp only [mul_one]
  have hwt : ∀ S : MultiSliceConfig N Λ,
      (boxWilsonWeight β Λ (temporalGaugeBoxConfig Λ S) : ℂ) =
        bdyWeight N β Λ.Ls (S 0) *
          (∏ k : Fin (2 * Λ.Lt),
            (wilsonTransferKernel N β Λ.Ls (S k.castSucc) (S k.succ) : ℂ)) *
          bdyWeight N β Λ.Ls (S (Fin.last (2 * Λ.Lt))) := by
    intro S
    rw [boxWilsonWeight_temporalGaugeBoxConfig β Λ S]
    unfold chainWeight bdyWeight
    push_cast
    rfl
  simp_rw [hwt]
  exact markov_chain_contraction N β Λ.Ls (2 * Λ.Lt)
    (bdyWeight N β Λ.Ls) (bdyWeight N β Λ.Ls)
    (continuous_bdyWeight N β Λ.Ls) (continuous_bdyWeight N β Λ.Ls)

/-- **Part (c) of `YM-OSL03`: Exact Multi-Slab `timeShiftConfig` Two-Point Correlator Formula**:
    Connects `timeShiftConfig n` directly to the `n`-th power `(transferOp N β Λ.Ls)^[n]`. -/
theorem boxWilson_timeShift_twoPoint_eq_transferOp (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (t₀ : ℤ) (n : ℕ) (ht₀ : -(Λ.Lt : ℤ) ≤ t₀) (htn : t₀ + (n : ℤ) ≤ (Λ.Lt : ℤ))
    (F G : SliceConfig N Λ.Ls → ℂ)
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_inv : ∀ h A, F (sliceGaugeAct h A) = F A)
    (hG_inv : ∀ h A, G (sliceGaugeAct h A) = G A) :
    let k₁ : ℕ := (t₀ + (Λ.Lt : ℤ)).toNat
    let k₂ : ℕ := ((Λ.Lt : ℤ) - t₀ - (n : ℤ)).toNat
    k₁ + n + k₂ = 2 * Λ.Lt ∧
    ∫ U : FiniteBoxConfig N Λ,
        (boxWilsonWeight β Λ U : ℂ) *
          (F (extractSlice t₀ (extendBoxConfig U)) *
           G (extractSlice t₀ (timeShiftConfig n (extendBoxConfig U))))
        ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) =
      ∫ A : SliceConfig N Λ.Ls,
        ((transferOp N β Λ.Ls)^[k₁] (bdyWeight N β Λ.Ls) A) * F A *
          ((transferOp N β Λ.Ls)^[n]
            (fun B => G B * ((transferOp N β Λ.Ls)^[k₂] (bdyWeight N β Λ.Ls) B)) A)
        ∂(sliceHaarMeasure N Λ.Ls) := by
  intro k₁ k₂
  have hsum : k₁ + n + k₂ = 2 * Λ.Lt := by omega
  refine ⟨hsum, ?_⟩
  let Obs : GaugeConfig N → ℂ := fun U =>
    F (extractSlice t₀ U) * G (extractSlice t₀ (timeShiftConfig n U))
  have hObs_eq : ∀ U : GaugeConfig N,
      Obs U = F (extractSlice t₀ U) * G (extractSlice (t₀ + (n : ℤ)) U) := by
    intro U
    simp only [Obs, extractSlice_timeShiftConfig]
  have hObs_gauge : ∀ g U, Obs (gaugeAct g U) = Obs U := by
    intro g U
    rw [hObs_eq, hObs_eq, extractSlice_gaugeAct, extractSlice_gaugeAct, hF_inv, hG_inv]
  have hObs_loc : ∀ U V, (∀ l ∈ Λ.boxLinks, U l = V l) → Obs U = Obs V := by
    intro U V hUV
    rw [hObs_eq, hObs_eq]
    have h1 : extractSlice (Ls := Λ.Ls) t₀ U = extractSlice t₀ V := by
      funext sl
      exact hUV _ ((embedLink_mem_boxLinks_iff Λ t₀ sl.1).mpr ⟨⟨ht₀, by omega⟩, sl.2⟩)
    have h2 : extractSlice (Ls := Λ.Ls) (t₀ + (n : ℤ)) U = extractSlice (t₀ + (n : ℤ)) V := by
      funext sl
      exact hUV _ ((embedLink_mem_boxLinks_iff Λ (t₀ + (n : ℤ)) sl.1).mpr ⟨⟨by omega, htn⟩, sl.2⟩)
    rw [h1, h2]
  have hObs_cont : Continuous (fun U : FiniteBoxConfig N Λ => Obs (extendBoxConfig U)) := by
    have hEq : (fun U : FiniteBoxConfig N Λ => Obs (extendBoxConfig U)) =
        fun U => F (extractSlice t₀ (extendBoxConfig U)) *
          G (extractSlice (t₀ + (n : ℤ)) (extendBoxConfig U)) := by
      funext U; exact hObs_eq _
    rw [hEq]
    have hc1 : Continuous (fun U : FiniteBoxConfig N Λ => extractSlice (Ls := Λ.Ls) t₀ (extendBoxConfig U)) :=
      continuous_pi fun sl => LatticeOSTransfer.continuous_extendBoxConfig_apply _
    have hc2 : Continuous (fun U : FiniteBoxConfig N Λ =>
        extractSlice (Ls := Λ.Ls) (t₀ + (n : ℤ)) (extendBoxConfig U)) :=
      continuous_pi fun sl => LatticeOSTransfer.continuous_extendBoxConfig_apply _
    exact (hF_cont.comp hc1).mul (hG_cont.comp hc2)
  change ∫ U : FiniteBoxConfig N Λ,
      (boxWilsonWeight β Λ U : ℂ) * Obs (extendBoxConfig U)
      ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) = _
  rw [temporal_gauge_reduction_integral N β Λ Obs hObs_gauge hObs_loc hObs_cont]
  -- Re-index `Fin (2 * Λ.Lt + 1)` to `Fin (n + k₂ + k₁ + 1)`
  let eIdx : Fin (n + k₂ + k₁ + 1) ≃ Fin (2 * Λ.Lt + 1) := finCongr (by omega)
  let μ := sliceHaarMeasure N Λ.Ls
  have hmpIdx := measurePreserving_piCongrLeft (fun _ : Fin (2 * Λ.Lt + 1) => μ) eIdx
  have hrew : ∫ S : MultiSliceConfig N Λ,
        (boxWilsonWeight β Λ (temporalGaugeBoxConfig Λ S) : ℂ) *
          Obs (extendBoxConfig (temporalGaugeBoxConfig Λ S))
        ∂(multiSliceHaarMeasure N Λ) =
      ∫ S : Fin (n + k₂ + k₁ + 1) → SliceConfig N Λ.Ls,
        bdyWeight N β Λ.Ls (S 0) * F (S ⟨k₁, by omega⟩) * G (S ⟨k₁ + n, by omega⟩) *
          bdyWeight N β Λ.Ls (S (Fin.last (n + k₂ + k₁))) *
          (∏ k : Fin (n + k₂ + k₁),
            (wilsonTransferKernel N β Λ.Ls (S k.castSucc) (S k.succ) : ℂ))
        ∂(Measure.pi fun _ : Fin (n + k₂ + k₁ + 1) => μ) := by
    unfold multiSliceHaarMeasure
    rw [← hmpIdx.integral_comp (MeasurableEquiv.piCongrLeft _ eIdx).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun S => ?_)
    dsimp only
    set S' : MultiSliceConfig N Λ := MeasurableEquiv.piCongrLeft (fun _ => SliceConfig N Λ.Ls) eIdx S
    have hS' : ∀ i : Fin (2 * Λ.Lt + 1), S' i = S (eIdx.symm i) := fun i => by
      simp [S', MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hObsS' : Obs (extendBoxConfig (temporalGaugeBoxConfig Λ S')) =
        F (S ⟨k₁, by omega⟩) * G (S ⟨k₁ + n, by omega⟩) := by
      rw [hObs_eq]
      have ht1 : sliceTime Λ ⟨k₁, by omega⟩ = t₀ := by
        unfold sliceTime; simp only; omega
      have ht2 : sliceTime Λ ⟨k₁ + n, by omega⟩ = t₀ + (n : ℤ) := by
        unfold sliceTime; simp only; omega
      have he1 : extractSlice t₀ (extendBoxConfig (temporalGaugeBoxConfig Λ S')) = S' ⟨k₁, by omega⟩ := by
        simpa [ht1] using extractSlice_temporalGaugeBoxConfig Λ S' ⟨k₁, by omega⟩
      have he2 : extractSlice (t₀ + (n : ℤ)) (extendBoxConfig (temporalGaugeBoxConfig Λ S')) =
          S' ⟨k₁ + n, by omega⟩ := by
        simpa [ht2] using extractSlice_temporalGaugeBoxConfig Λ S' ⟨k₁ + n, by omega⟩
      rw [he1, he2, hS', hS']
      have hi1 : eIdx.symm ⟨k₁, by omega⟩ = ⟨k₁, by omega⟩ := by ext; simp [eIdx]
      have hi2 : eIdx.symm ⟨k₁ + n, by omega⟩ = ⟨k₁ + n, by omega⟩ := by ext; simp [eIdx]
      rw [hi1, hi2]
    rw [hObsS', boxWilsonWeight_temporalGaugeBoxConfig β Λ S']
    unfold chainWeight bdyWeight
    push_cast
    rw [hS' 0, hS' (Fin.last (2 * Λ.Lt))]
    have h0 : eIdx.symm 0 = 0 := by ext; simp [eIdx]
    have hlast : eIdx.symm (Fin.last (2 * Λ.Lt)) = Fin.last (n + k₂ + k₁) := by
      ext; simp [eIdx]
    rw [h0, hlast]
    have hprod :
        (∏ k : Fin (2 * Λ.Lt),
          (wilsonTransferKernel N β Λ.Ls (S' k.castSucc) (S' k.succ) : ℂ)) =
        ∏ k : Fin (n + k₂ + k₁),
          (wilsonTransferKernel N β Λ.Ls (S k.castSucc) (S k.succ) : ℂ) := by
      refine Finset.prod_equiv (finCongr (by omega) : Fin (2 * Λ.Lt) ≃ Fin (n + k₂ + k₁))
        (by simp) (fun k _ => ?_)
      rw [hS', hS']
      have hc1 : eIdx.symm k.castSucc =
          ((finCongr (by omega) : Fin (2 * Λ.Lt) ≃ Fin (n + k₂ + k₁)) k).castSucc := by
        ext; simp [eIdx]
      have hc2 : eIdx.symm k.succ =
          ((finCongr (by omega) : Fin (2 * Λ.Lt) ≃ Fin (n + k₂ + k₁)) k).succ := by
        ext; simp [eIdx]
      rw [hc1, hc2]
    rw [hprod]
    ring
  rw [hrew]
  exact markov_chain_two_point N β Λ.Ls n k₂ k₁
    (bdyWeight N β Λ.Ls) F G (bdyWeight N β Λ.Ls)
    (continuous_bdyWeight N β Λ.Ls) hF_cont hG_cont (continuous_bdyWeight N β Λ.Ls)

/-- **Gap `YM-OSL03`**: Exact multi-slab temporal-axial-gauge Markov factorization of the
    4D `SymmetricBox` Wilson Gibbs measure into iterated powers of the symmetric lattice
    transfer operator `transferOp`, closing Red-Team Finding `RT3-2`.

    - Pinning conjuncts fix `wilsonTransferKernel`, `transferOp`, `bdyWeight`,
      `temporalGaugeBoxConfig` (temporal links `= 1`, slice `k` equals `S k`), and
      `extractSlice t₀ (timeShiftConfig n U) = extractSlice (t₀ + n) U`.
    - **(a)** Exact temporal-gauge reduction of any gauge-invariant continuous box observable.
    - **(b)** Exact Markov-chain factorization of `boxWilsonPartitionFn`.
    - **(c)** Exact multi-slab `timeShiftConfig` two-point correlator formula (both numerator
      and normalized `boxWilsonExpectation`) directly linking `timeShiftConfig n` to
      `(transferOp N β Λ.Ls)^[n]`. -/
def Stmt_MultiSlabTemporalGaugeFactorization : Prop :=
  -- Pinning conjuncts
  (∀ (N : ℕ) (β : ℝ) (Ls : ℕ) (A B : SliceConfig N Ls),
    wilsonTransferKernel N β Ls A B =
      Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls A
        - interSliceTemporalAction β Ls A B
        - (1 / 2 : ℝ) * sliceSpatialAction β Ls B) ∧
    bdyWeight N β Ls A = (Real.exp (-(1 / 2 : ℝ) * sliceSpatialAction β Ls A) : ℂ)) ∧
  (∀ (N : ℕ) (β : ℝ) (Ls : ℕ) (f : SliceConfig N Ls → ℂ) (A : SliceConfig N Ls),
    transferOp N β Ls f A =
      ∫ B : SliceConfig N Ls, (wilsonTransferKernel N β Ls A B : ℂ) * f B
        ∂(sliceHaarMeasure N Ls)) ∧
  (∀ (N : ℕ) (Ls : ℕ) (t₀ : ℤ) (n : ℕ) (U : GaugeConfig N),
    extractSlice (Ls := Ls) t₀ (timeShiftConfig n U) = extractSlice (t₀ + (n : ℤ)) U) ∧
  (∀ (N : ℕ) (Λ : SymmetricBox) (S : MultiSliceConfig N Λ),
    (∀ l : Link, l.dir = 0 → extendBoxConfig (temporalGaugeBoxConfig Λ S) l = 1) ∧
    (∀ k : Fin (2 * Λ.Lt + 1),
      extractSlice (sliceTime Λ k) (extendBoxConfig (temporalGaugeBoxConfig Λ S)) = S k)) ∧
  -- Main three bridge theorems for every N, β, Λ
  ∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox),
    -- (a) Exact temporal-gauge reduction of 4D box Wilson integrals & expectations
    (∀ (F : GaugeConfig N → ℂ),
      (∀ g : GaugeTransform N, ∀ U : GaugeConfig N, F (gaugeAct g U) = F U) →
      (∀ U V : GaugeConfig N, (∀ l ∈ Λ.boxLinks, U l = V l) → F U = F V) →
      Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) →
      ∫ U : FiniteBoxConfig N Λ,
          (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U)
          ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) =
        ∫ S : MultiSliceConfig N Λ,
          (boxWilsonWeight β Λ (temporalGaugeBoxConfig Λ S) : ℂ) *
            F (extendBoxConfig (temporalGaugeBoxConfig Λ S))
          ∂(multiSliceHaarMeasure N Λ)) ∧
    -- (b) Exact Markov-chain factorization of boxWilsonPartitionFn
    ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ) =
      ∫ A : SliceConfig N Λ.Ls,
        bdyWeight N β Λ.Ls A *
          ((transferOp N β Λ.Ls)^[2 * Λ.Lt] (bdyWeight N β Λ.Ls) A)
        ∂(sliceHaarMeasure N Λ.Ls)) ∧
    -- (c) Exact multi-slab timeShiftConfig two-point correlator formula
    (∀ (t₀ : ℤ) (n : ℕ), -(Λ.Lt : ℤ) ≤ t₀ → t₀ + (n : ℤ) ≤ (Λ.Lt : ℤ) →
      ∀ (F G : SliceConfig N Λ.Ls → ℂ),
        Continuous F → Continuous G →
        (∀ h A, F (sliceGaugeAct h A) = F A) →
        (∀ h A, G (sliceGaugeAct h A) = G A) →
        let k₁ : ℕ := (t₀ + (Λ.Lt : ℤ)).toNat
        let k₂ : ℕ := ((Λ.Lt : ℤ) - t₀ - (n : ℤ)).toNat
        k₁ + n + k₂ = 2 * Λ.Lt ∧
        (∫ U : FiniteBoxConfig N Λ,
            (boxWilsonWeight β Λ U : ℂ) *
              (F (extractSlice t₀ (extendBoxConfig U)) *
               G (extractSlice t₀ (timeShiftConfig n (extendBoxConfig U))))
            ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) =
          ∫ A : SliceConfig N Λ.Ls,
            ((transferOp N β Λ.Ls)^[k₁] (bdyWeight N β Λ.Ls) A) * F A *
              ((transferOp N β Λ.Ls)^[n]
                (fun B => G B * ((transferOp N β Λ.Ls)^[k₂] (bdyWeight N β Λ.Ls) B)) A)
            ∂(sliceHaarMeasure N Λ.Ls)) ∧
        (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
            (fun U => F (extractSlice t₀ U) * G (extractSlice t₀ (timeShiftConfig n U))) =
          (∫ A : SliceConfig N Λ.Ls,
              bdyWeight N β Λ.Ls A *
                ((transferOp N β Λ.Ls)^[2 * Λ.Lt] (bdyWeight N β Λ.Ls) A)
              ∂(sliceHaarMeasure N Λ.Ls))⁻¹ *
            (∫ A : SliceConfig N Λ.Ls,
              ((transferOp N β Λ.Ls)^[k₁] (bdyWeight N β Λ.Ls) A) * F A *
                ((transferOp N β Λ.Ls)^[n]
                  (fun B => G B * ((transferOp N β Λ.Ls)^[k₂] (bdyWeight N β Λ.Ls) B)) A)
              ∂(sliceHaarMeasure N Λ.Ls))))

theorem multi_slab_temporal_gauge_factorization :
    Stmt_MultiSlabTemporalGaugeFactorization := by
  refine ⟨fun _ _ _ _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ _ _ => rfl,
    fun _ _ t₀ n U => extractSlice_timeShiftConfig t₀ n U,
    fun _ Λ S => ⟨temporalGaugeBoxConfig_temporal Λ S,
      extractSlice_temporalGaugeBoxConfig Λ S⟩,
    fun N β Λ => ?_⟩
  refine ⟨fun F hG hL hC => temporal_gauge_reduction_integral N β Λ F hG hL hC,
    boxWilsonPartitionFn_eq_transferOp_iterate N β Λ, ?_⟩
  intro t₀ n ht₀ htn F G hFc hGc hFi hGi
  obtain ⟨hsum, hnum⟩ := boxWilson_timeShift_twoPoint_eq_transferOp N β Λ t₀ n ht₀ htn F G
    hFc hGc hFi hGi
  refine ⟨hsum, hnum, ?_⟩
  unfold boxWilsonExpectation
  rw [boxWilsonPartitionFn_eq_transferOp_iterate N β Λ, hnum]

/-! ## 6. Positivity-Improving Transfer Operator & Vacuum Uniqueness (`YM-OSL04`) -/

lemma sliceSpatialAction_nonneg {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ)
    (A : SliceConfig N Ls) : 0 ≤ sliceSpatialAction β Ls A :=
  mul_nonneg hβ (Finset.sum_nonneg fun p _ =>
    LatticeOSTransfer.wilsonPlaquetteDensity_nonneg hN (extendSlice A) (embedPlaquette 0 p))

lemma interSliceTemporalAction_nonneg {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ)
    (A B : SliceConfig N Ls) : 0 ≤ interSliceTemporalAction β Ls A B := by
  unfold interSliceTemporalAction
  refine mul_nonneg hβ (Finset.sum_nonneg fun l _ => ?_)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have htr := OSCompletion.abs_re_trace_le_of_mem_sun (A l * (B l)⁻¹)
  have hle : ((1 : ℝ) / (N : ℝ)) * (Matrix.trace (A l * (B l)⁻¹).1).re ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hNpos]
    exact (le_abs_self _).trans htr
  linarith

theorem wilsonTransferKernel_le_one {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Ls : ℕ)
    (A B : SliceConfig N Ls) : wilsonTransferKernel N β Ls A B ≤ 1 := by
  unfold wilsonTransferKernel
  rw [Real.exp_le_one_iff]
  have h1 := sliceSpatialAction_nonneg hN hβ Ls A
  have h2 := interSliceTemporalAction_nonneg hN hβ Ls A B
  have h3 := sliceSpatialAction_nonneg hN hβ Ls B
  linarith

/-- Self-adjointness of `transferOp` on continuous slice observables `C(SliceConfig N Ls, ℂ)`. -/
theorem transferOp_selfAdjoint (N : ℕ) (β : ℝ) (Ls : ℕ)
    (f g : C(SliceConfig N Ls, ℂ)) :
    ∫ A : SliceConfig N Ls, star (f A) * transferOp N β Ls g A ∂(sliceHaarMeasure N Ls) =
      ∫ A : SliceConfig N Ls, star (transferOp N β Ls f A) * g A ∂(sliceHaarMeasure N Ls) := by
  have hsym := integral_mul_transferOp N β Ls
    (u := fun A => star (f A)) (v := fun A => g A) f.continuous.star g.continuous
  rw [hsym]
  refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
  dsimp only
  congr 1
  unfold transferOp
  rw [← LatticeRP.integral_star_complex]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  dsimp only
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]

/-- Elementary Cauchy–Schwarz inequality for continuous real functions on a compact probability
    space: `(∫ u v)² ≤ (∫ u²) * (∫ v²)`. -/
lemma sq_integral_mul_le_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, (u x) ^ 2 ∂μ) * (∫ x, (v x) ^ 2 ∂μ) := by
  set a : ℝ := ∫ x, (u x) ^ 2 ∂μ
  set b : ℝ := ∫ x, u x * v x ∂μ
  set c : ℝ := ∫ x, (v x) ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * u x - v x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hiu : Integrable (fun x => (u x) ^ 2) μ :=
      integrable_continuous_compact μ (hu.pow 2)
    have hiuv : Integrable (fun x => u x * v x) μ :=
      integrable_continuous_compact μ (hu.mul hv)
    have hiv : Integrable (fun x => (v x) ^ 2) μ :=
      integrable_continuous_compact μ (hv.pow 2)
    have hexp : ∫ x, (t * u x - v x) ^ 2 ∂μ = t ^ 2 * a - 2 * t * b + c := by
      have hpt : (fun x => (t * u x - v x) ^ 2) =
          fun x => (t ^ 2 * (u x) ^ 2 - 2 * t * (u x * v x)) + (v x) ^ 2 := by
        funext x; ring
      rw [hpt,
        integral_add (f := fun x => t ^ 2 * (u x) ^ 2 - 2 * t * (u x * v x))
          (g := fun x => (v x) ^ 2)
          ((hiu.const_mul (t ^ 2)).sub (hiuv.const_mul (2 * t))) hiv,
        integral_sub (f := fun x => t ^ 2 * (u x) ^ 2) (g := fun x => 2 * t * (u x * v x))
          (hiu.const_mul (t ^ 2)) (hiuv.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  have ha : 0 ≤ a := integral_nonneg fun x => sq_nonneg _
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hb0 : b = 0 := by
      by_contra hne
      have h1 := hquad (c / (2 * b) + 1)
      have h2 := hquad (c / (2 * b) - 1)
      rw [← ha0] at h1 h2
      have h1' : (c / (2 * b) + 1) ^ 2 * 0 - 2 * (c / (2 * b) + 1) * b + c = -2 * b := by
        have h2b : (2 : ℝ) * b ≠ 0 := mul_ne_zero two_ne_zero hne
        field_simp [h2b]
        ring
      have h2' : (c / (2 * b) - 1) ^ 2 * 0 - 2 * (c / (2 * b) - 1) * b + c = 2 * b := by
        have h2b : (2 : ℝ) * b ≠ 0 := mul_ne_zero two_ne_zero hne
        field_simp [h2b]
        ring
      rw [h1'] at h1
      rw [h2'] at h2
      exact hne (by linarith)
    rw [hb0, ← ha0]
    norm_num
  · have hmin := hquad (b / a)
    have hcalc : (b / a) ^ 2 * a - 2 * (b / a) * b + c = (a * c - b ^ 2) / a := by
      field_simp [hapos.ne']
      ring
    rw [hcalc] at hmin
    have hnum : 0 ≤ a * c - b ^ 2 := (div_nonneg_iff.mp hmin).elim
      (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hapos))
    linarith

/-- Explicit Hilbert–Schmidt `L²` bound for `transferOp` on continuous slice observables. -/
theorem transferOp_hilbertSchmidt_bound (N : ℕ) (β : ℝ) (Ls : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      M ^ 2 = ∫ A : SliceConfig N Ls, ∫ B : SliceConfig N Ls,
          (wilsonTransferKernel N β Ls A B) ^ 2
        ∂(sliceHaarMeasure N Ls) ∂(sliceHaarMeasure N Ls) ∧
      ∀ f : C(SliceConfig N Ls, ℂ),
        ∫ A : SliceConfig N Ls, ‖transferOp N β Ls f A‖ ^ 2 ∂(sliceHaarMeasure N Ls) ≤
          M ^ 2 * ∫ A : SliceConfig N Ls, ‖f A‖ ^ 2 ∂(sliceHaarMeasure N Ls) := by
  let μ := sliceHaarMeasure N Ls
  let K := wilsonTransferKernel N β Ls
  let hsSq : ℝ := ∫ A, ∫ B, (K A B) ^ 2 ∂μ ∂μ
  have hKcont : Continuous (Function.uncurry K) := continuous_wilsonTransferKernel N β Ls
  have hKsq_cont : Continuous (fun q : SliceConfig N Ls × SliceConfig N Ls => (K q.1 q.2) ^ 2) :=
    hKcont.pow 2
  have hne : (Set.univ : Set (SliceConfig N Ls × SliceConfig N Ls)).Nonempty :=
    ⟨(fun _ => 1, fun _ => 1), Set.mem_univ _⟩
  obtain ⟨q₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hKsq_cont.continuousOn
  have hmin_pos : 0 < (K q₀.1 q₀.2) ^ 2 := sq_pos_of_pos (wilsonTransferKernel_pos N β Ls q₀.1 q₀.2)
  have hsSq_pos : 0 < hsSq := by
    have hprod : hsSq = ∫ q, (K q.1 q.2) ^ 2 ∂(μ.prod μ) :=
      (integral_prod _ (integrable_continuous_compact _ hKsq_cont)).symm
    rw [hprod]
    have hle : ∫ _q : SliceConfig N Ls × SliceConfig N Ls, (K q₀.1 q₀.2) ^ 2 ∂(μ.prod μ) ≤
        ∫ q, (K q.1 q.2) ^ 2 ∂(μ.prod μ) :=
      integral_mono (integrable_const _) (integrable_continuous_compact _ hKsq_cont)
        (fun q => hmin (Set.mem_univ q))
    have hconst : ∫ _q : SliceConfig N Ls × SliceConfig N Ls, (K q₀.1 q₀.2) ^ 2 ∂(μ.prod μ) =
        (K q₀.1 q₀.2) ^ 2 := by
      simp [integral_const]
    linarith
  refine ⟨Real.sqrt hsSq, Real.sqrt_pos.mpr hsSq_pos, Real.sq_sqrt hsSq_pos.le, fun f => ?_⟩
  rw [Real.sq_sqrt hsSq_pos.le]
  have hpt : ∀ A : SliceConfig N Ls,
      ‖transferOp N β Ls f A‖ ^ 2 ≤
        (∫ B, (K A B) ^ 2 ∂μ) * (∫ B, ‖f B‖ ^ 2 ∂μ) := by
    intro A
    have hnorm : ‖transferOp N β Ls f A‖ ≤ ∫ B, K A B * ‖f B‖ ∂μ := by
      unfold transferOp
      calc ‖∫ B, (K A B : ℂ) * f B ∂μ‖
          ≤ ∫ B, ‖(K A B : ℂ) * f B‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ B, K A B * ‖f B‖ ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (wilsonTransferKernel_pos N β Ls A B)]
    have hsq : ‖transferOp N β Ls f A‖ ^ 2 ≤ (∫ B, K A B * ‖f B‖ ∂μ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hKA : Continuous (fun B => K A B) :=
      continuous_wilsonTransferKernel_right N β Ls A
    exact hsq.trans (sq_integral_mul_le_of_continuous μ hKA f.continuous.norm)
  have hint_lhs : Integrable (fun A => ‖transferOp N β Ls f A‖ ^ 2) μ :=
    integrable_continuous_compact μ (((continuous_transferOp N β Ls f.continuous).norm).pow 2)
  have hcont_Ksq_A : Continuous (fun A => ∫ B, (K A B) ^ 2 ∂μ) := by
    have h := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun A B => (K A B) ^ 2) hKsq_cont isCompact_univ
    rw [Measure.restrict_univ] at h
    exact h
  have hint_rhs : Integrable (fun A => (∫ B, (K A B) ^ 2 ∂μ) * (∫ B, ‖f B‖ ^ 2 ∂μ)) μ :=
    integrable_continuous_compact μ (hcont_Ksq_A.mul continuous_const)
  calc ∫ A, ‖transferOp N β Ls f A‖ ^ 2 ∂μ
      ≤ ∫ A, (∫ B, (K A B) ^ 2 ∂μ) * (∫ B, ‖f B‖ ^ 2 ∂μ) ∂μ :=
        integral_mono hint_lhs hint_rhs hpt
    _ = hsSq * ∫ B, ‖f B‖ ^ 2 ∂μ := by
        rw [integral_mul_const]

/-- Real part of `transferOp` applied to a real-valued function equals the real Bochner integral. -/
lemma transferOp_ofReal_re (N : ℕ) (β : ℝ) (Ls : ℕ) (f : SliceConfig N Ls → ℝ)
    (A : SliceConfig N Ls) :
    (transferOp N β Ls (fun B => (f B : ℂ)) A).re =
      ∫ B : SliceConfig N Ls, wilsonTransferKernel N β Ls A B * f B ∂(sliceHaarMeasure N Ls) := by
  unfold transferOp
  have h : (fun B => (wilsonTransferKernel N β Ls A B : ℂ) * (f B : ℂ)) =
      fun B => ((wilsonTransferKernel N β Ls A B * f B : ℝ) : ℂ) := by
    funext B; push_cast; rfl
  have hre : ∫ B : SliceConfig N Ls, ((wilsonTransferKernel N β Ls A B * f B : ℝ) : ℂ)
      ∂(sliceHaarMeasure N Ls) =
      ((∫ B : SliceConfig N Ls, wilsonTransferKernel N β Ls A B * f B
        ∂(sliceHaarMeasure N Ls) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [h, hre, Complex.ofReal_re]

/-- **Part (c) of `YM-OSL04`: Strict Positivity-Improving Property of `transferOp`**:
    Every continuous nonnegative function `f ≥ 0` that is strictly positive at some point `A₀`
    is mapped by `transferOp` to a function strictly positive EVERYWHERE on `SliceConfig N Ls`. -/
theorem transferOp_positivity_improving (N : ℕ) (β : ℝ) (Ls : ℕ)
    (f : SliceConfig N Ls → ℝ) (hf_cont : Continuous f)
    (hf_nonneg : ∀ A, 0 ≤ f A) (hf_pos : ∃ A₀, 0 < f A₀) :
    ∀ A : SliceConfig N Ls, 0 < (transferOp N β Ls (fun B => (f B : ℂ)) A).re := by
  obtain ⟨A₀, hA₀⟩ := hf_pos
  intro A
  rw [transferOp_ofReal_re]
  let μ := sliceHaarMeasure N Ls
  let U : Set (SliceConfig N Ls) := f ⁻¹' Set.Ioi (f A₀ / 2)
  have hU_open : IsOpen U := isOpen_Ioi.preimage hf_cont
  have hU_ne : U.Nonempty := ⟨A₀, by simp [U]; linarith⟩
  have hμU_pos : 0 < μ U := hU_open.measure_pos μ hU_ne
  have hμU_real_pos : 0 < (μ U).toReal :=
    ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top μ U)
  have hKA_cont : Continuous (fun B : SliceConfig N Ls => wilsonTransferKernel N β Ls A B) :=
    continuous_wilsonTransferKernel_right N β Ls A
  have hne : (Set.univ : Set (SliceConfig N Ls)).Nonempty := ⟨A₀, Set.mem_univ _⟩
  obtain ⟨B₀, _, hB₀_min⟩ := isCompact_univ.exists_isMinOn hne hKA_cont.continuousOn
  set Kmin : ℝ := wilsonTransferKernel N β Ls A B₀
  have hKmin_pos : 0 < Kmin := wilsonTransferKernel_pos N β Ls A B₀
  set c : ℝ := Kmin * (f A₀ / 2)
  have hc_pos : 0 < c := mul_pos hKmin_pos (by linarith)
  have hle : ∀ B : SliceConfig N Ls,
      U.indicator (fun _ => c) B ≤ wilsonTransferKernel N β Ls A B * f B := by
    intro B
    by_cases hB : B ∈ U
    · rw [Set.indicator_of_mem hB]
      have hfB : f A₀ / 2 < f B := hB
      have hKB : Kmin ≤ wilsonTransferKernel N β Ls A B := hB₀_min (Set.mem_univ B)
      exact mul_le_mul hKB hfB.le (by linarith) (wilsonTransferKernel_pos N β Ls A B).le
    · rw [Set.indicator_of_notMem hB]
      exact mul_nonneg (wilsonTransferKernel_pos N β Ls A B).le (hf_nonneg B)
  have hint_ind : Integrable (U.indicator (fun _ => c)) μ :=
    (integrable_const c).indicator hU_open.measurableSet
  have hint_Kf : Integrable (fun B => wilsonTransferKernel N β Ls A B * f B) μ :=
    integrable_continuous_compact μ (hKA_cont.mul hf_cont)
  have hmon := integral_mono hint_ind hint_Kf hle
  have hind_val : ∫ B, U.indicator (fun _ => c) B ∂μ = (μ U).toReal * c := by
    rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul]
    rfl
  rw [hind_val] at hmon
  exact lt_of_lt_of_le (mul_pos hμU_real_pos hc_pos) hmon

/-- **Part (d) of `YM-OSL04` (Real Version): Perron–Frobenius Strict Ground-State Uniqueness**:
    If `φ > 0` is a continuous eigenfunction of `transferOp` with eigenvalue `lam > 0`, then
    every continuous real eigenfunction `ψ` with eigenvalue `lam` is a scalar multiple of `φ`. -/
theorem transferOp_ground_state_unique_real (N : ℕ) (β : ℝ) (Ls : ℕ)
    (φ : SliceConfig N Ls → ℝ) (lam : ℝ)
    (hφ_cont : Continuous φ) (hφ_pos : ∀ A, 0 < φ A) (_hlam_pos : 0 < lam)
    (hφ_eig : transferOp N β Ls (fun B => (φ B : ℂ)) = fun A => (lam : ℂ) * (φ A : ℂ))
    (ψ : SliceConfig N Ls → ℝ) (hψ_cont : Continuous ψ)
    (hψ_eig : transferOp N β Ls (fun B => (ψ B : ℂ)) = fun A => (lam : ℂ) * (ψ A : ℂ)) :
    ∃ c : ℝ, ∀ A : SliceConfig N Ls, ψ A = c * φ A := by
  have hratio_cont : Continuous (fun A : SliceConfig N Ls => ψ A / φ A) :=
    hψ_cont.div hφ_cont fun A => (hφ_pos A).ne'
  have hne : (Set.univ : Set (SliceConfig N Ls)).Nonempty := ⟨fun _ => 1, Set.mem_univ _⟩
  obtain ⟨A₀, _, hA₀_min⟩ := isCompact_univ.exists_isMinOn hne hratio_cont.continuousOn
  set c : ℝ := ψ A₀ / φ A₀
  refine ⟨c, ?_⟩
  let h : SliceConfig N Ls → ℝ := fun A => ψ A - c * φ A
  have hh_cont : Continuous h := hψ_cont.sub (continuous_const.mul hφ_cont)
  have hh_nonneg : ∀ A, 0 ≤ h A := by
    intro A
    have hle : c ≤ ψ A / φ A := hA₀_min (Set.mem_univ A)
    have hmul : c * φ A ≤ ψ A := (le_div_iff₀ (hφ_pos A)).mp hle
    simp only [h]
    linarith
  have hh_A₀ : h A₀ = 0 := by
    simp only [h, c]
    rw [div_mul_cancel₀ _ (hφ_pos A₀).ne']
    ring
  have hTh_A₀ : (transferOp N β Ls (fun B => (h B : ℂ)) A₀).re = 0 := by
    rw [transferOp_ofReal_re]
    have hKcont : Continuous (fun B => wilsonTransferKernel N β Ls A₀ B) :=
      continuous_wilsonTransferKernel_right N β Ls A₀
    have hsub : (fun B => wilsonTransferKernel N β Ls A₀ B * h B) =
        fun B => wilsonTransferKernel N β Ls A₀ B * ψ B -
          c * (wilsonTransferKernel N β Ls A₀ B * φ B) := by
      funext B; simp only [h]; ring
    rw [hsub,
      integral_sub (f := fun B => wilsonTransferKernel N β Ls A₀ B * ψ B)
        (g := fun B => c * (wilsonTransferKernel N β Ls A₀ B * φ B))
        (integrable_continuous_compact _ (hKcont.mul hψ_cont))
        ((integrable_continuous_compact _ (hKcont.mul hφ_cont)).const_mul c),
      integral_const_mul]
    have h1 : ∫ B, wilsonTransferKernel N β Ls A₀ B * ψ B ∂(sliceHaarMeasure N Ls) =
        lam * ψ A₀ := by
      rw [← transferOp_ofReal_re]
      have := congrArg Complex.re (congrFun hψ_eig A₀)
      simpa using this
    have h2 : ∫ B, wilsonTransferKernel N β Ls A₀ B * φ B ∂(sliceHaarMeasure N Ls) =
        lam * φ A₀ := by
      rw [← transferOp_ofReal_re]
      have := congrArg Complex.re (congrFun hφ_eig A₀)
      simpa using this
    rw [h1, h2]
    have hzero : lam * ψ A₀ - c * (lam * φ A₀) = lam * h A₀ := by simp only [h]; ring
    rw [hzero, hh_A₀, mul_zero]
  intro A
  by_contra hneA
  have hposA : 0 < h A := lt_of_le_of_ne (hh_nonneg A) (by
    intro h0; exact hneA (sub_eq_zero.mp h0.symm))
  have hstrict := transferOp_positivity_improving N β Ls h hh_cont hh_nonneg ⟨A, hposA⟩ A₀
  linarith

/-- Complex version of Perron–Frobenius ground-state uniqueness (real & imaginary parts split). -/
theorem transferOp_ground_state_unique_complex (N : ℕ) (β : ℝ) (Ls : ℕ)
    (φ : SliceConfig N Ls → ℝ) (lam : ℝ)
    (hφ_cont : Continuous φ) (hφ_pos : ∀ A, 0 < φ A) (hlam_pos : 0 < lam)
    (hφ_eig : transferOp N β Ls (fun B => (φ B : ℂ)) = fun A => (lam : ℂ) * (φ A : ℂ))
    (ψ : SliceConfig N Ls → ℂ) (hψ_cont : Continuous ψ)
    (hψ_eig : transferOp N β Ls ψ = fun A => (lam : ℂ) * ψ A) :
    ∃ c : ℂ, ∀ A : SliceConfig N Ls, ψ A = c * (φ A : ℂ) := by
  have hsplit_op : ∀ A : SliceConfig N Ls,
      transferOp N β Ls ψ A =
        ((∫ B, wilsonTransferKernel N β Ls A B * (ψ B).re ∂(sliceHaarMeasure N Ls) : ℝ) : ℂ) +
        Complex.I *
          ((∫ B, wilsonTransferKernel N β Ls A B * (ψ B).im ∂(sliceHaarMeasure N Ls) : ℝ) : ℂ) := by
    intro A
    have hKcont := continuous_wilsonTransferKernel_right N β Ls A
    unfold transferOp
    have hexp : (fun B => (wilsonTransferKernel N β Ls A B : ℂ) * ψ B) =
        fun B => ((wilsonTransferKernel N β Ls A B * (ψ B).re : ℝ) : ℂ) +
          Complex.I * ((wilsonTransferKernel N β Ls A B * (ψ B).im : ℝ) : ℂ) := by
      funext B
      apply Complex.ext <;> simp
    have hr1 : ∫ B, ((wilsonTransferKernel N β Ls A B * (ψ B).re : ℝ) : ℂ) ∂(sliceHaarMeasure N Ls) =
        ((∫ B, wilsonTransferKernel N β Ls A B * (ψ B).re ∂(sliceHaarMeasure N Ls) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    have hr2 : ∫ B, ((wilsonTransferKernel N β Ls A B * (ψ B).im : ℝ) : ℂ) ∂(sliceHaarMeasure N Ls) =
        ((∫ B, wilsonTransferKernel N β Ls A B * (ψ B).im ∂(sliceHaarMeasure N Ls) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hexp,
      integral_add (f := fun B => ((wilsonTransferKernel N β Ls A B * (ψ B).re : ℝ) : ℂ))
        (g := fun B => Complex.I * ((wilsonTransferKernel N β Ls A B * (ψ B).im : ℝ) : ℂ))
        (integrable_continuous_compact _ (Complex.continuous_ofReal.comp
          (hKcont.mul (Complex.continuous_re.comp hψ_cont))))
        (integrable_continuous_compact _ (continuous_const.mul (Complex.continuous_ofReal.comp
          (hKcont.mul (Complex.continuous_im.comp hψ_cont))))),
      integral_const_mul, hr1, hr2]
  have hre_eig : transferOp N β Ls (fun B => ((ψ B).re : ℂ)) =
      fun A => (lam : ℂ) * ((ψ A).re : ℂ) := by
    funext A
    have hA := congrFun hψ_eig A
    rw [hsplit_op A] at hA
    have hre := congrArg Complex.re hA
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero] at hre
    have hr0 : ∫ B, ((wilsonTransferKernel N β Ls A B * (ψ B).re : ℝ) : ℂ) ∂(sliceHaarMeasure N Ls) =
        ((∫ B, wilsonTransferKernel N β Ls A B * (ψ B).re ∂(sliceHaarMeasure N Ls) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    apply Complex.ext
    · rw [transferOp_ofReal_re, hre]; simp
    · unfold transferOp
      have h0 : (fun B => (wilsonTransferKernel N β Ls A B : ℂ) * ((ψ B).re : ℂ)) =
          fun B => ((wilsonTransferKernel N β Ls A B * (ψ B).re : ℝ) : ℂ) := by
        funext B; push_cast; rfl
      rw [h0, hr0]; simp
  have him_eig : transferOp N β Ls (fun B => ((ψ B).im : ℂ)) =
      fun A => (lam : ℂ) * ((ψ A).im : ℂ) := by
    funext A
    have hA := congrFun hψ_eig A
    rw [hsplit_op A] at hA
    have him := congrArg Complex.im hA
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add] at him
    have hi0 : ∫ B, ((wilsonTransferKernel N β Ls A B * (ψ B).im : ℝ) : ℂ) ∂(sliceHaarMeasure N Ls) =
        ((∫ B, wilsonTransferKernel N β Ls A B * (ψ B).im ∂(sliceHaarMeasure N Ls) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    apply Complex.ext
    · rw [transferOp_ofReal_re, him]; simp
    · unfold transferOp
      have h0 : (fun B => (wilsonTransferKernel N β Ls A B : ℂ) * ((ψ B).im : ℂ)) =
          fun B => ((wilsonTransferKernel N β Ls A B * (ψ B).im : ℝ) : ℂ) := by
        funext B; push_cast; rfl
      rw [h0, hi0]; simp
  obtain ⟨c1, hc1⟩ := transferOp_ground_state_unique_real N β Ls φ lam hφ_cont hφ_pos hlam_pos
    hφ_eig (fun A => (ψ A).re) (Complex.continuous_re.comp hψ_cont) hre_eig
  obtain ⟨c2, hc2⟩ := transferOp_ground_state_unique_real N β Ls φ lam hφ_cont hφ_pos hlam_pos
    hφ_eig (fun A => (ψ A).im) (Complex.continuous_im.comp hψ_cont) him_eig
  refine ⟨(c1 : ℂ) + Complex.I * (c2 : ℂ), fun A => ?_⟩
  apply Complex.ext
  · simp [hc1 A]
  · simp [hc2 A]

/-- **Gap `YM-OSL04`**: Self-adjointness, Hilbert–Schmidt `L²` bound, strict positivity-improving
    property, and Perron–Frobenius ground-state uniqueness for the lattice Wilson transfer
    operator `transferOp N β Ls` for every `N ≥ 2`, `β ≥ 0`, `Ls ≥ 1`. -/
def Stmt_LatticeTransferOperatorPositivityAndUniqueness : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ), 0 ≤ β → ∀ (Ls : ℕ), 1 ≤ Ls →
    -- (a) Strict positivity, upper bound ≤ 1, symmetry, and joint continuity of the kernel
    ((∀ A B : SliceConfig N Ls,
        0 < wilsonTransferKernel N β Ls A B ∧ wilsonTransferKernel N β Ls A B ≤ 1) ∧
     (∀ A B : SliceConfig N Ls,
        wilsonTransferKernel N β Ls A B = wilsonTransferKernel N β Ls B A) ∧
     Continuous (Function.uncurry (wilsonTransferKernel N β Ls))) ∧
    -- (b) Self-adjointness & explicit Hilbert–Schmidt L² bound on continuous observables
    ((∀ f g : C(SliceConfig N Ls, ℂ),
        ∫ A : SliceConfig N Ls, star (f A) * transferOp N β Ls g A ∂(sliceHaarMeasure N Ls) =
          ∫ A : SliceConfig N Ls, star (transferOp N β Ls f A) * g A ∂(sliceHaarMeasure N Ls)) ∧
     (∃ M : ℝ, 0 < M ∧
        M ^ 2 = ∫ A : SliceConfig N Ls, ∫ B : SliceConfig N Ls,
            (wilsonTransferKernel N β Ls A B) ^ 2
          ∂(sliceHaarMeasure N Ls) ∂(sliceHaarMeasure N Ls) ∧
        ∀ f : C(SliceConfig N Ls, ℂ),
          ∫ A : SliceConfig N Ls, ‖transferOp N β Ls f A‖ ^ 2 ∂(sliceHaarMeasure N Ls) ≤
            M ^ 2 * ∫ A : SliceConfig N Ls, ‖f A‖ ^ 2 ∂(sliceHaarMeasure N Ls))) ∧
    -- (c) Strict positivity-improving property
    (∀ (f : SliceConfig N Ls → ℝ), Continuous f → (∀ A, 0 ≤ f A) → (∃ A₀, 0 < f A₀) →
      ∀ A : SliceConfig N Ls, 0 < (transferOp N β Ls (fun B => (f B : ℂ)) A).re) ∧
    -- (d) Strict ground-state uniqueness (real & complex continuous eigenfunctions)
    (∀ (φ : SliceConfig N Ls → ℝ) (lam : ℝ),
      Continuous φ → (∀ A, 0 < φ A) → 0 < lam →
      transferOp N β Ls (fun B => (φ B : ℂ)) = (fun A => (lam : ℂ) * (φ A : ℂ)) →
      (∀ (ψ : SliceConfig N Ls → ℝ), Continuous ψ →
        transferOp N β Ls (fun B => (ψ B : ℂ)) = (fun A => (lam : ℂ) * (ψ A : ℂ)) →
        ∃ c : ℝ, ∀ A, ψ A = c * φ A) ∧
      (∀ (ψ : SliceConfig N Ls → ℂ), Continuous ψ →
        transferOp N β Ls ψ = (fun A => (lam : ℂ) * ψ A) →
        ∃ c : ℂ, ∀ A, ψ A = c * (φ A : ℂ)))

theorem lattice_transfer_operator_positivity_and_uniqueness :
    Stmt_LatticeTransferOperatorPositivityAndUniqueness := by
  intro N hN2 β hβ Ls _hLs
  have hN1 : 1 ≤ N := by omega
  refine ⟨⟨fun A B => ⟨wilsonTransferKernel_pos N β Ls A B,
        wilsonTransferKernel_le_one hN1 hβ Ls A B⟩,
      wilsonTransferKernel_symm N β Ls,
      continuous_wilsonTransferKernel N β Ls⟩,
    ⟨transferOp_selfAdjoint N β Ls,
      transferOp_hilbertSchmidt_bound N β Ls⟩,
    transferOp_positivity_improving N β Ls,
    fun φ lam hφc hφp hlp hφe =>
      ⟨transferOp_ground_state_unique_real N β Ls φ lam hφc hφp hlp hφe,
       transferOp_ground_state_unique_complex N β Ls φ lam hφc hφp hlp hφe⟩⟩

end YangMillsMassGap.Research.MultiSlabTransfer
