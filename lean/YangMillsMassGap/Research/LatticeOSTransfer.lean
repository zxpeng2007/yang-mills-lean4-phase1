import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.OSCompletion

/-!
# Exact Time-Reflection Symmetry of the Finite Symmetric-Box Wilson Gibbs Measure

For a time-reflection-symmetric box `Λ = [-Lt, Lt] × [-Ls, Ls]³` we prove:

1. `timeReflectConfig` is an involution on `GaugeConfig N`;
2. the induced link map `reflectLink` is an involution preserving `Λ.boxLinks`;
3. the induced plaquette map `reflectPlaquette` is an involution preserving `Λ.boxPlaquettes`
   and intertwining the real parts of the plaquette traces;
4. the Wilson action on `Λ.boxPlaquettes` is invariant under time reflection;
5. the normalized Wilson Gibbs expectation (with the genuine `SU(N)` Haar measure) is
   invariant under time reflection for *every* observable `F`, and the reflection
   restricted to the box is a measure-preserving map of the product Haar measure.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace YangMillsMassGap.Research.LatticeOSTransfer

open YangMillsMassGap

/-! ## 1. Site-level identities -/

lemma timeReflectSite_timeReflectSite (x : Site) : timeReflectSite (timeReflectSite x) = x := by
  funext μ
  fin_cases μ <;> simp [timeReflectSite]

lemma shiftSite_timeReflectSite_shift_zero (x : Site) :
    shiftSite (timeReflectSite (shiftSite x 0)) 0 = timeReflectSite x := by
  funext μ
  fin_cases μ <;> simp [timeReflectSite, shiftSite, unitStep]

lemma shiftSite_timeReflectSite_of_ne {i : Fin 4} (hi : i ≠ 0) (x : Site) :
    shiftSite (timeReflectSite x) i = timeReflectSite (shiftSite x i) := by
  funext μ
  fin_cases i <;> fin_cases μ <;> simp_all [timeReflectSite, shiftSite, unitStep]

lemma shiftSite_comm (x : Site) (i j : Fin 4) :
    shiftSite (shiftSite x i) j = shiftSite (shiftSite x j) i := by
  funext μ
  simp only [shiftSite]
  ring

lemma mem_boxSites_iff (Λ : SymmetricBox) (x : Site) :
    x ∈ Λ.boxSites ↔ ∀ μ : Fin 4,
      x μ ∈ (if μ = 0 then Finset.Icc (-(Λ.Lt : ℤ)) (Λ.Lt : ℤ)
        else Finset.Icc (-(Λ.Ls : ℤ)) (Λ.Ls : ℤ)) := by
  unfold SymmetricBox.boxSites
  exact Fintype.mem_piFinset

lemma timeReflectSite_mem_boxSites_iff (Λ : SymmetricBox) (x : Site) :
    timeReflectSite x ∈ Λ.boxSites ↔ x ∈ Λ.boxSites := by
  rw [mem_boxSites_iff, mem_boxSites_iff]
  refine forall_congr' fun μ => ?_
  by_cases hμ : μ = 0
  · subst hμ
    simp only [timeReflectSite, ite_true, Finset.mem_Icc]
    omega
  · simp [timeReflectSite, hμ]

/-! ## 2. Reflected links -/

/-- Time reflection of an oriented link: temporal links `(x, 0)` go to `(θ(x + e₀), 0)`
    (orientation reversed), spatial links `(x, i)` go to `(θ x, i)`. -/
def reflectLink (l : Link) : Link :=
  if l.dir = 0 then ⟨timeReflectSite (shiftSite l.site 0), 0⟩
  else ⟨timeReflectSite l.site, l.dir⟩

lemma reflectLink_dir (l : Link) : (reflectLink l).dir = l.dir := by
  unfold reflectLink
  split_ifs with h
  · exact h.symm
  · rfl

lemma reflectLink_reflectLink (l : Link) : reflectLink (reflectLink l) = l := by
  obtain ⟨x, d⟩ := l
  by_cases hd : d = 0
  · subst hd
    simp only [reflectLink, ite_true]
    rw [shiftSite_timeReflectSite_shift_zero, timeReflectSite_timeReflectSite]
  · simp only [reflectLink, hd, ite_false, timeReflectSite_timeReflectSite]

lemma timeReflectConfig_apply {N : ℕ} (U : GaugeConfig N) (l : Link) :
    timeReflectConfig U l =
      if l.dir = 0 then (U (reflectLink l))⁻¹ else U (reflectLink l) := by
  unfold timeReflectConfig reflectLink
  split_ifs <;> rfl

lemma mem_boxLinks_iff (Λ : SymmetricBox) (l : Link) :
    l ∈ Λ.boxLinks ↔ l.site ∈ Λ.boxSites ∧ shiftSite l.site l.dir ∈ Λ.boxSites := by
  unfold SymmetricBox.boxLinks
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    exact ⟨(Finset.mem_product.mp hp).1, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(l.site, l.dir), Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩, rfl⟩, h2⟩

lemma reflectLink_mem_boxLinks_of_mem (Λ : SymmetricBox) {l : Link} (hl : l ∈ Λ.boxLinks) :
    reflectLink l ∈ Λ.boxLinks := by
  obtain ⟨x, d⟩ := l
  rw [mem_boxLinks_iff] at hl ⊢
  obtain ⟨h1, h2⟩ := hl
  by_cases hd : d = 0
  · subst hd
    simp only [reflectLink, ite_true]
    rw [shiftSite_timeReflectSite_shift_zero, timeReflectSite_mem_boxSites_iff,
      timeReflectSite_mem_boxSites_iff]
    exact ⟨h2, h1⟩
  · simp only [reflectLink, hd, ite_false]
    rw [shiftSite_timeReflectSite_of_ne hd, timeReflectSite_mem_boxSites_iff,
      timeReflectSite_mem_boxSites_iff]
    exact ⟨h1, h2⟩

lemma reflectLink_mem_boxLinks_iff (Λ : SymmetricBox) (l : Link) :
    reflectLink l ∈ Λ.boxLinks ↔ l ∈ Λ.boxLinks := by
  refine ⟨fun h => ?_, reflectLink_mem_boxLinks_of_mem Λ⟩
  have := reflectLink_mem_boxLinks_of_mem Λ h
  rwa [reflectLink_reflectLink] at this

/-- The link reflection as an involutive permutation of the box links. -/
def boxLinkReflect (Λ : SymmetricBox) : Λ.boxLinks ≃ Λ.boxLinks where
  toFun l := ⟨reflectLink l.1, reflectLink_mem_boxLinks_of_mem Λ l.2⟩
  invFun l := ⟨reflectLink l.1, reflectLink_mem_boxLinks_of_mem Λ l.2⟩
  left_inv l := Subtype.ext (reflectLink_reflectLink l.1)
  right_inv l := Subtype.ext (reflectLink_reflectLink l.1)

/-! ## 3. Reflected plaquettes -/

/-- Time reflection of an oriented plaquette: plaquettes with a temporal direction based at
    `x` go to the plaquette based at `θ(x + e₀)` (same directions), purely spatial
    plaquettes go to `(θ x, i, j)`. -/
def reflectPlaquette (p : Plaquette) : Plaquette :=
  if p.dir1 = 0 ∨ p.dir2 = 0 then
    ⟨timeReflectSite (shiftSite p.site 0), p.dir1, p.dir2, p.h_ne⟩
  else ⟨timeReflectSite p.site, p.dir1, p.dir2, p.h_ne⟩

lemma reflectPlaquette_of_temporal (p : Plaquette) (h : p.dir1 = 0 ∨ p.dir2 = 0) :
    reflectPlaquette p = ⟨timeReflectSite (shiftSite p.site 0), p.dir1, p.dir2, p.h_ne⟩ := by
  simp only [reflectPlaquette, h, ite_true]

lemma reflectPlaquette_of_spatial (p : Plaquette) (h : ¬(p.dir1 = 0 ∨ p.dir2 = 0)) :
    reflectPlaquette p = ⟨timeReflectSite p.site, p.dir1, p.dir2, p.h_ne⟩ := by
  simp only [reflectPlaquette, h, ite_false]

lemma reflectPlaquette_reflectPlaquette (p : Plaquette) :
    reflectPlaquette (reflectPlaquette p) = p := by
  obtain ⟨x, a, b, h⟩ := p
  by_cases hab : a = 0 ∨ b = 0
  · rw [reflectPlaquette_of_temporal ⟨x, a, b, h⟩ hab]
    dsimp only
    rw [reflectPlaquette_of_temporal _ hab]
    dsimp only
    rw [shiftSite_timeReflectSite_shift_zero, timeReflectSite_timeReflectSite]
  · rw [reflectPlaquette_of_spatial ⟨x, a, b, h⟩ hab]
    dsimp only
    rw [reflectPlaquette_of_spatial _ hab]
    dsimp only
    rw [timeReflectSite_timeReflectSite]

lemma mem_boxPlaquettes_iff (Λ : SymmetricBox) (p : Plaquette) :
    p ∈ Λ.boxPlaquettes ↔ p.dir1 < p.dir2 ∧ p.site ∈ Λ.boxSites ∧
      shiftSite p.site p.dir1 ∈ Λ.boxSites ∧
      shiftSite p.site p.dir2 ∈ Λ.boxSites ∧
      shiftSite (shiftSite p.site p.dir1) p.dir2 ∈ Λ.boxSites := by
  unfold SymmetricBox.boxPlaquettes
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, h⟩
    exact ⟨s.2.2, (Finset.mem_product.mp hs).1, h⟩
  · rintro ⟨hlt, h0, h⟩
    refine ⟨⟨(p.site, ⟨(p.dir1, p.dir2), hlt⟩),
      Finset.mem_product.mpr ⟨h0, Finset.mem_univ _⟩, rfl⟩, h⟩

lemma reflectPlaquette_mem_of_mem (Λ : SymmetricBox) {p : Plaquette}
    (hp : p ∈ Λ.boxPlaquettes) : reflectPlaquette p ∈ Λ.boxPlaquettes := by
  obtain ⟨x, a, b, h⟩ := p
  rw [mem_boxPlaquettes_iff] at hp ⊢
  obtain ⟨hlt, h0, h1, h2, h12⟩ := hp
  dsimp only at hlt h0 h1 h2 h12
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := h.symm
    have hab : (0 : Fin 4) = 0 ∨ b = 0 := Or.inl rfl
    rw [reflectPlaquette_of_temporal _ hab]
    dsimp only
    refine ⟨hlt, ?_, ?_, ?_, ?_⟩
    · rwa [timeReflectSite_mem_boxSites_iff]
    · rwa [shiftSite_timeReflectSite_shift_zero, timeReflectSite_mem_boxSites_iff]
    · rwa [shiftSite_timeReflectSite_of_ne hb, timeReflectSite_mem_boxSites_iff]
    · rwa [shiftSite_timeReflectSite_shift_zero, shiftSite_timeReflectSite_of_ne hb,
        timeReflectSite_mem_boxSites_iff]
  · have hb : b ≠ 0 := by
      intro hb
      subst hb
      exact absurd hlt (Fin.not_lt_zero a)
    have hab : ¬(a = 0 ∨ b = 0) := by tauto
    rw [reflectPlaquette_of_spatial _ hab]
    dsimp only
    refine ⟨hlt, ?_, ?_, ?_, ?_⟩
    · rwa [timeReflectSite_mem_boxSites_iff]
    · rwa [shiftSite_timeReflectSite_of_ne ha, timeReflectSite_mem_boxSites_iff]
    · rwa [shiftSite_timeReflectSite_of_ne hb, timeReflectSite_mem_boxSites_iff]
    · rwa [shiftSite_timeReflectSite_of_ne ha, shiftSite_timeReflectSite_of_ne hb,
        timeReflectSite_mem_boxSites_iff]

lemma mem_boxPlaquettes_iff_reflect (Λ : SymmetricBox) (p : Plaquette) :
    p ∈ Λ.boxPlaquettes ↔ reflectPlaquette p ∈ Λ.boxPlaquettes := by
  refine ⟨reflectPlaquette_mem_of_mem Λ, fun h => ?_⟩
  have := reflectPlaquette_mem_of_mem Λ h
  rwa [reflectPlaquette_reflectPlaquette] at this

/-! ## 4. Plaquette holonomy under time reflection -/

lemma sun_inv_val {N : ℕ} (U : SUN N) : (U⁻¹).1 = star U.1 := by
  have hL : star U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have hR : U.1 * (U⁻¹).1 = 1 := by
    have hmul : (U * U⁻¹).1 = (1 : SUN N).1 := congrArg Subtype.val (mul_inv_cancel U)
    exact hmul
  calc
    (U⁻¹).1 = (1 : Matrix (Fin N) (Fin N) ℂ) * (U⁻¹).1 := by rw [one_mul]
    _ = (star U.1 * U.1) * (U⁻¹).1 := by rw [hL]
    _ = star U.1 * (U.1 * (U⁻¹).1) := by rw [Matrix.mul_assoc]
    _ = star U.1 * 1 := by rw [hR]
    _ = star U.1 := by rw [mul_one]

lemma re_trace_inv {N : ℕ} (X : SUN N) :
    (Matrix.trace (X⁻¹).1).re = (Matrix.trace X.1).re := by
  rw [sun_inv_val, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rfl

lemma trace_conj {N : ℕ} (g X : SUN N) :
    Matrix.trace (g⁻¹ * X * g).1 = Matrix.trace X.1 := by
  have h1 : (g⁻¹ * X * g).1 = (g⁻¹ * X).1 * g.1 := rfl
  rw [h1, Matrix.trace_mul_comm]
  have h2 : g.1 * (g⁻¹ * X).1 = (g * (g⁻¹ * X)).1 := rfl
  rw [h2, mul_inv_cancel_left]

lemma re_trace_conj_inv {N : ℕ} (g X : SUN N) :
    (Matrix.trace (g⁻¹ * X⁻¹ * g).1).re = (Matrix.trace X.1).re := by
  rw [trace_conj, re_trace_inv]

lemma re_trace_key1 {N : ℕ} (A B C D : SUN N) :
    (Matrix.trace (A⁻¹ * B * C * D⁻¹).1).re = (Matrix.trace (A * D * C⁻¹ * B⁻¹).1).re := by
  have : A⁻¹ * B * C * D⁻¹ = A⁻¹ * (A * D * C⁻¹ * B⁻¹)⁻¹ * A := by group
  rw [this, re_trace_conj_inv]

lemma re_trace_key2 {N : ℕ} (A B C D : SUN N) :
    (Matrix.trace (D * C⁻¹ * B⁻¹ * A).1).re = (Matrix.trace (B * C * D⁻¹ * A⁻¹).1).re := by
  have : D * C⁻¹ * B⁻¹ * A = A⁻¹ * (B * C * D⁻¹ * A⁻¹)⁻¹ * A := by group
  rw [this, re_trace_conj_inv]

theorem re_trace_holonomy_timeReflect {N : ℕ} (U : GaugeConfig N) (p : Plaquette) :
    (Matrix.trace (plaquetteHolonomy (timeReflectConfig U) p).1).re =
      (Matrix.trace (plaquetteHolonomy U (reflectPlaquette p)).1).re := by
  obtain ⟨x, a, b, h⟩ := p
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := h.symm
    have hab : (0 : Fin 4) = 0 ∨ b = 0 := Or.inl rfl
    rw [reflectPlaquette_of_temporal _ hab]
    simp only [plaquetteHolonomy, timeReflectConfig, hb, ite_true, ite_false, inv_inv]
    rw [shiftSite_timeReflectSite_shift_zero, shiftSite_timeReflectSite_of_ne hb,
      shiftSite_comm x b 0]
    exact re_trace_key1 _ _ _ _
  · by_cases hb : b = 0
    · subst hb
      have hab : a = 0 ∨ (0 : Fin 4) = 0 := Or.inr rfl
      rw [reflectPlaquette_of_temporal _ hab]
      simp only [plaquetteHolonomy, timeReflectConfig, ha, ite_true, ite_false, inv_inv]
      rw [shiftSite_timeReflectSite_shift_zero, shiftSite_timeReflectSite_of_ne ha,
        shiftSite_comm x a 0]
      exact re_trace_key2 _ _ _ _
    · have hab : ¬(a = 0 ∨ b = 0) := by tauto
      rw [reflectPlaquette_of_spatial _ hab]
      simp only [plaquetteHolonomy, timeReflectConfig, ha, hb, ite_false]
      rw [shiftSite_timeReflectSite_of_ne ha, shiftSite_timeReflectSite_of_ne hb]

/-! ## 5. Invariance of the Wilson action -/

lemma wilsonPlaquetteDensity_timeReflect {N : ℕ} (U : GaugeConfig N) (p : Plaquette) :
    wilsonPlaquetteDensity (timeReflectConfig U) p = wilsonPlaquetteDensity U (reflectPlaquette p) := by
  unfold wilsonPlaquetteDensity
  rw [re_trace_holonomy_timeReflect]

/-- The Wilson action on the box plaquettes is invariant under time reflection, for every
    (not necessarily box-supported) configuration. -/
theorem wilsonAction_timeReflect {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : GaugeConfig N) :
    wilsonAction β Λ.boxPlaquettes (timeReflectConfig U) = wilsonAction β Λ.boxPlaquettes U := by
  unfold wilsonAction
  have hsum : ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity (timeReflectConfig U) p =
      ∑ p ∈ Λ.boxPlaquettes, wilsonPlaquetteDensity U p :=
    Finset.sum_nbij' reflectPlaquette reflectPlaquette
    (fun p hp => reflectPlaquette_mem_of_mem Λ hp)
    (fun p hp => reflectPlaquette_mem_of_mem Λ hp)
    (fun p _ => reflectPlaquette_reflectPlaquette p)
    (fun p _ => reflectPlaquette_reflectPlaquette p)
    (fun p _ => wilsonPlaquetteDensity_timeReflect U p)
  rw [hsum]

/-! ## 6. The reflection on finite box configurations -/

/-- Time reflection acting on finite box configurations: permute the link coordinates by the
    link reflection and invert the temporal links. -/
def boxReflect {N : ℕ} (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) : FiniteBoxConfig N Λ :=
  fun l => if l.1.dir = 0 then (U (boxLinkReflect Λ l))⁻¹ else U (boxLinkReflect Λ l)

lemma boxReflect_boxReflect {N : ℕ} (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) :
    boxReflect Λ (boxReflect Λ U) = U := by
  funext l
  have hdir : (boxLinkReflect Λ l).1.dir = l.1.dir := reflectLink_dir l.1
  have hσ : boxLinkReflect Λ (boxLinkReflect Λ l) = l := (boxLinkReflect Λ).symm_apply_apply l
  unfold boxReflect
  rw [hdir, hσ]
  split_ifs <;> simp

lemma extendBoxConfig_boxReflect {N : ℕ} (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) :
    extendBoxConfig (boxReflect Λ U) = timeReflectConfig (extendBoxConfig U) := by
  funext l
  rw [timeReflectConfig_apply]
  by_cases hl : l ∈ Λ.boxLinks
  · have hr : reflectLink l ∈ Λ.boxLinks := reflectLink_mem_boxLinks_of_mem Λ hl
    simp only [extendBoxConfig, hl, hr, dite_true, boxReflect]
    rfl
  · have hr : reflectLink l ∉ Λ.boxLinks := fun h => hl ((reflectLink_mem_boxLinks_iff Λ l).mp h)
    simp only [extendBoxConfig, hl, hr, dite_false, inv_one, ite_self]

lemma boxWilsonWeight_boxReflect {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) :
    boxWilsonWeight β Λ (boxReflect Λ U) = boxWilsonWeight β Λ U := by
  unfold boxWilsonWeight
  rw [extendBoxConfig_boxReflect, wilsonAction_timeReflect]

lemma measurable_boxReflect (N : ℕ) (Λ : SymmetricBox) :
    Measurable (boxReflect (N := N) Λ) := by
  rw [measurable_pi_iff]
  intro l
  unfold boxReflect
  split_ifs
  · exact (measurable_pi_apply _).inv
  · exact measurable_pi_apply _

/-- `boxReflect` as a measurable involutive equivalence. -/
def boxReflectEquiv (N : ℕ) (Λ : SymmetricBox) : FiniteBoxConfig N Λ ≃ᵐ FiniteBoxConfig N Λ where
  toFun := boxReflect Λ
  invFun := boxReflect Λ
  left_inv := boxReflect_boxReflect Λ
  right_inv := boxReflect_boxReflect Λ
  measurable_toFun := measurable_boxReflect N Λ
  measurable_invFun := measurable_boxReflect N Λ

/-- The box reflection preserves the product `SU(N)` Haar measure. -/
theorem measurePreserving_boxReflect (N : ℕ) (Λ : SymmetricBox) :
    MeasurePreserving (boxReflect (N := N) Λ)
      (Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
      (Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) := by
  have hperm := measurePreserving_piCongrLeft (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
    (boxLinkReflect Λ).symm
  have hinv := measurePreserving_pi
    (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
    (f := fun l : Λ.boxLinks => if l.1.dir = 0 then (Inv.inv : SUN N → SUN N) else id)
    (fun l => by
      split_ifs
      · exact Measure.measurePreserving_inv _
      · exact MeasurePreserving.id _)
  have hcomp := hinv.comp hperm
  convert hcomp using 1
  funext U l
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [Equiv.piCongrLeft_apply_eq_cast]
  unfold boxReflect
  split_ifs <;> rfl

lemma integral_comp_boxReflect {N : ℕ} (Λ : SymmetricBox) (g : FiniteBoxConfig N Λ → ℂ) :
    ∫ U, g (boxReflect Λ U) ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) =
      ∫ U, g U ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) :=
  (measurePreserving_boxReflect N Λ).integral_comp (boxReflectEquiv N Λ).measurableEmbedding g

lemma integral_real_comp_boxReflect {N : ℕ} (Λ : SymmetricBox) (g : FiniteBoxConfig N Λ → ℝ) :
    ∫ U, g (boxReflect Λ U) ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) =
      ∫ U, g U ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) :=
  (measurePreserving_boxReflect N Λ).integral_comp (boxReflectEquiv N Λ).measurableEmbedding g

/-! ## 7. Invariance of the Wilson Gibbs expectation -/

/-- Time-reflection invariance of the finite-box Wilson Gibbs expectation for every
    observable `F` (no continuity or integrability assumption is needed: the reflection is a
    measure-preserving measurable equivalence of the box configuration space). -/
theorem boxWilsonExpectation_timeReflect (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ) :
    boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ (fun U => F (timeReflectConfig U)) =
      boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ F := by
  unfold boxWilsonExpectation
  congr 1
  have h := integral_comp_boxReflect (N := N) Λ
    (fun U => (boxWilsonWeight β Λ U : ℂ) * F (extendBoxConfig U))
  simp only [boxWilsonWeight_boxReflect, extendBoxConfig_boxReflect] at h
  exact h

theorem boxWilsonPartitionFn_boxReflect (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    ∫ U, boxWilsonWeight β Λ (boxReflect Λ U)
        ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) =
      boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ :=
  integral_real_comp_boxReflect Λ (boxWilsonWeight β Λ)

/-! ## 8. The gap statement -/

/-- **Gap YM-OSL01**: exact time-reflection symmetry of the finite symmetric-box Wilson
    Gibbs measure with the genuine `SU(N)` Haar measure.
    1. `timeReflectConfig` is an involution;
    2. `reflectLink` is an involution of `Link` preserving `Λ.boxLinks`, and it is the link map
       underlying `timeReflectConfig` (temporal links are inverted);
    3. `reflectPlaquette` is an involution preserving `Λ.boxPlaquettes`, and it intertwines the
       real plaquette traces of `U ∘ θ` and `U`;
    4. the Wilson box action is invariant;
    5. the box configuration map `boxReflect` lifts `timeReflectConfig`, preserves the product
       Haar measure and the Boltzmann weight, the partition function is unchanged, and the
       Gibbs expectation of every observable is invariant. -/
def Stmt_BoxTimeReflectionSymmetry : Prop :=
  (∀ (N : ℕ) (U : GaugeConfig N), timeReflectConfig (timeReflectConfig U) = U) ∧
  (∀ (Λ : SymmetricBox) (l : Link),
      reflectLink (reflectLink l) = l ∧ (reflectLink l ∈ Λ.boxLinks ↔ l ∈ Λ.boxLinks)) ∧
  (∀ (N : ℕ) (U : GaugeConfig N) (l : Link),
      timeReflectConfig U l =
        if l.dir = 0 then (U (reflectLink l))⁻¹ else U (reflectLink l)) ∧
  (∀ (Λ : SymmetricBox) (p : Plaquette),
      reflectPlaquette (reflectPlaquette p) = p ∧
      (p ∈ Λ.boxPlaquettes ↔ reflectPlaquette p ∈ Λ.boxPlaquettes)) ∧
  (∀ (N : ℕ) (U : GaugeConfig N) (p : Plaquette),
      (Matrix.trace (plaquetteHolonomy (timeReflectConfig U) p).1).re =
        (Matrix.trace (plaquetteHolonomy U (reflectPlaquette p)).1).re) ∧
  (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ),
      wilsonAction β Λ.boxPlaquettes (timeReflectConfig (extendBoxConfig U)) =
        wilsonAction β Λ.boxPlaquettes (extendBoxConfig U)) ∧
  (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox),
      (∀ U : FiniteBoxConfig N Λ,
        extendBoxConfig (boxReflect Λ U) = timeReflectConfig (extendBoxConfig U)) ∧
      MeasurePreserving (boxReflect (N := N) Λ)
        (Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N)
        (Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) ∧
      (∀ U : FiniteBoxConfig N Λ, boxWilsonWeight β Λ (boxReflect Λ U) = boxWilsonWeight β Λ U) ∧
      ∫ U, boxWilsonWeight β Λ (boxReflect Λ U)
          ∂(Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N) =
        boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ) ∧
  (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (F : GaugeConfig N → ℂ),
      boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ (fun U => F (timeReflectConfig U)) =
        boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ F)

theorem timeReflectConfig_timeReflectConfig {N : ℕ} (U : GaugeConfig N) :
    timeReflectConfig (timeReflectConfig U) = U := by
  funext l
  rw [timeReflectConfig_apply, timeReflectConfig_apply, reflectLink_reflectLink, reflectLink_dir]
  split_ifs <;> simp

theorem box_time_reflection_symmetry : Stmt_BoxTimeReflectionSymmetry :=
  ⟨fun _ U => timeReflectConfig_timeReflectConfig U,
   fun Λ l => ⟨reflectLink_reflectLink l, reflectLink_mem_boxLinks_iff Λ l⟩,
   fun _ U l => timeReflectConfig_apply U l,
   fun Λ p => ⟨reflectPlaquette_reflectPlaquette p, mem_boxPlaquettes_iff_reflect Λ p⟩,
   fun _ U p => re_trace_holonomy_timeReflect U p,
   fun _ β Λ U => wilsonAction_timeReflect β Λ (extendBoxConfig U),
   fun N β Λ => ⟨extendBoxConfig_boxReflect Λ, measurePreserving_boxReflect N Λ,
     boxWilsonWeight_boxReflect β Λ, boxWilsonPartitionFn_boxReflect N β Λ⟩,
   fun N β Λ F => boxWilsonExpectation_timeReflect N β Λ F⟩

/-! ## 9. Reflection positivity, the OS form and the slab transfer operator (YM-OSL02)

Proof strategy for (A): the box links split into strictly-positive links `A`
(`x₀ > 0`, or temporal with `x₀ ≥ 0`), their reflections, and the θ-fixed spatial links at
`x₀ = 0`. With free boundary conditions every box plaquette lies on one side, so
`e^{-S} = c · e^{-S⁺} · (e^{-S⁺} ∘ θ)` with `c` depending only on the θ-fixed links. The map
`mixConfig U V` (take `A`-links from `V`, the rest from `U`) is measure-preserving from
`μ ⊗ μ` to `μ`; with Fubini and the θ-invariance of the Haar measure (YM-OSL01) this gives
`∫ c · conj(Φ ∘ θ) · Φ = ∫ c · |E[Φ | non-A links]|² ≥ 0` for `Φ = e^{-S⁺} F`. -/

open scoped ComplexConjugate

/-- Links of the box with both endpoints at nonnegative time. -/
def posHalfLinks (Λ : SymmetricBox) : Finset Link :=
  Λ.boxLinks.filter fun l => 0 ≤ l.site 0

lemma shiftSite_zero_coord (x : Site) (d : Fin 4) :
    shiftSite x d 0 = x 0 + (if d = 0 then 1 else 0) := by
  simp only [shiftSite, unitStep]
  by_cases h : d = 0 <;> simp [h, eq_comm]

lemma mem_posHalfLinks_iff (Λ : SymmetricBox) (l : Link) :
    l ∈ posHalfLinks Λ ↔
      l ∈ Λ.boxLinks ∧ 0 ≤ l.site 0 ∧ 0 ≤ shiftSite l.site l.dir 0 := by
  unfold posHalfLinks
  rw [Finset.mem_filter, shiftSite_zero_coord]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    split_ifs <;> omega
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩

/-- The box Haar product measure. -/
abbrev boxHaar (N : ℕ) (Λ : SymmetricBox) : Measure (FiniteBoxConfig N Λ) :=
  Measure.pi fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N

/-- Links "strictly on the positive side": positive-half links which are not time-reflection
    fixed (fixed links are exactly the spatial links at time `0`). -/
def IsStrictPos (l : Link) : Prop := 0 < l.site 0 ∨ (l.dir = 0 ∧ 0 ≤ l.site 0)

instance (l : Link) : Decidable (IsStrictPos l) := by
  unfold IsStrictPos; infer_instance

/-- Replace the strictly-positive links of `U` by those of `V`. -/
def mixConfig {N : ℕ} {Λ : SymmetricBox} (U V : FiniteBoxConfig N Λ) : FiniteBoxConfig N Λ :=
  fun l => if IsStrictPos l.1 then V l else U l

lemma continuous_mixConfig (N : ℕ) (Λ : SymmetricBox) :
    Continuous (fun p : FiniteBoxConfig N Λ × FiniteBoxConfig N Λ => mixConfig p.1 p.2) := by
  refine continuous_pi fun l => ?_
  unfold mixConfig
  split_ifs
  · exact (continuous_apply l).comp continuous_snd
  · exact (continuous_apply l).comp continuous_fst

lemma measurePreserving_mixConfig (N : ℕ) (Λ : SymmetricBox) :
    MeasurePreserving (fun p : FiniteBoxConfig N Λ × FiniteBoxConfig N Λ => mixConfig p.1 p.2)
      ((boxHaar N Λ).prod (boxHaar N Λ)) (boxHaar N Λ) := by
  have hmeas := (continuous_mixConfig N Λ).measurable
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : FiniteBoxConfig N Λ × FiniteBoxConfig N Λ => mixConfig p.1 p.2) ⁻¹'
      Set.univ.pi s =
      (Set.univ.pi fun l => if IsStrictPos l.1 then Set.univ else s l) ×ˢ
      (Set.univ.pi fun l => if IsStrictPos l.1 then s l else Set.univ) := by
    ext ⟨U, V⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, mixConfig]
    constructor
    · intro h
      refine ⟨fun l => ?_, fun l => ?_⟩
      · have := h l; split_ifs at this ⊢ <;> simp_all
      · have := h l; split_ifs at this ⊢ <;> simp_all
    · rintro ⟨h1, h2⟩ l
      have a := h1 l
      have b := h2 l
      split_ifs at a b ⊢ <;> simp_all
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs <;> simp

/-! ### Plaquette classes -/

/-- Spatial plaquettes in the reflection plane `x₀ = 0` (θ-fixed). -/
def IsPlanePlaq (p : Plaquette) : Prop := p.dir1 ≠ 0 ∧ p.site 0 = 0

/-- Plaquettes strictly on the positive side. -/
def IsPosPlaq (p : Plaquette) : Prop := 0 < p.site 0 ∨ (p.dir1 = 0 ∧ 0 ≤ p.site 0)

instance (p : Plaquette) : Decidable (IsPlanePlaq p) := by unfold IsPlanePlaq; infer_instance
instance (p : Plaquette) : Decidable (IsPosPlaq p) := by unfold IsPosPlaq; infer_instance

def planePlaquettes (Λ : SymmetricBox) : Finset Plaquette :=
  Λ.boxPlaquettes.filter IsPlanePlaq

def posPlaquettes (Λ : SymmetricBox) : Finset Plaquette :=
  Λ.boxPlaquettes.filter IsPosPlaq

lemma reflectPlaquette_site_zero (p : Plaquette) :
    (reflectPlaquette p).site 0 =
      if p.dir1 = 0 ∨ p.dir2 = 0 then -(p.site 0 + 1) else -(p.site 0) := by
  unfold reflectPlaquette
  split_ifs <;> simp [timeReflectSite, shiftSite, unitStep]

lemma reflectPlaquette_dir1 (p : Plaquette) : (reflectPlaquette p).dir1 = p.dir1 := by
  unfold reflectPlaquette; split_ifs <;> rfl

lemma reflectPlaquette_dir2 (p : Plaquette) : (reflectPlaquette p).dir2 = p.dir2 := by
  unfold reflectPlaquette; split_ifs <;> rfl

lemma dir2_ne_zero_of_mem (Λ : SymmetricBox) {p : Plaquette} (hp : p ∈ Λ.boxPlaquettes) :
    p.dir2 ≠ 0 := by
  have hlt := ((mem_boxPlaquettes_iff Λ p).mp hp).1
  intro h
  rw [h] at hlt
  exact absurd hlt (Fin.not_lt_zero _)

lemma sum_boxPlaquettes_split (Λ : SymmetricBox) (f : Plaquette → ℝ) :
    ∑ p ∈ Λ.boxPlaquettes, f p =
      ∑ p ∈ planePlaquettes Λ, f p + ∑ p ∈ posPlaquettes Λ, f p +
        ∑ p ∈ posPlaquettes Λ, f (reflectPlaquette p) := by
  rw [← Finset.sum_filter_add_sum_filter_not Λ.boxPlaquettes IsPlanePlaq,
    ← Finset.sum_filter_add_sum_filter_not (Λ.boxPlaquettes.filter fun p => ¬IsPlanePlaq p)
      IsPosPlaq, Finset.filter_filter, Finset.filter_filter, add_assoc]
  congr 1
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    unfold posPlaquettes
    refine Finset.filter_congr fun p _ => ?_
    unfold IsPlanePlaq IsPosPlaq
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; omega
  · refine Finset.sum_nbij' reflectPlaquette reflectPlaquette ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hbox, hnp, hnq⟩ := hp
      rw [posPlaquettes, Finset.mem_filter]
      refine ⟨reflectPlaquette_mem_of_mem Λ hbox, ?_⟩
      have h2 := dir2_ne_zero_of_mem Λ hbox
      unfold IsPosPlaq
      unfold IsPlanePlaq at hnp
      unfold IsPosPlaq at hnq
      rw [reflectPlaquette_site_zero, reflectPlaquette_dir1]
      split_ifs <;> omega
    · intro p hp
      rw [posPlaquettes, Finset.mem_filter] at hp
      obtain ⟨hbox, hq⟩ := hp
      rw [Finset.mem_filter]
      have h2 := dir2_ne_zero_of_mem Λ hbox
      unfold IsPosPlaq at hq ⊢
      unfold IsPlanePlaq
      refine ⟨reflectPlaquette_mem_of_mem Λ hbox, ?_, ?_⟩ <;>
      · rw [reflectPlaquette_site_zero, reflectPlaquette_dir1]
        split_ifs <;> omega
    · intro p _; exact reflectPlaquette_reflectPlaquette p
    · intro p _; exact reflectPlaquette_reflectPlaquette p
    · intro p _; rw [reflectPlaquette_reflectPlaquette]

/-- The plane (θ-fixed) part of the Wilson action. -/
def planeWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) : ℝ :=
  Real.exp (-wilsonAction β (planePlaquettes Λ) (extendBoxConfig U))

/-- The strictly-positive half of the Wilson action. -/
def posWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) : ℝ :=
  Real.exp (-wilsonAction β (posPlaquettes Λ) (extendBoxConfig U))

lemma boxWilsonWeight_factor {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (U : FiniteBoxConfig N Λ) :
    boxWilsonWeight β Λ U =
      planeWeight β Λ U * posWeight β Λ U * posWeight β Λ (boxReflect Λ U) := by
  unfold boxWilsonWeight planeWeight posWeight wilsonAction
  rw [← Real.exp_add, ← Real.exp_add, sum_boxPlaquettes_split, extendBoxConfig_boxReflect]
  congr 1
  simp only [wilsonPlaquetteDensity_timeReflect]
  ring

/-! ### Locality -/

lemma extendBoxConfig_congr {N : ℕ} {Λ : SymmetricBox} {S : Link → Prop}
    {U U' : FiniteBoxConfig N Λ} (h : ∀ l : Λ.boxLinks, S l.1 → U l = U' l) {l : Link}
    (hl : S l) : extendBoxConfig U l = extendBoxConfig U' l := by
  unfold extendBoxConfig
  split_ifs with hb
  · exact h ⟨l, hb⟩ hl
  · rfl

lemma wilsonPlaquetteDensity_congr {N : ℕ} {Λ : SymmetricBox} {S : Link → Prop}
    {U U' : FiniteBoxConfig N Λ} (h : ∀ l : Λ.boxLinks, S l.1 → U l = U' l) (p : Plaquette)
    (h1 : S ⟨p.site, p.dir1⟩) (h2 : S ⟨shiftSite p.site p.dir1, p.dir2⟩)
    (h3 : S ⟨shiftSite p.site p.dir2, p.dir1⟩) (h4 : S ⟨p.site, p.dir2⟩) :
    wilsonPlaquetteDensity (extendBoxConfig U) p = wilsonPlaquetteDensity (extendBoxConfig U') p := by
  unfold wilsonPlaquetteDensity plaquetteHolonomy
  rw [extendBoxConfig_congr h h1, extendBoxConfig_congr h h2, extendBoxConfig_congr h h3,
    extendBoxConfig_congr h h4]

lemma shiftSite_zero_ge (x : Site) (d : Fin 4) : x 0 ≤ shiftSite x d 0 := by
  rw [shiftSite_zero_coord]; split_ifs <;> omega

lemma shiftSite_zero_of_ne {d : Fin 4} (hd : d ≠ 0) (x : Site) : shiftSite x d 0 = x 0 := by
  rw [shiftSite_zero_coord, if_neg hd, add_zero]

lemma posDensity_congr {N : ℕ} {Λ : SymmetricBox} {U U' : FiniteBoxConfig N Λ}
    (h : ∀ l : Λ.boxLinks, 0 ≤ l.1.site 0 → U l = U' l) (p : Plaquette)
    (hp : p ∈ posPlaquettes Λ) :
    wilsonPlaquetteDensity (extendBoxConfig U) p = wilsonPlaquetteDensity (extendBoxConfig U') p := by
  have hq : 0 ≤ p.site 0 := by
    have := (Finset.mem_filter.mp hp).2
    unfold IsPosPlaq at this; omega
  refine wilsonPlaquetteDensity_congr (S := fun l => 0 ≤ l.site 0) h p hq ?_ ?_ hq
  · exact hq.trans (shiftSite_zero_ge _ _)
  · exact hq.trans (shiftSite_zero_ge _ _)

lemma posWeight_congr {N : ℕ} (β : ℝ) {Λ : SymmetricBox} {U U' : FiniteBoxConfig N Λ}
    (h : ∀ l : Λ.boxLinks, 0 ≤ l.1.site 0 → U l = U' l) :
    posWeight β Λ U = posWeight β Λ U' := by
  unfold posWeight wilsonAction
  rw [Finset.sum_congr rfl fun p hp => posDensity_congr h p hp]

lemma planeDensity_congr {N : ℕ} {Λ : SymmetricBox} {U U' : FiniteBoxConfig N Λ}
    (h : ∀ l : Λ.boxLinks, (l.1.dir ≠ 0 ∧ l.1.site 0 = 0) → U l = U' l) (p : Plaquette)
    (hp : p ∈ planePlaquettes Λ) :
    wilsonPlaquetteDensity (extendBoxConfig U) p = wilsonPlaquetteDensity (extendBoxConfig U') p := by
  obtain ⟨hbox, hd1, hs⟩ := Finset.mem_filter.mp hp
  have hd2 := dir2_ne_zero_of_mem Λ hbox
  refine wilsonPlaquetteDensity_congr (S := fun l => l.dir ≠ 0 ∧ l.site 0 = 0) h p
    ⟨hd1, hs⟩ ⟨hd2, ?_⟩ ⟨hd1, ?_⟩ ⟨hd2, hs⟩
  · show shiftSite p.site p.dir1 0 = 0
    rw [shiftSite_zero_of_ne hd1, hs]
  · show shiftSite p.site p.dir2 0 = 0
    rw [shiftSite_zero_of_ne hd2, hs]

lemma planeWeight_congr {N : ℕ} (β : ℝ) {Λ : SymmetricBox} {U U' : FiniteBoxConfig N Λ}
    (h : ∀ l : Λ.boxLinks, (l.1.dir ≠ 0 ∧ l.1.site 0 = 0) → U l = U' l) :
    planeWeight β Λ U = planeWeight β Λ U' := by
  unfold planeWeight wilsonAction
  rw [Finset.sum_congr rfl fun p hp => planeDensity_congr h p hp]

/-- Restriction of a box configuration to the positive-half links. -/
def posRestrict {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ) :
    (l : posHalfLinks Λ) → SUN N :=
  fun l => U ⟨l.1, (Finset.mem_filter.mp l.2).1⟩

lemma posRestrict_congr {N : ℕ} {Λ : SymmetricBox} {U U' : FiniteBoxConfig N Λ}
    (h : ∀ l : Λ.boxLinks, 0 ≤ l.1.site 0 → U l = U' l) : posRestrict U = posRestrict U' := by
  funext l
  exact h _ (Finset.mem_filter.mp l.2).2

lemma extendBoxConfig_posHalf {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ) :
    (fun l : posHalfLinks Λ => extendBoxConfig U l.1) = posRestrict U := by
  funext l
  unfold extendBoxConfig posRestrict
  rw [dif_pos (Finset.mem_filter.mp l.2).1]

lemma timeReflect_posHalf {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ) :
    (fun l : posHalfLinks Λ => timeReflectConfig (extendBoxConfig U) l.1) =
      posRestrict (boxReflect Λ U) := by
  rw [← extendBoxConfig_boxReflect, extendBoxConfig_posHalf]

lemma reflectLink_site_zero (l : Link) :
    (reflectLink l).site 0 = if l.dir = 0 then -(l.site 0 + 1) else -(l.site 0) := by
  unfold reflectLink
  split_ifs <;> simp [timeReflectSite, shiftSite, unitStep]

lemma boxReflect_apply_of_plane {N : ℕ} {Λ : SymmetricBox} (U : FiniteBoxConfig N Λ)
    {l : Λ.boxLinks} (hd : l.1.dir ≠ 0) (hs : l.1.site 0 = 0) : boxReflect Λ U l = U l := by
  have hfix : boxLinkReflect Λ l = l := by
    apply Subtype.ext
    show reflectLink l.1 = l.1
    unfold reflectLink
    rw [if_neg hd]
    have : timeReflectSite l.1.site = l.1.site := by
      funext μ
      unfold timeReflectSite
      split_ifs with hμ
      · subst hμ; rw [hs]; rfl
      · rfl
    rw [this]
  unfold boxReflect
  rw [if_neg hd, hfix]

lemma mixConfig_of_not {N : ℕ} {Λ : SymmetricBox} (U V : FiniteBoxConfig N Λ) {l : Λ.boxLinks}
    (h : ¬IsStrictPos l.1) : mixConfig U V l = U l := by
  unfold mixConfig; rw [if_neg h]

lemma mixConfig_of_pos {N : ℕ} {Λ : SymmetricBox} (U V : FiniteBoxConfig N Λ) {l : Λ.boxLinks}
    (h : IsStrictPos l.1) : mixConfig U V l = V l := by
  unfold mixConfig; rw [if_pos h]

lemma mixConfig_mixConfig {N : ℕ} {Λ : SymmetricBox} (U V' V : FiniteBoxConfig N Λ) :
    mixConfig (mixConfig U V') V = mixConfig U V := by
  funext l
  unfold mixConfig
  split_ifs <;> rfl

lemma boxReflect_mixConfig_of_nonneg {N : ℕ} {Λ : SymmetricBox} (U V : FiniteBoxConfig N Λ)
    {l : Λ.boxLinks} (hl : 0 ≤ l.1.site 0) :
    boxReflect Λ (mixConfig U V) l = boxReflect Λ U l := by
  have hns : ¬IsStrictPos (boxLinkReflect Λ l).1 := by
    show ¬IsStrictPos (reflectLink l.1)
    unfold IsStrictPos
    rw [reflectLink_site_zero, reflectLink_dir]
    split_ifs <;> omega
  unfold boxReflect
  rw [mixConfig_of_not U V hns]

/-! ### The OS functional on the positive half -/

/-- `Φ(U) = e^{-S⁺(U)} F(U|Λ⁺)`. -/
def halfAmp {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (F : C((l : posHalfLinks Λ) → SUN N, ℂ))
    (U : FiniteBoxConfig N Λ) : ℂ :=
  (posWeight β Λ U : ℂ) * F (posRestrict U)

/-- Conditional expectation of `Φ` given the non-strictly-positive links. -/
def halfAmpCond {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (F : C((l : posHalfLinks Λ) → SUN N, ℂ))
    (U : FiniteBoxConfig N Λ) : ℂ :=
  ∫ V, halfAmp β Λ F (mixConfig U V) ∂(boxHaar N Λ)

lemma halfAmp_congr {N : ℕ} (β : ℝ) {Λ : SymmetricBox} (F : C((l : posHalfLinks Λ) → SUN N, ℂ))
    {U U' : FiniteBoxConfig N Λ} (h : ∀ l : Λ.boxLinks, 0 ≤ l.1.site 0 → U l = U' l) :
    halfAmp β Λ F U = halfAmp β Λ F U' := by
  unfold halfAmp
  rw [posWeight_congr β h, posRestrict_congr h]

lemma continuous_extendBoxConfig_apply {N : ℕ} {Λ : SymmetricBox} (l : Link) :
    Continuous (fun U : FiniteBoxConfig N Λ => extendBoxConfig U l) :=
  SUNHaar.continuous_extendFiniteGaugeConfig_apply (Λ := Λ.boxLinks) l

lemma continuous_posWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    Continuous (posWeight (N := N) β Λ) :=
  Real.continuous_exp.comp
    (SUNHaar.continuous_wilsonAction_finite (Λ := Λ.boxLinks) β (posPlaquettes Λ)).neg

lemma continuous_planeWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    Continuous (planeWeight (N := N) β Λ) :=
  Real.continuous_exp.comp
    (SUNHaar.continuous_wilsonAction_finite (Λ := Λ.boxLinks) β (planePlaquettes Λ)).neg

lemma continuous_boxWilsonWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    Continuous (boxWilsonWeight (N := N) β Λ) :=
  Real.continuous_exp.comp
    (SUNHaar.continuous_wilsonAction_finite (Λ := Λ.boxLinks) β Λ.boxPlaquettes).neg

lemma continuous_posRestrict (N : ℕ) (Λ : SymmetricBox) :
    Continuous (posRestrict (N := N) (Λ := Λ)) :=
  continuous_pi fun _ => continuous_apply _

lemma continuous_boxReflect (N : ℕ) (Λ : SymmetricBox) :
    Continuous (boxReflect (N := N) Λ) := by
  refine continuous_pi fun l => ?_
  unfold boxReflect
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

lemma continuous_halfAmp {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : C((l : posHalfLinks Λ) → SUN N, ℂ)) : Continuous (halfAmp β Λ F) :=
  (Complex.continuous_ofReal.comp (continuous_posWeight β Λ)).mul
    (F.continuous.comp (continuous_posRestrict N Λ))

lemma continuous_halfAmpCond {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : C((l : posHalfLinks Λ) → SUN N, ℂ)) : Continuous (halfAmpCond β Λ F) := by
  have h := continuous_parametric_integral_of_continuous (μ := boxHaar N Λ)
    (f := fun U V => halfAmp β Λ F (mixConfig U V))
    ((continuous_halfAmp β Λ F).comp (continuous_mixConfig N Λ)) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

lemma integral_mixConfig {N : ℕ} {Λ : SymmetricBox} (g : FiniteBoxConfig N Λ → ℂ)
    (hg : Continuous g) :
    ∫ U, g U ∂(boxHaar N Λ) = ∫ U, ∫ V, g (mixConfig U V) ∂(boxHaar N Λ) ∂(boxHaar N Λ) := by
  have hmp := measurePreserving_mixConfig N Λ
  have h1 : ∫ p, g (mixConfig p.1 p.2) ∂((boxHaar N Λ).prod (boxHaar N Λ)) =
      ∫ U, g U ∂(Measure.map (fun p : FiniteBoxConfig N Λ × FiniteBoxConfig N Λ =>
        mixConfig p.1 p.2) ((boxHaar N Λ).prod (boxHaar N Λ))) :=
    (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm
  rw [hmp.map_eq] at h1
  rw [← h1]
  exact integral_prod _ (OSCompletion.continuous_integrable_of_compact _
    (hg.comp (continuous_mixConfig N Λ)))

/-- **Core reflection-positivity identity**:
    `∫ w · conj(F(θU)|⁺) · F(U|⁺) = ∫ c · |E[Φ | non-strictly-positive links]|²`. -/
theorem integral_rp_identity {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : C((l : posHalfLinks Λ) → SUN N, ℂ)) :
    ∫ U, (boxWilsonWeight β Λ U : ℂ) *
        (star (F (posRestrict (boxReflect Λ U))) * F (posRestrict U)) ∂(boxHaar N Λ) =
      ((∫ U, planeWeight β Λ U * ‖halfAmpCond β Λ F U‖ ^ 2 ∂(boxHaar N Λ) : ℝ) : ℂ) := by
  set Φ := halfAmp β Λ F
  set G := halfAmpCond β Λ F
  set c : FiniteBoxConfig N Λ → ℂ := fun U => (planeWeight β Λ U : ℂ)
  set θ := boxReflect (N := N) Λ
  have hΦ := continuous_halfAmp β Λ F
  have hG := continuous_halfAmpCond β Λ F
  have hc : Continuous c := Complex.continuous_ofReal.comp (continuous_planeWeight β Λ)
  have hθ := continuous_boxReflect N Λ
  have hcmix : ∀ U V, c (mixConfig U V) = c U := fun U V => by
    simp only [c]
    rw [planeWeight_congr β fun l hl => mixConfig_of_not U V (by unfold IsStrictPos; omega)]
  have hΦθmix : ∀ U V, Φ (θ (mixConfig U V)) = Φ (θ U) := fun U V =>
    halfAmp_congr β F fun l hl => boxReflect_mixConfig_of_nonneg U V hl
  have hcθ : ∀ U, c (θ U) = c U := fun U => by
    simp only [c]
    rw [planeWeight_congr β fun l hl => boxReflect_apply_of_plane U hl.1 hl.2]
  have hGθ : ∀ U, G (θ U) = G U := fun U => by
    simp only [G, halfAmpCond]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    refine halfAmp_congr β F fun l hl => ?_
    by_cases hp : IsStrictPos l.1
    · rw [mixConfig_of_pos _ _ hp, mixConfig_of_pos _ _ hp]
    · rw [mixConfig_of_not _ _ hp, mixConfig_of_not _ _ hp]
      unfold IsStrictPos at hp
      exact boxReflect_apply_of_plane U (by omega) (by omega)
  have hGmix : ∀ U V, G (mixConfig U V) = G U := fun U V => by
    simp only [G, halfAmpCond, mixConfig_mixConfig]
  have h0 : (fun U => (boxWilsonWeight β Λ U : ℂ) *
      (star (F (posRestrict (boxReflect Λ U))) * F (posRestrict U))) =
      fun U => c U * (star (Φ (θ U)) * Φ U) := by
    funext U
    simp only [c, Φ, θ, halfAmp, boxWilsonWeight_factor, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [h0]
  calc ∫ U, c U * (star (Φ (θ U)) * Φ U) ∂(boxHaar N Λ)
      = ∫ U, ∫ V, c (mixConfig U V) * (star (Φ (θ (mixConfig U V))) * Φ (mixConfig U V))
          ∂(boxHaar N Λ) ∂(boxHaar N Λ) :=
        integral_mixConfig _ (hc.mul ((hΦ.comp hθ).star.mul hΦ))
    _ = ∫ U, c U * (star (Φ (θ U)) * G U) ∂(boxHaar N Λ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        simp only [hcmix, hΦθmix]
        rw [integral_const_mul, integral_const_mul]
        rfl
    _ = ∫ U, c (θ U) * (star (Φ (θ (θ U))) * G (θ U)) ∂(boxHaar N Λ) :=
        (integral_comp_boxReflect Λ (fun U => c U * (star (Φ (θ U)) * G U))).symm
    _ = ∫ U, c U * (star (Φ U) * G U) ∂(boxHaar N Λ) := by
        simp only [hcθ, hGθ, θ, boxReflect_boxReflect]
    _ = ∫ U, ∫ V, c (mixConfig U V) * (star (Φ (mixConfig U V)) * G (mixConfig U V))
          ∂(boxHaar N Λ) ∂(boxHaar N Λ) :=
        integral_mixConfig _ (hc.mul (hΦ.star.mul hG))
    _ = ∫ U, c U * (star (G U) * G U) ∂(boxHaar N Λ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        simp only [hcmix, hGmix]
        rw [integral_const_mul, integral_mul_const,
          LatticeRP.integral_star_complex (boxHaar N Λ) (fun V => Φ (mixConfig U V))]
        rfl
    _ = ∫ U, ((planeWeight β Λ U * ‖G U‖ ^ 2 : ℝ) : ℂ) ∂(boxHaar N Λ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        simp only [c, Complex.star_def, Complex.conj_mul', Complex.ofReal_mul,
          Complex.ofReal_pow]
    _ = _ := integral_ofReal

/-! ### Reflection positivity of the Gibbs expectation -/

lemma boxWilsonPartitionFn_pos (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    0 < boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ :=
  SUNHaar.wilsonPartitionFunction_pos (N := N) (Λ := Λ.boxLinks) β Λ.boxPlaquettes

lemma osPair_eq {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (F G : C((l : posHalfLinks Λ) → SUN N, ℂ)) :
    boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun U => star (F (fun l => timeReflectConfig U l.1)) * G (fun l => U l.1)) =
      ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ))⁻¹ *
        ∫ U, (boxWilsonWeight β Λ U : ℂ) *
          (star (F (posRestrict (boxReflect Λ U))) * G (posRestrict U)) ∂(boxHaar N Λ) := by
  unfold boxWilsonExpectation
  have h : ∀ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U : ℂ) *
      (star (F (fun l => timeReflectConfig (extendBoxConfig U) l.1)) *
        G (fun l => extendBoxConfig U l.1)) = (boxWilsonWeight β Λ U : ℂ) *
          (star (F (posRestrict (boxReflect Λ U))) * G (posRestrict U)) := fun U => by
    rw [timeReflect_posHalf, extendBoxConfig_posHalf]
  simp only [h]

lemma continuous_osIntegrand {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F G : C((l : posHalfLinks Λ) → SUN N, ℂ)) :
    Continuous (fun U : FiniteBoxConfig N Λ => (boxWilsonWeight β Λ U : ℂ) *
      (star (F (posRestrict (boxReflect Λ U))) * G (posRestrict U))) :=
  (Complex.continuous_ofReal.comp (continuous_boxWilsonWeight β Λ)).mul
    ((F.continuous.comp ((continuous_posRestrict N Λ).comp (continuous_boxReflect N Λ))).star.mul
      (G.continuous.comp (continuous_posRestrict N Λ)))

theorem boxWilson_reflection_positive {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : C((l : posHalfLinks Λ) → SUN N, ℂ)) :
    0 ≤ (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun U => star (F (fun l => timeReflectConfig U l.1)) * F (fun l => U l.1))).re ∧
    (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun U => star (F (fun l => timeReflectConfig U l.1)) * F (fun l => U l.1))).im = 0 := by
  rw [osPair_eq, integral_rp_identity]
  have hZ := boxWilsonPartitionFn_pos N β Λ
  have hI : 0 ≤ ∫ U, planeWeight β Λ U * ‖halfAmpCond β Λ F U‖ ^ 2 ∂(boxHaar N Λ) :=
    integral_nonneg fun U => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (inv_nonneg.mpr hZ.le) hI, rfl⟩

/-- The Osterwalder–Schrader form of the finite-box Wilson Gibbs measure on observables of the
    positive-half links. -/
def boxWilsonOSForm (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    OSCompletion.ContinuousOSForm ((l : posHalfLinks Λ) → SUN N) where
  B F G := boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
    (fun U => star (F (fun l => timeReflectConfig U l.1)) * G (fun l => U l.1))
  add_left F G H := by
    simp only [osPair_eq]
    rw [← mul_add, ← integral_add
      (OSCompletion.continuous_integrable_of_compact _ (continuous_osIntegrand β Λ F H))
      (OSCompletion.continuous_integrable_of_compact _ (continuous_osIntegrand β Λ G H))]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [ContinuousMap.add_apply, star_add]
    ring
  smul_left a F G := by
    simp only [osPair_eq]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul, star_mul']
    ring
  smul_right a F G := by
    simp only [osPair_eq]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring
  conj_symm F G := by
    simp only [osPair_eq]
    rw [star_mul', ← LatticeRP.integral_star_complex]
    have hZ : star ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ))⁻¹ =
        ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ))⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [hZ]
    congr 1
    have h := integral_comp_boxReflect (N := N) Λ (fun U => (boxWilsonWeight β Λ U : ℂ) *
      (star (G (posRestrict (boxReflect Λ U))) * F (posRestrict U)))
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [boxWilsonWeight_boxReflect, boxReflect_boxReflect, star_mul', Complex.star_def,
      Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  os_pos F := boxWilson_reflection_positive β Λ F

lemma boxWilsonOSForm_B (N : ℕ) (β : ℝ) (Λ : SymmetricBox)
    (F G : C((l : posHalfLinks Λ) → SUN N, ℂ)) :
    (boxWilsonOSForm N β Λ).B F G = boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
      (fun U => star (F (fun l => timeReflectConfig U l.1)) * G (fun l => U l.1)) := rfl

lemma boxWilsonOSForm_one_one (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    (boxWilsonOSForm N β Λ).B 1 1 = 1 := by
  rw [boxWilsonOSForm_B, osPair_eq]
  have hint : ∫ U, (boxWilsonWeight β Λ U : ℂ) *
      (star ((1 : C((l : posHalfLinks Λ) → SUN N, ℂ)) (posRestrict (boxReflect Λ U))) *
        (1 : C((l : posHalfLinks Λ) → SUN N, ℂ)) (posRestrict U)) ∂(boxHaar N Λ) =
      ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℝ) : ℂ) := by
    simp only [ContinuousMap.one_apply, star_one, mul_one]
    exact integral_ofReal
  rw [hint]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (boxWilsonPartitionFn_pos N β Λ).ne')

theorem boxWilsonOSHilbert_nontrivial (N : ℕ) (β : ℝ) (Λ : SymmetricBox) :
    Nontrivial (OSCompletion.OSHilbert (boxWilsonOSForm N β Λ)) := by
  have hne : OSCompletion.osEmbed (boxWilsonOSForm N β Λ) 1 ≠ 0 := by
    intro h0
    have := (OSCompletion.osEmbed_eq_zero_iff _ 1).mp h0
    rw [boxWilsonOSForm_one_one] at this
    norm_num at this
  exact ⟨⟨_, 0, hne⟩⟩

/-! ### The temporal-gauge single-slab transfer kernel -/

/-- Spatial links of the time-`0` slice of the box. -/
def sliceLinks (Λ : SymmetricBox) : Finset Link :=
  Λ.boxLinks.filter fun l => l.dir ≠ 0 ∧ l.site 0 = 0

/-- Configurations of one time slice. -/
abbrev SliceConfig (N : ℕ) (Λ : SymmetricBox) := (l : sliceLinks Λ) → SUN N

/-- Product Haar measure on the slice. -/
abbrev sliceHaar (N : ℕ) (Λ : SymmetricBox) : Measure (SliceConfig N Λ) :=
  Measure.pi fun _ : sliceLinks Λ => SUNHaar.sunHaarMeasure N

/-- Extend a slice configuration by `1`. -/
def sliceExtend {N : ℕ} {Λ : SymmetricBox} (V : SliceConfig N Λ) : GaugeConfig N :=
  fun l => if h : l ∈ sliceLinks Λ then V ⟨l, h⟩ else 1

/-- Project a link to the time-`0` slice. -/
def lowerLink (l : Link) : Link := ⟨fun μ => if μ = 0 then 0 else l.site μ, l.dir⟩

/-- Temporal-gauge slab configuration: temporal links `1`, spatial links at time `0` from `V`,
    spatial links at time `1` from `W` (projected to time `0`), everything else `1`. -/
def slabConfig {N : ℕ} {Λ : SymmetricBox} (V W : SliceConfig N Λ) : GaugeConfig N :=
  fun l =>
    if l.dir = 0 then 1
    else if l.site 0 = 0 then sliceExtend V l
    else if l.site 0 = 1 then sliceExtend W (lowerLink l)
    else 1

/-- Temporal plaquettes of the box between times `0` and `1`. -/
def slabPlaquettes (Λ : SymmetricBox) : Finset Plaquette :=
  Λ.boxPlaquettes.filter fun p => p.dir1 = 0 ∧ p.site 0 = 0

/-- The symmetric single-slab Wilson transfer kernel
    `K(V, W) = e^{-S_sp(V)/2} e^{-S_slab(V, W)} e^{-S_sp(W)/2}`. -/
def transferKernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (V W : SliceConfig N Λ) : ℝ :=
  Real.exp (-wilsonAction (β / 2) (planePlaquettes Λ) (sliceExtend V)) *
  Real.exp (-wilsonAction β (slabPlaquettes Λ) (slabConfig V W)) *
  Real.exp (-wilsonAction (β / 2) (planePlaquettes Λ) (sliceExtend W))

/-- The slab link variable attached to a temporal plaquette `p = (x, 0, i)`: `V_{x,i}`. -/
def slabLinkVar {N : ℕ} {Λ : SymmetricBox} (p : Plaquette) (V : SliceConfig N Λ) : SUN N :=
  sliceExtend V ⟨p.site, p.dir2⟩

lemma slabConfig_eq {N : ℕ} {Λ : SymmetricBox} (V W : SliceConfig N Λ) (l : Link) :
    slabConfig V W l =
      if l.dir = 0 then 1
      else if l.site 0 = 0 then sliceExtend V l
      else if l.site 0 = 1 then sliceExtend W (lowerLink l)
      else 1 := rfl

lemma slab_density_eq {N : ℕ} {Λ : SymmetricBox} (V W : SliceConfig N Λ) {p : Plaquette}
    (hp : p ∈ slabPlaquettes Λ) :
    wilsonPlaquetteDensity (slabConfig V W) p =
      1 - ((1 : ℝ) / (N : ℝ)) *
        (Matrix.trace (((slabLinkVar p V)⁻¹).1 * (slabLinkVar p W).1)).re := by
  obtain ⟨hbox, hd1, hs⟩ := Finset.mem_filter.mp hp
  have hd2 := dir2_ne_zero_of_mem Λ hbox
  have e1 : slabConfig V W ⟨p.site, p.dir1⟩ = 1 := by
    rw [slabConfig_eq, if_pos hd1]
  have e3 : slabConfig V W ⟨shiftSite p.site p.dir2, p.dir1⟩ = 1 := by
    rw [slabConfig_eq, if_pos hd1]
  have e4 : slabConfig V W ⟨p.site, p.dir2⟩ = slabLinkVar p V := by
    rw [slabConfig_eq, if_neg hd2]
    simp only [hs, ite_true]
    rfl
  have hlow : lowerLink ⟨shiftSite p.site p.dir1, p.dir2⟩ = ⟨p.site, p.dir2⟩ := by
    unfold lowerLink
    congr 1
    funext μ
    split_ifs with hμ
    · subst hμ; exact hs.symm
    · simp [shiftSite, unitStep, hd1, hμ]
  have e2 : slabConfig V W ⟨shiftSite p.site p.dir1, p.dir2⟩ = slabLinkVar p W := by
    have ht : shiftSite p.site p.dir1 0 = 1 := by
      rw [shiftSite_zero_coord, if_pos hd1, hs]; rfl
    rw [slabConfig_eq, if_neg hd2]
    simp only [ht, one_ne_zero, ite_false, ite_true]
    rw [hlow]
    rfl
  unfold wilsonPlaquetteDensity plaquetteHolonomy
  rw [e1, e2, e3, e4, one_mul, inv_one, mul_one]
  have : (slabLinkVar p W * (slabLinkVar p V)⁻¹).1 =
      (slabLinkVar p W).1 * ((slabLinkVar p V)⁻¹).1 := rfl
  rw [this, Matrix.trace_mul_comm]

lemma wilsonPlaquetteDensity_nonneg {N : ℕ} (hN : 1 ≤ N) (U : GaugeConfig N) (p : Plaquette) :
    0 ≤ wilsonPlaquetteDensity U p := by
  unfold wilsonPlaquetteDensity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h := OSCompletion.abs_re_trace_le_of_mem_sun (plaquetteHolonomy U p)
  have h2 : ((1 : ℝ) / N) * (Matrix.trace (plaquetteHolonomy U p).1).re ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hNpos]
    exact (le_abs_self _).trans h
  linarith

lemma wilsonAction_nonneg {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (P : Finset Plaquette)
    (U : GaugeConfig N) : 0 ≤ wilsonAction β P U :=
  mul_nonneg hβ (Finset.sum_nonneg fun p _ => wilsonPlaquetteDensity_nonneg hN U p)

lemma transferKernel_pos {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (V W : SliceConfig N Λ) :
    0 < transferKernel β Λ V W := by
  unfold transferKernel
  positivity

lemma transferKernel_le_one {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox)
    (V W : SliceConfig N Λ) : transferKernel β Λ V W ≤ 1 := by
  unfold transferKernel
  have hβ2 : 0 ≤ β / 2 := by linarith
  have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (wilsonAction_nonneg hN hβ2
    (planePlaquettes Λ) (sliceExtend V)))
  have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (wilsonAction_nonneg hN hβ
    (slabPlaquettes Λ) (slabConfig V W)))
  have h3 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (wilsonAction_nonneg hN hβ2
    (planePlaquettes Λ) (sliceExtend W)))
  exact mul_le_one₀ (mul_le_one₀ h1 (Real.exp_pos _).le h2) (Real.exp_pos _).le h3

/-- Half spatial weight including the constant `e^{-β |slab| / 2}`. -/
def sliceHalfWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (V : SliceConfig N Λ) : ℝ :=
  Real.exp (-(β * ((slabPlaquettes Λ).card : ℝ)) / 2) *
    Real.exp (-wilsonAction (β / 2) (planePlaquettes Λ) (sliceExtend V))

lemma transferKernel_eq {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (V W : SliceConfig N Λ) :
    transferKernel β Λ V W =
      sliceHalfWeight β Λ V * sliceHalfWeight β Λ W *
        Real.exp ((β / (N : ℝ)) * ∑ p ∈ slabPlaquettes Λ,
          (Matrix.trace (((slabLinkVar p V)⁻¹).1 * (slabLinkVar p W).1)).re) := by
  unfold transferKernel sliceHalfWeight
  have hslab : wilsonAction β (slabPlaquettes Λ) (slabConfig V W) =
      β * ((slabPlaquettes Λ).card : ℝ) - (β / (N : ℝ)) * ∑ p ∈ slabPlaquettes Λ,
          (Matrix.trace (((slabLinkVar p V)⁻¹).1 * (slabLinkVar p W).1)).re := by
    unfold wilsonAction
    rw [Finset.sum_congr rfl fun p hp => slab_density_eq V W hp, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  rw [hslab]
  simp only [← Real.exp_add]
  congr 1
  ring

lemma transferKernel_symm {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (V W : SliceConfig N Λ) :
    transferKernel β Λ V W = transferKernel β Λ W V := by
  rw [transferKernel_eq, transferKernel_eq, mul_comm (sliceHalfWeight β Λ V),
    Finset.sum_congr rfl fun p _ =>
      OSCompletion.re_trace_inv_mul_symm (slabLinkVar p V) (slabLinkVar p W)]

lemma continuous_slabLinkVar {N : ℕ} {Λ : SymmetricBox} (p : Plaquette) :
    Continuous (slabLinkVar (N := N) (Λ := Λ) p) :=
  SUNHaar.continuous_extendFiniteGaugeConfig_apply (Λ := sliceLinks Λ) _

lemma continuous_sliceHalfWeight {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    Continuous (sliceHalfWeight (N := N) β Λ) :=
  continuous_const.mul (Real.continuous_exp.comp
    (SUNHaar.continuous_wilsonAction_finite (Λ := sliceLinks Λ) (β / 2) (planePlaquettes Λ)).neg)

lemma continuous_transferKernel {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    Continuous (fun q : SliceConfig N Λ × SliceConfig N Λ => transferKernel β Λ q.1 q.2) := by
  simp only [transferKernel_eq]
  exact (((continuous_sliceHalfWeight β Λ).comp continuous_fst).mul
    ((continuous_sliceHalfWeight β Λ).comp continuous_snd)).mul
    (Real.continuous_exp.comp (OSCompletion.continuous_multiPlaquette_exponent N
      (slabPlaquettes Λ) β (fun p => slabLinkVar p) fun p _ => continuous_slabLinkVar p))

/-! ### The `L²` form of the slice and the transfer operator -/

/-- The `L²(slice Haar)` inner product on continuous slice observables. -/
def sliceL2Form (N : ℕ) (Λ : SymmetricBox) : OSCompletion.ContinuousOSForm (SliceConfig N Λ) where
  B F G := ∫ V, star (F V) * G V ∂(sliceHaar N Λ)
  add_left F G H := by
    rw [← integral_add
      (OSCompletion.continuous_integrable_of_compact (f := fun V => star (F V) * H V) _
        (F.continuous.star.mul H.continuous))
      (OSCompletion.continuous_integrable_of_compact (f := fun V => star (G V) * H V) _
        (G.continuous.star.mul H.continuous))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only [ContinuousMap.add_apply, star_add]
    ring
  smul_left a F G := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul, star_mul']
    ring
  smul_right a F G := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring
  conj_symm F G := by
    rw [← LatticeRP.integral_star_complex]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only [star_mul', star_star]
    ring
  os_pos F := by
    have h : (fun V => star (F V) * F V) = fun V => ((‖F V‖ ^ 2 : ℝ) : ℂ) := by
      funext V
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have h2 : ∫ V, ((‖F V‖ ^ 2 : ℝ) : ℂ) ∂(sliceHaar N Λ) =
        ((∫ V, ‖F V‖ ^ 2 ∂(sliceHaar N Λ) : ℝ) : ℂ) := integral_ofReal
    rw [h, h2, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨integral_nonneg fun V => sq_nonneg _, rfl⟩

lemma continuous_transferApply {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (F : C(SliceConfig N Λ, ℂ)) :
    Continuous (fun V => ∫ W, (transferKernel β Λ V W : ℂ) * F W ∂(sliceHaar N Λ)) := by
  have h := continuous_parametric_integral_of_continuous (μ := sliceHaar N Λ)
    (f := fun V W => (transferKernel β Λ V W : ℂ) * F W)
    ((Complex.continuous_ofReal.comp (continuous_transferKernel β Λ)).mul
      (F.continuous.comp continuous_snd)) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

lemma integrable_kernel_mul {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (F : C(SliceConfig N Λ, ℂ))
    (V : SliceConfig N Λ) :
    Integrable (fun W => (transferKernel β Λ V W : ℂ) * F W) (sliceHaar N Λ) :=
  OSCompletion.continuous_integrable_of_compact _
    ((Complex.continuous_ofReal.comp ((continuous_transferKernel β Λ).comp
      (Continuous.prodMk continuous_const continuous_id))).mul F.continuous)

/-- The slab transfer operator `(τF)(V) = ∫ K(V, W) F(W) dW` on continuous slice observables. -/
def transferOp {N : ℕ} (β : ℝ) (Λ : SymmetricBox) :
    C(SliceConfig N Λ, ℂ) →ₗ[ℂ] C(SliceConfig N Λ, ℂ) where
  toFun F := ⟨fun V => ∫ W, (transferKernel β Λ V W : ℂ) * F W ∂(sliceHaar N Λ),
    continuous_transferApply β Λ F⟩
  map_add' F G := by
    ext V
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
    exact integral_add (integrable_kernel_mul β Λ F V) (integrable_kernel_mul β Λ G V)
  map_smul' a F := by
    ext V
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    ring

lemma transferOp_apply {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (F : C(SliceConfig N Λ, ℂ))
    (V : SliceConfig N Λ) :
    transferOp β Λ F V = ∫ W, (transferKernel β Λ V W : ℂ) * F W ∂(sliceHaar N Λ) := rfl

lemma integrable_pair {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (F G : C(SliceConfig N Λ, ℂ)) :
    Integrable (fun q : SliceConfig N Λ × SliceConfig N Λ =>
      star (F q.1) * ((transferKernel β Λ q.1 q.2 : ℂ) * G q.2))
      ((sliceHaar N Λ).prod (sliceHaar N Λ)) :=
  OSCompletion.continuous_integrable_of_compact _
    ((F.continuous.comp continuous_fst).star.mul
      ((Complex.continuous_ofReal.comp (continuous_transferKernel β Λ)).mul
        (G.continuous.comp continuous_snd)))

lemma sliceL2_transfer {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (F G : C(SliceConfig N Λ, ℂ)) :
    (sliceL2Form N Λ).B F (transferOp β Λ G) =
      ∫ q, star (F q.1) * ((transferKernel β Λ q.1 q.2 : ℂ) * G q.2)
        ∂((sliceHaar N Λ).prod (sliceHaar N Λ)) := by
  rw [integral_prod _ (integrable_pair β Λ F G)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  show star (F V) * transferOp β Λ G V = _
  rw [transferOp_apply, ← integral_const_mul]

lemma transferOp_symm {N : ℕ} (β : ℝ) (Λ : SymmetricBox) (F G : C(SliceConfig N Λ, ℂ)) :
    (sliceL2Form N Λ).B F (transferOp β Λ G) = (sliceL2Form N Λ).B (transferOp β Λ F) G := by
  rw [← (sliceL2Form N Λ).conj_symm G (transferOp β Λ F), sliceL2_transfer, sliceL2_transfer,
    ← LatticeRP.integral_star_complex,
    ← integral_prod_swap (fun q => star (F q.1) * ((transferKernel β Λ q.1 q.2 : ℂ) * G q.2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap, star_mul', Complex.star_def,
    Complex.conj_ofReal, starRingEnd_self_apply]
  rw [transferKernel_symm β Λ q.2 q.1]
  ring

lemma transferOp_pos {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox)
    (F : C(SliceConfig N Λ, ℂ)) : 0 ≤ ((sliceL2Form N Λ).B F (transferOp β Λ F)).re := by
  rw [sliceL2_transfer]
  have h := OSCompletion.fullExpWilsonRP_integral (sliceHaar N Λ) N hN (slabPlaquettes Λ) β hβ
    (sliceHalfWeight β Λ) (continuous_sliceHalfWeight β Λ) (fun p => slabLinkVar p)
    (fun p _ => continuous_slabLinkVar p) F F.continuous
  have heq : (fun q : SliceConfig N Λ × SliceConfig N Λ =>
      star (F q.1) * ((transferKernel β Λ q.1 q.2 : ℂ) * F q.2)) =
      fun q => ((sliceHalfWeight β Λ q.1 * sliceHalfWeight β Λ q.2 : ℝ) : ℂ) * star (F q.1) *
        F q.2 * ((Real.exp ((β / (N : ℝ)) * ∑ p ∈ slabPlaquettes Λ,
          (Matrix.trace (((slabLinkVar p q.1)⁻¹).1 * (slabLinkVar p q.2).1)).re) : ℝ) : ℂ) := by
    funext q
    rw [transferKernel_eq]
    push_cast
    ring
  rw [heq]
  exact h.1

lemma norm_transferOp_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox)
    (F : C(SliceConfig N Λ, ℂ)) : ‖transferOp β Λ F‖ ≤ ‖F‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun V => ?_
  rw [transferOp_apply]
  have h := norm_integral_le_of_norm_le_const (μ := sliceHaar N Λ)
    (f := fun W => (transferKernel β Λ V W : ℂ) * F W) (C := ‖F‖)
    (Filter.Eventually.of_forall fun W => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (transferKernel_pos β Λ V W)]
      calc transferKernel β Λ V W * ‖F W‖ ≤ 1 * ‖F‖ :=
            mul_le_mul (transferKernel_le_one hN hβ Λ V W) (F.norm_coe_le_norm W)
              (norm_nonneg _) zero_le_one
        _ = ‖F‖ := one_mul _)
  simpa using h

lemma norm_sliceL2_le {N : ℕ} (Λ : SymmetricBox) (F G : C(SliceConfig N Λ, ℂ)) :
    ‖(sliceL2Form N Λ).B F G‖ ≤ ‖F‖ * ‖G‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := sliceHaar N Λ)
    (f := fun V => star (F V) * G V) (C := ‖F‖ * ‖G‖)
    (Filter.Eventually.of_forall fun V => by
      rw [norm_mul, norm_star]
      exact mul_le_mul (F.norm_coe_le_norm V) (G.norm_coe_le_norm V) (norm_nonneg _)
        (norm_nonneg _))
  refine h.trans (le_of_eq ?_)
  simp

lemma transferOp_moments {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (Λ : SymmetricBox)
    (F : C(SliceConfig N Λ, ℂ)) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(sliceL2Form N Λ).B F ((transferOp β Λ ^ n) F)‖ ≤ C := by
  refine ⟨‖F‖ * ‖F‖, fun n => (norm_sliceL2_le Λ F _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg F)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (norm_transferOp_le hN hβ Λ _).trans ih

/-! ### The gap statement YM-OSL02 -/

/-- **Gap YM-OSL02**: genuine reflection positivity of the finite symmetric-box Wilson Gibbs
    measure (genuine `SU(N)` Haar measure, free boundary conditions, reflection `θ` about
    `x₀ = 0`), the concrete OS form and nontrivial OS Hilbert space it defines, and the
    temporal-gauge single-slab Wilson transfer operator as a self-adjoint positive contraction
    on the complete `L²` space of a time slice.

    * Pinning conjuncts: the positive-half link set `Λ⁺`, the slice links, the plane and slab
      plaquette sets, `sliceExtend`, `lowerLink`, `slabConfig` and `transferKernel` are given by
      their defining formulas.
    * (A) `E[conj(F(θU)|Λ⁺) F(U|Λ⁺)]` is real and `≥ 0` for every continuous `F` on `Λ⁺`-configs.
    * (B) a `ContinuousOSForm` whose pairing *is* that Gibbs expectation, with `B 1 1 = 1`, and
      nontrivial completed OS Hilbert space.
    * (C) the slab density reduces to `1 - (1/N) Re Tr(V⁻¹ W)`; the kernel is symmetric with
      `0 < K ≤ 1`; on the completion of `C(slice)` under the slice Haar `L²` product there is a
      continuous linear `T` acting on the dense image as `F ↦ ∫ K(·, W) F(W) dW`, self-adjoint,
      positive and of operator norm `≤ 1`. -/
def Stmt_BoxWilsonOSTransfer : Prop :=
  (∀ (Λ : SymmetricBox) (l : Link),
    (l ∈ posHalfLinks Λ ↔ l ∈ Λ.boxLinks ∧ 0 ≤ l.site 0 ∧ 0 ≤ shiftSite l.site l.dir 0) ∧
    (l ∈ sliceLinks Λ ↔ l ∈ Λ.boxLinks ∧ l.dir ≠ 0 ∧ l.site 0 = 0) ∧
    lowerLink l = ⟨fun μ => if μ = 0 then 0 else l.site μ, l.dir⟩) ∧
  (∀ (Λ : SymmetricBox) (p : Plaquette),
    (p ∈ planePlaquettes Λ ↔ p ∈ Λ.boxPlaquettes ∧ p.dir1 ≠ 0 ∧ p.site 0 = 0) ∧
    (p ∈ slabPlaquettes Λ ↔ p ∈ Λ.boxPlaquettes ∧ p.dir1 = 0 ∧ p.site 0 = 0)) ∧
  ∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ), 0 ≤ β → ∀ (Λ : SymmetricBox),
    -- (A) reflection positivity of the real Gibbs expectation
    (∀ F : C((l : posHalfLinks Λ) → SUN N, ℂ),
      0 ≤ (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
          (fun U => star (F (fun l => timeReflectConfig U l.1)) * F (fun l => U l.1))).re ∧
      (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
          (fun U => star (F (fun l => timeReflectConfig U l.1)) * F (fun l => U l.1))).im = 0) ∧
    -- (B) the concrete OS form and its nontrivial OS Hilbert space
    (∃ R : OSCompletion.ContinuousOSForm ((l : posHalfLinks Λ) → SUN N),
      (∀ F G, R.B F G = boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun U => star (F (fun l => timeReflectConfig U l.1)) * G (fun l => U l.1))) ∧
      R.B 1 1 = 1 ∧
      Nontrivial (OSCompletion.OSHilbert R)) ∧
    -- (C) the single-slab transfer kernel and operator
    (∀ (V W : (l : sliceLinks Λ) → SUN N) (l : Link),
      sliceExtend V l = (if h : l ∈ sliceLinks Λ then V ⟨l, h⟩ else 1) ∧
      slabConfig V W l =
        (if l.dir = 0 then 1
        else if l.site 0 = 0 then sliceExtend V l
        else if l.site 0 = 1 then sliceExtend W (lowerLink l)
        else 1)) ∧
    (∀ V W : (l : sliceLinks Λ) → SUN N,
      transferKernel β Λ V W =
        Real.exp (-wilsonAction (β / 2) (planePlaquettes Λ) (sliceExtend V)) *
        Real.exp (-wilsonAction β (slabPlaquettes Λ) (slabConfig V W)) *
        Real.exp (-wilsonAction (β / 2) (planePlaquettes Λ) (sliceExtend W))) ∧
    (∀ (V W : (l : sliceLinks Λ) → SUN N) (p : Plaquette), p ∈ slabPlaquettes Λ →
      wilsonPlaquetteDensity (slabConfig V W) p =
        1 - ((1 : ℝ) / (N : ℝ)) * (Matrix.trace
          (((sliceExtend V ⟨p.site, p.dir2⟩)⁻¹).1 * (sliceExtend W ⟨p.site, p.dir2⟩).1)).re) ∧
    (∀ V W : (l : sliceLinks Λ) → SUN N,
      transferKernel β Λ V W = transferKernel β Λ W V ∧
      0 < transferKernel β Λ V W ∧ transferKernel β Λ V W ≤ 1) ∧
    (∃ (R : OSCompletion.ContinuousOSForm ((l : sliceLinks Λ) → SUN N))
      (T : OSCompletion.OSHilbert R →L[ℂ] OSCompletion.OSHilbert R),
      (∀ F G, R.B F G =
        ∫ V, star (F V) * G V ∂(Measure.pi fun _ : sliceLinks Λ => SUNHaar.sunHaarMeasure N)) ∧
      DenseRange (OSCompletion.osEmbed R) ∧
      (∀ F : C((l : sliceLinks Λ) → SUN N, ℂ), ∃ G : C((l : sliceLinks Λ) → SUN N, ℂ),
        (∀ V, G V = ∫ W, (transferKernel β Λ V W : ℂ) * F W
          ∂(Measure.pi fun _ : sliceLinks Λ => SUNHaar.sunHaarMeasure N)) ∧
        T (OSCompletion.osEmbed R F) = OSCompletion.osEmbed R G) ∧
      (∀ v w, inner ℂ (T v) w = inner ℂ v (T w)) ∧
      (∀ v, 0 ≤ (inner ℂ v (T v)).re) ∧
      ‖T‖ ≤ 1)

theorem box_wilson_os_transfer : Stmt_BoxWilsonOSTransfer := by
  refine ⟨fun Λ l => ⟨mem_posHalfLinks_iff Λ l, ?_, rfl⟩, fun Λ p => ⟨?_, ?_⟩, ?_⟩
  · unfold sliceLinks; rw [Finset.mem_filter]
  · unfold planePlaquettes; exact Finset.mem_filter
  · unfold slabPlaquettes; rw [Finset.mem_filter]
  intro N hN2 β hβ Λ
  have hN : 1 ≤ N := by omega
  refine ⟨fun F => boxWilson_reflection_positive β Λ F,
    ⟨boxWilsonOSForm N β Λ, fun F G => rfl, boxWilsonOSForm_one_one N β Λ,
      boxWilsonOSHilbert_nontrivial N β Λ⟩,
    fun V W l => ⟨rfl, rfl⟩, fun V W => rfl, fun V W p hp => slab_density_eq V W hp,
    fun V W => ⟨transferKernel_symm β Λ V W, transferKernel_pos β Λ V W,
      transferKernel_le_one hN hβ Λ V W⟩, ?_⟩
  let R := sliceL2Form N Λ
  let τ := transferOp (N := N) β Λ
  have hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G := transferOp_symm β Λ
  have hbd : ∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C := transferOp_moments hN hβ Λ
  refine ⟨R, OSCompletion.transferCLM R τ hsym hbd, fun F G => rfl,
    OSCompletion.denseRange_osEmbed R,
    fun F => ⟨τ F, fun V => rfl, OSCompletion.transferCLM_osEmbed R τ hsym hbd F⟩,
    fun v w => (OSCompletion.transferCLM_selfAdjoint R τ hsym hbd v w).symm,
    OSCompletion.transferCLM_pos R τ hsym (transferOp_pos hN hβ Λ) hbd,
    OSCompletion.opNorm_transferCLM_le_one R τ hsym hbd⟩

end YangMillsMassGap.Research.LatticeOSTransfer

