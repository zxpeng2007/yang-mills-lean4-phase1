import YangMillsMassGap.Defs
import YangMillsMassGap.Research.SUNHaar
import YangMillsMassGap.Research.LatticeOSTransfer
import YangMillsMassGap.Research.OSCompletion
import YangMillsMassGap.Research.MultiSlabTransfer
import YangMillsMassGap.Research.CharacterExpansion

/-!
# YangMillsMassGap.Research.V2SpecAudit — Unconditional V2 OS Reflection Positivity & Spatial-Boundary Audit

This module certifies two core structural properties of the V2 hardened specification
(`YangMillsMassGap.Defs`):

1. **Unconditional V2 Osterwalder–Schrader Connected Reflection Positivity (`Target 1`)**:
   Lifting `LatticeOSTransfer.boxWilsonOSForm` and `LatticeOSTransfer.boxWilsonExpectation_timeReflect`
   from `C((l : posHalfLinks Λ) → SUN N, ℂ)` to arbitrary complex-valued positive-time local
   continuous observables `F, G : GaugeConfig N → ℂ` (explicitly allowing temporal links at
   `x₀ = 0` as well as support extending outside `Λ.boxLinks`), we prove for every
   `N : ℕ`, `β : ℝ`, and `Λ : SymmetricBox`:
   - `0 ≤ wilsonOSConnectedTwoPoint (sunHaarMeasure N) β Λ F F`;
   - exact zero imaginary part of the connected OS pairing at `G = F`;
   - exact OS Cauchy–Schwarz
     `(wilsonOSConnectedTwoPoint μ β Λ F G) ^ 2 ≤ wilsonOSConnectedTwoPoint μ β Λ F F * wilsonOSConnectedTwoPoint μ β Λ G G`;
   - continuity of `U ↦ F (timeShiftConfig n (extendBoxConfig U))` for every `n : ℕ`.

2. **`ContinuumYangMillsLimitV2` Specialization (`v2_limit_os_connected_nonneg`)**:
   Using Borel uniqueness of the `SU(N)` Haar probability measure (`L.hBorel` and
   `SUNHaar.sunHaarMeasure_unique`), we deduce unconditional nonnegativity of
   `wilsonOSConnectedTwoPoint L.μHaar (L.beta k) (L.box k) (L.evalObs k O) (L.evalObs k O)`
   and shift continuity for every `L : ContinuumYangMillsLimitV2 N`, `O : L.LocalObs`, and `k : ℕ`.

3. **Spatial-Boundary-Straddling Temporal Plaquette Witness (`Target 4(b)`)**:
   For every `N ≥ 2`, `β : ℝ`, and `Λ : SymmetricBox`, the 4D gauge-invariant, continuous,
   positive-time local observable `F(U) = ‖Tr(U_{p_t})‖²` on the spatial-boundary-straddling
   temporal plaquette `p_t = ⟨(0, Λ.Ls, 0, 0), 0, 1⟩` satisfies:
   - `boxWilsonExpectation (sunHaarMeasure N) β Λ F = 1`, whereas
   - on every temporal-gauge box configuration `MultiSlabTransfer.temporalGaugeBoxConfig Λ S`,
     `F` evaluates identically to `(N : ℂ) ^ 2` (`4 ≤ N ^ 2`, `(N : ℂ) ^ 2 ≠ 1`),
   demonstrating why `support k O ⊆ (box k).boxLinks` is required for temporal-axial-gauge
   reduction on free-boundary boxes.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory
open YangMillsMassGap

namespace YangMillsMassGap.Research.V2SpecAudit

/-! ## 1. Lifting Positive-Time Local Observables to `posHalfLinks Λ` -/

/-- Embed a configuration on `posHalfLinks Λ` into `FiniteBoxConfig N Λ` by setting all
    strictly negative-time box links to `1`. -/
def liftPos {N : ℕ} {Λ : SymmetricBox}
    (V : (l : LatticeOSTransfer.posHalfLinks Λ) → SUN N) : FiniteBoxConfig N Λ :=
  fun l =>
    if hl : l.1 ∈ LatticeOSTransfer.posHalfLinks Λ then V ⟨l.1, hl⟩ else 1

/-- `liftPos` is continuous in the product topology. -/
lemma continuous_liftPos (N : ℕ) (Λ : SymmetricBox) :
    Continuous (liftPos (N := N) (Λ := Λ)) := by
  refine continuous_pi fun l => ?_
  unfold liftPos
  by_cases hl : l.1 ∈ LatticeOSTransfer.posHalfLinks Λ
  · simp only [hl, ↓reduceDIte]
    exact continuous_apply (⟨l.1, hl⟩ : LatticeOSTransfer.posHalfLinks Λ)
  · simp only [hl, ↓reduceDIte]
    exact continuous_const

/-- Package a box-continuous observable `F` as a continuous map on positive-half configurations
    via `liftPos`. -/
def posObsOfLocal {N : ℕ} {Λ : SymmetricBox}
    (F : GaugeConfig N → ℂ)
    (hCont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U))) :
    C((l : LatticeOSTransfer.posHalfLinks Λ) → SUN N, ℂ) :=
  ⟨fun V => F (extendBoxConfig (liftPos V)), hCont.comp (continuous_liftPos N Λ)⟩

/-- On any link with `0 ≤ l.site 0`, `extendBoxConfig U` agrees with
    `extendBoxConfig (liftPos (posRestrict U))` (even if `l ∉ Λ.boxLinks`). -/
lemma extendBoxConfig_eq_liftPos_posRestrict {N : ℕ} {Λ : SymmetricBox}
    (U : FiniteBoxConfig N Λ) {l : Link} (h0 : 0 ≤ l.site 0) :
    extendBoxConfig U l =
      extendBoxConfig (liftPos (LatticeOSTransfer.posRestrict U)) l := by
  by_cases hb : l ∈ Λ.boxLinks
  · have hp : l ∈ LatticeOSTransfer.posHalfLinks Λ :=
      Finset.mem_filter.mpr ⟨hb, h0⟩
    simp only [extendBoxConfig, hb, ↓reduceDIte, liftPos, hp, LatticeOSTransfer.posRestrict]
  · simp only [extendBoxConfig, hb, ↓reduceDIte]

/-- Any positive-time local box-continuous observable factors through `posRestrict` on
    `extendBoxConfig U`, even when its support contains temporal links at `x₀ = 0` or links
    outside `Λ.boxLinks`. -/
lemma posObsOfLocal_apply_posRestrict {N : ℕ} {Λ : SymmetricBox}
    (F : GaugeConfig N → ℂ) (SF : Finset Link)
    (hLoc : ∀ U V : GaugeConfig N, (∀ l ∈ SF, U l = V l) → F U = F V)
    (hCont : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hPos : ∀ l ∈ SF, 0 ≤ l.site 0)
    (U : FiniteBoxConfig N Λ) :
    posObsOfLocal F hCont (LatticeOSTransfer.posRestrict U) = F (extendBoxConfig U) := by
  change F (extendBoxConfig (liftPos (LatticeOSTransfer.posRestrict U))) = F (extendBoxConfig U)
  exact hLoc _ _ fun l hl => (extendBoxConfig_eq_liftPos_posRestrict U (hPos l hl)).symm

/-- Congruence of `boxWilsonExpectation` for observables agreeing on all `extendBoxConfig U`. -/
lemma boxWilsonExpectation_congr_extend {N : ℕ} [MeasurableSpace (SUN N)]
    (μ : Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox)
    {F₁ F₂ : GaugeConfig N → ℂ}
    (h : ∀ U : FiniteBoxConfig N Λ, F₁ (extendBoxConfig U) = F₂ (extendBoxConfig U)) :
    boxWilsonExpectation μ β Λ F₁ = boxWilsonExpectation μ β Λ F₂ := by
  unfold boxWilsonExpectation
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [h U]

/-- The complex-valued connected Osterwalder–Schrader two-point pairing on `Λ`. -/
def wilsonOSConnectedPairing {N : ℕ} [MeasurableSpace (SUN N)]
    (μHaar : Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ) : ℂ :=
  boxWilsonExpectation μHaar β Λ
      (fun U => star (F (timeReflectConfig U)) * G U) -
    star (boxWilsonExpectation μHaar β Λ (fun U => F (timeReflectConfig U))) *
      boxWilsonExpectation μHaar β Λ G

lemma wilsonOSConnectedPairing_re {N : ℕ} [MeasurableSpace (SUN N)]
    (μHaar : Measure (SUN N)) (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ) :
    (wilsonOSConnectedPairing μHaar β Λ F G).re =
      wilsonOSConnectedTwoPoint μHaar β Λ F G := rfl

lemma boxWilsonOSForm_one_right {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (G : GaugeConfig N → ℂ) (SG : Finset Link)
    (hLocG : ∀ U V : GaugeConfig N, (∀ l ∈ SG, U l = V l) → G U = G V)
    (hContG : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)))
    (hPosG : ∀ l ∈ SG, 0 ≤ l.site 0) :
    (LatticeOSTransfer.boxWilsonOSForm N β Λ).B 1 (posObsOfLocal G hContG) =
      boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ G := by
  rw [LatticeOSTransfer.boxWilsonOSForm_B]
  refine boxWilsonExpectation_congr_extend _ β Λ fun U => ?_
  simp only [ContinuousMap.one_apply, star_one, one_mul,
    LatticeOSTransfer.extendBoxConfig_posHalf]
  exact posObsOfLocal_apply_posRestrict G SG hLocG hContG hPosG U

lemma boxWilsonOSForm_right_one {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ) (SF : Finset Link)
    (hLocF : ∀ U V : GaugeConfig N, (∀ l ∈ SF, U l = V l) → F U = F V)
    (hContF : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hPosF : ∀ l ∈ SF, 0 ≤ l.site 0) :
    (LatticeOSTransfer.boxWilsonOSForm N β Λ).B (posObsOfLocal F hContF) 1 =
      star (boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ F) := by
  rw [← (LatticeOSTransfer.boxWilsonOSForm N β Λ).conj_symm 1 (posObsOfLocal F hContF),
    boxWilsonOSForm_one_right β Λ F SF hLocF hContF hPosF]

lemma boxWilsonOSForm_apply_local {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ) (SF SG : Finset Link)
    (hLocF : ∀ U V : GaugeConfig N, (∀ l ∈ SF, U l = V l) → F U = F V)
    (hLocG : ∀ U V : GaugeConfig N, (∀ l ∈ SG, U l = V l) → G U = G V)
    (hContF : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hContG : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)))
    (hPosF : ∀ l ∈ SF, 0 ≤ l.site 0)
    (hPosG : ∀ l ∈ SG, 0 ≤ l.site 0) :
    (LatticeOSTransfer.boxWilsonOSForm N β Λ).B
        (posObsOfLocal F hContF) (posObsOfLocal G hContG) =
      boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ
        (fun U => star (F (timeReflectConfig U)) * G U) := by
  rw [LatticeOSTransfer.boxWilsonOSForm_B]
  refine boxWilsonExpectation_congr_extend _ β Λ fun U => ?_
  rw [LatticeOSTransfer.timeReflect_posHalf, LatticeOSTransfer.extendBoxConfig_posHalf,
    posObsOfLocal_apply_posRestrict F SF hLocF hContF hPosF (LatticeOSTransfer.boxReflect Λ U),
    LatticeOSTransfer.extendBoxConfig_boxReflect,
    posObsOfLocal_apply_posRestrict G SG hLocG hContG hPosG U]

/-- Exact complex identity identifying the connected OS pairing of any two positive-time local
    box-continuous observables with the OS inner product of their centered positive-half lifts. -/
theorem wilsonOSConnectedPairing_eq_boxWilsonOSForm {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ) (SF SG : Finset Link)
    (hLocF : ∀ U V : GaugeConfig N, (∀ l ∈ SF, U l = V l) → F U = F V)
    (hLocG : ∀ U V : GaugeConfig N, (∀ l ∈ SG, U l = V l) → G U = G V)
    (hContF : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hContG : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)))
    (hPosF : ∀ l ∈ SF, 0 ≤ l.site 0)
    (hPosG : ∀ l ∈ SG, 0 ≤ l.site 0) :
    let μ := SUNHaar.sunHaarMeasure N
    let R := LatticeOSTransfer.boxWilsonOSForm N β Λ
    let cF := boxWilsonExpectation μ β Λ F
    let cG := boxWilsonExpectation μ β Λ G
    let Ftilde :=
      posObsOfLocal F hContF - cF • (1 : C((l : LatticeOSTransfer.posHalfLinks Λ) → SUN N, ℂ))
    let Gtilde :=
      posObsOfLocal G hContG - cG • (1 : C((l : LatticeOSTransfer.posHalfLinks Λ) → SUN N, ℂ))
    wilsonOSConnectedPairing μ β Λ F G = R.B Ftilde Gtilde := by
  intro μ R cF cG Ftilde Gtilde
  unfold wilsonOSConnectedPairing
  rw [LatticeOSTransfer.boxWilsonExpectation_timeReflect N β Λ F]
  have hBFG := boxWilsonOSForm_apply_local β Λ F G SF SG hLocF hLocG hContF hContG hPosF hPosG
  have hB1G := boxWilsonOSForm_one_right β Λ G SG hLocG hContG hPosG
  have hBF1 := boxWilsonOSForm_right_one β Λ F SF hLocF hContF hPosF
  have hB11 := LatticeOSTransfer.boxWilsonOSForm_one_one N β Λ
  dsimp only [Ftilde, Gtilde]
  simp only [R.sub_left, R.sub_right, R.smul_left, R.smul_right]
  dsimp only [μ, R, cF, cG]
  rw [hBFG, hB1G, hBF1, hB11]
  ring

/-- Unconditional reflection positivity of the connected OS two-point function for any complex
    positive-time local box-continuous observable `F`. -/
theorem wilsonOSConnectedTwoPoint_self_nonneg {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ) (SF : Finset Link)
    (hLocF : ∀ U V : GaugeConfig N, (∀ l ∈ SF, U l = V l) → F U = F V)
    (hContF : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hPosF : ∀ l ∈ SF, 0 ≤ l.site 0) :
    0 ≤ wilsonOSConnectedTwoPoint (SUNHaar.sunHaarMeasure N) β Λ F F := by
  have hEq := wilsonOSConnectedPairing_eq_boxWilsonOSForm β Λ F F SF SF
    hLocF hLocF hContF hContF hPosF hPosF
  dsimp only at hEq
  rw [← wilsonOSConnectedPairing_re, hEq]
  exact ((LatticeOSTransfer.boxWilsonOSForm N β Λ).os_pos _).1

/-- Exact reality (zero imaginary part) of the complex connected OS pairing at `G = F`. -/
theorem wilsonOSConnectedPairing_self_im_eq_zero {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F : GaugeConfig N → ℂ) (SF : Finset Link)
    (hLocF : ∀ U V : GaugeConfig N, (∀ l ∈ SF, U l = V l) → F U = F V)
    (hContF : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hPosF : ∀ l ∈ SF, 0 ≤ l.site 0) :
    (wilsonOSConnectedPairing (SUNHaar.sunHaarMeasure N) β Λ F F).im = 0 := by
  have hEq := wilsonOSConnectedPairing_eq_boxWilsonOSForm β Λ F F SF SF
    hLocF hLocF hContF hContF hPosF hPosF
  dsimp only at hEq
  rw [hEq]
  exact ((LatticeOSTransfer.boxWilsonOSForm N β Λ).os_pos _).2

/-- Exact complex OS Cauchy–Schwarz inequality for positive-time local box-continuous
    observables `F, G`. -/
theorem wilsonOSConnectedPairing_cauchy_schwarz {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ) (SF SG : Finset Link)
    (hLocF : ∀ U V : GaugeConfig N, (∀ l ∈ SF, U l = V l) → F U = F V)
    (hLocG : ∀ U V : GaugeConfig N, (∀ l ∈ SG, U l = V l) → G U = G V)
    (hContF : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hContG : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)))
    (hPosF : ∀ l ∈ SF, 0 ≤ l.site 0)
    (hPosG : ∀ l ∈ SG, 0 ≤ l.site 0) :
    let μ := SUNHaar.sunHaarMeasure N
    ‖wilsonOSConnectedPairing μ β Λ F G‖ ^ 2 ≤
      wilsonOSConnectedTwoPoint μ β Λ F F * wilsonOSConnectedTwoPoint μ β Λ G G := by
  intro μ
  have hFG := wilsonOSConnectedPairing_eq_boxWilsonOSForm β Λ F G SF SG
    hLocF hLocG hContF hContG hPosF hPosG
  have hFF := wilsonOSConnectedPairing_eq_boxWilsonOSForm β Λ F F SF SF
    hLocF hLocF hContF hContF hPosF hPosF
  have hGG := wilsonOSConnectedPairing_eq_boxWilsonOSForm β Λ G G SG SG
    hLocG hLocG hContG hContG hPosG hPosG
  dsimp only at hFG hFF hGG
  rw [← wilsonOSConnectedPairing_re μ β Λ F F, ← wilsonOSConnectedPairing_re μ β Λ G G,
    hFG, hFF, hGG]
  exact (LatticeOSTransfer.boxWilsonOSForm N β Λ).cauchy_schwarz _ _

/-- Real-part OS Cauchy–Schwarz inequality for `wilsonOSConnectedTwoPoint`. -/
theorem wilsonOSConnectedTwoPoint_cauchy_schwarz {N : ℕ} (β : ℝ) (Λ : SymmetricBox)
    (F G : GaugeConfig N → ℂ) (SF SG : Finset Link)
    (hLocF : ∀ U V : GaugeConfig N, (∀ l ∈ SF, U l = V l) → F U = F V)
    (hLocG : ∀ U V : GaugeConfig N, (∀ l ∈ SG, U l = V l) → G U = G V)
    (hContF : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hContG : Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)))
    (hPosF : ∀ l ∈ SF, 0 ≤ l.site 0)
    (hPosG : ∀ l ∈ SG, 0 ≤ l.site 0) :
    let μ := SUNHaar.sunHaarMeasure N
    (wilsonOSConnectedTwoPoint μ β Λ F G) ^ 2 ≤
      wilsonOSConnectedTwoPoint μ β Λ F F * wilsonOSConnectedTwoPoint μ β Λ G G := by
  intro μ
  have hcs := wilsonOSConnectedPairing_cauchy_schwarz β Λ F G SF SG
    hLocF hLocG hContF hContG hPosF hPosG
  dsimp only at hcs
  have hre : (wilsonOSConnectedTwoPoint μ β Λ F G) ^ 2 ≤
      ‖wilsonOSConnectedPairing μ β Λ F G‖ ^ 2 := by
    rw [← wilsonOSConnectedPairing_re]
    have habs : |(wilsonOSConnectedPairing μ β Λ F G).re| ≤
        ‖wilsonOSConnectedPairing μ β Λ F G‖ :=
      Complex.abs_re_le_norm _
    have hsq : |(wilsonOSConnectedPairing μ β Λ F G).re| ^ 2 ≤
        ‖wilsonOSConnectedPairing μ β Λ F G‖ ^ 2 := by
      simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) habs
    simpa [sq_abs] using hsq
  exact hre.trans hcs

/-! ## 2. Continuity Under Forward Euclidean Time Shifts -/

/-- Forward time shift on finite-box configurations, clamping links shifted outside the box
    to the identity `1`. -/
def shiftBox {N : ℕ} {Λ : SymmetricBox} (n : ℕ) (U : FiniteBoxConfig N Λ) :
    FiniteBoxConfig N Λ :=
  fun l => extendBoxConfig U ⟨timeShiftSite n l.1.site, l.1.dir⟩

lemma continuous_shiftBox (N : ℕ) (Λ : SymmetricBox) (n : ℕ) :
    Continuous (shiftBox (N := N) (Λ := Λ) n) :=
  continuous_pi fun l =>
    LatticeOSTransfer.continuous_extendBoxConfig_apply ⟨timeShiftSite n l.1.site, l.1.dir⟩

lemma shiftSite_timeShiftSite (n : ℕ) (x : Site) (d : Fin 4) :
    shiftSite (timeShiftSite n x) d = timeShiftSite n (shiftSite x d) := by
  funext μ
  unfold shiftSite timeShiftSite
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte]
    ring
  · simp [hμ]

/-- If a nonnegative-time site shifts forward into `Λ.boxSites`, then it already lies in
    `Λ.boxSites`. -/
lemma mem_boxSites_of_timeShiftSite_mem {Λ : SymmetricBox} {n : ℕ} {x : Site}
    (hx0 : 0 ≤ x 0) (hmem : timeShiftSite n x ∈ Λ.boxSites) :
    x ∈ Λ.boxSites := by
  rw [LatticeOSTransfer.mem_boxSites_iff] at hmem ⊢
  intro μ
  have hμ := hmem μ
  by_cases h0 : μ = 0
  · subst h0
    simp only [↓reduceIte, timeShiftSite, Finset.mem_Icc] at hμ ⊢
    omega
  · simpa [h0, timeShiftSite] using hμ

/-- If a nonnegative-time link shifts forward into `Λ.boxLinks`, then it already lies in
    `Λ.boxLinks`. -/
lemma mem_boxLinks_of_timeShift_mem {Λ : SymmetricBox} {n : ℕ} {l : Link}
    (hl0 : 0 ≤ l.site 0) (hmem : (⟨timeShiftSite n l.site, l.dir⟩ : Link) ∈ Λ.boxLinks) :
    l ∈ Λ.boxLinks := by
  rw [LatticeOSTransfer.mem_boxLinks_iff] at hmem ⊢
  obtain ⟨hs, hsh⟩ := hmem
  dsimp only at hs hsh
  rw [shiftSite_timeShiftSite] at hsh
  refine ⟨mem_boxSites_of_timeShiftSite_mem hl0 hs, ?_⟩
  exact mem_boxSites_of_timeShiftSite_mem (hl0.trans (LatticeOSTransfer.shiftSite_zero_ge _ _)) hsh

/-- On every nonnegative-time link `l`, `timeShiftConfig n (extendBoxConfig U)` agrees with
    `extendBoxConfig (shiftBox n U)`. -/
lemma timeShiftConfig_extendBoxConfig_eq_shiftBox {N : ℕ} {Λ : SymmetricBox}
    (n : ℕ) (U : FiniteBoxConfig N Λ) {l : Link} (hl0 : 0 ≤ l.site 0) :
    timeShiftConfig n (extendBoxConfig U) l = extendBoxConfig (shiftBox n U) l := by
  by_cases hb : l ∈ Λ.boxLinks
  · simp only [timeShiftConfig, extendBoxConfig, hb, ↓reduceDIte, shiftBox]
  · have hnot : (⟨timeShiftSite n l.site, l.dir⟩ : Link) ∉ Λ.boxLinks :=
      fun h => hb (mem_boxLinks_of_timeShift_mem hl0 h)
    simp only [timeShiftConfig, extendBoxConfig, hb, hnot, ↓reduceDIte]

/-- For every positive-time local box-continuous observable `F` and every `n : ℕ`,
    the time-shifted observable `U ↦ F (timeShiftConfig n (extendBoxConfig U))` is continuous
    on `FiniteBoxConfig N Λ`. -/
theorem continuous_timeShift_extendBoxConfig {N : ℕ} {Λ : SymmetricBox}
    (F : GaugeConfig N → ℂ) (SF : Finset Link)
    (hLocF : ∀ U V : GaugeConfig N, (∀ l ∈ SF, U l = V l) → F U = F V)
    (hContF : Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)))
    (hPosF : ∀ l ∈ SF, 0 ≤ l.site 0) (n : ℕ) :
    Continuous (fun U : FiniteBoxConfig N Λ => F (timeShiftConfig n (extendBoxConfig U))) := by
  have heq :
      (fun U : FiniteBoxConfig N Λ => F (timeShiftConfig n (extendBoxConfig U))) =
        (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) ∘ shiftBox n := by
    funext U
    exact hLocF _ _ fun l hl => timeShiftConfig_extendBoxConfig_eq_shiftBox n U (hPosF l hl)
  rw [heq]
  exact hContF.comp (continuous_shiftBox N Λ n)

/-! ## 3. Specialization to `ContinuumYangMillsLimitV2` via Haar Measure Uniqueness -/

/-- Any Borel left-invariant probability measure on `SU(N)` produces the exact same
    `wilsonOSConnectedTwoPoint` value as `SUNHaar.sunHaarMeasure N`. -/
lemma wilsonOSConnectedTwoPoint_eq_canonical {N : ℕ}
    (m : MeasurableSpace (SUN N)) (hBorel : @BorelSpace (SUN N) _ m)
    (μ : @Measure (SUN N) m)
    (hProb : @IsProbabilityMeasure (SUN N) m μ)
    (hLeft : @Measure.IsMulLeftInvariant (SUN N) m _ μ)
    (β : ℝ) (Λ : SymmetricBox) (F G : GaugeConfig N → ℂ) :
    @wilsonOSConnectedTwoPoint N m μ β Λ F G =
      @wilsonOSConnectedTwoPoint N (SUNHaar.instMeasurableSpaceSUN N)
        (SUNHaar.sunHaarMeasure N) β Λ F G := by
  have hm : m = SUNHaar.instMeasurableSpaceSUN N := hBorel.measurable_eq
  subst hm
  have hμ : μ = SUNHaar.sunHaarMeasure N :=
    @SUNHaar.sunHaarMeasure_unique N μ hProb hLeft
  rw [hμ]

/-- Unconditional connected OS reflection positivity for every `ContinuumYangMillsLimitV2`,
    every local observable `O : L.LocalObs`, and every scale index `k : ℕ`. -/
theorem v2_limit_os_connected_nonneg {N : ℕ} (L : ContinuumYangMillsLimitV2 N)
    (O : L.LocalObs) (k : ℕ) :
    0 ≤ @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
      (L.evalObs k O) (L.evalObs k O) := by
  rw [wilsonOSConnectedTwoPoint_eq_canonical L.mSUN L.hBorel L.μHaar L.hProb L.hLeft]
  exact wilsonOSConnectedTwoPoint_self_nonneg (L.beta k) (L.box k)
    (L.evalObs k O) (L.support k O)
    (L.evalObs_local k O) (L.evalObs_continuous k O) (L.support_posTime k O)

/-- Forward Euclidean time-shift continuity for every observable `L.evalObs k O` of a
    `ContinuumYangMillsLimitV2`. -/
theorem v2_limit_evalObs_timeShift_continuous {N : ℕ} (L : ContinuumYangMillsLimitV2 N)
    (O : L.LocalObs) (k n : ℕ) :
    Continuous (fun U : FiniteBoxConfig N (L.box k) =>
      L.evalObs k O (timeShiftConfig n (extendBoxConfig U))) :=
  continuous_timeShift_extendBoxConfig (L.evalObs k O) (L.support k O)
    (L.evalObs_local k O) (L.evalObs_continuous k O) (L.support_posTime k O) n

/-! ## 4. Spatial-Boundary-Straddling Temporal Plaquette Witness (Target 4(b)) -/

/-- Explicit temporal plaquette `⟨(0, Λ.Ls, 0, 0), 0, 1⟩` straddling the spatial boundary
    `x₁ = Λ.Ls` of `Λ`. -/
def boundaryStraddlingPlaquette (Λ : SymmetricBox) : Plaquette :=
  ⟨fun μ => if μ = 1 then (Λ.Ls : ℤ) else 0, 0, 1, by decide⟩

/-- Gauge-invariant, continuous, positive-time observable `F(U) = ‖Tr(U_{p_t})‖²` on the
    spatial-boundary-straddling temporal plaquette. -/
def boundaryStraddlingObs (N : ℕ) (Λ : SymmetricBox) (U : GaugeConfig N) : ℂ :=
  ((‖Matrix.trace (plaquetteHolonomy U (boundaryStraddlingPlaquette Λ)).1‖ ^ 2 : ℝ) : ℂ)

/-- The single temporal link `l₀ = ⟨(0, Λ.Ls, 0, 0), 0⟩` of `boundaryStraddlingPlaquette Λ`
    that lies inside `Λ.boxLinks`. -/
def boundaryStraddlingLink (Λ : SymmetricBox) : Link :=
  ⟨(boundaryStraddlingPlaquette Λ).site, 0⟩

/-- Local gauge covariance of elementary plaquette holonomies. -/
lemma plaquetteHolonomy_gaugeAct {N : ℕ} (g : GaugeTransform N) (U : GaugeConfig N)
    (p : Plaquette) :
    plaquetteHolonomy (gaugeAct g U) p = g p.site * plaquetteHolonomy U p * (g p.site)⁻¹ := by
  have hcomm : shiftSite (shiftSite p.site p.dir2) p.dir1 =
      shiftSite (shiftSite p.site p.dir1) p.dir2 :=
    LatticeOSTransfer.shiftSite_comm p.site p.dir2 p.dir1
  simp only [plaquetteHolonomy, gaugeAct, mul_inv_rev, inv_inv, hcomm, mul_assoc]
  group

/-- The trace of any plaquette holonomy is invariant under arbitrary 4D local gauge
    transformations. -/
lemma trace_plaquetteHolonomy_gaugeAct {N : ℕ} (g : GaugeTransform N) (U : GaugeConfig N)
    (p : Plaquette) :
    Matrix.trace (plaquetteHolonomy (gaugeAct g U) p).1 =
      Matrix.trace (plaquetteHolonomy U p).1 := by
  rw [plaquetteHolonomy_gaugeAct]
  have h := LatticeOSTransfer.trace_conj (g p.site)⁻¹ (plaquetteHolonomy U p)
  simpa only [inv_inv] using h

/-- `boundaryStraddlingObs` is strictly invariant under all 4D local gauge transformations. -/
theorem boundaryStraddlingObs_gaugeInv (N : ℕ) (Λ : SymmetricBox)
    (g : GaugeTransform N) (U : GaugeConfig N) :
    boundaryStraddlingObs N Λ (gaugeAct g U) = boundaryStraddlingObs N Λ U := by
  unfold boundaryStraddlingObs
  rw [trace_plaquetteHolonomy_gaugeAct]

lemma boundaryStraddlingLink_mem_boxLinks (Λ : SymmetricBox) :
    boundaryStraddlingLink Λ ∈ Λ.boxLinks := by
  rw [LatticeOSTransfer.mem_boxLinks_iff]
  have hLt : 1 ≤ Λ.Lt := Λ.hLt
  constructor
  · rw [LatticeOSTransfer.mem_boxSites_iff]
    intro μ
    fin_cases μ <;>
      simp [boundaryStraddlingLink, boundaryStraddlingPlaquette, Finset.mem_Icc]
  · rw [LatticeOSTransfer.mem_boxSites_iff]
    intro μ
    fin_cases μ <;>
      simp [boundaryStraddlingLink, boundaryStraddlingPlaquette, shiftSite, unitStep,
        Finset.mem_Icc]
    omega

lemma boundaryStraddling_other_links_not_mem (Λ : SymmetricBox) :
    let p := boundaryStraddlingPlaquette Λ
    (⟨shiftSite p.site p.dir1, p.dir2⟩ : Link) ∉ Λ.boxLinks ∧
    (⟨shiftSite p.site p.dir2, p.dir1⟩ : Link) ∉ Λ.boxLinks ∧
    (⟨p.site, p.dir2⟩ : Link) ∉ Λ.boxLinks := by
  intro p
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    have h2 := ((LatticeOSTransfer.mem_boxLinks_iff Λ _).mp hmem).2
    have hcoord := (LatticeOSTransfer.mem_boxSites_iff Λ _).mp h2 1
    simp [p, boundaryStraddlingPlaquette, shiftSite, unitStep, Finset.mem_Icc] at hcoord
  · intro hmem
    have h1 := ((LatticeOSTransfer.mem_boxLinks_iff Λ _).mp hmem).1
    have hcoord := (LatticeOSTransfer.mem_boxSites_iff Λ _).mp h1 1
    simp [p, boundaryStraddlingPlaquette, shiftSite, unitStep, Finset.mem_Icc] at hcoord
  · intro hmem
    have h2 := ((LatticeOSTransfer.mem_boxLinks_iff Λ _).mp hmem).2
    have hcoord := (LatticeOSTransfer.mem_boxSites_iff Λ _).mp h2 1
    simp [p, boundaryStraddlingPlaquette, shiftSite, unitStep, Finset.mem_Icc] at hcoord

/-- On `extendBoxConfig U`, only the single temporal link `boundaryStraddlingLink Λ` lies
    inside `Λ.boxLinks`, so the plaquette holonomy collapses to `U ⟨boundaryStraddlingLink Λ, _⟩`. -/
lemma plaquetteHolonomy_extendBoxConfig_boundaryStraddling {N : ℕ} (Λ : SymmetricBox)
    (U : FiniteBoxConfig N Λ) :
    plaquetteHolonomy (extendBoxConfig U) (boundaryStraddlingPlaquette Λ) =
      U ⟨boundaryStraddlingLink Λ, boundaryStraddlingLink_mem_boxLinks Λ⟩ := by
  obtain ⟨h2, h3, h4⟩ := boundaryStraddling_other_links_not_mem Λ
  have h1 : (⟨(boundaryStraddlingPlaquette Λ).site, (boundaryStraddlingPlaquette Λ).dir1⟩ : Link) =
      boundaryStraddlingLink Λ := rfl
  have h1mem : boundaryStraddlingLink Λ ∈ Λ.boxLinks := boundaryStraddlingLink_mem_boxLinks Λ
  unfold plaquetteHolonomy
  rw [h1]
  simp only [extendBoxConfig, h1mem, h2, h3, h4, ↓reduceDIte, inv_one, mul_one]

/-- `boundaryStraddlingObs` is continuous on `FiniteBoxConfig N Λ`. -/
theorem boundaryStraddlingObs_continuous (N : ℕ) (Λ : SymmetricBox) :
    Continuous (fun U : FiniteBoxConfig N Λ => boundaryStraddlingObs N Λ (extendBoxConfig U)) := by
  have heq :
      (fun U : FiniteBoxConfig N Λ => boundaryStraddlingObs N Λ (extendBoxConfig U)) =
        fun U => ((‖Matrix.trace (U ⟨boundaryStraddlingLink Λ,
          boundaryStraddlingLink_mem_boxLinks Λ⟩).1‖ ^ 2 : ℝ) : ℂ) := by
    funext U
    unfold boundaryStraddlingObs
    rw [plaquetteHolonomy_extendBoxConfig_boundaryStraddling]
  rw [heq]
  exact Complex.continuous_ofReal.comp
    ((((CharacterExpansion.continuous_trace_sun N).comp
      (continuous_apply
        (⟨boundaryStraddlingLink Λ, boundaryStraddlingLink_mem_boxLinks Λ⟩ : Λ.boxLinks))).norm).pow 2)

/-- `boundaryStraddlingObs` is locally supported on the four links of `p_t`, all with
    time coordinate in `{0, 1}`. -/
theorem boundaryStraddlingObs_local_posTime (N : ℕ) (Λ : SymmetricBox) :
    ∃ S : Finset Link,
      (∀ U V : GaugeConfig N, (∀ l ∈ S, U l = V l) →
        boundaryStraddlingObs N Λ U = boundaryStraddlingObs N Λ V) ∧
      (∀ l ∈ S, 0 ≤ l.site 0 ∧ l.site 0 ≤ 1) := by
  let p := boundaryStraddlingPlaquette Λ
  let S : Finset Link :=
    {⟨p.site, p.dir1⟩, ⟨shiftSite p.site p.dir1, p.dir2⟩,
     ⟨shiftSite p.site p.dir2, p.dir1⟩, ⟨p.site, p.dir2⟩}
  refine ⟨S, ?_, ?_⟩
  · intro U V hUV
    unfold boundaryStraddlingObs plaquetteHolonomy
    have e1 : U ⟨p.site, p.dir1⟩ = V ⟨p.site, p.dir1⟩ := hUV _ (by simp [S])
    have e2 : U ⟨shiftSite p.site p.dir1, p.dir2⟩ = V ⟨shiftSite p.site p.dir1, p.dir2⟩ :=
      hUV _ (by simp [S])
    have e3 : U ⟨shiftSite p.site p.dir2, p.dir1⟩ = V ⟨shiftSite p.site p.dir2, p.dir1⟩ :=
      hUV _ (by simp [S])
    have e4 : U ⟨p.site, p.dir2⟩ = V ⟨p.site, p.dir2⟩ := hUV _ (by simp [S])
    rw [e1, e2, e3, e4]
  · intro l hl
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;>
      simp [p, boundaryStraddlingPlaquette, shiftSite, unitStep]

/-- On every temporal-gauge configuration `MultiSlabTransfer.temporalGaugeBoxConfig Λ S`,
    `boundaryStraddlingObs` evaluates identically to `(N : ℂ) ^ 2`. -/
theorem boundaryStraddlingObs_temporalGaugeBoxConfig (N : ℕ) (Λ : SymmetricBox)
    (S : MultiSlabTransfer.MultiSliceConfig N Λ) :
    boundaryStraddlingObs N Λ
        (extendBoxConfig (MultiSlabTransfer.temporalGaugeBoxConfig Λ S)) =
      ((N : ℂ) ^ 2) := by
  have htemp :
      extendBoxConfig (MultiSlabTransfer.temporalGaugeBoxConfig Λ S) (boundaryStraddlingLink Λ) = 1 :=
    MultiSlabTransfer.temporalGaugeBoxConfig_temporal Λ S (boundaryStraddlingLink Λ) rfl
  have hlink :
      MultiSlabTransfer.temporalGaugeBoxConfig Λ S
        ⟨boundaryStraddlingLink Λ, boundaryStraddlingLink_mem_boxLinks Λ⟩ = 1 := by
    simpa [extendBoxConfig, boundaryStraddlingLink_mem_boxLinks Λ] using htemp
  unfold boundaryStraddlingObs
  rw [plaquetteHolonomy_extendBoxConfig_boundaryStraddling, hlink]
  have htr : Matrix.trace (1 : SUN N).1 = (N : ℂ) := by
    change Matrix.trace (1 : Matrix (Fin N) (Fin N) ℂ) = (N : ℂ)
    simp
  rw [htr, Complex.norm_natCast]
  push_cast
  rfl

/-- Local gauge transformation supported on a single site `x₀`. -/
def singleSiteGauge {N : ℕ} (x₀ : Site) (h : SUN N) : GaugeTransform N :=
  fun x => if x = x₀ then h else 1

/-- Finite-box local gauge transformation as a measurable equivalence. -/
def finiteGaugeActEquiv (N : ℕ) (Λ : Finset Link) (g : GaugeTransform N) :
    SUNHaar.FiniteGaugeConfig N Λ ≃ᵐ SUNHaar.FiniteGaugeConfig N Λ where
  toFun := SUNHaar.finiteGaugeAct g
  invFun := SUNHaar.finiteGaugeAct (fun x => (g x)⁻¹)
  left_inv U := by
    funext l
    simp [SUNHaar.finiteGaugeAct, mul_assoc]
  right_inv U := by
    funext l
    simp [SUNHaar.finiteGaugeAct, mul_assoc]
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro l
    exact ((continuous_const.mul (continuous_apply l)).mul continuous_const).measurable
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro l
    exact ((continuous_const.mul (continuous_apply l)).mul continuous_const).measurable

/-- Right multiplication on `SUN N` as a measurable equivalence. -/
def sunMulRightEquiv (N : ℕ) (u : SUN N) : SUN N ≃ᵐ SUN N where
  toFun h := h * u
  invFun h := h * u⁻¹
  left_inv h := by simp [mul_assoc]
  right_inv h := by simp [mul_assoc]
  measurable_toFun := (continuous_mul_const u).measurable
  measurable_invFun := (continuous_mul_const u⁻¹).measurable

lemma ofReal_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]

/-- Exact finite-volume Wilson Gibbs expectation `E_{Λ, β}[‖Tr(U_{p_t})‖²] = 1` for `N ≥ 2`
    and every `β : ℝ`, `Λ : SymmetricBox` (via single-site Haar gauge averaging at
    `(0, Λ.Ls, 0, 0)` and `CharacterExpansion.integral_trace_mul_star_sun_eq_one`). -/
theorem boundaryStraddlingObs_boxWilsonExpectation_eq_one {N : ℕ} (hN : 2 ≤ N)
    (β : ℝ) (Λ : SymmetricBox) :
    boxWilsonExpectation (SUNHaar.sunHaarMeasure N) β Λ (boundaryStraddlingObs N Λ) = 1 := by
  let x₀ : Site := (boundaryStraddlingPlaquette Λ).site
  let l₀ : Λ.boxLinks := ⟨boundaryStraddlingLink Λ, boundaryStraddlingLink_mem_boxLinks Λ⟩
  have hshift_ne : shiftSite x₀ 0 ≠ x₀ := by
    intro h
    have h0 := congrFun h 0
    simp [shiftSite, unitStep] at h0
  have hshift_eq : ∀ (h : SUN N) (U : FiniteBoxConfig N Λ),
      boxWilsonWeight β Λ (SUNHaar.finiteGaugeAct (singleSiteGauge x₀ h) U) =
        boxWilsonWeight β Λ U :=
    fun h U => MultiSlabTransfer.boxWilsonWeight_finiteGaugeAct β Λ (singleSiteGauge x₀ h) U
  have hlink_act : ∀ (h : SUN N) (U : FiniteBoxConfig N Λ),
      SUNHaar.finiteGaugeAct (singleSiteGauge x₀ h) U l₀ = h * U l₀ := by
    intro h U
    change singleSiteGauge x₀ h x₀ * U l₀ * (singleSiteGauge x₀ h (shiftSite x₀ 0))⁻¹ = h * U l₀
    simp [singleSiteGauge, hshift_ne]
  have hnum_eq : ∀ h : SUN N,
      (∫ U : FiniteBoxConfig N Λ,
          (boxWilsonWeight β Λ U : ℂ) * boundaryStraddlingObs N Λ (extendBoxConfig U)
          ∂(LatticeOSTransfer.boxHaar N Λ)) =
        ∫ U : FiniteBoxConfig N Λ,
          (boxWilsonWeight β Λ U : ℂ) * ((‖Matrix.trace (h * U l₀).1‖ ^ 2 : ℝ) : ℂ)
          ∂(LatticeOSTransfer.boxHaar N Λ) := by
    intro h
    have hmp := SUNHaar.measurePreserving_finiteGaugeAct N Λ.boxLinks (singleSiteGauge x₀ h)
    have hcomp := hmp.integral_comp
      (finiteGaugeActEquiv N Λ.boxLinks (singleSiteGauge x₀ h)).measurableEmbedding
      (fun U : FiniteBoxConfig N Λ =>
        (boxWilsonWeight β Λ U : ℂ) * boundaryStraddlingObs N Λ (extendBoxConfig U))
    dsimp only [SUNHaar.finiteLatticeHaarMeasure] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    change (boxWilsonWeight β Λ (SUNHaar.finiteGaugeAct (singleSiteGauge x₀ h) U) : ℂ) *
        boundaryStraddlingObs N Λ (extendBoxConfig (SUNHaar.finiteGaugeAct (singleSiteGauge x₀ h) U)) = _
    rw [hshift_eq h U]
    unfold boundaryStraddlingObs
    rw [plaquetteHolonomy_extendBoxConfig_boundaryStraddling, hlink_act h U]
  have hprod_cont : Continuous (fun p : SUN N × FiniteBoxConfig N Λ =>
      (boxWilsonWeight β Λ p.2 : ℂ) * ((‖Matrix.trace (p.1 * p.2 l₀).1‖ ^ 2 : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.comp (LatticeOSTransfer.continuous_boxWilsonWeight β Λ)).comp
      continuous_snd).mul
      (Complex.continuous_ofReal.comp
        ((((CharacterExpansion.continuous_trace_sun N).comp
          (continuous_fst.mul ((continuous_apply l₀).comp continuous_snd))).norm).pow 2))
  have hprod_int : Integrable (Function.uncurry fun (h : SUN N) (U : FiniteBoxConfig N Λ) =>
      (boxWilsonWeight β Λ U : ℂ) * ((‖Matrix.trace (h * U l₀).1‖ ^ 2 : ℝ) : ℂ))
      ((SUNHaar.sunHaarMeasure N).prod (LatticeOSTransfer.boxHaar N Λ)) :=
    hprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinner : ∀ u : SUN N,
      ∫ h : SUN N, ((‖Matrix.trace (h * u).1‖ ^ 2 : ℝ) : ℂ) ∂(SUNHaar.sunHaarMeasure N) = 1 := by
    intro u
    have hcomp := (MeasureTheory.measurePreserving_mul_right (SUNHaar.sunHaarMeasure N) u).integral_comp
      (sunMulRightEquiv N u).measurableEmbedding
      (fun h : SUN N => ((‖Matrix.trace h.1‖ ^ 2 : ℝ) : ℂ))
    change ∫ h : SUN N, ((‖Matrix.trace (h * u).1‖ ^ 2 : ℝ) : ℂ) ∂(SUNHaar.sunHaarMeasure N) = 1
    rw [hcomp]
    simp_rw [ofReal_norm_sq_eq_mul_star]
    exact CharacterExpansion.integral_trace_mul_star_sun_eq_one hN
  have hnum :
      (∫ U : FiniteBoxConfig N Λ,
          (boxWilsonWeight β Λ U : ℂ) * boundaryStraddlingObs N Λ (extendBoxConfig U)
          ∂(LatticeOSTransfer.boxHaar N Λ)) =
        (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ) := by
    calc (∫ U : FiniteBoxConfig N Λ,
            (boxWilsonWeight β Λ U : ℂ) * boundaryStraddlingObs N Λ (extendBoxConfig U)
            ∂(LatticeOSTransfer.boxHaar N Λ))
        = ∫ _h : SUN N, (∫ U : FiniteBoxConfig N Λ,
            (boxWilsonWeight β Λ U : ℂ) * boundaryStraddlingObs N Λ (extendBoxConfig U)
            ∂(LatticeOSTransfer.boxHaar N Λ)) ∂(SUNHaar.sunHaarMeasure N) := by
          simp [integral_const]
      _ = ∫ h : SUN N, ∫ U : FiniteBoxConfig N Λ,
            (boxWilsonWeight β Λ U : ℂ) * ((‖Matrix.trace (h * U l₀).1‖ ^ 2 : ℝ) : ℂ)
            ∂(LatticeOSTransfer.boxHaar N Λ) ∂(SUNHaar.sunHaarMeasure N) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun h => hnum_eq h)
      _ = ∫ U : FiniteBoxConfig N Λ, ∫ h : SUN N,
            (boxWilsonWeight β Λ U : ℂ) * ((‖Matrix.trace (h * U l₀).1‖ ^ 2 : ℝ) : ℂ)
            ∂(SUNHaar.sunHaarMeasure N) ∂(LatticeOSTransfer.boxHaar N Λ) :=
          integral_integral_swap hprod_int
      _ = ∫ U : FiniteBoxConfig N Λ, (boxWilsonWeight β Λ U : ℂ)
            ∂(LatticeOSTransfer.boxHaar N Λ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          dsimp only
          rw [integral_const_mul, hinner (U l₀), mul_one]
      _ = (boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ) := integral_ofReal
  unfold boxWilsonExpectation
  change ((boxWilsonPartitionFn (SUNHaar.sunHaarMeasure N) β Λ : ℂ))⁻¹ *
      (∫ U : FiniteBoxConfig N Λ,
        (boxWilsonWeight β Λ U : ℂ) * boundaryStraddlingObs N Λ (extendBoxConfig U)
        ∂(LatticeOSTransfer.boxHaar N Λ)) = 1
  rw [hnum]
  exact inv_mul_cancel₀
    (Complex.ofReal_ne_zero.mpr (LatticeOSTransfer.boxWilsonPartitionFn_pos N β Λ).ne')

/-! ## 5. Gap YM-W502 Canonical Statement & Proof -/

/-- **Gap YM-W502 — Unconditional V2 OS Reflection Positivity & Spatial-Boundary Axial-Gauge Audit**:
    1. For every `N : ℕ`, `β : ℝ`, `Λ : SymmetricBox`, and any complex positive-time local
       box-continuous observables `F, G` (even with temporal links at `x₀ = 0` or support
       extending outside `Λ.boxLinks`):
       - `0 ≤ wilsonOSConnectedTwoPoint (sunHaarMeasure N) β Λ F F`;
       - the connected OS pairing at `G = F` has imaginary part `0`;
       - OS Cauchy–Schwarz `(S₂ᶜ(F, G))² ≤ S₂ᶜ(F, F) · S₂ᶜ(G, G)` holds unconditionally;
       - `U ↦ F (timeShiftConfig n (extendBoxConfig U))` is continuous for every `n : ℕ`.
    2. For every `L : ContinuumYangMillsLimitV2 N`, `O : L.LocalObs`, and `k : ℕ`,
       `0 ≤ wilsonOSConnectedTwoPoint L.μHaar (L.beta k) (L.box k) (L.evalObs k O) (L.evalObs k O)`
       and every forward time shift of `L.evalObs k O` is box-continuous.
    3. For every `N ≥ 2`, `β : ℝ`, and `Λ : SymmetricBox`, the explicit spatial-boundary-straddling
       temporal plaquette observable `F(U) = ‖Tr(U_{p_t})‖²` on `p_t = ⟨(0, Λ.Ls, 0, 0), 0, 1⟩`
       is 4D gauge-invariant, box-continuous, and positive-time local (`0 ≤ l.site 0 ≤ 1`), yet
       has exact Wilson Gibbs expectation `1` while evaluating identically to `(N : ℂ) ^ 2`
       (`4 ≤ N ^ 2`, `(N : ℂ) ^ 2 ≠ 1`) on every temporal-gauge configuration
       `MultiSlabTransfer.temporalGaugeBoxConfig Λ S`. -/
def Stmt_WilsonOSConnectedReflectionPositivity : Prop :=
  (∀ (N : ℕ) (β : ℝ) (Λ : SymmetricBox) (F G : GaugeConfig N → ℂ) (SF SG : Finset Link),
    (∀ U V : GaugeConfig N, (∀ l ∈ SF, U l = V l) → F U = F V) →
    (∀ U V : GaugeConfig N, (∀ l ∈ SG, U l = V l) → G U = G V) →
    Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) →
    Continuous (fun U : FiniteBoxConfig N Λ => G (extendBoxConfig U)) →
    (∀ l ∈ SF, 0 ≤ l.site 0) →
    (∀ l ∈ SG, 0 ≤ l.site 0) →
    let μ := YangMillsMassGap.Research.SUNHaar.sunHaarMeasure N
    0 ≤ wilsonOSConnectedTwoPoint μ β Λ F F ∧
    (boxWilsonExpectation μ β Λ (fun U => star (F (timeReflectConfig U)) * F U) -
      star (boxWilsonExpectation μ β Λ (fun U => F (timeReflectConfig U))) *
        boxWilsonExpectation μ β Λ F).im = 0 ∧
    (wilsonOSConnectedTwoPoint μ β Λ F G) ^ 2 ≤
      wilsonOSConnectedTwoPoint μ β Λ F F * wilsonOSConnectedTwoPoint μ β Λ G G ∧
    ∀ n : ℕ, Continuous (fun U : FiniteBoxConfig N Λ => F (timeShiftConfig n (extendBoxConfig U)))) ∧
  (∀ (N : ℕ) (L : ContinuumYangMillsLimitV2 N) (O : L.LocalObs) (k : ℕ),
    0 ≤ @wilsonOSConnectedTwoPoint N L.mSUN L.μHaar (L.beta k) (L.box k)
      (L.evalObs k O) (L.evalObs k O) ∧
    ∀ n : ℕ, Continuous (fun U : FiniteBoxConfig N (L.box k) =>
      L.evalObs k O (timeShiftConfig n (extendBoxConfig U)))) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ) (Λ : SymmetricBox),
    let p_t : Plaquette := ⟨fun μ => if μ = 1 then (Λ.Ls : ℤ) else 0, 0, 1, by decide⟩
    let F : GaugeConfig N → ℂ :=
      fun U => ((‖Matrix.trace (plaquetteHolonomy U p_t).1‖ ^ 2 : ℝ) : ℂ)
    (∀ g U, F (gaugeAct g U) = F U) ∧
    Continuous (fun U : FiniteBoxConfig N Λ => F (extendBoxConfig U)) ∧
    (∃ S : Finset Link,
      (∀ U V : GaugeConfig N, (∀ l ∈ S, U l = V l) → F U = F V) ∧
      (∀ l ∈ S, 0 ≤ l.site 0 ∧ l.site 0 ≤ 1)) ∧
    boxWilsonExpectation (YangMillsMassGap.Research.SUNHaar.sunHaarMeasure N) β Λ F = 1 ∧
    (∀ S : YangMillsMassGap.Research.MultiSlabTransfer.MultiSliceConfig N Λ,
      F (extendBoxConfig (YangMillsMassGap.Research.MultiSlabTransfer.temporalGaugeBoxConfig Λ S)) =
        ((N : ℂ) ^ 2)) ∧
    4 ≤ N ^ 2 ∧ ((N : ℂ) ^ 2) ≠ 1)

/-- Complete proof of **Gap YM-W502** (`Stmt_WilsonOSConnectedReflectionPositivity`). -/
theorem wilson_os_connected_reflection_positivity :
    Stmt_WilsonOSConnectedReflectionPositivity := by
  refine ⟨?_, ?_, ?_⟩
  · intro N β Λ F G SF SG hLocF hLocG hContF hContG hPosF hPosG
    refine ⟨wilsonOSConnectedTwoPoint_self_nonneg β Λ F SF hLocF hContF hPosF,
      wilsonOSConnectedPairing_self_im_eq_zero β Λ F SF hLocF hContF hPosF,
      wilsonOSConnectedTwoPoint_cauchy_schwarz β Λ F G SF SG hLocF hLocG hContF hContG hPosF hPosG,
      fun n => continuous_timeShift_extendBoxConfig F SF hLocF hContF hPosF n⟩
  · intro N L O k
    exact ⟨v2_limit_os_connected_nonneg L O k,
      fun n => v2_limit_evalObs_timeShift_continuous L O k n⟩
  · intro N hN β Λ
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    have hne : ((N : ℂ) ^ 2) ≠ 1 := by
      intro h
      have hnat : ((N ^ 2 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        simpa [Nat.cast_pow, Nat.cast_one] using h
      have heq : N ^ 2 = 1 := Nat.cast_injective hnat
      omega
    exact ⟨boundaryStraddlingObs_gaugeInv N Λ,
      boundaryStraddlingObs_continuous N Λ,
      boundaryStraddlingObs_local_posTime N Λ,
      boundaryStraddlingObs_boxWilsonExpectation_eq_one hN β Λ,
      boundaryStraddlingObs_temporalGaugeBoxConfig N Λ,
      h4, hne⟩

end YangMillsMassGap.Research.V2SpecAudit
