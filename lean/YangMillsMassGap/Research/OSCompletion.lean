import YangMillsMassGap.Defs
import YangMillsMassGap.Research.LatticeRP
import YangMillsMassGap.Research.OSTransferMatrix
import YangMillsMassGap.Research.SUNHaar
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential

/-!
# Complete Osterwalder–Schrader Hilbert Space, Continuous Transfer Contraction,
# and Full-Exponential Multi-Plaquette `SU(N)` Wilson Reflection Positivity

This module resolves three foundational analytic gaps in the Osterwalder–Schrader (OS)
reconstruction for 4D `SU(N)` Wilson lattice gauge theory:

1. **Continuous-Observable OS Forms (`ContinuousOSForm`)**:
   Defining the OS sesquilinear pairing on the `ℂ`-algebra `C(X, ℂ)` of continuous observables
   over a compact configuration space `X` eliminates Bochner non-integrability obstructions:
   every observable in `C(X, ℂ)` is bounded and Borel-integrable against any finite measure.

2. **True Complete OS Hilbert Space & Bounded Transfer Contraction (`YM-OSC01`)**:
   Starting from any `ContinuousOSForm X` and any reflection-symmetric, OS-positive,
   moment-bounded `ℂ`-linear shift `τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ)`, we construct:
   - the metric completion `H = UniformSpace.Completion (C(X, ℂ) ⧸ N)` carrying genuine
     `[NormedAddCommGroup H]`, `[InnerProductSpace ℂ H]`, and `[CompleteSpace H]`,
   - the canonical `ℂ`-linear embedding `ι : C(X, ℂ) →ₗ[ℂ] H` with `DenseRange ι`,
     `inner ℂ (ι F) (ι G) = R.B F G`, and `ι F = 0 ↔ (R.B F F).re = 0`,
   - the continuous linear contraction `T : H →L[ℂ] H` extending `ι F ↦ ι (τ F)`,
     proved self-adjoint, positive, and contractive (`‖T v‖ ≤ ‖v‖`) on all of `H`.

3. **Full-Exponential Multi-Plaquette `SU(N)` Wilson Reflection Positivity (`YM-OSC02`)**:
   Using `LatticeRP` factorized Taylor truncations and Lebesgue's Dominated Convergence
   Theorem (`MeasureTheory.tendsto_integral_of_dominated_convergence`), we prove reflection
   positivity and reality for the **full exponential** multi-plaquette Wilson crossing weight
     `K_exp(x, y) = exp((β / N) ∑_{i ∈ s} Re Tr(U_i(x)⁻¹ U_i(y)))`
   on any compact second-countable Borel space `(X, μ)` with finite measure `μ` — in particular
   `FiniteBoxConfig N Λ` with the `SU(N)` product Haar measure — and instantiate a concrete,
   non-degenerate `ContinuousOSForm X` from the exact Bochner integral.
-/

noncomputable section

open scoped BigOperators ComplexConjugate
open MeasureTheory Filter Topology

namespace YangMillsMassGap.Research.OSCompletion

open YangMillsMassGap
open YangMillsMassGap.Research

/-! ## 1. Osterwalder–Schrader Reflection-Positive Forms on `C(X, ℂ)` -/

/-- An Osterwalder–Schrader reflection-positive sesquilinear pairing `B(F, G) = ⟨Θ F, G⟩_OS`
    defined on continuous observables `C(X, ℂ)`. On compact `X`, every element of `C(X, ℂ)`
    is bounded and Borel-integrable, avoiding Bochner non-integrability degeneracies. -/
structure ContinuousOSForm (X : Type*) [TopologicalSpace X] where
  B : C(X, ℂ) → C(X, ℂ) → ℂ
  add_left : ∀ F G H, B (F + G) H = B F H + B G H
  smul_left : ∀ (a : ℂ) F G, B (a • F) G = star a * B F G
  smul_right : ∀ (a : ℂ) F G, B F (a • G) = a * B F G
  conj_symm : ∀ F G, star (B F G) = B G F
  os_pos : ∀ F, 0 ≤ (B F F).re ∧ (B F F).im = 0

section ContinuousOSFormBasic

variable {X : Type*} [TopologicalSpace X] (R : ContinuousOSForm X)

lemma ContinuousOSForm.add_right (F G H : C(X, ℂ)) :
    R.B F (G + H) = R.B F G + R.B F H := by
  have h := congrArg star (R.add_left G H F)
  simpa only [star_add, R.conj_symm] using h

lemma ContinuousOSForm.neg_left (F G : C(X, ℂ)) :
    R.B (-F) G = -R.B F G := by
  have hneg : (-1 : ℂ) • F = -F := by
    ext x
    simp
  have h := R.smul_left (-1 : ℂ) F G
  rw [hneg] at h
  simpa using h

lemma ContinuousOSForm.sub_left (F F' G : C(X, ℂ)) :
    R.B (F - F') G = R.B F G - R.B F' G := by
  rw [sub_eq_add_neg, R.add_left, R.neg_left, ← sub_eq_add_neg]

lemma ContinuousOSForm.sub_right (F G G' : C(X, ℂ)) :
    R.B F (G - G') = R.B F G - R.B F G' := by
  have h := congrArg star (R.sub_left G G' F)
  simpa only [star_sub, R.conj_symm] using h

/-- OS Cauchy–Schwarz inequality for any `ContinuousOSForm X`. -/
theorem ContinuousOSForm.cauchy_schwarz (F G : C(X, ℂ)) :
    ‖R.B F G‖ ^ 2 ≤ (R.B F F).re * (R.B G G).re := by
  set α : ℝ := (R.B F F).re
  set γ : ℝ := (R.B G G).re
  set z : ℂ := R.B F G
  set β : ℝ := ‖z‖ ^ 2
  have hα : 0 ≤ α := (R.os_pos F).1
  have hγ : 0 ≤ γ := (R.os_pos G).1
  have hFF : R.B F F = (α : ℂ) := Complex.ext rfl (R.os_pos F).2
  have hGG : R.B G G = (γ : ℂ) := Complex.ext rfl (R.os_pos G).2
  have hGF : R.B G F = star z := (R.conj_symm F G).symm
  have hquad : ∀ t : ℝ, 0 ≤ α * (t * t) + (-2 * β) * t + (β * γ) := by
    intro t
    let H : C(X, ℂ) := (t : ℂ) • F + (-star z) • G
    have hpos : 0 ≤ (R.B H H).re := (R.os_pos H).1
    have hexpand : R.B H H =
        (t : ℂ) * (t : ℂ) * (α : ℂ) +
        (t : ℂ) * (-star z) * z +
        star (-star z) * (t : ℂ) * star z +
        star (-star z) * (-star z) * (γ : ℂ) := by
      simp only [H, R.add_left, R.add_right, R.smul_left, R.smul_right, hFF, hGG, hGF,
        Complex.star_def, Complex.conj_ofReal]
      ring
    have hz_norm : star z * z = (β : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      simp [β]
    have hz_norm' : z * star z = (β : ℂ) := by
      rw [mul_comm, hz_norm]
    have hval : R.B H H = ((α * (t * t) + (-2 * β) * t + β * γ : ℝ) : ℂ) := by
      rw [hexpand]
      have h1 : (t : ℂ) * (-star z) * z = -((t : ℂ) * (β : ℂ)) := by
        rw [mul_neg, neg_mul, mul_assoc, hz_norm]
      have h2 : star (-star z) * (t : ℂ) * star z = -((t : ℂ) * (β : ℂ)) := by
        rw [star_neg, star_star]
        calc
          -z * (t : ℂ) * star z = -((t : ℂ) * (z * star z)) := by ring
          _ = -((t : ℂ) * (β : ℂ)) := by rw [hz_norm']
      have h3 : star (-star z) * (-star z) * (γ : ℂ) = (β : ℂ) * (γ : ℂ) := by
        rw [star_neg, star_star, neg_mul_neg, hz_norm']
      rw [h1, h2, h3]
      push_cast
      ring
    rw [hval, Complex.ofReal_re] at hpos
    exact hpos
  by_cases hβ : β = 0
  · rw [hβ]
    exact mul_nonneg hα hγ
  · have hβ_pos : 0 < β := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hβ)
    have hdisc : discrim α (-2 * β) (β * γ) ≤ 0 := discrim_le_zero hquad
    simp only [discrim] at hdisc
    nlinarith

theorem ContinuousOSForm.eq_zero_of_norm_zero {F : C(X, ℂ)} (hF : (R.B F F).re = 0)
    (G : C(X, ℂ)) : R.B F G = 0 ∧ R.B G F = 0 := by
  have hcs := R.cauchy_schwarz F G
  rw [hF, zero_mul] at hcs
  have hnorm : ‖R.B F G‖ = 0 := by nlinarith [norm_nonneg (R.B F G)]
  have hFG : R.B F G = 0 := norm_eq_zero.mp hnorm
  refine ⟨hFG, ?_⟩
  rw [← R.conj_symm, hFG, star_zero]

theorem ContinuousOSForm.null_space_add {F G : C(X, ℂ)} (hF : (R.B F F).re = 0)
    (hG : (R.B G G).re = 0) : (R.B (F + G) (F + G)).re = 0 := by
  have hFG := (R.eq_zero_of_norm_zero hF G).1
  have hGF := (R.eq_zero_of_norm_zero hF G).2
  have hFF : R.B F F = 0 := Complex.ext hF (R.os_pos F).2
  have hGG : R.B G G = 0 := Complex.ext hG (R.os_pos G).2
  simp [R.add_left, R.add_right, hFF, hGG, hFG, hGF]

theorem ContinuousOSForm.null_space_smul (a : ℂ) {F : C(X, ℂ)} (hF : (R.B F F).re = 0) :
    (R.B (a • F) (a • F)).re = 0 := by
  have hFF : R.B F F = 0 := Complex.ext hF (R.os_pos F).2
  simp [R.smul_left, R.smul_right, hFF]

end ContinuousOSFormBasic

/-! ## 2. Complete OS Hilbert Space & Continuous Linear Transfer Contraction (`YM-OSC01`) -/

/-- **Gap YM-OSC01 — Complete OS Hilbert Space & Continuous Linear Transfer Contraction**:
    For any topological space `X`, any continuous reflection-positive form `R : ContinuousOSForm X`,
    and any `ℂ`-linear time-shift operator `τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ)` satisfying OS symmetry,
    OS positivity, and uniform moment bounds, there exist:
    (a) a **complete** complex Hilbert space `H` (`[CompleteSpace H]`),
    (b) a `ℂ`-linear embedding `ι : C(X, ℂ) →ₗ[ℂ] H` with `DenseRange ι`, preserving the
        OS inner product and kernel `{F | (R.B F F).re = 0}`, and
    (c) a **continuous linear contraction** `T : H →L[ℂ] H` extending `ι F ↦ ι (τ F)` that is
        self-adjoint, positive, and contractive on all of `H`. -/
def Stmt_OSHilbertCompletionAndCLM : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (R : ContinuousOSForm X)
    (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ)),
    (∀ F G, R.B F (τ G) = R.B (τ F) G) →
    (∀ F, 0 ≤ (R.B F (τ F)).re) →
    (∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ι : C(X, ℂ) →ₗ[ℂ] H) (T : H →L[ℂ] H),
      DenseRange ι ∧
      (∀ F G, inner ℂ (ι F) (ι G) = R.B F G) ∧
      (∀ F, ι F = 0 ↔ (R.B F F).re = 0) ∧
      (∀ F, T (ι F) = ι (τ F)) ∧
      (∀ v w, inner ℂ v (T w) = inner ℂ (T v) w) ∧
      (∀ v, 0 ≤ (inner ℂ v (T v)).re) ∧
      (∀ v, ‖T v‖ ≤ ‖v‖)

section HilbertCompletion

variable {X : Type} [TopologicalSpace X] (R : ContinuousOSForm X)

/-- The OS null space `N = {F ∈ C(X, ℂ) | (R.B F F).re = 0}` as a `ℂ`-submodule. -/
def nullSpace : Submodule ℂ C(X, ℂ) where
  carrier := {F | (R.B F F).re = 0}
  add_mem' := fun hF hG => R.null_space_add hF hG
  zero_mem' := by
    show (R.B 0 0).re = 0
    have hz : (0 : ℂ) • (0 : C(X, ℂ)) = 0 := by
      ext x
      simp
    have h := R.smul_left (0 : ℂ) 0 0
    rw [hz] at h
    simp only [star_zero, zero_mul] at h
    simp [h]
  smul_mem' := fun a _ hF => R.null_space_smul a hF

lemma mem_nullSpace (F : C(X, ℂ)) : F ∈ nullSpace R ↔ (R.B F F).re = 0 := Iff.rfl

/-- The OS pre-Hilbert quotient space `C(X, ℂ) ⧸ N`. -/
def OSPreHilbert : Type := C(X, ℂ) ⧸ nullSpace R

instance instAddCommGroupPre : AddCommGroup (OSPreHilbert R) :=
  inferInstanceAs (AddCommGroup (C(X, ℂ) ⧸ nullSpace R))

instance instModulePre : Module ℂ (OSPreHilbert R) :=
  inferInstanceAs (Module ℂ (C(X, ℂ) ⧸ nullSpace R))

/-- Quotient map `C(X, ℂ) →ₗ[ℂ] OSPreHilbert R`. -/
def osPreQ : C(X, ℂ) →ₗ[ℂ] OSPreHilbert R := (nullSpace R).mkQ

lemma osPreQ_surjective : Function.Surjective (osPreQ R) := (nullSpace R).mkQ_surjective

lemma osPreQ_induction {P : OSPreHilbert R → Prop} (h : ∀ F, P (osPreQ R F))
    (v : OSPreHilbert R) : P v := by
  obtain ⟨F, rfl⟩ := osPreQ_surjective R v
  exact h F

lemma B_congr {F F' G G' : C(X, ℂ)} (hF : F - F' ∈ nullSpace R) (hG : G - G' ∈ nullSpace R) :
    R.B F G = R.B F' G' := by
  have h1 : R.B (F - F') G = 0 := (R.eq_zero_of_norm_zero hF G).1
  have h2 : R.B F' (G - G') = 0 := (R.eq_zero_of_norm_zero hG F').2
  rw [R.sub_left] at h1
  rw [R.sub_right] at h2
  rw [sub_eq_zero] at h1 h2
  rw [h1, h2]

/-- The OS inner product descended to `OSPreHilbert R`. -/
def osPreInner (v w : OSPreHilbert R) : ℂ :=
  Quotient.liftOn₂' v w R.B fun _ _ _ _ hF hG =>
    B_congr R ((Submodule.quotientRel_def (nullSpace R)).1 hF)
      ((Submodule.quotientRel_def (nullSpace R)).1 hG)

lemma osPreInner_mk (F G : C(X, ℂ)) : osPreInner R (osPreQ R F) (osPreQ R G) = R.B F G := rfl

instance instCorePre : InnerProductSpace.Core ℂ (OSPreHilbert R) where
  inner := osPreInner R
  conj_inner_symm v w := by
    induction v using osPreQ_induction R with | h F => ?_
    induction w using osPreQ_induction R with | h G => ?_
    show star (osPreInner R (osPreQ R G) (osPreQ R F)) = osPreInner R (osPreQ R F) (osPreQ R G)
    rw [osPreInner_mk, osPreInner_mk, R.conj_symm]
  re_inner_nonneg v := by
    induction v using osPreQ_induction R with | h F => ?_
    show 0 ≤ (osPreInner R (osPreQ R F) (osPreQ R F)).re
    rw [osPreInner_mk]
    exact (R.os_pos F).1
  add_left u v w := by
    induction u using osPreQ_induction R with | h F => ?_
    induction v using osPreQ_induction R with | h G => ?_
    induction w using osPreQ_induction R with | h K => ?_
    show osPreInner R (osPreQ R F + osPreQ R G) (osPreQ R K) = _
    rw [← map_add]
    show osPreInner R (osPreQ R (F + G)) (osPreQ R K) =
      osPreInner R (osPreQ R F) (osPreQ R K) + osPreInner R (osPreQ R G) (osPreQ R K)
    rw [osPreInner_mk, osPreInner_mk, osPreInner_mk, R.add_left]
  smul_left v w a := by
    induction v using osPreQ_induction R with | h F => ?_
    induction w using osPreQ_induction R with | h G => ?_
    show osPreInner R (a • osPreQ R F) (osPreQ R G) = _
    rw [← map_smul]
    show osPreInner R (osPreQ R (a • F)) (osPreQ R G) =
      conj a * osPreInner R (osPreQ R F) (osPreQ R G)
    rw [osPreInner_mk, osPreInner_mk, R.smul_left]
    rfl
  definite v := by
    induction v using osPreQ_induction R with | h F => ?_
    intro hv
    change osPreInner R (osPreQ R F) (osPreQ R F) = 0 at hv
    rw [osPreInner_mk] at hv
    show (nullSpace R).mkQ F = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_nullSpace, hv]
    rfl

instance instNormedPre : NormedAddCommGroup (OSPreHilbert R) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := instCorePre R)

instance instInnerPre : InnerProductSpace ℂ (OSPreHilbert R) :=
  InnerProductSpace.ofCore (instCorePre R).toCore

lemma inner_osPreQ (F G : C(X, ℂ)) : inner ℂ (osPreQ R F) (osPreQ R G) = R.B F G := rfl

lemma osPreQ_eq_zero_iff (F : C(X, ℂ)) : osPreQ R F = 0 ↔ (R.B F F).re = 0 := by
  show (nullSpace R).mkQ F = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_nullSpace]

/-- The **complete** Osterwalder–Schrader physical Hilbert space
    `H_OS = UniformSpace.Completion (C(X, ℂ) ⧸ N)`. -/
abbrev OSHilbert : Type := UniformSpace.Completion (OSPreHilbert R)

/-- The canonical `ℂ`-linear embedding `ι : C(X, ℂ) →ₗ[ℂ] OSHilbert R`. -/
def osEmbed : C(X, ℂ) →ₗ[ℂ] OSHilbert R :=
  ((UniformSpace.Completion.toComplL : OSPreHilbert R →L[ℂ] OSHilbert R).toLinearMap).comp
    (osPreQ R)

lemma osEmbed_apply (F : C(X, ℂ)) :
    osEmbed R F = (osPreQ R F : UniformSpace.Completion (OSPreHilbert R)) := rfl

lemma denseRange_osEmbed : DenseRange (osEmbed R) := by
  have hrange : Set.range (osEmbed R) =
      Set.range ((↑) : OSPreHilbert R → UniformSpace.Completion (OSPreHilbert R)) := by
    ext x
    constructor
    · rintro ⟨F, rfl⟩
      exact ⟨osPreQ R F, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨F, rfl⟩ := osPreQ_surjective R v
      exact ⟨F, rfl⟩
  change Dense (Set.range (osEmbed R))
  rw [hrange]
  exact UniformSpace.Completion.denseRange_coe

lemma inner_osEmbed (F G : C(X, ℂ)) :
    inner ℂ (osEmbed R F) (osEmbed R G) = R.B F G := by
  rw [osEmbed_apply, osEmbed_apply, UniformSpace.Completion.inner_coe, inner_osPreQ]

lemma osEmbed_eq_zero_iff (F : C(X, ℂ)) :
    osEmbed R F = 0 ↔ (R.B F F).re = 0 := by
  rw [osEmbed_apply, ← UniformSpace.Completion.coe_zero]
  constructor
  · intro h
    have hv : osPreQ R F = 0 := UniformSpace.Completion.coe_injective (OSPreHilbert R) h
    exact (osPreQ_eq_zero_iff R F).mp hv
  · intro h
    have hv : osPreQ R F = 0 := (osPreQ_eq_zero_iff R F).mpr h
    rw [hv]

/-! ### Transfer Operator on the Pre-Hilbert Space & Continuous Extension to `OSHilbert R` -/

lemma nullSpace_le_comap (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G) :
    nullSpace R ≤ (nullSpace R).comap τ := by
  intro F hF
  show (R.B (τ F) (τ F)).re = 0
  rw [← hsym, (R.eq_zero_of_norm_zero hF _).1]
  rfl

/-- Pre-Hilbert transfer operator `T₀ [F] = [τ F]` on `OSPreHilbert R`. -/
def preTransfer (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G) :
    OSPreHilbert R →ₗ[ℂ] OSPreHilbert R :=
  (nullSpace R).mapQ (nullSpace R) τ (nullSpace_le_comap R τ hsym)

lemma preTransfer_osPreQ (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G) (F : C(X, ℂ)) :
    preTransfer R τ hsym (osPreQ R F) = osPreQ R (τ F) := rfl

lemma preTransfer_pow_osPreQ (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G) (n : ℕ) (F : C(X, ℂ)) :
    (preTransfer R τ hsym ^ n) (osPreQ R F) = osPreQ R ((τ ^ n) F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    rw [ih, preTransfer_osPreQ]

lemma preTransfer_symm (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G) (v w : OSPreHilbert R) :
    inner ℂ v (preTransfer R τ hsym w) = inner ℂ (preTransfer R τ hsym v) w := by
  induction v using osPreQ_induction R with | h F => ?_
  induction w using osPreQ_induction R with | h G => ?_
  rw [preTransfer_osPreQ, preTransfer_osPreQ, inner_osPreQ, inner_osPreQ, hsym]

lemma preTransfer_pos (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G)
    (hpos : ∀ F, 0 ≤ (R.B F (τ F)).re) (v : OSPreHilbert R) :
    0 ≤ (inner ℂ v (preTransfer R τ hsym v)).re := by
  induction v using osPreQ_induction R with | h F => ?_
  rw [preTransfer_osPreQ, inner_osPreQ]
  exact hpos F

lemma preTransfer_norm_le (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G)
    (hbd : ∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C)
    (v : OSPreHilbert R) :
    ‖preTransfer R τ hsym v‖ ≤ ‖v‖ := by
  induction v using osPreQ_induction R with | h F => ?_
  apply OSTransferMatrix.norm_le_of_bounded_moments
    (preTransfer R τ hsym) (preTransfer_symm R τ hsym)
  obtain ⟨C, hC⟩ := hbd F
  exact ⟨C, fun n => by rw [preTransfer_pow_osPreQ, inner_osPreQ]; exact hC n⟩

/-- Pre-Hilbert transfer operator bundled as a `ContinuousLinearMap` with norm bound `1`. -/
def preTransferCLM (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G)
    (hbd : ∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C) :
    OSPreHilbert R →L[ℂ] OSPreHilbert R :=
  (preTransfer R τ hsym).mkContinuous 1 fun v => by
    simpa only [one_mul] using preTransfer_norm_le R τ hsym hbd v

/-- The **continuous linear transfer operator** `T : OSHilbert R →L[ℂ] OSHilbert R`,
    constructed as the canonical continuous extension (`ContinuousLinearMap.completion`)
    of `preTransferCLM` to the complete OS Hilbert space `OSHilbert R`. -/
def transferCLM (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G)
    (hbd : ∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C) :
    OSHilbert R →L[ℂ] OSHilbert R :=
  (preTransferCLM R τ hsym hbd).completion

lemma transferCLM_coe (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G)
    (hbd : ∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C)
    (v : OSPreHilbert R) :
    transferCLM R τ hsym hbd (v : UniformSpace.Completion (OSPreHilbert R)) =
      (preTransfer R τ hsym v : UniformSpace.Completion (OSPreHilbert R)) := by
  exact ContinuousLinearMap.completion_apply_coe (preTransferCLM R τ hsym hbd) v

lemma transferCLM_osEmbed (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G)
    (hbd : ∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C)
    (F : C(X, ℂ)) :
    transferCLM R τ hsym hbd (osEmbed R F) = osEmbed R (τ F) := by
  rw [osEmbed_apply, transferCLM_coe, preTransfer_osPreQ, osEmbed_apply]

lemma transferCLM_selfAdjoint (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G)
    (hbd : ∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C)
    (v w : OSHilbert R) :
    inner ℂ v (transferCLM R τ hsym hbd w) = inner ℂ (transferCLM R τ hsym hbd v) w := by
  set T := transferCLM R τ hsym hbd
  induction v, w using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      (continuous_fst.inner (T.continuous.comp continuous_snd))
      ((T.continuous.comp continuous_fst).inner continuous_snd)
  | ih x y =>
    simp only [T, transferCLM_coe, UniformSpace.Completion.inner_coe]
    exact preTransfer_symm R τ hsym x y

lemma transferCLM_pos (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G)
    (hpos : ∀ F, 0 ≤ (R.B F (τ F)).re)
    (hbd : ∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C)
    (v : OSHilbert R) :
    0 ≤ (inner ℂ v (transferCLM R τ hsym hbd v)).re := by
  set T := transferCLM R τ hsym hbd
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_id.inner T.continuous))
  | ih x =>
    simp only [T, transferCLM_coe, UniformSpace.Completion.inner_coe]
    exact preTransfer_pos R τ hsym hpos x

lemma transferCLM_contraction (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G)
    (hbd : ∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C)
    (v : OSHilbert R) :
    ‖transferCLM R τ hsym hbd v‖ ≤ ‖v‖ := by
  set T := transferCLM R τ hsym hbd
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le T.continuous.norm continuous_norm
  | ih x =>
    simp only [T, transferCLM_coe, UniformSpace.Completion.norm_coe]
    exact preTransfer_norm_le R τ hsym hbd x

lemma opNorm_transferCLM_le_one (τ : C(X, ℂ) →ₗ[ℂ] C(X, ℂ))
    (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G)
    (hbd : ∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C) :
    ‖transferCLM R τ hsym hbd‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa only [one_mul] using transferCLM_contraction R τ hsym hbd v

/-- **Gap YM-OSC01**: Complete OS Hilbert space and continuous linear transfer contraction. -/
theorem os_hilbert_completion_and_clm : Stmt_OSHilbertCompletionAndCLM := by
  intro X _ R τ hsym hpos hbd
  exact ⟨OSHilbert R, inferInstance, inferInstance, inferInstance,
    osEmbed R, transferCLM R τ hsym hbd,
    denseRange_osEmbed R, inner_osEmbed R, osEmbed_eq_zero_iff R,
    transferCLM_osEmbed R τ hsym hbd,
    transferCLM_selfAdjoint R τ hsym hbd,
    transferCLM_pos R τ hsym hpos hbd,
    transferCLM_contraction R τ hsym hbd⟩

end HilbertCompletion

/-! ## 3. Full-Exponential Multi-Plaquette `SU(N)` Wilson Reflection Positivity (`YM-OSC02`) -/

/-- **Gap YM-OSC02 — Full-Exponential Multi-Plaquette `SU(N)` Wilson Reflection Positivity**:
    For every `N ≥ 1`, every compact second-countable Borel space `(X, μ)` with finite measure `μ`
    (in particular `FiniteBoxConfig N Λ` with product Haar measure), every finite set `s` of
    crossing plaquettes, every `β ≥ 0`, every continuous half-lattice weight `w : X → ℝ`, and
    every continuous link-variable family `U : ι → X → SUN N`:
    (1) the **full exponential** multi-plaquette crossing kernel
        `K_exp(x, y) = exp((β / N) ∑_{i ∈ s} Re Tr(U_i(x)⁻¹ U_i(y)))`
        satisfies exact reflection positivity (`0 ≤ I.re`) and reality (`I.im = 0`) for every
        continuous observable `F : X → ℂ`;
    (2) the exact Bochner product integral with kernel `K_exp` concretely instantiates a
        `ContinuousOSForm X` on `C(X, ℂ)`. -/
def Stmt_FullExpWilsonRP : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
  ∀ (X ι : Type) [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (s : Finset ι) (β : ℝ), 0 ≤ β →
    ∀ (w : X → ℝ), Continuous w →
    ∀ (U : ι → X → SUN N), (∀ i ∈ s, Continuous (U i)) →
    let K_exp : X → X → ℝ := fun x y =>
      Real.exp ((β / (N : ℝ)) * ∑ i ∈ s, (Matrix.trace (((U i x)⁻¹).1 * (U i y).1)).re)
    (∀ (F : X → ℂ), Continuous F →
      let I : ℂ := ∫ p : X × X,
        ((w p.1 * w p.2 : ℝ) : ℂ) * star (F p.1) * F p.2 * (K_exp p.1 p.2 : ℂ) ∂(μ.prod μ)
      0 ≤ I.re ∧ I.im = 0) ∧
    (∃ R : ContinuousOSForm X, ∀ F G : C(X, ℂ),
      R.B F G = ∫ p : X × X,
        ((w p.1 * w p.2 : ℝ) : ℂ) * star (F p.1) * G p.2 * (K_exp p.1 p.2 : ℂ) ∂(μ.prod μ))

section FullExpWilson

/-- Every continuous complex-valued function on a compact space is uniformly bounded. -/
lemma exists_norm_le_of_continuous_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {f : Y → ℂ} (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ‖f y‖ ≤ C := by
  have hbdd : Bornology.IsBounded (Set.range f) :=
    (isCompact_range hf).isBounded
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℂ)
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  have hy : f y ∈ Metric.closedBall (0 : ℂ) C := hC ⟨y, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  exact hy.trans (le_max_left _ _)

/-- Every continuous complex-valued function on a compact Borel space is integrable against
    any finite measure. -/
lemma continuous_integrable_of_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {f : Y → ℂ} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, _, hC⟩ := exists_norm_le_of_continuous_compact hf
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- For every `V ∈ SU(N)`, `|Re Tr(V)| ≤ N`. -/
lemma abs_re_trace_le_of_mem_sun {N : ℕ} (V : SUN N) :
    |(Matrix.trace V.1).re| ≤ (N : ℝ) := by
  calc
    |(Matrix.trace V.1).re| ≤ ‖Matrix.trace V.1‖ := Complex.abs_re_le_norm _
    _ = ‖∑ k : Fin N, V.1 k k‖ := rfl
    _ ≤ ∑ k : Fin N, ‖V.1 k k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ =>
        SUNHaar.entry_norm_le_one_of_mem_specialUnitaryGroup V.2 k k
    _ = (N : ℝ) := by simp

/-- Symmetry of the `SU(N)` crossing exponent: `Re Tr(A⁻¹ B) = Re Tr(B⁻¹ A)`. -/
lemma re_trace_inv_mul_symm {N : ℕ} (A B : SUN N) :
    (Matrix.trace ((A⁻¹).1 * B.1)).re = (Matrix.trace ((B⁻¹).1 * A.1)).re := by
  have h1 : (A⁻¹).1 = star A.1 := LatticeRP.sun_inv_val_eq_star A
  have h2 : (B⁻¹).1 = star B.1 := LatticeRP.sun_inv_val_eq_star B
  have hstar : star ((A⁻¹).1 * B.1) = (B⁻¹).1 * A.1 := by
    rw [star_mul, h1, h2, star_star]
  have htr : Matrix.trace ((B⁻¹).1 * A.1) = star (Matrix.trace ((A⁻¹).1 * B.1)) := by
    rw [← hstar, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rw [htr, Complex.star_def, Complex.conj_re]

/-- Multi-plaquette `SU(N)` Wilson crossing exponent as a bundled `FactorizedKernel`. -/
def multiPlaquetteWilsonKernel {X ι : Type*} (N : ℕ) (s : Finset ι) (β : ℝ) (hβ : 0 ≤ β)
    (U : ι → X → SUN N) :
    LatticeRP.FactorizedKernel X (ι × ((Fin N × Fin N) ⊕ (Fin N × Fin N))) where
  indexSet := s ×ˢ (LatticeRP.sunWilsonPlaquetteKernel N β hβ).indexSet
  weights := fun p => (LatticeRP.sunWilsonPlaquetteKernel N β hβ).weights p.2
  weights_nonneg := fun p hp =>
    (LatticeRP.sunWilsonPlaquetteKernel N β hβ).weights_nonneg p.2 (Finset.mem_product.mp hp).2
  basis := fun p x => (LatticeRP.sunWilsonPlaquetteKernel N β hβ).basis p.2 (U p.1 x)

lemma multiPlaquetteWilsonKernel_eval {X ι : Type*} (N : ℕ) (s : Finset ι) (β : ℝ) (hβ : 0 ≤ β)
    (U : ι → X → SUN N) (x y : X) :
    (multiPlaquetteWilsonKernel N s β hβ U).eval x y =
      (((β / (N : ℝ)) * ∑ i ∈ s, (Matrix.trace (((U i x)⁻¹).1 * (U i y).1)).re : ℝ) : ℂ) := by
  unfold LatticeRP.FactorizedKernel.eval multiPlaquetteWilsonKernel LatticeRP.factorizedKernel
  simp only
  rw [Finset.sum_product]
  have hinner : ∀ i ∈ s,
      (∑ α ∈ (LatticeRP.sunWilsonPlaquetteKernel N β hβ).indexSet,
        ((LatticeRP.sunWilsonPlaquetteKernel N β hβ).weights α : ℂ) *
          star ((LatticeRP.sunWilsonPlaquetteKernel N β hβ).basis α (U i x)) *
          (LatticeRP.sunWilsonPlaquetteKernel N β hβ).basis α (U i y)) =
      (((β / (N : ℝ)) * (Matrix.trace (((U i x)⁻¹).1 * (U i y).1)).re : ℝ) : ℂ) := by
    intro i _
    exact LatticeRP.sunWilsonPlaquetteKernel_eval β hβ (U i x) (U i y)
  rw [Finset.sum_congr rfl hinner]
  push_cast
  rw [Finset.mul_sum]

lemma continuous_sunWilsonPlaquetteKernel_basis {N : ℕ} (β : ℝ) (hβ : 0 ≤ β)
    (α : (Fin N × Fin N) ⊕ (Fin N × Fin N)) :
    Continuous ((LatticeRP.sunWilsonPlaquetteKernel N β hβ).basis α) := by
  have hval : Continuous (fun V : SUN N => V.1) := continuous_subtype_val
  rcases α with ⟨a, b⟩ | ⟨a, b⟩
  · change Continuous (fun V : SUN N => V.1 a b)
    exact (continuous_apply b).comp ((continuous_apply a).comp hval)
  · change Continuous (fun V : SUN N => star (V.1 a b))
    exact ((continuous_apply b).comp ((continuous_apply a).comp hval)).star

lemma continuous_multiPlaquette_expTrunc_basis {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (N : ℕ) (s : Finset ι) (β : ℝ) (hβ : 0 ≤ β)
    (U : ι → X → SUN N) (hU : ∀ i ∈ s, Continuous (U i)) (M : ℕ)
    {γ : (n : Fin (M + 1)) × (Fin n.1 → ι × ((Fin N × Fin N) ⊕ (Fin N × Fin N)))}
    (hγ : γ ∈ ((multiPlaquetteWilsonKernel N s β hβ U).expTrunc M).indexSet) :
    Continuous (((multiPlaquetteWilsonKernel N s β hβ U).expTrunc M).basis γ) := by
  rcases Finset.mem_sigma.mp hγ with ⟨_, hmem⟩
  have hpi := Fintype.mem_piFinset.mp hmem
  change Continuous (fun x => ∏ k : Fin γ.1.1,
    (multiPlaquetteWilsonKernel N s β hβ U).basis (γ.2 k) x)
  refine continuous_finsetProd Finset.univ fun k _ => ?_
  have hk : (γ.2 k).1 ∈ s := (Finset.mem_product.mp (hpi k)).1
  exact (continuous_sunWilsonPlaquetteKernel_basis β hβ (γ.2 k).2).comp (hU _ hk)

/-- Real exponential Taylor sums `∑_{m=0}^M (1 / m!) r^m` converge to `Real.exp r`. -/
lemma tendsto_exp_taylor (r : ℝ) :
    Tendsto (fun M : ℕ => ∑ m ∈ Finset.range (M + 1), (m.factorial : ℝ)⁻¹ * r ^ m)
      atTop (nhds (Real.exp r)) := by
  have hsum : HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * r ^ m) (Real.exp r) := by
    have h0 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) r
    rw [← Real.exp_eq_exp_ℝ] at h0
    refine h0.congr_fun fun m => ?_
    ring
  exact hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Uniform bound on real exponential Taylor sums: if `|r| ≤ B`, then
    `|∑_{m=0}^M (1 / m!) r^m| ≤ exp(B)`. -/
lemma abs_exp_taylor_le {r B : ℝ} (hr : |r| ≤ B) (M : ℕ) :
    |∑ m ∈ Finset.range (M + 1), (m.factorial : ℝ)⁻¹ * r ^ m| ≤ Real.exp B := by
  have hB : 0 ≤ B := (abs_nonneg r).trans hr
  calc
    |∑ m ∈ Finset.range (M + 1), (m.factorial : ℝ)⁻¹ * r ^ m|
        ≤ ∑ m ∈ Finset.range (M + 1), |(m.factorial : ℝ)⁻¹ * r ^ m| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ Finset.range (M + 1), |r| ^ m / (m.factorial : ℝ) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, div_eq_inv_mul]
    _ ≤ ∑ m ∈ Finset.range (M + 1), B ^ m / (m.factorial : ℝ) := by
      refine Finset.sum_le_sum fun m _ => ?_
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) hr m) (Nat.cast_nonneg _)
    _ ≤ Real.exp B := Real.sum_le_exp_of_nonneg hB (M + 1)

/-- Continuity of the crossing exponent `K_real(x, y) = (β / N) ∑_{i ∈ s} Re Tr(U_i(x)⁻¹ U_i(y))`. -/
lemma continuous_multiPlaquette_exponent {X ι : Type*} [TopologicalSpace X]
    (N : ℕ) (s : Finset ι) (β : ℝ) (U : ι → X → SUN N) (hU : ∀ i ∈ s, Continuous (U i)) :
    Continuous (fun p : X × X =>
      (β / (N : ℝ)) * ∑ i ∈ s, (Matrix.trace (((U i p.1)⁻¹).1 * (U i p.2).1)).re) := by
  refine continuous_const.mul (continuous_finsetSum s fun i hi => ?_)
  have h1 : Continuous (fun p : X × X => ((U i p.1)⁻¹).1) :=
    continuous_subtype_val.comp (continuous_inv.comp ((hU i hi).comp continuous_fst))
  have h2 : Continuous (fun p : X × X => (U i p.2).1) :=
    continuous_subtype_val.comp ((hU i hi).comp continuous_snd)
  have hmul : Continuous (fun p : X × X => ((U i p.1)⁻¹).1 * (U i p.2).1) := h1.mul h2
  have htr : Continuous (fun p : X × X => Matrix.trace (((U i p.1)⁻¹).1 * (U i p.2).1)) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum Finset.univ fun k _ =>
      (continuous_apply k).comp ((continuous_apply k).comp hmul)
  exact Complex.continuous_re.comp htr

/-- Uniform bound on the multi-plaquette crossing exponent: `|K_real(x, y)| ≤ β * s.card`. -/
lemma abs_multiPlaquette_exponent_le {X ι : Type*}
    (N : ℕ) (hN : 1 ≤ N) (s : Finset ι) (β : ℝ) (hβ : 0 ≤ β)
    (U : ι → X → SUN N) (x y : X) :
    |(β / (N : ℝ)) * ∑ i ∈ s, (Matrix.trace (((U i x)⁻¹).1 * (U i y).1)).re| ≤
      β * (s.card : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hcoef : 0 ≤ β / (N : ℝ) := div_nonneg hβ hNpos.le
  rw [abs_mul, abs_of_nonneg hcoef]
  calc
    (β / (N : ℝ)) * |∑ i ∈ s, (Matrix.trace (((U i x)⁻¹).1 * (U i y).1)).re|
        ≤ (β / (N : ℝ)) * ∑ i ∈ s, |(Matrix.trace (((U i x)⁻¹).1 * (U i y).1)).re| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hcoef
    _ ≤ (β / (N : ℝ)) * ∑ _i ∈ s, (N : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hcoef
      have hprod : ((U i x)⁻¹).1 * (U i y).1 = ((U i x)⁻¹ * U i y).1 := rfl
      rw [hprod]
      exact abs_re_trace_le_of_mem_sun ((U i x)⁻¹ * U i y)
    _ = (β / (N : ℝ)) * ((s.card : ℝ) * (N : ℝ)) := by simp
    _ = β * (s.card : ℝ) := by field_simp [hNpos.ne']

/-- **Full-Exponential Multi-Plaquette `SU(N)` Wilson Reflection Positivity** via
    Dominated Convergence (`MeasureTheory.tendsto_integral_of_dominated_convergence`). -/
theorem fullExpWilsonRP_integral {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (N : ℕ) (hN : 1 ≤ N) (s : Finset ι) (β : ℝ) (hβ : 0 ≤ β)
    (w : X → ℝ) (hw : Continuous w)
    (U : ι → X → SUN N) (hU : ∀ i ∈ s, Continuous (U i))
    (F : X → ℂ) (hF : Continuous F) :
    let K_exp : X → X → ℝ := fun x y =>
      Real.exp ((β / (N : ℝ)) * ∑ i ∈ s, (Matrix.trace (((U i x)⁻¹).1 * (U i y).1)).re)
    let I : ℂ := ∫ p : X × X,
      ((w p.1 * w p.2 : ℝ) : ℂ) * star (F p.1) * F p.2 * (K_exp p.1 p.2 : ℂ) ∂(μ.prod μ)
    0 ≤ I.re ∧ I.im = 0 := by
  classical
  set K_real : X → X → ℝ := fun x y =>
    (β / (N : ℝ)) * ∑ i ∈ s, (Matrix.trace (((U i x)⁻¹).1 * (U i y).1)).re
  set K_exp : X → X → ℝ := fun x y => Real.exp (K_real x y)
  set K_fact := multiPlaquetteWilsonKernel N s β hβ U
  set g : X × X → ℂ := fun p => ((w p.1 * w p.2 : ℝ) : ℂ) * star (F p.1) * F p.2
  have hg_cont : Continuous g := by
    have hw1 : Continuous (fun p : X × X => ((w p.1 * w p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hw.comp continuous_fst).mul (hw.comp continuous_snd))
    exact (hw1.mul (hF.comp continuous_fst).star).mul (hF.comp continuous_snd)
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_norm_le_of_continuous_compact hg_cont
  have hKreal_cont : Continuous (fun p : X × X => K_real p.1 p.2) :=
    continuous_multiPlaquette_exponent N s β U hU
  let S : ℕ → ℝ → ℝ := fun M r => ∑ m ∈ Finset.range (M + 1), (m.factorial : ℝ)⁻¹ * r ^ m
  let fM : ℕ → X × X → ℂ := fun M p => g p * ((S M (K_real p.1 p.2) : ℝ) : ℂ)
  let fLim : X × X → ℂ := fun p => g p * ((K_exp p.1 p.2 : ℝ) : ℂ)
  -- 1. Every Taylor truncation M has non-negative real integral and zero imaginary part.
  have htrunc_rp : ∀ M : ℕ,
      0 ≤ (∫ p : X × X, fM M p ∂(μ.prod μ)).re ∧
      (∫ p : X × X, fM M p ∂(μ.prod μ)).im = 0 := by
    intro M
    have h_int : ∀ γ ∈ (K_fact.expTrunc M).indexSet,
        Integrable (fun x => w x • (F x * (K_fact.expTrunc M).basis γ x)) μ := by
      intro γ hγ
      have hbasis_cont := continuous_multiPlaquette_expTrunc_basis N s β hβ U hU M hγ
      have hcont : Continuous (fun x => w x • (F x * (K_fact.expTrunc M).basis γ x)) :=
        hw.smul (hF.mul hbasis_cont)
      exact continuous_integrable_of_compact μ hcont
    have hrp := (K_fact.expTrunc M).os_reflection_positivity μ w F h_int
    have heq : (fun p : X × X => fM M p) = (fun p : X × X =>
        (w p.1 : ℂ) * (w p.2 : ℂ) * star (F p.1) * F p.2 * (K_fact.expTrunc M).eval p.1 p.2) := by
      ext p
      rw [LatticeRP.FactorizedKernel.expTrunc_eval, multiPlaquetteWilsonKernel_eval]
      simp only [fM, g, S, K_real, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [heq]
    exact hrp
  -- 2. Apply Lebesgue's Dominated Convergence Theorem on the finite product space (X × X, μ.prod μ).
  have hfM_meas : ∀ M : ℕ, AEStronglyMeasurable (fM M) (μ.prod μ) := by
    intro M
    have hSM_cont : Continuous (fun p : X × X => ((S M (K_real p.1 p.2) : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.comp ?_
      exact continuous_finsetSum (Finset.range (M + 1)) fun m _ =>
        continuous_const.mul (hKreal_cont.pow m)
    exact (hg_cont.mul hSM_cont).measurable.aestronglyMeasurable
  let B : ℝ := β * (s.card : ℝ)
  let bound : X × X → ℝ := fun _ => Cg * Real.exp B
  have hbound_int : Integrable bound (μ.prod μ) := integrable_const (Cg * Real.exp B)
  have hfM_bound : ∀ M : ℕ, ∀ᵐ p ∂(μ.prod μ), ‖fM M p‖ ≤ bound p := by
    intro M
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [fM, bound, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |S M (K_real p.1 p.2)| ≤ Real.exp B :=
      abs_exp_taylor_le (abs_multiPlaquette_exponent_le N hN s β hβ U p.1 p.2) M
    exact mul_le_mul (hCg p) h1 (abs_nonneg _) hCg_nn
  have hfM_lim : ∀ᵐ p ∂(μ.prod μ), Tendsto (fun M => fM M p) atTop (nhds (fLim p)) := by
    refine Filter.Eventually.of_forall fun p => ?_
    have hS : Tendsto (fun M => S M (K_real p.1 p.2)) atTop (nhds (K_exp p.1 p.2)) :=
      tendsto_exp_taylor (K_real p.1 p.2)
    have hC : Tendsto (fun M => ((S M (K_real p.1 p.2) : ℝ) : ℂ)) atTop
        (nhds ((K_exp p.1 p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hS
    exact hC.const_mul (g p)
  have htend : Tendsto (fun M => ∫ p : X × X, fM M p ∂(μ.prod μ)) atTop
      (nhds (∫ p : X × X, fLim p ∂(μ.prod μ))) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence bound hfM_meas hbound_int
      hfM_bound hfM_lim
  -- 3. Pass non-negativity of `.re` and vanishing of `.im` to the limit M → ∞.
  have htend_re : Tendsto (fun M => (∫ p : X × X, fM M p ∂(μ.prod μ)).re) atTop
      (nhds ((∫ p : X × X, fLim p ∂(μ.prod μ)).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp htend
  have htend_im : Tendsto (fun M => (∫ p : X × X, fM M p ∂(μ.prod μ)).im) atTop
      (nhds ((∫ p : X × X, fLim p ∂(μ.prod μ)).im)) :=
    Complex.continuous_im.continuousAt.tendsto.comp htend
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto' htend_re fun M => (htrunc_rp M).1
  · have hzero : Tendsto (fun M => (∫ p : X × X, fM M p ∂(μ.prod μ)).im) atTop (nhds (0 : ℝ)) := by
      simp [fun M => (htrunc_rp M).2]
    exact tendsto_nhds_unique htend_im hzero

/-- **Concrete Bochner-Integral Instantiation of `ContinuousOSForm X`**:
    the full-exponential multi-plaquette `SU(N)` Wilson crossing kernel defines a genuine
    `ContinuousOSForm X` on `C(X, ℂ)` with zero non-integrability issues. -/
def wilsonExpContinuousOSForm {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (N : ℕ) (hN : 1 ≤ N) (s : Finset ι) (β : ℝ) (hβ : 0 ≤ β)
    (w : X → ℝ) (hw : Continuous w)
    (U : ι → X → SUN N) (hU : ∀ i ∈ s, Continuous (U i)) :
    ContinuousOSForm X where
  B F G :=
    ∫ p : X × X,
      ((w p.1 * w p.2 : ℝ) : ℂ) * star (F p.1) * G p.2 *
        ((Real.exp ((β / (N : ℝ)) *
          ∑ i ∈ s, (Matrix.trace (((U i p.1)⁻¹).1 * (U i p.2).1)).re) : ℝ) : ℂ)
      ∂(μ.prod μ)
  add_left F G H := by
    have hKcont : Continuous (fun p : X × X =>
        ((Real.exp ((β / (N : ℝ)) *
          ∑ i ∈ s, (Matrix.trace (((U i p.1)⁻¹).1 * (U i p.2).1)).re) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_multiPlaquette_exponent N s β U hU))
    have hwcont : Continuous (fun p : X × X => ((w p.1 * w p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hw.comp continuous_fst).mul (hw.comp continuous_snd))
    have hint : ∀ K : C(X, ℂ), Integrable (fun p : X × X =>
        ((w p.1 * w p.2 : ℝ) : ℂ) * star (K p.1) * H p.2 *
          ((Real.exp ((β / (N : ℝ)) *
            ∑ i ∈ s, (Matrix.trace (((U i p.1)⁻¹).1 * (U i p.2).1)).re) : ℝ) : ℂ))
        (μ.prod μ) := fun K =>
      continuous_integrable_of_compact (μ.prod μ)
        (((hwcont.mul (K.continuous.comp continuous_fst).star).mul
          (H.continuous.comp continuous_snd)).mul hKcont)
    rw [← integral_add (hint F) (hint G)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [ContinuousMap.add_apply, star_add]
    ring
  smul_left a F G := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul, star_mul]
    ring
  smul_right a F G := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring
  conj_symm F G := by
    rw [← LatticeRP.integral_star_complex]
    have hswap := MeasureTheory.integral_prod_swap
      (μ := μ) (ν := μ)
      (fun p : X × X =>
        ((w p.1 * w p.2 : ℝ) : ℂ) * star (G p.1) * F p.2 *
          ((Real.exp ((β / (N : ℝ)) *
            ∑ i ∈ s, (Matrix.trace (((U i p.1)⁻¹).1 * (U i p.2).1)).re) : ℝ) : ℂ))
    rw [← hswap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, star_mul, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply]
    have hKsym : (∑ i ∈ s, (Matrix.trace (((U i p.1)⁻¹).1 * (U i p.2).1)).re) =
        ∑ i ∈ s, (Matrix.trace (((U i p.2)⁻¹).1 * (U i p.1).1)).re :=
      Finset.sum_congr rfl fun i _ => re_trace_inv_mul_symm (U i p.1) (U i p.2)
    have hwsym : ((w p.1 * w p.2 : ℝ) : ℂ) = ((w p.2 * w p.1 : ℝ) : ℂ) := by
      rw [mul_comm]
    rw [hKsym, hwsym]
    ring
  os_pos F :=
    fullExpWilsonRP_integral μ N hN s β hβ w hw U hU F F.continuous

/-- **Gap YM-OSC02**: Full-exponential multi-plaquette `SU(N)` Wilson reflection positivity
    and concrete Bochner-integral instantiation of `ContinuousOSForm X`. -/
theorem full_exp_wilson_rp : Stmt_FullExpWilsonRP := by
  intro N hN X ι _ _ _ _ _ μ _ s β hβ w hw U hU
  refine ⟨fun F hF => fullExpWilsonRP_integral μ N hN s β hβ w hw U hU F hF,
    ⟨wilsonExpContinuousOSForm μ N hN s β hβ w hw U hU, fun _ _ => rfl⟩⟩

/-! ## 4. Concrete Non-Degenerate Realization on 4D `SU(N)` Finite-Box Haar Space -/

/-- Non-degeneracy of the full-exponential Wilson OS form: when `μ` is a probability measure
    and `w > 0` everywhere, the vacuum observable `1 ∈ C(X, ℂ)` has strictly positive OS norm
    `0 < (R.B 1 1).re`, so the completed OS Hilbert space `OSHilbert R` is genuinely nontrivial. -/
theorem wilsonExpContinuousOSForm_one_pos {X ι : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 1 ≤ N) (s : Finset ι) (β : ℝ) (hβ : 0 ≤ β)
    (w : X → ℝ) (hw : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (U : ι → X → SUN N) (hU : ∀ i ∈ s, Continuous (U i)) :
    0 < ((wilsonExpContinuousOSForm μ N hN s β hβ w hw U hU).B 1 1).re := by
  let g : X × X → ℝ := fun p =>
    w p.1 * w p.2 * Real.exp ((β / (N : ℝ)) *
      ∑ i ∈ s, (Matrix.trace (((U i p.1)⁻¹).1 * (U i p.2).1)).re)
  have hg_cont : Continuous g :=
    ((hw.comp continuous_fst).mul (hw.comp continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_multiPlaquette_exponent N s β U hU))
  have hg_pos : ∀ p : X × X, 0 < g p := fun p =>
    mul_pos (mul_pos (hw_pos p.1) (hw_pos p.2)) (Real.exp_pos _)
  have hne : (Set.univ : Set (X × X)).Nonempty := Set.univ_nonempty
  obtain ⟨p₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hg_cont.continuousOn
  have hp₀ : 0 < g p₀ := hg_pos p₀
  have hre : ((wilsonExpContinuousOSForm μ N hN s β hβ w hw U hU).B 1 1).re =
      ∫ p : X × X, g p ∂(μ.prod μ) := by
    change (∫ p : X × X,
      ((w p.1 * w p.2 : ℝ) : ℂ) * star ((1 : C(X, ℂ)) p.1) * (1 : C(X, ℂ)) p.2 *
        ((Real.exp ((β / (N : ℝ)) *
          ∑ i ∈ s, (Matrix.trace (((U i p.1)⁻¹).1 * (U i p.2).1)).re) : ℝ) : ℂ)
      ∂(μ.prod μ)).re = ∫ p : X × X, g p ∂(μ.prod μ)
    have heq : (fun p : X × X =>
        ((w p.1 * w p.2 : ℝ) : ℂ) * star ((1 : C(X, ℂ)) p.1) * (1 : C(X, ℂ)) p.2 *
          ((Real.exp ((β / (N : ℝ)) *
            ∑ i ∈ s, (Matrix.trace (((U i p.1)⁻¹).1 * (U i p.2).1)).re) : ℝ) : ℂ)) =
        (fun p : X × X => (g p : ℂ)) := by
      ext p
      simp [g, Complex.ofReal_mul]
    rw [heq]
    have hre_comm := Complex.reCLM.integral_comp_comm
      (continuous_integrable_of_compact (μ.prod μ) (Complex.continuous_ofReal.comp hg_cont))
    simpa using hre_comm.symm
  rw [hre]
  have hg_int : Integrable g (μ.prod μ) := by
    have hbdd : Bornology.IsBounded (Set.range g) := (isCompact_range hg_cont).isBounded
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℝ)
    refine Integrable.of_bound hg_cont.measurable.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => ?_)
    have hp : g p ∈ Metric.closedBall (0 : ℝ) C := hC ⟨p, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hle : ∫ _p : X × X, g p₀ ∂(μ.prod μ) ≤ ∫ p : X × X, g p ∂(μ.prod μ) :=
    integral_mono (integrable_const (g p₀)) hg_int fun p => hmin (Set.mem_univ p)
  have hconst : ∫ _p : X × X, g p₀ ∂(μ.prod μ) = g p₀ := by
    simp [integral_const]
  linarith

/-- Concrete instantiation of the full-exponential multi-plaquette Wilson `ContinuousOSForm`
    on the 4D finite-box configuration space `FiniteBoxConfig N Λ` equipped with the
    canonical `SU(N)` product Haar probability measure `Measure.pi (fun _ => sunHaarMeasure N)`. -/
def finiteBoxHaarWilsonOSForm (N : ℕ) (hN : 1 ≤ N) (Λ : SymmetricBox)
    {ι : Type} (s : Finset ι) (β : ℝ) (hβ : 0 ≤ β)
    (w : FiniteBoxConfig N Λ → ℝ) (hw : Continuous w)
    (U : ι → FiniteBoxConfig N Λ → SUN N) (hU : ∀ i ∈ s, Continuous (U i)) :
    ContinuousOSForm (FiniteBoxConfig N Λ) :=
  wilsonExpContinuousOSForm
    (Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))
    N hN s β hβ w hw U hU

/-- The complete OS Hilbert space constructed from `finiteBoxHaarWilsonOSForm` with positive
    half-lattice Boltzmann weight is genuinely nontrivial (`osEmbed 1 ≠ 0`). -/
theorem finiteBoxHaarWilsonOSForm_nontrivial (N : ℕ) (hN : 1 ≤ N) (Λ : SymmetricBox)
    {ι : Type} (s : Finset ι) (β : ℝ) (hβ : 0 ≤ β)
    (w : FiniteBoxConfig N Λ → ℝ) (hw : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (U : ι → FiniteBoxConfig N Λ → SUN N) (hU : ∀ i ∈ s, Continuous (U i)) :
    Nontrivial (OSHilbert (finiteBoxHaarWilsonOSForm N hN Λ s β hβ w hw U hU)) := by
  let R := finiteBoxHaarWilsonOSForm N hN Λ s β hβ w hw U hU
  have hpos : 0 < (R.B 1 1).re :=
    wilsonExpContinuousOSForm_one_pos
      (Measure.pi (fun _ : Λ.boxLinks => SUNHaar.sunHaarMeasure N))
      N hN s β hβ w hw hw_pos U hU
  have hne : osEmbed R 1 ≠ 0 := by
    intro h0
    have hzero := (osEmbed_eq_zero_iff R 1).mp h0
    linarith
  exact ⟨⟨osEmbed R 1, 0, hne⟩⟩

end FullExpWilson

end YangMillsMassGap.Research.OSCompletion
