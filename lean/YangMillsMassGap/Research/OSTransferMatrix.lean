import YangMillsMassGap.Research.LatticeRP
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Osterwalder–Schrader quotient Hilbert space and transfer operator

Given an OS reflection-positive sesquilinear form `B` on observables `X → ℂ`
(`LatticeRP.ReflectionPositiveForm`), we construct

* the OS pre-Hilbert space `H = (X → ℂ) ⧸ N`, `N = {F | (B F F).re = 0}`, with the inner
  product `⟪[F], [G]⟫ = B F G` (gap `YM-T01`);
* for a ℂ-linear, reflection-symmetric, OS-positive unit time shift `τ` whose matrix
  elements `B F (τⁿ F)` are bounded in `n`, the transfer operator `T [F] = [τ F]`, which is
  symmetric, positive and a contraction `‖T v‖ ≤ ‖v‖` (gap `YM-T02`).

The contraction is proved by the OS Cauchy–Schwarz iteration
`‖T v‖^(2^k) * ‖v‖ ≤ ‖v‖^(2^k) * ‖T^(2^k) v‖` together with `‖T^m v‖² ≤ C`.
-/

noncomputable section

open scoped ComplexConjugate

namespace YangMillsMassGap.Research.OSTransferMatrix

open YangMillsMassGap.Research

/-- **Gap YM-T01** statement: the OS quotient (pre-)Hilbert space. -/
def Stmt_OSQuotientHilbert : Prop :=
  ∀ (X : Type) (R : LatticeRP.ReflectionPositiveForm X),
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (q : (X → ℂ) →ₗ[ℂ] H),
      Function.Surjective q ∧
      (∀ F G, inner ℂ (q F) (q G) = R.B F G) ∧
      (∀ F, q F = 0 ↔ (R.B F F).re = 0)

/-- **Gap YM-T02** statement: the OS transfer operator is a symmetric positive contraction. -/
def Stmt_OSTransferOperator : Prop :=
  ∀ (X : Type) (R : LatticeRP.ReflectionPositiveForm X) (τ : (X → ℂ) →ₗ[ℂ] (X → ℂ)),
    (∀ F G, R.B F (τ G) = R.B (τ F) G) →
    (∀ F, 0 ≤ (R.B F (τ F)).re) →
    (∀ F, ∃ C : ℝ, ∀ n : ℕ, ‖R.B F ((τ ^ n) F)‖ ≤ C) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (q : (X → ℂ) →ₗ[ℂ] H) (T : H →ₗ[ℂ] H),
      Function.Surjective q ∧
      (∀ F G, inner ℂ (q F) (q G) = R.B F G) ∧
      (∀ F, q F = 0 ↔ (R.B F F).re = 0) ∧
      (∀ F, T (q F) = q (τ F)) ∧
      (∀ v w, inner ℂ v (T w) = inner ℂ (T v) w) ∧
      (∀ v, 0 ≤ (inner ℂ v (T v)).re) ∧
      (∀ v, ‖T v‖ ≤ ‖v‖)

section Construction

variable {X : Type} (R : LatticeRP.ReflectionPositiveForm X)

lemma B_neg_left (F G : X → ℂ) : R.B (-F) G = -R.B F G := by
  have h := R.smul_left (-1) F G
  simpa using h

lemma B_sub_left (F F' G : X → ℂ) : R.B (F - F') G = R.B F G - R.B F' G := by
  rw [sub_eq_add_neg, R.add_left, B_neg_left, ← sub_eq_add_neg]

lemma B_sub_right (F G G' : X → ℂ) : R.B F (G - G') = R.B F G - R.B F G' := by
  have h := congrArg star (B_sub_left R G G' F)
  simpa only [star_sub, R.conj_symm] using h

/-- The OS null space `N = {F | (B F F).re = 0}` as a ℂ-submodule. -/
def nullSpace : Submodule ℂ (X → ℂ) where
  carrier := {F | (R.B F F).re = 0}
  add_mem' := fun hF hG => R.null_space_add hF hG
  zero_mem' := by
    show (R.B 0 0).re = 0
    have h := R.smul_left 0 0 0
    simp only [zero_smul, star_zero, zero_mul] at h
    simp [h]
  smul_mem' := fun a _ hF => R.null_space_smul a hF

lemma mem_nullSpace (F : X → ℂ) : F ∈ nullSpace R ↔ (R.B F F).re = 0 := Iff.rfl

/-- The OS pre-Hilbert space `(X → ℂ) ⧸ N`. -/
def OSSpace : Type := (X → ℂ) ⧸ nullSpace R

instance : AddCommGroup (OSSpace R) :=
  inferInstanceAs (AddCommGroup ((X → ℂ) ⧸ nullSpace R))

instance : Module ℂ (OSSpace R) :=
  inferInstanceAs (Module ℂ ((X → ℂ) ⧸ nullSpace R))

/-- The quotient map `F ↦ [F]`. -/
def osQ : (X → ℂ) →ₗ[ℂ] OSSpace R := (nullSpace R).mkQ

lemma osQ_surjective : Function.Surjective (osQ R) := (nullSpace R).mkQ_surjective

lemma osQ_eq_iff (F G : X → ℂ) : osQ R F = osQ R G ↔ F - G ∈ nullSpace R :=
  Submodule.Quotient.eq _

lemma B_congr {F F' G G' : X → ℂ} (hF : F - F' ∈ nullSpace R) (hG : G - G' ∈ nullSpace R) :
    R.B F G = R.B F' G' := by
  have h1 : R.B (F - F') G = 0 := (R.eq_zero_of_norm_zero hF G).1
  have h2 : R.B F' (G - G') = 0 := (R.eq_zero_of_norm_zero hG F').2
  rw [B_sub_left] at h1
  rw [B_sub_right] at h2
  rw [sub_eq_zero] at h1 h2
  rw [h1, h2]

/-- The OS inner product on the quotient. -/
def osInner (v w : OSSpace R) : ℂ :=
  Quotient.liftOn₂' v w R.B (fun _ _ _ _ hF hG => by
    apply B_congr R
    · have := (Submodule.quotientRel_def (nullSpace R)).1 hF
      exact this
    · exact (Submodule.quotientRel_def (nullSpace R)).1 hG)

lemma osInner_mk (F G : X → ℂ) : osInner R (osQ R F) (osQ R G) = R.B F G := rfl

lemma osQ_induction {P : OSSpace R → Prop} (h : ∀ F, P (osQ R F)) (v : OSSpace R) : P v := by
  obtain ⟨F, rfl⟩ := osQ_surjective R v
  exact h F

instance instCore : InnerProductSpace.Core ℂ (OSSpace R) where
  inner := osInner R
  conj_inner_symm v w := by
    induction v using osQ_induction R with | h F => ?_
    induction w using osQ_induction R with | h G => ?_
    show star (osInner R (osQ R G) (osQ R F)) = osInner R (osQ R F) (osQ R G)
    rw [osInner_mk, osInner_mk, R.conj_symm]
  re_inner_nonneg v := by
    induction v using osQ_induction R with | h F => ?_
    show 0 ≤ (osInner R (osQ R F) (osQ R F)).re
    rw [osInner_mk]
    exact (R.os_pos F).1
  add_left u v w := by
    induction u using osQ_induction R with | h F => ?_
    induction v using osQ_induction R with | h G => ?_
    induction w using osQ_induction R with | h K => ?_
    show osInner R (osQ R F + osQ R G) (osQ R K) = _
    rw [← map_add]
    show osInner R (osQ R (F + G)) (osQ R K) =
      osInner R (osQ R F) (osQ R K) + osInner R (osQ R G) (osQ R K)
    rw [osInner_mk, osInner_mk, osInner_mk, R.add_left]
  smul_left v w a := by
    induction v using osQ_induction R with | h F => ?_
    induction w using osQ_induction R with | h G => ?_
    show osInner R (a • osQ R F) (osQ R G) = _
    rw [← map_smul]
    show osInner R (osQ R (a • F)) (osQ R G) = conj a * osInner R (osQ R F) (osQ R G)
    rw [osInner_mk, osInner_mk, R.smul_left]
    rfl
  definite v := by
    induction v using osQ_induction R with | h F => ?_
    intro hv
    change osInner R (osQ R F) (osQ R F) = 0 at hv
    rw [osInner_mk] at hv
    show (nullSpace R).mkQ F = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_nullSpace, hv]
    rfl

instance instNormed : NormedAddCommGroup (OSSpace R) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := instCore R)

instance instInner : InnerProductSpace ℂ (OSSpace R) :=
  InnerProductSpace.ofCore (instCore R).toCore

lemma inner_osQ (F G : X → ℂ) : inner ℂ (osQ R F) (osQ R G) = R.B F G := rfl

lemma osQ_eq_zero_iff (F : X → ℂ) : osQ R F = 0 ↔ (R.B F F).re = 0 := by
  show (nullSpace R).mkQ F = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_nullSpace]

/-- **Gap YM-T01**: existence of the OS quotient Hilbert space. -/
theorem os_quotient_hilbert : Stmt_OSQuotientHilbert := by
  intro X R
  exact ⟨OSSpace R, instNormed R, instInner R, osQ R, osQ_surjective R, inner_osQ R,
    osQ_eq_zero_iff R⟩

end Construction

section Contraction

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma pow_symm (T : H →ₗ[ℂ] H) (hT : ∀ v w, inner ℂ v (T w) = inner ℂ (T v) w)
    (m : ℕ) (v w : H) : inner ℂ ((T ^ m) v) w = inner ℂ v ((T ^ m) w) := by
  induction m generalizing v w with
  | zero => simp
  | succ m ih =>
    have hc : (T ^ m) (T w) = T ((T ^ m) w) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']
    simp only [pow_succ, mul_apply_eq_comp]
    rw [ih, hc, hT]

lemma norm_pow_sq_le (T : H →ₗ[ℂ] H) (hT : ∀ v w, inner ℂ v (T w) = inner ℂ (T v) w)
    (m : ℕ) (v : H) :
    ‖(T ^ m) v‖ ^ 2 = (inner ℂ v ((T ^ (2 * m)) v)).re := by
  have h : inner ℂ ((T ^ m) v) ((T ^ m) v) = inner ℂ v ((T ^ (2 * m)) v) := by
    rw [pow_symm T hT, two_mul, pow_add, mul_apply_eq_comp]
  rw [← h, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

/-- Abstract OS contraction lemma: a symmetric operator with bounded moments
`‖⟪v, Tⁿ v⟫‖ ≤ C` satisfies `‖T v‖ ≤ ‖v‖`. -/
theorem norm_le_of_bounded_moments (T : H →ₗ[ℂ] H)
    (hT : ∀ v w, inner ℂ v (T w) = inner ℂ (T v) w) (v : H)
    (hC : ∃ C : ℝ, ∀ n : ℕ, ‖inner ℂ v ((T ^ n) v)‖ ≤ C) : ‖T v‖ ≤ ‖v‖ := by
  obtain ⟨C, hC⟩ := hC
  set s0 := ‖v‖ with hs0
  set s1 := ‖T v‖ with hs1
  -- ‖T^m v‖² ≤ ‖v‖ ‖T^(2m) v‖ (Cauchy–Schwarz)
  have hcs : ∀ m : ℕ, ‖(T ^ m) v‖ ^ 2 ≤ s0 * ‖(T ^ (2 * m)) v‖ := by
    intro m
    rw [norm_pow_sq_le T hT]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  -- ‖T^m v‖² ≤ C
  have hbd : ∀ m : ℕ, ‖(T ^ m) v‖ ^ 2 ≤ C := by
    intro m
    rw [norm_pow_sq_le T hT]
    exact (Complex.re_le_norm _).trans (hC _)
  by_cases h0 : s0 = 0
  · have hv : v = 0 := norm_eq_zero.mp h0
    simp [hs1, hs0, hv]
  have hs0pos : 0 < s0 := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  -- iteration: s1^(2^k) * s0 ≤ s0^(2^k) * ‖T^(2^k) v‖
  have hiter : ∀ k : ℕ, s1 ^ (2 ^ k) * s0 ≤ s0 ^ (2 ^ k) * ‖(T ^ (2 ^ k)) v‖ := by
    intro k
    induction k with
    | zero => simp [hs1, hs0, mul_comm]
    | succ k ih =>
      have hA : 0 ≤ s1 ^ (2 ^ k) * s0 := by positivity
      have hsq := pow_le_pow_left₀ hA ih 2
      have hc := hcs (2 ^ k)
      have e : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [e] at hc
      have hP : 0 ≤ s0 ^ (2 ^ k) := by positivity
      have key : (s1 ^ (2 ^ (k + 1)) * s0) * s0 ≤
          (s0 ^ (2 ^ (k + 1)) * ‖(T ^ (2 ^ (k + 1))) v‖) * s0 := by
        have e1 : (s1 ^ (2 ^ (k + 1)) * s0) * s0 = (s1 ^ (2 ^ k) * s0) ^ 2 := by
          rw [pow_succ, pow_mul]; ring
        have e2 : (s0 ^ (2 ^ (k + 1)) * ‖(T ^ (2 ^ (k + 1))) v‖) * s0 =
            (s0 ^ (2 ^ k)) ^ 2 * (s0 * ‖(T ^ (2 ^ (k + 1))) v‖) := by
          rw [pow_succ, pow_mul]; ring
        rw [e1, e2]
        calc (s1 ^ (2 ^ k) * s0) ^ 2 ≤ (s0 ^ 2 ^ k * ‖(T ^ 2 ^ k) v‖) ^ 2 := hsq
          _ = (s0 ^ (2 ^ k)) ^ 2 * ‖(T ^ 2 ^ k) v‖ ^ 2 := by ring
          _ ≤ (s0 ^ (2 ^ k)) ^ 2 * (s0 * ‖(T ^ (2 ^ (k + 1))) v‖) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
      exact le_of_mul_le_mul_right key hs0pos
  by_contra hlt
  rw [not_le] at hlt
  -- r = s1 / s0 > 1
  set r := s1 / s0 with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hs0pos]; linarith
  have hC0 : 0 ≤ C := (sq_nonneg _).trans (hbd 0)
  set D := Real.sqrt C
  have hnormD : ∀ m : ℕ, ‖(T ^ m) v‖ ≤ D := fun m =>
    Real.le_sqrt_of_sq_le (hbd m)
  have hrk : ∀ k : ℕ, r ^ (2 ^ k) ≤ D / s0 := by
    intro k
    have h := hiter k
    have hP : 0 < s0 ^ (2 ^ k) := by positivity
    rw [le_div_iff₀ hs0pos, hr, div_pow]
    rw [div_mul_eq_mul_div, div_le_iff₀ hP]
    calc s1 ^ 2 ^ k * s0 ≤ s0 ^ 2 ^ k * ‖(T ^ 2 ^ k) v‖ := h
      _ ≤ s0 ^ 2 ^ k * D := mul_le_mul_of_nonneg_left (hnormD _) hP.le
      _ = D * s0 ^ 2 ^ k := mul_comm _ _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D / s0) hr1
  have hle : r ^ n ≤ r ^ (2 ^ n) :=
    pow_le_pow_right₀ hr1.le (Nat.lt_two_pow_self).le
  linarith [hrk n]

end Contraction

section Transfer

variable {X : Type} (R : LatticeRP.ReflectionPositiveForm X) (τ : (X → ℂ) →ₗ[ℂ] (X → ℂ))

/-- A reflection-symmetric time shift preserves the OS null space. -/
lemma nullSpace_le_comap (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G) :
    nullSpace R ≤ (nullSpace R).comap τ := by
  intro F hF
  show (R.B (τ F) (τ F)).re = 0
  rw [← hsym, (R.eq_zero_of_norm_zero hF _).1]
  rfl

/-- The OS transfer operator `T [F] = [τ F]`. -/
def transfer (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G) : OSSpace R →ₗ[ℂ] OSSpace R :=
  (nullSpace R).mapQ (nullSpace R) τ (nullSpace_le_comap R τ hsym)

lemma transfer_osQ (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G) (F : X → ℂ) :
    transfer R τ hsym (osQ R F) = osQ R (τ F) := rfl

lemma transfer_pow_osQ (hsym : ∀ F G, R.B F (τ G) = R.B (τ F) G) (n : ℕ) (F : X → ℂ) :
    (transfer R τ hsym ^ n) (osQ R F) = osQ R ((τ ^ n) F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    rw [ih, transfer_osQ]

/-- **Gap YM-T02**: the OS transfer operator. -/
theorem os_transfer_operator : Stmt_OSTransferOperator := by
  intro X R τ hsym hpos hbd
  refine ⟨OSSpace R, instNormed R, instInner R, osQ R, transfer R τ hsym, osQ_surjective R,
    inner_osQ R, osQ_eq_zero_iff R, transfer_osQ R τ hsym, ?_, ?_, ?_⟩
  · intro v w
    induction v using osQ_induction R with | h F => ?_
    induction w using osQ_induction R with | h G => ?_
    rw [transfer_osQ, transfer_osQ, inner_osQ, inner_osQ, hsym]
  · intro v
    induction v using osQ_induction R with | h F => ?_
    rw [transfer_osQ, inner_osQ]
    exact hpos F
  · intro v
    induction v using osQ_induction R with | h F => ?_
    apply norm_le_of_bounded_moments
    · intro v w
      induction v using osQ_induction R with | h F => ?_
      induction w using osQ_induction R with | h G => ?_
      rw [transfer_osQ, transfer_osQ, inner_osQ, inner_osQ, hsym]
    · obtain ⟨C, hC⟩ := hbd F
      exact ⟨C, fun n => by rw [transfer_pow_osQ, inner_osQ]; exact hC n⟩

end Transfer

end YangMillsMassGap.Research.OSTransferMatrix
