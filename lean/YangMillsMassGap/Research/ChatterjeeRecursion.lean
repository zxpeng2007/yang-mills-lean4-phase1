import YangMillsMassGap.Research.LoopEquations
import YangMillsMassGap.Research.LatticeSchwingerDyson
import YangMillsMassGap.Research.MultiLinkLoopEq

/-!
# Generalized Gell-Mann basis of `su(N)` and Fierz/Casimir identities (`YM-SD03`)

For every `N` we construct an explicit basis of `su(N)`, indexed by

* ordered off-diagonal pairs `(j, k)` with `j ≠ k` (for `j < k` the symmetric
  generator `(i/2)(E_jk + E_kj)`, for `j > k` the antisymmetric generator
  `(1/2)(E_kj - E_jk)`), and
* a Cartan index `c : Fin (N - 1)`, giving the diagonal generator
  `(i/2) √(2/(l(l+1))) (∑_{m<l} E_mm - l E_ll)` with `l = c + 1`.

These are `T_a = (i/2) λ_a` with `λ_a` the standard generalized Gell-Mann matrices.
We prove: cardinality `N² - 1`, membership in `su(N)` (`LoopEquations.IsInsuN`),
orthonormality `Tr(T_a T_b) = -½ δ_ab`, the general Fierz identity, the quadratic
Casimir identity `∑ T_a² = -C_F(N) • 1` with `C_F = LoopEquations.quadraticCasimir`,
and completeness `X = ∑_a (-2 Tr(T_a X)) T_a` for `X ∈ su(N)`.
-/

noncomputable section

open scoped BigOperators

namespace YangMillsMassGap.Research.ChatterjeeRecursion

open Complex

/-! ## 1. Real Cartan vectors -/

/-- Unnormalized `l`-th Cartan vector: `1` on `m < l`, `-l` at `m = l`, `0` beyond. -/
def cartanVec (l m : ℕ) : ℝ := if m < l then 1 else if m = l then -(l : ℝ) else 0

/-- Normalized Cartan coefficient `√(2/(l(l+1))) · cartanVec l m`. -/
def cartanCoeff (l m : ℕ) : ℝ := Real.sqrt (2 / ((l : ℝ) * (l + 1))) * cartanVec l m

lemma cartanVec_of_gt {l m : ℕ} (h : l < m) : cartanVec l m = 0 := by
  unfold cartanVec; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma cartanVec_of_lt {l m : ℕ} (h : m < l) : cartanVec l m = 1 := by
  unfold cartanVec; rw [ite_eq_left h]

lemma cartanVec_self (l : ℕ) : cartanVec l l = -(l : ℝ) := by
  unfold cartanVec; simp

lemma sum_range_of_eq_one (l : ℕ) {f : ℕ → ℝ} (hf : ∀ m, m < l → f m = 1) :
    ∑ m ∈ Finset.range l, f m = l := by
  rw [Finset.sum_congr rfl (fun m hm => hf m (Finset.mem_range.mp hm))]
  simp

/-- Extending a range sum past the support of `cartanVec l`. -/
lemma sum_range_cartanVec_extend (l n : ℕ) (hl : l < n) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.range n, cartanVec l m * g m =
      ∑ m ∈ Finset.range (l + 1), cartanVec l m * g m := by
  induction n, hl using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, cartanVec_of_gt (by omega), zero_mul, add_zero]

/-- Each Cartan vector is orthogonal to `(1, …, 1)`. -/
lemma sum_cartanVec {l n : ℕ} (hl : l < n) : ∑ m ∈ Finset.range n, cartanVec l m = 0 := by
  have := sum_range_cartanVec_extend l n hl (fun _ => 1)
  simp only [mul_one] at this
  rw [this, Finset.sum_range_succ, sum_range_of_eq_one l (fun m hm => cartanVec_of_lt hm),
    cartanVec_self]
  ring

/-- Mutual orthogonality of the Cartan vectors. -/
lemma dot_cartanVec {l l' n : ℕ} (hl : l < n) (hl' : l' < n) :
    ∑ m ∈ Finset.range n, cartanVec l m * cartanVec l' m =
      if l = l' then (l : ℝ) * (l + 1) else 0 := by
  rcases lt_trichotomy l l' with h | h | h
  · rw [ite_eq_right (by omega), sum_range_cartanVec_extend l n hl]
    rw [Finset.sum_congr rfl (fun m hm => by
      rw [cartanVec_of_lt (show m < l' by have := Finset.mem_range.mp hm; omega), mul_one])]
    rw [Finset.sum_range_succ, sum_range_of_eq_one l (fun m hm => cartanVec_of_lt hm),
      cartanVec_self]
    ring
  · subst h
    rw [ite_eq_left rfl, sum_range_cartanVec_extend l n hl, Finset.sum_range_succ,
      sum_range_of_eq_one l (fun m hm => by rw [cartanVec_of_lt hm]; ring), cartanVec_self]
    ring
  · rw [ite_eq_right (by omega)]
    simp_rw [mul_comm (cartanVec l _)]
    rw [sum_range_cartanVec_extend l' n hl']
    rw [Finset.sum_congr rfl (fun m hm => by
      rw [cartanVec_of_lt (show m < l by have := Finset.mem_range.mp hm; omega), mul_one])]
    rw [Finset.sum_range_succ, sum_range_of_eq_one l' (fun m hm => cartanVec_of_lt hm),
      cartanVec_self]
    ring

/-- Completeness of the Cartan vectors on the traceless diagonal subspace. -/
lemma complete_cartanVec (n : ℕ) (hn : 1 ≤ n) : ∀ a c : ℕ, a < n → c < n →
    ∑ l ∈ Finset.Ico 1 n, 2 / ((l : ℝ) * (l + 1)) * (cartanVec l a * cartanVec l c) =
      2 * ((if a = c then 1 else 0) - 1 / (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro a c ha hc
    have : a = 0 := by omega
    have : c = 0 := by omega
    subst a; subst c; simp
  | succ n hn ih =>
    intro a c ha hc
    rw [Finset.sum_Ico_succ_top hn]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hac : a < n ∧ c < n
    · rw [ih a c hac.1 hac.2, cartanVec_of_lt hac.1, cartanVec_of_lt hac.2]
      push_cast
      field_simp
      ring
    · have hzero : ∑ l ∈ Finset.Ico 1 n,
          2 / ((l : ℝ) * (l + 1)) * (cartanVec l a * cartanVec l c) = 0 := by
        apply Finset.sum_eq_zero
        intro l hl
        have hl' := (Finset.mem_Ico.mp hl).2
        rcases Nat.lt_or_ge a n with h1 | h1
        · rw [cartanVec_of_gt (l := l) (m := c) (by omega)]; ring
        · rw [cartanVec_of_gt (l := l) (m := a) (by omega)]; ring
      rw [hzero]
      rcases Nat.lt_or_ge a n with h1 | h1
      · have hc' : c = n := by omega
        subst hc'
        rw [cartanVec_of_lt h1, cartanVec_self, ite_eq_right (by omega)]
        push_cast
        field_simp
        ring
      · have ha' : a = n := by omega
        subst ha'
        rcases Nat.lt_or_ge c a with h2 | h2
        · rw [cartanVec_of_lt h2, cartanVec_self, ite_eq_right (by omega)]
          push_cast
          field_simp
          ring
        · have : c = a := by omega
          subst this
          rw [cartanVec_self, ite_eq_left rfl]
          push_cast
          field_simp
          ring

lemma cartanCoeff_mul (l a c : ℕ) :
    cartanCoeff l a * cartanCoeff l c =
      2 / ((l : ℝ) * (l + 1)) * (cartanVec l a * cartanVec l c) := by
  have h0 : (0 : ℝ) ≤ 2 / ((l : ℝ) * (l + 1)) := by positivity
  unfold cartanCoeff
  have := Real.mul_self_sqrt h0
  calc _ = (Real.sqrt (2 / ((l : ℝ) * (l + 1))) * Real.sqrt (2 / ((l : ℝ) * (l + 1)))) *
        (cartanVec l a * cartanVec l c) := by ring
    _ = _ := by rw [this]

/-- Orthonormality of the normalized Cartan vectors (`1 ≤ l, l' < n`). -/
lemma dot_cartanCoeff {l l' n : ℕ} (h1 : 1 ≤ l) (h1' : 1 ≤ l') (hl : l < n) (hl' : l' < n) :
    ∑ m ∈ Finset.range n, cartanCoeff l m * cartanCoeff l' m = if l = l' then 2 else 0 := by
  by_cases h : l = l'
  · subst h
    simp_rw [cartanCoeff_mul]
    rw [← Finset.mul_sum, dot_cartanVec hl hl]
    simp only [↓reduceIte]
    have : (0 : ℝ) < l := by exact_mod_cast h1
    field_simp
  · unfold cartanCoeff
    simp_rw [show ∀ m, Real.sqrt (2 / ((l : ℝ) * (l + 1))) * cartanVec l m *
        (Real.sqrt (2 / ((l' : ℝ) * (l' + 1))) * cartanVec l' m) =
        (Real.sqrt (2 / ((l : ℝ) * (l + 1))) * Real.sqrt (2 / ((l' : ℝ) * (l' + 1)))) *
          (cartanVec l m * cartanVec l' m) from fun m => by ring]
    rw [← Finset.mul_sum, dot_cartanVec hl hl', ite_eq_right h, ite_eq_right h, mul_zero]

/-- Reindex a sum over the Cartan index `Fin (N - 1)` as a sum over `l ∈ [1, N)`. -/
lemma sum_fin_pred_eq_Ico (N : ℕ) (g : ℕ → ℂ) :
    ∑ c : Fin (N - 1), g (c.val + 1) = ∑ l ∈ Finset.Ico 1 N, g l := by
  rw [Finset.sum_Ico_eq_sum_range, Fin.sum_univ_eq_sum_range (fun c => g (c + 1))]
  simp only [add_comm]

/-! ## 2. The explicit generalized Gell-Mann basis -/

/-- Index type of the generalized Gell-Mann basis: ordered off-diagonal pairs
    (`j < k` symmetric, `j > k` antisymmetric) together with `N - 1` Cartan indices. -/
abbrev GellMannIndex (N : ℕ) : Type := {p : Fin N × Fin N // p.1 ≠ p.2} ⊕ Fin (N - 1)

/-- Entry `(a, b)` of the off-diagonal generator labelled by `(j, k)`:
    `(i/2)(E_jk + E_kj)` if `j < k`, and `(1/2)(E_kj - E_jk)` otherwise. -/
def offEntry {N : ℕ} (j k a b : Fin N) : ℂ :=
  if j < k then (I / 2) * ((if a = j ∧ b = k then 1 else 0) + (if a = k ∧ b = j then 1 else 0))
  else (1 / 2) * ((if a = k ∧ b = j then 1 else 0) - (if a = j ∧ b = k then 1 else 0))

/-- The anti-Hermitian generalized Gell-Mann generators `T_a = (i/2) λ_a` of `su(N)`. -/
def gellMann (N : ℕ) : GellMannIndex N → Matrix (Fin N) (Fin N) ℂ
  | Sum.inl p => Matrix.of fun a b => offEntry p.1.1 p.1.2 a b
  | Sum.inr c => Matrix.of fun a b =>
      if a = b then (I / 2) * ((cartanCoeff (c.val + 1) a.val : ℝ) : ℂ) else 0

lemma gellMann_inl_apply {N : ℕ} (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (a b : Fin N) :
    gellMann N (Sum.inl p) a b = offEntry p.1.1 p.1.2 a b := rfl

lemma gellMann_inr_apply {N : ℕ} (c : Fin (N - 1)) (a b : Fin N) :
    gellMann N (Sum.inr c) a b =
      if a = b then (I / 2) * ((cartanCoeff (c.val + 1) a.val : ℝ) : ℂ) else 0 := rfl

lemma offEntry_diag {N : ℕ} (j a b : Fin N) : offEntry j j a b = 0 := by
  unfold offEntry; simp

lemma offEntry_same {N : ℕ} {j k : Fin N} (h : j ≠ k) (a : Fin N) : offEntry j k a a = 0 := by
  have e1 : ¬(a = j ∧ a = k) := fun h' => h (h'.1 ▸ h'.2)
  have e2 : ¬(a = k ∧ a = j) := fun h' => h (h'.2 ▸ h'.1)
  unfold offEntry
  simp [e1, e2]

lemma offEntry_lt {N : ℕ} {j k : Fin N} (h : j < k) (a b : Fin N) :
    offEntry j k a b =
      (I / 2) * ((if a = j ∧ b = k then 1 else 0) + (if a = k ∧ b = j then 1 else 0)) := by
  unfold offEntry; rw [ite_eq_left h]

lemma offEntry_gt {N : ℕ} {j k : Fin N} (h : j < k) (a b : Fin N) :
    offEntry k j a b =
      (1 / 2) * ((if a = j ∧ b = k then 1 else 0) - (if a = k ∧ b = j then 1 else 0)) := by
  unfold offEntry; rw [ite_eq_right (not_lt_of_gt h)]

lemma offEntry_support {N : ℕ} {j k a b : Fin N} (h : offEntry j k a b ≠ 0) :
    (a = j ∧ b = k) ∨ (a = k ∧ b = j) := by
  by_contra hc
  have e1 : ¬(a = j ∧ b = k) := fun h' => hc (Or.inl h')
  have e2 : ¬(a = k ∧ b = j) := fun h' => hc (Or.inr h')
  apply h
  unfold offEntry
  simp [e1, e2]

/-! ## 3. Cardinality, `su(N)` membership, orthonormality -/

lemma card_gellMannIndex (N : ℕ) : Fintype.card (GellMannIndex N) = N ^ 2 - 1 := by
  rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_fin]
  have : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2) =
      (Finset.univ : Finset (Fin N)).offDiag := by
    ext p; simp [Finset.mem_offDiag]
  rw [this, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [Nat.pow_two]
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0; rfl
  · have := Nat.le_mul_self N
    generalize N * N = M at this ⊢
    omega

lemma star_offEntry {N : ℕ} (j k a b : Fin N) : star (offEntry j k b a) = -offEntry j k a b := by
  have e1 : (b = j ∧ a = k) ↔ (a = k ∧ b = j) := and_comm
  have e2 : (b = k ∧ a = j) ↔ (a = j ∧ b = k) := and_comm
  unfold offEntry
  simp only [e1, e2]
  split_ifs <;> simp <;> ring

lemma gellMann_isInsuN (N : ℕ) (a : GellMannIndex N) : LoopEquations.IsInsuN (gellMann N a) := by
  constructor
  · ext x y
    rw [Matrix.star_apply, Matrix.neg_apply]
    cases a with
    | inl p => rw [gellMann_inl_apply, gellMann_inl_apply, star_offEntry]
    | inr c =>
      rw [gellMann_inr_apply, gellMann_inr_apply]
      by_cases hxy : x = y
      · subst hxy
        simp
        ring
      · simp [hxy, Ne.symm hxy]
  · cases a with
    | inl p =>
      simp only [Matrix.trace, Matrix.diag, gellMann_inl_apply, offEntry_same p.2]
      simp
    | inr c =>
      simp only [Matrix.trace, Matrix.diag, gellMann_inr_apply, ite_true]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum]
      have : ∑ x : Fin N, cartanCoeff (c.val + 1) x.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun m => cartanCoeff (c.val + 1) m)]
        unfold cartanCoeff
        rw [← Finset.mul_sum, sum_cartanVec (by omega), mul_zero]
      rw [this]; simp

lemma trace_mul_eq_sum {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (A * B) = ∑ x, ∑ y, A x y * B y x := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

lemma trace_off_off {N : ℕ} (p q : {p : Fin N × Fin N // p.1 ≠ p.2}) :
    Matrix.trace (gellMann N (Sum.inl p) * gellMann N (Sum.inl q)) =
      if p = q then (-1 / 2 : ℂ) else 0 := by
  rw [trace_mul_eq_sum]
  simp only [gellMann_inl_apply]
  rw [← Fintype.sum_prod_type' (fun x y => offEntry p.1.1 p.1.2 x y * offEntry q.1.1 q.1.2 y x)]
  obtain ⟨⟨j, k⟩, hjk⟩ := p
  obtain ⟨⟨j', k'⟩, hjk'⟩ := q
  simp only at hjk hjk' ⊢
  have hne : ((j, k) : Fin N × Fin N) ≠ (k, j) := by simp [hjk]
  rw [Fintype.sum_eq_add (j, k) (k, j) hne (fun z hz => by
    have : offEntry j k z.1 z.2 = 0 := by
      by_contra h
      rcases offEntry_support h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hz.1 (Prod.ext h1 h2)
      · exact hz.2 (Prod.ext h1 h2)
    rw [this, zero_mul])]
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  unfold offEntry
  rcases lt_or_gt_of_ne hjk with h | h <;> rcases lt_or_gt_of_ne hjk' with h' | h' <;>
    by_cases h1 : j = j' <;> by_cases h2 : k = k' <;> by_cases h3 : j = k' <;>
    by_cases h4 : k = j' <;> simp_all [lt_asymm, Complex.ext_iff] <;> ring_nf

lemma trace_gellMann (N : ℕ) (a b : GellMannIndex N) :
    Matrix.trace (gellMann N a * gellMann N b) = if a = b then (-1 / 2 : ℂ) else 0 := by
  cases a with
  | inl p =>
    cases b with
    | inl q =>
      rw [trace_off_off]
      simp only [Sum.inl.injEq]
    | inr d =>
      rw [trace_mul_eq_sum]
      simp [gellMann_inl_apply, gellMann_inr_apply, offEntry_same p.2]
  | inr c =>
    cases b with
    | inl q =>
      rw [trace_mul_eq_sum]
      simp [gellMann_inl_apply, gellMann_inr_apply, offEntry_same q.2]
    | inr d =>
      rw [trace_mul_eq_sum]
      simp only [gellMann_inr_apply, mul_ite, ite_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hterm : ∀ x : Fin N, I / 2 * ((cartanCoeff (c.val + 1) x.val : ℝ) : ℂ) *
          (I / 2 * ((cartanCoeff (d.val + 1) x.val : ℝ) : ℂ)) =
          -(1 / 4) * ((cartanCoeff (c.val + 1) x.val * cartanCoeff (d.val + 1) x.val : ℝ) : ℂ) := by
        intro x; push_cast; ring_nf; rw [Complex.I_sq]; ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum,
        Fin.sum_univ_eq_sum_range (fun m => cartanCoeff (c.val + 1) m * cartanCoeff (d.val + 1) m),
        dot_cartanCoeff (by omega) (by omega) (by omega) (by omega)]
      by_cases hcd : c = d
      · subst hcd; simp; ring
      · have h2 : c.val ≠ d.val := fun h => hcd (Fin.ext h)
        simp [h2, hcd]

/-! ## 4. Fierz identity -/

lemma off_fierz {N : ℕ} (i j k l : Fin N) :
    ∑ x : {p : Fin N × Fin N // p.1 ≠ p.2}, offEntry x.1.1 x.1.2 i j * offEntry x.1.1 x.1.2 k l =
      if i = j then 0 else -(1 / 2) * ((if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  have hsub := Fintype.sum_subtype_add_sum_subtype (fun p : Fin N × Fin N => p.1 ≠ p.2)
    (fun p => offEntry p.1 p.2 i j * offEntry p.1 p.2 k l)
  have h0 : ∑ x : {p : Fin N × Fin N // ¬ p.1 ≠ p.2},
      offEntry x.1.1 x.1.2 i j * offEntry x.1.1 x.1.2 k l = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hx : x.1.1 = x.1.2 := not_not.mp x.2
    rw [← hx, offEntry_diag, zero_mul]
  rw [h0, add_zero] at hsub
  rw [hsub]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p.1 = p.2
    · rw [← hp, offEntry_diag, zero_mul]
    · rw [offEntry_same hp, zero_mul]
  · rw [ite_eq_right hij]
    have hne : ((i, j) : Fin N × Fin N) ≠ (j, i) := by simp [hij]
    rw [Fintype.sum_eq_add (i, j) (j, i) hne (fun z hz => by
      have : offEntry z.1 z.2 i j = 0 := by
        by_contra h
        rcases offEntry_support h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hz.1 (Prod.ext h1.symm h2.symm)
        · exact hz.2 (Prod.ext h2.symm h1.symm)
      rw [this, zero_mul])]
    have hB : (if i = l then (1 : ℂ) else 0) * (if j = k then 1 else 0) =
        if k = j ∧ l = i then 1 else 0 := by
      by_cases h1 : i = l
      · subst h1
        by_cases h2 : j = k
        · subst h2; simp
        · have h3 : ¬k = j := fun h => h2 h.symm
          simp [h2, h3]
      · have h3 : ¬l = i := fun h => h1 h.symm
        simp [h1, h3]
    rw [hB]
    have hA1 : ¬(i = j ∧ j = i) := fun h' => hij h'.1
    rcases lt_or_gt_of_ne hij with h | h
    · rw [offEntry_lt h, offEntry_lt h, offEntry_gt h, offEntry_gt h]
      simp only [and_self, ite_true, hA1, ite_false]
      linear_combination
        (((if k = i ∧ l = j then (1 : ℂ) else 0) + (if k = j ∧ l = i then 1 else 0)) / 4) *
          Complex.I_sq
    · rw [offEntry_lt h, offEntry_lt h, offEntry_gt h, offEntry_gt h]
      simp only [and_self, ite_true, hA1, ite_false]
      linear_combination
        (((if k = i ∧ l = j then (1 : ℂ) else 0) + (if k = j ∧ l = i then 1 else 0)) / 4) *
          Complex.I_sq

lemma cartan_fierz {N : ℕ} (i j k l : Fin N) :
    ∑ c : Fin (N - 1), gellMann N (Sum.inr c) i j * gellMann N (Sum.inr c) k l =
      if i = j ∧ k = l then -(1 / 2) * ((if i = k then 1 else 0) - 1 / (N : ℂ)) else 0 := by
  simp only [gellMann_inr_apply]
  by_cases h : i = j ∧ k = l
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true]
    have hterm : ∀ c : Fin (N - 1), I / 2 * ((cartanCoeff (c.val + 1) i.val : ℝ) : ℂ) *
        (I / 2 * ((cartanCoeff (c.val + 1) k.val : ℝ) : ℂ)) =
        -(1 / 4) * ((cartanCoeff (c.val + 1) i.val * cartanCoeff (c.val + 1) k.val : ℝ) : ℂ) := by
      intro c; push_cast; ring_nf; rw [Complex.I_sq]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hre := sum_fin_pred_eq_Ico N
      (fun l => ((cartanCoeff l i.val * cartanCoeff l k.val : ℝ) : ℂ))
    rw [hre, ← Complex.ofReal_sum]
    simp_rw [cartanCoeff_mul]
    rw [complete_cartanVec N (by have := i.isLt; omega) i.val k.val i.isLt k.isLt]
    by_cases hik : i = k
    · subst hik; simp; ring
    · have : i.val ≠ k.val := fun h => hik (Fin.ext h)
      simp [this, hik]; ring
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hij : i = j
    · have : k ≠ l := fun h' => h ⟨hij, h'⟩
      simp [this]
    · simp [hij]

/-- **General `su(N)` Fierz identity** for the generalized Gell-Mann basis. -/
theorem gellMann_fierz {N : ℕ} (i j k l : Fin N) :
    ∑ a, gellMann N a i j * gellMann N a k l =
      (-1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0)) := by
  rw [Fintype.sum_sum_type]
  simp only [gellMann_inl_apply]
  rw [off_fierz, cartan_fierz]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> simp_all <;> ring

/-! ## 5. Casimir and completeness -/

/-- Quadratic Casimir: `∑_a T_a T_a = -C_F(N) • 1` with `C_F(N) = (N² - 1)/(2N)`. -/
theorem gellMann_casimir {N : ℕ} (hN : 1 ≤ N) :
    ∑ a, gellMann N a * gellMann N a =
      -((LoopEquations.quadraticCasimir N : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i l
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [gellMann_fierz]
  unfold LoopEquations.quadraticCasimir
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  by_cases hil : i = l
  · subst hil
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  · simp [hil]

/-- Completeness: every `X ∈ su(N)` expands as `X = ∑_a (-2 Tr(T_a X)) T_a`. -/
theorem gellMann_complete {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : LoopEquations.IsInsuN X) :
    X = ∑ a, (-2 * Matrix.trace (gellMann N a * X)) • gellMann N a := by
  ext i l
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, trace_mul_eq_sum]
  have hre : ∑ a, (-2 * ∑ x, ∑ y, gellMann N a x y * X y x) * gellMann N a i l =
      ∑ x, ∑ y, (-2 * X y x) * ∑ a, gellMann N a i l * gellMann N a x y := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  rw [hre]
  simp_rw [gellMann_fierz]
  have htr : ∑ x, X x x = 0 := hX.2
  have key : ∀ x y : Fin N, (-2 * X y x) * ((-1 / 2 : ℂ) *
      ((if i = y then 1 else 0) * (if l = x then 1 else 0) -
        (1 / (N : ℂ)) * (if i = l then 1 else 0) * (if x = y then 1 else 0))) =
      (if i = y then 1 else 0) * ((if l = x then 1 else 0) * X y x) -
        (1 / (N : ℂ)) * (if i = l then 1 else 0) * ((if x = y then 1 else 0) * X y x) := by
    intro x y; ring
  simp_rw [key, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [htr]

/-! ## 6. Explicit matrix form of the basis -/

/-- Symmetric off-diagonal generator: `T_{(j,k)} = (i/2)(E_jk + E_kj)` for `j < k`. -/
lemma gellMann_sym {N : ℕ} {j k : Fin N} (h : j < k) :
    gellMann N (Sum.inl ⟨(j, k), h.ne⟩) =
      (I / 2) • (Matrix.single j k (1 : ℂ) + Matrix.single k j 1) := by
  ext a b
  rw [gellMann_inl_apply, offEntry_lt h]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
  have e1 : (j = a ∧ k = b) ↔ (a = j ∧ b = k) :=
    ⟨fun h' => ⟨h'.1.symm, h'.2.symm⟩, fun h' => ⟨h'.1.symm, h'.2.symm⟩⟩
  have e2 : (k = a ∧ j = b) ↔ (a = k ∧ b = j) :=
    ⟨fun h' => ⟨h'.1.symm, h'.2.symm⟩, fun h' => ⟨h'.1.symm, h'.2.symm⟩⟩
  simp only [e1, e2]

/-- Antisymmetric off-diagonal generator: `T_{(k,j)} = (1/2)(E_jk - E_kj)` for `j < k`. -/
lemma gellMann_antisym {N : ℕ} {j k : Fin N} (h : j < k) :
    gellMann N (Sum.inl ⟨(k, j), h.ne'⟩) =
      (1 / 2 : ℂ) • (Matrix.single j k (1 : ℂ) - Matrix.single k j 1) := by
  ext a b
  rw [gellMann_inl_apply, offEntry_gt h]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
  have e1 : (j = a ∧ k = b) ↔ (a = j ∧ b = k) :=
    ⟨fun h' => ⟨h'.1.symm, h'.2.symm⟩, fun h' => ⟨h'.1.symm, h'.2.symm⟩⟩
  have e2 : (k = a ∧ j = b) ↔ (a = k ∧ b = j) :=
    ⟨fun h' => ⟨h'.1.symm, h'.2.symm⟩, fun h' => ⟨h'.1.symm, h'.2.symm⟩⟩
  simp only [e1, e2]

/-- Cartan generator `c`, with `l = c + 1`:
    `T_c = (i/2) √(2/(l(l+1))) (∑_{m<l} E_mm - l E_ll)`. -/
lemma gellMann_cartan {N : ℕ} (c : Fin (N - 1)) :
    gellMann N (Sum.inr c) = Matrix.diagonal (fun m : Fin N =>
      (I / 2) * (((Real.sqrt (2 / (((c.val : ℝ) + 1) * ((c.val : ℝ) + 2))) *
        (if m.val < c.val + 1 then 1 else if m.val = c.val + 1 then -((c.val : ℝ) + 1) else 0)
          : ℝ) : ℂ))) := by
  ext a b
  rw [gellMann_inr_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, cartanCoeff, cartanVec]
    push_cast
    ring_nf
  · simp [hab]

/-! ## 7. Canonical gap specification (`YM-SD03`) -/

/-- **Gap YM-SD03**: for every `N ≥ 2`, the explicit generalized Gell-Mann family
    `gellMann N : GellMannIndex N → Matrix (Fin N) (Fin N) ℂ` (pinned by its explicit matrix
    form below) is an orthonormal basis of `su(N)` (`LoopEquations.IsInsuN`) of size `N² - 1`
    with respect to `-2 Tr`, satisfying the general Fierz identity, the quadratic Casimir
    identity `∑ T_a² = -C_F(N) • 1` with `C_F = LoopEquations.quadraticCasimir`, and
    completeness `X = ∑_a (-2 Tr(T_a X)) T_a` for all `X ∈ su(N)`. -/
def Stmt_SUNGellMannFierz : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    -- (a) cardinality
    Fintype.card (GellMannIndex N) = N ^ 2 - 1 ∧
    -- (b) each generator lies in `su(N)`
    (∀ a : GellMannIndex N, LoopEquations.IsInsuN (gellMann N a)) ∧
    -- (c) orthonormality `Tr(T_a T_b) = -½ δ_ab`
    (∀ a b : GellMannIndex N,
      Matrix.trace (gellMann N a * gellMann N b) = if a = b then (-1 / 2 : ℂ) else 0) ∧
    -- (d) general Fierz identity
    (∀ i j k l : Fin N, ∑ a : GellMannIndex N, gellMann N a i j * gellMann N a k l =
      (-1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (1 / (N : ℂ)) * (if i = j then 1 else 0) * (if k = l then 1 else 0))) ∧
    -- (e) quadratic Casimir
    (∑ a : GellMannIndex N, gellMann N a * gellMann N a =
      -((LoopEquations.quadraticCasimir N : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) ∧
    -- (f) completeness on `su(N)`
    (∀ X : Matrix (Fin N) (Fin N) ℂ, LoopEquations.IsInsuN X →
      X = ∑ a : GellMannIndex N, (-2 * Matrix.trace (gellMann N a * X)) • gellMann N a) ∧
    -- (g) explicit matrix form of every generator
    (∀ (j k : Fin N) (h : j < k),
      gellMann N (Sum.inl ⟨(j, k), h.ne⟩) =
        (Complex.I / 2) • (Matrix.single j k (1 : ℂ) + Matrix.single k j 1) ∧
      gellMann N (Sum.inl ⟨(k, j), h.ne'⟩) =
        (1 / 2 : ℂ) • (Matrix.single j k (1 : ℂ) - Matrix.single k j 1)) ∧
    (∀ c : Fin (N - 1), gellMann N (Sum.inr c) = Matrix.diagonal (fun m : Fin N =>
      (Complex.I / 2) * (((Real.sqrt (2 / (((c.val : ℝ) + 1) * ((c.val : ℝ) + 2))) *
        (if m.val < c.val + 1 then 1 else if m.val = c.val + 1 then -((c.val : ℝ) + 1) else 0)
          : ℝ) : ℂ))))

theorem sun_gellMann_fierz : Stmt_SUNGellMannFierz := by
  intro N hN
  exact ⟨card_gellMannIndex N, gellMann_isInsuN N, trace_gellMann N, gellMann_fierz,
    gellMann_casimir (by omega), gellMann_complete,
    fun _ _ h => ⟨gellMann_sym h, gellMann_antisym h⟩, gellMann_cartan⟩

end YangMillsMassGap.Research.ChatterjeeRecursion

/-! ## 8. General `SU(N)` Casimir-summed Makeenko–Migdal loop equation (`YM-SD04`)

With staple action `S(U) = -(β/N) Re Tr(A U)` and observables `F_a(U) = Tr(B T_a U)`, apply the
single-link Schwinger–Dyson identity `YM-SD02(b)` with `X = T_a` for every generator of the
explicit basis `gellMann N` and sum over `a`. The Casimir identity collapses
`∑_a Tr(B T_a T_a U) = -C_F Tr(B U)`, and the trace-form Fierz identity
`∑_a Tr(X T_a) Tr(Y T_a) = -½ (Tr(X Y) - (1/N) Tr X Tr Y)` merges the action variation into
the merged / backtracking / split Wilson-loop traces. -/

namespace YangMillsMassGap.Research.ChatterjeeRecursion

open MeasureTheory Complex

/-- General `su(N)` Fierz identity in trace form, summed over the explicit Gell-Mann basis. -/
theorem gellMann_fierz_trace {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a, Matrix.trace (X * gellMann N a) * Matrix.trace (Y * gellMann N a) =
      -(1 / 2 : ℂ) * (Matrix.trace (X * Y) - (1 / (N : ℂ)) * Matrix.trace X * Matrix.trace Y) := by
  simp only [trace_mul_eq_sum]
  have hre : ∀ a : GellMannIndex N,
      (∑ x, ∑ y, X x y * gellMann N a y x) * (∑ z, ∑ w, Y z w * gellMann N a w z) =
        ∑ x, ∑ y, ∑ z, ∑ w, X x y * Y z w * (gellMann N a y x * gellMann N a w z) := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  simp_rw [hre]
  have hswap : ∀ g : GellMannIndex N → Fin N → Fin N → Fin N → Fin N → ℂ,
      ∑ a, ∑ x, ∑ y, ∑ z, ∑ w, g a x y z w = ∑ x, ∑ y, ∑ z, ∑ w, ∑ a, g a x y z w := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [← Finset.mul_sum, gellMann_fierz]
  have key : ∀ x y z w : Fin N, X x y * Y z w * ((-1 / 2 : ℂ) *
      ((if y = z then 1 else 0) * (if x = w then 1 else 0) -
        (1 / (N : ℂ)) * (if y = x then 1 else 0) * (if w = z then 1 else 0))) =
      (-1 / 2 : ℂ) * ((if y = z then 1 else 0) * ((if x = w then 1 else 0) * (X x y * Y z w))) -
        (-1 / 2 : ℂ) * (1 / (N : ℂ)) * ((if y = x then 1 else 0) * X x y) *
          ((if w = z then 1 else 0) * Y z w) := by
    intro x y z w; ring
  simp_rw [key, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  simp [Matrix.trace, Matrix.diag]
  ring

/-- Casimir collapse: `∑_a Tr(B T_a T_a U) = -C_F(N) Tr(B U)`. -/
lemma gellMann_casimir_trace_collapse {N : ℕ} (hN : 1 ≤ N) (B U : Matrix (Fin N) (Fin N) ℂ) :
    ∑ a, Matrix.trace (B * gellMann N a * gellMann N a * U) =
      -((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B * U) := by
  have hlin : ∑ a, Matrix.trace (B * gellMann N a * gellMann N a * U) =
      Matrix.trace (B * (∑ a, gellMann N a * gellMann N a) * U) := by
    rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    simp only [Matrix.mul_assoc]
  rw [hlin, gellMann_casimir hN]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

/-- Fierz collapse of the action-variation sum for `U ∈ SU(N)`:
    `∑_a Tr(B T_a U) Re Tr(A T_a U) =
      ¼ (Tr(B A†) - Tr(B U A U) + (1/N) Tr(B U) (Tr(A U) - Tr(A† U†)))`. -/
lemma gellMann_fierz_action_sum {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (U : SUN N) :
    ∑ a, Matrix.trace (B * gellMann N a * U.1) *
        ((Matrix.trace (A * gellMann N a * U.1)).re : ℂ) =
      (1 / 4 : ℂ) * (Matrix.trace (B * star A) - Matrix.trace (B * U.1 * A * U.1) +
        (1 / (N : ℂ)) * Matrix.trace (B * U.1) *
          (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1))) := by
  have hpt : ∀ a, Matrix.trace (B * gellMann N a * U.1) *
      ((Matrix.trace (A * gellMann N a * U.1)).re : ℂ) =
      (1 / 2 : ℂ) * (Matrix.trace ((U.1 * B) * gellMann N a) *
          Matrix.trace ((U.1 * A) * gellMann N a) -
        Matrix.trace ((U.1 * B) * gellMann N a) *
          Matrix.trace (star (U.1 * A) * gellMann N a)) := by
    intro a
    have hcycB : Matrix.trace (B * gellMann N a * U.1) =
        Matrix.trace ((U.1 * B) * gellMann N a) := by
      rw [Matrix.trace_mul_comm (B * gellMann N a) U.1, Matrix.mul_assoc]
    have hcycA : Matrix.trace (A * gellMann N a * U.1) =
        Matrix.trace ((U.1 * A) * gellMann N a) := by
      rw [Matrix.trace_mul_comm (A * gellMann N a) U.1, Matrix.mul_assoc]
    rw [hcycB, hcycA, MultiLinkLoopEq.re_trace_mul_antiHermitian (U.1 * A) (gellMann N a)
      (gellMann_isInsuN N a).1]
    ring
  simp_rw [hpt]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, gellMann_fierz_trace, gellMann_fierz_trace]
  have hUu : star U.1 * U.1 = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_specialUnitaryGroup_iff).mp U.2).1
  have htr1 : Matrix.trace ((U.1 * B) * star (U.1 * A)) = Matrix.trace (B * star A) := by
    rw [star_mul, Matrix.mul_assoc, Matrix.trace_mul_comm U.1 (B * (star A * star U.1))]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hUu, Matrix.mul_one]
  have htr2 : Matrix.trace ((U.1 * B) * (U.1 * A)) = Matrix.trace (B * U.1 * A * U.1) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm U.1 (B * (U.1 * A))]
    simp only [Matrix.mul_assoc]
  have htr3 : Matrix.trace (U.1 * B) = Matrix.trace (B * U.1) := Matrix.trace_mul_comm U.1 B
  have htr4 : Matrix.trace (U.1 * A) = Matrix.trace (A * U.1) := Matrix.trace_mul_comm U.1 A
  have htr5 : Matrix.trace (star (U.1 * A)) = Matrix.trace (star A * star U.1) := by
    rw [star_mul]
  rw [htr1, htr2, htr3, htr4, htr5]
  ring

/-- **Exact Casimir-summed generator-free `SU(N)` Makeenko–Migdal single-link loop equation**
    on `SUNHaar.sunHaarMeasure N`. -/
theorem sun_casimir_makeenko_migdal {N : ℕ} (hN : 1 ≤ N) (β : ℝ)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U : SUN N,
      (-((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B * U.1) +
        ((β / (4 * N) : ℝ) : ℂ) *
          (Matrix.trace (B * star A) - Matrix.trace (B * U.1 * A * U.1) +
            (1 / (N : ℂ)) * Matrix.trace (B * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / N) * (Matrix.trace (A * U.1)).re) : ℂ)
      ∂(SUNHaar.sunHaarMeasure N) = 0 := by
  let w : SUN N → ℂ := fun U => (Real.exp ((β / N) * (Matrix.trace (A * U.1)).re) : ℂ)
  let f : Matrix (Fin N) (Fin N) ℂ → SUN N → ℂ := fun T U =>
    (Matrix.trace (B * T * T * U.1) +
      ((β / N : ℝ) : ℂ) * Matrix.trace (B * T * U.1) * ((Matrix.trace (A * T * U.1)).re : ℂ)) * w U
  have hf_int : ∀ T : Matrix (Fin N) (Fin N) ℂ, Integrable (f T) (SUNHaar.sunHaarMeasure N) := by
    intro T
    have hcont : Continuous (f T) := by
      have hU : Continuous (fun U : SUN N => U.1) := continuous_subtype_val
      have h1 : Continuous (fun U : SUN N => Matrix.trace (B * T * T * U.1)) :=
        MultiLinkLoopEq.continuous_matrix_trace.comp (continuous_const.mul hU)
      have h2 : Continuous (fun U : SUN N => Matrix.trace (B * T * U.1)) :=
        MultiLinkLoopEq.continuous_matrix_trace.comp (continuous_const.mul hU)
      have h3 : Continuous (fun U : SUN N => ((Matrix.trace (A * T * U.1)).re : ℂ)) :=
        Complex.continuous_ofReal.comp (Complex.continuous_re.comp
          (MultiLinkLoopEq.continuous_matrix_trace.comp (continuous_const.mul hU)))
      have hw : Continuous w :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_re.comp
            (MultiLinkLoopEq.continuous_matrix_trace.comp (continuous_const.mul hU)))))
      exact (h1.add ((continuous_const.mul h2).mul h3)).mul hw
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : ∀ a : GellMannIndex N,
      ∫ U : SUN N, f (gellMann N a) U ∂(SUNHaar.sunHaarMeasure N) = 0 := by
    intro a
    exact LatticeSchwingerDyson.schwinger_dyson_wilson (gellMann N a) (gellMann_isInsuN N a)
      β A (B * gellMann N a)
  have hsum : ∫ U : SUN N, ∑ a, f (gellMann N a) U ∂(SUNHaar.sunHaarMeasure N) = 0 := by
    rw [integral_finsetSum _ (fun a _ => hf_int (gellMann N a))]
    exact Finset.sum_eq_zero fun a _ => hzero a
  have hpt : ∀ U : SUN N, ∑ a, f (gellMann N a) U =
      (-((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B * U.1) +
        ((β / (4 * N) : ℝ) : ℂ) *
          (Matrix.trace (B * star A) - Matrix.trace (B * U.1 * A * U.1) +
            (1 / (N : ℂ)) * Matrix.trace (B * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) * w U := by
    intro U
    have hrew : ∑ a, f (gellMann N a) U =
        (∑ a, Matrix.trace (B * gellMann N a * gellMann N a * U.1) +
          ((β / N : ℝ) : ℂ) * ∑ a, Matrix.trace (B * gellMann N a * U.1) *
            ((Matrix.trace (A * gellMann N a * U.1)).re : ℂ)) * w U := by
      simp only [f, ← Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hrew, gellMann_casimir_trace_collapse hN, gellMann_fierz_action_sum]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  simpa only [funext hpt, w] using hsum

/-- At `N = 2` the general integrand coincides pointwise with the `YM-ML01(b)` integrand. -/
lemma sun_casimir_integrand_two (β : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (U : SUN 2) :
    (-((LoopEquations.quadraticCasimir 2 : ℝ) : ℂ) * Matrix.trace (B * U.1) +
        ((β / (4 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (Matrix.trace (B * star A) - Matrix.trace (B * U.1 * A * U.1) +
            (1 / ((2 : ℕ) : ℂ)) * Matrix.trace (B * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / ((2 : ℕ) : ℝ)) * (Matrix.trace (A * U.1)).re) : ℂ) =
      (-(3 / 4 : ℂ) * Matrix.trace (B * U.1) +
        ((β / 8 : ℝ) : ℂ) *
          (Matrix.trace (B * star A) -
            Matrix.trace (B * U.1 * A * U.1) +
            (1 / 2 : ℂ) * Matrix.trace (B * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / 2) * (Matrix.trace (A * U.1)).re) : ℂ) := by
  have hC : LoopEquations.quadraticCasimir 2 = 3 / 4 := by
    unfold LoopEquations.quadraticCasimir; norm_num
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h2c : ((2 : ℕ) : ℂ) = 2 := by norm_num
  have h8 : β / (4 * (2 : ℝ)) = β / 8 := by ring
  rw [hC, h2, h2c, h8]
  push_cast
  ring

/-- **Gap YM-SD04**: exact general `SU(N)` (`N ≥ 2`) Casimir-summed, generator-free
    Makeenko–Migdal single-link loop equation on `SUNHaar.sunHaarMeasure N`.
    (0) the explicit generalized Gell-Mann basis `gellMann N` is pinned by `Stmt_SUNGellMannFierz`
    (card `N² - 1`, `su(N)` membership, orthonormality, explicit matrix entries);
    (a) the general Fierz identity in trace form, summed over that basis;
    (b) the loop equation with staple action `S(U) = -(β/N) Re Tr(A U)`, observable `Tr(B U)`
        and `C_F = LoopEquations.quadraticCasimir N`;
    (c) consistency with `YM-ML01(b)`: `C_F(2) = 3/4`, the `N = 2` integrand of (b) equals the
        `YM-ML01(b)` integrand pointwise, and `YM-ML01(b)` holds. -/
def Stmt_SUNCasimirMakeenkoMigdal : Prop :=
  Stmt_SUNGellMannFierz ∧
  (∀ N : ℕ, 2 ≤ N → ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
    ∑ a : GellMannIndex N, Matrix.trace (X * gellMann N a) * Matrix.trace (Y * gellMann N a) =
      -(1 / 2 : ℂ) * (Matrix.trace (X * Y) - (1 / (N : ℂ)) * Matrix.trace X * Matrix.trace Y)) ∧
  (∀ N : ℕ, 2 ≤ N → ∀ (β : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ),
    ∫ U : SUN N,
      (-((LoopEquations.quadraticCasimir N : ℝ) : ℂ) * Matrix.trace (B * U.1) +
        ((β / (4 * N) : ℝ) : ℂ) *
          (Matrix.trace (B * star A) - Matrix.trace (B * U.1 * A * U.1) +
            (1 / (N : ℂ)) * Matrix.trace (B * U.1) *
              (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
        (Real.exp ((β / N) * (Matrix.trace (A * U.1)).re) : ℂ)
      ∂(SUNHaar.sunHaarMeasure N) = 0) ∧
  (LoopEquations.quadraticCasimir 2 = 3 / 4 ∧
    (∀ (β : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) (U : SUN 2),
      (-((LoopEquations.quadraticCasimir 2 : ℝ) : ℂ) * Matrix.trace (B * U.1) +
          ((β / (4 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) *
            (Matrix.trace (B * star A) - Matrix.trace (B * U.1 * A * U.1) +
              (1 / ((2 : ℕ) : ℂ)) * Matrix.trace (B * U.1) *
                (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
          (Real.exp ((β / ((2 : ℕ) : ℝ)) * (Matrix.trace (A * U.1)).re) : ℂ) =
        (-(3 / 4 : ℂ) * Matrix.trace (B * U.1) +
          ((β / 8 : ℝ) : ℂ) *
            (Matrix.trace (B * star A) -
              Matrix.trace (B * U.1 * A * U.1) +
              (1 / 2 : ℂ) * Matrix.trace (B * U.1) *
                (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
          (Real.exp ((β / 2) * (Matrix.trace (A * U.1)).re) : ℂ)) ∧
    (∀ (β : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ),
      ∫ U : SUN 2,
        (-(3 / 4 : ℂ) * Matrix.trace (B * U.1) +
          ((β / 8 : ℝ) : ℂ) *
            (Matrix.trace (B * star A) -
              Matrix.trace (B * U.1 * A * U.1) +
              (1 / 2 : ℂ) * Matrix.trace (B * U.1) *
                (Matrix.trace (A * U.1) - Matrix.trace (star A * star U.1)))) *
          (Real.exp ((β / 2) * (Matrix.trace (A * U.1)).re) : ℂ)
        ∂(SUNHaar.sunHaarMeasure 2) = 0))

theorem sun_casimir_makeenko_migdal_stmt : Stmt_SUNCasimirMakeenkoMigdal := by
  refine ⟨sun_gellMann_fierz, fun N _ X Y => gellMann_fierz_trace X Y,
    fun N hN β A B => sun_casimir_makeenko_migdal (by omega) β A B, ?_, ?_, ?_⟩
  · unfold LoopEquations.quadraticCasimir; norm_num
  · exact sun_casimir_integrand_two
  · intro β A B
    have h := sun_casimir_makeenko_migdal (N := 2) (by norm_num) β A B
    simpa only [funext (sun_casimir_integrand_two β A B)] using h

end YangMillsMassGap.Research.ChatterjeeRecursion
