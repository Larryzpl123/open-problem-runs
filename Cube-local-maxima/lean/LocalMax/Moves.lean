import LocalMax.Anticoncentration2

set_option linter.unusedSectionVars false

/-! # Flipping several coordinates, packing, and interpolation -/

open Finset BigOperators

namespace LocalMax

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Flip the coordinates `t a`, `a ∈ A`. -/
def move (A : Finset ι) (t : ι → Fin n) (x : V n) : V n := fun l => xor (x l) (decide (∃ a ∈ A, t a = l))

omit [Fintype ι] in
lemma move_move (A : Finset ι) (t : ι → Fin n) (x : V n) : move A t (move A t x) = x := by
  funext l; simp [move]

omit [Fintype ι] in
lemma move_empty (t : ι → Fin n) (x : V n) : move ∅ t x = x := by funext l; simp [move]

omit [Fintype ι] in
lemma move_insert {A : Finset ι} {t : ι → Fin n} (ht : Function.Injective t) {j : ι} (hj : j ∉ A) (x : V n) :
    move (insert j A) t x = flip (t j) (move A t x) := by
  funext l
  by_cases h : l = t j
  · subst h
    have h1 : ∃ a ∈ insert j A, t a = t j := ⟨j, mem_insert_self _ _, rfl⟩
    have h2 : ¬ ∃ a ∈ A, t a = t j := by rintro ⟨a, ha, e⟩; exact hj (ht e ▸ ha)
    simp only [move, flip, Function.update_self, decide_eq_true h1, decide_eq_false h2]; simp
  · have : (∃ a ∈ insert j A, t a = l) ↔ ∃ a ∈ A, t a = l := by
      constructor
      · rintro ⟨a, ha, e⟩
        rcases mem_insert.1 ha with rfl | ha
        · exact absurd e.symm h
        · exact ⟨a, ha, e⟩
      · rintro ⟨a, ha, e⟩; exact ⟨a, mem_insert_of_mem ha, e⟩
    simp only [move, flip, Function.update_of_ne h, this]

omit [Fintype ι] in
lemma move_update {A : Finset ι} (t : ι → Fin n) {j : ι} (hj : j ∉ A) (a : Fin n) (x : V n) :
    move A (Function.update t j a) x = move A t x := by
  funext l
  have : (∃ b ∈ A, Function.update t j a b = l) ↔ ∃ b ∈ A, t b = l := by
    refine exists_congr fun b => and_congr_right fun hb => ?_
    rw [Function.update_of_ne (by rintro rfl; exact hj hb)]
  simp only [move, this]

omit [Fintype ι] in
lemma move_same {A : Finset ι} {t : ι → Fin n} {k : Fin n} (hk : ∀ a, t a ≠ k) (x : V n) :
    move A t x k = x k := by
  have : ¬ ∃ a ∈ A, t a = k := by rintro ⟨a, _, e⟩; exact hk a e
  simp only [move, decide_eq_false this]; simp

/-- The factor by which `chi S` changes under `move A t`. -/
def fac (S : V n) (A : Finset ι) (t : ι → Fin n) : ℝ :=
  ∏ l, if S l = true ∧ (∃ a ∈ A, t a = l) then (-1:ℝ) else 1

omit [Fintype ι] in
lemma chi_move (S : V n) (A : Finset ι) (t : ι → Fin n) (x : V n) :
    chi S (move A t x) = chi S x * fac S A t := by
  unfold chi fac; rw [← prod_mul_distrib]; refine prod_congr rfl fun l _ => ?_
  rcases Bool.eq_false_or_eq_true (S l) with h | h
  · by_cases h2 : ∃ a ∈ A, t a = l
    · simp only [h, move, decide_eq_true h2]; simp [sg_not, h2]
    · simp only [h, move, decide_eq_false h2]; simp [h2]
  · simp [h]

omit [Fintype ι] in
lemma fac_union (S : V n) {A A' : Finset ι} (hd : Disjoint A A') {t : ι → Fin n} (ht : Function.Injective t) :
    fac S (A ∪ A') t = fac S A t * fac S A' t := by
  unfold fac; rw [← prod_mul_distrib]; refine prod_congr rfl fun l _ => ?_
  have hu : (∃ a ∈ A ∪ A', t a = l) ↔ (∃ a ∈ A, t a = l) ∨ ∃ a ∈ A', t a = l := by
    simp only [mem_union, or_and_right, exists_or]
  have hx : ¬ ((∃ a ∈ A, t a = l) ∧ ∃ a ∈ A', t a = l) := by
    rintro ⟨⟨a, ha, e⟩, ⟨b, hb, e'⟩⟩
    have : a = b := ht (e.trans e'.symm)
    subst this; exact disjoint_left.1 hd ha hb
  simp only [hu]
  by_cases h1 : ∃ a ∈ A, t a = l <;> by_cases h2 : ∃ a ∈ A', t a = l
  · exact absurd ⟨h1, h2⟩ hx
  all_goals by_cases h : S l = true <;> simp only [h, h1, h2] <;> simp

variable {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

lemma fac_blocks (S : V n) {t : β × γ → Fin n} (ht : Function.Injective t) (T : Finset β) :
    fac S (T ×ˢ (univ : Finset γ)) t = ∏ b ∈ T, fac S ({b} ×ˢ (univ : Finset γ)) t := by
  induction T using Finset.induction_on with
  | empty => simp [fac]
  | insert b T hb ih =>
    rw [prod_insert hb, ← ih, ← fac_union S _ ht]
    · congr 1; ext ⟨p, q⟩; simp only [mem_product, mem_insert, mem_union, mem_singleton, mem_univ, and_true]
    · rw [disjoint_left]; rintro ⟨p, q⟩ h h'
      simp only [mem_product, mem_singleton, mem_univ, and_true] at h h'
      subst h; exact hb h'

/-- Interpolation: with more blocks than the degree, the alternating sum over unions of blocks is `0`. -/
lemma alternating {m : ℕ} (hβ : Fintype.card β = m + 1) {p : V n → ℝ} (hp : p ∈ Deg n m)
    {t : β × γ → Fin n} (ht : Function.Injective t) (x : V n) :
    ∑ T ∈ (univ : Finset β).powerset, (-1:ℝ) ^ T.card * p (move (T ×ˢ (univ : Finset γ)) t x) = 0 := by
  refine Submodule.span_induction
    (p := fun p _ => ∑ T ∈ (univ : Finset β).powerset, (-1:ℝ) ^ T.card * p (move (T ×ˢ (univ : Finset γ)) t x) = 0)
    ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨S, hS, rfl⟩
    -- a block that does not meet `S`
    obtain ⟨b, hb⟩ : ∃ b : β, ∀ c : γ, S (t (b, c)) = false := by
      by_contra hcon; push Not at hcon
      choose c hc using hcon
      have hinj : Function.Injective fun b => t (b, c b) := fun b b' e => (Prod.ext_iff.1 (ht e)).1
      have : (univ.image fun b => t (b, c b)) ⊆ univ.filter fun i => S i = true := by
        intro i hi; obtain ⟨b, _, rfl⟩ := mem_image.1 hi
        exact mem_filter.2 ⟨mem_univ _, by simpa using hc b⟩
      have := card_le_card this
      rw [card_image_of_injective _ hinj, card_univ, hβ] at this
      unfold wt at hS; omega
    have hf : fac S ({b} ×ˢ (univ : Finset γ)) t = 1 := by
      unfold fac; refine prod_eq_one fun l _ => ?_
      rw [ite_eq_right]
      rintro ⟨h1, ⟨p, q⟩, h2, h3⟩
      simp only [mem_product, mem_singleton, mem_univ, and_true] at h2
      subst h2; rw [← h3, hb] at h1; exact absurd h1 (by simp)
    have e : ∑ T ∈ (univ : Finset β).powerset, (-1:ℝ) ^ T.card * chi S (move (T ×ˢ (univ : Finset γ)) t x)
        = chi S x * ∏ b, (1 + -fac S ({b} ×ˢ (univ : Finset γ)) t) := by
      rw [prod_one_add, mul_sum]; refine sum_congr rfl fun T _ => ?_
      rw [chi_move, fac_blocks S ht, prod_neg]; ring
    rw [e, prod_eq_zero (mem_univ b) (by rw [hf]; ring), mul_zero]
  · simp
  · intro u v _ _ hu hv; simp only [Pi.add_apply, mul_add, sum_add_distrib, hu, hv, add_zero]
  · intro c u _ hu
    have : ∑ T ∈ (univ : Finset β).powerset, (-1:ℝ) ^ T.card * (c • u) (move (T ×ˢ (univ : Finset γ)) t x)
        = c * ∑ T ∈ (univ : Finset β).powerset, (-1:ℝ) ^ T.card * u (move (T ×ˢ (univ : Finset γ)) t x) := by
      rw [mul_sum]; exact sum_congr rfl fun T _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hu, mul_zero]

/-- If single steps change `p` by a factor close to `1` once at least `ρ` coordinates are flipped,
then `p` at the start has the same sign as at the end. -/
lemma same_sign {m ρ M : ℕ} {p : V n → ℝ} (hp : p ∈ Deg n m)
    {t : Fin (m+1) × Fin ρ → Fin n} (ht : Function.Injective t) (u : V n)
    (hM : M = ((m+1) * ρ + 1) * 2 ^ (m+3))
    (hstep : ∀ (A : Finset (Fin (m+1) × Fin ρ)) (j), ρ ≤ A.card → j ∉ A → t j ∉ Big (M:ℝ) p (move A t u))
    (h0 : p u ≠ 0) : 0 < p u * p (move univ t u) := by
  set v := p (move univ t u) with hv
  set R := (m+1) * ρ with hR
  have hcard : Fintype.card (Fin (m+1) × Fin ρ) = R := by simp [hR]
  have hMpos : (0:ℝ) < M := by rw [hM]; positivity
  have hMR : 2 * (R:ℝ) ≤ M := by
    rw [hM]; push_cast
    have : (2:ℝ) ≤ 2 ^ (m+3) := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m+3) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have chain : ∀ s : ℕ, ∀ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card → R - A.card = s →
      |p (move A t u) - v| ≤ 2 * s / M * |v| := by
    intro s
    induction s with
    | zero =>
      intro A _ hA
      have : A = univ := by
        rw [← card_eq_iff_eq_univ, hcard]
        have := card_le_univ A; rw [hcard] at this; omega
      rw [this]; simp [hv]
    | succ s ih =>
      intro A hρ hA
      obtain ⟨j, hj⟩ : ∃ j, j ∉ A := by
        by_contra hcon; push Not at hcon
        have : A = univ := eq_univ_iff_forall.2 hcon
        rw [this, card_univ, hcard] at hA; omega
      have i1 := ih (insert j A) (by rw [card_insert_of_notMem hj]; omega) (by rw [card_insert_of_notMem hj]; omega)
      rw [move_insert ht hj] at i1
      have hb := hstep A j hρ hj
      have hD : M * |p (move A t u) - p (flip (t j) (move A t u))| ≤ |p (move A t u)| := by
        by_contra hcon
        refine hb (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
        · intro hz; unfold D at hz; rw [hz] at hcon; simp at hcon
        · unfold D; exact (not_le.1 hcon).le
      set a := p (move A t u)
      set b := p (flip (t j) (move A t u))
      have hsR : ((s:ℝ) + 1) ≤ R := by have : s + 1 ≤ R := by omega
                                       exact_mod_cast this
      have t1 : |a - v| ≤ |a - b| + |b - v| := abs_sub_le _ _ _
      have t2 : |a| ≤ |a - v| + |v| := by have := abs_add_le (a - v) v; simpa using this
      have i2 : M * |b - v| ≤ 2 * s * |v| := by
        have := mul_le_mul_of_nonneg_left i1 hMpos.le
        calc _ ≤ _ := this
          _ = _ := by field_simp
      have t3 : (M - 1) * |a - v| ≤ (2 * s + 1) * |v| := by nlinarith
      have t4 : M * |a - v| ≤ 2 * (s + 1) * |v| := by
        have q : (M:ℝ) * ((M - 1) * |a - v|) ≤ M * ((2 * s + 1) * |v|) := mul_le_mul_of_nonneg_left t3 hMpos.le
        have q2 : (M:ℝ) * (2 * s + 1) ≤ (M - 1) * (2 * (s + 1)) := by nlinarith
        have q3 : ((M:ℝ) - 1) * (M * |a - v|) ≤ (M - 1) * (2 * (s + 1) * |v|) := by nlinarith [abs_nonneg v]
        have hM1 : (0:ℝ) < M - 1 := by nlinarith
        exact le_of_mul_le_mul_left q3 hM1
      rw [div_mul_eq_mul_div, le_div_iff₀ hMpos]; push_cast; linarith
  have alt := alternating (β := Fin (m+1)) (γ := Fin ρ) (by simp) hp ht u
  have altv : ∑ T ∈ (univ : Finset (Fin (m+1))).powerset, (-1:ℝ) ^ T.card * v = 0 := by
    rw [← sum_mul]
    have := Finset.sum_powerset_neg_one_pow_card_of_nonempty (x := (univ : Finset (Fin (m+1)))) univ_nonempty
    have h' : ∑ T ∈ (univ : Finset (Fin (m+1))).powerset, (-1:ℝ) ^ T.card = 0 := by exact_mod_cast this
    rw [h', zero_mul]
  have diff : ∑ T ∈ (univ : Finset (Fin (m+1))).powerset,
      (-1:ℝ) ^ T.card * (p (move (T ×ˢ (univ : Finset (Fin ρ))) t u) - v) = 0 := by
    simp_rw [mul_sub]; rw [sum_sub_distrib, alt, altv, sub_zero]
  rw [← add_sum_erase _ _ (empty_mem_powerset _)] at diff
  have e0 : p (move ((∅ : Finset (Fin (m+1))) ×ˢ (univ : Finset (Fin ρ))) t u) = p u := by
    rw [empty_product, move_empty]
  rw [e0, card_empty, pow_zero, one_mul] at diff
  have bound : |∑ T ∈ ((univ : Finset (Fin (m+1))).powerset).erase ∅,
      (-1:ℝ) ^ T.card * (p (move (T ×ˢ (univ : Finset (Fin ρ))) t u) - v)| ≤ 2 ^ (m+1) * (2 * R / M * |v|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ T ∈ ((univ : Finset (Fin (m+1))).powerset).erase ∅,
        |(-1:ℝ) ^ T.card * (p (move (T ×ˢ (univ : Finset (Fin ρ))) t u) - v)| ≤ 2 * R / M * |v| := by
      intro T hT
      have hT0 : 1 ≤ T.card := card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hT))
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine (chain _ (T ×ˢ univ) ?_ rfl).trans ?_
      · rw [card_product, card_univ, Fintype.card_fin]; nlinarith
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine div_le_div_of_nonneg_right ?_ hMpos.le
        have : (((R - (T ×ˢ (univ : Finset (Fin ρ))).card : ℕ)) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le _ _
        linarith
    refine (sum_le_card_nsmul _ _ _ this).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (((univ : Finset (Fin (m+1))).powerset).erase ∅).card ≤ 2 ^ (m+1) := by
      refine (card_erase_le).trans ?_; rw [card_powerset, card_univ, Fintype.card_fin]
    exact_mod_cast this
  have half : (2:ℝ) ^ (m+1) * (2 * R / M * |v|) ≤ |v| / 2 := by
    have : (2:ℝ) ^ (m+1) * (2 * R / M) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hMpos, hM]; push_cast
      have : (2:ℝ) ^ (m+3) = 4 * 2 ^ (m+1) := by ring
      rw [this]; nlinarith [show (0:ℝ) < 2 ^ (m+1) by positivity]
    nlinarith [abs_nonneg v]
  have close : |p u - v| ≤ |v| / 2 := by
    have : p u - v = -∑ T ∈ ((univ : Finset (Fin (m+1))).powerset).erase ∅,
      (-1:ℝ) ^ T.card * (p (move (T ×ˢ (univ : Finset (Fin ρ))) t u) - v) := by linarith
    rw [this, abs_neg]; linarith
  have hv0 : v ≠ 0 := by
    intro h; rw [h] at close; simp at close; exact h0 close
  rcases lt_or_gt_of_ne hv0 with h | h
  · rw [abs_of_neg h, abs_le] at close; exact mul_pos_of_neg_of_neg (by linarith [close.2]) h
  · rw [abs_of_pos h, abs_le] at close; exact mul_pos (by linarith [close.1]) h

end LocalMax
