import LocalMax.Moves

/-! # Strict local maxima that are pairwise far apart -/

open Finset BigOperators

namespace LocalMax

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pairwise Hamming distance at least `r`. -/
def Separated (r : ℕ) (S : Finset (V n)) : Prop := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → r ≤ dist' u v

/-- For fixed `y`, few injective tuples `t` lead from `y` into a separated set. -/
lemma packing_fibre (ρ : ℕ) (S : Finset (V n)) (hS : Separated (2 * ρ + 1) S) (A : Finset ι) (hA : ρ ≤ A.card)
    (y : V n) [DecidablePred fun t : ι → Fin n => Function.Injective t ∧ move A t y ∈ S] :
    (univ.filter fun t : ι → Fin n => Function.Injective t ∧ move A t y ∈ S).card
      ≤ ρ ^ ρ * n ^ (Fintype.card ι - ρ) := by
  classical
  obtain ⟨B, hBA, hBc⟩ := exists_subset_card_eq hA
  let r : (ι → Fin n) → ({a // a ∉ B} → Fin n) := fun t a => t a.1
  have hfib : ∀ c ∈ (univ.filter fun t : ι → Fin n => Function.Injective t ∧ move A t y ∈ S).image r,
      ((univ.filter fun t : ι → Fin n => Function.Injective t ∧ move A t y ∈ S).filter fun t => r t = c).card ≤ ρ ^ ρ := by
    intro c hc
    obtain ⟨t0, ht0, rfl⟩ := mem_image.1 hc
    obtain ⟨-, inj0, mem0⟩ := mem_filter.1 ht0
    -- every tuple in the fibre maps `B` into `t0 '' B`
    have into : ∀ t ∈ (univ.filter fun t : ι → Fin n => Function.Injective t ∧ move A t y ∈ S).filter (fun t => r t = r t0),
        ∀ b ∈ B, t b ∈ B.image t0 := by
      intro t ht b hb
      obtain ⟨ht1, hr⟩ := mem_filter.1 ht
      obtain ⟨-, inj, mem⟩ := mem_filter.1 ht1
      have off : ∀ a, a ∉ B → t a = t0 a := fun a ha => congrFun hr ⟨a, ha⟩
      have same : move A t y = move A t0 y := by
        by_contra hne
        have h1 := hS _ mem _ mem0 hne
        have h2 : dist' (move A t y) (move A t0 y) ≤ (B.image t ∪ B.image t0).card := by
          refine card_le_card fun l hl => ?_
          have hl' := (mem_filter.1 hl).2
          by_contra hcon
          rw [mem_union, not_or] at hcon
          refine hl' ?_
          have : (∃ a ∈ A, t a = l) ↔ ∃ a ∈ A, t0 a = l := by
            constructor
            · rintro ⟨a, ha, e⟩
              have haB : a ∉ B := fun h => hcon.1 (mem_image.2 ⟨a, h, e⟩)
              exact ⟨a, ha, by rw [← off a haB, e]⟩
            · rintro ⟨a, ha, e⟩
              have haB : a ∉ B := fun h => hcon.2 (mem_image.2 ⟨a, h, e⟩)
              exact ⟨a, ha, by rw [off a haB, e]⟩
          simp only [move, this]
        have h3 := (card_union_le (B.image t) (B.image t0))
        have h4 := card_image_le (s := B) (f := t)
        have h5 := card_image_le (s := B) (f := t0)
        omega
      have hl := congrFun same (t b)
      have e1 : ∃ a ∈ A, t a = t b := ⟨b, hBA hb, rfl⟩
      have e2 : ∃ a ∈ A, t0 a = t b := by
        by_contra hcon
        simp only [move, decide_eq_true e1, decide_eq_false hcon] at hl
        simp at hl
      obtain ⟨a, _, e⟩ := e2
      by_cases haB : a ∈ B
      · exact mem_image.2 ⟨a, haB, e⟩
      · rw [← off a haB] at e; exact absurd (inj e ▸ hb) haB
    -- so the fibre injects into functions `B → t0 '' B`
    let φ : (ι → Fin n) → (B → Option (B.image t0)) := fun t b => if h : t b ∈ B.image t0 then some ⟨t b, h⟩ else none
    let W : Finset (B → Option (B.image t0)) := Fintype.piFinset fun _ => univ.filter fun o => o ≠ none
    have hW : W.card ≤ ρ ^ ρ := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, hBc]
      refine Nat.pow_le_pow_left ?_ _
      have : (univ.filter fun o : Option (B.image t0) => o ≠ none) = (univ : Finset (B.image t0)).map Function.Embedding.some := by
        ext o; cases o <;> simp
      rw [this, card_map, card_univ, Fintype.card_coe, ← hBc]; exact card_image_le
    refine le_trans (card_le_card_of_injOn φ ?_ ?_) hW
    · intro t ht
      refine mem_coe.2 (Fintype.mem_piFinset.2 fun b => mem_filter.2 ⟨mem_univ _, ?_⟩)
      have := into t (mem_coe.1 ht) b.1 b.2
      simp only [φ, this, dite_true]; exact Option.some_ne_none _
    · intro t ht t' ht' e
      funext a
      by_cases ha : a ∈ B
      · have h := congrFun e ⟨a, ha⟩
        have h1 := into t (mem_coe.1 ht) a ha
        have h2 := into t' (mem_coe.1 ht') a ha
        simp only [φ, h1, h2, dite_true] at h
        exact congrArg Subtype.val (Option.some.inj h)
      · have h1 := (mem_filter.1 (mem_coe.1 ht)).2
        have h2 := (mem_filter.1 (mem_coe.1 ht')).2
        exact congrFun (h1.trans h2.symm) ⟨a, ha⟩
  have h := card_le_mul_card_image (f := r) _ _ hfib
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin]
  have : Fintype.card {a // a ∉ B} = Fintype.card ι - ρ := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hBc]
  rw [this]

open Classical in
/-- Packing: pairs `(u, t)` with `u` in a separated set and `move A t u ∈ F`. -/
lemma packing (ρ : ℕ) (S F : Finset (V n)) (hS : Separated (2 * ρ + 1) S) (A : Finset ι) (hA : ρ ≤ A.card) :
    ∑ u ∈ S, (univ.filter fun t : ι → Fin n => Function.Injective t ∧ move A t u ∈ F).card
      ≤ F.card * (ρ ^ ρ * n ^ (Fintype.card ι - ρ)) := by
  have e : ∑ u ∈ S, (univ.filter fun t : ι → Fin n => Function.Injective t ∧ move A t u ∈ F).card
      = ∑ y ∈ F, (univ.filter fun t : ι → Fin n => Function.Injective t ∧ move A t y ∈ S).card := by
    simp_rw [card_filter]
    rw [sum_comm]; rw [sum_comm (s := F)]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : Function.Injective t
    · simp only [ht, true_and]
      rw [← card_filter, ← card_filter]
      refine card_bij (fun u _ => move A t u) ?_ ?_ ?_
      · intro u hu; have := mem_filter.1 hu
        exact mem_filter.2 ⟨this.2, by rw [move_move]; exact this.1⟩
      · intro u _ v _ h; have := congrArg (move A t) h; rwa [move_move, move_move] at this
      · intro y hy; have := mem_filter.1 hy
        exact ⟨move A t y, mem_filter.2 ⟨this.2, by rw [move_move]; exact this.1⟩, move_move _ _ _⟩
    · simp [ht]
  rw [e, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun y _ => packing_fibre ρ S hS A hA y

/-- Averaging over one entry of a tuple. -/
lemma avg_update (j : ι) (G : (ι → Fin n) → ℝ) :
    (n:ℝ) * ∑ t, G t = ∑ t : ι → Fin n, ∑ a, G (Function.update t j a) := by
  let e : (ι → Fin n) × Fin n ≃ (ι → Fin n) × Fin n :=
    ⟨fun q => (Function.update q.1 j q.2, q.1 j), fun q => (Function.update q.1 j q.2, q.1 j),
      fun q => by simp, fun q => by simp⟩
  have h := e.sum_comp (fun q => G q.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [e, Equiv.coe_fn_mk] at h
  rw [h, mul_sum]; refine sum_congr rfl fun t _ => ?_
  simp

open Classical in
/-- Non-injective tuples are few. -/
lemma noninj_le : (n:ℝ) * (univ.filter fun t : ι → Fin n => ¬ Function.Injective t).card
    ≤ (Fintype.card ι : ℝ) ^ 2 * (n:ℝ) ^ Fintype.card ι := by
  have sub : (univ.filter fun t : ι → Fin n => ¬ Function.Injective t)
      ⊆ (univ : Finset ι).biUnion fun a => (univ.erase a).biUnion fun b => univ.filter fun t : ι → Fin n => t b = t a := by
    intro t ht
    have := (mem_filter.1 ht).2
    unfold Function.Injective at this; push Not at this
    obtain ⟨a, b, h, hne⟩ := this
    exact mem_biUnion.2 ⟨a, mem_univ _, mem_biUnion.2 ⟨b, mem_erase.2 ⟨hne.symm, mem_univ _⟩, mem_filter.2 ⟨mem_univ _, h.symm⟩⟩⟩
  have one : ∀ a b : ι, b ≠ a → (n:ℝ) * (univ.filter fun t : ι → Fin n => t b = t a).card = (n:ℝ) ^ Fintype.card ι := by
    intro a b hab
    have e : ((univ.filter fun t : ι → Fin n => t b = t a).card : ℝ) = ∑ t : ι → Fin n, if t b = t a then (1:ℝ) else 0 := by simp
    rw [e, avg_update b]
    have : ∀ t : ι → Fin n, ∑ c, (if Function.update t b c b = Function.update t b c a then (1:ℝ) else 0) = 1 := by
      intro t; simp [Function.update_of_ne hab.symm]
    simp_rw [this]; simp
  calc (n:ℝ) * (univ.filter fun t : ι → Fin n => ¬ Function.Injective t).card
      ≤ n * ∑ a : ι, ∑ b ∈ univ.erase a, ((univ.filter fun t : ι → Fin n => t b = t a).card : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun a _ => card_biUnion_le))
        exact_mod_cast this
    _ = ∑ a : ι, ∑ b ∈ univ.erase a, (n:ℝ) ^ Fintype.card ι := by
        rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun b hb => one a b (ne_of_mem_erase hb)
    _ ≤ ∑ a : ι, ∑ b : ι, (n:ℝ) ^ Fintype.card ι :=
        sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = _ := by simp; ring

/-- A family of functions of degree at most `m`, the `k`-th one not depending on coordinate `k`.
This is a network of `n` neurons without self-coupling; neuron `k` outputs the sign of `p k`.
No symmetry between the `p k` is assumed. -/
structure IsNet (m : ℕ) (p : Fin n → V n → ℝ) : Prop where
  deg : ∀ k, p k ∈ Deg n m
  indep : ∀ k x, p k (flip k x) = p k x

/-- `x` is a fixed point: every `x k` has the sign of `p k x`, and no `p k x` vanishes. -/
def IsFixed (p : Fin n → V n → ℝ) (x : V n) : Prop := ∀ k, 0 < sg (x k) * p k x

/-- `hh p k x = 1` when neuron `k` agrees with its input at `x`. -/
noncomputable def hh (p : Fin n → V n → ℝ) (k : Fin n) (x : V n) : ℝ := sg (x k) * sgn (p k x)

lemma hh_cases (p : Fin n → V n → ℝ) (k : Fin n) (x : V n) : hh p k x = 1 ∨ hh p k x = -1 := by
  unfold hh
  rcases sg_cases (x k) with a | a <;> rcases sgn_cases (p k x) with b | b <;> rw [a, b] <;> norm_num

lemma hh_odd {m : ℕ} {p : Fin n → V n → ℝ} (hp : IsNet m p) (k : Fin n) (x : V n) : hh p k (flip k x) = - hh p k x := by
  unfold hh; rw [hp.indep]
  have : flip k x k = !(x k) := by simp [flip]
  rw [this, sg_not]; ring

open Classical in
/-- Points at which at least three quarters of the neurons agree with their input. -/
noncomputable def topSet (p : Fin n → V n → ℝ) : Finset (V n) := univ.filter fun x => (n:ℝ) / 2 ≤ ∑ k, hh p k x

lemma topSet_bound {m : ℕ} {p : Fin n → V n → ℝ} (hp : IsNet m p) :
    ((topSet p).card : ℝ) * √n ≤ 4 * (8 * m + 1) * 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have key := second_moment (hh p) (hh_cases p) (hh_odd hp)
  have hs : ∑ k, sens (hh p k) ≤ n * ((8 * m * √n + 1) * 2 ^ n) := by
    have : ∀ k ∈ (univ : Finset (Fin n)), sens (hh p k) ≤ (8 * m * √n + 1) * 2 ^ n := by
      intro k _
      have a := sens_mul_coord k (fun x => sgn (p k x)) (fun x => sgn_cases _) (fun x => by rw [hp.indep])
      have b := gotsman_linial m (p k) (hp.deg k)
      have c : sens (hh p k) = sens (fun x => sg (x k) * sgn (p k x)) := rfl
      rw [c, a]; linarith
    have := sum_le_card_nsmul _ _ _ this
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have low : ((topSet p).card : ℝ) * ((n:ℝ) / 2) ^ 2 ≤ ∑ x, (∑ k, hh p k x) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (topSet p)) fun _ _ _ => sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (mem_filter.1 hx).2 2
  set s := √(n:ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.2 hn0
  have hss : s * s = n := Real.mul_self_sqrt hn0.le
  have hs1 : 1 ≤ s := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h1 : ((topSet p).card : ℝ) * ((n:ℝ) / 2) ^ 2 ≤ n * ((8 * m * s + 1) * 2 ^ n) := low.trans (key.trans hs)
  have h2 : ((topSet p).card : ℝ) * n ≤ 4 * ((8 * m * s + 1) * 2 ^ n) := by
    have : (n:ℝ) * (((topSet p).card : ℝ) * n) ≤ n * (4 * ((8 * m * s + 1) * 2 ^ n)) := by nlinarith
    exact le_of_mul_le_mul_left this hn0
  have h3 : ((topSet p).card : ℝ) * s * s ≤ (4 * (8 * m + 1) * 2 ^ n) * s := by
    have two : (0:ℝ) < 2 ^ n := by positivity
    have : (4:ℝ) * ((8 * m * s + 1) * 2 ^ n) ≤ (4 * (8 * m + 1) * 2 ^ n) * s := by nlinarith
    rw [mul_assoc, hss]; linarith
  exact le_of_mul_le_mul_right h3 hs0

open Classical in
/-- Points at which at least `θ n` of the functions `p k` are small. -/
noncomputable def smallSet (M η θ : ℝ) (p : Fin n → V n → ℝ) : Finset (V n) :=
  univ.filter fun x => θ * n ≤ (univ.filter fun k => x ∈ badSet M η (p k)).card

lemma smallSet_bound {m M : ℕ} {η θ C : ℝ} (hθ : 0 < θ)
    (hC : ∀ (n : ℕ) (q : V n → ℝ), q ∈ Deg n m → ((badSet M η q).card : ℝ) * √n ≤ C * 2 ^ n)
    {p : Fin n → V n → ℝ} (hp : IsNet m p) :
    ((smallSet M η θ p).card : ℝ) * √n ≤ C / θ * 2 ^ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := hC 0 0 (Submodule.zero_mem _)
    simp at this ⊢; positivity
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ((smallSet M η θ p).card : ℝ) * (θ * n) ≤ ∑ k, ((badSet M η (p k)).card : ℝ) := by
    calc _ = ∑ x ∈ smallSet M η θ p, (θ * n) := by simp
      _ ≤ ∑ x ∈ smallSet M η θ p, ((univ.filter fun k => x ∈ badSet M η (p k)).card : ℝ) :=
          sum_le_sum fun x hx => (mem_filter.1 hx).2
      _ ≤ ∑ x, ((univ.filter fun k => x ∈ badSet M η (p k)).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
      _ = ∑ x, ∑ k, if x ∈ badSet M η (p k) then (1:ℝ) else 0 := by simp
      _ = _ := by rw [sum_comm]; simp
  have h2 : (∑ k, ((badSet M η (p k)).card : ℝ)) * √n ≤ n * (C * 2 ^ n) := by
    rw [sum_mul]
    have := sum_le_card_nsmul (univ : Finset (Fin n)) _ _ fun k _ => hC n _ (hp.deg k)
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have h3 : (θ * n) * (((smallSet M η θ p).card : ℝ) * √n) ≤ (θ * n) * (C / θ * 2 ^ n) := by
    calc _ = ((smallSet M η θ p).card : ℝ) * (θ * n) * √n := by ring
      _ ≤ (∑ k, ((badSet M η (p k)).card : ℝ)) * √n := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ ≤ _ := h2
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left h3 (by positivity)

end LocalMax
