import LocalMax.Anticoncentration

open Finset BigOperators

namespace LocalMax

variable {n : ℕ}

open Classical in
/-- Pointwise step of the induction. -/
lemma pointwise (M : ℕ) (η : ℝ) (p : V n → ℝ) (x : V n) (hx : x ∈ badSet M η p)
    (hn : 4 ≤ η * n) :
    η * n / 4 ≤ ∑ j, ((if x ∈ badSet ((2 * (M + 1) : ℕ) : ℝ) (η / 16) (der j p) then (1:ℝ) else 0)
      + 16 / (η * n) * ∑ t ∈ KK M, sensAt (qq p j t) x) := by
  have hηn : 0 < η * n := by linarith
  set G := Big M p x with hG
  have hg : η * n ≤ G.card := (mem_filter.1 hx).2
  have hg4 : 4 ≤ G.card := by have : (4:ℝ) ≤ G.card := by linarith
                              exact_mod_cast this
  obtain ⟨I, hIG, hIc, hI⟩ := exists_top G (fun i => |D i p x|) (G.card / 2) (Nat.div_le_self _ _)
  have hJ : (G \ I).card = G.card - G.card / 2 := by rw [card_sdiff_of_subset hIG, hIc]
  -- a constant sign on half of `I`
  obtain ⟨ε, I', hε, hI'I, hI'c, hI's⟩ : ∃ ε : ℝ, ∃ I' : Finset (Fin n), (ε = 1 ∨ ε = -1) ∧ I' ⊆ I ∧
      I.card ≤ 2 * I'.card ∧ ∀ i ∈ I', ε * D i p x = |D i p x| := by
    have hsplit := card_filter_add_card_filter_not (s := I) (fun i => 0 ≤ D i p x)
    by_cases h : I.card ≤ 2 * (I.filter fun i => 0 ≤ D i p x).card
    · exact ⟨1, _, Or.inl rfl, filter_subset _ _, h, fun i hi => by
        rw [one_mul, abs_of_nonneg (mem_filter.1 hi).2]⟩
    · refine ⟨-1, I.filter fun i => ¬ 0 ≤ D i p x, Or.inr rfl, filter_subset _ _, by omega, fun i hi => ?_⟩
      rw [abs_of_neg (not_le.1 (mem_filter.1 hi).2)]; ring
  have term_nonneg : ∀ j, 0 ≤ ((if x ∈ badSet ((2 * (M + 1) : ℕ) : ℝ) (η / 16) (der j p) then (1:ℝ) else 0)
      + 16 / (η * n) * ∑ t ∈ KK M, sensAt (qq p j t) x) := by
    intro j
    refine add_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by positivity) (sum_nonneg fun t _ => sensAt_nonneg _ _))
  have term_ge : ∀ j ∈ G \ I, 1 ≤ ((if x ∈ badSet ((2 * (M + 1) : ℕ) : ℝ) (η / 16) (der j p) then (1:ℝ) else 0)
      + 16 / (η * n) * ∑ t ∈ KK M, sensAt (qq p j t) x) := by
    intro j hj
    have hjG := mem_filter.1 (mem_sdiff.1 hj).1
    have hd : der j p x ≠ 0 := by
      rw [← abs_pos, abs_der]; exact abs_pos.2 hjG.2.1
    have hP : |p x| ≤ M * |der j p x| := by rw [abs_der]; exact hjG.2.2
    let Q : Fin n → Prop := fun i => (2 * (M + 1) : ℝ) * |D i (der j p) x| ≤ |der j p x|
    have hsplit := card_filter_add_card_filter_not (s := I') Q
    have hI'r : 3 * (η * n) / 16 ≤ I'.card := by
      have a : 3 * G.card ≤ 16 * I'.card := by omega
      have : (3:ℝ) * G.card ≤ 16 * I'.card := by exact_mod_cast a
      linarith
    have hor : η * n / 16 ≤ (I'.filter Q).card ∨ η * n / 16 ≤ (I'.filter fun i => ¬ Q i).card := by
      by_contra hcon; push Not at hcon
      have : ((I'.filter Q).card : ℝ) + (I'.filter fun i => ¬ Q i).card = I'.card := by exact_mod_cast hsplit
      linarith [hcon.1, hcon.2]
    rcases hor with h | h
    · obtain ⟨t, ht, h0, h1⟩ := exists_shift M (p x) (der j p x) ε hd hP hε
      have s : ((I'.filter Q).card : ℝ) ≤ sensAt (qq p j t) x := by
        refine sensAt_ge _ _ _ fun i hi => ?_
        have hi' := mem_filter.1 hi
        refine sign_change M p j i x t ht ε hε h0 h1 ?_ hi'.2
        rw [hI's i hi'.1, abs_der]; exact hI i (hI'I hi'.1) j hj
      have s2 : sensAt (qq p j t) x ≤ ∑ t ∈ KK M, sensAt (qq p j t) x :=
        single_le_sum (f := fun t => sensAt (qq p j t) x) (fun t _ => sensAt_nonneg _ _) ht
      have s3 : (1:ℝ) ≤ 16 / (η * n) * ∑ t ∈ KK M, sensAt (qq p j t) x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hηn]; linarith
      have : (0:ℝ) ≤ (if x ∈ badSet ((2 * (M + 1) : ℕ) : ℝ) (η / 16) (der j p) then (1:ℝ) else 0) := by
        split_ifs <;> norm_num
      linarith
    · have hb : x ∈ badSet ((2 * (M + 1) : ℕ) : ℝ) (η / 16) (der j p) := by
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have hsub : (I'.filter fun i => ¬ Q i) ⊆ Big ((2 * (M + 1) : ℕ) : ℝ) (der j p) x := by
          intro i hi
          have hq := not_le.1 (mem_filter.1 hi).2
          refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
          · intro h0; rw [h0] at hq; simp at hq; exact absurd hq (not_lt.2 (abs_nonneg _))
          · push_cast; exact hq.le
        have := card_le_card hsub
        have : ((I'.filter fun i => ¬ Q i).card : ℝ) ≤ (Big ((2 * (M + 1) : ℕ) : ℝ) (der j p) x).card := by
          exact_mod_cast this
        linarith
      rw [ite_eq_left hb]
      have : 0 ≤ 16 / (η * n) * ∑ t ∈ KK M, sensAt (qq p j t) x :=
        mul_nonneg (by positivity) (sum_nonneg fun t _ => sensAt_nonneg _ _)
      linarith
  calc η * n / 4 ≤ ((G \ I).card : ℝ) := by
        have a : G.card ≤ 2 * (G \ I).card := by omega
        have : (G.card : ℝ) ≤ 2 * (G \ I).card := by exact_mod_cast a
        linarith
    _ = ∑ j ∈ G \ I, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ G \ I, _ := sum_le_sum term_ge
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => term_nonneg j

lemma qq_mem {m : ℕ} {p : V n → ℝ} (hp : p ∈ Deg n (m + 1)) (j : Fin n) (t : ℤ) :
    qq p j t ∈ Deg n (m + 1) := by
  have := (Deg n (m+1)).sub_mem hp ((Deg n (m+1)).smul_mem (t / 4 : ℝ) (Deg_mono (Nat.le_succ m) (der_mem j hp)))
  convert this using 1
  funext x; simp [qq]

lemma card_V' : ((univ : Finset (V n)).card : ℝ) = 2 ^ n := by simp

/-- **Lemma A.** For fixed degree `m` and fixed `M`, `η`, a polynomial `p` of degree at most `m`
satisfies `#(badSet M η p) ≤ C 2ⁿ / √n`, with `C` independent of `n` and `p`. -/
theorem badSet_bound (m : ℕ) : ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (p : V n → ℝ), p ∈ Deg n m → ((badSet M η p).card : ℝ) * √n ≤ C * 2 ^ n := by
  classical
  induction m with
  | zero =>
    intro M η hη
    refine ⟨0, le_rfl, fun n p hp => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : badSet M η p = ∅ := by
        refine filter_eq_empty_iff.2 fun x _ => ?_
        have : Big M p x = ∅ := filter_eq_empty_iff.2 fun i _ h => h.1 (D_deg_zero hp i x)
        rw [this]; simp; positivity
      rw [this]; simp
  | succ m ih =>
    intro M η hη
    obtain ⟨C', hC', h⟩ := ih (2 * (M + 1)) (η / 16) (by positivity)
    refine ⟨4 / η + 4 / η * C' + 512 * (8 * M + 9) * (m + 1) / η ^ 2, by positivity, fun n p hp => ?_⟩
    have two : (0:ℝ) < 2 ^ n := by positivity
    have triv : ((badSet M η p).card : ℝ) ≤ 2 ^ n := by
      rw [← card_V']; exact_mod_cast card_le_card (subset_univ _)
    by_cases hn : 4 ≤ η * n
    swap
    · have h1 : √(n:ℝ) ≤ 4 / η := by
        rw [le_div_iff₀ hη]
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simp
        · have : √(n:ℝ) ≤ n := by
            rw [Real.sqrt_le_left (by positivity)]
            have : (1:ℝ) ≤ n := by exact_mod_cast hn0
            nlinarith
          push Not at hn; nlinarith
      have : ((badSet M η p).card : ℝ) * √n ≤ 2 ^ n * (4 / η) := mul_le_mul triv h1 (Real.sqrt_nonneg _) two.le
      have e : 0 ≤ 4 / η * C' + 512 * (8 * M + 9) * (m + 1) / η ^ 2 := by positivity
      nlinarith
    · have hηn : 0 < η * n := by linarith
      have hn0 : (0:ℝ) < n := by by_contra h; push Not at h; nlinarith
      set s := √(n:ℝ) with hs
      have hs0 : 0 < s := Real.sqrt_pos.2 hn0
      have hss : s * s = n := Real.mul_self_sqrt hn0.le
      -- sum the pointwise bound
      have key : ((badSet M η p).card : ℝ) * (η * n / 4)
          ≤ ∑ j, (((badSet ((2 * (M + 1) : ℕ) : ℝ) (η / 16) (der j p)).card : ℝ)
            + 16 / (η * n) * ∑ t ∈ KK M, sens (fun x => sgn (qq p j t x))) := by
        calc _ = ∑ x ∈ badSet M η p, (η * n / 4) := by simp
          _ ≤ ∑ x ∈ badSet M η p, ∑ j, ((if x ∈ badSet ((2 * (M + 1) : ℕ) : ℝ) (η / 16) (der j p) then (1:ℝ) else 0)
              + 16 / (η * n) * ∑ t ∈ KK M, sensAt (qq p j t) x) :=
              sum_le_sum fun x hx => pointwise M η p x hx hn
          _ ≤ ∑ x, ∑ j, ((if x ∈ badSet ((2 * (M + 1) : ℕ) : ℝ) (η / 16) (der j p) then (1:ℝ) else 0)
              + 16 / (η * n) * ∑ t ∈ KK M, sensAt (qq p j t) x) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sum_nonneg fun j _ =>
                add_nonneg (by split_ifs <;> norm_num)
                  (mul_nonneg (by positivity) (sum_nonneg fun t _ => sensAt_nonneg _ _))
          _ = _ := by
              rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
              rw [sum_add_distrib, ← mul_sum, sum_comm]
              congr 1
              · simp
              · congr 1; exact sum_congr rfl fun t _ => sum_sensAt _
      have b1 : ∀ j, ((badSet ((2 * (M + 1) : ℕ) : ℝ) (η / 16) (der j p)).card : ℝ) ≤ C' * 2 ^ n / s := by
        intro j; rw [le_div_iff₀ hs0]; exact h n _ (der_mem j hp)
      have b2 : ∀ j, ∑ t ∈ KK M, sens (fun x => sgn (qq p j t x)) ≤ (8 * M + 9) * (8 * (m + 1) * s * 2 ^ n) := by
        intro j
        rw [← card_KK, ← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun t _ => ?_
        have := gotsman_linial (m + 1) _ (qq_mem hp j t)
        push_cast at this; exact this
      have b3 : ((badSet M η p).card : ℝ) * (η * n / 4)
          ≤ n * (C' * 2 ^ n / s + 16 / (η * n) * ((8 * M + 9) * (8 * (m + 1) * s * 2 ^ n))) := by
        refine key.trans ?_
        have : ∀ j ∈ (univ : Finset (Fin n)), (((badSet ((2 * (M + 1) : ℕ) : ℝ) (η / 16) (der j p)).card : ℝ)
            + 16 / (η * n) * ∑ t ∈ KK M, sens (fun x => sgn (qq p j t x)))
            ≤ C' * 2 ^ n / s + 16 / (η * n) * ((8 * M + 9) * (8 * (m + 1) * s * 2 ^ n)) := fun j _ =>
          add_le_add (b1 j) (mul_le_mul_of_nonneg_left (b2 j) (by positivity))
        have := sum_le_card_nsmul _ _ _ this
        rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e1 : (n:ℝ) * (C' * 2 ^ n / s + 16 / (η * n) * ((8 * M + 9) * (8 * (m + 1) * s * 2 ^ n)))
          = (4 / η * C' + 512 * (8 * M + 9) * (m + 1) / η ^ 2) * 2 ^ n * (η * n / 4) / s := by
        rw [← hss]; field_simp; ring
      rw [e1] at b3
      have b4 : ((badSet M η p).card : ℝ) * s * (η * n / 4)
          ≤ (4 / η * C' + 512 * (8 * M + 9) * (m + 1) / η ^ 2) * 2 ^ n * (η * n / 4) := by
        have := mul_le_mul_of_nonneg_right b3 hs0.le
        rw [div_mul_cancel₀ _ hs0.ne'] at this; linarith
      have b5 := le_of_mul_le_mul_right b4 (by positivity)
      have : 0 ≤ 4 / η * 2 ^ n := by positivity
      linarith

end LocalMax
