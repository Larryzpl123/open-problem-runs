import LocalMax.Separated

/-! # Theorem 3 -/

open Finset BigOperators

namespace LocalMax

variable {n : ℕ}

open Classical in
/-- From a fixed point `u`, at least half of all tuples `t` lead, for some `A` with at least
`ρ` elements, into `smallSet ∪ topSet`. -/
lemma half_hit {m ρ M : ℕ} {p : Fin n → V n → ℝ} (hp : IsNet m p) (u : V n) (hu : IsFixed p u)
    (hM : M = ((m+1) * ρ + 1) * 2 ^ (m+3)) (η θ : ℝ)
    (hη : η = 1 / (32 * ((m+1) * ρ + 1 : ℕ) * 2 ^ ((m+1) * ρ))) (hθ : θ = 1 / (16 * 2 ^ ((m+1) * ρ)))
    (hn : 16 * ((m+1) * ρ + 1) ^ 2 ≤ n) :
    (n:ℝ) ^ ((m+1) * ρ) / 2 ≤ (univ.filter fun t : Fin (m+1) × Fin ρ → Fin n =>
      Function.Injective t ∧ ∃ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card ∧
        move A t u ∈ smallSet M η θ p ∪ topSet p).card := by
  set R := (m+1) * ρ with hR
  have hcard : Fintype.card (Fin (m+1) × Fin ρ) = R := by simp [hR]
  have hn0 : (0:ℝ) < n := by
    have : 0 < n := by nlinarith
    exact_mod_cast this
  have hnR : 16 * ((R:ℝ) + 1) ^ 2 ≤ n := by exact_mod_cast hn
  have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have ηpos : 0 < η := by rw [hη]; positivity
  have θpos : 0 < θ := by rw [hθ]; positivity
  set F := smallSet M η θ p ∪ topSet p with hF
  let good : Finset (Fin (m+1) × Fin ρ → Fin n) := univ.filter fun t =>
    Function.Injective t ∧ ∀ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card → move A t u ∉ F
  -- the event that a step `j` from `A` is large although `move A t u` is not in the bad set of `k`
  let ev : Finset (Fin (m+1) × Fin ρ) → (Fin (m+1) × Fin ρ) → Fin n → (Fin (m+1) × Fin ρ → Fin n) → ℝ :=
    fun A j k t => if move A t u ∉ badSet M η (p k) ∧ t j ∈ Big (M:ℝ) (p k) (move A t u) then 1 else 0
  have ev_nonneg : ∀ A j k t, 0 ≤ ev A j k t := fun A j k t => by simp only [ev]; split_ifs <;> norm_num
  -- total mass of these events
  have ev_sum : ∀ A j k, j ∉ A → (n:ℝ) * ∑ t, ev A j k t ≤ (n:ℝ) ^ R * (η * n) := by
    intro A j k hj
    rw [avg_update j]
    have : ∀ t : Fin (m+1) × Fin ρ → Fin n, ∑ a, ev A j k (Function.update t j a) ≤ η * n := by
      intro t
      simp only [ev, move_update t hj, Function.update_self]
      by_cases hb : move A t u ∈ badSet M η (p k)
      · simp only [hb, not_true, false_and, ite_false, sum_const_zero]; positivity
      · simp only [hb, not_false_iff, true_and]
        have : ∑ a, (if a ∈ Big (M:ℝ) (p k) (move A t u) then (1:ℝ) else 0) = (Big (M:ℝ) (p k) (move A t u)).card := by simp
        rw [this]
        by_contra hcon
        exact hb (mem_filter.2 ⟨mem_univ _, (not_le.1 hcon).le⟩)
    have := sum_le_card_nsmul univ _ _ fun t _ => this t
    refine this.trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, hcard, nsmul_eq_mul]; push_cast; ring
  -- for a good tuple, many `k` witness an event
  have good_pt : ∀ t ∈ good, (n:ℝ) / 8 ≤ ∑ A, ∑ j ∈ univ \ A, ∑ k, ev A j k t := by
    intro t ht
    obtain ⟨-, inj, hA⟩ := mem_filter.1 ht
    set y := move univ t u with hy
    have ytop : y ∉ topSet p := fun h => hA univ (by rw [card_univ, hcard, hR]; nlinarith) (mem_union_right _ h)
    have hT : ∑ k, hh p k y < n / 2 := by
      by_contra hcon; exact ytop (mem_filter.2 ⟨mem_univ _, not_lt.1 hcon⟩)
    let U := univ.filter fun k => hh p k y = -1
    have hU : (n:ℝ) / 4 ≤ U.card := by
      have : ∑ k, hh p k y = n - 2 * U.card := by
        have e : ∀ k, hh p k y = 1 - 2 * (if hh p k y = -1 then (1:ℝ) else 0) := by
          intro k; rcases hh_cases p k y with h | h <;> rw [h] <;> norm_num
        rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, ← mul_sum]; simp [U]
      linarith
    let U' := U \ univ.image t
    have hU' : (n:ℝ) / 4 - R ≤ U'.card := by
      have a : U.card ≤ U'.card + (univ.image t).card := by
        have := card_le_card (show U ⊆ U' ∪ univ.image t by intro k hk; by_cases h : k ∈ univ.image t <;> simp_all [U'])
        exact this.trans (card_union_le _ _)
      have b : (univ.image t).card ≤ R := by rw [← hcard]; exact card_image_le
      have : (U.card : ℝ) ≤ U'.card + R := by exact_mod_cast a.trans (Nat.add_le_add_left b _)
      linarith
    -- each such `k` gives an event or lies in a bad set
    have wit : ∀ k ∈ U', (1:ℝ) ≤ ∑ A ∈ univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card),
          (if move A t u ∈ badSet M η (p k) then (1:ℝ) else 0)
        + ∑ A, ∑ j ∈ univ \ A, ev A j k t := by
      intro k hk
      obtain ⟨hkU, hkt⟩ := mem_sdiff.1 hk
      have hk' : ∀ a, t a ≠ k := fun a e => hkt (mem_image.2 ⟨a, mem_univ _, e⟩)
      have n1 : 0 ≤ ∑ A ∈ univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card),
          (if move A t u ∈ badSet M η (p k) then (1:ℝ) else 0) := sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have n2 : 0 ≤ ∑ A, ∑ j ∈ univ \ A, ev A j k t := sum_nonneg fun _ _ => sum_nonneg fun _ _ => ev_nonneg _ _ _ _
      by_contra hcon
      have none1 : ∀ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card → move A t u ∉ badSet M η (p k) := by
        intro A hAc hb
        have := single_le_sum (s := univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card))
          (f := fun A => if move A t u ∈ badSet M η (p k) then (1:ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (mem_filter.2 ⟨mem_univ A, hAc⟩)
        simp only [hb, ite_true] at this; linarith
      have none2 : ∀ A : Finset (Fin (m+1) × Fin ρ), ∀ j, ρ ≤ A.card → j ∉ A → t j ∉ Big (M:ℝ) (p k) (move A t u) := by
        intro A j hAc hj hb
        have e : ev A j k t = 1 := by simp only [ev]; rw [ite_eq_left ⟨none1 A hAc, hb⟩]
        have s1 := single_le_sum (s := univ \ A) (f := fun j => ev A j k t) (fun _ _ => ev_nonneg _ _ _ _)
          (mem_sdiff.2 ⟨mem_univ j, hj⟩)
        have s2 := single_le_sum (s := univ) (f := fun A => ∑ j ∈ univ \ A, ev A j k t)
          (fun _ _ => sum_nonneg fun _ _ => ev_nonneg _ _ _ _) (mem_univ A)
        simp only [e] at s1; linarith
      have pos : 0 < sg (u k) * p k u := hu k
      have h0 : p k u ≠ 0 := by intro h; rw [h, mul_zero] at pos; exact lt_irrefl _ pos
      have ss := same_sign (hp.deg k) inj u hM none2 h0
      have hyk : y k = u k := move_same hk' u
      have h1 : hh p k y = 1 := by
        unfold hh sgn; rw [hyk]
        rcases sg_cases (u k) with a | a <;> rw [a] at pos ⊢
        · have : 0 < p k u := by linarith
          rw [ite_eq_left (pos_of_mul_pos_right ss this.le).le]; norm_num
        · have : p k u < 0 := by linarith
          have : p k y < 0 := by by_contra hc; nlinarith [mul_nonpos_of_nonpos_of_nonneg this.le (not_lt.1 hc)]
          rw [ite_eq_right (not_le.2 this)]; norm_num
      have h2 := (mem_filter.1 hkU).2
      rw [h1] at h2; norm_num at h2
    have sum1 := sum_le_sum wit
    rw [sum_add_distrib] at sum1
    simp only [sum_const, nsmul_eq_mul, mul_one] at sum1
    have b1 : ∑ k ∈ U', ∑ A ∈ univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card),
          (if move A t u ∈ badSet M η (p k) then (1:ℝ) else 0) ≤ n / 16 := by
      rw [sum_comm]
      have each : ∀ A ∈ univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card),
          ∑ k ∈ U', (if move A t u ∈ badSet M η (p k) then (1:ℝ) else 0) ≤ θ * n := by
        intro A hAc
        have ns : move A t u ∉ smallSet M η θ p := fun h => hA A (mem_filter.1 hAc).2 (mem_union_left _ h)
        have : ((univ.filter fun k => move A t u ∈ badSet M η (p k)).card : ℝ) < θ * n := by
          by_contra hcon; exact ns (mem_filter.2 ⟨mem_univ _, not_lt.1 hcon⟩)
        refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by split_ifs <;> norm_num) ?_
        simpa using this.le
      refine (sum_le_card_nsmul _ _ _ each).trans ?_
      rw [nsmul_eq_mul]
      have c1 : ((univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card)).card : ℝ) ≤ 2 ^ R := by
        have := card_le_univ (univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card))
        rw [Fintype.card_finset, hcard] at this; exact_mod_cast this
      calc _ ≤ (2:ℝ) ^ R * (θ * n) := mul_le_mul_of_nonneg_right c1 (by positivity)
        _ = n / 16 := by rw [hθ]; field_simp
    have b2 : ∑ k ∈ U', ∑ A, ∑ j ∈ univ \ A, ev A j k t ≤ ∑ A, ∑ j ∈ univ \ A, ∑ k, ev A j k t := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => ev_nonneg _ _ _ _).trans (le_of_eq ?_)
      rw [sum_comm]; exact sum_congr rfl fun A _ => sum_comm
    have : (R:ℝ) ≤ n / 16 := by nlinarith
    linarith
  -- hence few good tuples
  have good_few : (good.card : ℝ) ≤ (n:ℝ) ^ R / 4 := by
    have h1 : (good.card : ℝ) * (n / 8) ≤ ∑ A : Finset (Fin (m+1) × Fin ρ), ∑ j ∈ univ \ A, ∑ k, ∑ t, ev A j k t := by
      calc _ = ∑ t ∈ good, (n:ℝ) / 8 := by simp
        _ ≤ ∑ t ∈ good, ∑ A, ∑ j ∈ univ \ A, ∑ k, ev A j k t := sum_le_sum good_pt
        _ ≤ ∑ t, ∑ A, ∑ j ∈ univ \ A, ∑ k, ev A j k t :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
              sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ev_nonneg _ _ _ _
        _ = _ := by
            rw [sum_comm]; refine sum_congr rfl fun A _ => ?_
            rw [sum_comm]; exact sum_congr rfl fun j _ => sum_comm
    have h2 : ∀ A : Finset (Fin (m+1) × Fin ρ), ∑ j ∈ univ \ A, ∑ k, ∑ t, ev A j k t ≤ R * (n * ((n:ℝ) ^ R * η)) := by
      intro A
      have e1 : ∀ j ∈ univ \ A, ∑ k, ∑ t, ev A j k t ≤ n * ((n:ℝ) ^ R * η) := by
        intro j hj
        have : ∀ k ∈ (univ : Finset (Fin n)), ∑ t, ev A j k t ≤ (n:ℝ) ^ R * η := by
          intro k _
          have := ev_sum A j k (mem_sdiff.1 hj).2
          have : (n:ℝ) * ∑ t, ev A j k t ≤ n * ((n:ℝ) ^ R * η) := by linarith
          exact le_of_mul_le_mul_left this hn0
        have := sum_le_card_nsmul _ _ _ this
        rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      refine (sum_le_card_nsmul _ _ _ e1).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := card_le_univ (univ \ A); rw [hcard] at this; exact_mod_cast this
    have h3 := sum_le_card_nsmul univ _ _ fun A _ => h2 A
    rw [card_univ, Fintype.card_finset, hcard, nsmul_eq_mul] at h3
    have h4 : (good.card : ℝ) * (n / 8) ≤ ((n:ℝ) ^ R / 4) * (n / 8) := by
      refine (h1.trans h3).trans ?_
      have : ((2 ^ R : ℕ) : ℝ) * (R * (n * ((n:ℝ) ^ R * η))) = (R / (R + 1)) * ((n:ℝ) ^ R / 4 * (n / 8)) := by
        rw [hη]; push_cast; field_simp; ring
      rw [this]
      have q : (R:ℝ) / (R + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have := mul_le_mul_of_nonneg_right q (show (0:ℝ) ≤ (n:ℝ) ^ R / 4 * (n / 8) by positivity)
      linarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  have non_few : ((univ.filter fun t : Fin (m+1) × Fin ρ → Fin n => ¬ Function.Injective t).card : ℝ) ≤ (n:ℝ) ^ R / 4 := by
    have h := noninj_le (n := n) (ι := Fin (m+1) × Fin ρ)
    rw [hcard] at h
    have : (n:ℝ) * (univ.filter fun t : Fin (m+1) × Fin ρ → Fin n => ¬ Function.Injective t).card ≤ n * ((n:ℝ) ^ R / 4) := by
      refine h.trans ?_
      have p : (0:ℝ) < (n:ℝ) ^ R := by positivity
      have : (R:ℝ) ^ 2 ≤ n / 4 := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left this hn0
  -- everything else is counted on the right
  have cover : (univ : Finset (Fin (m+1) × Fin ρ → Fin n)) ⊆
      ((univ.filter fun t => ¬ Function.Injective t) ∪ good) ∪ univ.filter fun t =>
        Function.Injective t ∧ ∃ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card ∧ move A t u ∈ F := by
    intro t _
    by_cases h1 : Function.Injective t
    · by_cases h2 : ∃ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card ∧ move A t u ∈ F
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
      · refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, fun A hA h => h2 ⟨A, hA, h⟩⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩))
  have c := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, hcard] at c
  have c' : (n:ℝ) ^ R ≤ ((univ.filter fun t : Fin (m+1) × Fin ρ → Fin n => ¬ Function.Injective t).card : ℝ) + good.card
      + (univ.filter fun t : Fin (m+1) × Fin ρ → Fin n =>
        Function.Injective t ∧ ∃ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card ∧ move A t u ∈ F).card := by exact_mod_cast c
  linarith

/-- **Theorem 3.** For fixed `m`, `ρ` there is `C` such that for every `n` and every network `p` of `n`
neurons with input functions of degree at most `m` and no self-coupling, a set `S` of fixed points with
pairwise Hamming distance at least `2ρ + 1` satisfies `|S| ≤ C 2ⁿ / n^(ρ + 1/2)`. -/
theorem separated_fixed_points_bound (m ρ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p : Fin n → V n → ℝ), IsNet m p →
    ∀ S : Finset (V n), (∀ u ∈ S, IsFixed p u) → Separated (2 * ρ + 1) S →
      (S.card : ℝ) * ((n:ℝ) ^ ρ * √n) ≤ C * 2 ^ n := by
  classical
  set R := (m+1) * ρ with hR
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ((m+1) * ρ + 1) * 2 ^ (m+3) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (32 * ((m+1) * ρ + 1 : ℕ) * 2 ^ ((m+1) * ρ)) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (16 * 2 ^ ((m+1) * ρ)) := ⟨_, rfl⟩
  have ηpos : 0 < η := by rw [hη]; positivity
  have θpos : 0 < θ := by rw [hθ]; positivity
  obtain ⟨C0, hC0, hC⟩ := badSet_bound m M η ηpos
  let N : ℕ := 16 * (R + 1) ^ 2
  refine ⟨(N:ℝ) ^ (ρ + 1) + 2 * (2 ^ R * (ρ ^ ρ * (C0 / θ + 4 * (8 * m + 1)))), by positivity, ?_⟩
  intro n p hp S hS hsep
  have two : (0:ℝ) < 2 ^ n := by positivity
  have extra : 0 ≤ 2 * ((2:ℝ) ^ R * (ρ ^ ρ * (C0 / θ + 4 * (8 * m + 1)))) := by positivity
  have extra' : 0 ≤ (N:ℝ) ^ (ρ + 1) := by positivity
  by_cases hn : N ≤ n
  swap
  · have triv : (S.card : ℝ) ≤ 2 ^ n := by rw [← card_V']; exact_mod_cast card_le_card (subset_univ _)
    have hnN : (n:ℝ) ≤ N := by exact_mod_cast (not_le.1 hn).le
    have hN1 : (1:ℝ) ≤ N := by
      have : 1 ≤ N := by simp only [N]; nlinarith
      exact_mod_cast this
    have h1 : √(n:ℝ) ≤ N := by
      refine (Real.sqrt_le_sqrt hnN).trans ?_
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h2 : (n:ℝ) ^ ρ * √n ≤ (N:ℝ) ^ (ρ + 1) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnN _) h1 (Real.sqrt_nonneg _) (by positivity)
    have : (S.card : ℝ) * ((n:ℝ) ^ ρ * √n) ≤ 2 ^ n * (N:ℝ) ^ (ρ + 1) := mul_le_mul triv h2 (by positivity) two.le
    nlinarith
  have hn0 : (0:ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (by simp only [N]; positivity) hn
    exact_mod_cast this
  set F := smallSet M η θ p ∪ topSet p with hF
  have hcard : Fintype.card (Fin (m+1) × Fin ρ) = R := by simp [hR]
  have hρR : ρ ≤ R := by rw [hR]; nlinarith
  -- size of `F`
  have hFb : (F.card : ℝ) * √n ≤ (C0 / θ + 4 * (8 * m + 1)) * 2 ^ n := by
    have a := smallSet_bound θpos hC hp
    have b := topSet_bound hp
    have c : (F.card : ℝ) ≤ (smallSet M η θ p).card + (topSet p).card := by exact_mod_cast card_union_le _ _
    have := mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg n)
    linarith
  -- double count
  have low : (S.card : ℝ) * ((n:ℝ) ^ R / 2) ≤ ∑ u ∈ S, ((univ.filter fun t : Fin (m+1) × Fin ρ → Fin n =>
      Function.Injective t ∧ ∃ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card ∧ move A t u ∈ F).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun u hu => half_hit hp u (hS u hu) hM η θ hη hθ hn
  have up : ∑ u ∈ S, ((univ.filter fun t : Fin (m+1) × Fin ρ → Fin n =>
      Function.Injective t ∧ ∃ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card ∧ move A t u ∈ F).card : ℝ)
      ≤ 2 ^ R * (F.card * (ρ ^ ρ * (n:ℝ) ^ (R - ρ))) := by
    have s1 : ∀ u ∈ S, ((univ.filter fun t : Fin (m+1) × Fin ρ → Fin n =>
        Function.Injective t ∧ ∃ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card ∧ move A t u ∈ F).card : ℝ)
        ≤ ∑ A ∈ univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card),
          ((univ.filter fun t : Fin (m+1) × Fin ρ → Fin n => Function.Injective t ∧ move A t u ∈ F).card : ℝ) := by
      intro u _
      have : (univ.filter fun t : Fin (m+1) × Fin ρ → Fin n =>
        Function.Injective t ∧ ∃ A : Finset (Fin (m+1) × Fin ρ), ρ ≤ A.card ∧ move A t u ∈ F)
        ⊆ (univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card)).biUnion fun A =>
          univ.filter fun t : Fin (m+1) × Fin ρ → Fin n => Function.Injective t ∧ move A t u ∈ F := by
        intro t ht
        obtain ⟨-, h1, A, h2, h3⟩ := mem_filter.1 ht
        exact mem_biUnion.2 ⟨A, mem_filter.2 ⟨mem_univ _, h2⟩, mem_filter.2 ⟨mem_univ _, h1, h3⟩⟩
      exact_mod_cast (card_le_card this).trans card_biUnion_le
    refine (sum_le_sum s1).trans ?_
    rw [sum_comm]
    have s2 : ∀ A ∈ univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card),
        ∑ u ∈ S, ((univ.filter fun t : Fin (m+1) × Fin ρ → Fin n => Function.Injective t ∧ move A t u ∈ F).card : ℝ)
        ≤ F.card * (ρ ^ ρ * (n:ℝ) ^ (R - ρ)) := by
      intro A hA
      have := packing ρ S F hsep A (mem_filter.1 hA).2
      rw [hcard] at this; exact_mod_cast this
    refine (sum_le_card_nsmul _ _ _ s2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := card_le_univ (univ.filter (fun A : Finset (Fin (m+1) × Fin ρ) => ρ ≤ A.card))
    rw [Fintype.card_finset, hcard] at this; exact_mod_cast this
  have h1 := low.trans up
  have hpow : (n:ℝ) ^ R = (n:ℝ) ^ (R - ρ) * (n:ℝ) ^ ρ := by rw [← pow_add]; congr 1; omega
  have pp : (0:ℝ) < (n:ℝ) ^ (R - ρ) := by positivity
  have h2 : (S.card : ℝ) * (n:ℝ) ^ ρ ≤ 2 * (2 ^ R * (ρ ^ ρ * F.card)) := by
    rw [hpow] at h1
    have : (n:ℝ) ^ (R - ρ) * ((S.card : ℝ) * (n:ℝ) ^ ρ) ≤ (n:ℝ) ^ (R - ρ) * (2 * (2 ^ R * (ρ ^ ρ * F.card))) := by linarith
    exact le_of_mul_le_mul_left this pp
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (n:ℝ))
  have h4 : 2 * ((2:ℝ) ^ R * (ρ ^ ρ * F.card)) * √n ≤ 2 * (2 ^ R * (ρ ^ ρ * (C0 / θ + 4 * (8 * m + 1)))) * 2 ^ n := by
    have := mul_le_mul_of_nonneg_left hFb (show (0:ℝ) ≤ 2 * (2 ^ R * ρ ^ ρ) by positivity)
    linarith
  have : 0 ≤ (N:ℝ) ^ (ρ + 1) * 2 ^ n := by positivity
  linarith

lemma isNet_der {m : ℕ} {f : V n → ℝ} (hf : f ∈ Deg n (m + 1)) : IsNet m (fun k => der k f) :=
  ⟨fun k => der_mem k hf, fun k x => der_flip k f x⟩

lemma isFixed_der {f : V n → ℝ} {u : V n} (hu : IsMaxAt f u) : IsFixed (fun k => der k f) u := by
  intro k; rw [sg_mul_der]; linarith [hu k]

/-- **Theorem 3 for local maxima.** For fixed `m`, `ρ` there is `C` such that for every `n` and every
function `f` of degree at most `m + 1` on the `n`-cube, a set `S` of strict local maxima of `f` with
pairwise Hamming distance at least `2ρ + 1` satisfies `|S| ≤ C 2ⁿ / n^(ρ + 1/2)`. -/
theorem separated_maxima_bound (m ρ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : V n → ℝ), f ∈ Deg n (m + 1) →
    ∀ S : Finset (V n), (∀ u ∈ S, IsMaxAt f u) → Separated (2 * ρ + 1) S →
      (S.card : ℝ) * ((n:ℝ) ^ ρ * √n) ≤ C * 2 ^ n := by
  obtain ⟨C, hC, h⟩ := separated_fixed_points_bound m ρ
  exact ⟨C, hC, fun n f hf S hS => h n _ (isNet_der hf) S fun u hu => isFixed_der (hS u hu)⟩

/-- `x` beats every other point within Hamming distance `k`. -/
def IsMaxWithin (k : ℕ) (f : V n → ℝ) (x : V n) : Prop := ∀ y, y ≠ x → dist' x y ≤ k → f y < f x

lemma dist_comm' (x y : V n) : dist' x y = dist' y x := by
  unfold dist'; congr 1; ext i; simp [ne_comm]

open Classical in
/-- **Corollary.** For fixed `m` and `k ≥ 1`, a function of degree at most `m + 1` has at most
`C 2ⁿ / n^(⌊k/2⌋ + 1/2)` points that beat every other point within Hamming distance `k`. -/
theorem k_flip_bound (m k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : V n → ℝ), f ∈ Deg n (m + 1) →
    ((univ.filter fun x => IsMaxWithin k f x).card : ℝ) * ((n:ℝ) ^ (k / 2) * √n) ≤ C * 2 ^ n := by
  obtain ⟨C, hC, h⟩ := separated_maxima_bound m (k / 2)
  refine ⟨C, hC, fun n f hf => h n f hf _ ?_ ?_⟩
  · intro u hu i
    refine (mem_filter.1 hu).2 _ (flip_ne i u) ?_
    rw [dist_eq_one.2 ⟨i, rfl⟩]; exact hk
  · intro u hu v hv hne
    by_contra hcon
    have hd : dist' u v ≤ k := by omega
    have a := (mem_filter.1 hu).2 v hne.symm hd
    have b := (mem_filter.1 hv).2 u hne (by rw [dist_comm']; exact hd)
    exact lt_asymm a b

end LocalMax
