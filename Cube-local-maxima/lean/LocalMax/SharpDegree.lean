import LocalMax.Sharp

/-! # The order in Theorem 2 is attained -/

open Finset BigOperators

namespace LocalMax

variable {n : ℕ}

/-- Some `k` elements of `G` carry at least the average share of the total weight. -/
lemma exists_heavy {α : Type*} [DecidableEq α] (v : α → ℝ) (G : Finset α) :
    ∀ m : ℕ, m ≤ G.card → ∃ I ⊆ G, I.card = G.card - m ∧
      ((G.card - m : ℕ) : ℝ) * ∑ i ∈ G, v i ≤ G.card * ∑ i ∈ I, v i := by
  intro m
  induction m with
  | zero => intro _; exact ⟨G, Subset.refl _, by simp, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨I, hI, hc, h⟩ := ih (by omega)
    have hne : I.Nonempty := by rw [← card_pos]; omega
    obtain ⟨a, ha, hmin⟩ := I.exists_min_image v hne
    refine ⟨I.erase a, (erase_subset _ _).trans hI, by rw [card_erase_of_mem ha]; omega, ?_⟩
    have e := add_sum_erase I v ha
    have hk : ((G.card - m : ℕ) : ℝ) = ((G.card - (m + 1) : ℕ) : ℝ) + 1 := by
      have : G.card - m = (G.card - (m + 1)) + 1 := by omega
      rw [this]; push_cast; ring
    have hcr : (I.card : ℝ) = ((G.card - (m + 1) : ℕ) : ℝ) + 1 := by rw [hc, hk]
    set k : ℝ := ((G.card - (m + 1) : ℕ) : ℝ) with hkdef
    have k0 : 0 ≤ k := Nat.cast_nonneg _
    have g0 : (0:ℝ) ≤ G.card := Nat.cast_nonneg _
    have h1 : (k + 1) * v a ≤ ∑ i ∈ I, v i := by
      rw [← hcr, ← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ hmin
    rw [hk] at h
    have h2 : k * ∑ i ∈ I, v i ≤ (k + 1) * ∑ i ∈ I.erase a, v i := by nlinarith
    have h3 : (k + 1) * (k * ∑ i ∈ G, v i) ≤ (k + 1) * (G.card * ∑ i ∈ I.erase a, v i) := by
      have a1 := mul_le_mul_of_nonneg_left h k0
      have a2 := mul_le_mul_of_nonneg_left h2 g0
      nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)

/-- The sum of all coordinates, read as `±1`. -/
def tot (x : V n) : ℤ := lin (fun _ => 1) x

lemma tot_flip (i : Fin n) (x : V n) : tot (flip i x) = tot x + 2 ∨ tot (flip i x) = tot x - 2 := by
  have h : ∀ y : V n, tot y = (if y i then 1 else -1) + ∑ j ∈ univ.erase i, (if y j then (1:ℤ) else -1) := by
    intro y; unfold tot lin; rw [← add_sum_erase univ _ (mem_univ i)]; simp
  have e : ∑ j ∈ univ.erase i, (if flip i x j then (1:ℤ) else -1) = ∑ j ∈ univ.erase i, (if x j then (1:ℤ) else -1) :=
    sum_congr rfl fun j hj => by simp [flip, ne_of_mem_erase hj]
  rw [h (flip i x), h x, e]
  have : flip i x i = !(x i) := by simp [flip]
  rw [this]; cases x i <;> simp <;> omega

/-- The function `-∏ (tot - w)²` over a set of levels. -/
noncomputable def lev (I : Finset ℤ) (x : V n) : ℝ := -∏ w ∈ I, (((tot x : ℤ) : ℝ) - w) ^ 2

lemma prod_mem (I : Finset ℤ) : (fun x : V n => ∏ w ∈ I, (((tot x : ℤ) : ℝ) - w) ^ 2) ∈ Deg n (2 * I.card) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const_mem (n := n) 1 0
  | insert a I ha ih =>
    have h1 := Deg_mul (lin_mem (n := n) (fun _ => 1) a) (lin_mem (n := n) (fun _ => 1) a)
    have h2 := Deg_mul h1 ih
    rw [card_insert_of_notMem ha, show 2 * (I.card + 1) = 1 + 1 + 2 * I.card by ring]
    refine (congrArg (· ∈ Deg n (1 + 1 + 2 * I.card)) ?_).mp h2
    funext x; rw [prod_insert ha, sq]; rfl

lemma lev_mem (I : Finset ℤ) : lev (n := n) I ∈ Deg n (2 * I.card) :=
  (Deg n (2 * I.card)).neg_mem (prod_mem I)

lemma lev_max (I : Finset ℤ) (r : ℤ) (hI : ∀ w ∈ I, w % 4 = r) (x : V n) (hx : tot x ∈ I) :
    IsMaxAt (lev I) x := by
  intro i
  have h0 : lev I x = 0 := by
    unfold lev; rw [prod_eq_zero hx (by simp), neg_zero]
  have h1 : ∀ w ∈ I, tot (flip i x) ≠ w := by
    intro w hw e
    have a := hI _ hx; have b := hI w hw
    rcases tot_flip i x with h | h <;> omega
  rw [h0]; unfold lev
  refine neg_neg_of_pos (prod_pos fun w hw => ?_)
  have : ((tot (flip i x) : ℤ) : ℝ) - w ≠ 0 := by
    intro h; exact h1 w hw (by exact_mod_cast sub_eq_zero.1 h)
  positivity

open Classical in
/-- At least three quarters of the cube has `|tot x| ≤ 2√n`. -/
lemma central_mass (hn : 0 < n) :
    (3:ℝ) / 4 * 2 ^ n ≤ ((univ.filter fun x : V n => tot x ∈ Icc (-⌊2 * √(n:ℝ)⌋) ⌊2 * √(n:ℝ)⌋).card : ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn0
  have hss : √(n:ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  set K : ℤ := ⌊2 * √(n:ℝ)⌋
  have hK2 : 2 * √(n:ℝ) < K + 1 := Int.lt_floor_add_one _
  let far := univ.filter fun x : V n => ¬ (tot x ∈ Icc (-K) K)
  have hfar : 4 * (n:ℝ) * (far.card : ℝ) ≤ 2 ^ n * n := by
    calc 4 * (n:ℝ) * (far.card : ℝ) = ∑ x ∈ far, 4 * (n:ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ far, ((tot x : ℤ) : ℝ) ^ 2 := by
          refine sum_le_sum fun x hx => ?_
          have h := (mem_filter.1 hx).2
          rw [mem_Icc, not_and_or, not_le, not_le] at h
          rcases h with h | h
          · have : tot x + 1 ≤ -K := h
            have : ((tot x : ℤ):ℝ) + 1 ≤ -K := by exact_mod_cast this
            nlinarith
          · have : K + 1 ≤ tot x := h
            have : (K:ℝ) + 1 ≤ ((tot x : ℤ):ℝ) := by exact_mod_cast this
            nlinarith
      _ ≤ ∑ x : V n, ((tot x : ℤ) : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = 2 ^ n * n := by unfold tot; rw [lin_second_moment]; simp
  have hfar' : (far.card : ℝ) ≤ 2 ^ n / 4 := by
    have h4 : (n:ℝ) * (4 * (far.card : ℝ)) ≤ n * 2 ^ n := by linarith
    have := le_of_mul_le_mul_left h4 hn0
    linarith
  have htot : ((univ.filter fun x : V n => tot x ∈ Icc (-K) K).card : ℝ) + far.card = 2 ^ n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (V n))) (fun x => tot x ∈ Icc (-K) K)
    rw [← card_V']; exact_mod_cast this
  linarith

open Classical in
/-- **The order in Theorem 2 is attained.** For all `n ≥ 1` and `d ≥ 2` some function of degree at most `d`
on the `n`-cube has at least `min(d/√n, 1) · 2ⁿ / 80` strict local maxima. -/
theorem degree_sharp (hn : 0 < n) (d : ℕ) (hd : 2 ≤ d) : ∃ f : V n → ℝ, f ∈ Deg n d ∧
    1 / 80 * min (d / √(n:ℝ)) 1 * 2 ^ n ≤ ((univ.filter fun x => IsMaxAt f x).card : ℝ) := by
  have hs : (1:ℝ) ≤ √n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  have pp : (0:ℝ) < 2 ^ n := by positivity
  set K : ℤ := ⌊2 * √(n:ℝ)⌋ with hK
  have hK1 : (K:ℝ) ≤ 2 * √n := Int.floor_le _
  have hK0 : 0 ≤ K := Int.floor_nonneg.2 (by linarith)
  let N : ℤ → ℝ := fun w => ((univ.filter fun x : V n => tot x = w).card : ℝ)
  have sumN : ∀ I : Finset ℤ, ((univ.filter fun x : V n => tot x ∈ I).card : ℝ) = ∑ w ∈ I, N w := by
    intro I
    rw [card_eq_sum_card_fiberwise (f := tot) (t := I) (fun x hx => by simpa using hx)]
    push_cast
    refine sum_congr rfl fun w hw => ?_
    simp only [N]; congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
  -- a residue class mod 4 with a quarter of the central mass
  obtain ⟨r, hr⟩ : ∃ r ∈ Icc (0:ℤ) 3, (3:ℝ) / 16 * 2 ^ n ≤ ∑ w ∈ (Icc (-K) K).filter (fun w => w % 4 = r), N w := by
    by_contra hcon; push Not at hcon
    have h1 := central_mass hn
    rw [sumN, ← sum_fiberwise_of_maps_to (g := fun w : ℤ => w % 4) (t := Icc (0:ℤ) 3)
      (fun w _ => by rw [mem_Icc]; omega)] at h1
    have h2 := sum_lt_sum_of_nonempty (s := Icc (0:ℤ) 3) ⟨0, by simp⟩ hcon
    rw [sum_const, Int.card_Icc] at h2
    norm_num at h2; linarith
  obtain ⟨-, hr⟩ := hr
  set G := (Icc (-K) K).filter (fun w => w % 4 = r) with hG
  have hGc : (G.card : ℝ) ≤ 5 * √n := by
    have a : (G.card : ℝ) ≤ ((Icc (-K) K).card : ℝ) := by exact_mod_cast card_filter_le _ _
    have b : ((Icc (-K) K).card : ℝ) = 2 * K + 1 := by
      rw [Int.card_Icc]
      have : ((K + 1 - -K).toNat : ℤ) = 2 * K + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
      exact_mod_cast this
    linarith
  have fin : ∀ I ⊆ G, 2 * I.card ≤ d → 1 / 80 * min (d / √(n:ℝ)) 1 * 2 ^ n ≤ ∑ w ∈ I, N w →
      ∃ f : V n → ℝ, f ∈ Deg n d ∧
        1 / 80 * min (d / √(n:ℝ)) 1 * 2 ^ n ≤ ((univ.filter fun x => IsMaxAt f x).card : ℝ) := by
    intro I hI hc h
    refine ⟨lev I, Deg_mono hc (lev_mem I), h.trans ?_⟩
    rw [← sumN]
    refine Nat.cast_le.2 (card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩)
    exact lev_max I r (fun w hw => (mem_filter.1 (hI hw)).2) x (mem_filter.1 hx).2
  by_cases hc : G.card ≤ d / 2
  · refine fin G (Subset.refl _) (by omega) (le_trans ?_ hr)
    have : min (d / √(n:ℝ)) 1 ≤ 1 := min_le_right _ _
    nlinarith
  · obtain ⟨I, hI, hIc, h⟩ := exists_heavy N G (G.card - d / 2) (Nat.sub_le _ _)
    have e : G.card - (G.card - d / 2) = d / 2 := by omega
    rw [e] at h hIc
    refine fin I hI (by omega) ?_
    have hd3 : (d:ℝ) ≤ 3 * ((d / 2 : ℕ) : ℝ) := by
      have : d ≤ 3 * (d / 2) := by omega
      exact_mod_cast this
    have S0 : 0 ≤ ∑ w ∈ I, N w := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : ((d / 2 : ℕ) : ℝ) * (3 / 16 * 2 ^ n) ≤ 5 * √n * ∑ w ∈ I, N w :=
      (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans (h.trans (mul_le_mul_of_nonneg_right hGc S0))
    have h2 : (d:ℝ) * 2 ^ n ≤ 80 * (∑ w ∈ I, N w) * √n := by nlinarith
    have h3 : (d:ℝ) / √n * 2 ^ n ≤ 80 * ∑ w ∈ I, N w := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; exact h2
    have h4 : min (d / √(n:ℝ)) 1 * 2 ^ n ≤ (d:ℝ) / √n * 2 ^ n := mul_le_mul_of_nonneg_right (min_le_left _ _) pp.le
    linarith

end LocalMax
