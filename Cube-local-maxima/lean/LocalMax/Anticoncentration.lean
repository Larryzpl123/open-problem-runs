import LocalMax.Main

/-!
# A polynomial is rarely small compared with many of its discrete derivatives

`Big M p x` is the set of directions `i` in which the change `D i p x = p x - p (flip i x)` is nonzero
and at least `|p x| / M`. For a polynomial `p` of bounded degree, `Big M p x` has at least `η n`
elements for at most a `C / √n` proportion of the points `x`.
-/

open Finset BigOperators

namespace LocalMax

variable {n : ℕ}

def D (i : Fin n) (p : V n → ℝ) (x : V n) : ℝ := p x - p (flip i x)

lemma abs_der (i : Fin n) (p : V n → ℝ) (x : V n) : |der i p x| = |D i p x| := by
  unfold D; rw [← sg_mul_der, abs_mul]
  rcases sg_cases (x i) with a | a <;> rw [a] <;> simp

open Classical in
noncomputable def Big (M : ℝ) (p : V n → ℝ) (x : V n) : Finset (Fin n) :=
  univ.filter fun i => D i p x ≠ 0 ∧ |p x| ≤ M * |D i p x|

open Classical in
noncomputable def badSet (M η : ℝ) (p : V n → ℝ) : Finset (V n) :=
  univ.filter fun x => η * n ≤ (Big M p x).card

lemma D_deg_zero {p : V n → ℝ} (hp : p ∈ Deg n 0) (i : Fin n) (x : V n) : D i p x = 0 := by
  refine Submodule.span_induction (p := fun p _ => D i p x = 0) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨S, hS, rfl⟩
    have : S i = false := by
      by_contra h
      have h' : S i = true := by simpa using h
      have : 0 < wt S := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, h'⟩⟩
      omega
    simp [D, chi_flip' S x i this]
  · simp [D]
  · intro u v _ _ hu hv; simp only [D, Pi.add_apply] at *; linarith
  · intro c u _ hu; simp only [D, Pi.smul_apply, smul_eq_mul] at *; rw [← mul_sub, hu, mul_zero]

/-- The `k` largest elements of a finset with respect to `v`. -/
lemma exists_top {α : Type*} [DecidableEq α] (G : Finset α) (v : α → ℝ) (k : ℕ) (hk : k ≤ G.card) :
    ∃ I ⊆ G, I.card = k ∧ ∀ i ∈ I, ∀ j ∈ G \ I, v j ≤ v i := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨I, hI, hc, h⟩ := ih (by omega)
    have hne : (G \ I).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hI]; omega
    obtain ⟨m, hm, hmax⟩ := (G \ I).exists_max_image v hne
    have hm' := mem_sdiff.1 hm
    refine ⟨insert m I, insert_subset hm'.1 hI, by rw [card_insert_of_notMem hm'.2, hc], ?_⟩
    intro i hi j hj
    have hj' := mem_sdiff.1 hj
    have hjI : j ∉ I := fun h => hj'.2 (mem_insert_of_mem h)
    rcases mem_insert.1 hi with rfl | hi
    · exact hmax j (mem_sdiff.2 ⟨hj'.1, hjI⟩)
    · exact h i hi j (mem_sdiff.2 ⟨hj'.1, hjI⟩)

/-- Number of directions in which `sgn q` changes at `x`. -/
noncomputable def sensAt (q : V n → ℝ) (x : V n) : ℝ :=
  ∑ i, if sgn (q x) ≠ sgn (q (flip i x)) then (1:ℝ) else 0

lemma sum_sensAt (q : V n → ℝ) : ∑ x, sensAt q x = sens (fun x => sgn (q x)) := by
  unfold sensAt sens; exact sum_comm

lemma sensAt_nonneg (q : V n → ℝ) (x : V n) : 0 ≤ sensAt q x :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma sensAt_ge (q : V n → ℝ) (x : V n) (I : Finset (Fin n))
    (h : ∀ i ∈ I, sgn (q x) ≠ sgn (q (flip i x))) : (I.card : ℝ) ≤ sensAt q x := by
  unfold sensAt
  calc (I.card : ℝ) = ∑ i ∈ I, (1:ℝ) := by simp
    _ = ∑ i ∈ I, if sgn (q x) ≠ sgn (q (flip i x)) then (1:ℝ) else 0 :=
        sum_congr rfl fun i hi => by rw [ite_eq_left (h i hi)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by split_ifs <;> norm_num

/-- The polynomials `p - (t/4) ∂ⱼ p`. -/
noncomputable def qq (p : V n → ℝ) (j : Fin n) (t : ℤ) : V n → ℝ := fun x => p x - (t / 4 : ℝ) * der j p x

noncomputable def KK (M : ℕ) : Finset ℤ := Finset.Icc (-(4 * M + 4 : ℤ)) (4 * M + 4)

lemma card_KK (M : ℕ) : ((KK M).card : ℝ) = 8 * M + 9 := by
  unfold KK; rw [Int.card_Icc]
  have : ((4 * M + 4 : ℤ) + 1 - (-(4 * M + 4 : ℤ))).toNat = 8 * M + 9 := by omega
  rw [this]; push_cast; ring

/-- Choice of the shift: `q = p - (t/4)∂` has the sign `ε` and size at most `|∂|/4`. -/
lemma exists_shift (M : ℕ) (P d ε : ℝ) (hd : d ≠ 0) (hP : |P| ≤ M * |d|) (hε : ε = 1 ∨ ε = -1) :
    ∃ t ∈ KK M, 0 < ε * (P - (t / 4 : ℝ) * d) ∧ ε * (P - (t / 4 : ℝ) * d) ≤ |d| / 4 := by
  have hc : |P / d| ≤ M := by rw [abs_div, div_le_iff₀ (abs_pos.2 hd)]; exact hP
  rw [abs_le] at hc
  set c := P / d with hcdef
  have hPc : P = c * d := by rw [hcdef]; field_simp
  -- `s` is the sign of `ε d`
  have key : ∀ t : ℤ, ε * (P - (t / 4 : ℝ) * d) = (c - t / 4) * (ε * d) := by intro t; rw [hPc]; ring
  have habs : |ε * d| = |d| := by rcases hε with h | h <;> rw [h] <;> simp
  rcases lt_or_gt_of_ne (show ε * d ≠ 0 by rcases hε with h | h <;> rw [h] <;> simpa using hd) with hs | hs
  · refine ⟨⌊4 * c⌋ + 1, ?_, ?_, ?_⟩
    · unfold KK; rw [Finset.mem_Icc]
      have a : (-(4 * M : ℤ)) ≤ ⌊4 * c⌋ := Int.le_floor.2 (by push_cast; linarith)
      have b : ⌊4 * c⌋ ≤ (4 * M : ℤ) := by
        have := Int.floor_le (4 * c)
        have : ((⌊4 * c⌋ : ℤ) : ℝ) ≤ ((4 * M : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      constructor <;> omega
    · rw [key]; have := Int.lt_floor_add_one (4 * c)
      push_cast; exact mul_pos_of_neg_of_neg (by linarith) hs
    · rw [key, ← habs, abs_of_neg hs]; have := Int.floor_le (4 * c)
      push_cast; nlinarith
  · refine ⟨⌈4 * c⌉ - 1, ?_, ?_, ?_⟩
    · unfold KK; rw [Finset.mem_Icc]
      have a : ⌈4 * c⌉ ≤ (4 * M : ℤ) := Int.ceil_le.2 (by push_cast; linarith)
      have b : (-(4 * M : ℤ)) ≤ ⌈4 * c⌉ := by
        have := Int.le_ceil (4 * c)
        have : ((-(4 * M : ℤ) : ℤ) : ℝ) ≤ ((⌈4 * c⌉ : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      constructor <;> omega
    · rw [key]; have := Int.ceil_lt_add_one (4 * c)
      push_cast; exact mul_pos (by linarith) hs
    · rw [key, ← habs, abs_of_pos hs]; have := Int.le_ceil (4 * c)
      push_cast; nlinarith

/-- If `q = p - (t/4)∂ⱼp` has sign `ε` and size `≤ |∂|/4` at `x`, the step in direction `i` moves `p`
by at least `|∂|` against `ε`, and `∂ⱼp` changes little, then `sgn q` changes. -/
lemma sign_change (M : ℕ) (p : V n → ℝ) (j i : Fin n) (x : V n) (t : ℤ) (ht : t ∈ KK M) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (h0 : 0 < ε * qq p j t x) (h1 : ε * qq p j t x ≤ |der j p x| / 4)
    (h2 : |der j p x| ≤ ε * D i p x)
    (h3 : (2 * (M + 1) : ℝ) * |D i (der j p) x| ≤ |der j p x|) :
    sgn (qq p j t x) ≠ sgn (qq p j t (flip i x)) := by
  have ht' : |(t / 4 : ℝ)| ≤ M + 1 := by
    unfold KK at ht; rw [Finset.mem_Icc] at ht
    have a : (-(4 * M + 4 : ℝ)) ≤ t := by exact_mod_cast ht.1
    have b : (t : ℝ) ≤ 4 * M + 4 := by exact_mod_cast ht.2
    rw [abs_le]; constructor <;> linarith
  have e : qq p j t (flip i x) = qq p j t x - D i p x + (t / 4 : ℝ) * D i (der j p) x := by
    unfold qq D; ring
  have b : |(t / 4 : ℝ) * D i (der j p) x| ≤ |der j p x| / 2 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right ht' (abs_nonneg (D i (der j p) x))
    linarith
  have b' : ε * ((t / 4 : ℝ) * D i (der j p) x) ≤ |der j p x| / 2 := by
    rcases hε with h | h <;> rw [h]
    · linarith [le_abs_self ((t / 4 : ℝ) * D i (der j p) x)]
    · linarith [neg_abs_le ((t / 4 : ℝ) * D i (der j p) x)]
  have pos : 0 < |der j p x| := by linarith
  have neg : ε * qq p j t (flip i x) < 0 := by
    rw [e]
    have : ε * (qq p j t x - D i p x + (t / 4 : ℝ) * D i (der j p) x)
      = ε * qq p j t x - ε * D i p x + ε * ((t / 4 : ℝ) * D i (der j p) x) := by ring
    rw [this]; linarith
  unfold sgn
  rcases hε with h | h <;> rw [h] at h0 neg <;> split_ifs <;> (intro; linarith)

end LocalMax
