import LocalMax.Basic

/-! # Characters and degree on the cube -/

open Finset BigOperators

namespace LocalMax

/-- `true ↦ 1`, `false ↦ -1`. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]
lemma sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

variable {n : ℕ}

/-- The character of the set `{i | S i}`. -/
def chi (S x : V n) : ℝ := ∏ i, if S i then sg (x i) else 1

/-- Number of `true` coordinates. -/
def wt (S : V n) : ℕ := (univ.filter fun i => S i = true).card

/-- Functions on the cube of degree at most `k`. -/
def Deg (n k : ℕ) : Submodule ℝ (V n → ℝ) := Submodule.span ℝ {a | ∃ S : V n, wt S ≤ k ∧ a = chi S}

def sxor (S T : V n) : V n := fun i => xor (S i) (T i)

lemma chi_mul (S T x : V n) : chi S x * chi T x = chi (sxor S T) x := by
  unfold chi; rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ => ?_
  have := sg_mul_self (x i)
  have e : sxor S T i = xor (S i) (T i) := rfl
  rw [e]
  rcases Bool.eq_false_or_eq_true (S i) with a | a <;>
    rcases Bool.eq_false_or_eq_true (T i) with b | b <;> rw [a, b] <;> simp [this]

lemma wt_sxor (S T : V n) : wt (sxor S T) ≤ wt S + wt T := by
  unfold wt; refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i; simp only [mem_filter, mem_univ, true_and, mem_union]
  have e : sxor S T i = xor (S i) (T i) := rfl
  rw [e]
  rcases Bool.eq_false_or_eq_true (S i) with a | a <;>
    rcases Bool.eq_false_or_eq_true (T i) with b | b <;> rw [a, b] <;> simp

lemma chi_flip (S x : V n) (i : Fin n) (h : S i = true) : chi S (flip i x) = - chi S x := by
  unfold chi
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => if S j then sg (x j) else 1) (mem_univ i)]
  have : ∏ j ∈ univ.erase i, (if S j then sg (flip i x j) else 1) = ∏ j ∈ univ.erase i, (if S j then sg (x j) else 1) := by
    refine prod_congr rfl fun j hj => ?_
    simp [flip, ne_of_mem_erase hj]
  rw [this]; simp [h, flip, sg_not]

lemma chi_flip' (S x : V n) (i : Fin n) (h : S i = false) : chi S (flip i x) = chi S x := by
  unfold chi; refine prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [flip, hj]

lemma chi_cases (S x : V n) : chi S x = 1 ∨ chi S x = -1 := by
  unfold chi
  refine prod_induction _ (fun r : ℝ => r = 1 ∨ r = -1) ?_ (Or.inl rfl) ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · intro i _; split_ifs
    · exact sg_cases _
    · exact Or.inl rfl

lemma chi_sq (S x : V n) : chi S x * chi S x = 1 := by
  rcases chi_cases S x with h | h <;> rw [h] <;> norm_num

lemma sum_chi_eq_zero (S : V n) (i : Fin n) (h : S i = true) : ∑ x, chi S x = 0 := by
  have e : ∑ x, chi S x = - ∑ x, chi S x := by
    conv_lhs => rw [← sum_flip i]
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => chi_flip S x i h
  linarith

lemma chi_orth (S T : V n) (h : S ≠ T) : ∑ x, chi S x * chi T x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  simp_rw [chi_mul]
  refine sum_chi_eq_zero _ i ?_
  have e : sxor S T i = xor (S i) (T i) := rfl
  rw [e]; revert hi
  rcases Bool.eq_false_or_eq_true (S i) with a | a <;>
    rcases Bool.eq_false_or_eq_true (T i) with b | b <;> rw [a, b] <;> simp

lemma chi_mem {S : V n} {k : ℕ} (h : wt S ≤ k) : chi S ∈ Deg n k := Submodule.subset_span ⟨S, h, rfl⟩

lemma Deg_mono {j k : ℕ} (h : j ≤ k) : Deg n j ≤ Deg n k := by
  refine Submodule.span_mono ?_; rintro a ⟨S, hS, rfl⟩; exact ⟨S, hS.trans h, rfl⟩

lemma Deg_mul {r s : ℕ} {a b : V n → ℝ} (ha : a ∈ Deg n r) (hb : b ∈ Deg n s) :
    (fun x => a x * b x) ∈ Deg n (r + s) := by
  refine Submodule.span_induction (p := fun a _ => (fun x => a x * b x) ∈ Deg n (r + s)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨S, hS, rfl⟩
    refine Submodule.span_induction (p := fun b _ => (fun x => chi S x * b x) ∈ Deg n (r + s)) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨T, hT, rfl⟩
      simp_rw [chi_mul]
      exact chi_mem ((wt_sxor S T).trans (add_le_add hS hT))
    · convert (Deg n (r+s)).zero_mem using 1; funext x; simp
    · intro u v _ _ hu hv; convert (Deg n (r+s)).add_mem hu hv using 1; funext x; simp [mul_add]
    · intro c u _ hu
      have := (Deg n (r+s)).smul_mem c hu
      refine (congrArg (· ∈ Deg n (r+s)) ?_).mp this
      funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · convert (Deg n (r+s)).zero_mem using 1; funext x; simp
  · intro u v _ _ hu hv; convert (Deg n (r+s)).add_mem hu hv using 1; funext x; simp [add_mul]
  · intro c u _ hu
    have := (Deg n (r+s)).smul_mem c hu
    refine (congrArg (· ∈ Deg n (r+s)) ?_).mp this
    funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Full parity. -/
def full (n : ℕ) : V n := fun _ => true

lemma full_orth {k : ℕ} (hk : k < n) {a : V n → ℝ} (ha : a ∈ Deg n k) : ∑ x, chi (full n) x * a x = 0 := by
  refine Submodule.span_induction (p := fun a _ => ∑ x, chi (full n) x * a x = 0) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨S, hS, rfl⟩
    refine chi_orth _ _ ?_
    rintro rfl
    simp [wt, full] at hS; omega
  · simp
  · intro u v _ _ hu hv; simp only [Pi.add_apply, mul_add, sum_add_distrib, hu, hv, add_zero]
  · intro c u _ hu
    have : ∑ x, chi (full n) x * (c • u) x = c * ∑ x, chi (full n) x * u x := by
      rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hu, mul_zero]

/-- The coordinate function `x ↦ ± 1`. -/
lemma coord_mem (i : Fin n) : (fun x : V n => sg (x i)) ∈ Deg n 1 := by
  have : (fun x : V n => sg (x i)) = chi (fun j => decide (j = i)) := by
    funext x; unfold chi; simp
  rw [this]; refine chi_mem ?_
  simp [wt, filter_eq']

lemma const_mem (c : ℝ) (k : ℕ) : (fun _ : V n => c) ∈ Deg n k := by
  have h : chi (fun _ => false : V n) ∈ Deg n k := chi_mem (by simp [wt])
  have := (Deg n k).smul_mem c h
  refine (congrArg (· ∈ Deg n k) ?_).mp this
  funext x; simp [chi]

/-- Every function has degree at most `n`; the characters are linearly independent. -/
lemma chi_linIndep : LinearIndependent ℝ (fun S : V n => (chi S : V n → ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  have h : ∑ x, (∑ S, g S • (chi S : V n → ℝ)) x * chi T x = 0 := by rw [hg]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul] at h
  rw [sum_comm] at h
  have h2 : ∀ S, ∑ x, g S * chi S x * chi T x = if S = T then g T * 2 ^ n else 0 := by
    intro S; simp_rw [mul_assoc]; rw [← mul_sum]
    split_ifs with e
    · subst e; simp [chi_sq]
    · rw [chi_orth S T e, mul_zero]
  simp_rw [h2] at h
  simpa using h

end LocalMax
