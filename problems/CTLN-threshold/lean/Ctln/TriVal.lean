import Ctln.TriGraph
open Finset

namespace CTLN
namespace Tri
section
variable {h : ℕ} {J : Type} {K : ℕ} [Fintype J]
variable (R : J → ℕ) (ι : Fin h → J) (top : J) (φ : Fin h → Prop)
variable (x F : ℂ) (E : Fin h → ℂ)

/-- partial sums of `E` -/
noncomputable def S (r : ℕ) : ℂ := ∑ e : Fin h, wt ((e:ℕ) < r) (E e)

/-- generating function of the walks that start in a vertex -/
noncomputable def val : St h J K → ℂ
  | Al a e => E e * F^(2*h-1-a)
  | Ah a e => E e * F^(a:ℕ)
  | Xl a j => if R j ≤ a+1 then F^(2*h-1-a) * (1 + x * S E (R j))
      else F^(a:ℕ) * (1 + x * S E h) + x * F^(2*h-1-a) * (S E (R j) - S E (a+1))
  | Xh a j => F^(a:ℕ) * (1 + x * S E (R j))
  | Yy a => F^(2*h-1-a) * (1 + x * S E (a+1))
  | Pd _ => 1

variable {R ι top φ x F E}

lemma geo1 (a : ℕ) (ha : a ≤ h) : (F-1) * ∑ b : Fin h, wt ((b:ℕ) < a) (F^(b:ℕ)) = F^a - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have : ∀ b : Fin h, wt ((b:ℕ) < a+1) (F^(b:ℕ)) = wt ((b:ℕ) < a) (F^(b:ℕ)) + wt (b = ⟨a, ha⟩ ∧ True) (F^(b:ℕ)) := by
      intro b
      by_cases h1 : (b:ℕ) < a
      · have h3 : b ≠ ⟨a, ha⟩ := by rintro rfl; simp at h1
        simp [h1, h3, Nat.lt_succ_of_lt h1]
      · by_cases h2 : (b:ℕ) = a
        · have : b = ⟨a, ha⟩ := Fin.ext h2
          simp [this]
        · have h3 : b ≠ ⟨a, ha⟩ := by rintro rfl; simp at h2
          have h4 : ¬ (b:ℕ) < a+1 := by omega
          simp [h1, h3, h4]
    simp only [this, Finset.sum_add_distrib, mul_add, ih (by omega), sum_one]
    simp only [wt_true]; ring

lemma geo2 (a : ℕ) (ha : a < h) :
    (F-1) * ∑ b : Fin h, wt (a < (b:ℕ)) (F^(b:ℕ) + F^(2*h-1-b)) = F^(2*h-1-a) - F^(a+1) := by
  obtain ⟨d, hd⟩ : ∃ d, h = a + 1 + d := ⟨h - (a+1), by omega⟩
  induction d generalizing a with
  | zero =>
    have : ∀ b : Fin h, wt (a < (b:ℕ)) (F^(b:ℕ) + F^(2*h-1-b)) = 0 := fun b => wt_neg (by omega) _
    simp only [this, Finset.sum_const_zero, mul_zero]
    rw [show 2*h-1-a = a+1 by omega]; ring
  | succ d ih =>
    have ha' : a+1 < h := by omega
    have : ∀ b : Fin h, wt (a < (b:ℕ)) (F^(b:ℕ) + F^(2*h-1-b)) = wt (a+1 < (b:ℕ)) (F^(b:ℕ) + F^(2*h-1-b))
        + wt (b = ⟨a+1, ha'⟩ ∧ True) (F^(b:ℕ) + F^(2*h-1-b)) := by
      intro b
      by_cases h1 : a + 1 < (b:ℕ)
      · have h3 : b ≠ ⟨a+1, ha'⟩ := by rintro rfl; simp at h1
        simp [h1, h3, show a < (b:ℕ) by omega]
      · by_cases h2 : (b:ℕ) = a+1
        · have : b = ⟨a+1, ha'⟩ := Fin.ext h2
          simp [this]
        · have h3 : b ≠ ⟨a+1, ha'⟩ := by rintro rfl; simp at h2
          have h4 : ¬ a < (b:ℕ) := by omega
          simp [h1, h3, h4]
    simp only [this, Finset.sum_add_distrib, mul_add, ih (a+1) ha' (by omega), sum_one]
    simp only [wt_true]
    rw [show 2*h-1-a = (2*h-1-(a+1)) + 1 by omega]; ring

/-- adding the monomers of the copies after the low copy `a`, up to the partner of `a+1` -/
lemma later_low (hF : F = 1 + x * (1 + x * S E h)) (htop : R top = h) (a : Fin h) :
    x * (∑ b : Fin h, wt (a < b ∧ (b:ℕ)+1 < h) (val (K := K) R x F E (Xl b top))
      + ∑ b : Fin h, wt (a < b ∧ ¬ (b:ℕ)+1 < h) (val (K := K) R x F E (Xh b top))
      + ∑ b : Fin h, wt (a < b) (val (J := J) (K := K) R x F E (Yy b))) = F^(2*h-1-a) - F^((a:ℕ)+1) := by
  rw [← geo2 a a.2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hF' : F - 1 = x * (1 + x * S E h) := by rw [hF]; ring_nf
  rw [hF']
  by_cases h1 : a < b
  · have h1' : (a:ℕ) < b := h1
    by_cases h2 : (b:ℕ)+1 < h
    · simp only [h1, h1', h2, val, htop, not_true, and_true, and_false, wt_true, wt_false, not_le.mpr h2, if_false]
      ring
    · have h3 : (b:ℕ)+1 = h := by have := b.2; omega
      simp only [h1, h1', h2, val, htop, not_false_iff, and_true, and_false, wt_true, wt_false, h3, lt_self_iff_false, le_refl, if_true]
      ring
  · have h1' : ¬ (a:ℕ) < b := h1
    simp [h1, h1']

lemma later_high (hF : F = 1 + x * (1 + x * S E h)) (htop : R top = h) (a : Fin h) :
    x * ∑ b : Fin h, wt (b < a) (val (K := K) R x F E (Xh b top)) = F^(a:ℕ) - 1 := by
  rw [← geo1 a a.2.le, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hF' : F - 1 = x * (1 + x * S E h) := by rw [hF]; ring_nf
  rw [hF']
  by_cases h1 : b < a
  · have h1' : (b:ℕ) < a := h1
    simp only [h1, h1', val, htop, wt_true]; ring
  · have h1' : ¬ (b:ℕ) < a := h1
    simp [h1, h1']

lemma sum_mulr {β : Type} [Fintype β] (P : β → Prop) (f : β → ℂ) (c : ℂ) :
    ∑ b, wt (P b) (f b * c) = (∑ b, wt (P b) (f b)) * c := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : P b <;> simp [h]

lemma val_rt (hh : 0 < h) (hF : F = 1 + x * (1 + x * S E h)) (htop : R top = h) :
    1 + x * ∑ w : St h J K, wt (rt top w) (val R x F E w) = F^(2*h) := by
  simp only [Fintype.sum_sum_type, rt]
  rw [sum_snd (fun b : Fin h => (b:ℕ)+1 < h) top (fun y => val (K := K) R x F E (.inr (.inr (.inl y)))),
      sum_snd (fun b : Fin h => ¬ (b:ℕ)+1 < h) top (fun y => val (K := K) R x F E (.inr (.inr (.inr (.inl y)))))]
  simp only [wt_false, Finset.sum_const_zero, zero_add, wt_true, add_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have key : ∀ b : Fin h, x * (wt ((b:ℕ)+1 < h) (val (K := K) R x F E (Xl b top)) + (wt (¬ (b:ℕ)+1 < h) (val (K := K) R x F E (Xh b top))
      + val (J := J) (K := K) R x F E (Yy b))) = (F-1) * (F^(b:ℕ) + F^(2*h-1-b)) := by
    intro b
    have hF' : F - 1 = x * (1 + x * S E h) := by rw [hF]; ring_nf
    rw [hF']
    by_cases h2 : (b:ℕ)+1 < h
    · simp only [h2, val, htop, not_true, wt_true, wt_false, not_le.mpr h2, if_false]
      ring
    · have h3 : (b:ℕ)+1 = h := by have := b.2; omega
      simp only [h2, val, htop, not_false_iff, wt_true, wt_false, h3, lt_self_iff_false, le_refl, if_true]
      ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun b _ => key b, ← Finset.mul_sum]
  have h2 := geo2 (F := F) 0 hh
  have : ∀ b : Fin h, F^(b:ℕ) + F^(2*h-1-b) = wt (0 < (b:ℕ)) (F^(b:ℕ) + F^(2*h-1-b))
      + wt (b = ⟨0, hh⟩ ∧ True) (F^(b:ℕ) + F^(2*h-1-b)) := by
    intro b
    by_cases h1 : (b:ℕ) = 0
    · have : b = ⟨0, hh⟩ := Fin.ext h1
      simp [this]
    · have h3 : b ≠ ⟨0, hh⟩ := by rintro rfl; simp at h1
      simp [h3, Nat.pos_of_ne_zero h1]
  rw [Finset.sum_congr rfl fun b _ => this b, Finset.sum_add_distrib, mul_add, h2, sum_one]
  simp only [wt_true]
  obtain ⟨k, hk⟩ : ∃ k, 2*h = k+1 := ⟨2*h-1, by omega⟩
  rw [hk]; simp only [Nat.add_sub_cancel, Nat.sub_zero]; ring

lemma sum_own (a : Fin h) (P : Prop) (t : J) (f : Fin h × J → ℂ) :
    ∑ y : Fin h × J, wt ((y.1 = a ∧ P) ∧ y.2 = t) (f y) = wt P (f (a, t)) := by
  rw [sum_snd (fun b => b = a ∧ P), sum_one]

lemma S_sub (r s : ℕ) (hrs : s ≤ r) :
    ∑ e : Fin h, wt ((e:ℕ) < r ∧ s ≤ e) (E e) = S E r - S E s := by
  rw [S, S, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : (e:ℕ) < s
  · simp [h1, lt_of_lt_of_le h1 hrs, not_le.mpr h1]
  · simp [h1, not_lt.mp h1]

lemma sum_eq {β : Type} [Fintype β] (P : β → Prop) (a : β) (f : β → ℂ) :
    ∑ b, wt (b = a) (f b) = f a := by
  have := sum_one True a f
  simpa using this

theorem val_rec (hF : F = 1 + x * (1 + x * S E h)) (htop : R top = h)
    (h0 : ∀ e, ¬ φ e → R (ι e) = 0) (hE : ∀ e, E e = 1 + wt (φ e) (x * (1 + x * S E (R (ι e)))))
    (hRh : ∀ j, R j ≤ h) (v : St h J K) :
    val R x F E v = 1 + x * ∑ w, wt (ch R ι top φ v w) (val R x F E w) := by
  have LL := fun a => later_low (K := K) hF htop a
  have LH := fun a => later_high (K := K) hF htop a
  have ST : ∀ a : Fin h, val (K := K) R x F E (Xh a top) = F^(a:ℕ) * (1 + x * S E h) := by
    intro a; simp only [val, htop]
  have hF' : x * (1 + x * S E h) = F - 1 := by rw [hF]; ring_nf
  have E1 : ∀ (a : Fin h) (r : ℕ), ∑ y : Fin h × Fin h, wt (y.1 = a ∧ (y.2:ℕ) < r) (val (J := J) (K := K) R x F E (.inl y))
      = S E r * F^(2*h-1-a) := by
    intro a r
    rw [sum_fst (fun e : Fin h => (e:ℕ) < r)]; simp only [val]; rw [sum_mulr]; rfl
  have E2 : ∀ (a : Fin h) (r : ℕ), ∑ y : Fin h × Fin h, wt (y.1 = a ∧ (y.2:ℕ) < r) (val (J := J) (K := K) R x F E (.inr (.inl y)))
      = S E r * F^(a:ℕ) := by
    intro a r
    rw [sum_fst (fun e : Fin h => (e:ℕ) < r)]; simp only [val]; rw [sum_mulr]; rfl
  have Ssplit : ∀ a : Fin h, F^((a:ℕ)+1) = F * F^(a:ℕ) := fun a => by ring
  rcases v with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, j⟩ | ⟨a, j⟩ | a | a
  · -- low copy, no monomer
    simp only [Fintype.sum_sum_type, ch]
    rw [sum_or (fun y : Fin h × J => (a < y.1 ∧ (y.1:ℕ)+1 < h) ∧ y.2 = top) (fun y => (y.1 = a ∧ φ e) ∧ y.2 = ι e),
      sum_own, sum_snd (fun b : Fin h => a < b ∧ (b:ℕ)+1 < h),
      sum_snd (fun b : Fin h => (a < b ∧ ¬ (b:ℕ)+1 < h) ∨ (b < a ∨ (b = a ∧ R (ι e) ≤ a+1))),
      sum_or (fun b : Fin h => a < b ∧ ¬ (b:ℕ)+1 < h), sum_or (fun b : Fin h => b < a), sum_one,
      sum_or (fun b : Fin h => a < b), sum_one]
    · simp only [wt_false, Finset.sum_const_zero, zero_add, add_zero]
      have h1 := LL a
      have h2 := LH a
      have h3 := ST a
      have h4 := hE e
      simp only [Xl, Xh, Yy] at h1 h2 h3 ⊢
      rw [h3]
      simp only [val]
      by_cases hφ : φ e
      · simp only [hφ, wt_true] at h4 ⊢
        by_cases hR : R (ι e) ≤ a+1
        · simp only [hR, wt_true, if_true, not_lt.mpr hR, wt_false]
          simp only [val] at h1 h2
          rw [h4]
          linear_combination (-1 : ℂ) * h1 - h2 - F^(a:ℕ) * hF'
        · simp only [hR, wt_false, if_false, not_le.mp hR, wt_true]
          simp only [val] at h1 h2
          rw [h4]
          linear_combination (-1 : ℂ) * h1 - h2 - F^(a:ℕ) * hF'
      · have hR := h0 e hφ
        simp only [hφ, wt_false, add_zero] at h4 ⊢
        simp only [hR, Nat.zero_le, wt_true, Nat.not_lt_zero, wt_false]
        simp only [val] at h1 h2
        rw [h4]
        linear_combination (-1 : ℂ) * h1 - h2 - F^(a:ℕ) * hF'
    all_goals intro b; simp only [Fin.lt_def, Fin.ext_iff]
    all_goals omega
  · simp only [Fintype.sum_sum_type, ch]
    rw [sum_or (fun y : Fin h × J => y.1 < a ∧ y.2 = top) (fun y => (y.1 = a ∧ φ e) ∧ y.2 = ι e),
      sum_own, sum_snd (fun b : Fin h => b < a)]
    · simp only [wt_false, Finset.sum_const_zero, zero_add, add_zero]
      have h2 := LH a
      have h4 := hE e
      simp only [Xh] at h2 ⊢
      simp only [val] at h2 ⊢
      by_cases hφ : φ e
      · simp only [hφ, wt_true] at h4 ⊢
        rw [h4]; linear_combination - h2
      · simp only [hφ, wt_false, add_zero] at h4 ⊢
        rw [h4]; linear_combination - h2
    intro b; simp only [Fin.lt_def, Fin.ext_iff]; omega
  · simp only [Fintype.sum_sum_type, ch]
    rw [sum_snd (fun b : Fin h => R j ≤ a+1 ∧ (a < b ∧ (b:ℕ)+1 < h)),
      sum_snd (fun b : Fin h => (R j ≤ a+1 ∧ (a < b ∧ ¬ (b:ℕ)+1 < h)) ∨ (b < a ∨ (b = a ∧ R j ≤ a+1))),
      sum_or (fun b : Fin h => R j ≤ a+1 ∧ (a < b ∧ ¬ (b:ℕ)+1 < h)), sum_or (fun b : Fin h => b < a), sum_one]
    · have h1 := LL a
      have h2 := LH a
      have h3 := ST a
      by_cases hR : R j ≤ a+1
      · simp only [hR, true_or, and_true, true_and, not_lt.mpr hR, and_false, wt_false, Finset.sum_const_zero, add_zero, zero_add, wt_true]
        rw [E1]
        simp only [Xl, Xh, Yy] at h1 h2 h3 ⊢
        rw [h3]
        simp only [val, hR, if_true] at h1 h2 ⊢
        linear_combination (-1 : ℂ) * h1 - h2 - F^(a:ℕ) * hF'
      · have hR' := not_le.mp hR
        have e2 : ∀ y : Fin h × Fin h, wt (y.1 = a ∧ (a:ℕ)+1 < R j) (val (J := J) (K := K) R x F E (.inr (.inl y)))
            = wt (y.1 = a ∧ (y.2:ℕ) < h) (val (J := J) (K := K) R x F E (.inr (.inl y))) := by
          intro y; simp [hR', y.2.2]
        simp only [e2]
        rw [E2, sum_fst (fun e : Fin h => (e:ℕ) < R j ∧ (R j ≤ a+1 ∨ (a:ℕ)+1 ≤ e))]
        simp only [hR, false_or, false_and, wt_false, Finset.sum_const_zero, add_zero, zero_add, and_false]
        simp only [Xh] at h2
        have h5 : ∑ c : Fin h, wt ((c:ℕ) < R j ∧ (a:ℕ)+1 ≤ c) (val (J := J) (K := K) R x F E (.inl (a, c)))
            = (S E (R j) - S E (a+1)) * F^(2*h-1-a) := by
          rw [← S_sub _ _ hR'.le, ← sum_mulr]; rfl
        rw [h5]
        simp only [val, hR, if_false] at h2 ⊢
        linear_combination - h2
    all_goals intro b; simp only [Fin.lt_def, Fin.ext_iff]
    all_goals omega
  · simp only [Fintype.sum_sum_type, ch]
    rw [E2, sum_snd (fun b : Fin h => b < a)]
    simp only [wt_false, Finset.sum_const_zero, zero_add, add_zero]
    have h2 := LH a
    simp only [Xh] at h2
    simp only [val] at h2 ⊢
    linear_combination - h2
  · simp only [Fintype.sum_sum_type, ch]
    rw [E1, sum_snd (fun b : Fin h => a < b ∧ (b:ℕ)+1 < h),
      sum_snd (fun b : Fin h => (a < b ∧ ¬ (b:ℕ)+1 < h) ∨ (b < a ∨ b = a)),
      sum_or (fun b : Fin h => a < b ∧ ¬ (b:ℕ)+1 < h), sum_or (fun b : Fin h => b < a), sum_eq (fun _ => True)]
    · simp only [wt_false, Finset.sum_const_zero, zero_add, add_zero]
      have h1 := LL a
      have h2 := LH a
      have h3 := ST a
      simp only [Xl, Xh, Yy] at h1 h2 h3 ⊢
      rw [h3]
      simp only [val] at h1 h2 ⊢
      linear_combination (-1 : ℂ) * h1 - h2 - F^(a:ℕ) * hF'
    all_goals intro b; simp only [Fin.lt_def, Fin.ext_iff]
    all_goals omega
  · simp only [Fintype.sum_sum_type, ch, wt_false, Finset.sum_const_zero, add_zero, mul_zero, val]
end
end Tri
end CTLN
