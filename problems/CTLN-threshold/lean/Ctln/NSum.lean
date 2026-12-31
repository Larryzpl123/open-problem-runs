import Mathlib
/-! Sums over dyadic blocks of `ZMod M`, `M = 2^(k+1)`. -/
namespace CTLN.NSum
open Finset

variable {R : Type*} [CommRing R]

lemma sum_val {M : ℕ} [NeZero M] (f : ℕ → R) : ∑ y : ZMod M, f y.val = ∑ n ∈ range M, f n := by
  refine Finset.sum_bij' (fun y _ => y.val) (fun n _ => (n : ZMod M)) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact mem_range.2 y.val_lt
  · intro n _; exact mem_univ _
  · intro y _; exact ZMod.natCast_zmod_val y
  · intro n hn; exact ZMod.val_cast_of_lt (mem_range.1 hn)
  · intro y _; rfl

lemma sum_ite_card {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] (c : R) :
    ∑ i ∈ s, (if P i then c else 0) = (#(s.filter P) : R) * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- a block has `d` elements -/
lemma block_card {M d j : ℕ} (hd : 0 < d) (h : j * d + d ≤ M) : #((range M).filter fun n => n / d = j) = d := by
  have : ((range M).filter fun n => n / d = j) = Ico (j*d) (j*d+d) := by
    ext n
    simp only [mem_filter, mem_range, mem_Ico, Nat.div_eq_iff hd]
    constructor
    · rintro ⟨_, h1, h2⟩; constructor <;> omega
    · rintro ⟨h1, h2⟩; refine ⟨by omega, by omega, by omega⟩
  rw [this, Nat.card_Ico]; omega

lemma hub_card {ℓ H : ℕ} (hℓ : 0 < ℓ) : #((range (ℓ*H)).filter fun n => ℓ ∣ n) = H := by
  have : ((range (ℓ*H)).filter fun n => ℓ ∣ n) = (range H).image (fun i => ℓ * i) := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h1, i, rfl⟩; exact ⟨i, lt_of_mul_lt_mul_left h1 (Nat.zero_le _), rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨Nat.mul_lt_mul_of_pos_left hi hℓ, dvd_mul_right _ _⟩
  rw [this, card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hℓ h), card_range]

/-- a block has exactly one sibling -/
lemma sib_sum {n a : ℕ} (ha : a < n) (hn : 2 ∣ n) (c : R) :
    ∑ j : Fin n, (if ((j:ℕ) ≠ a ∧ (j:ℕ)/2 = a/2) then c else 0) = c := by
  obtain ⟨b, hb, hb2⟩ : ∃ b : Fin n, ((b:ℕ) ≠ a ∧ (b:ℕ)/2 = a/2) ∧ ∀ j : Fin n, ((j:ℕ) ≠ a ∧ (j:ℕ)/2 = a/2) → j = b := by
    rcases Nat.even_or_odd' a with ⟨t, h | h⟩
    · exact ⟨⟨a+1, by omega⟩, ⟨by simp, by simp only; omega⟩, fun j hj => Fin.ext (by simp only; omega)⟩
    · exact ⟨⟨a-1, by omega⟩, ⟨by simp only; omega, by simp only; omega⟩, fun j hj => Fin.ext (by simp only; omega)⟩
  rw [sum_eq_single b (fun j _ hj => if_neg fun h => hj (hb2 j h)) (by simp), if_pos hb]

variable {k : ℕ}

/-- the sum of `g` over the block of size `2^i` that contains `x` -/
def T (g : ZMod (2^(k+1)) → R) (x : ZMod (2^(k+1))) (i : ℕ) : R :=
  ∑ y : ZMod (2^(k+1)), if y.val / 2^i = x.val / 2^i then g y else 0

lemma sib_level (g : ZMod (2^(k+1)) → R) (x : ZMod (2^(k+1))) (i : Fin k) :
    ∑ j : Fin (2^(k-i)), (if ((j:ℕ) ≠ x.val/2^((i:ℕ)+1) ∧ (j:ℕ)/2 = x.val/2^((i:ℕ)+1)/2) then
      (∑ y : ZMod (2^(k+1)), if y.val/2^((i:ℕ)+1) = j then g y else 0) else 0) = T g x (i+2) - T g x (i+1) := by
  have e1 : ∀ j : Fin (2^(k-i)), (if ((j:ℕ) ≠ x.val/2^((i:ℕ)+1) ∧ (j:ℕ)/2 = x.val/2^((i:ℕ)+1)/2) then
      (∑ y : ZMod (2^(k+1)), if y.val/2^((i:ℕ)+1) = j then g y else 0) else 0)
      = ∑ y : ZMod (2^(k+1)), if y.val/2^((i:ℕ)+1) = j then
          (if (y.val/2^((i:ℕ)+1) ≠ x.val/2^((i:ℕ)+1) ∧ y.val/2^((i:ℕ)+1)/2 = x.val/2^((i:ℕ)+1)/2) then g y else 0) else 0 := by
    intro j
    split_ifs with h
    · refine sum_congr rfl fun y _ => ?_
      split_ifs with h1 h2
      · rfl
      · rw [h1] at h2; exact absurd h h2
      · rfl
    · symm; refine sum_eq_zero fun y _ => ?_
      split_ifs with h1 h2
      · rw [h1] at h2; exact absurd h2 h
      · rfl
      · rfl
  rw [sum_congr rfl fun j _ => e1 j, sum_comm, T, T, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  have hlt : y.val/2^((i:ℕ)+1) < 2^(k-i) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have : k - (i:ℕ) + (i+1) = k+1 := by have := i.2; omega
    rw [this]; exact y.val_lt
  rw [sum_eq_single (⟨_, hlt⟩ : Fin (2^(k-i))) (fun j _ hj => if_neg fun h => hj (Fin.ext h.symm)) (by simp), if_pos rfl]
  have p2 : ∀ n : ℕ, n / 2^((i:ℕ)+2) = n/2^((i:ℕ)+1)/2 := fun n => by rw [Nat.div_div_eq_div_mul]; congr 1
  rw [p2, p2]
  by_cases h1 : y.val/2^((i:ℕ)+1) = x.val/2^((i:ℕ)+1)
  · simp [h1]
  · by_cases h2 : y.val/2^((i:ℕ)+1)/2 = x.val/2^((i:ℕ)+1)/2 <;> simp [h1, h2]

/-- all siblings together: everything outside the block of size 2 -/
lemma sib_all (g : ZMod (2^(k+1)) → R) (x : ZMod (2^(k+1))) :
    ∑ i : Fin k, ∑ j : Fin (2^(k-i)), (if ((j:ℕ) ≠ x.val/2^((i:ℕ)+1) ∧ (j:ℕ)/2 = x.val/2^((i:ℕ)+1)/2) then
      (∑ y : ZMod (2^(k+1)), if y.val/2^((i:ℕ)+1) = j then g y else 0) else 0) = (∑ y, g y) - T g x 1 := by
  rw [sum_congr rfl fun i _ => sib_level g x i, Fin.sum_univ_eq_sum_range (fun i => T g x (i+2) - T g x (i+1)) k,
    sum_range_sub (fun i => T g x (i+1))]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [Nat.div_eq_of_lt y.val_lt, Nat.div_eq_of_lt x.val_lt, if_pos rfl]

lemma val_succ_mod (x : ZMod (2^(k+1))) : (x+1).val % 2 = (x.val+1) % 2 := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.add_mod]
  have : (1 : ZMod (2^(k+1))).val = 1 := by
    have h : 1 < 2^(k+1) := Nat.one_lt_two_pow (by omega)
    haveI : Fact (1 < 2^(k+1)) := ⟨h⟩
    exact ZMod.val_one _
  rw [this, ← Nat.add_mod]

lemma val_one' : (1 : ZMod (2^(k+1))).val = 1 := by
  have h : 1 < 2^(k+1) := Nat.one_lt_two_pow (by omega)
  haveI : Fact (1 < 2^(k+1)) := ⟨h⟩
  exact ZMod.val_one _

/-- the block of size 2 -/
lemma T_one (g : ZMod (2^(k+1)) → R) (x : ZMod (2^(k+1))) :
    T g x 1 = g x + if x.val % 2 = 0 then g (x+1) else g (x-1) := by
  have hE : 2 ∣ 2^(k+1) := dvd_pow_self 2 (by omega)
  have hx := x.val_lt
  have key : ∀ a : ZMod (2^(k+1)), a ≠ x → a.val/2 = x.val/2 → T g x 1 = g x + g a := by
    intro a ha h
    have hv : a.val ≠ x.val := fun h => ha (ZMod.val_injective _ h)
    have : ∀ y : ZMod (2^(k+1)), (if y.val/2^1 = x.val/2^1 then g y else 0) = (if y = x then g y else 0) + (if y = a then g y else 0) := by
      intro y
      rw [pow_one]
      by_cases h1 : y = x
      · subst h1; simp [Ne.symm ha]
      · by_cases h2 : y = a
        · subst h2; simp [h, h1]
        · have h3 : y.val ≠ x.val := fun h => h1 (ZMod.val_injective _ h)
          have h4 : y.val ≠ a.val := fun h => h2 (ZMod.val_injective _ h)
          have : ¬ y.val/2 = x.val/2 := by omega
          simp [h1, h2, this]
    rw [T, sum_congr rfl fun y _ => this y, sum_add_distrib]; simp
  split_ifs with h
  · have hv : (x+1).val = x.val + 1 := by
      rw [ZMod.val_add, val_one', Nat.mod_eq_of_lt]; omega
    exact key _ (fun h => by rw [h] at hv; omega) (by rw [hv]; omega)
  · have hv : (x-1).val = x.val - 1 := by
      rw [ZMod.val_sub (by rw [val_one']; omega), val_one']
    exact key _ (fun h => by rw [h] at hv; omega) (by rw [hv]; omega)

/-- both trees -/
lemma two_trees (g : ZMod (2^(k+1)) → R) (x : ZMod (2^(k+1))) :
    T g x 1 + T (fun y => g (y-1)) (x+1) 1 = 2 * g x + g (x+1) + g (x-1) := by
  rw [T_one, T_one, val_succ_mod]
  have e : x + 1 + 1 - 1 = x + 1 := by ring
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h
  · rw [if_pos h, if_neg (by omega), add_sub_cancel_right]; ring
  · rw [if_neg (by omega), if_pos (by omega), add_sub_cancel_right, e]; ring

end CTLN.NSum
