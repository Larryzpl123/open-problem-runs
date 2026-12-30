import Mathlib

/-!
# A second-moment bound for orientations of the cube

`V n = Fin n → Bool`. An orientation of the cube is given by signs `h i x = ±1` with
`h i (flip i x) = - h i x`; `h i x = 1` means that `x` is the upper end of its edge in direction `i`.
-/

open Finset BigOperators

namespace LocalMax

abbrev V (n : ℕ) := Fin n → Bool

/-- Change coordinate `i`. -/
def flip {n : ℕ} (i : Fin n) (x : V n) : V n := Function.update x i (!x i)

@[simp] lemma flip_flip {n : ℕ} (i : Fin n) (x : V n) : flip i (flip i x) = x := by
  funext j; by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

lemma flip_ne {n : ℕ} (i : Fin n) (x : V n) : flip i x ≠ x := by
  intro h; have := congrFun h i; simp [flip] at this

def flipEquiv {n : ℕ} (i : Fin n) : V n ≃ V n := ⟨flip i, flip i, flip_flip i, flip_flip i⟩

lemma sum_flip {n : ℕ} (i : Fin n) (F : V n → ℝ) : ∑ x, F (flip i x) = ∑ x, F x :=
  (flipEquiv i).sum_comp F

/-- Unnormalised total influence of `h`: the number of ordered pairs `(x, j)` with
`h x ≠ h (flip j x)`. Dividing by `2^n` gives the average sensitivity. -/
noncomputable def sens {n : ℕ} (h : V n → ℝ) : ℝ :=
  ∑ j, ∑ x, if h x ≠ h (flip j x) then (1:ℝ) else 0

/-- **Main inequality.** `∑ₓ (∑ᵢ hᵢ(x))² ≤ ∑ᵢ sens hᵢ`. -/
theorem second_moment {n : ℕ} (h : Fin n → V n → ℝ)
    (h1 : ∀ i x, h i x = 1 ∨ h i x = -1) (hodd : ∀ i x, h i (flip i x) = - h i x) :
    ∑ x, (∑ i, h i x) ^ 2 ≤ ∑ i, sens (h i) := by
  have key : ∀ i k, ∑ x, h i x * h k x ≤ ∑ x, if h k x ≠ h k (flip i x) then (1:ℝ) else 0 := by
    intro i k
    have e : ∑ x, h i x * h k x = ∑ x, - (h i x * h k (flip i x)) := by
      rw [← sum_flip i]; refine sum_congr rfl fun x _ => ?_
      rw [hodd]; ring
    have e2 : ∑ x, h i x * h k x = ∑ x, (h i x * (h k x - h k (flip i x))) / 2 := by
      have : 2 * ∑ x, h i x * h k x = ∑ x, (h i x * (h k x - h k (flip i x))) := by
        rw [two_mul]; nth_rewrite 2 [e]; rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
      rw [← sum_div]; linarith
    rw [e2]; refine sum_le_sum fun x _ => ?_
    rcases h1 i x with a | a <;> rcases h1 k x with b | b <;>
      rcases h1 k (flip i x) with c | c <;> rw [a, b, c] <;> norm_num
  calc ∑ x, (∑ i, h i x) ^ 2 = ∑ x, ∑ i, ∑ k, h i x * h k x := by
        refine sum_congr rfl fun x _ => ?_
        rw [sq, sum_mul_sum]
    _ = ∑ k, ∑ i, ∑ x, h i x * h k x := by
        rw [sum_comm]; rw [sum_comm (s := univ) (t := univ) (f := fun k i => ∑ x, h i x * h k x)]
        exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ k, sens (h k) := sum_le_sum fun k _ => sum_le_sum fun i _ => key i k

/-- `x` is a strict local maximum of `f` on the cube. -/
def IsMaxAt {n : ℕ} (f : V n → ℝ) (x : V n) : Prop := ∀ i, f (flip i x) < f x
/-- `x` is a strict local minimum of `f` on the cube. -/
def IsMinAt {n : ℕ} (f : V n → ℝ) (x : V n) : Prop := ∀ i, f x < f (flip i x)

open Classical in
/-- Points where all `hᵢ` agree: `n² · #{x : |∑ hᵢ(x)| = n} ≤ ∑ᵢ sens hᵢ`. -/
theorem card_extreme {n : ℕ} (h : Fin n → V n → ℝ)
    (h1 : ∀ i x, h i x = 1 ∨ h i x = -1) (hodd : ∀ i x, h i (flip i x) = - h i x) :
    (n:ℝ) ^ 2 * (univ.filter fun x : V n => (∀ i, h i x = 1) ∨ (∀ i, h i x = -1)).card
      ≤ ∑ i, sens (h i) := by
  refine le_trans ?_ (second_moment h h1 hodd)
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun x hx => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => sq_nonneg _)
  rcases (mem_filter.1 hx).2 with a | a <;> simp [a]

end LocalMax
