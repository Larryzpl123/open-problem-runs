import Ctln.Red2
open scoped Matrix
open Finset

namespace CTLN
namespace Tri

variable {A : Type} [Fintype A] [DecidableEq A]

/-- `p` copies of the root, then the other vertices; every row sum is `p` -/
def rowN (p : ℕ) (ch : A → A → Prop) (rt : A → Prop) [DecidableRel ch] [DecidablePred rt] :
    Matrix (Fin p ⊕ A) (Fin p ⊕ A) ℝ
  | .inl _, .inl _ => 0
  | .inl _, .inr b => if rt b then 1 else 0
  | .inr a, .inl j => if (j : ℕ) < p - #{b | ch a b} then 1 else 0
  | .inr a, .inr b => if ch a b then 1 else 0

variable (p : ℕ) (ch : A → A → Prop) (rt : A → Prop) [DecidableRel ch] [DecidablePred rt]

lemma rowN_01 (i j) : rowN p ch rt i j = 0 ∨ rowN p ch rt i j = 1 := by
  rcases i with i | i <;> rcases j with j | j <;> simp only [rowN] <;> (try split_ifs) <;> simp

lemma rowN_diag (rk : A → ℕ) (hch : ∀ a b, ch a b → rk b < rk a) (i) : rowN p ch rt i i = 0 := by
  rcases i with i | i <;> simp only [rowN]
  rw [if_neg]; intro h; exact lt_irrefl _ (hch _ _ h)

lemma card_lt_fin (p d : ℕ) (h : d ≤ p) : #{j : Fin p | (j : ℕ) < d} = d := by
  have := Fin.card_filter_val_lt (n := p) (m := d)
  simpa [h] using this

lemma rowN_sum (hdeg : ∀ a, #{b | ch a b} ≤ p) (hrt : #{b | rt b} = p) (i) :
    ∑ j, rowN p ch rt i j = p := by
  rcases i with i | a
  · simp [Fintype.sum_sum_type, rowN, hrt]
  · simp only [Fintype.sum_sum_type, rowN, Finset.sum_boole]
    rw [card_lt_fin p _ (Nat.sub_le _ _)]
    rw [Nat.cast_sub (hdeg a)]; ring

theorem rowN_noBad (hp : 0 < p) (rk : A → ℕ) (hch : ∀ a b, ch a b → rk b < rk a)
    (hdeg : ∀ a, #{b | ch a b} ≤ p) (hrt : #{b | rt b} = p) (c : ℝ) (hc : 0 < c)
    (h : ∀ l : ℂ, l.re ≤ -1/c → ∃ f : A → ℂ,
      (∀ a, f a = 1 + l⁻¹ * ∑ b, if ch a b then f b else 0) ∧
      1 + l⁻¹ * ∑ b, (if rt b then f b else 0) ≠ 0) :
    NoBad (rowN p ch rt) c := by
  intro l u μ hl hu hN
  obtain ⟨f, hf, hF⟩ := h l hl
  have hl0 : l ≠ 0 := by
    rintro rfl
    have : (0:ℝ) < 1/c := by positivity
    simp only [Complex.zero_re, neg_div] at hl; linarith
  have hroot : ∀ i : Fin p, ∑ b, (if rt b then u (.inr b) else 0) = l * u (.inl i) + μ := by
    intro i
    rw [← hN (.inl i)]; simp only [Fintype.sum_sum_type, rowN]
    simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  set z := u (.inl ⟨0, hp⟩) with hz
  have hz' : ∀ i : Fin p, u (.inl i) = z := by
    intro i
    have := (hroot i).symm.trans (hroot ⟨0, hp⟩)
    exact mul_left_cancel₀ hl0 (add_right_cancel this)
  have hv : ∀ a, ∑ b, (if ch a b then u (.inr b) else 0) + ((p:ℂ) - #{b | ch a b}) * z = l * u (.inr a) + μ := by
    intro a
    rw [← hN (.inr a)]
    simp only [Fintype.sum_sum_type, rowN, hz', ← Finset.sum_mul]
    have : ∑ i : Fin p, (((if (i:ℕ) < p - #{b | ch a b} then (1:ℝ) else 0) : ℝ) : ℂ) = (p:ℂ) - #{b | ch a b} := by
      rw [← Complex.ofReal_sum, Finset.sum_boole, card_lt_fin p _ (Nat.sub_le _ _), Nat.cast_sub (hdeg a)]
      push_cast; ring
    rw [this, add_comm]; congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  set κ : ℂ := p * z - l * z - μ with hκ
  have split : ∀ (P : A → Prop) [DecidablePred P], ∑ b, (if P b then u (.inr b) else 0)
      = ∑ b, (if P b then u (.inr b) - z else 0) + #{b | P b} * z := by
    intro P _
    have : (#{b | P b} : ℂ) * z = ∑ b, if P b then z else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have hy : ∀ n a, rk a < n → u (.inr a) - z = κ * l⁻¹ * f a := by
    intro n
    induction n with
    | zero => intro a h; omega
    | succ n ih =>
      intro a ha
      have h1 := hv a
      rw [split (ch a)] at h1
      have h2 : ∑ b, (if ch a b then u (.inr b) - z else 0) = κ * l⁻¹ * ∑ b, if ch a b then f b else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs with hb
        · exact ih b (by have := hch _ _ hb; omega)
        · simp
      rw [h2] at h1
      rw [hf a]
      have h3 : l * (u (.inr a) - z) = κ * l⁻¹ * (∑ b, if ch a b then f b else 0) + κ := by
        rw [hκ] at *; linear_combination -h1
      apply mul_left_cancel₀ hl0
      rw [h3]; field_simp; ring
  have h4 := hroot ⟨0, hp⟩
  rw [split rt, hrt] at h4
  have h5 : ∑ b, (if rt b then u (.inr b) - z else 0) = κ * l⁻¹ * ∑ b, if rt b then f b else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · exact hy _ b (Nat.lt_succ_self _)
    · simp
  rw [h5] at h4
  have h6 : κ * (1 + l⁻¹ * ∑ b, if rt b then f b else 0) = 0 := by
    rw [hκ] at *; linear_combination h4
  have h7 : κ = 0 := (mul_eq_zero.mp h6).resolve_right hF
  have h8 : ∀ i, u i = z := by
    rintro (i | a)
    · exact hz' i
    · have := hy _ a (Nat.lt_succ_self _)
      rw [h7] at this; simpa [sub_eq_zero] using this
  have h9 : z ≠ 0 := by
    intro h0; apply hu; funext i; rw [h8 i, h0]; rfl
  simp only [h8, Finset.sum_const, nsmul_eq_mul]
  refine mul_ne_zero ?_ h9
  have : 0 < Fintype.card (Fin p ⊕ A) := by simp; omega
  exact_mod_cast this.ne'

end Tri
end CTLN
