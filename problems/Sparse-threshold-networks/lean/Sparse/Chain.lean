import Sparse.Local

/-!
# Nested random sets of hidden neurons
-/

open Finset BigOperators Real

namespace Sparse

set_option linter.deprecated false

variable {n : ℕ}

lemma nsq_mono (w : Fin n → ℝ) {B C : Finset (Fin n)} (h : B ⊆ C) : nsq w B ≤ nsq w C :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

/-- Deterministic form. `Q 0 ⊇ Q 1 ⊇ … ⊇ Q (K+1) = ∅` are the hidden sets. -/
theorem local_bound (S : Finset (V n)) (w : Fin n → ℝ) (θ : ℝ) (A : Finset (Fin n)) (v : Fin n)
    (hv : v ∉ A) (hS : ∀ x ∈ S, x v = true ↔ θ < fld w A x)
    (Q : ℕ → Finset (Fin n)) (hQ : ∀ k, Q (k+1) ⊆ Q k) (K : ℕ) (hK : Q (K+1) = ∅)
    (k : ℕ) (hk : k < K) (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) :
    S.card * (0.08 - 1.2 * (nsq w (A ∩ Q (k+1)) / nsq w (A ∩ Q k)))
      - 0.58 * bdef S (A \ Q k) (A ∩ (Q k \ Q (k+1)))
      - 6.6 * ∑ j ∈ Ico (k+1) (K+1), (bdef S (A \ Q j) (A ∩ (Q j \ Q (j+1)))
          + S.card * (log 2 + t j ^ 2 * (nsq w (A ∩ Q j) / nsq w (A ∩ Q k)) / 2)) / t j
      ≤ loss S (A \ Q (k+1)) v := by
  classical
  have dis : ∀ j, Disjoint (A \ Q j) (A ∩ (Q j \ Q (j+1))) := fun j => by
    rw [disjoint_left]; intro i h1 h2
    exact (mem_sdiff.1 h1).2 (mem_sdiff.1 (mem_inter.1 h2).2).1
  have uni : ∀ j, (A \ Q j) ∪ (A ∩ (Q j \ Q (j+1))) = A \ Q (j+1) := fun j => by
    ext i; simp only [mem_union, mem_sdiff, mem_inter]
    have := @hQ j i; tauto
  have bn : ∀ j, 0 ≤ bdef S (A \ Q j) (A ∩ (Q j \ Q (j+1))) := fun j => bdef_nonneg S (dis j)
  have l2 : 0 ≤ log 2 := log_nonneg one_le_two
  have N0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  have rn : ∀ j, 0 ≤ nsq w (A ∩ Q j) / nsq w (A ∩ Q k) := fun j => div_nonneg (nsq_nonneg _ _) (nsq_nonneg _ _)
  set Y := ∑ j ∈ Ico (k+1) (K+1), (bdef S (A \ Q j) (A ∩ (Q j \ Q (j+1)))
          + S.card * (log 2 + t j ^ 2 * (nsq w (A ∩ Q j) / nsq w (A ∩ Q k)) / 2)) / t j with hY
  have Y0 : 0 ≤ Y := sum_nonneg fun j _ => by
    have := bn j; have := rn j; have := ht j; positivity
  set R := A \ Q (k+1) with hR
  have hvR : v ∉ R := fun h => hv (mem_sdiff.1 h).1
  have split : ∀ x : V n, fld w A x = fld w R x + fld w (A ∩ Q (k+1)) x := by
    intro x; unfold fld; rw [hR, ← sum_union]
    · congr 1; ext i; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    · rw [disjoint_left]; intro i h1 h2
      exact (mem_sdiff.1 h1).2 (mem_inter.1 h2).2
  set q : V n → Bool := fun x => decide (θ < fld w R x) with hq
  have qc : ∀ x y : V n, (∀ i ∈ R, x i = y i) → q x = q y := fun x y h => by
    simp only [hq, fld_congr w h]
  rcases eq_or_lt_of_le (nsq_nonneg w (A ∩ Q k)) with h0 | hpos
  · -- no hidden weight at all
    have wz : ∀ i ∈ A ∩ Q (k+1), w i = 0 := by
      intro i hi
      have hi' : i ∈ A ∩ Q k := by
        rw [mem_inter] at hi ⊢; exact ⟨hi.1, hQ k hi.2⟩
      have := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h0.symm i hi'
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have fz : ∀ x : V n, fld w (A ∩ Q (k+1)) x = 0 := fun x =>
      sum_eq_zero fun i hi => by rw [wz i hi, zero_mul]
    have p := predict S hvR (fun _ => True) q (fun _ _ _ => Iff.rfl) qc
    have e : ∑ x ∈ S, (if True ∧ x v ≠ q x then (1:ℝ) else 0) = 0 := by
      refine sum_eq_zero fun x hx => if_neg ?_
      rintro ⟨-, h⟩; apply h
      have := hS x hx; rw [split, fz, add_zero] at this
      simp only [hq]; cases hxv : x v
      · rw [hxv] at this; simp at this; simp [this]
      · rw [hxv] at this; simp at this; simp [this]
    rw [e] at p; simp only [if_true, sum_const, nsmul_eq_mul, mul_one, mul_zero, sub_zero] at p
    have r0 := rn (k+1)
    have := bn k
    nlinarith [mul_nonneg N0 r0]
  · set s2 := nsq w (A ∩ Q k) with hs2
    set σ := √s2 with hσ
    have σp : 0 < σ := sqrt_pos.2 hpos
    have σs : σ ^ 2 = s2 := sq_sqrt hpos.le
    have nb : nsq w (A ∩ Q k) = nsq w (A ∩ Q (k+1)) + nsq w (A ∩ (Q k \ Q (k+1))) := by
      unfold nsq; rw [← sum_union]
      · congr 1; ext i; simp only [mem_union, mem_sdiff, mem_inter]
        have := @hQ k i; tauto
      · rw [disjoint_left]; intro i h1 h2
        exact (mem_sdiff.1 (mem_inter.1 h2).2).2 (mem_inter.1 h1).2
    by_cases hr : nsq w (A ∩ Q (k+1)) ≤ s2 / 2
    swap
    · have : 1 / 2 < nsq w (A ∩ Q (k+1)) / s2 := by
        rw [lt_div_iff₀ hpos]; push Not at hr; linarith
      have l := loss_nonneg S R v
      have := bn k
      nlinarith
    -- the hidden field
    have hid : ∑ x ∈ S, |fld w (A ∩ Q (k+1)) x| ≤ σ * Y := by
      have tel : ∀ m j, j + m = K + 1 → ∀ x : V n,
          |fld w (A ∩ Q j) x| ≤ ∑ i ∈ Ico j (K+1), |fld w (A ∩ (Q i \ Q (i+1))) x| := by
        intro m; induction m with
        | zero =>
          intro j hj x; have : j = K + 1 := by omega
          subst this; simp [hK, fld]
        | succ m ih =>
          intro j hj x
          rw [sum_eq_sum_Ico_succ_bot (by omega : j < K + 1)]
          have e : fld w (A ∩ Q j) x = fld w (A ∩ (Q j \ Q (j+1))) x + fld w (A ∩ Q (j+1)) x := by
            unfold fld; rw [← sum_union]
            · congr 1; ext i; simp only [mem_union, mem_sdiff, mem_inter]
              have := @hQ j i; tauto
            · rw [disjoint_left]; intro i h1 h2
              exact (mem_sdiff.1 (mem_inter.1 h1).2).2 (mem_inter.1 h2).2
          rw [e]; exact (abs_add_le _ _).trans (add_le_add le_rfl (ih (j+1) (by omega) x))
      calc ∑ x ∈ S, |fld w (A ∩ Q (k+1)) x|
          ≤ ∑ x ∈ S, ∑ i ∈ Ico (k+1) (K+1), |fld w (A ∩ (Q i \ Q (i+1))) x| :=
            sum_le_sum fun x _ => tel (K - k) (k+1) (by omega) x
        _ = ∑ i ∈ Ico (k+1) (K+1), ∑ x ∈ S, |fld w (A ∩ (Q i \ Q (i+1))) x| := sum_comm
        _ ≤ ∑ i ∈ Ico (k+1) (K+1), σ * ((bdef S (A \ Q i) (A ∩ (Q i \ Q (i+1)))
              + S.card * (log 2 + t i ^ 2 * (nsq w (A ∩ Q i) / s2) / 2)) / t i) := by
            refine sum_le_sum fun i _ => ?_
            have h := hidden_small S w (dis i) (t i / σ)
            have tp := ht i
            have m1 : nsq w (A ∩ (Q i \ Q (i+1))) ≤ nsq w (A ∩ Q i) :=
              nsq_mono w (inter_subset_inter_left sdiff_subset)
            have m2 : (t i / σ) ^ 2 * nsq w (A ∩ (Q i \ Q (i+1))) / 2
                ≤ t i ^ 2 * (nsq w (A ∩ Q i) / s2) / 2 := by
              rw [div_pow, σs]
              have : t i ^ 2 / s2 * nsq w (A ∩ (Q i \ Q (i+1))) ≤ t i ^ 2 / s2 * nsq w (A ∩ Q i) := by
                gcongr
              calc _ ≤ t i ^ 2 / s2 * nsq w (A ∩ Q i) / 2 := by linarith
                _ = _ := by ring
            have h' : t i / σ * ∑ x ∈ S, |fld w (A ∩ (Q i \ Q (i+1))) x|
                ≤ bdef S (A \ Q i) (A ∩ (Q i \ Q (i+1)))
                  + S.card * (log 2 + t i ^ 2 * (nsq w (A ∩ Q i) / s2) / 2) := by
              refine h.trans ?_; gcongr
            rw [← mul_div_assoc, le_div_iff₀ tp]
            have := mul_le_mul_of_nonneg_left h' σp.le
            calc _ = σ * (t i / σ * ∑ x ∈ S, |fld w (A ∩ (Q i \ Q (i+1))) x|) := by field_simp
              _ ≤ _ := this
        _ = σ * Y := by rw [← mul_sum]
    set B := A ∩ (Q k \ Q (k+1)) with hB
    have Bp : s2 / 2 ≤ nsq w B := by linarith
    have kl := known_large S w (dis k) (by linarith : 0 < nsq w B) θ
    rw [uni k] at kl
    have p := predict S hvR (fun x => nsq w B / 4 ≤ (fld w R x - θ) ^ 2) q
      (fun x y h => by rw [fld_congr w h]) qc
    have err : ∑ x ∈ S, (if nsq w B / 4 ≤ (fld w R x - θ) ^ 2 ∧ x v ≠ q x then (1:ℝ) else 0) ≤ 3 * Y := by
      have pt : ∀ x ∈ S, (if nsq w B / 4 ≤ (fld w R x - θ) ^ 2 ∧ x v ≠ q x then (1:ℝ) else 0)
          ≤ 3 / σ * |fld w (A ∩ Q (k+1)) x| := by
        intro x hx
        split_ifs with h
        · have h1 : |fld w R x - θ| ≤ |fld w (A ∩ Q (k+1)) x| := by
            have a := hS x hx; rw [split] at a
            have b := h.2
            simp only [hq] at b
            cases hxv : x v
            · rw [hxv] at a b; simp at a b
              rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]; linarith
            · rw [hxv] at a b; simp at a b
              rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith
          have h2 : σ / 3 ≤ |fld w R x - θ| := by
            apply le_of_sq_le_sq _ (abs_nonneg _) |> fun f => f
            rw [sq_abs, div_pow, σs]; linarith [h.1]
          rw [div_mul_eq_mul_div, le_div_iff₀ σp]; linarith
        · positivity
      calc _ ≤ ∑ x ∈ S, 3 / σ * |fld w (A ∩ Q (k+1)) x| := sum_le_sum pt
        _ = 3 / σ * ∑ x ∈ S, |fld w (A ∩ Q (k+1)) x| := by rw [mul_sum]
        _ ≤ 3 / σ * (σ * Y) := by gcongr
        _ = 3 * Y := by field_simp
    have r0 := rn (k+1)
    nlinarith [mul_nonneg N0 r0]

/-- The block deficits of `v` add up to its deficit. -/
lemma sum_bdef (S : Finset (V n)) (A : Finset (Fin n)) (Q : ℕ → Finset (Fin n))
    (hQ : ∀ k, Q (k+1) ⊆ Q k) (h0 : Q 0 = univ) (K : ℕ) (hK : Q (K+1) = ∅) :
    ∑ j ∈ range (K+1), bdef S (A \ Q j) (A ∩ (Q j \ Q (j+1))) = deficit S A := by
  classical
  have uni : ∀ j, (A \ Q j) ∪ (A ∩ (Q j \ Q (j+1))) = A \ Q (j+1) := fun j => by
    ext i; simp only [mem_union, mem_sdiff, mem_inter]
    have := @hQ j i; tauto
  have crd : ∀ j, ((A ∩ (Q j \ Q (j+1))).card : ℝ) = (A \ Q (j+1)).card - (A \ Q j).card := by
    intro j
    have := card_union_of_disjoint (s := A \ Q j) (t := A ∩ (Q j \ Q (j+1))) (by
      rw [disjoint_left]; intro i h1 h2
      exact (mem_sdiff.1 h1).2 (mem_sdiff.1 (mem_inter.1 h2).2).1)
    rw [uni] at this; rw [this]; push_cast; ring
  have key : ∀ m, ∑ j ∈ range m, bdef S (A \ Q j) (A ∩ (Q j \ Q (j+1))) = deficit S (A \ Q m) := by
    intro m; induction m with
    | zero => have e : A \ (univ : Finset (Fin n)) = ∅ := by ext i; simp
              rw [h0, e]; simp [deficit, G_empty]
    | succ m ih =>
      rw [sum_range_succ, ih]; unfold bdef deficit; rw [uni, crd]; ring
  rw [key, hK, sdiff_empty]

end Sparse
