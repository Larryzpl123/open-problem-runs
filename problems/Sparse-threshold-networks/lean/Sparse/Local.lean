import Sparse.Entropy

/-!
# One threshold neuron

If the state of `v` is a threshold function of the inputs in `A`, and all inputs except those in `P'` are
known, then `v` is predictable (`loss` is bounded below), up to information deficits of blocks of inputs.
-/

open Finset BigOperators Real

namespace Sparse

set_option linter.deprecated false

variable {n : ℕ}

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]

/-- Part of the field that comes from the inputs in `B`. -/
noncomputable def fld (w : Fin n → ℝ) (B : Finset (Fin n)) (x : V n) : ℝ := ∑ i ∈ B, w i * sg (x i)

noncomputable def nsq (w : Fin n → ℝ) (B : Finset (Fin n)) : ℝ := ∑ i ∈ B, w i ^ 2

lemma nsq_nonneg (w : Fin n → ℝ) (B : Finset (Fin n)) : 0 ≤ nsq w B := sum_nonneg fun _ _ => sq_nonneg _

lemma fld_congr (w : Fin n → ℝ) {B : Finset (Fin n)} {x y : V n} (h : ∀ i ∈ B, x i = y i) :
    fld w B x = fld w B y := sum_congr rfl fun i hi => by rw [h i hi]

def flipE (j : Fin n) : V n ≃ V n where
  toFun x := Function.update x j (!x j)
  invFun x := Function.update x j (!x j)
  left_inv x := by funext i; by_cases h : i = j
                   · subst h; simp
                   · simp [h]
  right_inv x := by funext i; by_cases h : i = j
                    · subst h; simp
                    · simp [h]

lemma step (w : Fin n → ℝ) {B : Finset (Fin n)} {j : Fin n} (hj : j ∉ B) (φ : ℝ → ℝ) :
    ∑ y : V n, φ (fld w (insert j B) y)
      = ∑ y : V n, (φ (w j + fld w B y) + φ (-w j + fld w B y)) / 2 := by
  have h1 : ∑ y : V n, φ (fld w (insert j B) y) = ∑ y : V n, φ (fld w (insert j B) (flipE j y)) :=
    ((flipE j).sum_comp fun y => φ (fld w (insert j B) y)).symm
  have h2 : 2 * ∑ y : V n, φ (fld w (insert j B) y)
      = ∑ y : V n, (φ (w j + fld w B y) + φ (-w j + fld w B y)) := by
    rw [two_mul]; nth_rewrite 2 [h1]; rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    have e1 : fld w (insert j B) y = w j * sg (y j) + fld w B y := by unfold fld; rw [sum_insert hj]
    have e2 : fld w (insert j B) (flipE j y) = - (w j * sg (y j)) + fld w B y := by
      unfold fld; rw [sum_insert hj]; congr 1
      · simp [flipE, sg_not]
      · refine sum_congr rfl fun i hi => ?_
        have : i ≠ j := fun h => hj (h ▸ hi)
        simp [flipE, this]
    rw [e1, e2]; cases y j <;> simp [sg, add_comm]
  rw [← sum_div]; linarith

lemma nsq_insert (w : Fin n → ℝ) {B : Finset (Fin n)} {j : Fin n} (hj : j ∉ B) :
    nsq w (insert j B) = w j ^ 2 + nsq w B := by unfold nsq; rw [sum_insert hj]

lemma card_V : (∑ _y : V n, (1:ℝ)) = 2 ^ n := by simp

lemma mom2 (w : Fin n → ℝ) (B : Finset (Fin n)) : ∀ b : ℝ,
    ∑ y : V n, (b + fld w B y) ^ 2 = 2 ^ n * (b ^ 2 + nsq w B) := by
  induction B using Finset.induction_on with
  | empty => intro b; simp [fld, nsq]
  | insert j B hj ih =>
    intro b
    rw [step w hj (fun z => (b + z) ^ 2), nsq_insert w hj, ← sum_div, sum_add_distrib]
    simp only [← add_assoc]; rw [ih, ih]; ring

lemma mom4 (w : Fin n → ℝ) (B : Finset (Fin n)) : ∀ b : ℝ,
    ∑ y : V n, (b + fld w B y) ^ 4 ≤ 2 ^ n * (b ^ 4 + 6 * b ^ 2 * nsq w B + 3 * nsq w B ^ 2) := by
  induction B using Finset.induction_on with
  | empty => intro b; simp [fld, nsq]
  | insert j B hj ih =>
    intro b
    rw [step w hj (fun z => (b + z) ^ 4), nsq_insert w hj, ← sum_div, sum_add_distrib]
    simp only [← add_assoc]
    have h1 := ih (b + w j); have h2 := ih (b + -w j)
    have h3 : (0:ℝ) ≤ 2 ^ n * w j ^ 4 := by positivity
    nlinarith

lemma mgf (w : Fin n → ℝ) (B : Finset (Fin n)) (t : ℝ) :
    ∑ y : V n, exp (t * fld w B y) ≤ 2 ^ n * exp (t ^ 2 * nsq w B / 2) := by
  induction B using Finset.induction_on with
  | empty => simp [fld, nsq]
  | insert j B hj ih =>
    rw [step w hj (fun z => exp (t * z)), nsq_insert w hj]
    have : ∀ y : V n, (exp (t * (w j + fld w B y)) + exp (t * (-w j + fld w B y))) / 2
        = cosh (t * w j) * exp (t * fld w B y) := by
      intro y; rw [cosh_eq, mul_add, mul_add, exp_add, exp_add, mul_neg]; ring_nf
    simp only [this]; rw [← mul_sum]
    calc cosh (t * w j) * ∑ y : V n, exp (t * fld w B y)
        ≤ exp ((t * w j) ^ 2 / 2) * (2 ^ n * exp (t ^ 2 * nsq w B / 2)) := by
          gcongr
          · exact cosh_le_exp_half_sq _
      _ = 2 ^ n * exp (t ^ 2 * (w j ^ 2 + nsq w B) / 2) := by
          rw [mul_left_comm, ← exp_add]; ring_nf

/-- Anticoncentration: a Rademacher sum plus a constant is rarely small. -/
lemma pz (w : Fin n → ℝ) (B : Finset (Fin n)) (hB : 0 < nsq w B) (b : ℝ) :
    160 / 729 * 2 ^ n ≤ ∑ y : V n, if nsq w B / 4 ≤ (b + fld w B y) ^ 2 then (1:ℝ) else 0 := by
  set m := b ^ 2 + nsq w B with hm
  have mp : 0 < m := by positivity
  have h2 := mom2 w B b; have h4 := mom4 w B b
  have h4' : ∑ y : V n, (b + fld w B y) ^ 4 ≤ 2 ^ n * (3 * m ^ 2) := by
    refine h4.trans ?_; gcongr; rw [hm]; nlinarith [sq_nonneg b, sq_nonneg (b^2)]
  have pt : ∀ y : V n, 64 / 729 * (29 / 4 * ((b + fld w B y) ^ 2 / m) - 7 / 4 - (b + fld w B y) ^ 4 / m ^ 2)
      ≤ if nsq w B / 4 ≤ (b + fld w B y) ^ 2 then (1:ℝ) else 0 := by
    intro y
    set z := (b + fld w B y) ^ 2 / m with hz
    have z0 : 0 ≤ z := by positivity
    have e : (b + fld w B y) ^ 4 / m ^ 2 = z ^ 2 := by rw [hz, div_pow]; ring
    rw [e]
    split_ifs with h
    · nlinarith [sq_nonneg (z - 29/8)]
    · have : z < 1 / 4 := by
        rw [hz, div_lt_iff₀ mp]; push Not at h; nlinarith [sq_nonneg b]
      nlinarith
  refine le_trans ?_ (sum_le_sum fun y _ => pt y)
  have e1 : 2 ^ n * m / m = (2:ℝ) ^ n := by field_simp
  have e2 : (∑ y : V n, (b + fld w B y) ^ 4) / m ^ 2 ≤ 3 * 2 ^ n := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have e3 : ∑ _y : V n, (7/4 : ℝ) = 7 / 4 * 2 ^ n := by simp; ring
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, e3, ← mul_sum, ← sum_div, ← sum_div, h2, e1]
  linarith

/-- Deficit of the block `B` when `R` is known. -/
noncomputable def bdef (S : Finset (V n)) (R B : Finset (Fin n)) : ℝ :=
  S.card * (B.card * log 2) - (G S R - G S (R ∪ B))

lemma bdef_nonneg (S : Finset (V n)) {R B : Finset (Fin n)} (h : Disjoint R B) : 0 ≤ bdef S R B := by
  unfold bdef; linarith [union_le S R B h]

lemma fld_mix (w : Fin n → ℝ) (B : Finset (Fin n)) (y x : V n) : fld w B (mix B y x) = fld w B y :=
  fld_congr w fun i hi => by simp [mix, hi]

/-- The hidden field is small on average. -/
lemma hidden_small (S : Finset (V n)) (w : Fin n → ℝ) {R B : Finset (Fin n)} (h : Disjoint R B)
    (t : ℝ) :
    t * ∑ x ∈ S, |fld w B x| ≤ bdef S R B + S.card * (log 2 + t ^ 2 * nsq w B / 2) := by
  have k := gibbs S R B h (fun x => exp (t * |fld w B x|)) (fun x => exp_pos _) (fun x y hxy => by
    rw [fld_congr w fun i hi => hxy i (mem_union_right _ hi)])
  have a : ∀ x, log (avg B (fun x => exp (t * |fld w B x|)) x) ≤ log 2 + t ^ 2 * nsq w B / 2 := by
    intro x
    have p := avg_pos B (g := fun x => exp (t * |fld w B x|)) (fun x => exp_pos _) x
    rw [← log_exp (t ^ 2 * nsq w B / 2), ← log_mul two_ne_zero (exp_pos _).ne']
    refine log_le_log p ?_
    unfold avg; rw [div_le_iff₀ (by positivity)]
    calc ∑ y : V n, exp (t * |fld w B (mix B y x)|)
        ≤ ∑ y : V n, (exp (t * fld w B y) + exp (-t * fld w B y)) := by
          refine sum_le_sum fun y _ => ?_
          rw [fld_mix]
          rcases abs_choice (fld w B y) with e | e <;> rw [e]
          · linarith [exp_pos (-t * fld w B y)]
          · rw [mul_neg, ← neg_mul]; linarith [exp_pos (t * fld w B y)]
      _ ≤ 2 ^ n * exp (t ^ 2 * nsq w B / 2) + 2 ^ n * exp ((-t) ^ 2 * nsq w B / 2) := by
          rw [sum_add_distrib]; exact add_le_add (mgf w B t) (mgf w B (-t))
      _ = 2 * exp (t ^ 2 * nsq w B / 2) * 2 ^ n := by rw [neg_sq]; ring
  have a2 := sum_le_sum (s := S) fun x _ => a x
  simp only [log_exp, ← mul_sum] at k
  rw [sum_const, nsmul_eq_mul] at a2
  unfold bdef; linarith

/-- The known field is large for a positive proportion of the points. -/
lemma known_large (S : Finset (V n)) (w : Fin n → ℝ) {R B : Finset (Fin n)} (h : Disjoint R B)
    (hB : 0 < nsq w B) (c : ℝ) :
    0.138 * S.card - bdef S R B
      ≤ ∑ x ∈ S, if nsq w B / 4 ≤ (fld w (R ∪ B) x - c) ^ 2 then (1:ℝ) else 0 := by
  set E : V n → Prop := fun x => nsq w B / 4 ≤ (fld w (R ∪ B) x - c) ^ 2 with hE
  have k := gibbs S R B h (fun x => exp (if E x then -1 else 0)) (fun x => exp_pos _) (fun x y hxy => by
    have e := fld_congr w hxy
    simp only [hE, e])
  have e1 : exp (-1) ≤ 0.37 := by
    have := exp_one_gt_d9; rw [exp_neg]
    calc (exp 1)⁻¹ ≤ (2.7182818283)⁻¹ := by gcongr
      _ ≤ 0.37 := by norm_num
  have a : ∀ x, log (avg B (fun x => exp (if E x then -1 else 0)) x) ≤ -0.138 := by
    intro x
    have p := avg_pos B (g := fun x => exp (if E x then -1 else 0)) (fun x => exp_pos _) x
    refine (log_le_sub_one_of_pos p).trans ?_
    have q : avg B (fun x => exp (if E x then -1 else 0)) x ≤ 1 - 0.63 * (160 / 729) := by
      unfold avg; rw [div_le_iff₀ (by positivity)]
      have z := pz w B hB (fld w R x - c)
      calc ∑ y : V n, exp (if E (mix B y x) then -1 else 0)
          ≤ ∑ y : V n, (1 - 0.63 * if nsq w B / 4 ≤ (fld w R x - c + fld w B y) ^ 2 then (1:ℝ) else 0) := by
            refine sum_le_sum fun y _ => ?_
            have e : fld w (R ∪ B) (mix B y x) - c = fld w R x - c + fld w B y := by
              have : fld w (R ∪ B) (mix B y x) = fld w R (mix B y x) + fld w B (mix B y x) := by
                unfold fld; exact sum_union h
              rw [this, fld_mix, fld_congr w (x := mix B y x) (y := x) (B := R) fun i hi => by
                have : i ∉ B := fun hb => disjoint_left.1 h hi hb
                simp [mix, this]]
              ring
            simp only [hE, e]
            split_ifs
            · linarith
            · simp
        _ ≤ (1 - 0.63 * (160 / 729)) * 2 ^ n := by
            rw [sum_sub_distrib, ← mul_sum, card_V]; linarith
    norm_num at q ⊢; linarith
  have a2 := sum_le_sum (s := S) fun x _ => a x
  simp only [log_exp] at k
  rw [sum_const, nsmul_eq_mul] at a2
  have e2 : ∑ x ∈ S, (if E x then (-1:ℝ) else 0) = - ∑ x ∈ S, if E x then (1:ℝ) else 0 := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [e2] at k
  unfold bdef; linarith

/-- A guess that is made on the event `E` (known from `R`) and is rarely wrong gives information. -/
lemma predict (S : Finset (V n)) {R : Finset (Fin n)} {v : Fin n} (hv : v ∉ R)
    (E : V n → Prop) [DecidablePred E] (q : V n → Bool)
    (hE : ∀ x y, (∀ i ∈ R, x i = y i) → (E x ↔ E y)) (hq : ∀ x y, (∀ i ∈ R, x i = y i) → q x = q y) :
    0.58 * ∑ x ∈ S, (if E x then (1:ℝ) else 0)
      - 2.2 * ∑ x ∈ S, (if E x ∧ x v ≠ q x then (1:ℝ) else 0) ≤ loss S R v := by
  classical
  set g : V n → ℝ := fun x => if E x then (if x v = q x then 9/5 else 1/5) else 1 with hg
  have gp : ∀ x, 0 < g x := fun x => by rw [hg]; dsimp only; split_ifs <;> norm_num
  have k := gibbs S R {v} (by simpa using hv) g gp (fun x y hxy => by
    have h1 : ∀ i ∈ R, x i = y i := fun i hi => hxy i (mem_union_left _ hi)
    have h2 : x v = y v := hxy v (by simp)
    simp only [hg, hE x y h1, hq x y h1, h2])
  have a : ∀ x, avg {v} g x = 1 := by
    intro x
    unfold avg; rw [div_eq_one_iff_eq (by positivity), ← card_V]
    have r : ∀ y : V n, ∀ i ∈ R, mix {v} y x i = x i := fun y i hi => by
      have : i ≠ v := fun e => hv (e ▸ hi)
      simp [mix, this]
    have r2 : ∀ y : V n, mix {v} y x v = y v := fun y => by simp [mix]
    simp only [hg, hE _ _ (r _), hq _ _ (r _), r2]
    by_cases h : E x
    · simp only [h, if_true]
      have h1 := ((flipE v).sum_comp fun y : V n => if y v = q x then (9/5:ℝ) else 1/5)
      have h2 : ∀ y : V n, (if y v = q x then (9/5:ℝ) else 1/5)
          + (if (flipE v y) v = q x then (9/5:ℝ) else 1/5) = 2 := by
        intro y; simp only [flipE, Equiv.coe_fn_mk, Function.update_self]
        cases y v <;> cases q x <;> norm_num
      have h3 := sum_congr (rfl : (univ : Finset (V n)) = univ) fun y _ => h2 y
      rw [sum_add_distrib, h1] at h3
      have h4 : ∑ _y : V n, (2:ℝ) = 2 * ∑ _y : V n, (1:ℝ) := by rw [mul_sum]; simp
      rw [h4] at h3; linarith
    · simp [h]
  simp only [a, log_one, sum_const_zero, add_zero, card_singleton, Nat.cast_one, one_mul] at k
  have l1 : (0.58:ℝ) ≤ log (9/5) := by
    rw [le_log_iff_exp_le (by norm_num)]
    have := exp_bound' (x := 0.58) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine this.trans ?_; norm_num [sum_range_succ, Nat.factorial]
  have l2 : (-1.62:ℝ) ≤ log (1/5) := by
    rw [one_div, log_inv]
    have : log 5 ≤ 1.62 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have := sum_le_exp_of_nonneg (x := 1.62) (by norm_num) 9
      refine le_trans ?_ this; norm_num [sum_range_succ, Nat.factorial]
    linarith
  have pt : ∀ x ∈ S, 0.58 * (if E x then (1:ℝ) else 0) - 2.2 * (if E x ∧ x v ≠ q x then (1:ℝ) else 0)
      ≤ log (g x) := by
    intro x _
    by_cases h : E x <;> by_cases h' : x v = q x
    · simp only [hg, h, h', if_true]; simp; linarith
    · have e : g x = 1 / 5 := by simp [hg, h, h']
      rw [e, if_pos h, if_pos ⟨h, h'⟩]; linarith
    · simp [hg, h]
    · simp [hg, h]
  have := sum_le_sum pt
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at this
  unfold loss; rw [insert_eq, union_comm]; linarith

end Sparse
