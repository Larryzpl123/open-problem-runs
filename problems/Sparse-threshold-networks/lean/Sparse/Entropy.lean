import Mathlib

/-!
# Entropy of a uniform point of a set of 0/1 vectors

`S` is a finite set of points of the cube. `G S A = ∑_{x ∈ S} log #{y ∈ S : y = x on A}`; if `X` is uniform
on `S`, then the entropy (natural logarithm) of `X` restricted to `A` is `log |S| - G S A / |S|`.
-/

open Finset BigOperators Real

namespace Sparse

set_option linter.deprecated false

abbrev V (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- Number of points of `S` that agree with `x` on `A`. -/
noncomputable def cnt (S : Finset (V n)) (A : Finset (Fin n)) (x : V n) : ℝ :=
  ∑ y ∈ S, if ∀ i ∈ A, y i = x i then (1:ℝ) else 0

noncomputable def G (S : Finset (V n)) (A : Finset (Fin n)) : ℝ := ∑ x ∈ S, log (cnt S A x)

lemma cnt_nonneg (S : Finset (V n)) (A : Finset (Fin n)) (x : V n) : 0 ≤ cnt S A x :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma cnt_pos {S : Finset (V n)} (A : Finset (Fin n)) {x : V n} (hx : x ∈ S) : 0 < cnt S A x := by
  refine lt_of_lt_of_le one_pos ?_
  have := single_le_sum (f := fun y => if ∀ i ∈ A, y i = x i then (1:ℝ) else 0)
    (fun y _ => by split_ifs <;> norm_num) hx
  simpa [cnt] using this

lemma cnt_congr (S : Finset (V n)) {A : Finset (Fin n)} {x z : V n} (h : ∀ i ∈ A, x i = z i) :
    cnt S A x = cnt S A z := by
  unfold cnt; refine sum_congr rfl fun y _ => ?_
  have : (∀ i ∈ A, y i = x i) ↔ (∀ i ∈ A, y i = z i) :=
    ⟨fun k i hi => (k i hi).trans (h i hi), fun k i hi => (k i hi).trans (h i hi).symm⟩
  simp only [this]

/-- Summing `1 / cnt` over the points of one class gives at most `1`. -/
lemma class_sum_le (S : Finset (V n)) (A : Finset (Fin n)) (z : V n) :
    ∑ x ∈ S, (if ∀ i ∈ A, x i = z i then 1 / cnt S A x else 0) ≤ 1 := by
  have e : ∑ x ∈ S, (if ∀ i ∈ A, x i = z i then 1 / cnt S A x else 0)
      = cnt S A z * (1 / cnt S A z) := by
    conv_rhs => rw [cnt, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [cnt_congr S h, one_mul]; rfl
    · simp
  rw [e]
  rcases eq_or_ne (cnt S A z) 0 with h | h
  · simp [h]
  · rw [mul_one_div_cancel h]

lemma G_empty (S : Finset (V n)) : G S ∅ = S.card * log S.card := by
  simp [G, cnt]

lemma G_univ (S : Finset (V n)) : G S univ = 0 := by
  unfold G; refine sum_eq_zero fun x hx => ?_
  have : cnt S univ x = 1 := by
    unfold cnt
    have h : ∀ y : V n, (∀ i ∈ (univ : Finset (Fin n)), y i = x i) ↔ y = x := by
      intro y; simp [funext_iff]
    simp only [h]; simp [hx]
  rw [this, log_one]

/-- `x` with the coordinates in `B` replaced by those of `y`. -/
def mix (B : Finset (Fin n)) (y x : V n) : V n := fun i => if i ∈ B then y i else x i

/-- Average of `g` when the coordinates in `B` are resampled uniformly. -/
noncomputable def avg (B : Finset (Fin n)) (g : V n → ℝ) (x : V n) : ℝ :=
  (∑ y, g (mix B y x)) / 2 ^ n

lemma avg_pos (B : Finset (Fin n)) {g : V n → ℝ} (hg : ∀ x, 0 < g x) (x : V n) : 0 < avg B g x :=
  div_pos (sum_pos (fun y _ => hg _) univ_nonempty) (by positivity)

lemma card_agree (B : Finset (Fin n)) (x : V n) :
    ∑ y : V n, (if ∀ i ∈ B, x i = y i then (1:ℝ) else 0) * 2 ^ B.card = 2 ^ n := by
  classical
  rw [← sum_mul, sum_boole]
  have h : (univ.filter fun y : V n => ∀ i ∈ B, x i = y i)
      = Fintype.piFinset fun i => if i ∈ B then {x i} else univ := by
    ext y; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro k i; by_cases hi : i ∈ B
      · simp [hi, k i hi]
      · simp [hi]
    · intro k i hi; have := k i; simp [hi] at this; exact this.symm
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ i, (if i ∈ B then ({x i} : Finset Bool) else univ).card = if i ∈ B then 1 else 2 := by
    intro i; split_ifs <;> simp
  simp only [h2]
  rw [prod_ite]; simp only [prod_const_one, one_mul, prod_const]
  have h3 : (univ.filter fun i => i ∉ B).card + B.card = n := by
    have h4 : (univ.filter fun i => i ∉ B) = Bᶜ := by ext i; simp
    rw [h4, card_compl, Fintype.card_fin]
    have := card_le_univ B; rw [Fintype.card_fin] at this; omega
  push_cast; rw [← pow_add, h3]

/-- **Gibbs inequality**, conditional form. `g` depends only on the coordinates in `R ∪ B`. -/
theorem gibbs (S : Finset (V n)) (R B : Finset (Fin n)) (hRB : Disjoint R B)
    (g : V n → ℝ) (hg : ∀ x, 0 < g x)
    (hdep : ∀ x y, (∀ i ∈ R ∪ B, x i = y i) → g x = g y) :
    ∑ x ∈ S, log (g x) ≤ S.card * (B.card * log 2) - (G S R - G S (R ∪ B))
      + ∑ x ∈ S, log (avg B g x) := by
  classical
  set t : V n → ℝ := fun x => g x * cnt S R x / (2 ^ B.card * avg B g x * cnt S (R ∪ B) x) with ht
  have tpos : ∀ x ∈ S, 0 < t x := fun x hx => by
    have a := hg x; have b := cnt_pos R hx; have c := cnt_pos (R ∪ B) hx; have d := avg_pos B hg x
    rw [ht]; positivity
  have core : ∑ x ∈ S, t x ≤ S.card := by
    have avc : ∀ x z : V n, (∀ i ∈ R, x i = z i) → (∀ y, g (mix B y x) = g (mix B y z)) := by
      intro x z h y; refine hdep _ _ fun i hi => ?_
      unfold mix; by_cases hB : i ∈ B
      · simp [hB]
      · simp only [hB, if_false]; exact h i ((mem_union.1 hi).resolve_right hB)
    have s1 : ∀ x, t x = ∑ z ∈ S, if ∀ i ∈ R, z i = x i then
        g x / (2 ^ B.card * avg B g z * cnt S (R ∪ B) x) else 0 := by
      intro x
      have : t x = cnt S R x * (g x / (2 ^ B.card * avg B g x * cnt S (R ∪ B) x)) := by
        rw [ht]; ring
      rw [this, cnt, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      split_ifs with h
      · have : avg B g x = avg B g z := by
          unfold avg; congr 1; exact sum_congr rfl fun y _ => (avc z x h y).symm
        rw [this, one_mul]
      · simp
    simp_rw [s1]; rw [sum_comm]
    have s2 : ∀ z ∈ S, ∑ x ∈ S, (if ∀ i ∈ R, z i = x i then
        g x / (2 ^ B.card * avg B g z * cnt S (R ∪ B) x) else 0) ≤ 1 := by
      intro z _
      have ap := avg_pos B hg z
      have k : ∑ x ∈ S, (if ∀ i ∈ R, z i = x i then g x / cnt S (R ∪ B) x else 0) * 2 ^ n
          ≤ 2 ^ B.card * ∑ y, g (mix B y z) := by
        calc ∑ x ∈ S, (if ∀ i ∈ R, z i = x i then g x / cnt S (R ∪ B) x else 0) * 2 ^ n
            = ∑ x ∈ S, ∑ y : V n, 2 ^ B.card * (g (mix B y z) *
                (if ∀ i ∈ R ∪ B, x i = (mix B y z) i then 1 / cnt S (R ∪ B) x else 0)) := by
              refine sum_congr rfl fun x _ => ?_
              rw [← card_agree B x, mul_sum]
              refine sum_congr rfl fun y _ => ?_
              by_cases h1 : ∀ i ∈ R, z i = x i
              · by_cases h2 : ∀ i ∈ B, x i = y i
                · have h3 : ∀ i ∈ R ∪ B, x i = (mix B y z) i := by
                    intro i hi; unfold mix; by_cases hB : i ∈ B
                    · simp [hB, h2 i hB]
                    · simp only [hB, if_false]; exact (h1 i ((mem_union.1 hi).resolve_right hB)).symm
                  rw [if_pos h1, if_pos h2, if_pos h3, hdep _ _ h3]; ring
                · have h3 : ¬ ∀ i ∈ R ∪ B, x i = (mix B y z) i := by
                    intro h; apply h2; intro i hi
                    have := h i (mem_union_right _ hi); simpa [mix, hi] using this
                  rw [if_neg h2, if_neg h3]; ring
              · by_cases h3 : ∀ i ∈ R ∪ B, x i = (mix B y z) i
                · exfalso; apply h1; intro i hi
                  have hB : i ∉ B := fun h => (disjoint_left.1 hRB) hi h
                  have := h3 i (mem_union_left _ hi); simpa [mix, hB] using this.symm
                · rw [if_neg h1, if_neg h3]; ring
          _ = 2 ^ B.card * ∑ y, g (mix B y z) *
                ∑ x ∈ S, (if ∀ i ∈ R ∪ B, x i = (mix B y z) i then 1 / cnt S (R ∪ B) x else 0) := by
              rw [sum_comm, mul_sum]; refine sum_congr rfl fun y _ => ?_
              rw [mul_sum, mul_sum]
          _ ≤ 2 ^ B.card * ∑ y, g (mix B y z) := by
              gcongr with y _
              exact mul_le_of_le_one_right (hg _).le (class_sum_le S _ _)
      have e : ∑ x ∈ S, (if ∀ i ∈ R, z i = x i then
          g x / (2 ^ B.card * avg B g z * cnt S (R ∪ B) x) else 0)
          = (∑ x ∈ S, (if ∀ i ∈ R, z i = x i then g x / cnt S (R ∪ B) x else 0)) /
            (2 ^ B.card * avg B g z) := by
        rw [sum_div]; refine sum_congr rfl fun x _ => ?_
        split_ifs
        · rw [div_div, mul_comm (cnt S (R ∪ B) x)]
        · simp
      rw [e, div_le_one (by positivity)]
      have h2 : (∑ y, g (mix B y z)) = avg B g z * 2 ^ n := by
        unfold avg; field_simp
      rw [← sum_mul, h2, ← mul_assoc] at k
      exact le_of_mul_le_mul_right k (by positivity)
    calc _ ≤ ∑ z ∈ S, (1:ℝ) := sum_le_sum s2
      _ = S.card := by simp
  have l1 : ∑ x ∈ S, log (t x) ≤ 0 := by
    calc ∑ x ∈ S, log (t x) ≤ ∑ x ∈ S, (t x - 1) :=
          sum_le_sum fun x hx => log_le_sub_one_of_pos (tpos x hx)
      _ = ∑ x ∈ S, t x - S.card := by simp [sum_sub_distrib]
      _ ≤ 0 := by linarith
  have l2 : ∑ x ∈ S, log (t x) = ∑ x ∈ S, log (g x) + G S R - S.card * (B.card * log 2)
      - ∑ x ∈ S, log (avg B g x) - G S (R ∪ B) := by
    have : ∀ x ∈ S, log (t x) = log (g x) + log (cnt S R x) - B.card * log 2 - log (avg B g x)
        - log (cnt S (R ∪ B) x) := by
      intro x hx
      have a := hg x; have b := cnt_pos R hx; have c := cnt_pos (R ∪ B) hx; have d := avg_pos B hg x
      rw [ht]; dsimp only
      rw [log_div (by positivity) (by positivity), log_mul a.ne' b.ne',
        log_mul (by positivity) c.ne', log_mul (by positivity) d.ne', log_pow]; ring
    rw [sum_congr rfl this]
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, G]
  linarith

/-- **Submodularity**: a coordinate is easier to predict when more is known. -/
theorem submod (S : Finset (V n)) {A C : Finset (Fin n)} (hAC : A ⊆ C) (v : Fin n) :
    G S C - G S (insert v C) ≤ G S A - G S (insert v A) := by
  classical
  set t : V n → ℝ := fun x => cnt S C x * cnt S (insert v A) x / (cnt S (insert v C) x * cnt S A x) with ht
  have tpos : ∀ x ∈ S, 0 < t x := fun x hx => by
    have a := cnt_pos A hx; have b := cnt_pos C hx
    have c := cnt_pos (insert v A) hx; have d := cnt_pos (insert v C) hx
    rw [ht]; positivity
  have core : ∑ x ∈ S, t x ≤ S.card := by
    have s1 : ∀ x ∈ S, t x = ∑ z ∈ S, if ∀ i ∈ C, z i = x i then
        (∑ w ∈ S, if ∀ i ∈ insert v A, w i = x i then 1 / cnt S (insert v C) x else 0) / cnt S A z
        else 0 := by
      intro x _
      have : t x = cnt S C x * ((cnt S (insert v A) x * (1 / cnt S (insert v C) x)) / cnt S A x) := by
        rw [ht]; ring
      rw [this]; nth_rewrite 1 [cnt]; rw [sum_mul]
      refine sum_congr rfl fun z _ => ?_
      split_ifs with h
      · rw [one_mul, cnt_congr S (fun i hi => h i (hAC hi) : ∀ i ∈ A, z i = x i)]
        congr 1; rw [cnt, sum_mul]; refine sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
      · simp
    rw [sum_congr rfl s1, sum_comm]
    have s2 : ∀ z ∈ S, ∑ x ∈ S, (if ∀ i ∈ C, z i = x i then
        (∑ w ∈ S, if ∀ i ∈ insert v A, w i = x i then 1 / cnt S (insert v C) x else 0) / cnt S A z
        else 0) ≤ 1 := by
      intro z hz
      have cp := cnt_pos A hz
      have e : ∑ x ∈ S, (if ∀ i ∈ C, z i = x i then
          (∑ w ∈ S, if ∀ i ∈ insert v A, w i = x i then 1 / cnt S (insert v C) x else 0) / cnt S A z
          else 0) = (∑ x ∈ S, ∑ w ∈ S, if (∀ i ∈ C, z i = x i) ∧ (∀ i ∈ insert v A, w i = x i) then
            1 / cnt S (insert v C) x else 0) / cnt S A z := by
        rw [sum_div]; refine sum_congr rfl fun x _ => ?_
        by_cases h : ∀ i ∈ C, z i = x i
        · rw [if_pos h]; congr 1; refine sum_congr rfl fun w _ => ?_
          by_cases k : ∀ i ∈ insert v A, w i = x i
          · rw [if_pos k, if_pos ⟨h, k⟩]
          · rw [if_neg k, if_neg fun q => k q.2]
        · rw [if_neg h, eq_comm, div_eq_zero_iff]; left
          refine sum_eq_zero fun w _ => if_neg fun k => h k.1
      rw [e, div_le_one cp, sum_comm, cnt]
      refine sum_le_sum fun w _ => ?_
      split_ifs with h
      · refine le_trans (sum_le_sum fun x _ => ?_) (class_sum_le S (insert v C)
          (fun i => if i = v then w v else z i))
        by_cases k : (∀ i ∈ C, z i = x i) ∧ (∀ i ∈ insert v A, w i = x i)
        · rw [if_pos k, if_pos]
          intro i hi
          by_cases hv : i = v
          · subst hv; simp [k.2 i (mem_insert_self _ _)]
          · simp only [hv, if_false]; exact (k.1 i ((mem_insert.1 hi).resolve_left hv)).symm
        · rw [if_neg k]; split_ifs
          · exact div_nonneg zero_le_one (cnt_nonneg _ _ _)
          · exact le_rfl
      · refine le_of_eq (sum_eq_zero fun x _ => if_neg fun k => h fun i hi => ?_)
        exact (k.2 i (mem_insert_of_mem hi)).trans (k.1 i (hAC hi)).symm
    calc _ ≤ ∑ z ∈ S, (1:ℝ) := sum_le_sum s2
      _ = S.card := by simp
  have l1 : ∑ x ∈ S, log (t x) ≤ 0 := by
    calc ∑ x ∈ S, log (t x) ≤ ∑ x ∈ S, (t x - 1) :=
          sum_le_sum fun x hx => log_le_sub_one_of_pos (tpos x hx)
      _ = ∑ x ∈ S, t x - S.card := by simp [sum_sub_distrib]
      _ ≤ 0 := by linarith
  have l2 : ∑ x ∈ S, log (t x) = G S C + G S (insert v A) - G S (insert v C) - G S A := by
    have : ∀ x ∈ S, log (t x) = log (cnt S C x) + log (cnt S (insert v A) x)
        - log (cnt S (insert v C) x) - log (cnt S A x) := by
      intro x hx
      have a := cnt_pos A hx; have b := cnt_pos C hx
      have c := cnt_pos (insert v A) hx; have d := cnt_pos (insert v C) hx
      rw [ht]; dsimp only
      rw [log_div (by positivity) (by positivity), log_mul b.ne' c.ne', log_mul d.ne' a.ne']; ring
    rw [sum_congr rfl this]; simp only [sum_sub_distrib, sum_add_distrib, G]
  linarith

/-- Missing information about coordinate `v` when the coordinates in `A` are known (times `|S|`). -/
noncomputable def loss (S : Finset (V n)) (A : Finset (Fin n)) (v : Fin n) : ℝ :=
  S.card * log 2 - (G S A - G S (insert v A))

lemma loss_mono (S : Finset (V n)) {A C : Finset (Fin n)} (h : A ⊆ C) (v : Fin n) :
    loss S A v ≤ loss S C v := by unfold loss; linarith [submod S h v]

lemma avg_one (B : Finset (Fin n)) (x : V n) : avg B (fun _ => (1:ℝ)) x = 1 := by
  simp [avg]

lemma union_le (S : Finset (V n)) (R B : Finset (Fin n)) (h : Disjoint R B) :
    G S R - G S (R ∪ B) ≤ S.card * (B.card * log 2) := by
  have := gibbs S R B h (fun _ => 1) (fun _ => one_pos) (fun _ _ _ => rfl)
  simp only [avg_one, log_one, sum_const_zero, add_zero] at this; linarith

lemma loss_nonneg (S : Finset (V n)) (A : Finset (Fin n)) (v : Fin n) : 0 ≤ loss S A v := by
  by_cases h : v ∈ A
  · unfold loss; rw [insert_eq_of_mem h]
    have : 0 ≤ (S.card : ℝ) * log 2 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two)
    linarith
  · have := union_le S A {v} (by simpa using h)
    rw [union_comm, ← insert_eq, card_singleton, Nat.cast_one, one_mul] at this
    unfold loss; linarith

/-- Total loss, `|S| (n log 2 - log |S|)`. -/
noncomputable def total (S : Finset (V n)) : ℝ := S.card * (n * log 2) - S.card * log S.card

/-- Known part `Q`, then the rest: the losses given `Q` alone are at most the total loss. -/
theorem sum_loss_le (S : Finset (V n)) (Q : Finset (Fin n)) :
    ∑ v ∈ Qᶜ, loss S Q v ≤ total S := by
  classical
  have key : ∀ P : Finset (Fin n), Disjoint Q P →
      ∑ v ∈ P, loss S Q v ≤ S.card * (P.card * log 2) - (G S Q - G S (Q ∪ P)) := by
    intro P; induction P using Finset.induction_on with
    | empty => intro _; simp
    | insert a P ha ih =>
      intro hd
      have h1 := ih (disjoint_of_subset_right (subset_insert _ _) hd)
      have h2 := submod S (subset_union_left : Q ⊆ Q ∪ P) a
      rw [sum_insert ha, card_insert_of_notMem ha, union_insert]
      unfold loss at h1 ⊢; push_cast; nlinarith
  have h1 := key Qᶜ disjoint_compl_right
  have h2 := union_le S ∅ Q (disjoint_empty_left _)
  rw [empty_union, G_empty] at h2
  have h3 : Q ∪ Qᶜ = univ := union_compl Q
  rw [h3, G_univ, card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ Q)] at h1
  unfold total; nlinarith

/-- Information deficit of the coordinates in `A`. -/
noncomputable def deficit (S : Finset (V n)) (A : Finset (Fin n)) : ℝ :=
  S.card * (A.card * log 2) - (S.card * log S.card - G S A)

/-- Weighted sum of deficits: `c v` are weights such that for each coordinate the sets containing it have total
weight at most `d`. -/
theorem sum_deficit_weight (S : Finset (V n)) (A : Fin n → Finset (Fin n)) (c : Fin n → ℝ) (c0 : ∀ v, 0 ≤ c v) (d : ℝ)
    (d0 : 0 ≤ d) (hd : ∀ u, ∑ v ∈ univ.filter (fun v => u ∈ A v), c v ≤ d) :
    ∑ v, c v * deficit S (A v) ≤ d * total S := by
  classical
  set lo : Fin n → ℝ := fun u => loss S (univ.filter fun w => w < u) u with hlo
  have lo0 : ∀ u, 0 ≤ lo u := fun u => loss_nonneg _ _ _
  -- deficits via the natural order
  have key : ∀ (m : ℕ) (hm : m ≤ n) (B : Finset (Fin n)), 
      deficit S (B.filter fun w : Fin n => (w:ℕ) < m) ≤ ∑ u ∈ B.filter (fun w : Fin n => (w:ℕ) < m), lo u := by
    intro m; induction m with
    | zero => intro _ B; simp [deficit, G_empty]
    | succ m ih =>
      intro hm B
      have h1 := ih (by omega) B
      set a : Fin n := ⟨m, by omega⟩
      by_cases ha : a ∈ B
      · have e : B.filter (fun w : Fin n => (w:ℕ) < m + 1) = insert a (B.filter fun w : Fin n => (w:ℕ) < m) := by
          ext w; simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨hw, h⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
            · exact Or.inr ⟨hw, h⟩
            · exact Or.inl (Fin.ext h)
          · rintro (h | ⟨hw, h⟩)
            · subst h; exact ⟨ha, by simp [a]⟩
            · exact ⟨hw, by omega⟩
        have hn : a ∉ B.filter fun w : Fin n => (w:ℕ) < m := by simp [a]
        have h2 : loss S (B.filter fun w : Fin n => (w:ℕ) < m) a ≤ lo a :=
          loss_mono S (fun w hw => by
            simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact Fin.lt_def.2 hw.2) a
        rw [e, sum_insert hn]; unfold deficit at h1 ⊢
        rw [card_insert_of_notMem hn]; unfold loss at h2; push_cast; nlinarith
      · have e : B.filter (fun w : Fin n => (w:ℕ) < m + 1) = B.filter fun w : Fin n => (w:ℕ) < m := by
          ext w; simp only [mem_filter]
          refine ⟨fun ⟨hw, h⟩ => ⟨hw, ?_⟩, fun ⟨hw, h⟩ => ⟨hw, by omega⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
          · exact h
          · exact absurd (by rwa [show w = a from Fin.ext h] at hw) ha
        rw [e]; exact h1
  have full : ∀ B : Finset (Fin n), B.filter (fun w : Fin n => (w:ℕ) < n) = B := by
    intro B; exact filter_true_of_mem fun w _ => w.2
  -- equality for the full set
  have tot : ∑ u, lo u ≤ total S := by
    have key2 : ∀ (m : ℕ) (hm : m ≤ n), ∑ u ∈ univ.filter (fun w : Fin n => (w:ℕ) < m), lo u
        = deficit S (univ.filter fun w : Fin n => (w:ℕ) < m) := by
      intro m; induction m with
      | zero => intro _; simp [deficit, G_empty]
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        set a : Fin n := ⟨m, by omega⟩
        have e : univ.filter (fun w : Fin n => (w:ℕ) < m + 1)
            = insert a (univ.filter fun w : Fin n => (w:ℕ) < m) := by
          ext w; simp only [mem_filter, mem_insert, mem_univ, true_and, a, Fin.ext_iff]; omega
        have hn : a ∉ univ.filter fun w : Fin n => (w:ℕ) < m := by simp [a]
        rw [e, sum_insert hn, h1]; unfold deficit; rw [card_insert_of_notMem hn]
        have : lo a = loss S (univ.filter fun w : Fin n => (w:ℕ) < m) a := by
          rw [hlo]; rfl
        rw [this]; unfold loss; push_cast; ring
    have := key2 n le_rfl
    rw [full] at this; rw [this]; unfold deficit total
    rw [G_univ, card_univ, Fintype.card_fin]; linarith
  calc ∑ v, c v * deficit S (A v) ≤ ∑ v, ∑ u ∈ A v, c v * lo u := by
        refine sum_le_sum fun v _ => ?_
        have := key n le_rfl (A v); rw [full] at this
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left this (c0 v)
    _ = ∑ v, ∑ u, if u ∈ A v then c v * lo u else 0 := by
        refine sum_congr rfl fun v _ => ?_; rw [sum_ite_mem, univ_inter]
    _ = ∑ u, ∑ v, if u ∈ A v then c v * lo u else 0 := sum_comm
    _ ≤ ∑ u, d * lo u := by
        refine sum_le_sum fun u _ => ?_
        rw [← sum_filter, ← sum_mul]
        exact mul_le_mul_of_nonneg_right (hd u) (lo0 u)
    _ = d * ∑ u, lo u := by rw [mul_sum]
    _ ≤ d * total S := by gcongr

/-- If every coordinate lies in at most `d` of the sets `A v`, the deficits add up to at most `d * total`. -/
theorem sum_deficit_le (S : Finset (V n)) (A : Fin n → Finset (Fin n)) (d : ℕ)
    (hd : ∀ u, (univ.filter fun v => u ∈ A v).card ≤ d) :
    ∑ v, deficit S (A v) ≤ d * total S := by
  have := sum_deficit_weight S A (fun _ => 1) (fun _ => zero_le_one) d (Nat.cast_nonneg d) (fun u => by
    rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hd u)
  simpa using this

end Sparse
