import Sparse.Random

/-!
# Main theorem
-/

open Finset BigOperators Real

namespace Sparse

set_option linter.deprecated false

variable {n : ℕ}

lemma geo (L : ℕ) : ∑ i ∈ range L, (1/256:ℝ) ^ (i+1) = (1 - (1/256) ^ L) / 255 := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, ih]; ring

lemma geo_le (L : ℕ) : ∑ i ∈ range L, (1/256:ℝ) ^ (i+1) ≤ 1 / 255 := by
  rw [geo]; have : (0:ℝ) ≤ (1/256) ^ L := by positivity
  linarith

lemma geo_Ico (k K : ℕ) : ∑ j ∈ Ico (k+1) (K+1), (1/256:ℝ) ^ (j-k) ≤ 1 / 255 := by
  rw [sum_Ico_eq_sum_range]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (geo_le (K + 1 - (k+1)))
  congr 1; omega

lemma geo_swap (K : ℕ) (D : ℕ → ℝ) (hD : ∀ j, 0 ≤ D j) :
    ∑ k ∈ range K, ∑ j ∈ Ico (k+1) (K+1), D j * (1/256:ℝ) ^ (j-k) ≤ 1 / 255 * ∑ j ∈ range (K+1), D j := by
  have e : ∀ k ∈ range K, ∑ j ∈ Ico (k+1) (K+1), D j * (1/256:ℝ) ^ (j-k)
      = ∑ j ∈ range (K+1), if k < j then D j * (1/256:ℝ) ^ (j-k) else 0 := by
    intro k _; rw [← sum_filter]; congr 1; ext j; simp only [mem_Ico, mem_filter, mem_range]; omega
  rw [sum_congr rfl e, sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  calc ∑ k ∈ range K, (if k < j then D j * (1/256:ℝ) ^ (j-k) else 0)
      = ∑ k ∈ (range K).filter (fun k => k < j), D j * (1/256:ℝ) ^ (j-k) := (sum_filter _ _).symm
    _ ≤ ∑ k ∈ range j, D j * (1/256:ℝ) ^ (j-k) := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => ?_)
        · exact mem_range.2 (mem_filter.1 hk).2
        · have := hD j; positivity
    _ = D j * ∑ i ∈ range j, (1/256:ℝ) ^ (i+1) := by
        rw [mul_sum, ← sum_range_reflect]; refine sum_congr rfl fun i hi => ?_
        have := mem_range.1 hi; congr 2; omega
    _ ≤ D j * (1 / 255) := mul_le_mul_of_nonneg_left (geo_le j) (hD j)
    _ = _ := by ring

lemma pow_sum (K : ℕ) : ∑ k ∈ range K, (65536:ℝ) ^ (k+1) ≤ 2 * 65536 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, pow_succ]; have : (0:ℝ) < 65536 ^ K := by positivity
    linarith

lemma total_nonneg (S : Finset (V n)) : 0 ≤ total S := by
  have := sum_loss_le S univ; simpa using this

/-- One neuron, averaged over the random nested sets. -/
lemma neuron (S : Finset (V n)) (w : Fin n → ℝ) (θ : ℝ) (A : Finset (Fin n)) (v : Fin n)
    (hv : v ∉ A) (hS : ∀ x ∈ S, x v = true ↔ θ < fld w A x) (K : ℕ) :
    (0.049 * K * S.card - 0.61 * deficit S A) * Fintype.card (Om n K 65536)
      ≤ ∑ k ∈ range K, ∑ ω : Om n K 65536, loss S (A \ lev (k+1) ω) v := by
  classical
  set C : ℝ := ((Fintype.card (Om n K 65536) : ℕ) : ℝ) with hC
  have C0 : 0 ≤ C := Nat.cast_nonneg _
  have N0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  set Q : Om n K 65536 → ℕ → Finset (Fin n) := fun ω j => if j ≤ K then lev j ω else ∅ with hQ
  have Qa : ∀ ω j, Q ω (j+1) ⊆ Q ω j := by
    intro ω j; simp only [hQ]
    by_cases h : j + 1 ≤ K
    · rw [if_pos h, if_pos (by omega)]; exact lev_anti j ω
    · rw [if_neg h]; exact empty_subset _
  have Q0 : ∀ ω, Q ω 0 = univ := fun ω => by simp [hQ, lev_zero]
  have QK : ∀ ω, Q ω (K+1) = ∅ := fun ω => by simp [hQ]
  have Ql : ∀ ω j, j ≤ K → Q ω j = lev j ω := fun ω j h => by simp [hQ, h]
  set δ : Om n K 65536 → ℕ → ℝ := fun ω j => bdef S (A \ Q ω j) (A ∩ (Q ω j \ Q ω (j+1))) with hδ
  have δ0 : ∀ ω j, 0 ≤ δ ω j := fun ω j => bdef_nonneg S (by
    rw [disjoint_left]; intro i h1 h2
    exact (mem_sdiff.1 h1).2 (mem_sdiff.1 (mem_inter.1 h2).2).1)
  set D : ℕ → ℝ := fun j => ∑ ω, δ ω j with hD
  have D0 : ∀ j, 0 ≤ D j := fun j => sum_nonneg fun ω _ => δ0 ω j
  have Dsum : ∑ j ∈ range (K+1), D j = C * deficit S A := by
    simp only [hD]; rw [sum_comm]
    rw [sum_congr rfl fun ω _ => sum_bdef S A (Q ω) (Qa ω) (Q0 ω) K (QK ω)]
    simp [hC]
  have l2 : log 2 ≤ 0.6932 := by have := log_two_lt_d9; linarith
  have l20 : 0 ≤ log 2 := log_nonneg one_le_two
  have rat : ∀ k j, k ≤ j → j ≤ K →
      ∑ ω, nsq w (A ∩ Q ω j) / nsq w (A ∩ Q ω k) ≤ C * ((1/256:ℝ) ^ (j-k)) ^ 2 := by
    intro k j hkj hj
    have h := ratio_le (K := K) (M := 65536) w A k (j-k) (by omega)
    rw [show k + (j-k) = j by omega] at h
    have e : ∑ ω, nsq w (A ∩ Q ω j) / nsq w (A ∩ Q ω k)
        = ∑ ω : Om n K 65536, nsq w (A ∩ lev j ω) / nsq w (A ∩ lev k ω) :=
      sum_congr rfl fun ω _ => by rw [Ql ω j hj, Ql ω k (by omega)]
    rw [e, ← pow_mul, mul_comm (j-k) 2, pow_mul]
    have p : (0:ℝ) < 65536 ^ (j-k) := by positivity
    have e2 : ((1/256:ℝ) ^ 2) ^ (j-k) = 1 / 65536 ^ (j-k) := by rw [← one_div_pow]; norm_num
    rw [e2, mul_one_div, le_div_iff₀ p, mul_comm]; push_cast at h; exact h
  have one : ∀ k ∈ range K, C * S.card * 0.07998 - 0.58 * D k
      - 6.6 * ∑ j ∈ Ico (k+1) (K+1), (D j * (1/256:ℝ) ^ (j-k) + S.card * C * 1.1932 * (1/256:ℝ) ^ (j-k))
      ≤ ∑ ω : Om n K 65536, loss S (A \ lev (k+1) ω) v := by
    intro k hk
    have hk := mem_range.1 hk
    have lb := fun ω : Om n K 65536 => local_bound S w θ A v hv hS (Q ω) (Qa ω) K (QK ω) k hk
      (fun j => 256 ^ (j-k)) (fun j => by positivity)
    have s := sum_le_sum (s := (univ : Finset (Om n K 65536))) fun ω _ => lb ω
    have e : ∑ ω, loss S (A \ Q ω (k+1)) v = ∑ ω : Om n K 65536, loss S (A \ lev (k+1) ω) v :=
      sum_congr rfl fun ω _ => by rw [Ql ω (k+1) (by omega)]
    rw [e] at s
    refine le_trans ?_ s
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_comm]
    have r1 := rat k (k+1) (by omega) (by omega)
    rw [show k + 1 - k = 1 by omega] at r1
    have c1 : ∑ _ω : Om n K 65536, (0.08:ℝ) = 0.08 * C := by
      rw [sum_const, nsmul_eq_mul, card_univ, ← hC, mul_comm]
    have t1 : C * S.card * 0.07998 ≤ S.card * (∑ _ω : Om n K 65536, (0.08:ℝ)
        - 1.2 * ∑ ω, nsq w (A ∩ Q ω (k+1)) / nsq w (A ∩ Q ω k)) := by
      rw [c1, mul_comm C, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ N0
      norm_num at r1 ⊢; linarith
    have t2 : ∑ j ∈ Ico (k+1) (K+1), ∑ ω, (bdef S (A \ Q ω j) (A ∩ (Q ω j \ Q ω (j+1)))
          + S.card * (log 2 + ((256:ℝ) ^ (j-k)) ^ 2 * (nsq w (A ∩ Q ω j) / nsq w (A ∩ Q ω k)) / 2)) / (256:ℝ) ^ (j-k)
        ≤ ∑ j ∈ Ico (k+1) (K+1), (D j * (1/256:ℝ) ^ (j-k) + S.card * C * 1.1932 * (1/256:ℝ) ^ (j-k)) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_Ico.1 hj
      have r := rat k j (by omega) (by omega)
      set p : ℝ := (256:ℝ) ^ (j-k) with hp
      have pp : 0 < p := by positivity
      have pe : (1/256:ℝ) ^ (j-k) = 1 / p := by rw [hp, one_div_pow]
      rw [pe] at r ⊢
      set T := ∑ ω, nsq w (A ∩ Q ω j) / nsq w (A ∩ Q ω k) with hT
      have ee : ∑ ω, (bdef S (A \ Q ω j) (A ∩ (Q ω j \ Q ω (j+1)))
          + S.card * (log 2 + p ^ 2 * (nsq w (A ∩ Q ω j) / nsq w (A ∩ Q ω k)) / 2)) / p
          = (D j + S.card * (C * log 2 + p ^ 2 * T / 2)) / p := by
        rw [← sum_div, sum_add_distrib, ← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum]
        congr 3; rw [sum_const, nsmul_eq_mul, card_univ]
      rw [ee]
      have q : p ^ 2 * T ≤ C := by
        have := mul_le_mul_of_nonneg_left r (sq_nonneg p)
        refine this.trans (le_of_eq ?_); field_simp
      have q2 : (S.card:ℝ) * (C * log 2 + p ^ 2 * T / 2) ≤ S.card * C * 1.1932 := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ N0; nlinarith
      calc _ ≤ (D j + S.card * C * 1.1932) / p := by gcongr
        _ = _ := by ring
    simp only [hD, hδ] at *
    linarith
  have s := sum_le_sum one
  refine le_trans ?_ s
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have g1 := geo_swap K D D0
  have g2 : ∑ k ∈ range K, ∑ j ∈ Ico (k+1) (K+1), S.card * C * 1.1932 * (1/256:ℝ) ^ (j-k)
      ≤ K * (S.card * C * 1.1932 * (1/255)) := by
    calc _ ≤ ∑ _k ∈ range K, (S.card * C * 1.1932 * (1/255) : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (geo_Ico k K) (by positivity)
      _ = _ := by simp
  have g3 : ∑ k ∈ range K, D k ≤ C * deficit S A := by
    rw [← Dsum, sum_range_succ]; linarith [D0 K]
  rw [Dsum] at g1
  have g4 : (0:ℝ) ≤ C * deficit S A := by rw [← Dsum]; exact sum_nonneg fun j _ => D0 j
  have g5 : (0:ℝ) ≤ K * (S.card * C) := by positivity
  have e1 : ∑ k ∈ range K, ∑ j ∈ Ico (k+1) (K+1), (D j * (1/256:ℝ) ^ (j-k) + S.card * C * 1.1932 * (1/256:ℝ) ^ (j-k))
      = ∑ k ∈ range K, ∑ j ∈ Ico (k+1) (K+1), D j * (1/256:ℝ) ^ (j-k)
        + ∑ k ∈ range K, ∑ j ∈ Ico (k+1) (K+1), S.card * C * 1.1932 * (1/256:ℝ) ^ (j-k) := by
    simp only [sum_add_distrib]
  rw [← mul_sum, e1]
  set G1 := ∑ k ∈ range K, ∑ j ∈ Ico (k+1) (K+1), D j * (1/256:ℝ) ^ (j-k)
  set G2 := ∑ k ∈ range K, ∑ j ∈ Ico (k+1) (K+1), S.card * C * 1.1932 * (1/256:ℝ) ^ (j-k)
  nlinarith

/-- Main inequality. -/
theorem key_bound (S : Finset (V n)) (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (A : Fin n → Finset (Fin n))
    (hA : ∀ v, v ∉ A v) (hS : ∀ x ∈ S, ∀ v, x v = true ↔ θ v < fld (w v) (A v) x)
    (d : ℕ) (hd : ∀ u, (univ.filter fun v => u ∈ A v).card ≤ d) (K : ℕ) :
    0.049 * K * S.card * n ≤ (2 * 65536 ^ K + 0.61 * d) * total S := by
  set C : ℝ := ((Fintype.card (Om n K 65536) : ℕ) : ℝ) with hC
  have Cp : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  have h1 := sum_le_sum (s := univ) fun v (_ : v ∈ univ) =>
    neuron S (w v) (θ v) (A v) v (hA v) (fun x hx => hS x hx v) K
  have h2 : ∑ v, ∑ k ∈ range K, ∑ ω : Om n K 65536, loss S (A v \ lev (k+1) ω) v
      ≤ 2 * 65536 ^ K * (C * total S) := by
    rw [sum_comm]
    calc _ ≤ ∑ k ∈ range K, (65536:ℝ) ^ (k+1) * (C * total S) := by
          refine sum_le_sum fun k hk => ?_
          have := loss_avg (K := K) (M := 65536) S A hA (k+1) (mem_range.1 hk)
          push_cast at this; exact this
      _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (pow_sum K) (mul_nonneg Cp.le (total_nonneg S))
  have h3 := sum_deficit_le S A d hd
  rw [← sum_mul, sum_sub_distrib, ← mul_sum] at h1; rw [← hC] at h1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h4 := h1.trans h2
  have h5 : (n * (0.049 * K * S.card) - 0.61 * ∑ v, deficit S (A v)) ≤ 2 * 65536 ^ K * total S := by
    refine le_of_mul_le_mul_right ?_ Cp
    have e : ∑ v, 0.61 * deficit S (A v) = 0.61 * ∑ v, deficit S (A v) := (mul_sum _ _ _).symm
    rw [e] at h4
    nlinarith
  nlinarith

/-- A neuron all of whose inputs are known. -/
lemma determined (S : Finset (V n)) (w : Fin n → ℝ) (θ : ℝ) (A : Finset (Fin n)) (v : Fin n)
    (hv : v ∉ A) (hS : ∀ x ∈ S, x v = true ↔ θ < fld w A x) : 0.58 * S.card ≤ loss S A v := by
  have p := predict S hv (fun _ => True) (fun x => decide (θ < fld w A x)) (fun _ _ _ => Iff.rfl)
    (fun x y h => by simp only [fld_congr w h])
  have e : ∑ x ∈ S, (if True ∧ x v ≠ decide (θ < fld w A x) then (1:ℝ) else 0) = 0 := by
    refine sum_eq_zero fun x hx => if_neg ?_
    rintro ⟨-, h⟩; apply h
    have := hS x hx
    cases hxv : x v
    · rw [hxv] at this; simp at this; simp [this]
    · rw [hxv] at this; simp at this; simp [this]
  rw [e] at p; simpa using p

/-- The simple bound, used for small `d`. -/
theorem simple_bound (S : Finset (V n)) (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (A : Fin n → Finset (Fin n))
    (hA : ∀ v, v ∉ A v) (hS : ∀ x ∈ S, ∀ v, x v = true ↔ θ v < fld (w v) (A v) x)
    (d : ℕ) (d1 : 1 ≤ d) (hd : ∀ u, (univ.filter fun v => u ∈ A v).card ≤ d) :
    0.145 * S.card * n ≤ d * total S := by
  classical
  have : NeZero (2*d) := ⟨by omega⟩
  set C : ℝ := ((Fintype.card (Om n 1 (2*d)) : ℕ) : ℝ) with hC
  have Cp : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  have N0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  have d0 : (0:ℝ) < d := by exact_mod_cast d1
  have up := loss_avg (K := 1) (M := 2*d) S A hA 1 le_rfl
  have one : ∀ v, 0.58 * S.card * (C - (A v).card * (C / (2*d))) ≤ ∑ ω : Om n 1 (2*d), loss S (A v \ lev 1 ω) v := by
    intro v
    have cardsum : ∑ ω : Om n 1 (2*d), ((A v ∩ lev 1 ω).card : ℝ) = (A v).card * (C / (2*d)) := by
      have e : ∀ ω : Om n 1 (2*d), ((A v ∩ lev 1 ω).card : ℝ) = ∑ u ∈ A v, 1 * (if u ∈ lev 1 ω then (1:ℝ) else 0) := by
        intro ω; simp only [one_mul]; rw [sum_boole, filter_mem_eq_inter]
      simp only [e]; rw [sum_comm]
      have t : ∀ u ∈ A v, ∑ ω : Om n 1 (2*d), 1 * (if u ∈ lev 1 ω then (1:ℝ) else 0) = C / (2*d) := by
        intro u _
        have := thin (K := 1) (M := 2*d) (fun _ => (1:ℝ)) u 0 (fun _ _ _ _ => rfl) 1 (by norm_num)
        simp only [zero_add, lev_zero, mem_univ, if_true, mul_one, pow_one, sum_const, card_univ, nsmul_eq_mul] at this
        rw [eq_div_iff (by positivity), mul_comm]; push_cast at this; rw [this, hC]
      rw [sum_congr rfl t]; simp
    calc 0.58 * S.card * (C - (A v).card * (C / (2*d)))
        = ∑ ω : Om n 1 (2*d), 0.58 * S.card * (1 - ((A v ∩ lev 1 ω).card : ℝ)) := by
          rw [← mul_sum, sum_sub_distrib, cardsum]; simp [hC]
      _ ≤ _ := by
          refine sum_le_sum fun ω _ => ?_
          rcases Finset.eq_empty_or_nonempty (A v ∩ lev 1 ω) with h | h
          · have : A v \ lev 1 ω = A v := by
              ext i; simp only [mem_sdiff]; refine ⟨fun k => k.1, fun k => ⟨k, fun q => ?_⟩⟩
              have : i ∈ A v ∩ lev 1 ω := mem_inter.2 ⟨k, q⟩
              rw [h] at this; exact absurd this (notMem_empty _)
            rw [this, h]; simp
            exact determined S (w v) (θ v) (A v) v (hA v) fun x hx => hS x hx v
          · have c : (1:ℝ) ≤ (A v ∩ lev 1 ω).card := by exact_mod_cast h.card_pos
            have := loss_nonneg S (A v \ lev 1 ω) v
            nlinarith
  have deg : ∑ v, ((A v).card : ℝ) ≤ n * d := by
    have e : ∀ v, ((A v).card : ℝ) = ∑ u, if u ∈ A v then (1:ℝ) else 0 := by intro v; simp
    simp only [e]; rw [sum_comm]
    calc _ ≤ ∑ _u : Fin n, (d:ℝ) := by
          refine sum_le_sum fun u _ => ?_
          rw [sum_boole]; exact_mod_cast hd u
      _ = _ := by simp
  have h := (sum_le_sum fun v (_ : v ∈ univ) => one v).trans up
  rw [← mul_sum, sum_sub_distrib, ← sum_mul] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_one] at h
  have h2 : (∑ v, ((A v).card : ℝ)) * (C / (2*d)) ≤ n * C / 2 := by
    calc _ ≤ n * d * (C / (2*d)) := by gcongr
      _ = _ := by field_simp
  have h3 : 0.58 * S.card * (n * C / 2) ≤ 2 * d * (C * total S) := by
    refine le_trans ?_ (by push_cast at h; exact h)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  refine le_of_mul_le_mul_right (a := C) ?_ Cp
  nlinarith

/-- `x` is a fixed point of the threshold network with inputs `A v`, weights `w v u`, thresholds `θ v`. -/
def IsFixed (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (A : Fin n → Finset (Fin n)) (x : V n) : Prop :=
  ∀ v, x v = true ↔ θ v < ∑ u ∈ A v, w v u * (if x u then 1 else 0)

open Classical in
/-- **Main theorem.** A network of `n` threshold neurons without self-loops, in which every neuron sends output
to at most `d ≥ 2` neurons, has at most `2 ^ (n (1 - log₂ d / (1200 d)))` fixed points. -/
theorem fixed_points_le (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (A : Fin n → Finset (Fin n))
    (hA : ∀ v, v ∉ A v) (d : ℕ) (d2 : 2 ≤ d) (hd : ∀ u, (univ.filter fun v => u ∈ A v).card ≤ d) :
    ((univ.filter (IsFixed w θ A)).card : ℝ) ≤ 2 ^ ((n:ℝ) * (1 - logb 2 d / (1200 * d))) := by
  set S := univ.filter (IsFixed w θ A) with hSd
  rcases Finset.eq_empty_or_nonempty S with h0 | hne
  · rw [h0]; simp; positivity
  have Np : (0:ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hS : ∀ x ∈ S, ∀ v, x v = true ↔ (2 * θ v - ∑ u ∈ A v, w v u) < fld (w v) (A v) x := by
    intro x hx v
    have h := (mem_filter.1 hx).2 v
    have e : fld (w v) (A v) x = 2 * (∑ u ∈ A v, w v u * (if x u then 1 else 0)) - ∑ u ∈ A v, w v u := by
      unfold fld; rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun u _ => ?_
      unfold sg; split_ifs <;> ring
    rw [h, e]; constructor <;> intro <;> linarith
  have dp : (0:ℝ) < d := by positivity
  have l2p : 0 < log 2 := log_pos one_lt_two
  have l2 : log 2 ≤ 0.6932 := by have := log_two_lt_d9; linarith
  have T : total S = S.card * (n * log 2 - log S.card) := by unfold total; ring
  suffices H : n * log d / (1200 * d) ≤ n * log 2 - log S.card by
    have e : (S.card : ℝ) = 2 ^ (log S.card / log 2) := by
      rw [rpow_def_of_pos two_pos, mul_div_cancel₀ _ l2p.ne', exp_log Np]
    rw [e]; refine rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [div_le_iff₀ l2p]; unfold logb
    have : (n:ℝ) * (1 - log d / log 2 / (1200 * d)) * log 2 = n * log 2 - n * log d / (1200 * d) := by
      field_simp
    rw [this]; linarith
  set K := Nat.log 65536 d with hK
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos K with k0 | kp
  · -- small d
    have dl : d < 65536 := by
      rcases Nat.log_eq_zero_iff.1 (hK ▸ k0) with h | h
      · exact h
      · omega
    have s := simple_bound S w _ A hA hS d (by omega) hd
    rw [T] at s
    have s' : 0.145 * (n:ℝ) ≤ d * (n * log 2 - log S.card) := by
      refine le_of_mul_le_mul_left ?_ Np; nlinarith
    have ld : log d ≤ 16 * log 2 := by
      have : log (d:ℝ) ≤ log (2 ^ 16) := log_le_log dp (by norm_num; exact_mod_cast dl.le)
      rwa [log_pow] at this; 
    rw [div_le_iff₀ (by positivity)]
    have : n * log d ≤ n * 12 := by gcongr; linarith
    nlinarith
  · have s := key_bound S w _ A hA hS d hd K
    rw [T] at s
    have pw : (65536:ℝ) ^ K ≤ d := by exact_mod_cast Nat.pow_log_le_self 65536 (by omega : d ≠ 0)
    have tn : 0 ≤ n * log 2 - log S.card := by
      have := total_nonneg S; rw [T] at this; exact nonneg_of_mul_nonneg_right this Np
    have s' : 0.049 * K * (n:ℝ) ≤ 2.61 * d * (n * log 2 - log S.card) := by
      have a : (2 * (65536:ℝ) ^ K + 0.61 * d) * (S.card * (n * log 2 - log S.card))
          ≤ (2.61 * d) * (S.card * (n * log 2 - log S.card)) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg Np.le tn)
      refine le_of_mul_le_mul_left ?_ Np; nlinarith
    have ld : log d ≤ 32 * K * log 2 := by
      have h1 : d < 65536 ^ (K+1) := Nat.lt_pow_succ_log_self (by norm_num) d
      have h2 : log (d:ℝ) ≤ log ((65536:ℝ) ^ (K+1)) := log_le_log dp (by exact_mod_cast h1.le)
      rw [log_pow, show (65536:ℝ) = 2 ^ 16 by norm_num, log_pow] at h2
      have h3 : (1:ℝ) ≤ K := by exact_mod_cast kp
      push_cast at h2; nlinarith
    rw [div_le_iff₀ (by positivity)]
    have k0' : (0:ℝ) ≤ K := Nat.cast_nonneg _
    have : n * log d ≤ n * (22.2 * K) := by
      gcongr; nlinarith
    nlinarith

end Sparse
