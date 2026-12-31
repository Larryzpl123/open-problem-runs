import Sparse.Anti

/-!
# The sharp constant
-/

open Finset BigOperators Real

namespace Sparse

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {n : ℕ}

lemma sum_split (f : Fin n → ℝ) (A Q : Finset (Fin n)) : ∑ i ∈ A, f i = ∑ i ∈ A \ Q, f i + ∑ i ∈ A ∩ Q, f i := by
  rw [← sum_union (disjoint_sdiff_inter A Q), sdiff_union_inter]

lemma bdef_le_deficit (S : Finset (V n)) {R B A : Finset (Fin n)} (h : Disjoint R B) (hA : R ∪ B ⊆ A) :
    bdef S R B ≤ deficit S A := by
  have h1 := union_le S ∅ R (disjoint_empty_left _)
  have h2 := union_le S (R ∪ B) (A \ (R ∪ B)) disjoint_sdiff
  rw [union_sdiff_of_subset hA] at h2
  rw [empty_union, G_empty] at h1
  have c : ((A \ (R ∪ B)).card : ℝ) = A.card - (R.card + B.card) := by
    have := card_sdiff_add_card_eq_card hA
    have h3 := card_union_of_disjoint h
    rw [h3] at this
    have : ((A \ (R ∪ B)).card : ℝ) + (R.card + B.card) = A.card := by exact_mod_cast this
    linarith
  rw [c] at h2; unfold bdef deficit
  nlinarith

/-- An event that is rare for uniform inputs is not likely if the entropy is large. -/
lemma rare (S : Finset (V n)) (w : Fin n → ℝ) {R B : Finset (Fin n)} (h : Disjoint R B) (c r u : ℝ) (u0 : 0 < u) (u1 : u ≤ 1)
    (hu : ∀ c', ∑ y : V n, (if |c' + fld w B y| ≤ r then (1:ℝ) else 0) ≤ 2 ^ n * u) :
    -log u * ∑ x ∈ S, (if |fld w (R ∪ B) x - c| ≤ r then (1:ℝ) else 0) ≤ bdef S R B + S.card * log 2 := by
  set E : V n → Prop := fun x => |fld w (R ∪ B) x - c| ≤ r with hE
  have k := gibbs S R B h (fun x => exp (if E x then -log u else 0)) (fun x => exp_pos _) (fun x y hxy => by
    have e := fld_congr w hxy
    simp only [hE, e])
  have a : ∀ x, log (avg B (fun x => exp (if E x then -log u else 0)) x) ≤ log 2 := by
    intro x
    have p := avg_pos B (g := fun x => exp (if E x then -log u else 0)) (fun x => exp_pos _) x
    refine log_le_log p ?_
    unfold avg; rw [div_le_iff₀ (by positivity)]
    calc ∑ y : V n, exp (if E (mix B y x) then -log u else 0)
        ≤ ∑ y : V n, (1 + u⁻¹ * if |(fld w R x - c) + fld w B y| ≤ r then (1:ℝ) else 0) := by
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
          · rw [exp_neg, exp_log u0]; linarith
          · simp
      _ ≤ 2 * 2 ^ n := by
          rw [sum_add_distrib, ← mul_sum, card_V]
          have := mul_le_mul_of_nonneg_left (hu (fld w R x - c)) (inv_pos.2 u0).le
          have e : u⁻¹ * (2 ^ n * u) = (2:ℝ) ^ n := by field_simp
          rw [e] at this; linarith
  have a2 := sum_le_sum (s := S) fun x _ => a x
  simp only [log_exp] at k
  rw [sum_const, nsmul_eq_mul] at a2
  have e2 : ∑ x ∈ S, (if E x then -log u else 0) = -log u * ∑ x ∈ S, if E x then (1:ℝ) else 0 := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [e2] at k
  unfold bdef; linarith

/-- Hidden set `Q`; the inputs in `B` (known) make the known field large. -/
lemma core (S : Finset (V n)) (w : Fin n → ℝ) (θ : ℝ) (A : Finset (Fin n)) (v : Fin n)
    (hv : v ∉ A) (hS : ∀ x ∈ S, x v = true ↔ θ < fld w A x) (Q B : Finset (Fin n)) (hB : B ⊆ A \ Q)
    (r u t : ℝ) (r0 : 0 < r) (t0 : 0 < t) (u0 : 0 < u) (u1 : u < 1)
    (hu : ∀ c', ∑ y : V n, (if |c' + fld w B y| ≤ r then (1:ℝ) else 0) ≤ 2 ^ n * u) :
    0.58 * (S.card - (deficit S A + S.card * log 2) / (-log u))
      - 2.2 * ((deficit S A + S.card * (log 2 + t ^ 2 * nsq w (A ∩ Q) / 2)) / (t * r)) ≤ loss S (A \ Q) v := by
  classical
  have U0 : 0 < -log u := by linarith [log_neg u0 u1]
  have fs : ∀ x, fld w A x = fld w (A \ Q) x + fld w (A ∩ Q) x := fun x => by
    unfold fld; exact sum_split _ A Q
  have known : (A \ Q) \ B ∪ B = A \ Q := sdiff_union_of_subset hB
  have h1 := rare S w (R := (A \ Q) \ B) (B := B) sdiff_disjoint θ r u u0 u1.le hu
  rw [known] at h1
  have d1 := bdef_le_deficit S (R := (A \ Q) \ B) (B := B) (A := A) sdiff_disjoint (by rw [known]; exact sdiff_subset)
  have h2 := hidden_small S w (R := A \ Q) (B := A ∩ Q) (disjoint_sdiff_inter A Q) t
  have d2 := bdef_le_deficit S (R := A \ Q) (B := A ∩ Q) (A := A) (disjoint_sdiff_inter A Q)
    (union_subset sdiff_subset inter_subset_left)
  have p := predict S (R := A \ Q) (v := v) (fun h => hv (mem_sdiff.1 h).1)
    (fun x => ¬ |fld w (A \ Q) x - θ| ≤ r) (fun x => decide (θ < fld w (A \ Q) x))
    (fun x y h => by simp only [fld_congr w h]) (fun x y h => by simp only [fld_congr w h])
  have e1 : ∑ x ∈ S, (if ¬ |fld w (A \ Q) x - θ| ≤ r then (1:ℝ) else 0)
      = S.card - ∑ x ∈ S, (if |fld w (A \ Q) x - θ| ≤ r then (1:ℝ) else 0) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib, card_eq_sum_ones]; push_cast
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> norm_num
  have e2 : ∑ x ∈ S, (if (¬ |fld w (A \ Q) x - θ| ≤ r) ∧ x v ≠ decide (θ < fld w (A \ Q) x) then (1:ℝ) else 0)
      ≤ (∑ x ∈ S, |fld w (A ∩ Q) x|) / r := by
    rw [sum_div]; refine sum_le_sum fun x hx => ?_
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      rw [one_le_div r0]
      push Not at h1
      have hh := hS x hx; rw [fs] at hh
      by_contra h3; push Not at h3
      rw [abs_lt] at h3; rw [lt_abs] at h1
      apply h2
      rcases h1 with h1 | h1
      · have : x v = true := hh.2 (by linarith [h3.1])
        rw [this]; symm; exact decide_eq_true (by linarith)
      · have : ¬ x v = true := fun q => by have := hh.1 q; linarith [h3.2]
        rw [Bool.not_eq_true] at this; rw [this]; symm; exact decide_eq_false (by linarith)
    · positivity
  rw [e1] at p
  have h1' : ∑ x ∈ S, (if |fld w (A \ Q) x - θ| ≤ r then (1:ℝ) else 0) ≤ (deficit S A + S.card * log 2) / (-log u) := by
    rw [le_div_iff₀ U0]; linarith
  have h2' : (∑ x ∈ S, |fld w (A ∩ Q) x|) / r ≤ (deficit S A + S.card * (log 2 + t ^ 2 * nsq w (A ∩ Q) / 2)) / (t * r) := by
    rw [div_le_div_iff₀ r0 (mul_pos t0 r0)]
    have : t * ∑ x ∈ S, |fld w (A ∩ Q) x| ≤ deficit S A + S.card * (log 2 + t ^ 2 * nsq w (A ∩ Q) / 2) := by linarith
    nlinarith
  linarith

set_option maxHeartbeats 1600000 in
lemma sharp_det (S : Finset (V n)) (w : Fin n → ℝ) (θ : ℝ) (A : Finset (Fin n)) (v : Fin n)
    (hv : v ∉ A) (hS : ∀ x ∈ S, x v = true ↔ θ < fld w A x) (Q H : Finset (Fin n)) (hH : H ⊆ A) (hHQ : H ∩ Q = ∅)
    (top : ∀ i ∈ H, ∀ j ∈ A \ H, |w j| ≤ |w i|) (m : ℕ) (m0 : 0 < m) (hm : (A \ H).Nonempty → H.card = m)
    (ε Λ β : ℝ) (e0 : 0 < ε) (e1 : ε < 1/2) (β0 : 0 ≤ β) (hΛ : 4 * log 2 / ε ≤ Λ)
    (N1 : (22 / ε * √Λ + 1) / √m ≤ exp (-((1/2 - ε/2) * Λ)))
    (N2 : 2 * ((√(1 + β / (2 * (22 / ε * √Λ) ^ 2)))⁻¹ + 1.5 * exp (-((22 / ε * √Λ) ^ 2 / 4))) ≤ exp (-((1/2 - ε/2) * Λ)))
    (hV : (β + 1) * nsq w ((A \ H) ∩ Q) ≤ nsq w (A \ H))
    (hD : deficit S A ≤ (1/2 - ε) * Λ * S.card) :
    0.1 * ε * S.card ≤ loss S (A \ Q) v := by
  classical
  have l2p : 0 < log 2 := log_pos one_lt_two
  have N0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  have Λ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have eΛ : 4 * log 2 ≤ ε * Λ := by rwa [div_le_iff₀ e0, mul_comm Λ] at hΛ
  have TT : A ∩ Q = (A \ H) ∩ Q := by
    ext i; simp only [mem_inter, mem_sdiff]
    refine ⟨fun h => ⟨⟨h.1, fun k => ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have : i ∈ H ∩ Q := mem_inter.2 ⟨k, h.2⟩
    rw [hHQ] at this; exact absurd this (notMem_empty _)
  rcases (nsq_nonneg w (A ∩ Q)).eq_or_lt with z | σp
  · have w0 : ∀ i ∈ A ∩ Q, w i = 0 := fun i hi => by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).1 z.symm i hi
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have fs : ∀ x, fld w A x = fld w (A \ Q) x := fun x => by
      have : fld w A x = fld w (A \ Q) x + fld w (A ∩ Q) x := by
        unfold fld; exact sum_split _ A Q
      rw [this]; unfold fld; rw [sum_eq_zero (s := A ∩ Q) fun i hi => by rw [w0 i hi, zero_mul], add_zero]
    have := determined S w θ (A \ Q) v (fun h => hv (mem_sdiff.1 h).1) fun x hx => by rw [hS x hx, fs]
    refine le_trans ?_ this; nlinarith
  set σ := √(nsq w (A ∩ Q)) with hσ
  have s0 : 0 < σ := sqrt_pos.2 σp
  have s2 : σ ^ 2 = nsq w (A ∩ Q) := sq_sqrt σp.le
  have sΛ : 0 < √Λ := sqrt_pos.2 Λ0
  have sΛ2 : √Λ ^ 2 = Λ := sq_sqrt Λ0.le
  set G := 22 / ε * √Λ with hG
  have G0 : 0 < G := by positivity
  set u := exp (-((1/2 - ε/2) * Λ)) with hu
  have hne : (A \ H).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    rw [TT, h, empty_inter] at σp; simp [nsq] at σp
  have hcard := hm hne
  have big : ∃ B ⊆ A \ Q, ∀ c', ∑ y : V n, (if |c' + fld w B y| ≤ G * σ then (1:ℝ) else 0) ≤ 2 ^ n * u := by
    by_cases hc : ∀ i ∈ H, σ ≤ |w i|
    · refine ⟨H, fun i hi => mem_sdiff.2 ⟨hH hi, fun q => ?_⟩, fun c' => ?_⟩
      · have : i ∈ H ∩ Q := mem_inter.2 ⟨hi, q⟩
        rw [hHQ] at this; exact absurd this (notMem_empty _)
      · refine (lo_big w H (by omega) σ hc s0 (G * σ) (by positivity) c').trans ?_
        rw [mul_div_cancel_right₀ _ s0.ne', hcard]
        exact mul_le_mul_of_nonneg_left N1 (by positivity)
    · push Not at hc
      obtain ⟨i, hi, his⟩ := hc
      refine ⟨(A \ H) \ Q, sdiff_subset_sdiff sdiff_subset subset_rfl, fun c' => ?_⟩
      refine (gauss_small w ((A \ H) \ Q) σ G s0 G0 (fun j hj => (top i hi j (mem_sdiff.1 hj).1).trans his.le) c').trans ?_
      refine mul_le_mul_of_nonneg_left (le_trans ?_ N2) (by positivity)
      have q : β * σ ^ 2 ≤ nsq w ((A \ H) \ Q) := by
        have : nsq w (A \ H) = nsq w ((A \ H) \ Q) + nsq w ((A \ H) ∩ Q) := by
          unfold nsq; exact sum_split _ (A \ H) Q
        rw [s2, TT]; linarith
      have q2 : β / (2 * G ^ 2) ≤ nsq w ((A \ H) \ Q) / (2 * (G * σ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ 2 * G ^ 2 := by positivity
        nlinarith
      gcongr
  obtain ⟨B, hB, hBu⟩ := big
  have ex0 : 0 < (1/2 - ε/2) * Λ := mul_pos (by linarith) Λ0
  have c := core S w θ A v hv hS Q B hB (G * σ) u (√Λ / σ) (by positivity) (by positivity) (exp_pos _)
    (by rw [hu, exp_lt_one_iff]; linarith) hBu
  refine le_trans ?_ c
  have lu : -log u = (1/2 - ε/2) * Λ := by rw [hu, log_exp]; ring
  have e3 : √Λ / σ * (G * σ) = 22 / ε * Λ := by rw [hG]; field_simp; rw [sΛ2]
  have e4 : (√Λ / σ) ^ 2 * nsq w (A ∩ Q) = Λ := by rw [← s2]; field_simp; exact sΛ2
  rw [lu, e3, e4]
  have a1 : (deficit S A + S.card * log 2) / ((1/2 - ε/2) * Λ) ≤ (1 - ε/2) * S.card := by
    rw [div_le_iff₀ ex0]
    have : (1/2 - ε) * Λ + log 2 ≤ (1 - ε/2) * ((1/2 - ε/2) * Λ) := by nlinarith
    nlinarith
  have a2 : (deficit S A + S.card * (log 2 + Λ / 2)) / (22 / ε * Λ) ≤ ε / 22 * S.card := by
    rw [div_le_iff₀ (by positivity)]
    have : ε / 22 * S.card * (22 / ε * Λ) = Λ * S.card := by field_simp
    rw [this]; nlinarith
  nlinarith

lemma top_exists (w : Fin n → ℝ) (A : Finset (Fin n)) (m : ℕ) :
    ∃ H ⊆ A, H.card ≤ m ∧ ((A \ H).Nonempty → H.card = m) ∧ ∀ i ∈ H, ∀ j ∈ A \ H, |w j| ≤ |w i| := by
  classical
  induction m with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨H, h1, h2, h3, h4⟩ := ih
    rcases (A \ H).eq_empty_or_nonempty with h | h
    · exact ⟨H, h1, by omega, fun k => by rw [h] at k; exact absurd k (by simp), h4⟩
    · obtain ⟨i, hi, him⟩ := exists_max_image (A \ H) (fun i => |w i|) h
      have hi' := mem_sdiff.1 hi
      have hc : (insert i H).card = m + 1 := by rw [card_insert_of_notMem hi'.2, h3 h]
      refine ⟨insert i H, insert_subset hi'.1 h1, hc.le, fun _ => hc, fun a ha j hj => ?_⟩
      have hj' := mem_sdiff.1 hj
      have hj2 : j ∈ A \ H := mem_sdiff.2 ⟨hj'.1, fun q => hj'.2 (mem_insert_of_mem q)⟩
      rcases mem_insert.1 ha with rfl | ha
      · exact him j hj2
      · exact h4 a ha j hj2

lemma card_avg (M : ℕ) [NeZero M] (H : Finset (Fin n)) :
    ∑ ω : Om n 1 M, ((H ∩ lev 1 ω).card : ℝ) = H.card * ((Fintype.card (Om n 1 M) : ℕ) / M) := by
  have M0 : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have e : ∀ ω : Om n 1 M, ((H ∩ lev 1 ω).card : ℝ) = ∑ u ∈ H, 1 * (if u ∈ lev 1 ω then (1:ℝ) else 0) := by
    intro ω; simp only [one_mul]; rw [sum_boole, filter_mem_eq_inter]
  simp only [e]; rw [sum_comm]
  have t : ∀ u ∈ H, ∑ ω : Om n 1 M, 1 * (if u ∈ lev 1 ω then (1:ℝ) else 0) = (Fintype.card (Om n 1 M) : ℕ) / M := by
    intro u _
    have := thin (K := 1) (M := M) (fun _ => (1:ℝ)) u 0 (fun _ _ _ _ => rfl) 1 (by norm_num)
    simp only [zero_add, lev_zero, mem_univ, if_true, mul_one, pow_one, sum_const, card_univ, nsmul_eq_mul] at this
    rw [eq_div_iff M0.ne', mul_comm]; exact this
  rw [sum_congr rfl t]; simp

/-- The sharp local lemma, averaged over the hidden set. -/
lemma sharp_avg (S : Finset (V n)) (w : Fin n → ℝ) (θ : ℝ) (A : Finset (Fin n)) (v : Fin n)
    (hv : v ∉ A) (hS : ∀ x ∈ S, x v = true ↔ θ < fld w A x) (M : ℕ) [NeZero M] (M8 : 8 ≤ M)
    (ε Λ : ℝ) (e0 : 0 < ε) (e1 : ε < 1/2) (hΛ : 4 * log 2 / ε ≤ Λ)
    (N1 : (22 / ε * √Λ + 1) / √((M/4 : ℕ):ℝ) ≤ exp (-((1/2 - ε/2) * Λ)))
    (N2 : 2 * ((√(1 + ((M:ℝ)/4 - 1) / (2 * (22 / ε * √Λ) ^ 2)))⁻¹ + 1.5 * exp (-((22 / ε * √Λ) ^ 2 / 4))) ≤ exp (-((1/2 - ε/2) * Λ)))
    (hD : deficit S A ≤ (1/2 - ε) * Λ * S.card) :
    0.05 * ε * S.card * (Fintype.card (Om n 1 M) : ℕ) ≤ ∑ ω : Om n 1 M, loss S (A \ lev 1 ω) v := by
  classical
  obtain ⟨H, h1, h2, h3, h4⟩ := top_exists w A (M/4)
  have M8' : (8:ℝ) ≤ M := by exact_mod_cast M8
  set C : ℝ := ((Fintype.card (Om n 1 M) : ℕ) : ℝ) with hC
  have C0 : 0 ≤ C := Nat.cast_nonneg _
  have N0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  set f : ℝ := 0.1 * ε * S.card with hf
  have f0 : 0 ≤ f := by positivity
  have pt : ∀ ω : Om n 1 M, f * (1 - (H ∩ lev 1 ω).card - (M:ℝ)/4 * (nsq w ((A \ H) ∩ lev 1 ω) / nsq w (A \ H)))
      ≤ loss S (A \ lev 1 ω) v := by
    intro ω
    have L0 := loss_nonneg S (A \ lev 1 ω) v
    have r0 : 0 ≤ nsq w ((A \ H) ∩ lev 1 ω) / nsq w (A \ H) := div_nonneg (nsq_nonneg _ _) (nsq_nonneg _ _)
    have r0' : 0 ≤ (M:ℝ)/4 * (nsq w ((A \ H) ∩ lev 1 ω) / nsq w (A \ H)) := by positivity
    rcases (H ∩ lev 1 ω).eq_empty_or_nonempty with h | h
    · by_cases hV : ((M:ℝ)/4 - 1 + 1) * nsq w ((A \ H) ∩ lev 1 ω) ≤ nsq w (A \ H)
      · have := sharp_det S w θ A v hv hS (lev 1 ω) H h1 h h4 (M/4) (by omega) h3 ε Λ ((M:ℝ)/4 - 1) e0 e1 (by linarith) hΛ N1 N2 hV hD
        refine le_trans ?_ this
        rw [h]; simp only [card_empty, Nat.cast_zero, sub_zero]; nlinarith
      · push Not at hV
        have mono : nsq w ((A \ H) ∩ lev 1 ω) ≤ nsq w (A \ H) := nsq_mono w inter_subset_left
        have Vp : 0 < nsq w (A \ H) := by
          rcases (nsq_nonneg w (A \ H)).eq_or_lt with z | z
          · have := nsq_nonneg w ((A \ H) ∩ lev 1 ω)
            have z2 : nsq w ((A \ H) ∩ lev 1 ω) = 0 := by linarith
            rw [z2, ← z] at hV; simp at hV
          · exact z
        have : 1 ≤ (M:ℝ)/4 * (nsq w ((A \ H) ∩ lev 1 ω) / nsq w (A \ H)) := by
          rw [← mul_div_assoc, one_le_div Vp]; linarith
        rw [h]; simp only [card_empty, Nat.cast_zero]; nlinarith
    · have : (1:ℝ) ≤ (H ∩ lev 1 ω).card := by exact_mod_cast h.card_pos
      nlinarith
  refine le_trans ?_ (sum_le_sum fun ω _ => pt ω)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, card_avg, ← mul_sum]
  have r := ratio_le (K := 1) (M := M) w (A \ H) 0 1 (by norm_num)
  simp only [zero_add, lev_zero, inter_univ, pow_one] at r
  have hh : (H.card : ℝ) * (C / M) ≤ C / 4 := by
    have : (H.card : ℝ) ≤ M / 4 := by
      have : (4 * H.card : ℕ) ≤ M := by omega
      have : (4:ℝ) * H.card ≤ M := by exact_mod_cast this
      linarith
    calc _ ≤ (M:ℝ)/4 * (C / M) := by gcongr
      _ = _ := by field_simp
  have c1 : ∑ _ω : Om n 1 M, (1:ℝ) = C := by simp [hC]
  rw [c1, ← hC]
  have : C / 2 ≤ C - H.card * (C / M) - (M:ℝ)/4 * ∑ ω : Om n 1 M, nsq w ((A \ H) ∩ lev 1 ω) / nsq w (A \ H) := by linarith
  calc _ = f * (C / 2) := by rw [hf]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this f0

/-- One neuron: large deficit or large loss. -/
lemma sharp_vertex (S : Finset (V n)) (w : Fin n → ℝ) (θ : ℝ) (A : Finset (Fin n)) (v : Fin n)
    (hv : v ∉ A) (hS : ∀ x ∈ S, x v = true ↔ θ < fld w A x) (M : ℕ) [NeZero M] (M8 : 8 ≤ M)
    (ε Λ : ℝ) (e0 : 0 < ε) (e1 : ε < 1/2) (hΛ : 4 * log 2 / ε ≤ Λ)
    (N1 : (22 / ε * √Λ + 1) / √((M/4 : ℕ):ℝ) ≤ exp (-((1/2 - ε/2) * Λ)))
    (N2 : 2 * ((√(1 + ((M:ℝ)/4 - 1) / (2 * (22 / ε * √Λ) ^ 2)))⁻¹ + 1.5 * exp (-((22 / ε * √Λ) ^ 2 / 4))) ≤ exp (-((1/2 - ε/2) * Λ))) :
    (1/2 - ε) * Λ * S.card ≤ deficit S A + 10 / ε * Λ / ((Fintype.card (Om n 1 M) : ℕ) : ℝ) * ∑ ω : Om n 1 M, loss S (A \ lev 1 ω) v := by
  have Λ0 : 0 < Λ := lt_of_lt_of_le (by have := log_pos one_lt_two; positivity) hΛ
  set C : ℝ := ((Fintype.card (Om n 1 M) : ℕ) : ℝ) with hC
  have Cp : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  have N0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  have l0 : 0 ≤ ∑ ω : Om n 1 M, loss S (A \ lev 1 ω) v := sum_nonneg fun _ _ => loss_nonneg _ _ _
  by_cases h : deficit S A ≤ (1/2 - ε) * Λ * S.card
  · have s := sharp_avg S w θ A v hv hS M M8 ε Λ e0 e1 hΛ N1 N2 h
    have dn : 0 ≤ deficit S A := by
      have := bdef_le_deficit S (R := ∅) (B := ∅) (A := A) (disjoint_empty_left _) (by simp)
      exact (bdef_nonneg S (disjoint_empty_left _)).trans this
    have := mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 10 / ε * Λ / C)
    have e : 10 / ε * Λ / C * (0.05 * ε * S.card * C) = 1/2 * Λ * S.card := by field_simp; ring
    rw [← hC, e] at this
    nlinarith [mul_nonneg (mul_nonneg e0.le Λ0.le) N0]
  · push Not at h
    have : 0 ≤ 10 / ε * Λ / C * ∑ ω : Om n 1 M, loss S (A \ lev 1 ω) v := by positivity
    linarith

theorem sharp_bound (S : Finset (V n)) (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) (A : Fin n → Finset (Fin n))
    (hA : ∀ v, v ∉ A v) (hS : ∀ x ∈ S, ∀ v, x v = true ↔ θ v < fld (w v) (A v) x)
    (d : ℕ) (hd : ∀ u, (univ.filter fun v => u ∈ A v).card ≤ d) (M : ℕ) (M8 : 8 ≤ M)
    (ε Λ : ℝ) (e0 : 0 < ε) (e1 : ε < 1/2) (hΛ : 4 * log 2 / ε ≤ Λ)
    (N1 : (22 / ε * √Λ + 1) / √((M/4 : ℕ):ℝ) ≤ exp (-((1/2 - ε/2) * Λ)))
    (N2 : 2 * ((√(1 + ((M:ℝ)/4 - 1) / (2 * (22 / ε * √Λ) ^ 2)))⁻¹ + 1.5 * exp (-((22 / ε * √Λ) ^ 2 / 4))) ≤ exp (-((1/2 - ε/2) * Λ))) :
    (1/2 - ε) * Λ * S.card * n ≤ (d + 10 / ε * Λ * M) * total S := by
  have : NeZero M := ⟨by omega⟩
  have Λ0 : 0 < Λ := lt_of_lt_of_le (by have := log_pos one_lt_two; positivity) hΛ
  set C : ℝ := ((Fintype.card (Om n 1 M) : ℕ) : ℝ) with hC
  have Cp : 0 < C := by rw [hC]; exact_mod_cast Fintype.card_pos
  have N0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  have up := loss_avg (K := 1) (M := M) S A hA 1 le_rfl
  have dp := sum_deficit_le S A d hd
  have one := fun v => sharp_vertex S (w v) (θ v) (A v) v (hA v) (fun x hx => hS x hx v) M M8 ε Λ e0 e1 hΛ N1 N2
  rw [← hC] at one
  have s := sum_le_sum fun v (_ : v ∈ univ) => one v
  rw [sum_add_distrib, ← mul_sum univ (fun v => ∑ ω : Om n 1 M, loss S (A v \ lev 1 ω) v)] at s
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_one] at s up
  have u2 := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 10 / ε * Λ / C)
  have e : 10 / ε * Λ / C * (M * (C * total S)) = 10 / ε * Λ * M * total S := by field_simp
  rw [← hC, e] at u2
  linarith

end Sparse
