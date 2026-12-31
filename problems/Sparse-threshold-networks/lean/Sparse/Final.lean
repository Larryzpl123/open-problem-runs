import Sparse.Sharp

/-!
# The largest number of fixed points for large `d`

`sharp_upper`: at most `2 ^ (n (1 - (1/2 - ε) log₂ d / d))` if every neuron sends output to at most `d` neurons.
`clique_lower`: disjoint cliques have at least `2 ^ (n (1 - (1/2 + ε) log₂ d / d))`.
-/

open Finset BigOperators Real Filter

namespace Sparse

set_option linter.deprecated false
set_option linter.unusedSectionVars false

variable {n : ℕ}

lemma eventually_num (ε : ℝ) (e0 : 0 < ε) (e1 : ε < 1/2) : ∀ᶠ M : ℕ in atTop, 8 ≤ M ∧ 4 * log 2 / ε ≤ log M ∧
    (22 / ε * √(log M) + 1) / √((M/4 : ℕ):ℝ) ≤ exp (-((1/2 - ε/2) * log M)) ∧
    2 * ((√(1 + ((M:ℝ)/4 - 1) / (2 * (22 / ε * √(log M)) ^ 2)))⁻¹ + 1.5 * exp (-((22 / ε * √(log M)) ^ 2 / 4)))
      ≤ exp (-((1/2 - ε/2) * log M)) := by
  set K := 22 / ε with hK
  have K44 : 44 ≤ K := by rw [hK, le_div_iff₀ e0]; linarith
  have r0 : 0 < ε / 2 := by linarith
  have o1 : (fun x : ℝ => 8 * K * log x + (8 * K + 3)) =o[atTop] fun x : ℝ => x ^ (ε/2) := by
    refine ((isLittleO_log_rpow_atTop r0).const_mul_left _).add ?_
    exact Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop r0)))
  have E := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (o1.bound one_pos)
  have E2 := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4 * log 2 / ε)
  filter_upwards [E, E2, eventually_ge_atTop 8] with M h h2 M8
  have M8' : (8:ℝ) ≤ M := by exact_mod_cast M8
  have Mp : (0:ℝ) < M := by linarith
  simp only [Function.comp] at h2
  refine ⟨M8, h2, ?_⟩
  set Λ := log (M:ℝ) with hΛ
  have Λ0 : 0 < Λ := log_pos (by linarith)
  have P0 : (0:ℝ) < (M:ℝ) ^ (ε/2) := rpow_pos_of_pos Mp _
  have h' : 8 * K * Λ + (8 * K + 3) ≤ (M:ℝ) ^ (ε/2) := by
    rw [one_mul, norm_eq_abs, norm_eq_abs, abs_of_pos P0] at h; exact (le_abs_self _).trans h
  set s := √Λ with hs
  have s0 : 0 < s := sqrt_pos.2 Λ0
  have s2 : s ^ 2 = Λ := sq_sqrt Λ0.le
  have sle : s ≤ Λ + 1 := by nlinarith [sq_nonneg (s - 1)]
  have Ks : 8 * (K * s) + 3 ≤ (M:ℝ) ^ (ε/2) := by nlinarith
  have q0 : 0 < √(M:ℝ) := sqrt_pos.2 Mp
  have q2 : √(M:ℝ) ^ 2 = M := sq_sqrt Mp.le
  have eq : √(M:ℝ) = exp (Λ / 2) := by rw [sqrt_eq_rpow, rpow_def_of_pos Mp]; congr 1; ring
  have eu : exp (-((1/2 - ε/2) * Λ)) = (M:ℝ) ^ (ε/2) / √(M:ℝ) := by
    rw [eq, rpow_def_of_pos Mp, ← exp_sub]; congr 1; rw [← hΛ]; ring
  rw [eu]
  constructor
  · have m1 : (0:ℝ) < ((M/4 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < M/4)
    have m2 : (M:ℝ) ≤ 9 * ((M/4 : ℕ):ℝ) := by exact_mod_cast (by omega : M ≤ 9 * (M/4))
    have m3 : √(M:ℝ) ≤ 3 * √((M/4 : ℕ):ℝ) := by
      rw [show (3:ℝ) = √9 by rw [show (9:ℝ) = 3 ^ 2 by norm_num]; exact (sqrt_sq (by norm_num)).symm, ← sqrt_mul (by norm_num)]
      exact sqrt_le_sqrt m2
    rw [div_le_div_iff₀ (sqrt_pos.2 m1) q0]
    have := sqrt_pos.2 m1
    have KK : 0 < K * s := by positivity
    nlinarith
  · have KK : 0 < K * s := by positivity
    have a1 : (√(1 + ((M:ℝ)/4 - 1) / (2 * (K * s) ^ 2)))⁻¹ ≤ 4 * (K * s) / √(M:ℝ) := by
      rw [← inv_div (√(M:ℝ)) (4 * (K * s))]
      refine inv_anti₀ (by positivity) (le_sqrt_of_sq_le ?_)
      rw [div_pow, q2, mul_pow]
      have : (M:ℝ) / (4 ^ 2 * (K * s) ^ 2) ≤ ((M:ℝ)/4 - 1) / (2 * (K * s) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < (K * s) ^ 2 := by positivity
        nlinarith
      linarith
    have a2 : exp (-((K * s) ^ 2 / 4)) ≤ 1 / √(M:ℝ) := by
      rw [eq, one_div, ← exp_neg]; refine exp_le_exp.2 ?_
      rw [mul_pow, s2]
      have : 2 * Λ ≤ K ^ 2 * Λ := mul_le_mul_of_nonneg_right (by nlinarith) Λ0.le
      linarith
    calc _ ≤ 2 * (4 * (K * s) / √(M:ℝ) + 1.5 * (1 / √(M:ℝ))) := by gcongr
      _ = (8 * (K * s) + 3) / √(M:ℝ) := by ring
      _ ≤ _ := by gcongr

/-- **Sharp upper bound.** For every `ε > 0` and all large `d`: a network of `n` threshold neurons without
self-loops in which every neuron sends output to at most `d` neurons has at most
`2 ^ (n (1 - (1/2 - ε) log₂ d / d))` fixed points. -/
theorem sharp_upper (ε : ℝ) (e0 : 0 < ε) : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    (A : Fin n → Finset (Fin n)), (∀ v, v ∉ A v) → (∀ u, (univ.filter fun v => u ∈ A v).card ≤ d) →
    (Nat.card {x : V n // IsFixed w θ A x} : ℝ) ≤ 2 ^ ((n:ℝ) * (1 - (1/2 - ε) * logb 2 d / d)) := by
  classical
  set δ := min (ε/2) (1/4) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have δ1 : δ < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have δε : 2 * δ ≤ ε := by have := min_le_left (ε/2) (1/4 : ℝ); linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (eventually_num δ δ0 δ1)
  have o1 : (fun x : ℝ => 20 / δ ^ 2 * log x) =o[atTop] fun x : ℝ => x ^ δ := (isLittleO_log_rpow_atTop δ0).const_mul_left _
  have E1 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (o1.bound one_pos)
  have E2 := ((tendsto_rpow_atTop (by linarith : 0 < 1 - δ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max (M₀:ℝ) 1)
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 ((E1.and E2).and (eventually_ge_atTop 2))
  refine ⟨d₀, fun d hd n w θ A hA hout => ?_⟩
  obtain ⟨⟨h1, h2⟩, d2⟩ := hd₀ d hd
  simp only [Function.comp] at h2
  have dp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have d2' : (1:ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have ld : 0 < log d := log_pos d2'
  set y := (d:ℝ) ^ (1 - δ) with hy
  have y1 : 1 ≤ y := (le_max_right _ _).trans h2
  have yd : y ≤ d := by
    calc y ≤ (d:ℝ) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le d1 (by linarith)
      _ = d := rpow_one _
  set M := ⌈y⌉₊ with hM
  have MM : M₀ ≤ M := by
    have : (M₀:ℝ) ≤ M := ((le_max_left _ _).trans h2).trans (Nat.le_ceil y)
    exact_mod_cast this
  have My : y ≤ M := Nat.le_ceil y
  have My2 : (M:ℝ) ≤ 2 * y := by have := Nat.ceil_lt_add_one (by linarith : 0 ≤ y); linarith
  have Md : (M:ℝ) ≤ d := by exact_mod_cast Nat.ceil_le.2 yd
  obtain ⟨M8, hΛ, N1, N2⟩ := hM₀ M MM
  have Mp : (0:ℝ) < M := by linarith
  have Λ1 : (1 - δ) * log d ≤ log M := by
    rw [← log_rpow dp]; exact log_le_log (by positivity) My
  have Λ2 : log M ≤ log d := log_le_log Mp Md
  have small : 10 / δ * log M * M ≤ δ * d := by
    have p0 : (0:ℝ) < (d:ℝ) ^ δ := rpow_pos_of_pos dp _
    have h3 : 20 / δ ^ 2 * log d ≤ (d:ℝ) ^ δ := by
      rw [one_mul, norm_eq_abs, norm_eq_abs, abs_of_pos p0] at h1; exact (le_abs_self _).trans h1
    have h4 : (d:ℝ) ^ δ * y = d := by rw [hy, ← rpow_add dp]; simp
    calc 10 / δ * log M * M ≤ 10 / δ * log d * (2 * y) := by gcongr
      _ = δ * (20 / δ ^ 2 * log d) * y := by field_simp; ring
      _ ≤ δ * (d:ℝ) ^ δ * y := by gcongr
      _ = δ * d := by rw [mul_assoc, h4]
  set S : Finset (V n) := univ.filter (IsFixed w θ A) with hSd
  have cS : Nat.card {x : V n // IsFixed w θ A x} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [cS]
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
  have B := sharp_bound S w _ A hA hS d hout M M8 δ (log M) δ0 δ1 hΛ N1 N2
  have T : total S = S.card * (n * log 2 - log S.card) := by unfold total; ring
  have tn : 0 ≤ n * log 2 - log S.card := by
    have := total_nonneg S; rw [T] at this; exact nonneg_of_mul_nonneg_right this Np
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have B2 : (1/2 - δ) * log M * n ≤ ((1 + δ) * d) * (n * log 2 - log S.card) := by
    refine le_of_mul_le_mul_left ?_ Np
    calc _ = (1/2 - δ) * log M * S.card * n := by ring
      _ ≤ _ := B
      _ ≤ ((1 + δ) * d) * total S := mul_le_mul_of_nonneg_right (by linarith) (total_nonneg S)
      _ = _ := by rw [T]; ring
  have B3 : (1/2 - ε) * log d * n ≤ d * (n * log 2 - log S.card) := by
    have a1 : (1/2 - ε) * (1 + δ) ≤ (1/2 - δ) * (1 - δ) := by nlinarith
    have a2 : (1/2 - δ) * ((1 - δ) * log d) * n ≤ (1/2 - δ) * log M * n := by
      have : 0 ≤ 1/2 - δ := by linarith
      gcongr
    have a3 := mul_le_mul_of_nonneg_right a1 (mul_nonneg ld.le n0)
    refine le_of_mul_le_mul_left (a := 1 + δ) ?_ (by linarith)
    nlinarith
  have l2p : 0 < log 2 := log_pos one_lt_two
  have e : (S.card : ℝ) = 2 ^ (log S.card / log 2) := by
    rw [rpow_def_of_pos two_pos, mul_div_cancel₀ _ l2p.ne', exp_log Np]
  rw [e]; refine rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [div_le_iff₀ l2p]; unfold logb
  have e2 : (n:ℝ) * (1 - (1/2 - ε) * (log d / log 2) / d) * log 2 = n * log 2 - (1/2 - ε) * log d * n / d := by
    field_simp
  rw [e2]
  have : (1/2 - ε) * log d * n / d ≤ n * log 2 - log S.card := by rw [div_le_iff₀ dp]; linarith
  linarith

/-! ### Cliques -/

lemma cb_lower (k : ℕ) (hk : 0 < k) : 16 ^ k ≤ k.centralBinom ^ 2 * (4 * k) := by
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.centralBinom, Nat.choose]
  | succ k hk ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h2 : ((k+1) ^ 2 * k) * 16 ^ (k+1) ≤ ((k+1) ^ 2 * k) * ((k+1).centralBinom ^ 2 * (4 * (k+1))) := by
      calc ((k+1) ^ 2 * k) * 16 ^ (k+1) = 16 * (k+1) ^ 2 * k * 16 ^ k := by ring
        _ ≤ 16 * (k+1) ^ 2 * k * (k.centralBinom ^ 2 * (4 * k)) := Nat.mul_le_mul_left _ ih
        _ = (4 * k * (k+1)) * (16 * (k+1) * k * k.centralBinom ^ 2) := by ring
        _ ≤ (2*k+1) ^ 2 * (16 * (k+1) * k * k.centralBinom ^ 2) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (2 * (2*k+1) * k.centralBinom) ^ 2 * (4 * (k+1) * k) := by ring
        _ = ((k+1) * (k+1).centralBinom) ^ 2 * (4 * (k+1) * k) := by
            rw [show (k+1) * (k+1).centralBinom = 2 * (2*k+1) * k.centralBinom from h]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

lemma mid_lower (m : ℕ) (hm : 0 < m) : 4 ^ m ≤ (m.choose (m/2)) ^ 2 * (4 * m) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h := cb_lower k (by omega)
    rw [Nat.centralBinom] at h
    rw [show 2 * k / 2 = k by omega, pow_mul]; norm_num
    exact h.trans (Nat.mul_le_mul_left _ (by omega))
  · have h := cb_lower (k+1) (by omega)
    have e : (k+1).centralBinom = 2 * (2*k+1).choose k := by
      rw [Nat.centralBinom, show 2 * (k+1) = (2*k+1)+1 by ring, Nat.choose_succ_succ]
      have : (2*k+1).choose (k+1) = (2*k+1).choose k := Nat.choose_symm_half k
      rw [this]; ring
    rw [e] at h
    rw [show (2*k+1)/2 = k by omega, pow_succ 4, pow_mul]; norm_num
    rw [pow_succ 16] at h
    nlinarith [Nat.zero_le ((2*k+1).choose k ^ 2 * k)]

/-- Inputs of `v` when the neurons are split into groups of `m`: the rest of its group. -/
def grp (k m : ℕ) (v : Fin (k * m)) : Finset (Fin (k * m)) :=
  univ.filter fun u => u ≠ v ∧ (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1

/-- States in which every group has exactly `h` active neurons are fixed. -/
lemma clique_fixed (k m h : ℕ) (x : V (k * m))
    (hx : ∀ a : Fin k, (univ.filter fun b : Fin m => x (finProdFinEquiv (a, b)) = true).card = h) :
    IsFixed (fun _ _ => (-1:ℝ)) (fun _ => -(h:ℝ)) (grp k m) x := by
  classical
  intro v
  set a := (finProdFinEquiv.symm v).1 with ha
  set b := (finProdFinEquiv.symm v).2 with hb
  have hv : v = finProdFinEquiv (a, b) := (finProdFinEquiv.apply_symm_apply v).symm
  have e : ∑ u ∈ grp k m v, (-1:ℝ) * (if x u then 1 else 0) = -((h:ℝ) - if x v then 1 else 0) := by
    have t : ∑ u : Fin (k*m), (if (finProdFinEquiv.symm u).1 = a then (if x u then (1:ℝ) else 0) else 0) = h := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
      simp only [if_true]; rw [sum_boole]; exact_mod_cast hx a
    have t2 : ∑ u ∈ grp k m v, (if x u then (1:ℝ) else 0) + (if x v then 1 else 0) = h := by
      rw [← t, ← add_sum_erase univ _ (mem_univ v), add_comm]
      congr 1
      · simp [ha]
      · unfold grp; rw [sum_filter, ← sum_filter_add_sum_filter_not univ (fun u => u = v)]
        rw [sum_eq_zero (s := univ.filter fun u => u = v) (fun u hu => by simp [(mem_filter.1 hu).2]), zero_add]
        have : (univ.filter fun u : Fin (k*m) => ¬ u = v) = univ.erase v := by ext u; simp
        rw [this]; refine sum_congr rfl fun u hu => ?_
        have := (mem_erase.1 hu).1; simp [this, ha]
    rw [← mul_sum]; linarith
  rw [e]
  cases x v <;> simp

lemma clique_count (k m h : ℕ) : (m.choose h) ^ k ≤
    Nat.card {x : V (k * m) // IsFixed (fun _ _ => (-1:ℝ)) (fun _ => -(h:ℝ)) (grp k m) x} := by
  classical
  have c : Nat.card (Fin k → {s : Finset (Fin m) // s.card = h}) = (m.choose h) ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin]
  rw [← c]
  refine Nat.card_le_card_of_injective (fun f => ⟨fun v => decide ((finProdFinEquiv.symm v).2 ∈ (f (finProdFinEquiv.symm v).1).1), ?_⟩) ?_
  · refine clique_fixed k m h _ fun a => ?_
    simp only [Equiv.symm_apply_apply, decide_eq_true_eq]
    rw [filter_mem_eq_inter, univ_inter]; exact (f a).2
  · intro f g hfg
    have hfg := congrArg Subtype.val hfg
    funext a; apply Subtype.ext; ext b
    have := congrFun hfg (finProdFinEquiv (a, b))
    simpa using this

/-- **Cliques are asymptotically best.** Split `k (d+1)` neurons into groups of `d+1`, with all weights `-1` inside
a group. For large `d` there are at least `2 ^ (n (1 - (1/2 + ε) log₂ d / d))` fixed points, `n = k (d+1)`. -/
theorem clique_lower (ε : ℝ) (e0 : 0 < ε) : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ k : ℕ,
    (∀ v, v ∉ grp k (d+1) v) ∧ (∀ u v, u ∈ grp k (d+1) v ↔ v ∈ grp k (d+1) u) ∧
    (∀ u, (univ.filter fun v => u ∈ grp k (d+1) v).card ≤ d) ∧
    (2:ℝ) ^ (((k * (d+1) : ℕ):ℝ) * (1 - (1/2 + ε) * logb 2 d / d)) ≤
      Nat.card {x : V (k * (d+1)) // IsFixed (fun _ _ => (-1:ℝ)) (fun _ => -(((d+1)/2 : ℕ):ℝ)) (grp k (d+1)) x} := by
  classical
  have E := ((tendsto_logb_atTop (b := 2) one_lt_two).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (3/2/ε)
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 (E.and (eventually_ge_atTop 1))
  refine ⟨d₀, fun d hd k => ?_⟩
  obtain ⟨h1, d1⟩ := hd₀ d hd
  simp only [Function.comp] at h1
  have sym : ∀ u v, u ∈ grp k (d+1) v ↔ v ∈ grp k (d+1) u := fun u v => by
    simp only [grp, mem_filter, mem_univ, true_and]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a.symm, b.symm⟩
  refine ⟨fun v => by simp [grp], sym, fun u => ?_, ?_⟩
  · have : (univ.filter fun v => u ∈ grp k (d+1) v) = grp k (d+1) u := by ext v; simp [sym u v]
    rw [this]
    have e : insert u (grp k (d+1) u) = (univ : Finset (Fin (d+1))).image fun b => finProdFinEquiv ((finProdFinEquiv.symm u).1, b) := by
      ext v; simp only [grp, mem_insert, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h
        have hh : (finProdFinEquiv.symm v).1 = (finProdFinEquiv.symm u).1 := by
          rcases h with rfl | h
          · rfl
          · exact h.2
        exact ⟨(finProdFinEquiv.symm v).2, by rw [← hh]; exact finProdFinEquiv.apply_symm_apply v⟩
      · rintro ⟨b, rfl⟩; by_cases h : finProdFinEquiv ((finProdFinEquiv.symm u).1, b) = u
        · exact Or.inl h
        · exact Or.inr ⟨h, by simp⟩
    have c := card_image_le (s := (univ : Finset (Fin (d+1)))) (f := fun b => finProdFinEquiv ((finProdFinEquiv.symm u).1, b))
    rw [← e, card_insert_of_notMem (by simp [grp]), card_univ, Fintype.card_fin] at c
    omega
  · have c := clique_count k (d+1) ((d+1)/2)
    refine le_trans ?_ (by exact_mod_cast c : (((d+1).choose ((d+1)/2) : ℕ):ℝ) ^ k ≤ _)
    set N := (d+1).choose ((d+1)/2) with hN
    have dp : (0:ℝ) < d := by exact_mod_cast d1
    have N0 : (0:ℝ) < N := by exact_mod_cast Nat.choose_pos (by omega)
    have ml : (4:ℝ) ^ (d+1) ≤ (N:ℝ) ^ 2 * (4 * (2 * d)) := by
      have := mid_lower (d+1) (by omega)
      have h3 : N ^ 2 * (4 * (d+1)) ≤ N ^ 2 * (4 * (2*d)) := Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast this.trans h3
    have lg := logb_le_logb_of_le one_lt_two (by positivity) ml
    rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow, ← mul_assoc, logb_mul (by norm_num) dp.ne',
      show (4:ℝ) * 2 = 2 ^ 3 by norm_num, show (4:ℝ) = 2 ^ 2 by norm_num, logb_pow, logb_pow, logb_self_eq_one one_lt_two] at lg
    push_cast at lg
    have lN : (d+1:ℝ) - 3/2 - 1/2 * logb 2 d ≤ logb 2 N := by linarith
    have h1' : 3/2 ≤ ε * logb 2 d := by rwa [div_le_iff₀ e0, mul_comm] at h1
    have ld0 : 0 ≤ logb 2 (d:ℝ) := logb_nonneg one_lt_two (by exact_mod_cast d1)
    have main : (d+1:ℝ) * (1 - (1/2 + ε) * logb 2 d / d) ≤ logb 2 N := by
      refine le_trans ?_ lN
      have : (1/2 + ε) * logb 2 d ≤ (d+1:ℝ) * ((1/2 + ε) * logb 2 d / d) := by
        rw [← mul_div_assoc, le_div_iff₀ dp]
        have : 0 ≤ (1/2 + ε) * logb 2 (d:ℝ) := by positivity
        nlinarith
      nlinarith
    calc (2:ℝ) ^ (((k * (d+1) : ℕ):ℝ) * (1 - (1/2 + ε) * logb 2 d / d))
        ≤ (2:ℝ) ^ (logb 2 N * k) := by
          refine rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast
          have := mul_le_mul_of_nonneg_left main (Nat.cast_nonneg (α := ℝ) k)
          linarith
      _ = (N:ℝ) ^ k := by rw [rpow_mul two_pos.le, rpow_logb two_pos (by norm_num) N0, rpow_natCast]

end Sparse
