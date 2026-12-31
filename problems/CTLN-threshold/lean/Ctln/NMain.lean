import Ctln.NBad
import Ctln.TriMain
/-! `q*(n) ≥ n / (214 log₂ n)` for all `n ≥ 40976`. -/
namespace CTLN.NGraph
open Finset CTLN.NSum

variable {k e ℓ H : ℕ}

lemma NN_mulVec (u : V k e → ℝ) (a : V k e) : (NN k e ℓ).mulVec u a = rs ℓ u a := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun b _ => ?_
  rw [wt_eq, NN]; split_ifs <;> simp

lemma card_V (hk : 0 < k) : Fintype.card (V k e) = 5*2^(k+1) + 16 + e := by
  have h := tot_cls (k := k) (e := e) (1:ℝ) 1 0 1 1 hk
  have h1 : ∀ w : V k e, cls (1:ℝ) 1 0 1 1 w = 1 := by
    rintro (x | b | q | q | q) <;> simp [cls]
  simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have : (Fintype.card (V k e) : ℝ) = ((5*2^(k+1) + 16 + e : ℕ) : ℝ) := by
    rw [h]; push_cast; rw [pow_succ]; ring
  exact_mod_cast this

lemma cube_le (hk : 12 ≤ k) : 4*k^3 ≤ 2^(k+1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 (n+1)]
    have h1 : 12*n^2 ≤ n^3 := by rw [pow_succ n 2, mul_comm]; exact Nat.mul_le_mul_left _ hn
    have h2 : 12*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
    nlinarith

lemma six_le {x : ℝ} {n : ℕ} (hx : 0 < x) (h : 1.8*(1+x) ≤ n*x) : 6 ≤ (1+x)^n := by
  have h1 : Real.exp (x/(1+x)) ≤ 1 + x := by
    have h2 := Real.add_one_le_exp (-(x/(1+x)))
    have h3 : -(x/(1+x)) + 1 = (1+x)⁻¹ := by field_simp; ring
    rw [h3, Real.exp_neg] at h2
    exact (inv_le_inv₀ (by positivity) (Real.exp_pos _)).1 h2
  have h4 : Real.exp 1.8 ≤ (1+x)^n := by
    calc Real.exp 1.8 ≤ Real.exp (n*(x/(1+x))) := by
          apply Real.exp_le_exp.2; rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; exact h
      _ = Real.exp (x/(1+x))^n := by rw [← Real.exp_nat_mul]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
  refine le_trans ?_ h4
  have h5 : Real.exp 1.8 ^ 5 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h6 : (2.718:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h7 : (6:ℝ)^5 ≤ Real.exp 1.8 ^ 5 := by
    rw [h5]; refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h6 9); norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le h7

set_option maxHeartbeats 1000000 in
/-- the bound for one `k` -/
theorem step {n : ℕ} (hk : 12 ≤ k) (h1 : 5*2^(k+1) + 16 ≤ n) (h2 : n ≤ 10*2^(k+1) + 16) :
    3*2^(k+1)/(64*((k:ℝ)-1)) - 1 ≤ qstar n := by
  classical
  obtain ⟨e, rfl⟩ : ∃ e, n = 5*2^(k+1) + 16 + e := ⟨n - (5*2^(k+1)+16), by omega⟩
  have hk0 : 0 < k := by omega
  have hkr : (12:ℝ) ≤ k := by exact_mod_cast hk
  have hMn := cube_le hk
  have hMr : 4*(k:ℝ)^3 ≤ 2^(k+1) := by exact_mod_cast hMn
  have her : (e:ℝ) ≤ 5*2^(k+1) := by
    have : e ≤ 5*2^(k+1) := by omega
    exact_mod_cast this
  -- the number of hubs
  set s := Nat.log 2 (8*(k-1)) with hs
  have s1 : 2^s ≤ 8*(k-1) := Nat.pow_log_le_self 2 (by omega)
  have s2 : 8*(k-1) < 2^(s+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hsk : s < k+1 := by
    have h144 : 144*k ≤ k^3 := by
      calc 144*k = 12*12*k := by ring
        _ ≤ k*k*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hk)
        _ = k^3 := by ring
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
  have hH : 2^(k+1) = 2^(k+1-s) * 2^s := by rw [← pow_add]; congr 1; omega
  have hℓ : 2 ≤ 2^(k+1-s) := by
    calc 2 = 2^1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hkc : ((k-1 : ℕ) : ℝ) = (k:ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have hH2 : ((2^s : ℕ) : ℝ) ≤ 8*((k:ℝ)-1) := by rw [← hkc]; exact_mod_cast s1
  have hH1 : 4*((k:ℝ)-1) ≤ ((2^s : ℕ) : ℝ) := by
    have : 4*(k-1) ≤ 2^s := by rw [pow_succ] at s2; omega
    rw [← hkc]; exact_mod_cast this
  have hHr : ((2:ℝ)^(k+1)) = ((2^(k+1-s) : ℕ) : ℝ) * ((2^s : ℕ) : ℝ) := by exact_mod_cast hH
  generalize 2^(k+1-s) = ℓ at hH hℓ hHr
  generalize 2^s = H at hH hH1 hH2 hHr
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2^(k+1) := ⟨_, rfl⟩
  have hM' := hMr
  rw [← hM] at hM' hHr
  have hκ : 0 < (k:ℝ) - 1 := by linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨b, hb⟩ : ∃ b, b = 64*((k:ℝ)-1)/(3*M) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = 3*M/(64*((k:ℝ)-1)) := ⟨_, rfl⟩
  have hcb : c * b = 1 := by rw [hc, hb]; field_simp
  have hc0 : 0 < c := by rw [hc]; positivity
  have hq1 : 144*(k:ℝ) ≤ k^3 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k-12) (by positivity : (0:ℝ) ≤ k*(k+12))]
  have hc2 : 2 < c := by rw [hc, lt_div_iff₀ (by positivity)]; nlinarith
  have hy : 576*((k:ℝ)-1) ≤ M := by linarith
  have hbig : 6 ≤ (1 + b/(2*Real.sqrt 2))^(2*ℓ-1) := by
    have r1 : Real.sqrt 2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have r0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have r2 : (1.414:ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num)]; norm_num; norm_num
    obtain ⟨x, hx⟩ : ∃ x, x = b/(2*Real.sqrt 2) := ⟨_, rfl⟩
    have hx0 : 0 < x := by rw [hx]; positivity
    have x1 : 64*((k:ℝ)-1) = x*(2*Real.sqrt 2)*(3*M) := by rw [hx, hb]; field_simp
    have x2 : x ≤ 0.0132 := by
      rw [hx, div_le_iff₀ (by positivity), hb, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right r2 hM0.le]
    rw [← hx]; refine six_le hx0 ?_
    have x3 : ((2*ℓ-1 : ℕ) : ℝ) = 2*(ℓ:ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ 2*ℓ)]; ring
    rw [x3]
    have x4 : M ≤ ℓ*(8*((k:ℝ)-1)) := by rw [hHr]; exact mul_le_mul_of_nonneg_left hH2 (Nat.cast_nonneg _)
    -- `ℓ x ≥ 8/(6√2)`
    have x5 : 1 ≤ ℓ*x*(6*Real.sqrt 2)/8 := by
      have : M*1 ≤ M*(ℓ*x*(6*Real.sqrt 2)/8) := by
        calc M*1 ≤ ℓ*(8*((k:ℝ)-1)) := by linarith
          _ = M*(ℓ*x*(6*Real.sqrt 2)/8) := by
            have : 8*((k:ℝ)-1) = x*(2*Real.sqrt 2)*(3*M)/8 := by rw [← x1]; ring
            rw [this]; ring
      exact le_of_mul_le_mul_left this hM0
    have x6 : 0 < (ℓ:ℝ)*x := mul_pos (by exact_mod_cast (by omega : 0 < ℓ)) hx0
    have x7 : 8 ≤ (ℓ:ℝ)*x*(6*1.4143) := by
      have := mul_le_mul_of_nonneg_left r1 x6.le
      nlinarith
    nlinarith
  -- the network
  have hNB : NoBad (NN k e ℓ) c := by
    refine noBad hk hℓ hH hH1 hH2 hMr her hb0 ?_ hbig
    rw [div_eq_iff hc0.ne']; linarith
  obtain ⟨v, α, γ, p, r, hv, hγ, hα, hp, hr, e1, e2, e3, e4, e5⟩ := CTLN.NAlg.solve hkr hM' hH1 hH2
  rw [← hb] at e1 e2 e3 e4 e5
  have hαγ : ∀ i : ℕ, i < k → 0 < α + γ*2^i := by
    intro i hi
    have q1 : (2:ℝ)^i ≤ 2^(k-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have q2 : (2:ℝ)^(k-1) = M/4 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
      rw [hM, Nat.add_sub_cancel, pow_succ, pow_succ]; ring
    rw [q2] at q1
    nlinarith [mul_le_mul_of_nonpos_left q1 hγ]
  have pk : (2:ℝ)^k = M/2 := by rw [hM, pow_succ]; ring
  have pk1 : (2:ℝ)^(k-1) = M/4 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    rw [hM, Nat.add_sub_cancel, pow_succ, pow_succ]; ring
  let w : V k e → ℝ := cls v α γ p r
  have hwpos : ∀ a, 0 < w a := by
    rintro (x | i | q | q | q)
    · exact hv
    · exact hαγ _ i.2.1.2
    · have := hαγ 0 hk0; simpa [w, cls] using this
    · exact hp
    · exact hr
  have hwrow : ∀ a, b * w a + rs ℓ w a = 1 := by
    rintro (x | i | q | q | q)
    · rw [rs_v_cls _ _ _ _ _ hℓ hH, pk]; simp only [w, cls]; linarith
    · rw [rs_b_cls]; simp only [w, cls]
      rw [pow_succ]; linear_combination e2 + 2^(i.2.1:ℕ) * e3
    · rw [rs_e_cls _ _ _ _ _ hk0]; simp only [w, cls]; linarith
    · rw [rs_p_cls _ _ _ _ _ hk0, pk1]; simp only [w, cls]; linarith
    · rw [rs_r_cls _ _ _ _ _ hk0, pk, pk1, ← hM]; simp only [w, cls]; linarith
  let ψ : Fin (5*2^(k+1) + 16 + e) ≃ V k e := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_V hk0])
  let a0 : V k e := .inr (.inr (.inr (.inr 0)))
  let b0 : V k e := .inl 0
  haveI : Nonempty (Fin (5*2^(k+1) + 16 + e)) := ⟨ψ.symm a0⟩
  have hG := reduction ((NN k e ℓ).submatrix ψ ψ) c hc2 (fun i => b * w (ψ i)) (fun i => mul_pos hb0 (hwpos _)) (by
    intro i
    have h3 : ((NN k e ℓ).submatrix ψ ψ).mulVec (fun i => b * w (ψ i)) i = b * rs ℓ w (ψ i) := by
      rw [← NN_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, mul_sum]
      rw [← ψ.sum_comp]
      exact sum_congr rfl fun j _ => by ring
    rw [h3]
    linear_combination hwrow (ψ i) + rs ℓ w (ψ i) * hcb) (Tri.noBad_reindex' ψ _ c hNB)
  obtain ⟨ε, δ, h1, h2, h3, h4, h5, h6⟩ := hG
  have hcM : 3*2^(k+1)/(64*((k:ℝ)-1)) - 1 = c - 1 := by rw [hc, hM]
  rw [hcM]
  refine le_qstar ⟨by linarith, (NN k e ℓ).submatrix ψ ψ, fun i j => ?_, fun i => ?_, ⟨ψ.symm a0, ψ.symm b0, ?_, ?_⟩,
    ε, δ, h1, h2, h3, h4, h5, h6⟩
  · simp only [Matrix.submatrix_apply, NN]; split_ifs <;> simp
  · simp only [Matrix.submatrix_apply, NN]; rw [if_neg (arc_self hℓ _)]
  · intro h; have := ψ.symm.injective h; simp [a0, b0] at this
  · simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, NN, a0, b0]; rw [if_pos]; trivial

end CTLN.NGraph

namespace CTLN

/-- **The lower bound of order `n / log n`.** -/
theorem qstar_nlogn (n : ℕ) (hn : 40976 ≤ n) : n / (214 * Real.logb 2 n) ≤ qstar n := by
  obtain ⟨K, hK⟩ : ∃ K, K = Nat.log 2 ((n-16)/5) := ⟨_, rfl⟩
  have h1 : 2^K ≤ (n-16)/5 := by rw [hK]; exact Nat.pow_log_le_self 2 (by omega)
  have h2 : (n-16)/5 < 2^(K+1) := by rw [hK]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h13 : 13 ≤ K := by rw [hK]; exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  have hk : 12 ≤ k := by omega
  have h2' : 2^(k+1+1) = 2*2^(k+1) := by ring
  rw [h2'] at h2
  have h3 := NGraph.step (n := n) hk (by omega) (by omega)
  refine le_trans ?_ h3
  have hMr : 4*(k:ℝ)^3 ≤ 2^(k+1) := by exact_mod_cast NGraph.cube_le hk
  have hkr : (12:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (n:ℝ) ≤ 10*2^(k+1) + 16 := by
    have : n ≤ 10*2^(k+1) + 16 := by omega
    exact_mod_cast this
  have hlow : ∀ j : ℕ, 2^j ≤ n → (j:ℝ) ≤ Real.logb 2 n := by
    intro j hj
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < n)), Real.rpow_natCast]
    exact_mod_cast hj
  have hL3 : (k:ℝ) + 3 ≤ Real.logb 2 n := by
    have := hlow (k+3) (by have : 2^(k+3) = 4*2^(k+1) := by ring
                           omega)
    push_cast at this; exact this
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2^(k+1) := ⟨_, rfl⟩
  rw [← hM] at hMr hu ⊢
  have hκ : 0 < (k:ℝ) - 1 := by linarith
  have hM6 : 576*(k:ℝ) ≤ M := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k-12) (by positivity : (0:ℝ) ≤ k*(k+12))]
  have hMk : 48*(k:ℝ)^2 ≤ M := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k-12) (sq_nonneg (k:ℝ))]
  -- the two halves of the range
  have fin : ∀ A B : ℝ, (n:ℝ) ≤ A*M + 16 → (k:ℝ) + B ≤ Real.logb 2 n → 0 < A → 0 < B →
      (A*M+16)*(64*((k:ℝ)-1)) + 214*((k:ℝ)+B)*(64*((k:ℝ)-1)) ≤ 3*M*(214*((k:ℝ)+B)) →
      n / (214 * Real.logb 2 n) ≤ 3*M/(64*((k:ℝ)-1)) - 1 := by
    intro A B a1 a2 a3 a4 a5
    have hM0 : 0 < M := by linarith
    have hD : 0 < 214*((k:ℝ)+B) := by positivity
    calc (n:ℝ) / (214 * Real.logb 2 n) ≤ (A*M+16) / (214*((k:ℝ)+B)) :=
          div_le_div₀ (by positivity) a1 hD (by linarith)
      _ ≤ 3*M/(64*((k:ℝ)-1)) - 1 := by
          rw [le_sub_iff_add_le, div_add_one hD.ne', div_le_div_iff₀ hD (by positivity)]
          linarith
  have hM0 : 0 < M := by linarith
  have hkM : 0 ≤ (k:ℝ)*M := by positivity
  by_cases hc : n ≤ 8*2^(k+1)
  · have hc' : (n:ℝ) ≤ 8*M + 16 := by
      have : (n:ℝ) ≤ 8*2^(k+1) := by exact_mod_cast hc
      rw [hM]; linarith
    exact fin 8 3 hc' hL3 (by norm_num) (by norm_num) (by nlinarith)
  · have hL4 : (k:ℝ) + 4 ≤ Real.logb 2 n := by
      have := hlow (k+4) (by have : 2^(k+4) = 8*2^(k+1) := by ring
                             omega)
      push_cast at this; exact this
    exact fin 10 4 hu hL4 (by norm_num) (by norm_num) (by nlinarith)

end CTLN

