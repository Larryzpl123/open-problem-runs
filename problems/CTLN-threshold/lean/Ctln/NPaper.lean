import Ctln.NMain
/-! The steps of `nlogn_bound.md`, stated on their own. -/
set_option linter.deprecated false
namespace CTLN.NGraph
open Finset CTLN.NSum

variable {k e ℓ H : ℕ}

/-- `u` is constant on every class. The extra neurons belong to the class `b_0`. -/
def ClassConst (u : V k e → ℂ) : Prop :=
  ∃ (v p r : ℂ) (y : ℕ → ℂ), (∀ x, u (.inl x) = v) ∧ (∀ b, u (.inr (.inl b)) = y b.2.1) ∧
    (∀ q, u (.inr (.inr (.inl q))) = y 0) ∧ (∀ q, u (.inr (.inr (.inr (.inl q)))) = p) ∧
    ∀ q, u (.inr (.inr (.inr (.inr q)))) = r

set_option maxHeartbeats 1000000 in
/-- **Part 1, Claim.** If `N u = z u + μ 1`, `Re z < 0` and `u` is not constant on every class, then
`(1 + |Re z| / (2 √2)) ^ (2 ℓ - 1) < 6`. -/
theorem part1_claim (hk0 : 0 < k) (hℓ : 2 ≤ ℓ) (hH : 2^(k+1) = ℓ * H)
    {z μ : ℂ} {u : V k e → ℂ} (hz' : z.re < 0)
    (hrow : ∀ a, ∑ b, ((NN k e ℓ a b : ℝ) : ℂ) * u b = z * u a + μ) (hu : ¬ ClassConst u) :
    (1 + |z.re|/(2*Real.sqrt 2))^(2*ℓ-1) < 6 := by
  by_contra hcon
  have hbig := not_lt.1 hcon
  apply hu
  obtain ⟨b, hbd⟩ : ∃ b, b = |z.re| := ⟨_, rfl⟩
  rw [← hbd] at hbig
  have hb : 0 < b := by rw [hbd]; exact abs_pos.2 hz'.ne
  have hz : z.re ≤ -b := by rw [hbd, abs_of_neg hz']; linarith
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have h : ∀ a, rs ℓ u a = z * u a + μ := fun a => by rw [← NN_row]; exact hrow a
  have hH0 : 0 < H := by rcases Nat.eq_zero_or_pos H with h | h; · simp [h] at hH
                         · exact h
  obtain ⟨p, r, C, hp, hr, hring⟩ := ring_eq hℓ hH hz0 h
  have hcast : ((2^(k+1) : ℕ) : ZMod (2^(k+1))) = 0 := ZMod.natCast_self _
  have hc := CTLN.Ring.ring_const (u := fun x : ℤ => u (.inl (x : ZMod (2^(k+1))))) (C := C) hℓ hH0
    (fun x => by rw [← hH]; push_cast at hcast ⊢; rw [hcast, add_zero]) hb hz hbig (fun x => by
      have h1 := hring (x : ZMod (2^(k+1)))
      have h2 : (ℓ:ℤ) ∣ x ↔ ℓ ∣ ((x : ZMod (2^(k+1)))).val := by
        have h3 : (((x : ZMod (2^(k+1)))).val : ℤ) = x % ((2^(k+1) : ℕ) : ℤ) := ZMod.val_intCast x
        have h4 : (ℓ:ℤ) ∣ ((2^(k+1) : ℕ) : ℤ) := by rw [hH]; exact_mod_cast dvd_mul_right ℓ H
        rw [← Int.natCast_dvd_natCast, h3]; exact (EuclideanDomain.dvd_mod_iff h4).symm
      push_cast
      rw [h1]; congr 2
      by_cases h5 : (ℓ:ℤ) ∣ x
      · rw [if_pos h5, if_pos (h2.1 h5)]
      · rw [if_neg h5, if_neg fun h => h5 (h2.2 h)])
  have hv : ∀ x : ZMod (2^(k+1)), u (.inl x) = C/(z^2+8) := fun x => by
    have := hc (x.val : ℤ)
    simpa using this
  have hcl := const_cls hk0 hz0 h hv hp hr
  have hcl' := fun a => congrFun hcl a
  refine ⟨C/(z^2+8), p, r, fun i => (8*r-μ)/z + 2*(C/(z^2+8))/z*2^i, hv, fun x => ?_, fun x => ?_, hp, hr⟩
  · rw [hcl']; simp [cls]
  · rw [hcl']; simp [cls]

/-- **Part 1, the bound is below `1/t`.** For `t = 3 M / (64 (k-1))`, `M = 2^(k+1) = ℓ H` and `H ≤ 8 (k-1)`. -/
theorem part1_below (hk : 12 ≤ k) (hℓ : 2 ≤ ℓ) (hH : 2^(k+1) = ℓ * H) (hH2 : (H:ℝ) ≤ 8*((k:ℝ)-1)) :
    6 ≤ (1 + (64*((k:ℝ)-1)/(3*2^(k+1)))/(2*Real.sqrt 2))^(2*ℓ-1) := by
  have hkr : (12:ℝ) ≤ k := by exact_mod_cast hk
  have hMr : 4*(k:ℝ)^3 ≤ 2^(k+1) := by exact_mod_cast cube_le hk
  have hHr : ((2:ℝ)^(k+1)) = (ℓ:ℝ) * (H:ℝ) := by exact_mod_cast hH
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2^(k+1) := ⟨_, rfl⟩
  have hM' := hMr
  rw [← hM] at hM' hHr
  have hκ : 0 < (k:ℝ) - 1 := by linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨b, hb⟩ : ∃ b, b = 64*((k:ℝ)-1)/(3*M) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hq1 : 144*(k:ℝ) ≤ k^3 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k-12) (by positivity : (0:ℝ) ≤ k*(k+12))]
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
  rw [← hM, ← hb]; exact hbig

end CTLN.NGraph

namespace CTLN

/-- **Part 2, stability.** The five class equations with `Re z < 0` have only the zero solution. -/
theorem part2_stable {k M H e : ℝ} (hk : 12 ≤ k) (hM : 4*k^3 ≤ M) (hM8 : 8192 ≤ M) (hH1 : 4*(k-1) ≤ H)
    (hH2 : H ≤ 8*(k-1)) (he : 0 ≤ e) (he2 : e ≤ 5*M) {z v α γ p r μ : ℂ} (hz : z.re < 0)
    (h1 : (H:ℂ)*v + 4*k*α + 4*(M/2-1)*γ + 2*p = z*v + μ) (h2 : 8*r = z*α + μ) (h3 : 2*v = z*γ)
    (h4 : (M:ℂ)/4*α + M/4*γ = z*p + μ)
    (h5 : (M:ℂ)*v + (2*k + M/4)*α + (2*(M/2-1) + M/4)*γ = z*r + μ)
    (h6 : (M:ℂ)*v + (4*M-8+e)*α + (2*k*M+e)*γ + 16*p + 8*r = 0) :
    v = 0 ∧ α = 0 ∧ γ = 0 ∧ p = 0 ∧ r = 0 := by
  obtain ⟨s0, s1, s3, s4, sD⟩ := CTLN.NAlg.signs hk hM hH1 hH2 hM8 he he2 rfl rfl rfl rfl rfl
  have hf := CTLN.NAlg.quartic s0 s1 s3 s4 sD (w := -z) (by simpa using hz)
  refine CTLN.NAlg.elim (k := (k:ℂ)) (M := (M:ℂ)) (H := (H:ℂ)) (e := (e:ℂ)) (z := z) (μ := μ)
    (by linear_combination -h1) (by linear_combination -h2) (by linear_combination -h3)
    (by linear_combination -h4) (by linear_combination -h5) (by linear_combination h6) ?_
  intro h; apply hf; push_cast; linear_combination h

/-- **Part 2, positivity.** The five class equations of `(N + 1/t) x = 1` have a solution that is positive on every class;
`α + γ y` with `y = 2^i`, `0 ≤ i ≤ k-1`, is the value on `b_i`, and `2^(k-1) = M/4`. -/
theorem part2_positive {k M H : ℝ} (hk : 12 ≤ k) (hM : 4*k^3 ≤ M) (hH1 : 4*(k-1) ≤ H) (hH2 : H ≤ 8*(k-1)) :
    ∃ v α γ p r : ℝ, 0 < v ∧ (∀ y, y ≤ M/4 → 0 < α + γ*y) ∧ 0 < p ∧ 0 < r ∧
      H*v + 4*k*α + 4*(M/2-1)*γ + 2*p + 64*(k-1)/(3*M)*v = 1 ∧
      8*r + 64*(k-1)/(3*M)*α = 1 ∧ 2*v + 64*(k-1)/(3*M)*γ = 0 ∧
      M/4*α + M/4*γ + 64*(k-1)/(3*M)*p = 1 ∧
      M*v + (2*k + M/4)*α + (2*(M/2-1) + M/4)*γ + 64*(k-1)/(3*M)*r = 1 := by
  obtain ⟨v, α, γ, p, r, hv, hγ, hα, hp, hr, e1, e2, e3, e4, e5⟩ := CTLN.NAlg.solve hk hM hH1 hH2
  exact ⟨v, α, γ, p, r, hv, fun y hy => by nlinarith [mul_le_mul_of_nonpos_left hy hγ], hp, hr, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

open Matrix in
/-- **Reduction**, in terms of `q*(n)`. -/
theorem reduction_qstar {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (h01 : ∀ i j, N i j = 0 ∨ N i j = 1)
    (hd : ∀ i, N i i = 0) (h0 : N ≠ 0) {t : ℝ} (ht : 2 < t)
    (hP : ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ (N + (1/t) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x = 1)
    (hS : ∀ (z μ : ℂ) (u : Fin n → ℂ), (∀ i, ∑ j, (N i j : ℂ) * u j = z * u i + μ) → ∑ j, u j = 0 → u ≠ 0 →
      -1/t < z.re) :
    t - 1 ≤ qstar n := by
  obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra h; push Not at h; exact h0 (Matrix.ext h)
  have hne : i ≠ j := by rintro rfl; exact hij (hd i)
  have : Nonempty (Fin n) := ⟨i⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨x, hx, hx1⟩ := hP
  have hG := reduction N t ht (fun i => x i / t) (fun i => div_pos (hx i) ht0) (fun a => by
    have h1 := congrFun hx1 a
    rw [add_mulVec, smul_mulVec, one_mulVec] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at h1
    have h2 : (N *ᵥ fun i => x i / t) a = (N *ᵥ x) a / t := by
      simp only [mulVec, dotProduct, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]; field_simp; field_simp at h1; linarith)
    (fun l u μ hl hu hrow hsum => not_lt.2 hl (hS l μ u hrow hsum hu))
  obtain ⟨ε, δ, h1, h2, h3, h4, h5, h6⟩ := hG
  exact le_qstar ⟨by linarith, N, h01, hd, ⟨i, j, hne, (h01 i j).resolve_left hij⟩, ε, δ, h1, h2, h3, h4, h5, h6⟩

end CTLN
